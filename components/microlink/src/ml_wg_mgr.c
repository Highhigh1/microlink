/**
 * @file ml_wg_mgr.c
 * @brief WireGuard Manager Task - Peer Management + DISCO
 *
 * Owns ALL peer state exclusively. Handles:
 * - Peer add/remove/update from coord task (via peer_update_queue)
 * - DISCO ping/pong with rate limiting (matching tailscaled timing)
 * - WireGuard peer provisioning via wireguard-lwip
 * - Direct path discovery and endpoint switching
 *
 * Reference: tailscale/wgengine/magicsock/magicsock.go
 *            tailscale/disco/disco.go
 */

#include "microlink_internal.h"
#include "ml_lwip_lock.h"
#include "ml_config_httpd.h"
#include "esp_log.h"
#include "esp_random.h"
#include "esp_netif.h"
#include "lwip/sockets.h"
#include "lwip/netif.h"
#include "lwip/pbuf.h"
#include "lwip/ip4_addr.h"
#include "lwip/ip_addr.h"
#include "lwip/ip.h"
#include "lwip/tcpip.h"
#include "nacl_box.h"
#include "wireguardif.h"
#include "wireguard.h"
#include "mbedtls/base64.h"
#include <string.h>
#include <errno.h>

/* Forward declaration for zero-copy path */
extern void wireguardif_network_rx(void *arg, struct udp_pcb *pcb,
                                    struct pbuf *p, const ip_addr_t *addr, u16_t port);

static const char *TAG = "ml_wg_mgr";

/* Forward declarations */
static void disco_send_call_me_maybe(microlink_t *ml, int peer_idx);
static void disco_send_ping_to_peer(microlink_t *ml, int peer_idx, bool force);

/* DISCO message types */
#define DISCO_MSG_PING          0x01
#define DISCO_MSG_PONG          0x02
#define DISCO_MSG_CALL_ME_MAYBE 0x03

/* DISCO magic bytes: "TS" + sparkles emoji UTF-8 */
static const uint8_t DISCO_MAGIC[6] = { 'T', 'S', 0xf0, 0x9f, 0x92, 0xac };

#define DISCO_TXID_LEN 12
#define DISCO_NONCE_LEN 24

/* Check if an IP (host byte order) is a LAN address */
static inline bool is_lan_ip(uint32_t ip) {
    return ((ip >> 24) == 10) ||                       /* 10.x.x.x */
           ((ip >> 16) == 0xC0A8) ||                   /* 192.168.x.x */
           (((ip >> 16) & 0xFFF0) == 0xAC10);          /* 172.16-31.x.x */
}

/* ============================================================================
 * Direct-path addresses
 *
 * A direct endpoint is IPv4 (uint32_t, host byte order) or IPv6 (16 bytes,
 * network order), told apart by a flag, as in the peer endpoint table.
 * ========================================================================== */

/* "a.b.c.d:port" or "[v6]:port", for logs */
static const char *ep_fmt(bool v6, uint32_t ip, const uint8_t *ip6, uint16_t port,
                          char *buf, size_t n) {
    if (v6) {
        char a[INET6_ADDRSTRLEN];
        if (!inet_ntop(AF_INET6, ip6, a, sizeof(a))) strcpy(a, "?");
        snprintf(buf, n, "[%s]:%u", a, (unsigned)port);
    } else {
        snprintf(buf, n, "%u.%u.%u.%u:%u",
                 (unsigned)((ip >> 24) & 0xFF), (unsigned)((ip >> 16) & 0xFF),
                 (unsigned)((ip >> 8) & 0xFF), (unsigned)(ip & 0xFF), (unsigned)port);
    }
    return buf;
}

/* A peer's host name up to the first dot: the tailnet suffix is the same for
 * every peer, and the board keeps INFO lines in a log that cuts each line at
 * 160 bytes (kvm_wifi.c), which a full name and two IPv6 endpoints exceed */
static int host_label_len(const char *h) {
    const char *d = strchr(h, '.');
    return d ? (int)(d - h) : (int)strlen(h);
}

/* The lwIP form wireguard-lwip keeps a peer's endpoint in */
static void ep_to_ipaddr(bool v6, uint32_t ip, const uint8_t *ip6, ip_addr_t *out) {
    if (v6) {
        ip_addr_set_zero_ip6(out);      /* also clears the zone: global addresses have none */
        memcpy(ip_2_ip6(out)->addr, ip6, 16);
    } else {
        IP_SET_TYPE_VAL(*out, IPADDR_TYPE_V4);
        ip4_addr_set_u32(ip_2_ip4(out), htonl(ip));
    }
}

/* A direct packet's source is usable as a reply / path address */
static inline bool pkt_src_valid(const ml_rx_packet_t *pkt) {
    return !pkt->via_derp && pkt->src_port != 0 && (pkt->src_is_v6 || pkt->src_ip != 0);
}

static inline bool peer_best_valid(const ml_peer_t *p) {
    return p->best_port != 0 && (p->best_is_v6 || p->best_ip != 0);
}

static inline bool peer_best_is(const ml_peer_t *p, bool v6, uint32_t ip,
                                const uint8_t *ip6, uint16_t port) {
    if (p->best_port != port || p->best_is_v6 != v6) return false;
    return v6 ? memcmp(p->best_ip6, ip6, 16) == 0 : p->best_ip == ip;
}

/* Which direct path to keep when several answer. A peer on the same LAN
 * answers on its private IPv4 and on its global IPv6; switching on every pong
 * made the WireGuard endpoint flip back and forth. Private IPv4 (same LAN)
 * first, then IPv6 (no NAT, no mapping to time out), then public IPv4. */
static int path_rank(bool v6, uint32_t ip) {
    if (v6) return 2;
    return is_lan_ip(ip) ? 3 : 1;
}

/* A worse path replaces the current one only after this many pings in a row
 * that reached the current path, got an answer from another path and none
 * from the current one (ml_peer_t.best_missed). Going by time alone ("no
 * answer for two heartbeats") moved an idle phone off its LAN path every time
 * it woke: asleep it answers nothing for 10-20 s, then answers every path at
 * once in no fixed order, and the first answer won. */
#define ML_DISCO_BEST_MISSED_ROUNDS 2

/* Pending DISCO probe tracking. A slot goes as soon as a pong sets or renews
 * the path; one that expires instead tells (to_best, other_answered) whether
 * the current path missed a ping another path answered. */
typedef struct {
    uint8_t txid[DISCO_TXID_LEN];
    uint32_t dest_ip;
    uint16_t dest_port;
    uint64_t sent_ms;
    int peer_index;
    bool active;
    bool to_best;           /* This ping went to the current direct path */
    bool other_answered;    /* A direct pong from a path we did not take matched it */
} disco_probe_t;

#define MAX_PENDING_PROBES 32
static disco_probe_t pending_probes[MAX_PENDING_PROBES];

/* ============================================================================
 * Base64 Key Encoding (wireguard-lwip API requires base64 keys)
 * ========================================================================== */

static void key_to_base64(const uint8_t *key, char *b64, size_t b64_size) {
    size_t olen = 0;
    mbedtls_base64_encode((unsigned char *)b64, b64_size, &olen, key, 32);
    b64[olen] = '\0';
}

/* ============================================================================
 * UDP Send Helper — routes via BSD socket or zero-copy PCB
 *
 * All direct DISCO/WG UDP sends go through this function.
 * dest_ip is HOST byte order, dest_port is HOST byte order.
 * ========================================================================== */

static inline bool disco_has_udp_path(const microlink_t *ml) {
#ifdef CONFIG_ML_ZERO_COPY_WG
    if (ml->zc.pcb) return true;
#endif
    return (ml->disco_sock4 >= 0);
}

static int disco_udp_sendto(microlink_t *ml, const uint8_t *data, size_t len,
                             uint32_t dest_ip_hbo, uint16_t dest_port) {
#ifdef CONFIG_ML_ZERO_COPY_WG
    if (ml->zc.pcb) {
        return (ml_zerocopy_send(ml, data, len, dest_ip_hbo, dest_port) == ESP_OK) ? len : -1;
    }
#endif
    if (ml->disco_sock4 < 0) return -1;

    struct sockaddr_in dest;
    memset(&dest, 0, sizeof(dest));
    dest.sin_family = AF_INET;
    dest.sin_port = htons(dest_port);
    dest.sin_addr.s_addr = htonl(dest_ip_hbo);

    return ml_sendto(ml->disco_sock4, data, len, MSG_DONTWAIT,
                  (struct sockaddr *)&dest, sizeof(dest));
}

static inline bool disco_has_udp6(const microlink_t *ml) {
    return ml->disco_sock6 >= 0;
}

/* IPv6 twin of disco_udp_sendto: same port, so a peer sees one endpoint */
static int disco_udp_sendto6(microlink_t *ml, const uint8_t *data, size_t len,
                              const uint8_t *dest_ip6, uint16_t dest_port) {
    if (ml->disco_sock6 < 0) return -1;

    struct sockaddr_in6 dest;
    memset(&dest, 0, sizeof(dest));
    dest.sin6_family = AF_INET6;
    dest.sin6_port = htons(dest_port);
    memcpy(&dest.sin6_addr, dest_ip6, 16);

    return ml_sendto(ml->disco_sock6, data, len, MSG_DONTWAIT,
                  (struct sockaddr *)&dest, sizeof(dest));
}

/* Send to a direct endpoint of either family */
static int disco_send_ep(microlink_t *ml, const uint8_t *data, size_t len,
                         bool v6, uint32_t ip, const uint8_t *ip6, uint16_t port) {
    return v6 ? disco_udp_sendto6(ml, data, len, ip6, port)
              : disco_udp_sendto(ml, data, len, ip, port);
}

/* ============================================================================
 * WireGuard Output Callbacks (for magicsock mode)
 * ========================================================================== */

/* Called by wireguard-lwip when a peer has no direct endpoint (DERP relay) */
static err_t wg_derp_output_cb(const uint8_t *peer_public_key,
                                const uint8_t *data, size_t len, void *ctx) {
    microlink_t *ml = (microlink_t *)ctx;
    if (!ml || !ml->derp.connected) {
        ESP_LOGW(TAG, "DERP output cb: not connected, dropping %d bytes", (int)len);
        return ERR_CONN;
    }

    /* Log WG handshake initiations with key and one-time hex dump */
    if (len >= 4 && data[0] == 0x01) {
        static int init_dump_count = 0;
        const char *hostname = "?";
        for (int i = 0; i < ml->peer_count; i++) {
            if (memcmp(ml->peers[i].public_key, peer_public_key, 32) == 0) {
                hostname = ml->peers[i].hostname;
                break;
            }
        }
        ESP_LOGD(TAG, "WG INIT -> %s len=%d key=%02x%02x%02x%02x%02x%02x%02x%02x",
                 hostname, (int)len,
                 peer_public_key[0], peer_public_key[1],
                 peer_public_key[2], peer_public_key[3],
                 peer_public_key[4], peer_public_key[5],
                 peer_public_key[6], peer_public_key[7]);

        /* Dump first handshake fully for byte-level verification */
        if (init_dump_count < 1 && len == 148) {
            init_dump_count++;
            /* WG handshake init: type(1) reserved(3) sender(4) ephemeral(32)
             * enc_static(48) enc_timestamp(28) mac1(16) mac2(16) = 148 */
            ESP_LOGD(TAG, "  type=%02x res=%02x%02x%02x sender=%02x%02x%02x%02x",
                     data[0], data[1], data[2], data[3],
                     data[4], data[5], data[6], data[7]);
            ESP_LOGD(TAG, "  ephemeral=%02x%02x%02x%02x...%02x%02x%02x%02x",
                     data[8], data[9], data[10], data[11],
                     data[36], data[37], data[38], data[39]);
            ESP_LOGD(TAG, "  mac1=%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x",
                     data[116], data[117], data[118], data[119],
                     data[120], data[121], data[122], data[123],
                     data[124], data[125], data[126], data[127],
                     data[128], data[129], data[130], data[131]);
            ESP_LOGD(TAG, "  mac2=%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x",
                     data[132], data[133], data[134], data[135],
                     data[136], data[137], data[138], data[139],
                     data[140], data[141], data[142], data[143],
                     data[144], data[145], data[146], data[147]);
        }
    }

    esp_err_t err = ml_derp_queue_send(ml, peer_public_key, data, len);
    return (err == ESP_OK) ? ERR_OK : ERR_MEM;
}

/* Called by wireguard-lwip when sending via external UDP socket (magicsock).
 * Uses raw lwIP udp_sendto() instead of BSD sendto() to avoid deadlock
 * when called from the TCPIP thread context (via tcpip_input → ip_input →
 * icmp/tcp reply → wireguardif_output → this callback). BSD sendto() posts
 * a message to the TCPIP thread and waits, which deadlocks if we're already
 * on that thread. */
static struct udp_pcb *s_wg_output_pcb = NULL;
/* IPv6 twin: an IPv6 PCB, source port that of disco_sock6 */
static struct udp_pcb *s_wg_output_pcb6 = NULL;

static err_t wg_udp_output_cb(const ip_addr_t *dest, uint16_t dest_port,
                                const uint8_t *data, size_t len, void *ctx) {
    microlink_t *ml = (microlink_t *)ctx;
    if (!ml || !dest) return ERR_CONN;

    struct pbuf *p = pbuf_alloc(PBUF_TRANSPORT, len, PBUF_RAM);
    if (!p) return ERR_MEM;
    memcpy(p->payload, data, len);

    /* Keepalives, handshake retries and rekeys come here from wireguardif_periodic()
     * on the WG manager task, while the tcpip thread may be sending at the
     * same moment: hold the core lock (a no-op when the caller already has it).
     * dest points into the WG peer, which the manager task moves between paths
     * under the same lock: copy it before choosing the PCB by its family. */
    bool _l = ml_lwip_lock();
    ip_addr_t dst = *dest;
    struct udp_pcb *pcb = IP_IS_V6(&dst) ? s_wg_output_pcb6 : s_wg_output_pcb;
    err_t err = ERR_CONN;
    if (pcb) {
        if (pcb == s_wg_output_pcb6 && ml->disco_local_port6) {
            pcb->local_port = ml->disco_local_port6;   /* follows a rebind */
        }
        err = udp_sendto(pcb, p, &dst, dest_port);
    }
    ml_lwip_unlock(_l);
    pbuf_free(p);

    /* Log WG packets sent via direct UDP */
    ESP_LOGD(TAG, "WG UDP TX: %d bytes -> %s:%d type=%d err=%d",
             (int)len, ipaddr_ntoa(&dst), (int)dest_port,
             len >= 1 ? data[0] : -1, err);
    return err;
}

/* ============================================================================
 * WireGuard Interface Initialization
 * ========================================================================== */

static esp_err_t wg_init_interface(microlink_t *ml) {
    /* Convert our WG private key to base64 */
    char privkey_b64[64];
    key_to_base64(ml->wg_private_key, privkey_b64, sizeof(privkey_b64));

    /* Allocate lwIP netif */
    struct netif *netif = (struct netif *)calloc(1, sizeof(struct netif));
    if (!netif) {
        ESP_LOGE(TAG, "Failed to allocate WG netif");
        return ESP_FAIL;
    }

    /* Prepare init data */
    struct wireguardif_init_data wg_init = {0};
    wg_init.private_key = privkey_b64;
    wg_init.listen_port = 51820;
    wg_init.bind_netif = NULL;

    /* Disable internal socket binding (we use magicsock mode) */
    wireguardif_disable_socket_bind();

    /* Initialize WireGuard netif. The whole raw-lwIP bring-up below (pcb setup,
     * splicing into netif_list, bringing the netif up, the output pcb) runs
     * under the core lock so it cannot race the TCP/IP thread. */
    netif->state = &wg_init;
    bool _l = ml_lwip_lock();
    err_t err = wireguardif_init(netif);
    if (err != ERR_OK) {
        ml_lwip_unlock(_l);
        ESP_LOGE(TAG, "wireguardif_init failed: %d", err);
        free(netif);
        return ESP_FAIL;
    }

    /* Set IP addresses: our VPN IP (or temporary until we get one) */
    if (ml->vpn_ip != 0) {
        uint8_t a = (ml->vpn_ip >> 24) & 0xFF;
        uint8_t b = (ml->vpn_ip >> 16) & 0xFF;
        uint8_t c = (ml->vpn_ip >> 8) & 0xFF;
        uint8_t d = ml->vpn_ip & 0xFF;
        IP4_ADDR(&netif->ip_addr.u_addr.ip4, a, b, c, d);
    } else {
        IP4_ADDR(&netif->ip_addr.u_addr.ip4, 100, 64, 0, 1);  /* temp */
    }
    IP4_ADDR(&netif->netmask.u_addr.ip4, 255, 192, 0, 0);     /* /10 */
    IP4_ADDR(&netif->gw.u_addr.ip4, 0, 0, 0, 0);

    /* Use tcpip_input so decrypted packets are posted to the TCPIP thread.
     * Required for TCP (esp_http_server sockets) — ip_input from the wg_mgr
     * thread accesses TCP PCB state without synchronization.  The WG output
     * callback uses raw udp_sendto (not BSD sendto) to avoid deadlock. */
    netif->input = tcpip_input;

    /* Add to lwIP netif list (bypass netif_add which wants init callback) */
    netif->next = netif_list;
    netif_list = netif;

    /* Bring interface up */
    netif_set_up(netif);
    netif_set_link_up(netif);

    /* Create raw UDP PCB for WG output (avoids BSD sendto deadlock on TCPIP
     * thread).  Bind to port 51820 to match the DISCO socket source port.
     * The existing BSD disco_sock4 is only used from the wg_mgr task for
     * DISCO/STUN; this raw PCB is used from the TCPIP thread for WG output. */
    if (!s_wg_output_pcb) {
        s_wg_output_pcb = udp_new();
        if (s_wg_output_pcb) {
            /* Set source port to 51820 (matching DISCO socket) WITHOUT calling
             * udp_bind — avoids registering for input which would steal WG
             * responses from the DISCO BSD socket. udp_sendto uses local_port. */
            s_wg_output_pcb->local_port = 51820;
            s_wg_output_pcb->tos = ML_UDP_TOS;
        }
    }
    /* Same for WG output to IPv6 endpoints, from disco_sock6's port. An IPv6
     * PCB, so lwIP picks the IPv6 route and source address. */
    if (!s_wg_output_pcb6) {
        s_wg_output_pcb6 = udp_new_ip_type(IPADDR_TYPE_V6);
        if (s_wg_output_pcb6) {
            s_wg_output_pcb6->local_port = ml->disco_local_port6 ? ml->disco_local_port6 : 51820;
            s_wg_output_pcb6->tos = ML_UDP_TOS;
        }
    }
    ml_lwip_unlock(_l);

    /* Register output callbacks for magicsock mode */
    wireguardif_set_derp_output(netif, wg_derp_output_cb, ml);
    wireguardif_set_udp_output(netif, wg_udp_output_cb, ml);

    /* On cellular AT socket bridge, force all WG output through DERP relay.
     * AT sockets are TCP-only, so direct UDP is impossible.
     * PPP mode has real lwIP sockets with UDP, so allow direct connections. */
#if CONFIG_ML_ENABLE_CELLULAR
    {
        bool at_ready = ml_at_socket_is_ready();
        ESP_LOGI(TAG, "Cellular mode: at_socket_ready=%d, force_derp=%d", at_ready, at_ready);
        if (at_ready) {
            wireguardif_force_derp_output(netif, true);
            ESP_LOGI(TAG, "Cellular AT socket: forcing DERP output (direct UDP disabled)");
        } else {
            ESP_LOGI(TAG, "Cellular PPP mode: direct UDP ENABLED");
        }
    }
#endif

    ml->wg_netif = netif;

    /* Verify WG device public key matches our expected key */
    {
        struct wireguard_device *dev = (struct wireguard_device *)netif->state;
        if (dev) {
            bool match = (memcmp(dev->public_key, ml->wg_public_key, 32) == 0);
            ESP_LOGI(TAG, "WG device pubkey: %02x%02x%02x%02x... %s ml->wg_public_key",
                     dev->public_key[0], dev->public_key[1],
                     dev->public_key[2], dev->public_key[3],
                     match ? "MATCHES" : "MISMATCH!");
            if (!match) {
                ESP_LOGE(TAG, "  Expected: %02x%02x%02x%02x...",
                         ml->wg_public_key[0], ml->wg_public_key[1],
                         ml->wg_public_key[2], ml->wg_public_key[3]);
            }
        }
    }

    ESP_LOGI(TAG, "WireGuard interface initialized (magicsock mode)");
    return ESP_OK;
}

static void wg_update_vpn_ip(microlink_t *ml) {
    if (ml->wg_netif && ml->vpn_ip != 0) {
        struct netif *netif = (struct netif *)ml->wg_netif;
        uint8_t a = (ml->vpn_ip >> 24) & 0xFF;
        uint8_t b = (ml->vpn_ip >> 16) & 0xFF;
        uint8_t c = (ml->vpn_ip >> 8) & 0xFF;
        uint8_t d = ml->vpn_ip & 0xFF;
        IP4_ADDR(&netif->ip_addr.u_addr.ip4, a, b, c, d);
    }
}

/* ============================================================================
 * Peer Management (owned exclusively by this task)
 * ========================================================================== */

static int find_peer_by_key(microlink_t *ml, const uint8_t *pubkey) {
    for (int i = 0; i < ml->peer_count; i++) {
        if (ml->peers[i].active && memcmp(ml->peers[i].public_key, pubkey, 32) == 0) {
            return i;
        }
    }
    return -1;
}

static int find_peer_by_ip(microlink_t *ml, uint32_t vpn_ip) {
    for (int i = 0; i < ml->peer_count; i++) {
        if (ml->peers[i].active && ml->peers[i].vpn_ip == vpn_ip) {
            return i;
        }
    }
    return -1;
}

static int find_peer_by_disco_key(microlink_t *ml, const uint8_t *disco_key) {
    for (int i = 0; i < ml->peer_count; i++) {
        if (ml->peers[i].active && memcmp(ml->peers[i].disco_key, disco_key, 32) == 0) {
            return i;
        }
    }
    return -1;
}

/* Forget the direct endpoint wireguard-lwip holds for this peer, session or
 * not, whenever we stop trusting the direct path. Clearing only the current
 * path is not enough: a WG peer reset copies connect_ip back into ip. Data then
 * keeps going to an address that no longer answers while handshakes still
 * succeed through DERP, until a reboot (seen when the peer moved to a network
 * with no direct path). Data goes via DERP until a direct pong installs a new one. */
static void forget_direct_endpoint(microlink_t *ml, ml_peer_t *p) {
    if (!ml->wg_netif || p->wg_peer_index < 0) return;
    struct netif *netif = (struct netif *)ml->wg_netif;
    ip_addr_t none;
    ip_addr_set_any(false, &none);
    {
        bool _wl = ml_lwip_lock();
        wireguardif_update_endpoint(netif, (u8_t)p->wg_peer_index, &none, 0);
        wireguardif_set_path(netif, (u8_t)p->wg_peer_index, NULL, 0);
        ml_lwip_unlock(_wl);
    }
    ESP_LOGI(TAG, "  WG endpoint cleared, %s now via DERP", p->hostname);
}

static int add_peer(microlink_t *ml, const ml_peer_update_t *update) {
    /* Peer allowlist filter: don't waste WG slots on non-allowed peers.
     * Still process updates for existing peers (they may become allowed later). */
    if (!ml_config_peer_is_allowed(ml->config_httpd, update->vpn_ip)) {
        return -1;  /* Silently skip — peer not in allowlist */
    }

    /* Check if peer already exists */
    int idx = find_peer_by_key(ml, update->public_key);
    bool existing = idx >= 0;
    if (existing) {
        ESP_LOGI(TAG, "Updating existing peer %s (idx=%d)", update->hostname, idx);
    } else {
        /* Find free slot */
        idx = -1;
        for (int i = 0; i < ML_MAX_PEERS; i++) {
            if (!ml->peers[i].active) {
                idx = i;
                break;
            }
        }

        /* Peer table full — evict LRU non-priority peer if incoming peer is priority */
        if (idx < 0 && ml->config.priority_peer_ip != 0 &&
            update->vpn_ip == ml->config.priority_peer_ip) {
            uint64_t oldest_ms = UINT64_MAX;
            int evict_idx = -1;
            for (int i = 0; i < ML_MAX_PEERS; i++) {
                if (!ml->peers[i].active) continue;
                if (ml->peers[i].vpn_ip == ml->config.priority_peer_ip) continue;
                uint64_t last_activity = ml->peers[i].last_send_ms;
                if (ml->peers[i].last_pong_recv_ms > last_activity)
                    last_activity = ml->peers[i].last_pong_recv_ms;
                if (last_activity < oldest_ms) {
                    oldest_ms = last_activity;
                    evict_idx = i;
                }
            }
            if (evict_idx >= 0) {
                char evict_ip[16];
                microlink_ip_to_str(ml->peers[evict_idx].vpn_ip, evict_ip);
                ESP_LOGW(TAG, "Evicting LRU peer %s (%s) for priority peer %s",
                         ml->peers[evict_idx].hostname, evict_ip, update->hostname);
                if (ml->peers[evict_idx].wg_peer_index >= 0 && ml->wg_netif) {
                    { bool _wl = ml_lwip_lock();
                      wireguardif_remove_peer((struct netif *)ml->wg_netif,
                                            ml->peers[evict_idx].wg_peer_index);
                      ml_lwip_unlock(_wl); }
                }
                ml->peers[evict_idx].active = false;
                idx = evict_idx;
            }
        }

        if (idx < 0) {
            ESP_LOGW(TAG, "Peer table full (%d slots), cannot add %s",
                     ML_MAX_PEERS, update->hostname);
            return -1;
        }
        if (idx >= ml->peer_count) {
            ml->peer_count = idx + 1;
        }
    }

    ml_peer_t *p = &ml->peers[idx];
    p->vpn_ip = update->vpn_ip;
    memcpy(p->public_key, update->public_key, 32);
    memcpy(p->disco_key, update->disco_key, 32);
    strncpy(p->hostname, update->hostname, sizeof(p->hostname) - 1);
    p->hostname[sizeof(p->hostname) - 1] = '\0';
    p->derp_region = update->derp_region;
    p->active = true;

    /* Copy endpoints */
    p->endpoint_count = update->endpoint_count;
    for (int i = 0; i < update->endpoint_count && i < ML_MAX_ENDPOINTS; i++) {
        p->endpoints[i].ip = update->endpoints[i].ip;
        p->endpoints[i].port = update->endpoints[i].port;
        p->endpoints[i].is_ipv6 = update->endpoints[i].is_ipv6;
        memcpy(p->endpoints[i].ip6, update->endpoints[i].ip6, 16);
    }

    /* Initialize DISCO rate limiting state */
    p->last_ping_sent_ms = 0;
    p->last_pong_recv_ms = 0;
    p->last_send_ms = 0;
    p->last_upgrade_ms = 0;
    /* An existing peer keeps its direct path: wireguardif_add_peer leaves an
     * already registered WG peer as it is, endpoint included, so the DISCO
     * state must keep describing it. Dropping it here left the WG endpoint
     * with nothing to expire it, and a working direct path would also fall
     * back to DERP on every map update. If the path is gone, the trust
     * expiry in disco_periodic_probes clears both. */
    if (!existing) {
        p->trust_until_ms = 0;
        p->has_direct_path = false;
        p->best_ip = 0;
        p->best_port = 0;
        p->best_is_v6 = false;
        memset(p->best_ip6, 0, sizeof(p->best_ip6));
        p->best_pong_ms = 0;
        p->best_missed = 0;
        p->last_reflex_ping_ms = 0;
    }
    p->wg_peer_index = -1;

    char ip_str[16];
    microlink_ip_to_str(update->vpn_ip, ip_str);
    ESP_LOGI(TAG, "Peer added: %s (%s) idx=%d endpoints=%d derp=%d key=%02x%02x%02x%02x%02x%02x%02x%02x",
             p->hostname, ip_str, idx, p->endpoint_count, p->derp_region,
             p->public_key[0], p->public_key[1], p->public_key[2], p->public_key[3],
             p->public_key[4], p->public_key[5], p->public_key[6], p->public_key[7]);

    /* Add to wireguard-lwip */
    if (ml->wg_netif) {
        struct netif *netif = (struct netif *)ml->wg_netif;

        /* Convert peer public key to base64 */
        char peer_b64[64];
        key_to_base64(p->public_key, peer_b64, sizeof(peer_b64));

        struct wireguardif_peer wg_peer;
        wireguardif_peer_init(&wg_peer);

        wg_peer.public_key = peer_b64;
        wg_peer.preshared_key = NULL;

        /* Allowed IP: PEER's VPN IP
         * wireguard-lwip uses allowed_ip for TWO purposes:
         * 1. Outbound routing: peer_lookup_by_allowed_ip() matches DESTINATION
         *    IP to find which peer to route to (wireguardif.c:338)
         * 2. Inbound validation: checks decrypted packet SOURCE IP matches
         *    peer's allowed_source_ips (wireguardif.c:507)
         * Must be set to the PEER's VPN IP for both to work correctly. */
        uint8_t ip_a = (p->vpn_ip >> 24) & 0xFF;
        uint8_t ip_b = (p->vpn_ip >> 16) & 0xFF;
        uint8_t ip_c = (p->vpn_ip >> 8) & 0xFF;
        uint8_t ip_d = p->vpn_ip & 0xFF;
        IP4_ADDR(&wg_peer.allowed_ip.u_addr.ip4, ip_a, ip_b, ip_c, ip_d);
        IP4_ADDR(&wg_peer.allowed_mask.u_addr.ip4, 255, 255, 255, 255);

        /* Leave the endpoint BLANK: data output goes via DERP until DISCO
         * validates a direct path (Tailscale semantics). Pre-installing
         * endpoints[0] from the MapResponse advertisement made wireguardif
         * treat an UNVALIDATED address as a working direct path
         * (wireguardif.c peer_output: any non-zero endpoint => direct UDP),
         * so with a CGNAT peer (e.g. PC on cellular) every data reply was
         * fired at an unreachable advertised endpoint and silently lost,
         * while inbound arrived via DERP — one-way tunnel, ping/TCP dead.
         * The validated path install lives in process_disco_pong (only a
         * DIRECT pong sets best_ip -> wireguardif_update_endpoint), which
         * still upgrades us to direct within seconds when it truly works
         * (proven same-LAN). */
        ip_addr_set_any(false, &wg_peer.endpoint_ip);
        wg_peer.endport_port = 0;

        wg_peer.keep_alive = 25;

        u8_t wg_peer_idx = WIREGUARDIF_INVALID_INDEX;
        bool _wl_add = ml_lwip_lock();
        err_t wg_err = wireguardif_add_peer(netif, &wg_peer, &wg_peer_idx);
        ml_lwip_unlock(_wl_add);

        if (wg_err == ERR_OK && wg_peer_idx != WIREGUARDIF_INVALID_INDEX) {
            p->wg_peer_index = wg_peer_idx;

            /* Verify the WG internal peer key matches what we passed */
            struct wireguard_device *dev = (struct wireguard_device *)netif->state;
            if (dev && wg_peer_idx < WIREGUARD_MAX_PEERS) {
                struct wireguard_peer *wp = &dev->peers[wg_peer_idx];
                bool key_match = (memcmp(wp->public_key, p->public_key, 32) == 0);
                ESP_LOGI(TAG, "WG peer added: wg_idx=%d internal_key=%02x%02x%02x%02x %s",
                         wg_peer_idx,
                         wp->public_key[0], wp->public_key[1],
                         wp->public_key[2], wp->public_key[3],
                         key_match ? "KEY_OK" : "KEY_MISMATCH!");
            }

            /* DON'T initiate handshakes to all peers on add.
             * Tailscale uses lazy peer config: remote peers only add us to their
             * wireguard-go when they need to send traffic. Our handshake initiations
             * to idle peers get silently dropped (peer has no WG entry for us).
             * Instead, we wait for the peer to initiate when they need to reach us.
             * The WG session is established on-demand, matching Tailscale's model. */
            ESP_LOGI(TAG, "WG peer ready (passive), waiting for peer-initiated handshake");
        } else {
            ESP_LOGW(TAG, "wireguardif_add_peer failed: %d", wg_err);
            p->wg_peer_index = -1;
        }
    }

    /* Persist to NVS for fast boot next time */
    ml_peer_nvs_save(p);

    /* Send CallMeMaybe to trigger peer-initiated handshake (NAT traversal).
     * Skip on cellular: our endpoints are behind carrier-grade NAT and
     * unreachable — all traffic goes through DERP relay. */
    if (!ml_at_socket_is_ready()) {
        disco_send_call_me_maybe(ml, idx);
    }

    /* Immediately probe known endpoints (throttled to avoid flooding with 100s of peers).
     * Only force-ping if fewer than 5 peers added in the last second;
     * the periodic probe (every 15s) will handle the rest.
     * Skip on cellular: direct probes fill DERP TX queue (~0.6s each on AT socket),
     * blocking time-critical WG handshake responses. */
    if (!ml_at_socket_is_ready()) {
        static uint64_t last_burst_ms = 0;
        static int burst_count = 0;
        uint64_t add_now = ml_get_time_ms();
        if (add_now - last_burst_ms > 1000) {
            burst_count = 0;
            last_burst_ms = add_now;
        }
        if (burst_count < 5) {
            disco_send_ping_to_peer(ml, idx, true);
            burst_count++;
        }
    }

    /* Notify app via callback */
    if (ml->peer_cb) {
        microlink_peer_info_t info = {
            .vpn_ip = p->vpn_ip,
            .online = true,
            .direct_path = false,
        };
        strncpy(info.hostname, p->hostname, sizeof(info.hostname) - 1);
        memcpy(info.public_key, p->public_key, 32);
        ml->peer_cb(ml, &info, ml->peer_cb_data);
    }

    return idx;
}

static void remove_peer(microlink_t *ml, const ml_peer_update_t *update) {
    int idx = find_peer_by_key(ml, update->public_key);
    if (idx < 0) return;

    /* Remove from wireguard-lwip */
    if (ml->wg_netif && ml->peers[idx].wg_peer_index >= 0) {
        struct netif *netif = (struct netif *)ml->wg_netif;
        bool _wl = ml_lwip_lock();
        wireguardif_remove_peer(netif, (u8_t)ml->peers[idx].wg_peer_index);
        ml_lwip_unlock(_wl);
    }

    char ip_str[16];
    microlink_ip_to_str(ml->peers[idx].vpn_ip, ip_str);
    ESP_LOGI(TAG, "Peer removed: %s (%s)", ml->peers[idx].hostname, ip_str);

    ml->peers[idx].active = false;

    /* Compact peer_count */
    while (ml->peer_count > 0 && !ml->peers[ml->peer_count - 1].active) {
        ml->peer_count--;
    }
}

static void process_peer_updates(microlink_t *ml) {
    ml_peer_update_t *update;
    while (xQueueReceive(ml->peer_update_queue, &update, 0) == pdTRUE) {
        if (!update) continue;
        switch (update->action) {
        case ML_PEER_ADD:
            add_peer(ml, update);
            break;
        case ML_PEER_REMOVE:
            remove_peer(ml, update);
            break;
        case ML_PEER_UPDATE_ENDPOINT:
            /* Update endpoint/DERP for existing peer (delta patch) */
            {
                int idx = find_peer_by_key(ml, update->public_key);
                if (idx >= 0) {
                    ml_peer_t *p = &ml->peers[idx];
                    if (update->endpoint_count > 0) {
                        p->endpoint_count = update->endpoint_count;
                        for (int i = 0; i < update->endpoint_count && i < ML_MAX_ENDPOINTS; i++) {
                            p->endpoints[i].ip = update->endpoints[i].ip;
                            p->endpoints[i].port = update->endpoints[i].port;
                            p->endpoints[i].is_ipv6 = update->endpoints[i].is_ipv6;
                            memcpy(p->endpoints[i].ip6, update->endpoints[i].ip6, 16);
                        }
                    }
                    if (update->derp_region > 0) {
                        p->derp_region = update->derp_region;
                    }
                    ESP_LOGI(TAG, "Peer patched: %s (eps=%d derp=%d)",
                             p->hostname, p->endpoint_count, p->derp_region);
                }
            }
            break;
        }
        free(update);
    }
}

/* ============================================================================
 * DISCO Protocol
 * ========================================================================== */

/* Returns the probe slot the ping was registered in, or -1 */
static int disco_build_ping(microlink_t *ml, int peer_idx,
                            uint8_t *out, size_t *out_len) {
    ml_peer_t *p = &ml->peers[peer_idx];

    /* Plaintext: [type(1)][version(1)][txid(12)][nodekey(32)] = 46 bytes */
    uint8_t plaintext[46];
    plaintext[0] = DISCO_MSG_PING;
    plaintext[1] = 0;  /* version */

    /* Generate random transaction ID */
    uint8_t txid[DISCO_TXID_LEN];
    esp_fill_random(txid, DISCO_TXID_LEN);
    memcpy(plaintext + 2, txid, DISCO_TXID_LEN);
    memcpy(plaintext + 14, ml->wg_public_key, 32);

    /* Generate random nonce */
    uint8_t nonce[DISCO_NONCE_LEN];
    esp_fill_random(nonce, DISCO_NONCE_LEN);

    /* Encrypt with NaCl box: our disco private key -> peer's disco public key */
    uint8_t ciphertext[46 + NACL_BOX_MACBYTES];
    nacl_box(ciphertext, plaintext, sizeof(plaintext), nonce,
             p->disco_key, ml->disco_private_key);

    /* Build packet: magic(6) + our_disco_pubkey(32) + nonce(24) + ciphertext(62) = 124 bytes */
    size_t pos = 0;
    memcpy(out + pos, DISCO_MAGIC, 6); pos += 6;
    memcpy(out + pos, ml->disco_public_key, 32); pos += 32;
    memcpy(out + pos, nonce, DISCO_NONCE_LEN); pos += DISCO_NONCE_LEN;
    memcpy(out + pos, ciphertext, sizeof(ciphertext)); pos += sizeof(ciphertext);
    *out_len = pos;

    /* Track pending probe */
    for (int i = 0; i < MAX_PENDING_PROBES; i++) {
        if (!pending_probes[i].active) {
            memcpy(pending_probes[i].txid, txid, DISCO_TXID_LEN);
            pending_probes[i].peer_index = peer_idx;
            pending_probes[i].sent_ms = ml_get_time_ms();
            pending_probes[i].to_best = false;
            pending_probes[i].other_answered = false;
            pending_probes[i].active = true;
            ESP_LOGD(TAG, "Probe registered slot=%d peer=%s txid=%02x%02x%02x%02x",
                     i, p->hostname, txid[0], txid[1], txid[2], txid[3]);
            return i;
        }
    }
    ESP_LOGW(TAG, "DISCO probe table full (%d slots), pong will be unmatched",
             MAX_PENDING_PROBES);
    return -1;
}

static void disco_build_pong(microlink_t *ml, int peer_idx,
                               const uint8_t *txid,
                               const ml_rx_packet_t *ping,
                               uint8_t *out, size_t *out_len) {
    ml_peer_t *p = &ml->peers[peer_idx];
    const uint16_t src_port = ping->src_port;

    /* Plaintext: [type(1)][version(1)][txid(12)][src_addr(18)] = 32 bytes */
    /* src_addr: where the ping came from, 16-byte IPv6 (IPv4 as ::ffff:A.B.C.D)
     * + port (2 bytes big-endian) */
    uint8_t plaintext[32];
    plaintext[0] = DISCO_MSG_PONG;
    plaintext[1] = 0;
    memcpy(plaintext + 2, txid, DISCO_TXID_LEN);

    if (ping->src_is_v6) {
        memcpy(plaintext + 14, ping->src_ip6, 16);
    } else {
        /* IPv6-mapped IPv4: ::ffff:A.B.C.D */
        const uint32_t src_ip = ping->src_ip;
        memset(plaintext + 14, 0, 10);
        plaintext[24] = 0xff;
        plaintext[25] = 0xff;
        plaintext[26] = (src_ip >> 24) & 0xFF;
        plaintext[27] = (src_ip >> 16) & 0xFF;
        plaintext[28] = (src_ip >> 8) & 0xFF;
        plaintext[29] = src_ip & 0xFF;
    }
    plaintext[30] = (src_port >> 8) & 0xFF;
    plaintext[31] = src_port & 0xFF;

    /* Generate random nonce */
    uint8_t nonce[DISCO_NONCE_LEN];
    esp_fill_random(nonce, DISCO_NONCE_LEN);

    /* Encrypt */
    uint8_t ciphertext[32 + NACL_BOX_MACBYTES];
    nacl_box(ciphertext, plaintext, sizeof(plaintext), nonce,
             p->disco_key, ml->disco_private_key);

    /* Build packet */
    size_t pos = 0;
    memcpy(out + pos, DISCO_MAGIC, 6); pos += 6;
    memcpy(out + pos, ml->disco_public_key, 32); pos += 32;
    memcpy(out + pos, nonce, DISCO_NONCE_LEN); pos += DISCO_NONCE_LEN;
    memcpy(out + pos, ciphertext, sizeof(ciphertext)); pos += sizeof(ciphertext);
    *out_len = pos;
}

static void disco_send_ping_to_peer(microlink_t *ml, int peer_idx, bool force) {
    ml_peer_t *p = &ml->peers[peer_idx];
    uint64_t now = ml_get_time_ms();

    /* Rate limit: don't ping more often than DISCO_PING_INTERVAL_MS (skip if forced) */
    if (!force && now - p->last_ping_sent_ms < ML_DISCO_PING_INTERVAL_MS) {
        return;
    }

    uint8_t pkt[256];
    size_t pkt_len = 0;
    const int slot = disco_build_ping(ml, peer_idx, pkt, &pkt_len);

    if (pkt_len == 0) return;

    bool direct_sent = false;
    bool best_sent = false;

    /* If we have a known working direct path, send there FIRST.
     * This is critical for heartbeat pings to renew trust_until_ms.
     * A DERP pong would arrive with via_derp=true and NOT renew trust. */
    if (p->has_direct_path && peer_best_valid(p)) {
        disco_send_ep(ml, pkt, pkt_len, p->best_is_v6, p->best_ip, p->best_ip6, p->best_port);
        direct_sent = true;
        best_sent = true;
        if (slot >= 0) pending_probes[slot].to_best = true;
    }

    /* Also try direct UDP to all known endpoints from MapResponse, IPv4 on
     * disco_sock4 and IPv6 on disco_sock6 */
    {
        bool has_udp = disco_has_udp_path(ml);
        bool has_udp6 = disco_has_udp6(ml);
        for (int i = 0; i < p->endpoint_count; i++) {
            const bool v6 = p->endpoints[i].is_ipv6;
            if (v6 ? !has_udp6 : (!has_udp || p->endpoints[i].ip == 0)) continue;
            /* Skip the best path if it was just sent to. Only then: after the
             * direct path expires best_ip still holds it, and skipping it there
             * left the endpoint most likely to work again without a probe. */
            if (best_sent && peer_best_is(p, v6, p->endpoints[i].ip, p->endpoints[i].ip6,
                                          p->endpoints[i].port)) continue;
            int ret = disco_send_ep(ml, pkt, pkt_len, v6, p->endpoints[i].ip,
                                    p->endpoints[i].ip6, p->endpoints[i].port);
            if (!direct_sent) {  /* Log only first direct send per peer */
                char eb[64];
                ESP_LOGD(TAG, "  direct probe -> %s (%d eps, ret=%d)",
                         ep_fmt(v6, p->endpoints[i].ip, p->endpoints[i].ip6,
                                p->endpoints[i].port, eb, sizeof(eb)),
                         p->endpoint_count, ret);
            }
            direct_sent = true;
        }
        if (!has_udp && !has_udp6) {
            ESP_LOGW(TAG, "  no UDP path for %s (sock4=%d sock6=%d)", p->hostname,
                     ml->disco_sock4, ml->disco_sock6);
        } else if (!direct_sent && p->endpoint_count > 0) {
            ESP_LOGW(TAG, "  %s: %d eps but none usable", p->hostname, p->endpoint_count);
        }
    }

    /* Send via DERP as fallback (or always for initial probes).
     * Skip DERP for heartbeat pings when direct path is active to avoid
     * DERP pong stealing the probe match from the direct pong. */
    if (!p->has_direct_path || !direct_sent) {
        ml_derp_queue_send(ml, p->public_key, pkt, pkt_len);
        ESP_LOGD(TAG, "DISCO PING -> %s via DERP", p->hostname);
    } else {
        char eb[64];
        ESP_LOGD(TAG, "DISCO PING -> %s via direct %s", p->hostname,
                 ep_fmt(p->best_is_v6, p->best_ip, p->best_ip6, p->best_port, eb, sizeof(eb)));
    }

    p->last_ping_sent_ms = now;
}

static void process_disco_ping(microlink_t *ml, const ml_rx_packet_t *pkt,
                                 const uint8_t *sender_disco_key,
                                 const uint8_t *decrypted, size_t decrypted_len) {
    if (decrypted_len < 14) return;

    /* Extract txid from decrypted payload */
    const uint8_t *txid = decrypted + 2;

    /* Find peer by disco key */
    int peer_idx = find_peer_by_disco_key(ml, sender_disco_key);
    if (peer_idx < 0) {
        ESP_LOGW(TAG, "DISCO ping from unknown peer");
        return;
    }

    ml_peer_t *p = &ml->peers[peer_idx];

    ESP_LOGD(TAG, "DISCO PING from %s (via %s)",
             p->hostname, pkt->via_derp ? "DERP" : "direct");

    /* Build PONG */
    uint8_t pong[256];
    size_t pong_len = 0;
    disco_build_pong(ml, peer_idx, txid, pkt, pong, &pong_len);

    if (pong_len == 0) return;

    /* Send PONG via ALL paths for maximum reachability (matching v1 + tailscaled):
     * 1. Direct reply to PING source address (opens NAT hole)
     * 2. All known LAN endpoints (fastest path for same-network)
     * 3. DERP relay (guaranteed delivery) */

    bool direct_sent = false;

    /* 1. Direct reply to PING source (if it was direct UDP, IPv4 or IPv6) */
    if (pkt_src_valid(pkt)) {
        disco_send_ep(ml, pong, pong_len, pkt->src_is_v6, pkt->src_ip, pkt->src_ip6,
                      pkt->src_port);
        direct_sent = true;
    }

    /* 2. Send to ALL known LAN endpoints (same-network = fastest path) */
    if (disco_has_udp_path(ml)) {
        for (int i = 0; i < p->endpoint_count; i++) {
            if (p->endpoints[i].is_ipv6 || p->endpoints[i].ip == 0) continue;
            if (!is_lan_ip(p->endpoints[i].ip)) continue;
            /* Skip if this is the same as the ping source (already sent) */
            if (!pkt->src_is_v6 && p->endpoints[i].ip == pkt->src_ip &&
                p->endpoints[i].port == pkt->src_port) continue;

            disco_udp_sendto(ml, pong, pong_len, p->endpoints[i].ip, p->endpoints[i].port);
            direct_sent = true;
        }

        /* 2b. Also try public endpoints if no LAN worked */
        if (!direct_sent) {
            for (int i = 0; i < p->endpoint_count; i++) {
                if (p->endpoints[i].is_ipv6 || p->endpoints[i].ip == 0) continue;
                if (is_lan_ip(p->endpoints[i].ip)) continue;

                disco_udp_sendto(ml, pong, pong_len, p->endpoints[i].ip, p->endpoints[i].port);
                direct_sent = true;
                break;  /* Only try one public endpoint */
            }
        }
    }

    /* 3. ALWAYS send via DERP (guaranteed delivery, even if direct worked) */
    ml_derp_queue_send(ml, p->public_key, pong, pong_len);

    ESP_LOGD(TAG, "PONG sent to %s (direct=%s, DERP=yes)",
             p->hostname, direct_sent ? "yes" : "no");

    /* 4. Ping back to where a direct ping came from, if that is not already our
     * path (tailscaled does the same: a ping's source becomes a candidate).
     * The source can be an address the peer never advertised: macOS sends from
     * its current IPv6 temporary address while the endpoints it published may
     * name an older one, and a NAT may map the peer through a port it did not
     * list. Our pings only go to advertised endpoints, so without this the
     * path that just proved it works inbound never became ours. Only when it
     * would win over the current path (path_rank), once a second at most. */
    if (pkt_src_valid(pkt) && !ml_at_socket_is_ready()) {
        uint64_t now = ml_get_time_ms();
        bool better = !p->has_direct_path ||
                      path_rank(pkt->src_is_v6, pkt->src_ip) >
                      path_rank(p->best_is_v6, p->best_ip);
        if (better && now - p->last_reflex_ping_ms >= 1000) {
            p->last_reflex_ping_ms = now;
            uint8_t ping_pkt[256];
            size_t ping_len = 0;
            disco_build_ping(ml, peer_idx, ping_pkt, &ping_len);
            if (ping_len > 0) {
                int ret = disco_send_ep(ml, ping_pkt, ping_len, pkt->src_is_v6, pkt->src_ip,
                                        pkt->src_ip6, pkt->src_port);
                char eb[64];
                ESP_LOGI(TAG, "DISCO ping back to %.*s at %s (it pinged us from there, ret=%d)",
                         host_label_len(p->hostname), p->hostname,
                         ep_fmt(pkt->src_is_v6, pkt->src_ip, pkt->src_ip6, pkt->src_port,
                                eb, sizeof(eb)), ret);
            }
        }
    }
}

static void process_disco_pong(microlink_t *ml, const ml_rx_packet_t *pkt,
                                 const uint8_t *sender_disco_key,
                                 const uint8_t *decrypted, size_t decrypted_len) {
    if (decrypted_len < 14) return;

    const uint8_t *txid = decrypted + 2;
    uint64_t now = ml_get_time_ms();

    /* Match transaction ID */
    bool matched = false;
    for (int i = 0; i < MAX_PENDING_PROBES; i++) {
        if (!pending_probes[i].active) continue;
        if (memcmp(pending_probes[i].txid, txid, DISCO_TXID_LEN) != 0) continue;

        int peer_idx = pending_probes[i].peer_index;
        if (peer_idx < 0 || peer_idx >= ml->peer_count) {
            pending_probes[i].active = false;
            continue;
        }

        ml_peer_t *p = &ml->peers[peer_idx];
        uint64_t rtt_ms = now - pending_probes[i].sent_ms;

        ESP_LOGD(TAG, "DISCO PONG from %s: RTT=%llu ms (via %s)",
                 p->hostname, (unsigned long long)rtt_ms,
                 pkt->via_derp ? "DERP" : "direct");

        p->last_pong_recv_ms = now;

        /* If direct reply, update best path. Keep a working path rather than
         * flip between two that both answer (see path_rank): take this one if
         * there is no direct path, if it is the current one, if it is a better
         * kind, or if the current one missed ML_DISCO_BEST_MISSED_ROUNDS pings
         * in a row that another path answered. */
        bool take = false;
        bool same = false;
        if (pkt_src_valid(pkt)) {
            same = p->has_direct_path &&
                peer_best_is(p, pkt->src_is_v6, pkt->src_ip, pkt->src_ip6, pkt->src_port);
            take = !p->has_direct_path || same ||
                   path_rank(pkt->src_is_v6, pkt->src_ip) > path_rank(p->best_is_v6, p->best_ip) ||
                   p->best_missed >= ML_DISCO_BEST_MISSED_ROUNDS;
            if (!take) {
                pending_probes[i].other_answered = true;
                char eb[64];
                ESP_LOGD(TAG, "DISCO PONG from %s via %s: keeping current path", p->hostname,
                         ep_fmt(pkt->src_is_v6, pkt->src_ip, pkt->src_ip6, pkt->src_port,
                                eb, sizeof(eb)));
            }
        }
        if (take) {
            char eb[64];
            ep_fmt(pkt->src_is_v6, pkt->src_ip, pkt->src_ip6, pkt->src_port, eb, sizeof(eb));
            /* One INFO line per change of path; renewals and the WireGuard
             * side of a change are DEBUG (the board copies INFO lines into the
             * in-memory log behind /api/wifi/log) */
            if (!p->has_direct_path) {
                ESP_LOGI(TAG, "Direct path to %.*s: %s (RTT %llu ms)",
                         host_label_len(p->hostname), p->hostname, eb, (unsigned long long)rtt_ms);
            } else if (!same) {
                /* Most telling first: the board's in-memory log cuts lines */
                char ob[64];
                ESP_LOGI(TAG, "Direct path to %.*s: %s (%s; was %s), RTT %llu ms",
                         host_label_len(p->hostname), p->hostname, eb,
                         p->best_missed >= ML_DISCO_BEST_MISSED_ROUNDS ? "old one stopped answering"
                                                                        : "ranks higher",
                         ep_fmt(p->best_is_v6, p->best_ip, p->best_ip6, p->best_port, ob, sizeof(ob)),
                         (unsigned long long)rtt_ms);
            }
            p->best_is_v6 = pkt->src_is_v6;
            p->best_ip = pkt->src_is_v6 ? 0 : pkt->src_ip;
            if (pkt->src_is_v6) memcpy(p->best_ip6, pkt->src_ip6, 16);
            p->best_port = pkt->src_port;
            p->best_pong_ms = now;
            p->best_missed = 0;
            p->has_direct_path = true;
            p->trust_until_ms = now + ML_DISCO_TRUST_DURATION_MS;

            /* Update WireGuard endpoint to direct path.
             * Always update the stored endpoint. Only force a handshake if we
             * already have an active WG session (peer has us in their config).
             * For idle peers, the next incoming initiation will use this endpoint. */
            if (ml->wg_netif && p->wg_peer_index >= 0) {
                struct netif *netif = (struct netif *)ml->wg_netif;
                ip_addr_t ep_ip;
                ep_to_ipaddr(pkt->src_is_v6, pkt->src_ip, pkt->src_ip6, &ep_ip);
                wireguardif_update_endpoint(netif, (u8_t)p->wg_peer_index,
                                             &ep_ip, pkt->src_port);

                /* With an active WG session, move it to the new endpoint if it
                 * changed (no handshake: the keys do not depend on the path) */
                ip_addr_t cur_ip;
                u16_t cur_port;
                err_t is_up = wireguardif_peer_is_up(netif, (u8_t)p->wg_peer_index,
                                                       &cur_ip, &cur_port);
                if (is_up == ERR_OK) {
                    /* Check if endpoint actually changed (also across families) */
                    if (!ip_addr_eq(&cur_ip, &ep_ip) || cur_port != pkt->src_port) {
                        /* The session works on any path: move it, no new handshake */
                        { bool _wl = ml_lwip_lock(); wireguardif_set_path(netif, (u8_t)p->wg_peer_index, &ep_ip, pkt->src_port); ml_lwip_unlock(_wl); }
                        /* With the path unchanged, WireGuard had followed the
                         * peer's packets to another of its addresses
                         * (update_peer_addr): a peer such as tailscaled picks
                         * its own path and may send on one we do not use. Both
                         * work; this puts ours back every heartbeat, which at
                         * INFO filled the in-memory log while it lasted. */
                        if (same) {
                            ESP_LOGD(TAG, "WG endpoint back to %s for %s (had followed the peer's packets)",
                                     eb, p->hostname);
                        } else {
                            ESP_LOGD(TAG, "WG endpoint SWITCHED to direct: %s for %s", eb, p->hostname);
                        }
                    }
                } else {
                    if (same) {
                        ESP_LOGD(TAG, "WG endpoint stored (no session): %s for %s", eb, p->hostname);
                    } else {
                        ESP_LOGI(TAG, "WG endpoint stored (no session): %s for %s", eb, p->hostname);
                    }
                    /* First direct path discovery — send a one-shot handshake
                     * via direct UDP. Do NOT use wireguardif_connect() which
                     * sets peer->active=true and causes infinite handshake
                     * retries (every 5s) when the peer has us trimmed.
                     * Instead, just fire a single handshake init. If the peer
                     * has us configured, it will respond and establish session.
                     * If not, we stop and wait for them to initiate. */
                    if (!p->tried_initial_handshake) {
                        p->tried_initial_handshake = true;
                        /* Store endpoint so wireguardif_connect sends to it */
                        wireguardif_update_endpoint(netif, (u8_t)p->wg_peer_index,
                                                     &ep_ip, pkt->src_port);
                        /* Fire one handshake init but don't leave peer active.
                         * wireguardif_connect sets active=true internally, so
                         * we immediately clear it after to prevent retries. */
                        { bool _wl = ml_lwip_lock(); wireguardif_connect(netif, (u8_t)p->wg_peer_index); ml_lwip_unlock(_wl); }
                        /* Clear active to prevent infinite retry loop.
                         * If handshake succeeds, the response handler will
                         * establish the session regardless of active flag. */
                        {
                            struct wireguard_device *dev = (struct wireguard_device *)netif->state;
                            if (dev && p->wg_peer_index < WIREGUARD_MAX_PEERS) {
                                dev->peers[p->wg_peer_index].active = false;
                            }
                        }
                        ESP_LOGI(TAG, "WG one-shot handshake to %s (first direct path)", p->hostname);
                    }
                }
            }
        }

        /* Free the slot once a direct pong set the path. A DERP pong, or one
         * from a path kept out above, leaves it for another answer to the same
         * ping: one ping goes to every endpoint and to DERP, and when the first
         * answer consumed it, a DERP pong that beat the direct one hid the
         * direct path, and a lower-ranked path's pong hid the best path's
         * (which then stopped renewing trust). Unanswered slots expire after
         * ML_DISCO_PING_TIMEOUT_MS as before; on expiry, other_answered counts
         * toward best_missed. */
        if (take) pending_probes[i].active = false;
        matched = true;
        break;
    }

    if (!matched) {
        /* Find peer by disco key for logging */
        int peer_idx = find_peer_by_disco_key(ml, sender_disco_key);
        const char *name = peer_idx >= 0 ? ml->peers[peer_idx].hostname : "?";
        int active_count = 0;
        for (int i = 0; i < MAX_PENDING_PROBES; i++) {
            if (pending_probes[i].active) active_count++;
        }
        ESP_LOGD(TAG, "DISCO PONG unmatched from %s (via %s) txid=%02x%02x%02x%02x, active_probes=%d",
                 name, pkt->via_derp ? "DERP" : "direct",
                 txid[0], txid[1], txid[2], txid[3], active_count);
    }
}

static void process_disco_packet(microlink_t *ml, const ml_rx_packet_t *pkt) {
    if (pkt->len < 62) return;  /* magic(6) + key(32) + nonce(24) = 62 minimum */

    /* Verify DISCO magic */
    if (memcmp(pkt->data, DISCO_MAGIC, 6) != 0) return;

    ESP_LOGD(TAG, "DISCO RX: %d bytes via %s, disco_key=%02x%02x%02x%02x",
             (int)pkt->len, pkt->via_derp ? "DERP" : "direct",
             pkt->data[6], pkt->data[7], pkt->data[8], pkt->data[9]);

    /* Extract sender's disco public key */
    const uint8_t *sender_disco_key = pkt->data + 6;

    /* Only peers' messages are handled below, so do not pay for the X25519
     * in nacl_box_open on anyone else's (tailscaled drops unknown disco keys
     * before any crypto too). The IPv6 socket is reachable from the whole
     * internet wherever the router does not filter inbound IPv6. */
    if (find_peer_by_disco_key(ml, sender_disco_key) < 0) {
        ESP_LOGD(TAG, "DISCO from unknown disco key %02x%02x%02x%02x, dropped",
                 sender_disco_key[0], sender_disco_key[1], sender_disco_key[2],
                 sender_disco_key[3]);
        return;
    }

    /* Extract nonce */
    const uint8_t *nonce = pkt->data + 38;

    /* Decrypt ciphertext */
    const uint8_t *ciphertext = pkt->data + 62;
    size_t ciphertext_len = pkt->len - 62;

    if (ciphertext_len < NACL_BOX_MACBYTES) return;

    size_t plaintext_len = ciphertext_len - NACL_BOX_MACBYTES;
    uint8_t *plaintext = malloc(plaintext_len);
    if (!plaintext) return;

    if (nacl_box_open(plaintext, ciphertext, ciphertext_len, nonce,
                      sender_disco_key, ml->disco_private_key) != 0) {
        ESP_LOGW(TAG, "DISCO decrypt failed");
        free(plaintext);
        return;
    }

    if (plaintext_len < 2) {
        free(plaintext);
        return;
    }

    uint8_t msg_type = plaintext[0];
    switch (msg_type) {
    case DISCO_MSG_PING:
        process_disco_ping(ml, pkt, sender_disco_key, plaintext, plaintext_len);
        break;
    case DISCO_MSG_PONG:
        process_disco_pong(ml, pkt, sender_disco_key, plaintext, plaintext_len);
        break;
    case DISCO_MSG_CALL_ME_MAYBE:
        {
            /* CallMeMaybe: after type(1)+version(1), payload is N x 18-byte entries
             * Each entry: 16-byte IP (IPv6 or IPv4-mapped) + 2-byte port (big-endian) */
            int peer_idx = find_peer_by_disco_key(ml, sender_disco_key);
            if (peer_idx < 0) {
                ESP_LOGW(TAG, "CallMeMaybe from unknown peer");
                break;
            }

            const uint8_t *ep_data = plaintext + 2;
            size_t ep_data_len = plaintext_len - 2;
            int ep_count = ep_data_len / 18;

            ESP_LOGD(TAG, "CallMeMaybe from %s: %d endpoints (udp_path=%d, at_sock=%d)",
                     ml->peers[peer_idx].hostname, ep_count,
                     disco_has_udp_path(ml), ml_at_socket_is_ready());

            /* Reply with our own CallMeMaybe (bidirectional NAT traversal).
             * Skip on cellular: our endpoints are behind CGNAT and unreachable. */
            if (!ml_at_socket_is_ready()) {
                disco_send_call_me_maybe(ml, peer_idx);
            }

            /* Probe each endpoint with a DISCO ping: IPv4-mapped entries on
             * disco_sock4, global IPv6 ones on disco_sock6. One ping (one probe
             * slot) for all of them, like disco_send_ping_to_peer: a slot per
             * entry let one CallMeMaybe from a phone fill half the table.
             * Skip on cellular: direct UDP impossible, saves TX queue capacity. */
            uint8_t ping_pkt[256];
            size_t ping_len = 0;
            int cmm_slot = -1;
            const ml_peer_t *cp = &ml->peers[peer_idx];
            for (int i = 0; !ml_at_socket_is_ready() && i < ep_count && i < ML_MAX_ENDPOINTS; i++) {
                const uint8_t *entry = ep_data + (i * 18);
                uint16_t port = (entry[16] << 8) | entry[17];

                /* Check for IPv4-mapped IPv6: ::ffff:A.B.C.D */
                bool is_v4_mapped = true;
                for (int j = 0; j < 10; j++) {
                    if (entry[j] != 0) { is_v4_mapped = false; break; }
                }
                if (entry[10] != 0xff || entry[11] != 0xff) is_v4_mapped = false;

                ESP_LOGD(TAG, "  CMM ep[%d]: v4mapped=%d port=%d bytes=%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x%02x",
                         i, is_v4_mapped, port,
                         entry[0], entry[1], entry[2], entry[3],
                         entry[4], entry[5], entry[6], entry[7],
                         entry[8], entry[9], entry[10], entry[11],
                         entry[12], entry[13], entry[14], entry[15]);

                if (port == 0) continue;
                const bool v6 = !is_v4_mapped;
                if (v6 ? (!ml_ip6_is_global(entry) || !disco_has_udp6(ml))
                       : !disco_has_udp_path(ml)) {
                    continue;
                }

                uint32_t ip = v6 ? 0 : (((uint32_t)entry[12] << 24) |
                                        ((uint32_t)entry[13] << 16) |
                                        ((uint32_t)entry[14] << 8) |
                                        (uint32_t)entry[15]);

                /* Send DISCO ping to this endpoint */
                if (ping_len == 0) cmm_slot = disco_build_ping(ml, peer_idx, ping_pkt, &ping_len);
                if (ping_len > 0) {
                    if (cmm_slot >= 0 && cp->has_direct_path && peer_best_is(cp, v6, ip, entry, port)) {
                        pending_probes[cmm_slot].to_best = true;
                    }
                    int ret = disco_send_ep(ml, ping_pkt, ping_len, v6, ip, entry, port);
                    char eb[64];
                    ESP_LOGD(TAG, "CMM probe -> %s (%d bytes, ret=%d)",
                             ep_fmt(v6, ip, entry, port, eb, sizeof(eb)), (int)ping_len, ret);
                }
            }

            /* Also force-ping peer's known endpoints from MapResponse */
            disco_send_ping_to_peer(ml, peer_idx, true);
        }
        break;
    default:
        ESP_LOGW(TAG, "Unknown DISCO message type: 0x%02x", msg_type);
        break;
    }

    free(plaintext);
    /* pkt->data is freed by the caller */
}

/* ============================================================================
 * WireGuard Packet Processing
 * ========================================================================== */

static void process_wg_packet(microlink_t *ml, const ml_rx_packet_t *pkt) {
    ESP_LOGD(TAG, "WG RX: %d bytes, via_derp=%d, type=%d, from=%02x%02x%02x%02x",
             (int)pkt->len, pkt->via_derp,
             pkt->len >= 4 ? pkt->data[0] : -1,
             pkt->src_pubkey[0], pkt->src_pubkey[1], pkt->src_pubkey[2], pkt->src_pubkey[3]);
    if (!ml->wg_netif) {
        free(pkt->data);
        return;
    }

    struct netif *netif = (struct netif *)ml->wg_netif;
    void *device = netif->state;
    if (!device) {
        free(pkt->data);
        return;
    }

    /* Allocate PBUF_RAM and copy data so the pbuf OWNS its data.
     * This is required because wireguardif decrypts in-place and then
     * calls ip_input → tcpip_input which posts to the TCPIP thread.
     * With PBUF_REF the backing data would be freed before the TCPIP
     * thread processes the packet. */
    struct pbuf *p = pbuf_alloc(PBUF_RAW, pkt->len, PBUF_RAM);
    if (!p) {
        free(pkt->data);
        return;
    }
    pbuf_take(p, pkt->data, pkt->len);
    free(pkt->data);  /* Original data no longer needed — pbuf has its own copy */

    /* Build source address (wireguard-lwip roams the peer to it once the
     * packet authenticates, IPv4 or IPv6 alike) */
    ip_addr_t addr;
    if (pkt->via_derp) {
        ip_addr_set_any(false, &addr);
    } else {
        ep_to_ipaddr(pkt->src_is_v6, pkt->src_ip, pkt->src_ip6, &addr);
    }

    /* Call WG RX handler — pbuf is PBUF_RAM so data survives async delivery.
     * Decrypt may answer a handshake via the raw-udp output cb, and the packet
     * is injected with tcpip_input, so hold the core lock across it. */
    bool _wl = ml_lwip_lock();
    wireguardif_network_rx(device, NULL, p, &addr, pkt->src_port);
    ml_lwip_unlock(_wl);
}

/* ============================================================================
 * SendCallMeMaybe (client-initiated NAT traversal)
 *
 * Sends our local endpoints (LAN + STUN) to a peer via DERP, telling them
 * "connect to me at these addresses". Peer will then initiate WireGuard
 * handshakes to each endpoint, bypassing NAT asymmetry.
 *
 * Reference: tailscale/wgengine/magicsock/magicsock.go (sendCallMeMaybe)
 * ========================================================================== */

int ml_local_ipv4s(uint32_t *out, int max)
{
    int n = 0;
    esp_netif_t *it = NULL;
    while (n < max && (it = esp_netif_next_unsafe(it)) != NULL) {
        esp_netif_ip_info_t ip;
        if (!esp_netif_is_netif_up(it) || esp_netif_get_ip_info(it, &ip) != ESP_OK || ip.ip.addr == 0) {
            continue;
        }
        uint32_t a = ntohl(ip.ip.addr);
        if ((a >> 24) == 127) {
            continue;
        }
        out[n++] = a;
    }
    return n;
}

int ml_local_ipv6s(uint8_t (*out)[16], int max)
{
    int n = 0;
    esp_netif_t *it = NULL;
    while (n < max && (it = esp_netif_next_unsafe(it)) != NULL) {
        if (!esp_netif_is_netif_up(it)) continue;
        esp_ip6_addr_t a[CONFIG_LWIP_IPV6_NUM_ADDRESSES];
        /* Preferred only: not while duplicate detection still runs, nor once
         * deprecated (the prefix is going away) */
        int c = esp_netif_get_all_preferred_ip6(it, a);
        for (int i = 0; i < c && n < max; i++) {
            const uint8_t *b = (const uint8_t *)a[i].addr;   /* network byte order */
            if (!ml_ip6_is_global(b)) continue;
            bool dup = false;
            for (int k = 0; k < n && !dup; k++) dup = memcmp(out[k], b, 16) == 0;
            if (!dup) memcpy(out[n++], b, 16);
        }
    }
    return n;
}

static void disco_send_call_me_maybe(microlink_t *ml, int peer_idx) {
    ml_peer_t *p = &ml->peers[peer_idx];

    /* Two microlink peers answer each CallMeMaybe with their own: without a
     * limit they bounce one every DERP round trip and flood the probe table. */
    uint64_t now_ms = ml_get_time_ms();
    if (p->last_cmm_ms && now_ms - p->last_cmm_ms < 5000) {
        return;
    }
    p->last_cmm_ms = now_ms;

    /* Build plaintext: [type(1)][version(1)][endpoints(N * 18)]
     * Up to 2 LAN IPv4 + 1 STUN IPv4 + 5 global IPv6 */
    uint8_t plaintext[2 + 8 * 18];
    int pt_len = 0;
    int ep_count = 0;

    plaintext[pt_len++] = DISCO_MSG_CALL_ME_MAYBE;
    plaintext[pt_len++] = 0;  /* version */

    /* 1. Local LAN IP endpoints (critical for same-network peers): every
     * interface that is up, so a board on Ethernet and Wi-Fi is reachable on both. */
    uint32_t lan_ips[2];
    int lan_n = ml_local_ipv4s(lan_ips, 2);
    for (int li = 0; li < lan_n; li++) {
        {
            uint32_t local_ip = lan_ips[li];
            uint16_t local_port = ml->disco_local_port;

            if (local_port > 0) {
                /* IPv6-mapped IPv4: ::ffff:A.B.C.D */
                memset(plaintext + pt_len, 0, 10); pt_len += 10;
                plaintext[pt_len++] = 0xff;
                plaintext[pt_len++] = 0xff;
                plaintext[pt_len++] = (local_ip >> 24) & 0xFF;
                plaintext[pt_len++] = (local_ip >> 16) & 0xFF;
                plaintext[pt_len++] = (local_ip >> 8) & 0xFF;
                plaintext[pt_len++] = local_ip & 0xFF;
                plaintext[pt_len++] = (local_port >> 8) & 0xFF;
                plaintext[pt_len++] = local_port & 0xFF;
                ep_count++;

                ESP_LOGD(TAG, "CMM endpoint: LAN %lu.%lu.%lu.%lu:%u",
                         (unsigned long)((local_ip >> 24) & 0xFF),
                         (unsigned long)((local_ip >> 16) & 0xFF),
                         (unsigned long)((local_ip >> 8) & 0xFF),
                         (unsigned long)(local_ip & 0xFF), local_port);
            }
        }
    }

    /* 2. STUN public endpoint (for cross-NAT peers) */
    if (ml->stun_public_ip != 0) {
        uint32_t pub_ip = ml->stun_public_ip;
        uint16_t pub_port = (ml->stun_public_port != 0) ? ml->stun_public_port : ml->disco_local_port;

        memset(plaintext + pt_len, 0, 10); pt_len += 10;
        plaintext[pt_len++] = 0xff;
        plaintext[pt_len++] = 0xff;
        plaintext[pt_len++] = (pub_ip >> 24) & 0xFF;
        plaintext[pt_len++] = (pub_ip >> 16) & 0xFF;
        plaintext[pt_len++] = (pub_ip >> 8) & 0xFF;
        plaintext[pt_len++] = pub_ip & 0xFF;
        plaintext[pt_len++] = (pub_port >> 8) & 0xFF;
        plaintext[pt_len++] = pub_port & 0xFF;
        ep_count++;

        ESP_LOGD(TAG, "CMM endpoint: STUN %lu.%lu.%lu.%lu:%u",
                 (unsigned long)((pub_ip >> 24) & 0xFF),
                 (unsigned long)((pub_ip >> 16) & 0xFF),
                 (unsigned long)((pub_ip >> 8) & 0xFF),
                 (unsigned long)(pub_ip & 0xFF), pub_port);
    }

    /* 3. Global IPv6 of our interfaces, on disco_sock6's port. No NAT in front
     * of them, so this is where a peer on another network can reach us
     * directly when the IPv4 NATs on both ends are symmetric. */
    int ep6_count = 0;
    if (ml->disco_local_port6 != 0) {
        uint8_t v6s[5][16];
        int n6 = ml_local_ipv6s(v6s, 5);
        for (int k = 0; k < n6 && ep_count < 8; k++) {
            memcpy(plaintext + pt_len, v6s[k], 16); pt_len += 16;
            plaintext[pt_len++] = (ml->disco_local_port6 >> 8) & 0xFF;
            plaintext[pt_len++] = ml->disco_local_port6 & 0xFF;
            ep_count++;
            ep6_count++;
            char eb[64];
            ESP_LOGD(TAG, "CMM endpoint: IPv6 %s",
                     ep_fmt(true, 0, v6s[k], ml->disco_local_port6, eb, sizeof(eb)));
        }
    }

    if (ep_count == 0) {
        ESP_LOGW(TAG, "CMM: no endpoints available for %s", p->hostname);
        return;
    }

    /* Encrypt with NaCl box */
    uint8_t nonce[DISCO_NONCE_LEN];
    esp_fill_random(nonce, DISCO_NONCE_LEN);

    uint8_t ciphertext[sizeof(plaintext) + NACL_BOX_MACBYTES];
    nacl_box(ciphertext, plaintext, pt_len, nonce,
             p->disco_key, ml->disco_private_key);

    /* Build packet: magic(6) + disco_pubkey(32) + nonce(24) + ciphertext */
    uint8_t pkt[256];
    size_t pos = 0;
    memcpy(pkt + pos, DISCO_MAGIC, 6); pos += 6;
    memcpy(pkt + pos, ml->disco_public_key, 32); pos += 32;
    memcpy(pkt + pos, nonce, DISCO_NONCE_LEN); pos += DISCO_NONCE_LEN;
    size_t ct_len = pt_len + NACL_BOX_MACBYTES;
    memcpy(pkt + pos, ciphertext, ct_len); pos += ct_len;

    /* Send via DERP */
    esp_err_t err = ml_derp_queue_send(ml, p->public_key, pkt, pos);
    if (err == ESP_OK) {
        /* At INFO only when the endpoints we announce change: every peer gets
         * a CallMeMaybe about once a minute (tailscaled's upgrade round
         * prompts it), and one INFO line each was half of the in-memory log
         * the board keeps (kvm_wifi.c), pushing everything else out of it. */
        static uint32_t s_last_eps_hash;
        uint32_t h = 2166136261u;  /* FNV-1a over the endpoint entries */
        for (int k = 2; k < pt_len; k++) h = (h ^ plaintext[k]) * 16777619u;
        if (h != s_last_eps_hash) {
            s_last_eps_hash = h;
            static const uint8_t v4_prefix[12] = { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff };
            char list[160];
            size_t ll = 0;
            list[0] = '\0';
            for (int k = 0; k < ep_count && ll < sizeof(list); k++) {
                const uint8_t *e = plaintext + 2 + k * 18;
                const uint16_t eport = (uint16_t)((e[16] << 8) | e[17]);
                const bool v4 = memcmp(e, v4_prefix, sizeof(v4_prefix)) == 0;
                const uint32_t eip = v4 ? ((uint32_t)e[12] << 24 | (uint32_t)e[13] << 16 |
                                           (uint32_t)e[14] << 8 | (uint32_t)e[15]) : 0;
                char eb[64];
                int w = snprintf(list + ll, sizeof(list) - ll, "%s%s", k ? " " : "",
                                 ep_fmt(!v4, eip, e, eport, eb, sizeof(eb)));
                if (w < 0) break;
                ll += (size_t)w;
            }
            ESP_LOGI(TAG, "CallMeMaybe endpoints now %d (%d IPv6): %s", ep_count, ep6_count, list);
        } else {
            ESP_LOGD(TAG, "CallMeMaybe sent to %s (%d endpoints, %d IPv6)", p->hostname,
                     ep_count, ep6_count);
        }
    } else {
        ESP_LOGW(TAG, "CallMeMaybe send failed for %s: %d", p->hostname, err);
    }
}

/* Public wrapper for UDP API to trigger CallMeMaybe.
 * Skip on cellular: our endpoints are behind CGNAT and unreachable. */
void ml_wg_mgr_send_cmm(microlink_t *ml, uint32_t peer_vpn_ip) {
    if (ml_at_socket_is_ready()) return;  /* cellular: CMM useless */
    int idx = find_peer_by_ip(ml, peer_vpn_ip);
    if (idx >= 0) {
        disco_send_call_me_maybe(ml, idx);
    }
}

/* On-demand WG handshake trigger (called from TCP/UDP API when session needed).
 *
 * Dual-path strategy:
 * 1. DERP: Always send via DERP relay (reliable, works through all NATs)
 * 2. Direct: If DISCO has discovered a direct endpoint, ALSO send the
 *    handshake init directly to the peer's UDP port. This is critical
 *    because the direct path hits magicsock's receiveIPv4() handler which
 *    calls noteRecvActivity() → maybeReconfigWireguardLocked() to re-add
 *    trimmed peers to wireguard-go. The DERP path alone does NOT trigger
 *    this re-add for WG handshake packets, so idle peers silently drop
 *    DERP-only handshake inits.
 *
 * The direct handshake arrives at the peer's magicsock UDP socket, wakes
 * the lazy peer, and wireguard-go processes the init and responds. */
esp_err_t ml_wg_mgr_trigger_handshake(microlink_t *ml, uint32_t dest_vpn_ip) {
    if (!ml || !ml->wg_netif) return ESP_ERR_INVALID_STATE;

    int idx = find_peer_by_ip(ml, dest_vpn_ip);
    if (idx < 0) return ESP_ERR_NOT_FOUND;

    ml_peer_t *p = &ml->peers[idx];
    if (p->wg_peer_index < 0) return ESP_ERR_INVALID_STATE;

    struct netif *netif = (struct netif *)ml->wg_netif;

    /* Don't destroy an existing valid session */
    err_t is_up = wireguardif_peer_is_up(netif, (u8_t)p->wg_peer_index, NULL, NULL);
    if (is_up == ERR_OK) return ESP_OK;

    /* Path 1: DERP (reliable fallback) */
    wireguardif_connect_derp(netif, (u8_t)p->wg_peer_index);
    ESP_LOGI(TAG, "WG handshake triggered (DERP) to %s", p->hostname);

    /* Path 2: Direct UDP (if DISCO currently trusts a direct endpoint).
     * This wakes the peer's magicsock via receiveIPv4 → noteRecvActivity.
     * Set connect_ip first, then call wireguardif_connect which copies
     * connect_ip → ip and starts a second handshake to the direct endpoint.
     * best_ip outlives the trust window, so without has_direct_path this would
     * put an expired endpoint back as the data path. */
    if (p->has_direct_path && peer_best_valid(p)) {
        ip_addr_t ep_ip;
        ep_to_ipaddr(p->best_is_v6, p->best_ip, p->best_ip6, &ep_ip);
        wireguardif_update_endpoint(netif, (u8_t)p->wg_peer_index,
                                     &ep_ip, p->best_port);
        { bool _wl = ml_lwip_lock(); wireguardif_connect(netif, (u8_t)p->wg_peer_index); ml_lwip_unlock(_wl); }
        char eb[64];
        ESP_LOGI(TAG, "WG handshake triggered (direct) to %s at %s", p->hostname,
                 ep_fmt(p->best_is_v6, p->best_ip, p->best_ip6, p->best_port, eb, sizeof(eb)));
    }

    return ESP_OK;
}

bool ml_wg_mgr_peer_is_up(microlink_t *ml, uint32_t vpn_ip) {
    if (!ml || !ml->wg_netif) return false;
    int idx = find_peer_by_ip(ml, vpn_ip);
    if (idx < 0) return false;
    ml_peer_t *p = &ml->peers[idx];
    if (p->wg_peer_index < 0) return false;
    struct netif *netif = (struct netif *)ml->wg_netif;
    ip_addr_t cur_ip;
    u16_t cur_port;
    bool up = wireguardif_peer_is_up(netif, (u8_t)p->wg_peer_index, &cur_ip, &cur_port) == ERR_OK;
    if (up) {
        /* Verify WG internal peer key matches our DISCO peer */
        struct wireguard_device *dev = (struct wireguard_device *)netif->state;
        if (dev && p->wg_peer_index < WIREGUARD_MAX_PEERS) {
            struct wireguard_peer *wp = &dev->peers[p->wg_peer_index];
            bool key_match = (memcmp(wp->public_key, p->public_key, 32) == 0);
            ESP_LOGI(TAG, "WG peer UP: %s wg_idx=%d ep=%s:%u key=%02x%02x%02x%02x %s",
                     p->hostname, p->wg_peer_index,
                     ip_addr_isany(&cur_ip) ? "DERP" : ipaddr_ntoa(&cur_ip),
                     cur_port,
                     wp->public_key[0], wp->public_key[1],
                     wp->public_key[2], wp->public_key[3],
                     key_match ? "KEY_OK" : "KEY_MISMATCH!");
        }
    }
    return up;
}

void ml_wg_mgr_update_transport(microlink_t *ml) {
#if CONFIG_ML_ENABLE_CELLULAR
    if (!ml || !ml->wg_netif) return;
    struct netif *netif = (struct netif *)ml->wg_netif;
    bool at_ready = ml_at_socket_is_ready();
    wireguardif_force_derp_output(netif, at_ready);
    ESP_LOGI(TAG, "WG transport updated: force_derp=%d (%s)",
             at_ready, at_ready ? "AT socket" : "PPP/WiFi");
#else
    (void)ml;
#endif
}

/* ============================================================================
 * Periodic DISCO probing (rate-limited per tailscaled timing)
 * ========================================================================== */

/* Max upgrade probes per call to spread DISCO load across ticks.
 * With 16 allowed peers: full probe cycle = 8 ticks × 1s = 8s,
 * well within the 15s upgrade interval. */
#define DISCO_PROBES_PER_TICK 2

static int disco_probe_start_idx = 0;

static void disco_periodic_probes(microlink_t *ml) {
    uint64_t now = ml_get_time_ms();
    int upgrade_probes_sent = 0;

    /* Rotate start index so we don't always process peers in the same order */
    int start = disco_probe_start_idx;
    if (start >= ml->peer_count) start = 0;

    for (int n = 0; n < ml->peer_count; n++) {
        int i = (start + n) % ml->peer_count;
        ml_peer_t *p = &ml->peers[i];
        if (!p->active) continue;

        /* Peer allowlist filter: check early so we can skip expensive work.
         * Inbound DISCO pings from any peer are still answered (don't break remote). */
        bool peer_allowed = ml_config_peer_is_allowed(
            ml->config_httpd, p->vpn_ip);

        /* Check if direct path trust has expired (always runs, not throttled) */
        if (p->has_direct_path && now > p->trust_until_ms) {
            ESP_LOGI(TAG, "Direct path to %s expired, reverting to DERP", p->hostname);
            p->has_direct_path = false;
            p->best_missed = 0;

            forget_direct_endpoint(ml, p);

            /* Only re-probe for allowed peers.
             * Non-allowed peers just get their state cleaned above. */
            if (peer_allowed) {
                /* Force-ping to try re-establishing direct path (WiFi only) */
                if (!ml_at_socket_is_ready()) {
                    disco_send_ping_to_peer(ml, i, true);
                }
            }
        }

        if (!peer_allowed) continue;

        /* Probe for direct path upgrade (every UPGRADE_INTERVAL when on DERP).
         * Skip on cellular: direct paths impossible through carrier-grade NAT.
         * Throttled to DISCO_PROBES_PER_TICK to spread load and reduce jitter. */
        if (!ml_at_socket_is_ready() && !p->has_direct_path &&
            now - p->last_upgrade_ms > ML_DISCO_UPGRADE_INTERVAL_MS) {
            if (upgrade_probes_sent < DISCO_PROBES_PER_TICK) {
                disco_send_ping_to_peer(ml, i, false);
                p->last_upgrade_ms = now;
                upgrade_probes_sent++;
            }
        }

        /* Heartbeat on active direct paths (every HEARTBEAT interval).
         * MUST use force=true because HEARTBEAT_MS (3s) < PING_INTERVAL_MS (5s),
         * so the rate limiter would always block heartbeat pings.
         * Heartbeats are NEVER throttled — they're time-critical for trust_until_ms. */
        if (p->has_direct_path &&
            now - p->last_ping_sent_ms > ml->t_disco_heartbeat_ms) {
            disco_send_ping_to_peer(ml, i, true);
        }
    }

    /* Advance rotating start index for next call */
    disco_probe_start_idx = (start + DISCO_PROBES_PER_TICK) % (ml->peer_count > 0 ? ml->peer_count : 1);

    /* Expire old pending probes.
     * MUST refresh 'now' because disco_send_ping_to_peer() above may have
     * registered probes with sent_ms NEWER than our stale 'now' from the top
     * of this function. Without refresh, now - sent_ms underflows to ~UINT64_MAX
     * which is always > PING_TIMEOUT_MS, causing immediate false expiry. */
    now = ml_get_time_ms();
    for (int i = 0; i < MAX_PENDING_PROBES; i++) {
        disco_probe_t *pr = &pending_probes[i];
        if (!pr->active || now - pr->sent_ms <= ML_DISCO_PING_TIMEOUT_MS) continue;
        pr->active = false;

        /* A ping that went to the current path, that another path answered
         * and the current one did not (its answer would have freed the slot):
         * one round it missed. Pings nobody answered (a phone asleep) do not
         * count, nor ones sent before the current path last answered
         * (best_pong_ms) or took over. */
        if (pr->to_best && pr->other_answered &&
            pr->peer_index >= 0 && pr->peer_index < ml->peer_count) {
            ml_peer_t *p = &ml->peers[pr->peer_index];
            if (p->has_direct_path && pr->sent_ms > p->best_pong_ms && p->best_missed < UINT8_MAX) {
                p->best_missed++;
                ESP_LOGD(TAG, "%s: current path missed a ping another path answered (%u in a row)",
                         p->hostname, (unsigned)p->best_missed);
            }
        }
    }
}

/* ============================================================================
 * WG Manager Task
 * ========================================================================== */

/* Decrypt whatever WireGuard traffic is already queued, without waiting.
 * Called between the slower steps of the loop (peer updates, DISCO, the
 * periodic handshake / probe work) so an inbound packet never waits behind a
 * whole round of them: with traffic relayed over DERP, voice frames from a
 * phone sat here 70-140 ms at a time (measured 2026-10-19). */
static void drain_wg_rx(microlink_t *ml)
{
    ml_rx_packet_t p;
    while (xQueueReceive(ml->wg_rx_queue, &p, 0) == pdTRUE) {
        process_wg_packet(ml, &p);
    }
}

void ml_wg_mgr_task(void *arg) {
    microlink_t *ml = (microlink_t *)arg;
    ESP_LOGI(TAG, "WG Manager task started (Core %d)", xPortGetCoreID());

    /* Initialize probe tracking */
    memset(pending_probes, 0, sizeof(pending_probes));

    /* Load cached peers from NVS for fast boot */
    int cached = ml_peer_nvs_load_all(ml->peers, ML_MAX_PEERS);
    if (cached > 0) {
        ml->peer_count = cached;
        ESP_LOGI(TAG, "Pre-loaded %d cached peers from NVS", cached);
    }

    /* Wait for registration OR shutdown before proceeding */
    EventBits_t wait_bits = xEventGroupWaitBits(ml->events,
                         ML_EVT_COORD_REGISTERED | ML_EVT_SHUTDOWN_REQUEST,
                         pdFALSE, pdFALSE, portMAX_DELAY);

    if (wait_bits & ML_EVT_SHUTDOWN_REQUEST) {
        ESP_LOGI(TAG, "Shutdown requested before registration, exiting");
        vTaskDelete(NULL);
        return;  /* Not reached */
    }

    ESP_LOGI(TAG, "Coord registered, initializing WireGuard...");

    /* Initialize WireGuard interface (magicsock mode) */
    if (wg_init_interface(ml) != ESP_OK) {
        ESP_LOGE(TAG, "Failed to init WireGuard, continuing without tunneling");
    } else {
        /* Update VPN IP if coord already set it */
        wg_update_vpn_ip(ml);
        xEventGroupSetBits(ml->events, ML_EVT_WG_READY);
    }

    ESP_LOGI(TAG, "Accepting peer updates");

    uint64_t last_disco_probe_ms = 0;
    uint64_t last_wg_periodic_ms = 0;
    bool derp_was_connected = false;
    bool stun_cmm_sent = false;  /* One-shot: send CMMs after first STUN result */

    while (!(xEventGroupGetBits(ml->events) & ML_EVT_SHUTDOWN_REQUEST)) {
        /* Process peer updates from coord task */
        process_peer_updates(ml);
        drain_wg_rx(ml);

        /* Track DERP connection state for DISCO.
         * Note: We DON'T re-initiate WG handshakes on DERP connect because
         * Tailscale peers use lazy config and would drop our initiations.
         * WG sessions are established on-demand when peers initiate to us. */
        {
            EventBits_t bits = xEventGroupGetBits(ml->events);
            bool derp_connected_now = (bits & ML_EVT_DERP_CONNECTED) != 0;
            if (derp_connected_now && !derp_was_connected) {
                ESP_LOGI(TAG, "DERP connected, %d peers ready for incoming handshakes",
                         ml->peer_count);
            }
            derp_was_connected = derp_connected_now;
        }

        /* After STUN completes, broadcast CallMeMaybe to all peers.
         * Peers need to know our public endpoint (from STUN) to send direct
         * probes. Without this, our initial CMMs during peer-add have 0
         * endpoints because STUN hasn't finished yet. */
        if (!stun_cmm_sent && !ml_at_socket_is_ready() &&
            ml->stun_public_ip != 0 && ml->peer_count > 0) {
            stun_cmm_sent = true;
            int cmm_count = 0;
            for (int i = 0; i < ml->peer_count; i++) {
                if (!ml->peers[i].active) continue;
                if (ml->peers[i].has_direct_path) continue;
                disco_send_call_me_maybe(ml, i);
                drain_wg_rx(ml);
                cmm_count++;
            }
            ESP_LOGI(TAG, "STUN complete — sent CallMeMaybe to %d peers", cmm_count);
        }

        /* Process DISCO packets */
#ifdef CONFIG_ML_ZERO_COPY_WG
        /* Zero-copy mode: drain SPSC ring buffer (PCB callback → wg_mgr) */
        {
            uint8_t tail = __atomic_load_n(&ml->zc.rx_tail, __ATOMIC_RELAXED);
            uint8_t head = __atomic_load_n(&ml->zc.rx_head, __ATOMIC_ACQUIRE);
            while (tail != head) {
                ml_zc_disco_entry_t *entry = &ml->zc.rx_ring[tail];
                ml_rx_packet_t disco_pkt = {
                    .data = entry->data,
                    .len = entry->len,
                    .src_ip = ntohl(entry->src_ip_nbo),
                    .src_port = entry->src_port,
                    .via_derp = false,
                };
                process_disco_packet(ml, &disco_pkt);
                drain_wg_rx(ml);
                /* Don't free — data is in the ring buffer, not heap-allocated */
                tail = (tail + 1) % ML_ZC_DISCO_RING_SIZE;
                head = __atomic_load_n(&ml->zc.rx_head, __ATOMIC_ACQUIRE);
            }
            __atomic_store_n(&ml->zc.rx_tail, tail, __ATOMIC_RELEASE);
        }
#endif
        /* Queue-based path: DISCO from DERP relay + fallback when zero-copy disabled */
        ml_rx_packet_t disco_pkt;
        while (xQueueReceive(ml->disco_rx_queue, &disco_pkt, 0) == pdTRUE) {
            process_disco_packet(ml, &disco_pkt);
            free(disco_pkt.data);
            drain_wg_rx(ml);
        }

        /* Process WireGuard packets.
         * The first receive blocks briefly so the task wakes as soon as a
         * packet lands rather than on the next fixed tick. Polling added up to
         * 10 ms of latency to every packet and let the queue overflow between
         * wakeups. When the queue is empty this blocks for the same 10 ms the
         * trailing vTaskDelay used to, so the idle cost is unchanged. */
        ml_rx_packet_t wg_pkt;
        if (xQueueReceive(ml->wg_rx_queue, &wg_pkt, pdMS_TO_TICKS(10)) == pdTRUE) {
            process_wg_packet(ml, &wg_pkt);
            while (xQueueReceive(ml->wg_rx_queue, &wg_pkt, 0) == pdTRUE) {
                process_wg_packet(ml, &wg_pkt);
            }
        }

        /* Run WireGuard periodic processing (handshakes, keepalives, rekeys).
         * This runs on OUR task stack (8KB) instead of the lwIP TCPIP thread (3-8KB),
         * preventing heavy crypto (X25519, ChaCha20-Poly1305) from monopolizing
         * the TCPIP thread and blocking all socket operations system-wide. */
        uint64_t now = ml_get_time_ms();
        if (ml->wg_netif && now - last_wg_periodic_ms >= 400) {
            uint64_t t0 = now;
            wireguardif_periodic((struct netif *)ml->wg_netif);
            drain_wg_rx(ml);
            uint64_t dt = ml_get_time_ms() - t0;
            last_wg_periodic_ms = now;
            ESP_LOGD(TAG, "wireguardif_periodic: %llu ms", (unsigned long long)dt);
        }

        /* Periodic DISCO probes (every 1s check) */
        now = ml_get_time_ms();
        if (now - last_disco_probe_ms > 1000) {
            uint64_t t0 = now;
            disco_periodic_probes(ml);
            drain_wg_rx(ml);
            uint64_t dt = ml_get_time_ms() - t0;
            last_disco_probe_ms = now;
            ESP_LOGD(TAG, "disco_periodic_probes: %llu ms", (unsigned long long)dt);
        }

        /* No trailing delay: the blocking receive above paces the loop and
         * yields whenever there is nothing to do. */
    }

    /* Shutdown WireGuard interface */
    if (ml->wg_netif) {
        struct netif *netif = (struct netif *)ml->wg_netif;
        {
            bool _wl = ml_lwip_lock();
            wireguardif_shutdown(netif);
            netif_set_link_down(netif);
            netif_set_down(netif);
            ml_lwip_unlock(_wl);
        }
        vTaskDelay(pdMS_TO_TICKS(100));
        {
            bool _wl = ml_lwip_lock();
            netif_remove(netif);
            ml_lwip_unlock(_wl);
        }
        free(netif);
        ml->wg_netif = NULL;
    }

    ESP_LOGI(TAG, "WG Manager task exiting");
    vTaskDelete(NULL);
}
