// ARENA PSP - Fase 4B: Cenario 3D "Ilha Tropical" + Gladiador (1 contra 1) - Treino vs Bot OU Online ad-hoc
// Controlos: analogico = mover | X = atirar | HOME = sair
// Menu: X = Online (ad-hoc) | O = Treino contra bot | TRIANGULO = cancelar a procura
//
// Como funciona o online: cada PSP controla o SEU lutador e envia posicao/vida/tiros ao outro.
// A PSP com o MAC mais baixo e o "anfitriao": ela controla as rondas, o relogio e o placar.

#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspgu.h>
#include <pspgum.h>
#include <psputils.h>
#include <pspnet.h>
#include <pspnet_adhoc.h>
#include <pspnet_adhocctl.h>
#include <pspwlan.h>
#include <psputility.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

PSP_MODULE_INFO("ArenaPSP", 0, 1, 1);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);

#define BUF_WIDTH  512
#define SCR_WIDTH  480
#define SCR_HEIGHT 272

#define RGB(r,g,b) (0xFF000000 | ((b) << 16) | ((g) << 8) | (r))

static unsigned int __attribute__((aligned(16))) list[262144];

typedef struct { unsigned int color; short x, y, z; } Vertex;
typedef struct { float x, y, w, h; } Rect;
typedef struct { float x, y, dx, dy; int alive; int owner; } Bullet; // owner: 0 = eu, 1 = adversario
typedef struct {
    float x, y;
    float dirx, diry;
    int hp, cooldown, turn;
    float wx, wy, strafe;
    float px, py, anim;   // posicao anterior e fase da animacao de andar
    int flash;            // pisca quando leva um tiro
} Fighter;

#define MAX_BULLETS     32
#define NUM_WALLS       7
#define GL_HP           6
#define SIZE            16.0f
#define MUZZLE          15.0f   // distancia do centro ate a ponta da arma
#define BULLET_SPEED    5.0f
#define FIRE_COOLDOWN   12
#define WINS_NEEDED     3
#define MAX_ROUNDS      5

enum { ST_MENU, ST_LOBBY, ST_COUNTDOWN, ST_FIGHT, ST_ROUND_END, ST_MATCH_END };

// Arena simetrica: bordas + 3 coberturas
static Rect walls[NUM_WALLS] = {
    {0, 0, 480, 8},
    {0, 264, 480, 8},
    {0, 0, 8, 272},
    {472, 0, 8, 272},
    {110, 70, 16, 70},
    {354, 132, 16, 70},
    {224, 118, 32, 36}
};

static Bullet bullets[MAX_BULLETS];
static Fighter me, foe;   // "me" = eu, "foe" = adversario
static int my_skin = 0, foe_skin = 1;   // personagem de cada um (0 a 4)

// Estado da partida (sempre na perspetiva do ANFITRIAO: A = anfitriao, B = o outro)
static int state, timer;
static int wins_a, wins_b, round_idx, last_winner;   // last_winner: 1 = A, 2 = B
static int results[MAX_ROUNDS];                      // 0 = por jogar, 1 = A ganhou, 2 = B ganhou

// ---------- Rede ----------
#define NET_PORT  0x309
#define NET_MAGIC 0xA7

typedef struct __attribute__((packed)) {
    unsigned char magic;
    unsigned char type;        // 1 = ola (procura), 2 = jogo
    unsigned char epoch;       // muda a cada nova ronda (anfitriao)
    unsigned char state;
    short timer;
    short x, y;                // posicao * 4
    signed char dx, dy;        // direcao * 100
    unsigned char hp;
    unsigned char fire_cnt;    // contador de tiros
    unsigned char wins_a, wins_b;
    unsigned char round_idx;
    unsigned char last_winner;
    unsigned char skin;        // personagem escolhido
    unsigned char results[MAX_ROUNDS];
} NetPacket;

static int net_mode = 0;       // 0 = treino vs bot, 1 = online
static int is_host = 1;        // no treino, eu sou sempre o "A"
static int net_ready = 0;
static int lobby_phase = 0;    // 0 iniciar, 1 ligar, 2 procurar adversario, 9 erro
static int net_error = 0;
static int pdpid = -1;
static unsigned char my_mac[6], peer_mac[6];
static unsigned char bcast[6] = {255, 255, 255, 255, 255, 255};
static int no_packet = 0;

static unsigned char epoch_host = 0;   // so o anfitriao incrementa
static int epoch_seen = -1;            // so o cliente usa
static unsigned char my_fire_cnt = 0;
static unsigned char foe_fire_seen = 0;

// ---------- Callbacks de saida (botao HOME) ----------
static int exit_callback(int arg1, int arg2, void *common) {
    sceKernelExitGame();
    return 0;
}

static int callback_thread(SceSize args, void *argp) {
    int cbid = sceKernelCreateCallback("exit_cb", exit_callback, NULL);
    sceKernelRegisterExitCallback(cbid);
    sceKernelSleepThreadCB();
    return 0;
}

static void setup_callbacks(void) {
    int thid = sceKernelCreateThread("cb_thread", callback_thread, 0x11, 0xFA0, 0, NULL);
    if (thid >= 0) sceKernelStartThread(thid, 0, NULL);
}

// ---------- Graficos ----------
static void init_gu(void) {
    sceGuInit();
    sceGuStart(GU_DIRECT, list);
    sceGuDrawBuffer(GU_PSM_8888, (void *)0, BUF_WIDTH);
    sceGuDispBuffer(SCR_WIDTH, SCR_HEIGHT, (void *)0x88000, BUF_WIDTH);
    sceGuDepthBuffer((void *)0x110000, BUF_WIDTH);
    sceGuOffset(2048 - (SCR_WIDTH / 2), 2048 - (SCR_HEIGHT / 2));
    sceGuViewport(2048, 2048, SCR_WIDTH, SCR_HEIGHT);
    sceGuDepthRange(65535, 0);
    sceGuScissor(0, 0, SCR_WIDTH, SCR_HEIGHT);
    sceGuEnable(GU_SCISSOR_TEST);
    sceGuDepthFunc(GU_GEQUAL);       // necessario para o 3D
    sceGuShadeModel(GU_SMOOTH);
    sceGuFinish();
    sceGuSync(0, 0);
    sceDisplayWaitVblankStart();
    sceGuDisplay(GU_TRUE);
}

static void draw_rect(float x, float y, float w, float h, unsigned int color) {
    Vertex *v = (Vertex *)sceGuGetMemory(2 * sizeof(Vertex));
    v[0].color = color; v[0].x = (short)x;       v[0].y = (short)y;       v[0].z = 0;
    v[1].color = color; v[1].x = (short)(x + w); v[1].y = (short)(y + h); v[1].z = 0;
    sceGuDrawArray(GU_SPRITES, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, 2, 0, v);
}

// Simbolos dos botoes (sem texto por enquanto)
static void draw_glyph_x(float x, float y, unsigned int c) {
    for (int k = 0; k < 8; k++) {
        draw_rect(x + k * 4, y + k * 4, 4, 4, c);
        draw_rect(x + 28 - k * 4, y + k * 4, 4, 4, c);
    }
}

static void draw_glyph_o(float x, float y, unsigned int c) {
    draw_rect(x, y, 32, 4, c);
    draw_rect(x, y + 28, 32, 4, c);
    draw_rect(x, y, 4, 32, c);
    draw_rect(x + 28, y, 4, 32, c);
}

// ---------- Personagens (aspeto) ----------
#define NUM_SKINS 5

typedef struct { unsigned int skin, hair, shirt, sleeve, pants, accent; } Skin;

static Skin skins[NUM_SKINS] = {
    //  pele              cabelo            camisola          manga             calcas           detalhe
    { RGB(224,172,132), RGB(50,35,30),    RGB(50,120,220),  RGB(40,95,180),   RGB(40,50,80),   RGB(255,220,60)  }, // 0 azul
    { RGB(150,100,70),  RGB(20,20,25),    RGB(210,60,60),   RGB(170,45,45),   RGB(50,40,40),   RGB(250,250,250) }, // 1 vermelho
    { RGB(240,200,160), RGB(230,200,90),  RGB(70,170,90),   RGB(50,130,70),   RGB(60,60,50),   RGB(250,150,40)  }, // 2 verde
    { RGB(110,75,55),   RGB(100,45,140),  RGB(140,80,200),  RGB(110,60,160),  RGB(35,30,55),   RGB(80,230,230)  }, // 3 roxo
    { RGB(200,150,110), RGB(230,230,235), RGB(240,160,40),  RGB(200,125,30),  RGB(70,55,40),   RGB(60,60,70)    }  // 4 laranja
};

// Desenha um retangulo ROTACIONADO. O centro da peca fica em (cx,cy) + d*fwd + n*side,
// onde d = direcao para a frente e n = direcao para o lado. len corre ao longo de d.
static void draw_oquad(float cx, float cy, float dx, float dy,
                       float fwd, float side, float len, float wid, unsigned int color) {
    float nx = -dy, ny = dx;
    float mx = cx + dx * fwd + nx * side;
    float my = cy + dy * fwd + ny * side;
    float hl = len / 2, hw = wid / 2;
    Vertex *v = (Vertex *)sceGuGetMemory(4 * sizeof(Vertex));
    float px[4] = { mx - dx * hl - nx * hw, mx - dx * hl + nx * hw,
                    mx + dx * hl - nx * hw, mx + dx * hl + nx * hw };
    float py[4] = { my - dy * hl - ny * hw, my - dy * hl + ny * hw,
                    my + dy * hl - ny * hw, my + dy * hl + ny * hw };
    for (int i = 0; i < 4; i++) {
        v[i].color = color;
        v[i].x = (short)px[i];
        v[i].y = (short)py[i];
        v[i].z = 0;
    }
    sceGuDrawArray(GU_TRIANGLE_STRIP, GU_COLOR_8888 | GU_VERTEX_16BIT | GU_TRANSFORM_2D, 4, 0, v);
}

// Personagem visto de cima: sombra, pernas, mochila, tronco, bracos, arma e cabeca.
static void draw_character(const Fighter *f, int si, float sc) {
    const Skin *s = &skins[si % NUM_SKINS];
    float cx = f->x + SIZE / 2, cy = f->y + SIZE / 2;
    float dx = f->dirx, dy = f->diry;
    float l = sqrtf(dx * dx + dy * dy);
    if (l < 0.01f) { dx = 1; dy = 0; } else { dx /= l; dy /= l; }

    float step = sinf(f->anim) * 2.0f;   // balanco das pernas ao andar
    unsigned int shirt  = f->flash > 0 ? RGB(255, 255, 255) : s->shirt;
    unsigned int sleeve = f->flash > 0 ? RGB(255, 200, 200) : s->sleeve;

    // sombra
    draw_oquad(cx + 1 * sc, cy + 2 * sc, dx, dy, 0, 0, 14 * sc, 16 * sc, RGB(20, 40, 28));
    // pernas
    draw_oquad(cx, cy, dx, dy, (-6 + step) * sc, -3.5f * sc, 5 * sc, 3.5f * sc, s->pants);
    draw_oquad(cx, cy, dx, dy, (-6 - step) * sc,  3.5f * sc, 5 * sc, 3.5f * sc, s->pants);
    // mochila
    draw_oquad(cx, cy, dx, dy, -5.5f * sc, 0, 3 * sc, 8 * sc, s->accent);
    // tronco (camisola)
    draw_oquad(cx, cy, dx, dy, -1 * sc, 0, 8 * sc, 14 * sc, shirt);
    // bracos
    draw_oquad(cx, cy, dx, dy, 5 * sc,  5.5f * sc, 9 * sc, 3 * sc, sleeve);
    draw_oquad(cx, cy, dx, dy, 4 * sc, -5.5f * sc, 8 * sc, 3 * sc, sleeve);
    // maos
    draw_oquad(cx, cy, dx, dy, 9.5f * sc,  5.5f * sc, 2.5f * sc, 3 * sc, s->skin);
    draw_oquad(cx, cy, dx, dy, 8.5f * sc, -5.5f * sc, 2.5f * sc, 3 * sc, s->skin);
    // arma
    draw_oquad(cx, cy, dx, dy, 11 * sc, 2.5f * sc, 11 * sc, 2 * sc, RGB(55, 55, 62));
    // cabeca
    draw_oquad(cx, cy, dx, dy, -0.5f * sc, 0, 8 * sc, 8 * sc, s->skin);
    // cabelo (parte de tras da cabeca)
    draw_oquad(cx, cy, dx, dy, -2.5f * sc, 0, 5 * sc, 8 * sc, s->hair);
    // faixa na cabeca
    draw_oquad(cx, cy, dx, dy, 0.8f * sc, 0, 1.5f * sc, 8 * sc, s->accent);
}

static void update_anim(Fighter *f) {
    float mx = f->x - f->px, my = f->y - f->py;
    if (mx * mx + my * my > 0.04f) f->anim += 0.4f;
    f->px = f->x; f->py = f->y;
    if (f->flash > 0) f->flash--;
}

// ---------- Logica ----------
static int hits_wall(float x, float y, float size) {
    for (int i = 0; i < NUM_WALLS; i++) {
        Rect *w = &walls[i];
        if (x < w->x + w->w && x + size > w->x && y < w->y + w->h && y + size > w->y)
            return 1;
    }
    return 0;
}

static void spawn_bullet(float x, float y, float dx, float dy, int owner) {
    for (int i = 0; i < MAX_BULLETS; i++) {
        if (!bullets[i].alive) {
            bullets[i].x = x; bullets[i].y = y;
            bullets[i].dx = dx; bullets[i].dy = dy;
            bullets[i].owner = owner;
            bullets[i].alive = 1;
            return;
        }
    }
}

static void reset_fighter(Fighter *f, float x, float y, float dirx) {
    f->x = x; f->y = y;
    f->dirx = dirx; f->diry = 0;
    f->hp = GL_HP;
    f->cooldown = 30;
    f->turn = 0;
    f->wx = 0; f->wy = 0;
    f->strafe = (rand() % 2) ? 1.0f : -1.0f;
    f->px = x; f->py = y; f->anim = 0; f->flash = 0;
}

// Move um lutador com colisao. Devolve 1 se bateu numa parede.
static int move_fighter(Fighter *f, float mx, float my, float speed) {
    int blocked = 0;
    float nx = f->x + mx * speed;
    float ny = f->y + my * speed;
    if (!hits_wall(nx, f->y, SIZE)) f->x = nx; else blocked = 1;
    if (!hits_wall(f->x, ny, SIZE)) f->y = ny; else blocked = 1;
    return blocked;
}

static void fire(Fighter *f, int owner) {
    spawn_bullet(f->x + SIZE / 2 + f->dirx * MUZZLE, f->y + SIZE / 2 + f->diry * MUZZLE,
                 f->dirx * BULLET_SPEED, f->diry * BULLET_SPEED, owner);
    f->cooldown = FIRE_COOLDOWN;
    my_fire_cnt++;
}

// Inteligencia do bot: aponta ao jogador, aproxima-se, desvia e atira.
static void bot_think(Fighter *bt, const Fighter *target) {
    float dx = target->x - bt->x, dy = target->y - bt->y;
    float dist = sqrtf(dx * dx + dy * dy);
    if (dist < 1) dist = 1;

    if (bt->cooldown > 0) bt->cooldown--;

    bt->dirx = dx / dist;
    bt->diry = dy / dist;

    float mx, my;
    if (dist > 150) {
        mx = dx / dist; my = dy / dist;
    } else if (dist < 70) {
        mx = -dx / dist; my = -dy / dist;
    } else {
        mx = -dy / dist * bt->strafe;
        my =  dx / dist * bt->strafe;
    }

    if (bt->cooldown == 0 && dist < 240) {
        float ang = atan2f(dy, dx) + ((rand() % 100) - 50) / 800.0f;
        spawn_bullet(bt->x + SIZE / 2 + cosf(ang) * MUZZLE, bt->y + SIZE / 2 + sinf(ang) * MUZZLE,
                     cosf(ang) * BULLET_SPEED, sinf(ang) * BULLET_SPEED, 1);
        bt->cooldown = 26 + rand() % 18;
    }

    if (move_fighter(bt, mx, my, 1.5f)) bt->strafe = -bt->strafe;
}

// Poe os dois lutadores nas posicoes iniciais (anfitriao a esquerda, o outro a direita)
static void reset_for_round(void) {
    for (int i = 0; i < MAX_BULLETS; i++) bullets[i].alive = 0;
    if (is_host) {
        reset_fighter(&me, 40, 130, 1);
        reset_fighter(&foe, 428, 130, -1);
    } else {
        reset_fighter(&me, 428, 130, -1);
        reset_fighter(&foe, 40, 130, 1);
    }
}

static void start_round(void) {
    epoch_host++;
    reset_for_round();
    state = ST_COUNTDOWN;
    timer = 120;
}

static void new_match(void) {
    wins_a = 0; wins_b = 0; round_idx = 0; last_winner = 0;
    for (int i = 0; i < MAX_ROUNDS; i++) results[i] = 0;
    start_round();
}

// ---------- Funcoes de rede ----------
static int net_start(void) {
    if (net_ready) return 0;
    sceUtilityLoadNetModule(PSP_NET_MODULE_COMMON);
    sceUtilityLoadNetModule(PSP_NET_MODULE_ADHOC);
    if (sceNetInit(0x20000, 0x20, 0x1000, 0x20, 0x1000) < 0) return -1;
    if (sceNetAdhocInit() < 0) return -2;
    struct productStruct product;
    memset(&product, 0, sizeof(product));
    memcpy(product.product, "ULUS10000", 9);
    if (sceNetAdhocctlInit(0x2000, 0x20, &product) < 0) return -3;
    if (sceNetAdhocctlConnect("ARENA") < 0) return -4;
    net_ready = 1;
    return 0;
}

static int net_connected(void) {
    int st = 0;
    sceNetAdhocctlGetState(&st);
    return st == 1;
}

static void build_packet(NetPacket *p, int type) {
    memset(p, 0, sizeof(*p));
    p->magic = NET_MAGIC;
    p->type = (unsigned char)type;
    p->epoch = epoch_host;
    p->state = (unsigned char)state;
    p->timer = (short)timer;
    p->x = (short)(me.x * 4);
    p->y = (short)(me.y * 4);
    p->dx = (signed char)(me.dirx * 100);
    p->dy = (signed char)(me.diry * 100);
    p->hp = (unsigned char)(me.hp > 0 ? me.hp : 0);
    p->fire_cnt = my_fire_cnt;
    p->wins_a = (unsigned char)wins_a;
    p->wins_b = (unsigned char)wins_b;
    p->round_idx = (unsigned char)round_idx;
    p->last_winner = (unsigned char)last_winner;
    p->skin = (unsigned char)my_skin;
    for (int i = 0; i < MAX_ROUNDS; i++) p->results[i] = (unsigned char)results[i];
}

static void net_send(NetPacket *p) {
    if (pdpid < 0) return;
    sceNetAdhocPdpSend(pdpid, bcast, NET_PORT, p, sizeof(NetPacket), 0, 1);
}

// Devolve 1 se recebeu um pacote valido de OUTRA consola
static int net_recv(NetPacket *p, unsigned char *src) {
    if (pdpid < 0) return 0;
    unsigned short port = 0;
    int len = sizeof(NetPacket);
    int r = sceNetAdhocPdpRecv(pdpid, src, &port, p, &len, 0, 1);
    if (r < 0) return 0;
    if (len < (int)sizeof(NetPacket)) return 0;
    if (p->magic != NET_MAGIC) return 0;
    if (memcmp(src, my_mac, 6) == 0) return 0;
    return 1;
}

static void apply_packet(const NetPacket *p) {
    // O cliente copia o estado da partida que vem do anfitriao
    if (!is_host && p->type == 2) {
        if (p->epoch != epoch_seen) {
            epoch_seen = p->epoch;
            reset_for_round();
        }
        state = p->state;
        timer = p->timer;
        round_idx = p->round_idx;
        wins_a = p->wins_a;
        wins_b = p->wins_b;
        last_winner = p->last_winner;
        for (int i = 0; i < MAX_ROUNDS; i++) results[i] = p->results[i];
    }

    // O adversario controla a sua propria posicao e vida
    foe.x = p->x / 4.0f;
    foe.y = p->y / 4.0f;
    foe.dirx = p->dx / 100.0f;
    foe.diry = p->dy / 100.0f;
    if (p->hp < foe.hp) foe.flash = 6;
    foe.hp = p->hp;
    if (p->skin < NUM_SKINS) foe_skin = p->skin;

    // Tiros do adversario
    unsigned char n = (unsigned char)(p->fire_cnt - foe_fire_seen);
    if (n > 0) {
        if (state == ST_FIGHT && n <= 3) {
            for (int k = 0; k < n; k++)
                spawn_bullet(foe.x + SIZE / 2 + foe.dirx * MUZZLE, foe.y + SIZE / 2 + foe.diry * MUZZLE,
                             foe.dirx * BULLET_SPEED, foe.diry * BULLET_SPEED, 1);
        }
        foe_fire_seen = p->fire_cnt;
    }
}

// Cor de uma ronda na minha perspetiva
static unsigned int round_color(int r) {
    int mine = is_host ? 1 : 2;
    if (r == 0) return RGB(90, 90, 90);
    return (r == mine) ? RGB(80, 220, 80) : RGB(230, 70, 70);
}

// =====================================================================
// ---------- Cenario 3D: Ilha Tropical ----------
// Tudo e feito com triangulos coloridos (estilo "low-poly"), iluminacao
// calculada por face, nevoa atmosferica e uma camera cinematografica.
// Coordenadas do mundo: x = x do jogo, z = y do jogo, y = altura.
// =====================================================================
#define V3_TYPE   (GU_COLOR_8888 | GU_VERTEX_32BITF | GU_TRANSFORM_3D)
#define RGBA(r,g,b,a) (((unsigned int)(a) << 24) | ((b) << 16) | ((g) << 8) | (r))
#define MAX_WV    42000
#define DYN_MAX   3600
#define HAZE      RGB(168, 210, 228)

typedef struct { unsigned int color; float x, y, z; } V3;
typedef struct { V3 *v; int n, cap; } Sink;

static V3 world_v[MAX_WV] __attribute__((aligned(16)));
static int world_n = 0;
static int g_emissive = 0;                 // 1 = sem sombreamento (luzes, tiros)
static unsigned int rs = 12345;
static float cam_x = 240, cam_z = 136, cam_d = 380, cam_p = 55;

static float rnd(void) {
    rs = rs * 1664525u + 1013904223u;
    return ((rs >> 8) & 0xFFFF) / 65535.0f;
}

static float hashf(int x, int z) {
    unsigned int h = (unsigned int)x * 374761393u + (unsigned int)z * 668265263u;
    h = (h ^ (h >> 13)) * 1274126177u;
    h ^= (h >> 16);
    return (h & 0xFFFF) / 65535.0f;
}

static unsigned int shade(unsigned int c, float f) {
    int r = (int)((c & 0xFF) * f);
    int g = (int)(((c >> 8) & 0xFF) * f);
    int b = (int)(((c >> 16) & 0xFF) * f);
    if (r > 255) r = 255;
    if (g > 255) g = 255;
    if (b > 255) b = 255;
    return RGB(r, g, b);
}

static unsigned int mix_col(unsigned int a, unsigned int b, float t) {
    int ar = a & 0xFF, ag = (a >> 8) & 0xFF, ab = (a >> 16) & 0xFF;
    int br = b & 0xFF, bg = (b >> 8) & 0xFF, bb = (b >> 16) & 0xFF;
    int r = (int)(ar + (br - ar) * t);
    int g = (int)(ag + (bg - ag) * t);
    int bl = (int)(ab + (bb - ab) * t);
    return RGB(r, g, bl);
}

// Luz do sol vinda de cima, da esquerda e da frente
static float face_light(float nx, float ny, float nz) {
    if (g_emissive) return 1.0f;
    float d = nx * -0.42f + ny * 0.78f + nz * 0.46f;
    if (d < 0) d = 0;
    return 0.45f + 0.70f * d;
}

static void put_v(Sink *s, unsigned int c, const float *p) {
    if (s->n >= s->cap) return;
    V3 *o = &s->v[s->n++];
    o->color = c; o->x = p[0]; o->y = p[1]; o->z = p[2];
}

static void put_tri(Sink *s, unsigned int c, const float *a, const float *b, const float *d) {
    if (s->n + 3 > s->cap) return;
    put_v(s, c, a); put_v(s, c, b); put_v(s, c, d);
}

static void put_quad(Sink *s, unsigned int c, const float *a, const float *b, const float *d, const float *e) {
    put_tri(s, c, a, b, d);
    put_tri(s, c, a, d, e);
}

// Triangulo com iluminacao calculada pela sua inclinacao
static void put_tri_lit(Sink *s, unsigned int c, const float *a, const float *b, const float *d) {
    float ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2];
    float vx = d[0] - a[0], vy = d[1] - a[1], vz = d[2] - a[2];
    float nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
    float l = sqrtf(nx * nx + ny * ny + nz * nz);
    if (l < 0.0001f) return;
    nx /= l; ny /= l; nz /= l;
    if (ny < 0) { nx = -nx; ny = -ny; nz = -nz; }
    put_tri(s, shade(c, face_light(nx, ny, nz)), a, b, d);
}

// Caixa orientada. Origem (ox,oy,oz); "frente" d = (dx,dz); lado n = (-dz,dx).
// f0..f1 = frente, u0..u1 = altura, s0..s1 = lado.
static void box_o(Sink *s, float ox, float oy, float oz, float dx, float dz,
                  float f0, float f1, float u0, float u1, float s0, float s1, unsigned int col) {
    float nx = -dz, nz = dx;
    float P[8][3];
    for (int i = 0; i < 8; i++) {
        float f  = (i & 1) ? f1 : f0;
        float u  = (i & 2) ? u1 : u0;
        float sd = (i & 4) ? s1 : s0;
        P[i][0] = ox + dx * f + nx * sd;
        P[i][1] = oy + u;
        P[i][2] = oz + dz * f + nz * sd;
    }
    put_quad(s, shade(col, face_light(dx, 0, dz)),    P[1], P[3], P[7], P[5]);  // frente
    put_quad(s, shade(col, face_light(-dx, 0, -dz)),  P[0], P[4], P[6], P[2]);  // tras
    put_quad(s, shade(col, face_light(nx, 0, nz)),    P[4], P[5], P[7], P[6]);  // lado +
    put_quad(s, shade(col, face_light(-nx, 0, -nz)),  P[0], P[2], P[3], P[1]);  // lado -
    put_quad(s, shade(col, face_light(0, 1, 0)),      P[2], P[6], P[7], P[3]);  // topo
}

// Caixa alinhada com os eixos do mundo
static void box_aa(Sink *s, float x0, float y0, float z0, float x1, float y1, float z1, unsigned int col) {
    box_o(s, 0, 0, 0, 1, 0, x0, x1, y0, y1, z0, z1, col);
}

static void pyramid(Sink *s, float cx, float y0, float cz, float hw, float hd, float h, unsigned int col) {
    float ap[3] = { cx, y0 + h, cz };
    float p0[3] = { cx - hw, y0, cz - hd }, p1[3] = { cx + hw, y0, cz - hd };
    float p2[3] = { cx + hw, y0, cz + hd }, p3[3] = { cx - hw, y0, cz + hd };
    put_tri_lit(s, col, p0, p1, ap);
    put_tri_lit(s, col, p1, p2, ap);
    put_tri_lit(s, col, p2, p3, ap);
    put_tri_lit(s, col, p3, p0, ap);
}

// Folha de palmeira: gradiente do verde escuro (base) ao claro (ponta), a descair
static void frond(Sink *s, float cx, float cy, float cz, float ang, float len) {
    float dx = cosf(ang), dz = sinf(ang);
    float nx = -dz, nz = dx;
    float w1 = 2.2f, w2 = 5.0f;
    float a[3] = { cx + nx * w1, cy + 1, cz + nz * w1 };
    float b[3] = { cx - nx * w1, cy + 1, cz - nz * w1 };
    float c[3] = { cx + dx * len * 0.55f + nx * w2, cy + 4, cz + dz * len * 0.55f + nz * w2 };
    float d[3] = { cx + dx * len * 0.55f - nx * w2, cy + 4, cz + dz * len * 0.55f - nz * w2 };
    float e[3] = { cx + dx * len, cy - 7, cz + dz * len };
    unsigned int cb = RGB(34, 104, 46), cm = RGB(60, 152, 62), ct = RGB(118, 190, 84);
    put_v(s, cb, a); put_v(s, cb, b); put_v(s, cm, d);
    put_v(s, cb, a); put_v(s, cm, d); put_v(s, cm, c);
    put_v(s, cm, c); put_v(s, cm, d); put_v(s, ct, e);
}

static void palm(Sink *s, float x, float z, float h, float lean, float yaw) {
    float px = x, pz = z, py = 0;
    float seg = h / 4.0f;
    float lx = cosf(yaw) * lean, lz = sinf(yaw) * lean;
    for (int i = 0; i < 4; i++) {
        float w = 3.4f - i * 0.45f;
        unsigned int col = (i % 2) ? RGB(150, 110, 70) : RGB(128, 92, 58);
        box_aa(s, px - w / 2, py, pz - w / 2, px + w / 2, py + seg, pz + w / 2, col);
        py += seg;
        px += lx; pz += lz;
    }
    box_aa(s, px - 2.4f, py - 2.5f, pz - 2.4f, px + 2.4f, py + 1.0f, pz + 2.4f, RGB(96, 66, 40));
    box_aa(s, px + 2.2f, py - 3.5f, pz - 0.5f, px + 4.4f, py - 1.4f, pz + 1.7f, RGB(92, 62, 36));   // cocos
    box_aa(s, px - 4.0f, py - 3.2f, pz + 0.5f, px - 1.8f, py - 1.1f, pz + 2.7f, RGB(100, 68, 40));
    for (int k = 0; k < 7; k++) {
        float a = yaw + k * 0.8976f + hashf((int)x, k) * 0.3f;
        frond(s, px, py + 0.5f, pz, a, 20.0f + 6.0f * hashf(k, (int)z));
    }
}

static void rock(Sink *s, float x, float z, float sz) {
    unsigned int c1 = RGB(128, 126, 130), c2 = RGB(108, 108, 116), c3 = RGB(144, 140, 136);
    box_aa(s, x - sz, -0.5f, z - sz * 0.8f, x + sz, sz * 0.7f, z + sz * 0.8f, c1);
    box_aa(s, x - sz * 0.6f, sz * 0.7f, z - sz * 0.5f, x + sz * 0.5f, sz * 1.15f, z + sz * 0.6f, c2);
    box_aa(s, x + sz * 0.5f, -0.5f, z - sz * 0.2f, x + sz * 1.4f, sz * 0.45f, z + sz * 0.6f, c3);
}

static void tuft(Sink *s, float x, float z, float h) {
    unsigned int base = RGB(58, 118, 44), tip = RGB(128, 186, 72);
    float a0[3] = { x - 1.6f, 0.2f, z }, a1[3] = { x + 1.6f, 0.2f, z }, at[3] = { x + 0.4f, h, z + 0.3f };
    float b0[3] = { x, 0.2f, z - 1.6f }, b1[3] = { x, 0.2f, z + 1.6f }, bt[3] = { x - 0.3f, h * 0.9f, z + 0.4f };
    put_v(s, base, a0); put_v(s, base, a1); put_v(s, tip, at);
    put_v(s, base, b0); put_v(s, base, b1); put_v(s, tip, bt);
}

static void flower(Sink *s, float x, float z, unsigned int col) {
    box_aa(s, x - 0.3f, 0.2f, z - 0.3f, x + 0.3f, 3.0f, z + 0.3f, RGB(70, 140, 50));
    box_aa(s, x - 1.2f, 3.0f, z - 1.2f, x + 1.2f, 4.4f, z + 1.2f, col);
}

static void lighthouse(Sink *s, float x, float z) {
    box_aa(s, x - 12, -3, z - 12, x + 12, 6, z + 12, RGB(110, 106, 100));
    for (int i = 0; i < 3; i++) {
        float y0 = 6 + i * 22, w = 9 - i * 1.3f;
        unsigned int c = (i % 2 == 0) ? RGB(236, 234, 228) : RGB(206, 58, 52);
        box_aa(s, x - w, y0, z - w, x + w, y0 + 22, z + w, c);
    }
    box_aa(s, x - 10, 72, z - 10, x + 10, 74, z + 10, RGB(60, 60, 66));
    g_emissive = 1;
    box_aa(s, x - 5, 74, z - 5, x + 5, 86, z + 5, RGB(255, 236, 150));   // lampada acesa
    g_emissive = 0;
    pyramid(s, x, 86, z, 8, 8, 10, RGB(180, 48, 44));
}

static int near_wall(float x, float z, float m) {
    for (int i = 4; i < NUM_WALLS; i++) {
        Rect *w = &walls[i];
        if (x > w->x - m && x < w->x + w->w + m && z > w->y - m && z < w->y + w->h + m) return 1;
    }
    return 0;
}

// Um bloco de chao: relva, areia, areia molhada, agua rasa
static void ground_tile(Sink *s, int tx, int tz) {
    float x0 = tx * 16.0f, z0 = tz * 16.0f, x1 = x0 + 16, z1 = z0 + 16;
    float cx = x0 + 8, cz = z0 + 8;
    float n = hashf(tx, tz);
    float d;
    if (cx >= 0 && cx <= 480 && cz >= 0 && cz <= 272) {
        float m = cx;
        if (480 - cx < m) m = 480 - cx;
        if (cz < m) m = cz;
        if (272 - cz < m) m = 272 - cz;
        d = -m;                                   // negativo = dentro da arena
    } else {
        float ox = 0, oz = 0;
        if (cx < 0) ox = -cx; else if (cx > 480) ox = cx - 480;
        if (cz < 0) oz = -cz; else if (cz > 272) oz = cz - 272;
        d = sqrtf(ox * ox + oz * oz);
    }

    float y = 0;
    unsigned int col;
    if (d < 0) {
        float depth = -d;
        if (depth < 20 || (depth < 40 && n < 0.45f)) col = RGB(222, 198, 142);       // areia seca
        else if (n > 0.92f)                          col = RGB(168, 172, 84);        // capim seco
        else col = (n < 0.5f) ? RGB(92, 158, 62) : RGB(80, 146, 54);                 // relva
    } else if (d < 40) {
        col = RGB(232, 212, 158);                                                    // praia
    } else if (d < 70) {
        col = RGB(205, 184, 132);                                                    // areia molhada
    } else if (d < 96) {
        col = RGB(96, 208, 214); y = -1.5f;                                          // agua rasa
    } else if (d < 124) {
        col = RGB(60, 172, 206); y = -2.0f;                                          // agua media
    } else {
        return;
    }
    col = shade(col, 0.92f + 0.14f * n);

    float a[3] = { x0, y, z0 }, b[3] = { x1, y, z0 }, c[3] = { x1, y, z1 }, e[3] = { x0, y, z1 };
    put_quad(s, col, a, b, c, e);
}

static void build_walls(Sink *s) {
    // Bordas: serra de pedra com relva no topo (baixa do lado da camera)
    for (int i = -1; i < 25; i++) {
        float x = i * 20.0f;
        float v = 0.85f + 0.30f * hashf(i, 2);
        float h = 9 + 7 * hashf(i, 1);
        box_aa(s, x, 0, -8, x + 20.5f, h, 8, shade(RGB(122, 116, 106), v));
        box_aa(s, x, h, -8, x + 20.5f, h + 1.4f, 8, shade(RGB(88, 142, 62), v));
        float h2 = 5 + 3 * hashf(i, 3);
        box_aa(s, x, 0, 264, x + 20.5f, h2, 280, shade(RGB(122, 116, 106), v));
        box_aa(s, x, h2, 264, x + 20.5f, h2 + 1.0f, 280, shade(RGB(88, 142, 62), v));
    }
    for (int i = 0; i < 14; i++) {
        float z = i * 20.0f;
        float v = 0.85f + 0.30f * hashf(i, 5);
        float h = 9 + 7 * hashf(i, 4);
        box_aa(s, -8, 0, z, 8, h, z + 20.5f, shade(RGB(122, 116, 106), v));
        box_aa(s, -8, h, z, 8, h + 1.4f, z + 20.5f, shade(RGB(88, 142, 62), v));
        float h2 = 9 + 7 * hashf(i, 6);
        box_aa(s, 472, 0, z, 488, h2, z + 20.5f, shade(RGB(122, 116, 106), v));
        box_aa(s, 472, h2, z, 488, h2 + 1.4f, z + 20.5f, shade(RGB(88, 142, 62), v));
    }

    // Barricadas de madeira (paredes 4 e 5) com caixotes nas pontas
    for (int k = 4; k <= 5; k++) {
        Rect *w = &walls[k];
        box_aa(s, w->x, 0, w->y, w->x + w->w, 12, w->y + w->h, RGB(146, 100, 58));
        box_aa(s, w->x - 1, 12, w->y - 1, w->x + w->w + 1, 14, w->y + w->h + 1, RGB(110, 74, 42));
        for (int j = 0; j < 4; j++) {
            float zz = w->y + 6 + j * ((w->h - 12) / 3.0f);
            box_aa(s, w->x - 0.6f, 2, zz - 1, w->x + w->w + 0.6f, 4, zz + 1, RGB(96, 64, 36));
        }
        box_aa(s, w->x - 3, 0, w->y - 10, w->x + w->w + 3, 9, w->y - 1, RGB(176, 128, 74));
        box_aa(s, w->x - 3, 9, w->y - 10, w->x + w->w + 3, 9.9f, w->y - 1, RGB(120, 84, 48));
        box_aa(s, w->x - 3, 0, w->y + w->h + 1, w->x + w->w + 3, 9, w->y + w->h + 10, RGB(176, 128, 74));
        box_aa(s, w->x - 3, 9, w->y + w->h + 1, w->x + w->w + 3, 9.9f, w->y + w->h + 10, RGB(120, 84, 48));
    }

    // Cabana com telhado de palha (parede 6)
    {
        Rect *w = &walls[6];
        float cx = w->x + w->w / 2, cz = w->y + w->h / 2;
        box_aa(s, w->x, 0, w->y, w->x + w->w, 16, w->y + w->h, RGB(156, 110, 66));
        box_aa(s, w->x - 1, 0, w->y - 1, w->x + w->w + 1, 3, w->y + w->h + 1, RGB(110, 76, 44));
        box_aa(s, w->x + 11, 0, w->y + w->h, w->x + 21, 11, w->y + w->h + 0.8f, RGB(62, 42, 30));   // porta
        box_aa(s, w->x + 3, 7, w->y + w->h, w->x + 8, 12, w->y + w->h + 0.8f, RGB(48, 70, 90));     // janelas
        box_aa(s, w->x + w->w - 8, 7, w->y + w->h, w->x + w->w - 3, 12, w->y + w->h + 0.8f, RGB(48, 70, 90));
        pyramid(s, cx, 16, cz, w->w / 2 + 6, w->h / 2 + 6, 13, RGB(204, 172, 92));
        box_aa(s, cx - 0.8f, 27, cz - 0.8f, cx + 0.8f, 33, cz + 0.8f, RGB(110, 74, 42));
    }
}

static const float palm_pos[25][4] = {
    // x, z, altura, guinada
    {  20,-22,58,0.4f}, { 95,-38,64,2.0f}, {170,-18,56,1.2f}, {250,-42,66,3.5f},
    { 330,-25,60,0.8f}, {405,-36,64,2.6f}, {470,-20,55,5.0f}, {540,-30,62,1.9f},
    {  60,-56,66,0.3f}, {150,-62,70,4.0f}, {290,-58,68,2.2f}, {380,-66,72,5.5f}, {500,-54,66,1.0f},
    { -28, 70,58,0.6f}, {-40,130,62,3.0f}, {-26,200,56,1.5f}, {-44,255,64,4.4f},
    { 508, 60,58,2.9f}, {520,125,62,0.2f}, {506,195,56,5.1f}, {524,250,64,3.8f},
    { -20,300,56,1.1f}, { 30,306,60,2.4f}, {450,304,58,4.9f}, {500,298,56,0.9f}
};

static const float rock_pos[8][3] = {
    { -35, 15,12}, {515, 22,14}, {-30,282,12}, {510,288,13},
    { 140,-50,14}, {360,-55,12}, {-70,100,10}, {552,170,11}
};

static void build_decor(Sink *s) {
    int n;
    for (n = 0; n < 25; n++)
        palm(s, palm_pos[n][0], palm_pos[n][1], palm_pos[n][2], 1.2f, palm_pos[n][3]);
    for (n = 0; n < 8; n++)
        rock(s, rock_pos[n][0], rock_pos[n][1], rock_pos[n][2]);

    lighthouse(s, 440, -90);

    // Barco encalhado na praia (esquerda)
    box_aa(s, -52, 0.5f, 146, -34, 6, 192, RGB(150, 104, 62));
    box_aa(s, -50, 5.5f, 148, -36, 7, 190, RGB(92, 62, 38));
    box_aa(s, -44.6f, 7, 168, -41.4f, 38, 171.2f, RGB(120, 84, 50));
    {
        float v0[3] = { -43, 36, 171 }, v1[3] = { -43, 10, 171 }, v2[3] = { -43, 10, 186 };
        put_tri(s, RGB(238, 232, 214), v0, v1, v2);
    }

    // Relva e flores dentro da arena
    int placed = 0, tries = 0;
    while (placed < 110 && tries < 1500) {
        tries++;
        float x = 30 + rnd() * 420, z = 30 + rnd() * 212;
        if (near_wall(x, z, 8)) continue;
        tuft(s, x, z, 3.5f + rnd() * 3.0f);
        placed++;
    }
    static const unsigned int fcol[4] = { RGB(240, 80, 90), RGB(250, 220, 70), RGB(250, 250, 250), RGB(180, 120, 230) };
    placed = 0; tries = 0;
    while (placed < 40 && tries < 1500) {
        tries++;
        float x = 30 + rnd() * 420, z = 30 + rnd() * 212;
        if (near_wall(x, z, 10)) continue;
        flower(s, x, z, fcol[(int)(rnd() * 3.99f)]);
        placed++;
    }

    // Pedrinhas na praia
    placed = 0; tries = 0;
    while (placed < 45 && tries < 3000) {
        tries++;
        float x = -60 + rnd() * 600, z = -50 + rnd() * 372;
        if (x > 24 && x < 456 && z > 24 && z < 248) continue;
        float ox = 0, oz = 0;
        if (x < 0) ox = -x; else if (x > 480) ox = x - 480;
        if (z < 0) oz = -z; else if (z > 272) oz = z - 272;
        if (sqrtf(ox * ox + oz * oz) > 50) continue;
        if (near_wall(x, z, 6)) continue;
        float sz = 1.2f + rnd() * 1.6f;
        box_aa(s, x, 0, z, x + sz * 1.6f, sz, z + sz * 1.2f, RGB(150, 146, 140));
        placed++;
    }
}

static void build_world(void) {
    Sink s = { world_v, 0, MAX_WV };
    rs = 20240611u;

    // Agua profunda (muito grande: a nevoa dissolve-a no horizonte)
    {
        float a[3] = { -1100, -3, -1100 }, b[3] = { 1100, -3, -1100 };
        float c[3] = { 1100, -3, 1100 }, d[3] = { -1100, -3, 1100 };
        put_quad(&s, RGB(24, 96, 150), a, b, c, d);
    }
    for (int tz = -8; tz <= 25; tz++)
        for (int tx = -8; tx <= 38; tx++)
            ground_tile(&s, tx, tz);

    build_walls(&s);
    build_decor(&s);

    world_n = s.n - (s.n % 3);
    sceKernelDcacheWritebackAll();
}

// ---------- Elementos dinamicos: personagens (provisorios), sombras, tiros ----------
static void shadow(Sink *s, const Fighter *f) {
    float cx = f->x + SIZE / 2 + 1.5f, cz = f->y + SIZE / 2 + 2.0f;
    unsigned int c = RGBA(0, 0, 0, 90);
    for (int i = 0; i < 8; i++) {
        float a0 = i * 0.7854f, a1 = (i + 1) * 0.7854f;
        float p0[3] = { cx, 0.35f, cz };
        float p1[3] = { cx + cosf(a0) * 9.5f, 0.35f, cz + sinf(a0) * 8.0f };
        float p2[3] = { cx + cosf(a1) * 9.5f, 0.35f, cz + sinf(a1) * 8.0f };
        put_tri(s, c, p0, p1, p2);
    }
}

// Personagem 3D simples (sera redesenhado na fase dos personagens)
static void char3d(Sink *s, const Fighter *f, int si) {
    const Skin *k = &skins[si % NUM_SKINS];
    float ox = f->x + SIZE / 2, oz = f->y + SIZE / 2;
    float dx = f->dirx, dz = f->diry;
    float l = sqrtf(dx * dx + dz * dz);
    if (l < 0.01f) { dx = 1; dz = 0; } else { dx /= l; dz /= l; }

    float st = sinf(f->anim) * 3.0f;
    float oy = fabsf(sinf(f->anim)) * 0.9f;
    unsigned int shirt  = f->flash > 0 ? RGB(255, 255, 255) : k->shirt;
    unsigned int sleeve = f->flash > 0 ? RGB(255, 210, 210) : k->sleeve;
    unsigned int boots  = shade(k->pants, 0.55f);
    unsigned int dark   = RGB(30, 30, 40);

    // pernas e botas
    box_o(s, ox, oy, oz, dx, dz, -2.5f + st, 2.5f + st, 2.5f, 9, -5.0f, -1.5f, k->pants);
    box_o(s, ox, oy, oz, dx, dz, -2.5f + st, 3.0f + st, 0, 2.5f, -5.2f, -1.3f, boots);
    box_o(s, ox, oy, oz, dx, dz, -2.5f - st, 2.5f - st, 2.5f, 9, 1.5f, 5.0f, k->pants);
    box_o(s, ox, oy, oz, dx, dz, -2.5f - st, 3.0f - st, 0, 2.5f, 1.3f, 5.2f, boots);
    // mochila e tronco
    box_o(s, ox, oy, oz, dx, dz, -7.5f, -3.5f, 10, 19, -4.5f, 4.5f, k->accent);
    box_o(s, ox, oy, oz, dx, dz, -3.5f, 3.5f, 9, 19.5f, -6, 6, shirt);
    // bracos e maos
    box_o(s, ox, oy, oz, dx, dz, 0, 9, 12.5f, 16.5f, 4.5f, 7.5f, sleeve);
    box_o(s, ox, oy, oz, dx, dz, 0, 9, 12.5f, 16.5f, -7.5f, -4.5f, sleeve);
    box_o(s, ox, oy, oz, dx, dz, 8, 11, 12.7f, 15.7f, 2.5f, 6.0f, k->skin);
    box_o(s, ox, oy, oz, dx, dz, 8, 11, 12.7f, 15.7f, -6.0f, -2.5f, k->skin);
    // arma
    box_o(s, ox, oy, oz, dx, dz, 3, 17, 12.5f, 15.5f, -1.5f, 1.5f, RGB(55, 55, 62));
    // cabeca, cabelo, faixa e olhos
    box_o(s, ox, oy, oz, dx, dz, -4, 4, 19.5f, 27.5f, -4, 4, k->skin);
    box_o(s, ox, oy, oz, dx, dz, -4.5f, 0.5f, 24, 28.5f, -4.5f, 4.5f, k->hair);
    box_o(s, ox, oy, oz, dx, dz, -4.3f, 4.3f, 22, 23.4f, -4.3f, 4.3f, k->accent);
    box_o(s, ox, oy, oz, dx, dz, 4, 4.5f, 23.8f, 25.6f, -2.8f, -1.2f, dark);
    box_o(s, ox, oy, oz, dx, dz, 4, 4.5f, 23.8f, 25.6f, 1.2f, 2.8f, dark);
}

static void render_scene(int frame) {
    // ---- Camera cinematografica ----
    // Na contagem decrescente a camera aproxima-se do jogador e recua para mostrar a arena.
    float k = (state == ST_COUNTDOWN) ? timer / 120.0f : 0.0f;
    if (k < 0) k = 0;
    if (k > 1) k = 1;
    float ease = k * k;
    float follow = 0.25f + 0.60f * ease;
    float tx = 240 + (me.x + SIZE / 2 - 240) * follow;
    float tz = 136 + (me.y + SIZE / 2 - 136) * follow;
    float td = 380 - 150 * ease;
    float tp = 55 - 20 * ease;
    cam_x += (tx - cam_x) * 0.10f;
    cam_z += (tz - cam_z) * 0.10f;
    cam_d += (td - cam_d) * 0.10f;
    cam_p += (tp - cam_p) * 0.10f;

    float pr = cam_p * 0.0174533f;
    float shx = 0, shy = 0;
    if (me.flash > 0) {                                   // a camara treme quando levas um tiro
        shx = ((rand() % 100) - 50) / 25.0f;
        shy = ((rand() % 100) - 50) / 25.0f;
    }
    ScePspFVector3 eye = { cam_x + sinf(frame * 0.012f) * 10.0f + shx,
                           cam_d * sinf(pr) + sinf(frame * 0.017f) * 3.0f + shy,
                           cam_z + cam_d * cosf(pr) };
    ScePspFVector3 ctr = { cam_x, 0.0f, cam_z };
    ScePspFVector3 up  = { 0.0f, 1.0f, 0.0f };

    sceGuClearColor(HAZE);
    sceGuClear(GU_COLOR_BUFFER_BIT | GU_DEPTH_BUFFER_BIT);
    sceGuEnable(GU_DEPTH_TEST);
    sceGuFog(420.0f, 900.0f, HAZE);
    sceGuEnable(GU_FOG);

    sceGumMatrixMode(GU_PROJECTION);
    sceGumLoadIdentity();
    sceGumPerspective(45.0f, 480.0f / 272.0f, 30.0f, 3000.0f);
    sceGumMatrixMode(GU_VIEW);
    sceGumLoadIdentity();
    sceGumLookAt(&eye, &ctr, &up);
    sceGumMatrixMode(GU_MODEL);
    sceGumLoadIdentity();

    // ---- Mundo (estatico) ----
    sceGumDrawArray(GU_TRIANGLES, V3_TYPE, world_n, 0, world_v);

    // ---- Sombras (transparentes) ----
    Sink sh  = { (V3 *)sceGuGetMemory(64 * sizeof(V3)), 0, 64 };
    Sink dyn = { (V3 *)sceGuGetMemory(DYN_MAX * sizeof(V3)), 0, DYN_MAX };

    if (me.hp > 0)  shadow(&sh, &me);
    if (foe.hp > 0) shadow(&sh, &foe);
    sceGuEnable(GU_BLEND);
    sceGuBlendFunc(GU_ADD, GU_SRC_ALPHA, GU_ONE_MINUS_SRC_ALPHA, 0, 0);
    if (sh.n >= 3) sceGumDrawArray(GU_TRIANGLES, V3_TYPE, sh.n - (sh.n % 3), 0, sh.v);
    sceGuDisable(GU_BLEND);

    // ---- Brilhos na agua ----
    for (int i = 0; i < 48; i++) {
        float t = frame * 0.02f + i * 1.3f;
        float px = -460 + hashf(i, 7) * 1400 + sinf(t) * 6;
        float pz = -520 + hashf(i, 13) * 1100 + cosf(t * 0.7f) * 4;
        if (px > -140 && px < 620 && pz > -140 && pz < 410) continue;     // so fora da ilha
        float glow = 0.5f + 0.5f * sinf(frame * 0.05f + i * 1.7f);
        unsigned int c = mix_col(RGB(30, 110, 165), RGB(150, 220, 238), glow);
        float a[3] = { px - 8, -2.9f, pz - 0.7f }, b[3] = { px + 8, -2.9f, pz - 0.7f };
        float d[3] = { px + 8, -2.9f, pz + 0.7f }, e[3] = { px - 8, -2.9f, pz + 0.7f };
        put_quad(&dyn, c, a, b, d, e);
    }

    // ---- Personagens ----
    if (foe.hp > 0) char3d(&dyn, &foe, foe_skin);
    if (me.hp > 0)  char3d(&dyn, &me, my_skin);

    // ---- Tiros (luminosos) ----
    g_emissive = 1;
    for (int i = 0; i < MAX_BULLETS; i++) {
        Bullet *b = &bullets[i];
        if (!b->alive) continue;
        unsigned int c = (b->owner == 0) ? RGB(255, 232, 90) : RGB(255, 140, 50);
        box_o(&dyn, b->x, 0, b->y, b->dx / BULLET_SPEED, b->dy / BULLET_SPEED,
              -5, 1.5f, 12.6f, 15.2f, -1.3f, 1.3f, c);
    }
    g_emissive = 0;

    if (dyn.n >= 3) sceGumDrawArray(GU_TRIANGLES, V3_TYPE, dyn.n - (dyn.n % 3), 0, dyn.v);

    sceGuDisable(GU_FOG);
    sceGuDisable(GU_DEPTH_TEST);
}

int main(void) {
    setup_callbacks();
    init_gu();

    sceCtrlSetSamplingCycle(0);
    sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);

    build_world();                    // constroi o cenario 3D uma unica vez

    state = ST_MENU;
    reset_fighter(&me, 40, 130, 1);
    reset_fighter(&foe, 428, 130, -1);

    unsigned int prev = 0;
    int frame = 0;
    Fighter pv;                       // personagem de pre-visualizacao no menu
    memset(&pv, 0, sizeof(pv));

    while (1) {
        SceCtrlData pad;
        sceCtrlPeekBufferPositive(&pad, 1);
        unsigned int pressed = pad.Buttons & ~prev;
        prev = pad.Buttons;
        frame++;

        // ================= ATUALIZACAO =================
        if (state == ST_MENU) {
            // L / R: escolher personagem
            if (pressed & PSP_CTRL_LTRIGGER) my_skin = (my_skin + NUM_SKINS - 1) % NUM_SKINS;
            if (pressed & PSP_CTRL_RTRIGGER) my_skin = (my_skin + 1) % NUM_SKINS;

            if (pressed & PSP_CTRL_CROSS) {
                net_mode = 1; lobby_phase = 0; state = ST_LOBBY;
            } else if (pressed & PSP_CTRL_CIRCLE) {
                net_mode = 0; is_host = 1;
                foe_skin = (my_skin + 1 + rand() % (NUM_SKINS - 1)) % NUM_SKINS;  // bot com outro personagem
                new_match();
            }

        } else if (state == ST_LOBBY) {
            if (pressed & PSP_CTRL_TRIANGLE) {
                net_mode = 0; state = ST_MENU;
            } else if (lobby_phase == 0) {
                int r = net_start();
                if (r < 0) { net_error = -r; lobby_phase = 9; timer = 180; }
                else lobby_phase = (pdpid >= 0) ? 2 : 1;

            } else if (lobby_phase == 1) {
                if (net_connected()) {
                    sceWlanGetEtherAddr(my_mac);
                    pdpid = sceNetAdhocPdpCreate(my_mac, NET_PORT, 0x2000, 0);
                    if (pdpid < 0) { net_error = 5; lobby_phase = 9; timer = 180; }
                    else lobby_phase = 2;
                }

            } else if (lobby_phase == 2) {
                if (frame % 6 == 0) {
                    NetPacket hello;
                    build_packet(&hello, 1);
                    net_send(&hello);
                }
                NetPacket p;
                unsigned char src[6];
                if (net_recv(&p, src)) {
                    memcpy(peer_mac, src, 6);
                    is_host = (memcmp(my_mac, peer_mac, 6) < 0) ? 1 : 0;
                    my_fire_cnt = 0;
                    foe_fire_seen = p.fire_cnt;
                    epoch_seen = -1;
                    no_packet = 0;
                    net_mode = 1;
                    new_match();
                    apply_packet(&p);
                }

            } else { // erro
                if (--timer <= 0) { net_mode = 0; state = ST_MENU; }
            }

        } else {
            int in_game = 1;

            // --- receber dados do adversario ---
            if (net_mode) {
                NetPacket p;
                unsigned char src[6];
                int got = 0;
                for (int k = 0; k < 8; k++) {
                    if (!net_recv(&p, src)) break;
                    got = 1;
                    apply_packet(&p);
                }
                if (got) no_packet = 0;
                else if (++no_packet > 300) {     // ~5 segundos sem sinal
                    net_mode = 0;
                    state = ST_MENU;
                    in_game = 0;
                }
            }

            if (in_game) {
                int control = (!net_mode || is_host); // quem controla o relogio e as rondas

                if (state == ST_COUNTDOWN) {
                    if (control && --timer <= 0) state = ST_FIGHT;

                } else if (state == ST_FIGHT) {
                    // --- eu ---
                    float ax = (pad.Lx - 128) / 128.0f;
                    float ay = (pad.Ly - 128) / 128.0f;
                    if (fabsf(ax) < 0.2f) ax = 0;
                    if (fabsf(ay) < 0.2f) ay = 0;

                    if (ax != 0 || ay != 0) {
                        float len = sqrtf(ax * ax + ay * ay);
                        me.dirx = ax / len;
                        me.diry = ay / len;
                    }
                    move_fighter(&me, ax, ay, 2.0f);

                    if (me.cooldown > 0) me.cooldown--;
                    if ((pad.Buttons & PSP_CTRL_CROSS) && me.cooldown == 0) fire(&me, 0);

                    // --- adversario: bot no treino; no online vem da rede ---
                    if (!net_mode) bot_think(&foe, &me);

                    // --- balas ---
                    for (int i = 0; i < MAX_BULLETS; i++) {
                        Bullet *b = &bullets[i];
                        if (!b->alive) continue;
                        b->x += b->dx;
                        b->y += b->dy;
                        if (hits_wall(b->x - 1, b->y - 1, 3)) { b->alive = 0; continue; }

                        Fighter *target = (b->owner == 0) ? &foe : &me;
                        if (b->x > target->x && b->x < target->x + SIZE &&
                            b->y > target->y && b->y < target->y + SIZE) {
                            b->alive = 0;
                            // online: cada consola so tira vida a si propria
                            if (!(net_mode && b->owner == 0)) { target->hp--; target->flash = 6; }
                        }
                    }

                    // --- fim da ronda? (so quem controla decide) ---
                    if (control) {
                        if (me.hp <= 0 && foe.hp <= 0) {
                            start_round();                  // empate: repete a ronda
                        } else if (me.hp <= 0 || foe.hp <= 0) {
                            last_winner = (me.hp > 0) ? 1 : 2;   // eu sou o A
                            results[round_idx] = last_winner;
                            if (last_winner == 1) wins_a++; else wins_b++;
                            state = ST_ROUND_END;
                            timer = 120;
                        }
                    }

                } else if (state == ST_ROUND_END) {
                    if (control && --timer <= 0) {
                        if (wins_a >= WINS_NEEDED || wins_b >= WINS_NEEDED) {
                            state = ST_MATCH_END;
                            timer = 240;
                        } else {
                            round_idx++;
                            start_round();
                        }
                    }

                } else { // ST_MATCH_END
                    if (control && --timer <= 0) new_match();
                }

                update_anim(&me);
                update_anim(&foe);

                // --- enviar o meu estado ---
                if (net_mode) {
                    NetPacket sp;
                    build_packet(&sp, 2);
                    net_send(&sp);
                }
            }
        }

        // ================= DESENHO =================
        sceGuStart(GU_DIRECT, list);

        if (state == ST_MENU) {
            sceGuClearColor(RGB(20, 24, 40));
            sceGuClear(GU_COLOR_BUFFER_BIT);

            // Pre-visualizacao do personagem escolhido (L / R para trocar)
            pv.x = 240 - SIZE / 2; pv.y = 28 - SIZE / 2;
            pv.dirx = 0; pv.diry = 1;
            pv.anim = frame * 0.12f;
            draw_character(&pv, my_skin, 1.5f);
            for (int k = 0; k < NUM_SKINS; k++) {
                float sz = (k == my_skin) ? 12 : 8;
                draw_rect(200 + k * 16 + (12 - sz) / 2, 54 + (12 - sz) / 2, sz, sz, skins[k].shirt);
            }

            // Caixa ONLINE (X): dois azuis ligados
            draw_rect(50, 70, 170, 100, RGB(40, 90, 160));
            draw_rect(80, 108, 24, 24, RGB(60, 160, 255));
            draw_rect(166, 108, 24, 24, RGB(60, 160, 255));
            draw_rect(106, 118, 58, 4, RGB(255, 220, 60));
            draw_glyph_x(119, 190, RGB(120, 180, 255));

            // Caixa TREINO (O): azul contra vermelho
            draw_rect(260, 70, 170, 100, RGB(90, 50, 50));
            draw_rect(290, 108, 24, 24, RGB(60, 160, 255));
            draw_rect(376, 108, 24, 24, RGB(220, 50, 50));
            draw_glyph_o(329, 190, RGB(255, 150, 150));

        } else if (state == ST_LOBBY) {
            sceGuClearColor(RGB(20, 24, 40));
            sceGuClear(GU_COLOR_BUFFER_BIT);

            if (lobby_phase == 9) {
                // erro: tantas barras vermelhas quanto o numero do erro
                for (int e = 0; e < net_error; e++)
                    draw_rect(200 + e * 14, 120, 10, 30, RGB(230, 50, 50));
            } else {
                int blink = (frame / 20) % 2;
                if (lobby_phase < 2) {
                    // a ligar: barra amarela a piscar
                    if (blink) draw_rect(190, 128, 100, 16, RGB(255, 200, 40));
                } else {
                    // a procurar: eu (azul) e um quadrado cinza a piscar
                    draw_rect(190, 122, 28, 28, RGB(60, 160, 255));
                    draw_rect(262, 122, 28, 28, blink ? RGB(160, 160, 160) : RGB(60, 60, 70));
                }
            }

        } else {
            render_scene(frame);          // cenario 3D + personagens + tiros

            // HUD: minha vida (verde, esquerda) e do adversario (vermelho, direita)
            for (int s = 0; s < me.hp; s++)
                draw_rect(14 + s * 12, 14, 10, 8, RGB(80, 220, 80));
            for (int s = 0; s < foe.hp; s++)
                draw_rect(466 - (s + 1) * 12 + 2, 14, 10, 8, RGB(230, 70, 70));

            // HUD: rondas (cinza = por jogar, verde = ganhei, vermelho = perdi)
            for (int r = 0; r < MAX_ROUNDS; r++)
                draw_rect(205 + r * 14, 12, 10, 10, round_color(results[r]));

            int my_wins = is_host ? wins_a : wins_b;
            int mine = is_host ? 1 : 2;

            if (state == ST_COUNTDOWN) {
                float w = (float)timer;
                if (w < 0) w = 0;
                draw_rect(240 - w / 2, 60, w, 6, RGB(255, 255, 255));
            } else if (state == ST_ROUND_END) {
                draw_rect(225, 121, 30, 30, last_winner == mine ? RGB(80, 220, 80) : RGB(230, 70, 70));
            } else if (state == ST_MATCH_END) {
                draw_rect(0, 110, 480, 52, my_wins >= WINS_NEEDED ? RGB(60, 190, 70) : RGB(200, 50, 50));
            }
        }

        sceGuFinish();
        sceGuSync(0, 0);
        sceDisplayWaitVblankStart();
        sceGuSwapBuffers();
    }

    return 0;
}
