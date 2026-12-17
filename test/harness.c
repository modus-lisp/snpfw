/* harness.c -- run the compiled FWL code against a simulated host, print what it did.
 * The same simulated host as lean/DiffTest.lean, so the two outputs must be identical.
 * In the ROM the primitives are instructions (WRMSR/VMGEXIT/RDMSR, PVALIDATE, HLT); here
 * they are C functions with the semantics of Snpfw/Machine.lean. */
#include <stdio.h>
#include <stdint.h>
#include <setjmp.h>
#include <stdlib.h>

static uint64_t seed, nexit, nload;
static uint64_t validated[256]; static int nvalidated;
static jmp_buf stop;

static uint64_t mix(uint64_t z) {              /* splitmix64's finaliser */
  z += 0x9E3779B97F4A7C15ull;
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
  return z ^ (z >> 31);
}
/* The host's answer to exchange k of the run with this seed: mostly a proper PSC answer. */
static uint64_t host(uint64_t k) {
  uint64_t r = mix(seed * 1000003ull + k);
  if (r % 64 == 0) return r >> 4;               /* garbage */
  if (r % 64 == 1) return 0x15 | (1ull << 32);  /* "error 1" */
  return 0x15;
}
static int rmp0(uint64_t g) { return mix(seed ^ g ^ 0x5555ull) % 32 == 0; }
static int rmp(uint64_t g) {
  for (int i = 0; i < nvalidated; i++) if (validated[i] == g) return 1;
  return rmp0(g);
}

uint64_t fw_prim_vmgexit_msr(uint64_t req) {
  printf("msr 0x%llx\n", (unsigned long long)req);
  return host(nexit++);
}
uint64_t fw_prim_pvalidate(uint64_t gpa, uint64_t size, uint64_t validate) {
  printf("pv 0x%llx %llu %llu\n", (unsigned long long)gpa, (unsigned long long)size,
         (unsigned long long)validate);
  if ((gpa & 0xFFF) != 0 || size != 0) return 1;
  if (rmp(gpa) == (validate != 0)) return 0x100;
  validated[nvalidated++] = gpa;                /* validate = 1 is all the firmware asks */
  return 0;
}
void fw_prim_fail(uint64_t code) {
  printf("fail %llu\n", (unsigned long long)code);
  longjmp(stop, 1);
}
/* Memory: private bytes start as a function of the seed; [SHARED_LO, SHARED_HI) is the host's,
 * and each load sees what the host chooses at that moment (the n-th load: hostmem(n, a)). */
#define SHARED_LO 0x10000ull
#define SHARED_HI 0x11000ull
#define HDR SHARED_LO
static uint64_t waddr[4096]; static uint8_t wval[4096]; static int nwrites;
#define LOW (1u << 20)                          /* below 1 MB, writes go straight to an array */
static uint8_t lowval[LOW], lowset[LOW]; static uint32_t lowlist[LOW]; static int nlow;
static uint8_t mem0(uint64_t a) { return (uint8_t)mix(seed * 3 + a); }
static void put(uint64_t a, uint8_t v) {
  if (a < LOW) { if (!lowset[a]) { lowset[a] = 1; lowlist[nlow++] = (uint32_t)a; } lowval[a] = v; }
  else { waddr[nwrites] = a; wval[nwrites++] = v; }
}
static int boot_mode;                           /* the boot test's host */
static uint8_t pattern(uint64_t j) { return (uint8_t)mix(seed * 17 + j); }
#define BOUNCE 0x10100ull
#define BSHIFT 8
static uint8_t hostmem(uint64_t k, uint64_t a) {
  if (boot_mode) return a - BOUNCE < (1u << BSHIFT) ? pattern(a - BOUNCE) : (uint8_t)mix(seed + k + a);
  if (a - HDR < 8) return (uint8_t)((mix(seed * 7 + k) % 160) >> (8 * (a - HDR)));
  return (uint8_t)mix(seed * 5 + k * 0x10001ull + a);
}
static uint8_t memat(uint64_t a) {
  if (a < LOW) return lowset[a] ? lowval[a] : mem0(a);
  for (int i = nwrites - 1; i >= 0; i--) if (waddr[i] == a) return wval[i];
  return mem0(a);
}
static uint8_t seen(uint64_t a) {
  return (a >= SHARED_LO && a < SHARED_HI) ? hostmem(nload, a) : memat(a);
}
uint64_t fw_prim_load8(uint64_t a) { uint64_t v = seen(a); nload++; return v; }
uint64_t fw_prim_load64(uint64_t a) {
  uint64_t v = 0;
  for (int i = 0; i < 8; i++) v |= (uint64_t)seen(a + i) << (8 * i);
  nload++;
  return v;
}
static int quiet;                               /* the harness's own use of fw_sha256 */
void fw_prim_store8(uint64_t a, uint64_t v) {
  if (!quiet) printf("st 0x%llx 1\n", (unsigned long long)a);
  put(a, (uint8_t)v);
}
void fw_prim_store64(uint64_t a, uint64_t v) {
  printf("st 0x%llx 8\n", (unsigned long long)a);
  for (int i = 0; i < 8; i++) put(a + i, (uint8_t)(v >> (8 * i)));
}

uint64_t fw_validate_pages(uint64_t base, uint64_t npages);
uint64_t fw_copy_blob(uint64_t hdr, uint64_t src, uint64_t dst, uint64_t cap);

void fw_sha256(uint64_t src, uint64_t len, uint64_t dst);
static const uint64_t edge[] = {0, 1, 3, 55, 56, 57, 63, 64, 65, 119, 120, 128};
static uint64_t sha_len(void) { return seed <= 12 ? edge[seed - 1] : mix(seed + 99) % 300; }

uint64_t fw_verify_blob(uint64_t tbl, uint64_t area, uint64_t gi, uint64_t src, uint64_t len,
                        uint64_t dig);
/* The hashes table as QEMU builds it (cmdline, initrd, kernel entries), then one mutation. */
static const uint8_t guid_bytes[4][16] = {
  {0x37,0x94,0xe7,0x4d,0xd2,0xab,0x7f,0x42,0xb8,0x35,0xd5,0xb1,0x72,0xd2,0x04,0x5b},
  {0x31,0xf7,0xba,0x44,0x2f,0x3a,0xd7,0x4b,0x9a,0xf1,0x41,0xe2,0x91,0x69,0x78,0x1d},
  {0xd8,0x2d,0xd0,0x97,0x20,0xbd,0x94,0x4c,0xaa,0x78,0xe7,0x71,0x4d,0x36,0xab,0x2a},
  {0x06,0xd6,0x38,0x94,0x22,0x4f,0xc9,0x4c,0xb4,0x79,0xa7,0x93,0xd4,0x11,0xfd,0x21}};
static const uint64_t bad_elen[] = {0, 17, 49, 51, 200}, bad_tlen[] = {0, 17, 999, 117, 67};
static uint8_t table[256];
static void build_table(uint64_t gi, uint64_t area, uint64_t m, const uint8_t *digest) {
  for (int i = 0; i < 256; i++) table[i] = 0;
  for (int i = 0; i < 16; i++) table[i] = guid_bytes[3][i];
  table[16] = 168; table[17] = 0;
  for (int e = 0; e < 3; e++) {                 /* entry e holds GUID 2 - e */
    uint64_t pos = 18 + 50 * e, g = 2 - e;
    for (int i = 0; i < 16; i++) table[pos + i] = guid_bytes[g][i];
    table[pos + 16] = 50; table[pos + 17] = 0;
    for (int i = 0; i < 32; i++)
      table[pos + 18 + i] = g == gi ? digest[i] : (uint8_t)mix(seed * 13 + pos + i);
  }
  uint64_t at = 18 + 50 * (2 - gi), r = mix(seed + 23);
  switch (m) {
  case 4: table[at + 18 + seed % 32] ^= 1; break;
  case 5: table[at + 16] = (uint8_t)bad_elen[seed % 5]; table[at + 17] = 0; break;
  case 6: table[16] = (uint8_t)bad_tlen[seed % 5]; table[17] = (uint8_t)(bad_tlen[seed % 5] >> 8);
          break;
  case 7: table[seed % 16] ^= 0x40; break;
  case 8: table[at + seed % 16] ^= 0x40; break;
  case 9: table[r % area] = (uint8_t)(r >> 32); break;
  case 10: for (int i = 0; i < 16; i++) table[18 + i] = guid_bytes[gi][i]; break;
  }
}

static void reset(void) {
  nexit = 0; nload = 0; nvalidated = 0; nwrites = 0;
  while (nlow) lowset[lowlist[--nlow]] = 0;
}
/* The boot test's answers to IN: four little-endian sizes (setup, kernel, initrd, cmdline). */
static uint64_t boot_m;
static uint64_t boot_host(uint64_t k) {
  uint64_t r = mix(seed * 31 + k);
  if (boot_m == 7 && k == 4 * (seed % 4) + 3) return 1;   /* a size of 16 MB or more */
  switch (k % 4) {                    /* the firmware keeps the low byte of each */
  case 0: return r;
  case 1: return (r & ~0xFFull) | ((k == 1 ? 4 : 0) + r % 2);   /* setup: 0x400 or more */
  default: return r & ~0xFFull;
  }
}
/* Machine.lean's ioOut/ioIn: the width IN/OUT has (1, 2, else 4), the port in DX, the value's
   low bytes. */
static uint64_t io_width(uint64_t w) { return w == 1 ? 1 : w == 2 ? 2 : 4; }
static uint64_t io_mask(uint64_t w) { return w == 1 ? 0xFF : w == 2 ? 0xFFFF : 0xFFFFFFFF; }
uint64_t fw_prim_io_out(uint64_t w, uint64_t port, uint64_t v) {
  printf("out %llu 0x%llx 0x%llx\n", (unsigned long long)io_width(w),
         (unsigned long long)(port & 0xFFFF), (unsigned long long)(v & io_mask(w))); return 0;
}
uint64_t fw_prim_io_in(uint64_t w, uint64_t port) {
  printf("in %llu 0x%llx\n", (unsigned long long)io_width(w), (unsigned long long)(port & 0xFFFF));
  return boot_host(nexit++) & io_mask(w);
}
void fw_prim_handover(uint64_t e, uint64_t bp) {
  printf("handover 0x%llx 0x%llx\n", (unsigned long long)e, (unsigned long long)bp);
}
uint64_t fw_measured_boot(uint64_t tbl, uint64_t area, uint64_t kbuf, uint64_t kcap, uint64_t ibuf,
                          uint64_t icap, uint64_t cbuf, uint64_t ccap, uint64_t bounce,
                          uint64_t bshift, uint64_t desc, uint64_t dig, uint64_t zp, uint64_t ram, uint64_t sd);
static uint64_t boot_size(int which) {           /* what fwcfg-u32 will read: bytes of 4 answers */
  uint64_t v = 0;
  for (int b = 0; b < 4; b++) v |= (boot_host(4 * which + b) & 0xFF) << (8 * b);
  return v;
}
/* SHA-256 of N bytes of the pattern (what an item of N bytes arrives as), by the compiled code. */
static void pattern_digest(uint64_t off0, uint64_t n1, uint64_t n2, uint8_t *out) {
  uint64_t tmp = 0x90000;
  for (uint64_t i = 0; i < n1; i++) put(tmp + i, pattern(i & 0xFF));
  for (uint64_t i = 0; i < n2; i++) put(tmp + n1 + i, pattern(i & 0xFF));
  quiet = 1; fw_sha256(tmp, n1 + n2, off0); quiet = 0;
  for (int i = 0; i < 32; i++) out[i] = memat(off0 + i);
}

int main(int argc, char **argv) {
  int nseeds = argc > 1 ? atoi(argv[1]) : 1000;
  for (seed = 1; seed <= (uint64_t)nseeds; seed++) {
    uint64_t src = 0x30000, dst = 0x40000, len = sha_len();
    reset();
    printf("sha %llu len %llu\n", (unsigned long long)seed, (unsigned long long)len);
    fw_sha256(src, len, dst);
    printf("msg ");
    for (uint64_t a = src; a < src + len; a++) printf("%02x", memat(a));
    printf("\ndigest ");
    for (uint64_t a = dst; a < dst + 32; a++) printf("%02x", memat(a));
    printf("\n");
  }
  /* the boot test is slow on the Lean side (its memory is a chain of closures), so 1 in 60;
     every host mode still runs twice per 1000 */
  for (seed = 1; seed <= (uint64_t)nseeds / 60; seed++) {
    uint64_t tbl = 0x50000, kbuf = 0x60000, ibuf = 0x64000, cbuf = 0x66000, dig = 0x70000;
    uint64_t kcap = 2048, icap = 1024, ccap = 512, area = 176;
    uint8_t dk[32], di[32], dc[32];
    boot_m = seed % 8;
    reset();
    uint64_t ss = boot_size(0), ks = boot_size(1), is = boot_size(2), cs = boot_size(3);
    pattern_digest(0xA0000, ss & 0xFFFF, ks & 0xFFFF, dk);
    pattern_digest(0xA0100, is & 0xFFFF, 0, di);
    pattern_digest(0xA0200, cs & 0xFFFF, 0, dc);
    reset();
    for (int i = 0; i < 256; i++) table[i] = 0;
    for (int i = 0; i < 16; i++) table[i] = guid_bytes[3][i];
    table[16] = 168;
    const uint8_t *dg[3] = {dk, di, dc};
    for (int e = 0; e < 3; e++) {
      uint64_t pos = 18 + 50 * e, g = 2 - e;
      for (int i = 0; i < 16; i++) table[pos + i] = guid_bytes[g][i];
      table[pos + 16] = 50;
      for (int i = 0; i < 32; i++) table[pos + 18 + i] = dg[g][i];
    }
    if (boot_m >= 4 && boot_m <= 6) table[18 + 50 * (2 - (boot_m - 4)) + 18 + seed % 32] ^= 1;
    for (uint64_t i = 0; i < area; i++) put(tbl + i, table[i]);
    boot_mode = 1;
    printf("boot %llu m %llu sizes %llu %llu %llu %llu\n", (unsigned long long)seed,
           (unsigned long long)boot_m, (unsigned long long)ss, (unsigned long long)ks,
           (unsigned long long)is, (unsigned long long)cs);
    if (!setjmp(stop))
      printf("ok 0x%llx\n", (unsigned long long)fw_measured_boot(tbl, area, kbuf, kcap, ibuf, icap,
             cbuf, ccap, BOUNCE, BSHIFT, 0x10800, dig, 0x68000, 0x10000000 + (seed << 20),
             (seed & 1) ? 0x11800 : 0));
    boot_mode = 0;
  }
  for (seed = 1; seed <= (uint64_t)nseeds; seed++) {
    uint64_t tbl = 0x50000, src = 0x60000, dig = 0x70000, tmp = 0x80000;
    uint64_t gi = seed % 3, len = mix(seed + 5) % 200, area = 176 + (seed % 4) * 8;
    uint64_t m = mix(seed + 11) % 11;
    uint8_t digest[32];
    reset();
    quiet = 1; fw_sha256(src, len, tmp); quiet = 0;
    for (int i = 0; i < 32; i++) digest[i] = memat(tmp + i);
    reset();
    build_table(gi, area, m, digest);
    for (uint64_t i = 0; i < area; i++) put(tbl + i, table[i]);
    printf("hashes %llu gi %llu len %llu area %llu m %llu\n", (unsigned long long)seed,
           (unsigned long long)gi, (unsigned long long)len, (unsigned long long)area,
           (unsigned long long)m);
    if (!setjmp(stop))
      printf("ok 0x%llx\n", (unsigned long long)fw_verify_blob(tbl, area, gi, src, len, dig));
  }
  for (seed = 1; seed <= (uint64_t)nseeds; seed++) {
    uint64_t dst = 0x20000, cap = 64 + seed % 64;
    reset();
    printf("blob %llu cap %llu\n", (unsigned long long)seed, (unsigned long long)cap);
    if (!setjmp(stop))
      printf("ok 0x%llx\n", (unsigned long long)fw_copy_blob(HDR, HDR + 8, dst, cap));
    printf("mem");
    for (uint64_t a = dst - 4; a < dst + cap + 4; a++) printf(" %02x", memat(a));
    printf("\n");
  }
  for (seed = 1; seed <= (uint64_t)nseeds; seed++) {
    reset();
    uint64_t base = (mix(seed) & 0xFFFFF) << 12;
    if (seed % 7 == 0) base += 8;               /* misaligned: PVALIDATE must refuse */
    uint64_t n = mix(seed + 77) % 40;
    printf("run %llu base 0x%llx n %llu\n", (unsigned long long)seed,
           (unsigned long long)base, (unsigned long long)n);
    if (!setjmp(stop))
      printf("ok 0x%llx\n", (unsigned long long)fw_validate_pages(base, n));
  }
  return 0;
}
