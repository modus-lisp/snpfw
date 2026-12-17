/* report-init.c -- the initrd's /init for rom/snp-launch-test.sh with SNP_REPORT: load the
 * sev-guest driver and what it needs (the modules /lib/load-order names, one per line, in
 * that order: there is no modprobe to load gcm(aes) on demand), ask the PSP for an attestation report
 * through /dev/sev-guest (SNP_GET_REPORT, include/uapi/linux/sev-guest.h), print the fields the
 * test checks and the whole report in hex, power off.  The report's layout is the SNP firmware
 * ABI's (ATTESTATION_REPORT, table 22 of AMD's 56860): MEASUREMENT at 0x90, 48 bytes. */
#include <unistd.h>
#include <fcntl.h>
#include <string.h>
#include <stdio.h>
#include <stdint.h>
#include <errno.h>
#include <sys/ioctl.h>
#include <sys/reboot.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/klog.h>

struct snp_report_req { uint8_t user_data[64]; uint32_t vmpl; uint8_t rsvd[28]; };
struct snp_report_resp { uint8_t data[4000]; };
struct snp_guest_request_ioctl {
  uint8_t msg_version; uint64_t req_data; uint64_t resp_data; uint64_t exitinfo2;
};
#define SNP_GET_REPORT _IOWR('S', 0x0, struct snp_guest_request_ioctl)

static void hex(const char *tag, const uint8_t *p, size_t n) {
  printf("snpfw-report: %s ", tag);
  for (size_t i = 0; i < n; i++) printf("%02x", p[i]);
  printf("\n");
}

static int load(const char *path) {
  static char buf[1 << 20];
  int fd = open(path, O_RDONLY); if (fd < 0) return -1;
  ssize_t n = read(fd, buf, sizeof buf); close(fd);
  if (n <= 0 || n == sizeof buf) return -1;
  return syscall(SYS_init_module, buf, (unsigned long) n, "");
}

static void done(void) { fflush(stdout); sync(); reboot(RB_POWER_OFF); }

int main(void) {
  mount("devtmpfs", "/dev", "devtmpfs", 0, 0);
  int c = open("/dev/console", O_RDWR); if (c >= 0) { dup2(c, 1); dup2(c, 2); }
  setvbuf(stdout, 0, _IONBF, 0);
  printf("snpfw-init: up\n");
  FILE *order = fopen("/lib/load-order", "r"); char mod[256];
  while (order && fgets(mod, sizeof mod, order)) {
    mod[strcspn(mod, "\n")] = 0;
    if (load(mod) != 0 && errno != EEXIST) {
      printf("snpfw-report: fail: loading %s: %s\n", mod, strerror(errno)); done();
    }
  }
  klogctl(6, 0, 0);   /* SYSLOG_ACTION_CONSOLE_OFF: no kernel message inside the lines below */
  int fd = -1;
  for (int i = 0; i < 50 && fd < 0; i++) {   /* the misc device's node may come a moment later */
    fd = open("/dev/sev-guest", O_RDWR); if (fd < 0) usleep(100000);
  }
  if (fd < 0) { printf("snpfw-report: fail: /dev/sev-guest: %s\n", strerror(errno)); done(); }
  static struct snp_report_req req; static struct snp_report_resp resp;
  for (int i = 0; i < 64; i++) req.user_data[i] = (uint8_t) i;  /* echoed as REPORT_DATA */
  struct snp_guest_request_ioctl g = { 1, (uint64_t) (uintptr_t) &req, (uint64_t) (uintptr_t) &resp, 0 };
  if (ioctl(fd, SNP_GET_REPORT, &g) != 0) {
    printf("snpfw-report: fail: SNP_GET_REPORT: %s exitinfo2 %llx\n", strerror(errno),
           (unsigned long long) g.exitinfo2); done();
  }
  uint32_t status, size; memcpy(&status, resp.data, 4); memcpy(&size, resp.data + 4, 4);
  const uint8_t *r = resp.data + 32;
  if (status != 0 || size < 0x2a0 || size > sizeof resp.data - 32) {
    printf("snpfw-report: fail: status %u size %u\n", status, size); done();
  }
  uint32_t ver, vmpl; uint64_t policy;
  memcpy(&ver, r, 4); memcpy(&policy, r + 8, 8); memcpy(&vmpl, r + 0x30, 4);
  printf("snpfw-report: version %u policy %llx vmpl %u\n", ver, (unsigned long long) policy, vmpl);
  hex("report_data", r + 0x50, 64);
  hex("measurement", r + 0x90, 48);
  for (uint32_t o = 0; o < size; o += 64) {   /* the whole report, 64 bytes a line */
    char tag[32]; snprintf(tag, sizeof tag, "report+%03x", o);
    hex(tag, r + o, size - o < 64 ? size - o : 64);
  }
  printf("snpfw-report: end\n");
  done(); return 0;
}
