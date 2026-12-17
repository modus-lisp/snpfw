/* test-init.c -- the initrd's /init for rom/qemu-test.sh: print the command line, power off. */
#include <unistd.h>
#include <fcntl.h>
#include <string.h>
#include <sys/reboot.h>
#include <sys/mount.h>
int main(void) {
  mount("devtmpfs", "/dev", "devtmpfs", 0, 0);
  int c = open("/dev/console", O_RDWR); if (c >= 0) { dup2(c, 1); dup2(c, 2); }
  mount("proc", "/proc", "proc", 0, 0);
  int fd = open("/proc/cmdline", O_RDONLY); char b[512] = {0};
  if (fd >= 0) { read(fd, b, sizeof b - 1); close(fd); }
  const char *m = "snpfw-init: up, cmdline: ";
  write(1, m, strlen(m)); write(1, b, strlen(b));
  sync(); reboot(RB_POWER_OFF); return 0;
}
