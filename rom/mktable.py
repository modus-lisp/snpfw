#!/usr/bin/env python3
"""rom/mktable.py OUT K I C -- a SEV hashes table, for loading at 0x12000 (rom.fw), laid out as
QEMU's sev_add_kernel_loader_hashes does: table GUID, u16 length 168, then cmdline, initrd
and kernel entries (GUID, u16 length 50, SHA-256), padded to 176 bytes.  K, I, C are hex
digests (rom/build.sh's measuring ROM prints them).  Under SEV QEMU writes this table itself
(kernel-hashes=on); without SEV, QEMU's -device loader puts this file there."""
import sys, uuid, struct
TABLE = "9438d606-4f22-4cc9-b479-a793d411fd21"
KERNEL = "4de79437-abd2-427f-b835-d5b172d2045b"
INITRD = "44baf731-3a2f-4bd7-9af1-41e29169781d"
CMDLINE = "97d02dd8-bd20-4c94-aa78-e7714d36ab2a"
out, k, i, c = sys.argv[1:5]
def entry(g, h):
    return uuid.UUID(g).bytes_le + struct.pack("<H", 50) + bytes.fromhex(h)
body = entry(CMDLINE, c) + entry(INITRD, i) + entry(KERNEL, k)
t = uuid.UUID(TABLE).bytes_le + struct.pack("<H", 18 + len(body)) + body
t += bytes(176 - len(t))
open(out, "wb").write(t)
