#!/bin/sh
# rom/stub-kernel.sh OUT -- a 5 KB bzImage that is not Linux: a boot-protocol 2.15 header (64-bit
# entry, relocatable) and, at startup_64, code that writes "snpfw-stub: handed over", the zero
# page's setup_data and, if that is not 0, the entry's type/length word and the first word of
# the blob its payload points at, to COM1, and halts.  It needs nothing from the firmware but the hand-over itself, so it tells "the
# measured boot handed over" apart from what a real kernel does next (under SEV-SNP its OUT is a
# #VC that rom/handlers.S's handler, still installed, serves through the GHCB).
set -e
out=${1:?usage: rom/stub-kernel.sh OUT}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/entry.S" <<'S'
        .code64
        .org    0x200                   /* startup_64: the 64-bit entry, 0x200 into the kernel */
        movq    %rsi, %rbx              /* the zero page */
        leaq    msg(%rip), %rsi
        call    str
        movq    0x250(%rbx), %rbp       /* hdr.setup_data */
        movq    %rbp, %rdi
        call    hex
        testq   %rbp, %rbp
        jz      1f
        leaq    msg2(%rip), %rsi        /* the entry's type and length, the blob's magic */
        call    str
        movq    8(%rbp), %rdi
        call    hex
        leaq    msg3(%rip), %rsi
        call    str
        movl    16(%rbp), %eax
        movq    (%rax), %rdi
        call    hex
1:      movb    $10, %al
        call    out
2:      cli
        hlt
        jmp     2b
str:    lodsb
        testb   %al, %al
        jz      1f
        call    out
        jmp     str
1:      ret
hex:    movl    $16, %ecx
1:      rolq    $4, %rdi
        movl    %edi, %eax
        andl    $15, %eax
        addb    $'0', %al
        cmpb    $'9', %al
        jbe     2f
        addb    $('a' - '9' - 1), %al
2:      call    out
        loop    1b
        ret
out:    movw    $0x3f8, %dx
        outb    %al, %dx
        ret
msg:    .asciz  "snpfw-stub: handed over, setup_data "
msg2:   .asciz  " type/len "
msg3:   .asciz  " blob "
        .org    0x1000
S
as --64 -o "$tmp/entry.o" "$tmp/entry.S"
objcopy -O binary -j .text "$tmp/entry.o" "$tmp/pm.bin"
python3 - "$tmp/pm.bin" "$out" <<'P'
import struct, sys
pm = open(sys.argv[1], "rb").read()
setup = bytearray(1024)                        # setup_sects 1: two sectors
setup[0x1f1] = 1
struct.pack_into("<H", setup, 0x1fe, 0xAA55)
setup[0x200:0x202] = b"\xeb\x6a"               # jump over the header; 0x201 is its length
setup[0x202:0x206] = b"HdrS"
struct.pack_into("<H", setup, 0x206, 0x020f)   # protocol 2.15
setup[0x211] = 0x01                            # loadflags: LOADED_HIGH
struct.pack_into("<I", setup, 0x214, 0x100000) # code32_start
struct.pack_into("<I", setup, 0x22c, 0x7fffffff)  # initrd_addr_max
struct.pack_into("<I", setup, 0x230, 0x200000) # kernel_alignment
setup[0x234] = 1                               # relocatable_kernel
struct.pack_into("<H", setup, 0x236, 0x0001)   # xloadflags: XLF_KERNEL_64
struct.pack_into("<I", setup, 0x238, 2048)     # cmdline_size
struct.pack_into("<I", setup, 0x260, 0x400000) # init_size
open(sys.argv[2], "wb").write(bytes(setup) + pm)
P
