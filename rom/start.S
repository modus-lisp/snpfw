/* start.S -- from the reset vector to fw_reset32: the 16-bit start, protected mode and the data
 * segments, the 32-bit #GP handler, the GDT and the 32-bit IDT.
 *
 * PROVED, as bytes: lean/mkhandlers.py puts what this assembles to in lean/Snpfw/Gen/Start.lean, the ROM
 * takes it from there (fwlc --start; a test build with one of the -D options below assembles this file),
 * and lean/Snpfw/Proofs/Start.lean runs it on lean/Snpfw/Fwl/Start.lean's machine.  Two pieces: .start at
 * 0xfffff000 and the reset vector at 0xfffffff0 (lean/Snpfw/Fwl/RomFile.lean).  fw_reset32 has a fixed address,
 * 0xfffff180 + 264.
 *
 * Then fw_reset32 (Lean's bytes too: SEV detection, the identity map, which sets the C-bit everywhere
 * except the fw_cfg DMA descriptor and the bounce buffer, the switch to long mode).
 */
        .set ROMBASE, 0xffff0000

        .section .start, "ax"
        .code16
        .globl  start16
start16:
        cli
        cld
        lgdtl   %cs:(gdt_desc - ROMBASE)
        movl    %cr0, %eax
        orl     $1, %eax
        movl    %eax, %cr0
        ljmpl   $0x08, $start32

        .code32
        .globl  start32
start32:
        movw    $0x18, %ax
        movw    %ax, %ds
        movw    %ax, %es
        movw    %ax, %ss
        movw    %ax, %fs
        movw    %ax, %gs
        /* A stack and an IDT for one fault: fw_reset32's first instruction reads SEV_STATUS,
           which faults (#GP) where the MSR does not exist (no SEV, KVM without it, other
           vendors).  The handler makes the read 0 (EDX:EAX) and steps over the RDMSR.  Its frame
           is 0x8ff0-0x8fff, in the pages the launch validates under SNP (Footer.lean's
           snpPages) and that the page tables overwrite after.  M32's rdmsr rule is this. */
        movl    $0x9000, %esp
        lidtl   idt_desc
        /* fw_reset32 (lean/Snpfw/Fwl/Reset32.lean, proved in Proofs/Snp32.lean, Reset32.lean): SEV
           detection into ESI, the page tables at 0x1000, the switch to long mode and the far
           jump to fw_entry through the 64-bit code segment 0x10 below. */
#ifdef PT_TEST  /* rom/pt-test.sh: as if CPUID 0x8000001f EBX[5:0] = PT_TEST and SEV is on;
                   fwlc --reset32-pt halts after the tables */
        movl    $PT_TEST, %ecx
        andl    $63, %ecx
        subl    $32, %ecx
        movl    $1, %esi
        shll    %cl, %esi
        jmp     fw_pt32
#endif
#ifdef SNP_TEST /* rom/snp-entry-test.sh: fw_reset32 after its RDMSR, as if SEV_STATUS read SNP_TEST */
        movl    $0xc0010131, %ecx
        movl    $SNP_TEST, %eax
        xorl    %edx, %edx
        jmp     fw_reset32 + 7
#endif
#ifdef GP_TEST  /* rom/snp-entry-test.sh: a RDMSR that faults (KVM: an MSR it does not know), at
                   the place the handler serves, or one byte on (GP_STRAY), where it must halt */
        movl    $0x12345678, %eax
        movl    %eax, %edx
        movl    $GP_TEST, %ecx
#ifdef GP_STRAY
        nop
gp_at:  nop
#else
gp_at:
#endif
        rdmsr
1:      hlt
        jmp     1b
#endif
        jmp     fw_reset32

        /* #GP: the error code, then EIP, CS, EFLAGS.  Only fw_reset32's RDMSR may fault, so
           anything else halts.  Under SEV-SNP the host can inject a #GP anywhere: at that RDMSR
           it makes SEV_STATUS read 0, and then the CPUID of the path without SEV is a #VC, for
           which there is no gate here: this handler, which halts, or a shutdown.  A second #GP injected at that CPUID, also two
           bytes, halts here; without this check it would skip it with EAX = 0, "no SEV", and the
           tables would have no C-bit.  (Every other vector: no gate, which is a #GP itself, or a shutdown.)  An event with no
           error code has CS where the EIP is looked for, and halts. */
#ifndef GP_TEST
        .set    gp_at, fw_reset32 + 5
#endif
        .globl  gp_fault
gp_fault:
        cmpl    $gp_at, 4(%esp)
        jne     1f
        addl    $4, %esp
        xorl    %eax, %eax
        xorl    %edx, %edx
        addl    $2, (%esp)
        iretl
1:      hlt
        jmp     1b

        .p2align 3
        .globl  gdt
gdt:    .quad   0
        .quad   0x00cf9b000000ffff      /* 0x08: 32-bit code */
        .quad   0x00af9b000000ffff      /* 0x10: 64-bit code (Linux's __BOOT_CS) */
        .quad   0x00cf93000000ffff      /* 0x18: data (Linux's __BOOT_DS) */
        .globl  gdt_desc
gdt_desc:
        .word   gdt_desc - gdt - 1
        .long   gdt
        .p2align 3
        .globl  idt
idt:    .fill   13, 8, 0                /* vectors 0-12: none (a fault there triple-faults) */
        .word   gp_fault - ROMBASE      /* 13, #GP: a 32-bit interrupt gate, CS 0x08 */
        .word   0x08
        .word   0x8e00
        .word   0xffff                  /* gp_fault's high half: the ROM is at 0xffff0000 */
        .globl  idt_desc
idt_desc:
        .word   idt_desc - idt - 1
        .long   idt

        .section .reset, "ax"
        .code16
        jmp     start16
        .p2align 4, 0xf4

        .section .note.GNU-stack, "", @progbits
