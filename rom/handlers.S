/* handlers.S -- the 64-bit exception handlers, the GHCB's two protocols, the two primitives without
 * a routine of their own (PVALIDATE, the GHCB MSR protocol), and the 64-bit set-up (fw_setup).
 *
 * The ROM does not contain GNU as's output for this file: fwl's lean/mkhandlers.py turns it into a
 * list of bytes and offsets, lean/Snpfw/Gen/Handlers.lean, and Lean puts those in the ROM (Fwl/RomFile.lean),
 * at 0xfffff400.  So what Lean proves about the bytes is about the ROM; this file being the
 * one they came from only matters to a reader (test/handlers.sh checks that).
 *
 * Written for a small machine model: memory is read and written 8 aligned bytes at a time (but for
 * single bytes of the ROM), and no instruction begins with 0x66 or is a port instruction, but
 * com1_out's OUT, not run under SEV-SNP: vc_handler decides by the bytes at RIP, also when the host
 * injects a #VC in here.
 */
#ifndef GHCB
        .set GHCB, 0x15000
#endif
        .set GHCB_MSR, 0xc0010130
        .set SEV_STATUS_MSR, 0xc0010131
        .set ROMBASE, 0xffff0000

        .section .handlers, "ax"
        .code64
        .globl  snp_terminate, snp_terminate_version, snp_active, msr_proto, make_shared, ghcb_wrmsr
        .globl  com1_str

/* Termination requests carry reason set 0xf (QEMU logs it with -d guest_errors), to tell
   them from Linux's (sets 0 and 1): code 0 general, 1 the GHCB protocol version. */
snp_terminate:
        movq    $0xf100, %rax           /* terminate: set 0xf, code 0 */
        jmp     7f
snp_terminate_version:
        movq    $0x1f100, %rax          /* terminate: set 0xf, code 1 (protocol version) */
7:      call    msr_proto
6:      hlt
        jmp     6b

/* EAX = 1 under SEV-SNP, else 0: a C-bit in PML4[0] (any SEV), then SEV_STATUS bit 2.
   RAX, RCX, RDX change. */
snp_active:
        movq    0x1000, %rax
        shrq    $32, %rax
        andl    $0xfffff, %eax
        jz      1f
        movl    $SEV_STATUS_MSR, %ecx
        rdmsr
        shrl    $2, %eax
        andl    $1, %eax
1:      ret

/* The two primitives without a routine in the image (Fwl/Encode.lean): the compiled code
   calls them by symbol, and Fwl/Machine.lean's MExec.callSym takes each to behave as
   Machine.lean's Prim.vmgexitMsr and Prim.pvalidate say (Proofs/PrimCalls.lean: they do).  SysV: arguments
   in RDI, RSI, RDX, the answer in RAX; RCX, RDX, R8 and the flags change, the callee-saved
   registers do not.  Without SEV-SNP there is no GHCB and no RMP: they answer as a host that
   does every page-state change (0x015), and as PVALIDATE on pages not yet valid (0, or 1 for
   a bad address or size, as the model does); the firmware never validates a page twice
   (Proofs/Validate.lean), so those answers are ones the model can give. */
        .globl  fw_prim_vmgexit_msr
fw_prim_vmgexit_msr:
#ifdef SNP_TRACE
        movl    $'P', %eax
        call    trace_low
#endif
        call    snp_active
        testl   %eax, %eax
        jz      1f
        movq    %rdi, %rax
        jmp     msr_proto               /* returns the host's answer */
1:      movl    $0x015, %eax
        ret

        .globl  fw_prim_pvalidate
fw_prim_pvalidate:
#ifdef SNP_TRACE
        movl    $'V', %eax
        call    trace_low
#endif
        movq    %rdx, %r8
        call    snp_active
        testl   %eax, %eax
        jz      2f
        movq    %rdi, %rax              /* the page */
        movl    %esi, %ecx              /* size: 0 = 4 KB */
        movl    %r8d, %edx              /* 1 = validate */
        .byte   0xf2, 0x0f, 0x01, 0xff  /* PVALIDATE */
        movl    %eax, %eax              /* the answer, zero-extended; the flags stay */
        jnc     1f
        testl   %eax, %eax
        jnz     1f
        movl    $0x100, %eax            /* CF: the bit already had the value: nothing changed */
1:      ret
2:      movl    $1, %eax                /* no SNP: FAIL_INPUT for a bad address or size, as */
        testq   $0xfff, %rdi            /* the model, else 0 */
        jnz     1b
        testq   %rsi, %rsi
        jnz     1b
        xorl    %eax, %eax
        ret

/* GHCB MSR protocol: RAX the request; RAX the answer.  RCX, RDX change. */
msr_proto:
        movl    $GHCB_MSR, %ecx
        movq    %rax, %rdx
        shrq    $32, %rdx
        wrmsr
        .byte   0xf3, 0x0f, 0x01, 0xd9  /* VMGEXIT (rep vmmcall) */
        rdmsr
        shlq    $32, %rdx
        orq     %rdx, %rax
        ret

/* Page-state change of the 4 KB page at RDI to shared (MSR protocol); halts on refusal. */
make_shared:
        movq    $2, %rax                /* operation: shared */
        shlq    $52, %rax
        orq     %rdi, %rax
        orq     $0x014, %rax
        call    msr_proto
        movq    %rax, %rdx
        andl    $0xfff, %edx
        cmpl    $0x015, %edx
        jne     snp_terminate
        shrq    $32, %rax               /* the error code */
        jnz     snp_terminate
        ret

/* One IOIO exit through the GHCB: RDI = SW_EXITINFO1, RAX = the value (OUT).  Returns RAX =
   the GHCB's RAX (IN), RDX = SW_EXITINFO1's low 32 bits after the exit (0 = success), and
   CF set if the host did not mark RAX valid.  RCX changes. */
ghcb_io:
        movq    $0x7b, GHCB + 0x390     /* SW_EXITCODE: IOIO */
        movq    %rdi, GHCB + 0x398      /* SW_EXITINFO1 */
        movq    $0, GHCB + 0x3a0        /* SW_EXITINFO2 */
        movq    %rax, GHCB + 0x1f8      /* RAX */
        movq    $1, %rax
        shlq    $63, %rax
        movq    %rax, GHCB + 0x3f0      /* valid: RAX (offset 0x1f8 = bit 63) */
        movq    $7, %rax
        shlq    $50, %rax
        movq    %rax, GHCB + 0x3f8      /* valid: exit code, info 1, info 2 (bits 114-116) */
        movq    $0x20000, GHCB + 0xff8  /* bytes 2-3: protocol version 2; 4-7: usage, standard */
        movl    $GHCB_MSR, %ecx
        movl    $GHCB, %eax
        xorl    %edx, %edx
        wrmsr
        .byte   0xf3, 0x0f, 0x01, 0xd9  /* VMGEXIT */
        movq    GHCB + 0x398, %rdx
        movl    %edx, %edx
        movq    GHCB + 0x3f0, %rax
        btq     $63, %rax               /* CF = RAX valid */
        cmc
        movq    GHCB + 0x1f8, %rax
        ret

/* One MSR write through the GHCB (exit 0x7C, SW_EXITINFO1 1): ECX the MSR, EDX:EAX the value.
   Stops the guest if the host reports an error.  RAX, RCX, RDX change. */
ghcb_wrmsr:
        movq    %rax, GHCB + 0x1f8      /* RAX */
        movq    %rcx, GHCB + 0x308      /* RCX */
        movq    %rdx, GHCB + 0x310      /* RDX */
        movq    $0x7c, GHCB + 0x390     /* SW_EXITCODE: MSR */
        movq    $1, GHCB + 0x398        /* SW_EXITINFO1: write */
        movq    $0, GHCB + 0x3a0
        movq    $1, %rax
        shlq    $63, %rax
        movq    %rax, GHCB + 0x3f0      /* valid: RAX (bit 63) */
        movq    $7, %rax
        shlq    $50, %rax
        btsq    $33, %rax               /* RCX: bit 97 */
        btsq    $34, %rax               /* RDX: bit 98 */
        movq    %rax, GHCB + 0x3f8      /* valid: RCX, RDX (97, 98), exit code, info 1, 2 */
        movq    $0x20000, GHCB + 0xff8
        movl    $GHCB_MSR, %ecx
        movl    $GHCB, %eax
        xorl    %edx, %edx
        wrmsr
        .byte   0xf3, 0x0f, 0x01, 0xd9  /* VMGEXIT */
        movq    GHCB + 0x398, %rax
        testl   %eax, %eax
        jnz     snp_terminate
        ret

/* #VC (vector 29): the error code is the exit code.  Only IOIO, from the six port instructions
   the primitives' routines use (Fwl/Encode.lean, PrimOp.routine): OUT DX,AL/AX/EAX (EE, 66 EF,
   EF) and IN AL/AX/EAX,DX (EC, 66 ED, ED).  Anything else is fatal. */
vc_handler:
        pushq   %rax                    /* 32(%rsp) */
        pushq   %rcx                    /* 24 */
        pushq   %rdx                    /* 16 */
        pushq   %rsi                    /* 8 */
        pushq   %rdi                    /* 0; the exit code at 40, RIP at 48 */
        cmpq    $0x7b, 40(%rsp)
        jne     vc_fatal
        movq    48(%rsp), %rsi
        movzbl  (%rsi), %eax
        movl    $1, %ecx                /* instruction length */
        movl    $0x10, %edi             /* IOIO_DATA_8 */
        cmpb    $0x66, %al
        jne     1f
        movzbl  1(%rsi), %eax
        movl    $2, %ecx
        movl    $0x20, %edi             /* IOIO_DATA_16 */
        cmpb    $0xed, %al
        je      3f
        cmpb    $0xef, %al
        je      3f
        jmp     vc_fatal
1:      cmpb    $0xec, %al
        je      3f
        cmpb    $0xee, %al
        je      3f
        movl    $0x40, %edi             /* IOIO_DATA_32 */
        cmpb    $0xed, %al
        je      3f
        cmpb    $0xef, %al
        jne     vc_fatal
3:      addq    %rcx, 48(%rsp)          /* step over the instruction */
        shrl    $1, %eax                /* opcode bit 1: EC, ED IN (type 1); EE, EF OUT */
        andl    $1, %eax
        xorl    $1, %eax
        orl     %eax, %edi
        orl     $0x200, %edi            /* IOIO_ADDR_64 */
        /* What the host is told: for OUT the bytes written, not the rest of RAX; for IN nothing. */
        movl    %edi, %ecx
        movq    32(%rsp), %rax
        testl   $0x40, %ecx
        jnz     2f
        testl   $0x20, %ecx
        jnz     1f
        movzbl  %al, %eax
        jmp     4f
1:      movzwl  %ax, %eax
        jmp     4f
2:      movl    %eax, %eax
4:      testl   $1, %ecx
        jz      4f
        xorl    %eax, %eax
4:      movq    16(%rsp), %rdx          /* the port: DX */
        movzwl  %dx, %edx
        shll    $16, %edx
        orl     %edx, %edi
        pushq   %rcx
        call    ghcb_io
        popq    %rcx                    /* (the flags stay) */
        jc      4f                      /* RAX not valid: fatal only for IN, below */
        testl   %edx, %edx
        jnz     vc_fatal
        testl   $1, %ecx
        jz      5f                      /* OUT: done */
        jmp     6f
4:      testl   %edx, %edx
        jnz     vc_fatal
        testl   $1, %ecx
        jnz     vc_fatal                /* IN without an answer */
        jmp     5f
6:      movq    32(%rsp), %rdx          /* IN: merge the answer as the instruction would */
        testl   $0x40, %ecx
        jnz     8f                      /* 32-bit: zero-extends */
        testl   $0x20, %ecx
        jnz     7f
        movzbl  %al, %eax
        andq    $-0x100, %rdx
        orq     %rdx, %rax
        jmp     9f
7:      movzwl  %ax, %eax
        andq    $-0x10000, %rdx
        orq     %rdx, %rax
        jmp     9f
8:      movl    %eax, %eax
9:      movq    %rax, 32(%rsp)
5:      popq    %rdi
        popq    %rsi
        popq    %rdx
        popq    %rcx
        popq    %rax
        addq    $8, %rsp                /* the error code */
        iretq

/* Print "snpfw: #VC " and the exit code (40(%rsp)) in hex on COM1 through the GHCB, then ask the
   host to terminate the guest, and halt. */
vc_fatal:
        leaq    vc_msg(%rip), %rsi
        call    com1_str
        movq    40(%rsp), %rsi          /* the exit code */
        call    com1_hex
        leaq    vc_rip(%rip), %rsi
        call    com1_str
        movq    48(%rsp), %rsi          /* RIP: for IOIO already stepped over the instruction */
        call    com1_hex
        leaq    vc_cr2(%rip), %rsi
        call    com1_str
        movq    %cr2, %rsi
        call    com1_hex
        movl    $10, %eax
        call    com1_out
        jmp     snp_terminate

/* The string at RSI on COM1.  RSI moves past it; RAX, RCX, RDX, RDI change. */
com1_str:
        movzbl  (%rsi), %eax
        testl   %eax, %eax
        jz      1f
        call    com1_out
        incq    %rsi
        jmp     com1_str
1:      ret

/* RSI in 16 hex digits on COM1.  RAX, RCX, RDX, RDI, R8 change. */
com1_hex:
        movl    $16, %r8d
1:      rolq    $4, %rsi                /* the next nibble, most significant first */
        movl    %esi, %eax
        andl    $15, %eax
        cmpl    $10, %eax
        jb      2f
        addl    $39, %eax               /* 'a' - '0' - 10 */
2:      addl    $48, %eax
        call    com1_out
        decl    %r8d
        jnz     1b
        ret

/* AL on COM1 (0x3f8): through the GHCB under SEV-SNP, errors ignored, else by OUT.  RAX, RCX, RDX,
   RDI change. */
com1_out:
        movzbl  %al, %edi
        call    snp_active
        testl   %eax, %eax
        movl    %edi, %eax              /* (the flags stay) */
        jz      1f
        movl    $(0x3f8 << 16) | 0x210, %edi   /* OUT, IOIO_DATA_8, IOIO_ADDR_64, port */
        jmp     ghcb_io
1:      movl    $0x3f8, %edx
        outb    %al, %dx
        ret

/* Any other exception (vectors 0-31 but 29): name it on COM1 and stop, rather than a triple
   fault that ends the guest without a word.  Each stub pushes 0 where the CPU pushes no error
   code, then its vector. */
exc_common:
        leaq    exc_msg(%rip), %rsi
        call    com1_str
        movq    (%rsp), %rsi            /* the vector */
        call    com1_hex
        leaq    exc_err(%rip), %rsi
        call    com1_str
        movq    8(%rsp), %rsi           /* the error code */
        call    com1_hex
        leaq    vc_rip(%rip), %rsi
        call    com1_str
        movq    16(%rsp), %rsi          /* RIP */
        call    com1_hex
        leaq    vc_cr2(%rip), %rsi
        call    com1_str
        movq    %cr2, %rsi
        call    com1_hex
        movl    $10, %eax
        call    com1_out
        call    snp_active
        testl   %eax, %eax
        jnz     snp_terminate
1:      cli
        hlt
        jmp     1b

        .irp v, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,30,31
exc_\v:
        .if \v != 8 && \v != 10 && \v != 11 && \v != 12 && \v != 13 && \v != 14 && \v != 17 && \v != 21 && \v != 30
        pushq   $0
        .endif
        pushq   $\v
        jmp     exc_common
        .endr

/* Between fw_reset32's far jump and the compiled program: fw_snp_entry, which calls fw_setup:
   a TSS and the exception handlers' two stacks; then, under SEV-SNP (GHCB spec 2.0, MSR protocol),
     1. GHCB protocol version 2 must be in the host's range (SEV_INFO);
     2. page-state change to shared: the fw_cfg DMA descriptor page (0x10000), the bounce buffer
        (0x30000-0x3ffff) and the GHCB page; none was validated by the launch (Footer.lean's
        snpPages), so there is nothing to rescind;
     3. the GHCB page mapped without the C-bit (its 4 KB entry in the table at 0x8000);
     4. the GHCB page zeroed and its GPA registered;
     5. the MTRRs on (also without SEV-SNP), and the other CPUs started once, to wait for Linux.
   A failure asks the host to end the guest, and halts.  Memory it writes: that table entry, the first 256
   bytes of IST_PAGE, the GHCB page, the stack.  Every register changes.  Proved: Proofs/Setup.lean. */
        .set IST_PAGE, 0x70000          /* a GDT for LTR, the TSS, IST1 and IST2 */
        .set TSS, IST_PAGE + 0x84       /* so that its IST1 and IST2 are aligned */
        /* Where fw_reset32's far jump lands, in 64-bit mode.  fw_entry is the compiled program's. */
        .globl  fw_snp_entry
fw_snp_entry:
        movl    $0x80000, %esp          /* fw_entry sets the same */
        call    fw_setup
#ifdef SNP_TRACE
        leaq    trace_entry(%rip), %rsi
        call    com1_str
#endif
#ifdef EXC_TEST /* rom/snp-entry-test.sh: an exception, for the handlers' stacks; first
                   let QEMU's `nmi` in: the local APIC on, LINT1 an NMI (not with EXC_TEST=2,
                   for a run under SNP, where MMIO is a #VC nothing serves) */
#if EXC_TEST != 2
        movl    $0xfee00000, %eax
        movl    $0x1ff, 0xf0(%rax)
        movl    $0x400, 0x360(%rax)
#endif
        ud2
#endif
        jmp     fw_entry

fw_setup:
        /* The TSS, for its two IST stacks: 1 for every exception but #VC, 2 for #VC.  LTR marks its
           descriptor busy, so that is in RAM; afterwards the GDT is the ROM's. */
        movl    $IST_PAGE, %edi
        xorl    %eax, %eax
        movl    $32, %ecx
        rep stosq
        movabsq $(0x0000890000000067 | (TSS << 16)), %rax
        movq    %rax, IST_PAGE + 8      /* 0x67 + 1 bytes at TSS, present, 64-bit TSS */
        movq    $(IST_PAGE + 0x800), TSS + 36   /* IST1's top */
        movq    $(IST_PAGE + 0x1000), TSS + 44  /* IST2's */
        lgdtq   ist_gdt_desc(%rip)
        movl    $8, %eax
        ltr     %ax
        lgdtq   gdt64_desc(%rip)
        lidtq   idt64_desc(%rip)
setup_idt:                              /* from here on an event ends in the handlers above */
        call    snp_active
        testl   %eax, %eax
        jz      2f

        movq    $0x002, %rax            /* SEV_INFO request */
        call    msr_proto
        movq    %rax, %rdx
        andl    $0xfff, %edx
        cmpl    $0x001, %edx
        jne     snp_terminate_version
        movq    %rax, %rdx
        shrq    $48, %rdx               /* max */
        cmpq    $2, %rdx
        jb      snp_terminate_version
        movq    %rax, %rdx
        shrq    $32, %rdx
        andl    $0xffff, %edx           /* min */
        cmpq    $3, %rdx
        jae     snp_terminate_version

        movq    $0x10000, %rdi
        call    make_shared
        movq    $0x30000, %rdi
1:      call    make_shared
        addq    $0x1000, %rdi
        cmpq    $0x40000, %rdi
        jb      1b
        movq    $GHCB, %rdi
        call    make_shared

        movq    $(GHCB + 3), 0x8000 + (GHCB >> 12) * 8   /* PageTables.entry without the C-bit */
        invlpg  GHCB
        movq    $GHCB, %rdi
        xorl    %eax, %eax
        movl    $512, %ecx
        rep stosq

        movq    $(GHCB | 0x012), %rax   /* register the GHCB's GPA */
        call    msr_proto
        movq    %rax, %rdx
        cmpq    $(GHCB | 0x013), %rdx
        jne     snp_terminate
2:      /* The MTRRs on, default write-back, as a BIOS leaves them: Linux 6.1 sets up PAT only
           when they are, and under SEV-SNP needs PAT's write-protect type
           (__sme_early_enc_dec, early_memremap_encrypted_wp).  Under SNP WRMSR is a #VC, so
           it is a GHCB MSR exit here. */
        call    snp_active              /* (changes RCX, RDX) */
        movl    $0x2ff, %ecx            /* IA32_MTRR_DEF_TYPE */
        xorl    %edx, %edx
        testl   %eax, %eax
        movl    $0x806, %eax            /* E, default type 6 (WB); mov keeps the flags */
        jnz     3f
        wrmsr
        ret
3:      call    ghcb_wrmsr
        /* The other CPUs, started once: KVM does nothing with Linux's AP Creation for a CPU that
           has had no INIT and SIPI.  Through the x2APIC, whose ICR is an MSR: on, then INIT and
           SIPI to all but this one.  Under SNP the host ignores the SIPI's vector and they run
           from the registers the launch measured: Footer.lean's apPark, which touches no memory.
           (Without SNP they need nothing: Linux sends its own INIT and SIPI.) */
        movl    $0x1b, %ecx             /* IA32_APIC_BASE: 0xfee00000, BSP, on, x2APIC */
        movl    $0xfee00d00, %eax
        xorl    %edx, %edx
        call    ghcb_wrmsr
        movl    $0x830, %ecx            /* the ICR: all but self, assert, INIT */
        movl    $0xc4500, %eax
        xorl    %edx, %edx
        call    ghcb_wrmsr
        movl    $0x830, %ecx            /* all but self, assert, SIPI */
        movl    $0xc4600, %eax
        xorl    %edx, %edx
        call    ghcb_wrmsr
        ret

#ifdef SNP_TRACE
/* AL on COM1 if the page in RDI (masked to its GPA) is below 1 MB, or is the first of a 1 MB
   block; every register but RAX kept. */
trace_low:
        pushq   %rdx
        pushq   %rsi
        movq    %rdi, %rsi
        shlq    $12, %rsi               /* bits 12-51: psc's GFN or pvalidate's page */
        shrq    $24, %rsi
        shlq    $12, %rsi
        cmpq    $0x100000, %rsi
        jb      1f
        testq   $0xfffff, %rsi
        jnz     2f
1:      call    trace_out
2:      popq    %rsi
        popq    %rdx
        ret
trace_out:
        movl    $0x3f8, %edx
        outb    %al, %dx
        ret
        .globl  trace_entry
trace_entry: .asciz "snpfw: entry\n"
#endif
exc_msg: .asciz "\nsnpfw: exception "
exc_err: .asciz " error "
vc_msg: .asciz  "\nsnpfw: #VC "
vc_rip: .asciz  " rip "
vc_cr2: .asciz  " cr2 "

        .p2align 4
/* 64-bit interrupt gates, CS 0x10; the handlers' bits 16-31 are 0xffff (the ROM is at
   0xffff0000), bits 32-63 zero.  29 is #VC, on IST2; the rest exc_N, on IST1. */
        .macro  gate h, ist=1
        .word   \h - ROMBASE
        .word   0x10
        .word   0x8e00 | \ist
        .word   0xffff
        .long   0
        .long   0
        .endm
idt64:
        .irp v, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28
        gate    exc_\v
        .endr
        gate    vc_handler, 2
        gate    exc_30
        gate    exc_31
idt64_desc:
        .word   idt64_desc - idt64 - 1
        .quad   idt64

        .p2align 3
gdt64:  .quad   0                       /* start.S's gdt again */
        .quad   0x00cf9b000000ffff      /* 0x08: 32-bit code */
        .quad   0x00af9b000000ffff      /* 0x10: 64-bit code (Linux's __BOOT_CS) */
        .quad   0x00cf93000000ffff      /* 0x18: data (Linux's __BOOT_DS) */
gdt64_desc:
        .word   gdt64_desc - gdt64 - 1
        .quad   gdt64
ist_gdt_desc:
        .word   0x17
        .quad   IST_PAGE

        .section .note.GNU-stack, "", @progbits
