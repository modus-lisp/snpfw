# The files

```
src/validate.fw          FWL: make a run of pages private and validated (after VALIDATE-BLOB in Modus's SNP start-up code)
src/blob.fw              FWL: copy a blob whose size the host chose (the fw_cfg read pattern)
src/sha256.fw            FWL: SHA-256 of a byte run in private memory
src/hashes.fw            FWL: check a blob against the SEV hashes table (measured direct boot)
src/fwcfg.fw             FWL: read fw_cfg items into private memory through a bounce buffer
src/linux.fw             FWL: the Linux zero page (boot_params), the CC blob, the ACPI tables
src/boot.fw              FWL: measured direct boot: fetch, verify, zero page, hand over
src/rom.fw               FWL: the ROM's memory layout and main procedure (RAM size, validation, boot)
rom/start.S              reset vector, GDT, 16->32-bit switch, #GP handler for RDMSR, jmp fw_reset32; the ROM has
                         the bytes lean/mkhandlers.py makes of it (lean/Snpfw/Gen/Start.lean, fwlc --start)
lean/Snpfw/Fwl/Start.lean  the machine those bytes run on: real and protected mode, segments, exception delivery
lean/Snpfw/Proofs/Start.lean  from the reset state to fw_reset32; a CPU the #GP handler stops never runs on
lean/Snpfw/Proofs/Gp32.lean  the #GP handler is M32's rdmsr rule, and Inject's; reset_ok, up to long mode
test/start.sh            those bytes are what it assembles to, the ROM has them, objdump reads them as Lean does
lean/Snpfw/Fwl/Reset32.lean  fw_reset32: SEV_STATUS, C-bit (CPUID page under SNP), identity map, long mode, ljmp fw_snp_entry: Lean bytes
lean/Snpfw/Proofs/Reset32.lean  ...proved on the 32-bit machine (Fwl/M32.lean): tables = PageTables.entry
lean/Snpfw/Proofs/Snp32.lean  ...the entry: SEV_STATUS first, the SNP C-bit from the CPUID page, or hlt
lean/Snpfw/Proofs/RomBoot.lean  rom_boot: from fw_reset32 to the kernel (or the stop); rom_boot_snp, rom_boot_sev
rom/build.sh             the 64 KB ROM image: fwlc --image, every byte and address written by Lean; no assembler or linker
lean/Snpfw/Fwl/RomFile.lean  the file: each part at its address, and the addresses the parts have of each other
lean/Snpfw/Proofs/RomFile.lean  ...each part is where its machine runs it, each address is the label's; whole_rom
rom/build-gnu.sh         the same parts put together by GNU as, ld and objcopy (rom/rom.ld): for tests only
test/rom.sh              the two files are the same
rom/qemu-test.sh         boot a kernel from the ROM under QEMU, and the refusals
rom/pt-test.sh           fw_reset32's page tables in QEMU = PageTables.entry, byte for byte
rom/snp-offline.sh       QEMU's own parsers on the ROM's footer = Footer.footer_qemu; sev-snp-measure
rom/handlers.S           the 64-bit exception handlers, the GHCB's two protocols, PVALIDATE, and the 64-bit set-up
                         (fw_snp_entry: the TSS and IDT, the GHCB under SNP, the other CPUs); the ROM has the bytes
                         lean/mkhandlers.py makes of it (lean/Snpfw/Gen/Handlers.lean, fwlc --handlers)
lean/Snpfw/Fwl/Asm.lean  the 64-bit machine those bytes run on: decoder, instructions, exception delivery
lean/Snpfw/Proofs/EventStep.lean  an event at any instruction: the port access, or the handlers for ever
lean/Snpfw/Proofs/PrimCalls.lean  the two primitives' calls are the model's
lean/Snpfw/Proofs/VcJoin.lean  in the whole CPU: an event or such a call in the program runs those bytes, and comes back one step on or never
lean/Snpfw/Proofs/CallSym.lean  the only bytes read as a call of a primitive
lean/Snpfw/Proofs/Setup.lean  fw_snp_entry does what it says, or the host refused and the guest ends
lean/Snpfw/Fwl/OneMem.lean  the compiled program's machine with one memory, the stack in it (the CPU's)
lean/Snpfw/Proofs/OneMemory.lean  it does what Fwl/Machine.lean's, with the stack apart, does (one_memory)
lean/Snpfw/Proofs/OneReach.lean  and gets where it does: every run from fw_entry enters the kernel or stops (rom_entry_one)
lean/Snpfw/Proofs/RomKept.lean  no store of any of the four machines reaches the ROM's pages (RomKept)
lean/Snpfw/Fwl/Whole.lean  the whole CPU, from the reset vector on: the four machines as one, with events
lean/Snpfw/Proofs/Whole.lean  whole: whatever the host injects, in the ROM or in a verified kernel; kernel_valid: all its RAM validated
lean/Snpfw/Proofs/Boots.lean  boots: left alone, every run reaches a verified kernel or one of four refusals
test/handlers.sh         those bytes are what it assembles to, the ROM has them, objdump reads them as Lean does
rom/snp-entry-test.sh    KVM: the exception handlers; fw_reset32's SNP path on CPUID pages (tables, or hlt)
rom/snp-launch-test.sh   a real SNP launch of the ROM (a dry run without /dev/sev); docs/snp.md
rom/stub-kernel.sh       a 5 KB bzImage that only says it was handed over (snp-launch-test.sh stub)
rom/report-init.c        /init for SNP_REPORT: the PSP's attestation report through sev-guest
rom/verify.lisp          what a guest's owner checks: the launch measurement, the report's signature up to AMD's Milan
                         root key (pinned), and its measurement, REPORT_DATA, policy and TCB, and AMD's revocation list; cl-sev-snp, on Modus or SBCL
lean/Snpfw/Fwl/Footer.lean  the ROM's last 480 bytes (hashes area, SEV metadata, the other CPUs' hold loop)
lean/Snpfw/Spec/OvmfTable.lean  how QEMU reads them, from QEMU 11.1.3's source
lean/Snpfw/KernelDecide.lean  kernel_decide: decide under binders, checked by the kernel alone
fwl.lisp                 FWL -> Lean definitions (Gen/), and the same program as a Lean AST (Deep/)
lean/Snpfw/Proofs/Once.lean  no page PVALIDATEd twice over the whole run (rom_main_once)
lean/Snpfw/Proofs/Touch.lean  which bytes each procedure loads and stores (Acc)
lean/Snpfw/Proofs/RomTouch.lean  all private and validated, but two shared buffers; never the stack (rom_main_touches)
lean/Snpfw/Proofs/ApPark.lean  the other CPUs, waiting for Linux, touch no memory (apPark_holds),
                         whatever events the host injects (apPark_events)
lean/Snpfw/Fwl/Inject.lean  the machines with events the host injects (IRuns, IRuns32)
lean/Snpfw/Proofs/Events.lean  the boot with them: rom_boot_events
lean/Snpfw/Spec/Acpi.lean  the ACPI tables, built from the ACPI specification
lean/Snpfw/Proofs/Outcome.lean  the statements put together for the ROM (rom_main_outcome)
lean/Snpfw/Machine.lean  the machine model: state, primitives, and the ASSUMPTIONS
lean/Snpfw/Lib.lean      one lemma per language construct, so proofs follow the program
lean/Snpfw/Spec/         specifications written from the standard, not from the code
lean/Snpfw/Gen/          generated from src/ (do not edit)
lean/Snpfw/Deep/         generated from src/: the program as data, for the compiler (do not edit)
lean/Snpfw/Fwl/          the verified compiler FWL -> x86-64 and its proof (docs/compiler.md)
lean/Snpfw/Equiv/        Deep = Gen, per procedure (generated by lean/mkequiv.py)
lean/Snpfw/Linked.lean   the ROM's linked program: each procedure's code does what Gen says
                         (generated by lean/mklinked.py)
lean/FwlC.lean           fwlc: writes the ROM (--image); for tests, the parts for GNU as
lean/Snpfw/Proofs/       the theorems
test/encoding.sh         the Lean encoder's bytes vs binutils' decoder (objdump)
test/run.sh              differential test: the compiler's x86 vs the Lean definitions, and every
                         SHA-256 digest vs Python's hashlib
```
