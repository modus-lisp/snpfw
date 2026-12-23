# What is proved, procedure by procedure

The long form of the README's summary: each theorem, what it says, how it is proved, what it assumes, and the mutations it was
tried against.  `docs/snp.md` is the same for the SEV-SNP work, step by step; `docs/compiler.md` is the compiler.

## What is proved (src/validate.fw)

`validate_pages_spec` and `validate_pages_never_twice` in `lean/Snpfw/Proofs/Validate.lean`.
They hold **for every host behaviour** (every answer to every GHCB exchange) **and every
starting RMP**:

- the PVALIDATEs issued are exactly `base, base + 4K, ...` in order: all `n` if the procedure
  returns, a prefix if it stops;
- **no page is PVALIDATEd twice**, provided the run does not wrap past 2^64;
- every page valid before stays valid; if it returns, all `n` pages are valid.

`#print axioms` reports only Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`): no `sorry`, no `native_decide`.

Both checks have been shown to fail when they should:

- **Proof:** changing the page computation to `(shr i 1)`, so each page is validated twice,
  makes the proof build fail with 5 errors.
- **Differential test:** changing the compiled loop's `jae` to `ja`, so it validates one page
  too many, produces a mismatch.

Writing the procedure down surfaced one thing about Modus's own SNP start-up code (stage0), which it is modelled on: that builds the PSC request from the
page address's low 32 bits.  That is correct only because its blob sits below 4 GB.  The FWL
version puts the GFN in bits 12..51, as the GHCB spec does.

## What is proved (src/blob.fw)

`copy_blob_in_bounds` in `lean/Snpfw/Proofs/Blob.lean`.  The host controls shared memory and
may rewrite it between any two loads: the model gives every load of a shared byte a fresh
arbitrary value.  Whatever the size word says, and whatever the blob bytes are, every store
`copy_blob` makes is inside `[dst, dst + cap)`, provided that range does not wrap.

The proof is assembled from `Lib.lean`'s per-construct lemmas (bind, if, fail, the counted
loop, each primitive).  It is about 30 lines, and most of them are the one fact that matters:
`size <= cap` holds on the branch that copies.

Controls:

| mutation | proof | differential test |
|---|---|---|
| copy one byte too many in the compiled loop (`jae` to `ja`) | (not about the x86) | mismatch |
| off-by-one size check, `(> size (+ cap 1))` | fails | not run |
| **double fetch**: check the size from one load, copy using a second load | fails | passes |

The double fetch is why the proof matters.  The compiled code and the Lean model agree with
each other, both being the same wrong program, so testing them against each other finds
nothing.  The proof fails because a host that changes the size word between the two loads
gets an out-of-bounds copy.

## What is proved (src/sha256.fw)

`sha256_correct` in `lean/Snpfw/Proofs/Sha256.lean`.  For any machine state in which the `len`
message bytes at `src` are private memory, and `len < 2^60`, `sha256 src len dst`:

- returns;
- leaves in the 32 bytes at `dst` exactly `Spec.Sha256.sha256` of the message;
- changes no other byte of memory;
- emits exactly those 32 one-byte stores, and no GHCB exchange or PVALIDATE.

`lean/Snpfw/Spec/Sha256.lean` is FIPS 180-4 written in Lean as the standard reads: padding,
the message schedule `W` as a recursive function, 64 rounds over eight named variables,
big-endian output.  It knows nothing about the FWL program.  Four NIST test vectors are
checked against it at build time (`#guard`).  The FWL program differs from it on purpose:
it pads on the fly, one byte at a time, never materialising the padded message; it keeps the
schedule as a sliding window of 16 words carried through the round loop; and it computes in
u64 with explicit 32-bit masking.  The proof covers all three gaps:

- **Lifting** (`Proofs/Sha256Lift.lean`): each u64 helper (`add32`, `ch`, `maj`, the four
  sigmas, the big-endian word read, the byte extraction) equals the UInt32 operation, and the
  K table equals the standard's.
- **Padding:** byte `k` of the on-the-fly padding equals byte `k` of the spec's padded message.
- **Window:** after round `j`, the window holds `W (j-15) .. W j`.
- The block and message loops are then `Ret.foldSeq` over the spec's own sequence of states.

Controls, each run against the proof:

| mutation | where the proof fails |
|---|---|
| one K constant off by one (`#x428a2f98` to `#x428a2f99`) | `k256_L` |
| `Σ0` rotates by 12 instead of 13 | `bsig0_L`, naming the bits that differ (bit 0: `x[12] = x[13]`) |
| the round sets `e := c + t1` instead of `d + t1` | `round_ret` |

`#print axioms sha256_correct` reports Lean's three standard axioms only.  The bit-twiddling
lemmas (`ch_L`, `maj_L`, the four sigmas, `word_L`, three byte extractions) are proved by
`bitwise`: both sides as `BitVec`s, then each of the 64 bit positions by `simp`, all checked by
the kernel.  (They were `bv_decide`, whose SAT certificate is checked by compiled code, which
made Lean's compiler trusted for them.)

The proof checks in about 10 s.  The differential test also checks every digest against
Python's `hashlib` (1000 runs, including the padding edge lengths 0, 1, 3, 55, 56, 57, 63, 64, 65, 119,
120, 128).  That is a check on the specification as much as on the program.

## What is proved (src/hashes.fw)

`verify_blob_correct` in `lean/Snpfw/Proofs/Hashes.lean`.  This is the first piece of statement 1
below.  QEMU puts a table of SHA-256 digests (kernel, initrd, command line) in the
launch-measured part of the firmware image; `verify-blob` hashes a blob and compares the digest
with the table's entry for it.  The theorem's assumptions:

- the table area (`area` bytes, at least 18), the blob, and 32 bytes of scratch are private
  memory;
- the scratch does not overlap the table;
- the blob is shorter than 2^60 bytes.

Under those assumptions, `verify_blob` returns exactly when `Spec.SevHashes.accepts` holds;
otherwise it stops.  It is an "if and only if": the firmware accepts nothing the specification
refuses, and refuses nothing it accepts.

`lean/Snpfw/Spec/SevHashes.lean` is written from QEMU's `SevHashTable`.  It holds:
- the four GUIDs, given as QEMU's `UUID_LE` arguments;
- the table walk, as a recursive function over entry offsets;
- the acceptance rule;
- `#guard` checks against a table built as QEMU builds it, plus malformed variants.

The rule is strict: a blob whose GUID is not in the table is refused, and so is an entry shorter than its
18-byte header or longer than what is left of the table.

The proof:
- the GUID and digest compares are byte loops (`allE`);
- one step of the FWL table walk equals a step function on natural numbers (`step_ret`);
- iterating that step equals the specification's recursive `find` (`walk_find`): each entry
  advances at least 18 bytes, so the FWL loop's bound, the table length, is always enough;
- `sha256_correct` supplies the digest.

The parser adds no axioms: `find_hash_spec` uses Lean's three standard axioms only.
`verify_blob_correct` too.

Controls:

| mutation | proof | differential test |
|---|---|---|
| accept entries shorter than 18 bytes | fails (`step_ret`) | passes |
| compare 31 bytes of the digest, not 32 | fails (`verify_blob_correct`) | passes |
| accept a matching entry of any length | fails (`step_ret`) | passes |

The differential test passes all three because the compiled code and the Lean model come from
the same wrong source.  It runs 1000 tables built as QEMU builds them, each with one of 11
mutations:
- wrong digest byte;
- bad entry or table length;
- corrupt table or entry GUID;
- duplicate GUID ahead of the real entry;
- random byte.

The C harness fills in the digest with the compiled SHA-256, the Lean side with
`Spec.Sha256.sha256`.

`hashes.fw` calls `sha256` through FWL's `(import sha256)`.  Only procedures cross a unit
boundary; in Lean it is an `import` and an `open`, and in the x86 output it is a call to a global
symbol.

## What is proved (src/fwcfg.fw, src/boot.fw)

`measured_boot_handover` in `lean/Snpfw/Proofs/Handover.lean` (its frame lemmas are in
`Proofs/Boot.lean`): statement 1 below, with statement 4's zero page, for the firmware's fetch-verify-hand-over step.  `measured-boot` does the following:
1. reads four sizes from fw_cfg's data port: setup, kernel, initrd, command line;
2. stops with 6 if any of them does not fit its buffer;
3. fetches the setup sectors and the kernel back to back into one buffer (QEMU hashes them as
   one blob), then verifies that buffer against the table;
4. fetches and verifies the initrd, then the command line, the same way;
5. checks the (now verified) header for a 64-bit entry point, fills in the Linux zero page,
   and jumps to the kernel's 64-bit entry with RSI pointing at it.

Each fetch is fw_cfg DMA into a shared bounce buffer, copied a chunk at a time into private
memory.

The theorem says: if `measured_boot` returns, the trace ends with the jump to the kernel's
64-bit entry, 0x200 past the setup sectors, with the zero page.  At that moment the three
buffers, of sizes within their capacities, hold a kernel, initrd and command line that `Spec.SevHashes.accepts` accepts for those three
entries of the table as it was at entry.  The zero page it hands over satisfies `ZeroPageOK`
for that kernel's header, that initrd's address and size, and that command line's address.  This holds for every host:
- every size and every DMA'd byte;
- a bounce buffer rewritten mid-copy;
- a DMA that never happens.

The layout assumptions are about addresses the ROM's entry code chooses:
- the table, the buffers and the digest scratch are private;
- nothing written later overlaps something verified earlier;
- capacities are below 2^60.

The proof is about where the firmware writes.  `Mod.lean` gives one lemma per construct for
"a run that returns changed memory only inside `S`, and not which bytes are shared".  From
those lemmas:
- `fwcfg_fetch` writes only `dst[0, size)` and the 16-byte descriptor (`fwcfg_fetch_mod`). The
  copy loop carries `off`, the bytes copied so far, and each chunk is the smaller of what is
  left and the chunk size, so `off ≤ size` is the whole invariant (`fetch_body`).
- A passing `verify_blob` writes only the digest scratch (`verify_blob_frame`).

`verify_blob_correct` then gives acceptance at the moment of each check, and the frames carry
it to hand-over.

Controls (each a one-line change to the FWL source):

| mutation | proof |
|---|---|
| copy whole chunks (no "smaller of what is left") | fails (`fetch_body`) |
| verify the kernel before fetching its second part | fails (`measured_boot_handover`) |
| verify the initrd in the shared bounce buffer | fails (`measured_boot_handover`) |
| zero page: header copy length from a 64-bit load, not a byte | fails (`linux_zero_page_mod`) |
| ROM layout: zero page at the command line's address | fails (`rom_main_handover`) |
| zero page: `cmd_line_ptr` at 0x22c | fails (`linux_zero_page_spec`) |
| zero page: `ramdisk_size` stored as 3 bytes | fails (`linux_zero_page_spec`) |
| zero page: e820 high entry of `ramsize` bytes, not `ramsize - 1 MB` | fails (`linux_zero_page_spec`; by a timeout at the step, not a clean mismatch) |
| ROM layout: digest scratch on the shared descriptor page | fails (`rom_main_handover`) |

`rom_main_handover` (`Proofs/Rom.lean`) is the same theorem for `rom-main`'s actual layout: the
overlap and size assumptions are discharged from the constants, leaving only that the memory
is private.

The differential test (`test/harness.c`) runs 16 boot scenarios, two per host mode:
- host-chosen sizes, including ones that do not fit;
- a corrupted kernel, initrd or command-line digest.

There are fewer scenarios than for the other units because the Lean side's memory is a
closure chain, which is slow on long runs.

New machine primitives: `io-out`, `io-in` (with a width; GHCB IOIO exits: the host learns the
value, or chooses the answer) and `handover` (the jump; the last event).  The zero page is
written in FWL and proved to stay inside its 4 KB (`linux_zero_page_mod`), whatever the
kernel's header says.

## The zero page (src/linux.fw)

`linux_zero_page_spec` in `lean/Snpfw/Proofs/ZeroPage.lean`: after `linux-zero-page`, the
4 KB at `zp` satisfy `ZeroPageOK`, a field-by-field reading of the boot protocol
(Documentation/arch/x86/boot.rst and zero-page.rst):
- the setup header, [0x1f1, 0x202 + the byte at 0x201), is the kernel's own, except for the
  fields the loader fills in;
- `type_of_loader` (0x210) is 0xff;
- `ramdisk_image`, `ramdisk_size` and `cmd_line_ptr` are the low 32 bits of the initrd's
  address and size and the command line's address;
- `setup_data` (0x250) is the address `measured-boot` is given: 0, or under SEV-SNP the CC
  blob's entry;
- `acpi_rsdp_addr` is the RSDP's, 0x9fc00;
- `e820_entries` is 4: usable RAM [0x40000, 0x9fc00) (below it are the firmware's own pages,
  some of them shared) and [1 MB, `ram`), and as ACPI tables, which Linux maps private, the CC
  blob's page [0x11000, 0x12000) and the tables' KB [0x9fc00, 0xa0000);
- every other byte is zero.

`cc_blob_spec` (same file): after `cc-blob`, its 0x48 bytes are a `setup_data` entry of type 7
(`SETUP_CC_BLOB`) whose payload points at the `cc_blob_sev_info` after it (magic "AMDE",
version 0, the secrets page and the CPUID page, 4 KB each): `CcBlobOK`.

`acpi_tables_spec` (same file): after `acpi-tables`, the 664 bytes at 0x9fc00 are the ACPI tables
`Spec/Acpi.lean` builds from the specification for 1 to 64 CPUs (`AcpiOK`): an RSDP, an XSDT and a
MADT with the CPUs, the IO-APIC, IRQ 0 on its pin 2 and the NMI, their lengths and checksums.  Linux
finds its CPUs there, and the IO-APIC: without one it runs the PIT through the 8259 in virtual-wire
mode, where with KVM's in-kernel PIT its ticks stopped in about half the plain boots.  The tables
are the firmware's, not QEMU's, whose AML is code the host writes and Linux runs.  The number of
CPUs is the host's word, checked to be 1 to 64 (or stop 10), with APIC ids 0, 1, 2..., as QEMU
gives a plain `-smp N`.  A wrong number costs CPUs or boot time, nothing else.

The header's length is a byte the host chose (it is in the kernel image), so the copy is at
most 0x110 bytes and stays inside the page whatever it says.  `measured_boot_handover` carries
this to hand-over: the header the page holds is the verified kernel's.  What `ZeroPageOK`
leaves out of statement 4: whether the RAM size the host gave is the guest's (it is trusted
for the map, as any firmware trusts it), and whether the pages the CC blob names hold what the
PSP put there (`Footer.lean` places them; the ROM never writes them).

That the map lists only validated memory is a theorem.  `RamValidated s' ram` (`Proofs/Rom.lean`):
every 4 KB page holding a byte of either e820 RAM entry, [0x40000, 0x9fc00) and [1 MB, `ram`),
has its RMP Validated bit set at hand-over, for the `ram` the zero page's entries are made of
(`measured_boot_handover` now states `ZeroPageOK` for its own `ram` argument).  It comes from
`validate_pages_spec` for the three runs `rom-main` makes, from its checks of the RAM size
(page-aligned, 256 MB to 2 GB), and from `Grows` (`Rmp.lean`, `Proofs/Grows.lean`): no
procedure on the boot path clears a Validated bit, PVALIDATE being only ever asked to validate.
The stack's pages, 0x70000-0x7ffff, are the launch's: the premise is `Launched`, that the launch
validated every page the footer's metadata lists (`snpPages`, which `footer_qemu` proves QEMU
reads from the ROM), since that model starts from an arbitrary RMP.  In `whole` the RMP is the launch's (`Hw.rmp`), nothing before the
program does a PVALIDATE, and so the premise holds at `fw_entry` (`Entry.launched`): `kernel_valid` states the result without it.  Linux takes every e820 RAM page as validated (no
unaccepted-memory table without EFI), so this is what keeps it from touching an unvalidated page.

## Hand over or halt (statement 5)

`rom_main_outcome` in `lean/Snpfw/Proofs/Outcome.lean` puts statements 1, 2, 4 and 5 together for the ROM: every run of `rom-main`, under any host, either returns having handed over, last, a
verified kernel, initrd and command line with a zero page that is `ZeroPageOK` for them and
whose `setup_data` is 0 or a CC blob that is `CcBlobOK` for the CPUID and secrets pages,
and the ACPI tables in place, and, if the launch validated the footer's pages (`Launched`), every page of the RAM
the e820 map lists validated (`HandsOverVerified`), or stops with 1, 2 or 4 to 10 without having handed over; and either way
having PVALIDATEd no page twice (`ValidatesOnce`, below) and touched only bytes it may (`TouchesOK`, below).  `Stops m L` (`lean/Snpfw/Halts.lean`)
is "every run of `m` that stops, stops with a code in `L`", with one lemma per construct;
`Proofs/Halt.lean` has the table of codes and a lemma per procedure on the boot path.
Termination is not a lemma: a Lean definition is total, and FWL's loops are counted.

`rom_main_code_outcome` in `lean/Snpfw/Proofs/RomCode.lean` is the same statement about the
ROM's code: from `fw_rom_main`, as the entry calls it (1424 bytes of stack), every path of the
linked x86 the verified compiler emitted either returns having handed over verified images
with a correct zero page, or halts at the call of `fw_prim_fail` with a code 1, 2 or 4 to 10,
having not handed over.  It assumes the x86 model, not `fwl.lisp`'s code generation (there is
none now).  `rom_entry_code_outcome` starts one step earlier, at the entry `fwlc` appends
after the procedures (`entryCode`: RSP = 0x80000, call `fw_rom_main`, stop with what it
returns): from there, with any registers and stack, every path ends at a call of
`fw_prim_fail`, having handed over verified images (in the model the hand-over returns) or
with a code 1, 2 or 4 to 10 and no hand-over.  The real hand-over does not return, so
`rom_entry_code_cut` cuts every run at its first `call fw_prim_handover` (`Fwl/Cut.lean`,
`ReachesH`): it ends there, handing over verified images in RDI and RSI with the memory as it
is (`HandsOverAt`), or at the stop with a code 1, 2 or 4 to 10, never having handed over.  That
needs the hand-over to be the run's only and last event (`measured_boot_ok_last`) and the
memory and the RMP to change only with an event, and the record of bytes touched only to grow (`Ext`).  `rom_entry_machine` in
`lean/Snpfw/Proofs/RomMachine.lean` says it of the bytes: every run of the ROM image's bytes
(`fwlc --rom-bin`), loaded at any address and run from `fw_entry` (where `fw_reset32` jumps) by
the machine of `Fwl/Machine.lean`, either enters the kernel (`Entered`: RIP at the entry, the
zero page in RSI, through the image's `cli; jmp rdi`) with verified images, or ends at the
`hlt` of the stop (`Stopped`; `fw_prim_fail`'s bytes are Lean's too: `Fwl/Stop.lean`,
`routine_fail`) having written `snpfw: stop 0x`, a code 1, 2 or 4 to 10 in hex and a newline to
COM1, and not handed over.

A stopped run has not handed over (`measured_boot_stop_quiet`): `Quiet m` is "`m` never
hands over", `StopQuiet m` is "a run of `m` that stops has not handed over", and the hand-over
is allowed only as a last act that nothing after can undo by stopping.

Controls: changing one size check's code from 6 to 9 fails `measured_boot_stops`; handing
over before the 64-bit check fails `measured_boot_stop_quiet`.

## What is assumed (the trusted base)

- **`Machine.lean`'s primitives.** The model is AMD's documents, not a proof:
  - the GHCB MSR exchange: the host may answer anything, and nothing else in the guest changes;
  - PVALIDATE's answers for 4 KB pages;
  - port I/O as a GHCB IOIO exit (the host chooses every `in`), and the hand-over as an event.

  The assembly that does the first three (`rom/handlers.S`) is proved to: see its entry below.
- **`fwl.lisp`'s front end**, which reads FWL and prints both the shallow definitions the
  proofs are about (`Gen/`) and the AST the compiler compiles (`Deep/`).  It no longer
  compiles anything: the x86 comes from the compiler in `lean/Snpfw/Fwl`, proved correct
  (`compile_ok`), and Lean proves the two outputs agree (`Equiv/`), so a front-end bug can
  make a proof be about the wrong program, not make the proofs and the binary disagree.
  `Linked.lean` ties it together: for each procedure of the ROM's program, a SysV call of
  its linked code does what its `Gen` definition says.
- **The compiler's x86 model** (`Fwl/X64.lean`; its assumptions are listed in
  `docs/compiler.md`): each instruction means what the AMD manual says, the stack is its own
  memory (for the ROM, proved to be what the CPU's one memory does: `Proofs/OneMemory.lean`), the
  primitives behave as `Machine.lean` says.
- **The bytes, a little**: Lean encodes every instruction (`Fwl/Encode.lean`) and decodes
  them again with a decoder written from the AMD manual's opcode tables (`Fwl/Decode.lean`, the
  specification; objdump agrees, `test/encoding.sh`).  `Fwl/Machine.lean` runs the decoded
  bytes at byte addresses, each instruction as the manual says (`MExec`), with real return
  addresses and table loads from the image; `simulate` proves every run of it follows the
  model, and `Proofs/RomMachine.lean` (`rom_entry_machine`) states the ROM theorem of the
  bytes `fwlc --rom-bin` writes, loaded at any address.  Still trusted: the decoder and
  `MExec`, and `fwlc` writing the image out (compiled Lean code).
  The primitives with an instruction sequence of their own (port I/O, the loads and stores)
  are Lean's bytes in the image (`PrimOp.routine`), called by a `call rel32`;
  `Fwl/Prims.lean` (`routine_ok`) proves each, run by `MExec`, returns to its caller with what
  `Machine.lean`'s primitive gives, and `simulate` uses that instead of assuming it.  So is
  the stop, `fw_prim_fail` (`failRoutine`): `Fwl/Stop.lean` (`routine_fail`) proves it writes
  the stop message to COM1 and reaches its `hlt`; and the hand-over, `cli; jmp rdi`, which
  `rom_entry_machine` runs into the kernel.  The two others, `vmgexit_msr` and `pvalidate`, are in
  `rom/handlers.S`.
- **The specifications in `Spec/`.** `sha256_correct` says the program computes
  `Spec.Sha256.sha256`; whether that is FIPS 180-4 is checked by reading it and by the NIST
  vectors and `hashlib` comparisons, not proved.  Likewise `Spec.SevHashes` against QEMU's
  source: its GUIDs and layout are checked by reading and by its `#guard`s.
- **`rom/handlers.S`, only its instructions.**  The 64-bit exception handlers, `vmgexit_msr` and
  `pvalidate` are assembly, but the ROM's bytes are a Lean list, and the proofs run them, on a machine
  of their own (`Fwl/Asm.lean`).  With standard axioms only:
  - `event_ok` (`Proofs/EventStep.lean`): an exception at any instruction of the program, of any
    vector and error code, is either the port instruction's #VC, after which the CPU is where `MExec` puts it, having
    sent the host one request, with the port, the width and the bytes written and no other; or it ends in
    the handlers for ever, the program's memory unchanged.  `vc_whole`: an event while that port access is
    on its way ends so too.
  - `call_vmgexit`, `call_pvalidate` (`Proofs/PrimCalls.lean`): a call of either primitive is the
    model's step (`MExec.callSym`), with one exchange or one PVALIDATE of the page asked for.
    `prim_event`: an event at any of their instructions ends in the handlers.
  - `setup_ok` (`Proofs/Setup.lean`): the 64-bit set-up, from where the far jump lands (`fw_snp_entry`: RSP, the call of
    `fw_setup`, the jump to `fw_entry`), gets to `fw_entry`, having under
    SEV-SNP done exactly the requests, MSR writes and table loads of `snpLog` and taken the C-bit off the GHCB page's table
    entry, or without SNP `plainLog`; or the host refused something, and it asked it to end the
    guest and halts for good (`halted`).  Besides the GHCB page it writes 256 bytes at 0x70000, that one entry and
    its stack.  So the page tables are `fw_reset32`'s with that one change (`setup_tables`), which
    `rom_boot` allows.  The IDT, GDT and TSS it loads are the ones `deliver` takes (`idt_ok`,
    `gdt_ok`, `ist_ok`).  `setup_mid`, `setup_event`: once the IDT is loaded, an event on the way ends in the handlers.

  Assumed: the decoder (objdump agrees on every instruction, `test/handlers.sh`) and what each of
  the instructions does; that the CPU delivers an exception as `deliver` says once the IDT and TSS
  are loaded, and takes a vector above 31 as the #GP of a missing gate; PVALIDATE's answer (`PvalHw`, `callE`).
  That RSP is in the stack, aligned and with room, when a primitive is called is proved of every call the program makes: the
  model has no step there otherwise (`Room`, `Fwl/X64.lean`).  The theorems
  say what one event or one call does; the theorems about the compiled program use `IRuns` and `MExec`, whose rules
  those are.  `whole` (below) puts the two together: its CPU runs these bytes at every event and call.
- **The start, `rom/start.S`.** The reset vector, the GDT, the 16-to-32-bit switch and the data segments,
  a stack at 0x9000 and an IDT whose #GP handler makes a faulting RDMSR read 0, then `jmp fw_reset32`.
  Lean's bytes (`Gen/Start.lean`), run on a machine for them (`Fwl/Start.lean`):
  - `start_ok` (`Proofs/Start.lean`): from the CPU's reset state (`Reset`), whatever the registers and memory,
    17 instructions, none of which faults, lead to `fw_reset32` in protected mode with flat segments, interrupts off,
    the ROM's GDT and IDT, ESP = 0x9000 and no memory changed.
  - `gp_event` (`Proofs/Gp32.lean`): an event in the 32-bit code can only be delivered as #GP, and then, whatever
    else comes, the CPU stops for good (`Dead.runs`), unless it was at `fw_reset32`'s RDMSR with an error code:
    then EAX = EDX = 0, the RDMSR is stepped over, and only 0x8ff0-0x8fff has changed (`Served`).  That is M32's rdmsr rule
    (`served_rdmsr`) and the injected #GP's (`served_gp`).  ESP is 0x9000 all through (`sp_kept`).
  - `reset_ok`: the start, then `entry_full` (below): from the reset state to the far jump into 64-bit code.

  Assumed: that machine: its decoder (objdump agrees on every instruction, `test/start.sh`), what the
  instructions do, and that the CPU delivers an exception as `deliver` says; that it starts as `Reset` says; and
  that an event that cannot be delivered ends in a shutdown, or in the #GP of the missing gate, which is an event
  `gp_event` covers.
- **The whole of it.**  `whole` (`Proofs/Whole.lean`): one CPU (`Fwl/Whole.lean`), from its reset state on, under
  SEV-SNP, whatever the host answers and whatever events it injects at whatever moments.  At every moment after, the CPU is
  at the first instruction of a kernel entered as `Entered` says (kernel, initrd and command line as the launch's hashes have
  them, a correct zero page, no page validated twice, nothing touched that may not be); or it is in the ROM, or
  stopped, and has handed nothing over.  Each part runs on its own machine, and the machines are joined by rules: the
  same registers and memory on both sides of the far jump (`Far`) and of `fw_entry` (`Enter`), where what the
  program's machine calls shared is what the CPU's walk over the tables in memory finds no C-bit on.
  In the compiled program an event, the #VC of each port instruction and each call of `vmgexit_msr` or `pvalidate` leave the
  program's machine: the CPU runs the bytes of `rom/handlers.S`, on the program's registers, flags and memory, with any further
  events on the way, and the program goes on from what they left, or never does.  That this is a step the program is proved on
  is `Proofs/VcJoin.lean`: from `event_ok`, `call_vmgexit` and `call_pvalidate`, and for the events on the way `live_event`.
  The host's answer to such a request is the next of the stream the program's state carries (`vcE`, `callE`): every answer is the host's to choose,
  so no run is left out.
  The reset state (`Start.Reset`) has CR0 0x10, as the SNP launch's VMSA gives the boot CPU, or 0x60000010, a power-on
  reset; the start is proved for both.  "Stopped" (`off`) is a step from anywhere, after the hand-over too, and says
  nothing; the model has no kernel to run, so the theorem is about the moments up to its first instruction.

  Assumed: each machine, as listed here; those joins; that
  the CPUID page gives the C-bit's true place; that an event while long mode is on and the IDT still the 32-bit
  one is a shutdown; and PVALIDATE's answer.  The launch validated the pages QEMU's parser finds in the
  file (`hl`; the measurement in the report covers which they were), and the RMP changes after that only by the
  guest's PVALIDATE: the host taking a page back is not modelled (the guest then faults on it, a stop).  The program runs with one memory, the stack's words in it
  (`Fwl/OneMem.lean`; after a port instruction the bytes the #VC handler writes, its stack and the GHCB page, may be
  anything).  That this machine does what the two-memory one the program is proved on does is proved, not assumed
  (`one_memory`, `Proofs/OneMemory.lean`), and so is that the stack's pages stay private (`stack_private`).
  And at every moment the ROM's bytes, 4 GB - 64 KB to 4 GB, which under SEV-SNP are guest memory like any other, are
  what they were at reset (`RomKept`, `Proofs/RomKept.lean`): no store of `rom/start.S`, `fw_reset32`, the handlers or the
  program, nor an event's frame, reaches them.  The machines fetch from Lean's bytes of the ROM, not from memory: that the
  CPU's fetches see the same bytes, the file the launch measured and put there, is assumed with the CPU, and `RomKept` is
  what keeps that assumption from being undone by the firmware's own stores.
  It says what can happen, not that the kernel is reached.  `boots` (`Proofs/Boots.lean`; `boots_rom` of the file) does:
  every run of the same CPU in which the host injects no event and does not stop it (`Calm`), whatever it answers, reaches
  the first instruction of a kernel entered as `Entered` says, or stops for good at one of four refusals (`Halted`):
  `fw_reset32`'s `hlt` when the CPUID page gives no C-bit, the handlers' halt when the host refuses the GHCB set-up,
  their halt when it does not do a port access the program asks for, or the program's stop.  It joins `start_ok`, `entry_full` (whose `Reaches32` now also says that under SEV-SNP no state on the way
  is at a CPUID, which the whole machine has no step for), `setup_ok` and `rom_entry_one` (`Proofs/OneReach.lean`: the
  one-memory machine has a step wherever the two-memory one has, `rexec_of`, so it too gets where `rom_entry_machine` says).
- **The file.**  `rom` (`Fwl/RomFile.lean`) is a list of 65,536 bytes, and `rom/build.sh` has `fwlc --image` write it out: there is
  no assembler, linker or object file.  Proved (`Proofs/RomFile.lean`): the bytes each machine above runs are in it at the
  addresses it runs them at (`start_in`, `reset32_in`, `handlers_in`, `prog_in`); a call of a primitive in the compiled program is,
  in the file, a `call` to that primitive (`call_lands`), and the far jump has `fw_snp_entry`'s address (`jump_lands`); QEMU's
  parsers find the footer (`rom_qemu`).  `whole_rom` is `whole` of a CPU that reads this file, with the ROM's bytes in memory
  as at reset throughout.

  Assumed: Lean, its compiler and runtime included, which run `fwlc` and write the list to the file.  `test/rom.sh`: GNU as, ld and
  objcopy make the same file of the same parts.  GNU as also turns `rom/handlers.S` and `rom/start.S` into Lean lists
  (`lean/mkhandlers.py`), but the proofs are about the lists.
- **`fw_reset32`.** Everything between the two is Lean's bytes (`fw_reset32`, `Fwl/Reset32.lean`: SEV_STATUS first,
  then under SNP the C-bit from the CPUID page, otherwise SEV detection by CPUID,
  the identity map, CR4.PAE, CR3, EFER.LME, CR0.PG, `ljmp 0x10:fw_snp_entry`) and proved:
  `reset32_ok` (`Proofs/Reset32.lean`) and `entry_full` (`Proofs/Snp32.lean`, from the entry:
  the far jump, or the `hlt` when SEV_STATUS or the CPUID page is unusable) run them on a
  32-bit machine (`Fwl/M32.lean`, CPUID and RDMSR any function of their inputs, SEV_STATUS
  possibly faulting, CR0/3/4 and EFER as state) and show every run reaches
  the far jump with the tables `PageTables.entry` in memory, C-bit `2^cpos` under SEV
  (`sevMask_sev`), 0 without (`sevMask_nosev`), no other memory changed, CR3 = 0x1000 and
  PAE, LME and PG set.  `Proofs/PageTables.lean` proves the walk over any memory holding those
  tables is the identity below 4 GB, encrypted except the descriptor page and the bounce
  buffer (`walk_ok_mem`), so `hsh`, `rom_main_handover`'s hypothesis, follows
  (`hsh_of_mem`).  `rom_boot` (`Proofs/RomBoot.lean`) puts it together: from `fw_reset32`
  on an SEV or SEV-SNP CPU (`rom_boot_sev`, `rom_boot_snp`), every run reaches the far jump, and from `fw_entry` with the
  shared pages the CPU's walk from CR3 over that memory gives, the ROM's bytes enter the kernel
  with verified images or stop.  Assumed: the 32-bit decoder and `Exec32` are the manual's;
  the far jump lands at `fw_entry` in 64-bit mode with memory as it was; the CPU's walk is
  `walk` and `St.shared` is its "not encrypted".  `rom/pt-test.sh` still checks the tables
  byte for byte under QEMU with forced C-bit positions (`fwlc --reset32-pt` halts after them).  In the
  differential test the primitives are calls into the C harness instead.

## No page PVALIDATEd twice (statement 2, first sentence)

`rom_main_once` in `lean/Snpfw/Proofs/Once.lean`, for every host, whether the run hands over or
stops: the PVALIDATEs of the whole run are of different pages (`Nodup`), each a whole 4 KB page
at an aligned address asked to become valid, and none is `Kept`: a page the launch validated
(`Footer.lean`'s `snpPages`, the list QEMU reads), the ROM, or one `fw_setup` makes shared.
The proof gives the list itself: `romPages ram`, in order, or a prefix of it if the run stopped
(`Vals`), and shows that its eight runs of pages do not meet.  Procedures that validate nothing
are `NoVal`, taken apart as for `Quiet`.  The outcome theorems carry it, so it holds of the ROM's
bytes too (`rom_entry_machine`, `rom_boot`).  Trusted: that the rest of the ROM executes PVALIDATE only
in the primitive, as reading it shows, and that the launch validates what the footer lists and
the ROM, which the expected measurement (`rom/verify.lisp`) and the attestation report check.

## Only private, validated pages are touched (statement 2, the rest)

The model records every byte loaded or stored, with the Validated bit of its page at that moment
(`St.seen`; nothing depends on the record).  `rom_main_touches` in
`lean/Snpfw/Proofs/RomTouch.lean`, for every host, whether the run hands over or stops, says each
of them is `TouchOK`:

- the only shared bytes loaded are the bounce buffer's (0x30000-0x3ffff), and the only shared
  bytes stored are the 16 of the fw_cfg DMA descriptor;
- every other byte is private and, if the launch validated the footer's pages (`Launched`), on a
  page already validated when it is touched, so no load or store of the firmware's faults;
- none is in the secrets page.  The firmware never loads a guest secret, so it has none to write
  to a shared page;
- none is in the stack's pages (0x70000-0x7ffff) or the GHCB page (0x15000), which is what joins the
  compiled program's two memories into the CPU's one (`Proofs/OneMemory.lean`);
- none is in the ROM's pages (4 GB - 64 KB to 4 GB), so the memory there stays as at reset (`Proofs/RomKept.lean`).
- none is in the page tables `fw_reset32` builds (0x1000-0x6fff and 0x8000-0x8fff; the zero page, 0x7000, is between
  them), so the program does not change the mappings it runs under, and the C-bits the model takes as fixed (`shared`)
  stay what the tables give.  Of the handlers, only the set-up writes the tables (the GHCB page's entry); that the #VC
  handler does not is read from its source, not proved.

`Acc m A P` (`Proofs/Touch.lean`) is "`m` touches only bytes in `A`", one lemma per construct and
one per procedure; `Path` (`RomTouch.lean`) walks `rom-main`, where what may be touched grows as
pages are validated.  The outcome theorems carry it to the ROM's bytes.

Not in the record: instruction fetches (the ROM), the stack (0x70000-0x7ffff, which the launch
validated and no shared page overlaps), what `fw_setup` does before it (`setup_ok` says what it writes), and what the #VC handler does under SNP: it turns the port instructions into exits through the GHCB
page (0x15000), which is shared, and puts there only the values the model already shows the host
(`ioOut`): proved, `vc_port`.

## The other CPUs

Under SNP `fw_setup` starts every other CPU once, before the proved code, because KVM ignores
Linux's AP Creation for one that has never had an INIT and a SIPI.  They run `apPark`
(`Fwl/Footer.lean`, in the launch-measured ROM, from registers the launch also measured) until
Linux gives them others.  Every theorem above is about one CPU, and so assumes the others leave
memory alone: `apPark_holds` (`Proofs/ApPark.lean`) says they do, for ever, executing only `cli`,
moves to registers, `xor edx, edx`, `wrmsr` of AP Reset Hold to the GHCB MSR, `vmgexit` and `jmp`.
Assumed: those instructions' decoding and effect (a small 16-bit model of them), and that a
VMGEXIT returns with the registers as they were.  Without SNP they wait in the host for an INIT.

## Events the host injects

Under SNP the host can inject an interrupt or an exception before any instruction, `cli` or not, with any
vector and error code.  The theorems above are about a CPU left alone; these are about one that is not.

- **The waiting CPUs**: `apPark_events` (`Proofs/ApPark.lean`).  They are in real mode with SS = SP = 0
  (launch-measured), so delivering an event starts with a push to page 0xf000.  That page is never
  valid: not validated by the launch (`launch_not_stack`) or by the ROM (`rom_not_stack`; it is
  `Kept`), and not in the e820 map.  So no event is ever delivered: nothing is written, nothing else is
  run, for as long as the host goes on, Linux running or not.
- **The first CPU**: `rom_boot_events` (`Proofs/Events.lean`), from `fw_reset32` with SEV_STATUS[2:0] = 7.
  If the 32-bit code gets to its far jump, the page tables have the C-bit of the CPUID page; and from
  `fw_entry`, at every moment of every run, either the kernel has been entered as `rom_boot` says, or nothing has
  been handed over, no page PVALIDATEd twice, only what may be touched touched, and the CPU is in the
  ROM's code or stopped.  An event can stop the boot, as a host always can, and nothing else.

What the 64-bit handlers do is `Fwl/Inject.lean`'s two rules: every event stops the CPU, but a #VC
for port I/O at a port instruction, which does what the instruction does.  Proved of their bytes
(`event_ok`, above), and so is the 32-bit rule of `rom/start.S`'s (`gp_event`): a #GP at the RDMSR of SEV_STATUS
makes it read 0, and anything else stops.  Each stop is for good: the 64-bit handlers have stacks of their own (IST), so that events without end
do not walk the stack down through other memory (proved: `handlers_stop`).  The 32-bit one has not, and events
without end do walk its stack down, until a push is to page 0, which is not validated; the CPU never leaves the handler
on the way (`Dead.runs`).  And for real mode, that the CPU pushes before it
jumps and that a write to a page that is not valid does not happen.  Events inside the two primitives
end in the same handlers (`prim_event`).  In the 16-bit
start IDTR is still the reset one, so every vector's entry is in page 0 (`start_idt`), which is not validated
(`page0_not_launched`): a shutdown; at its last jump, with the IDT loaded, the CPU stops (`start_last`).  Between CR0.PG and `fw_setup`'s `lidt` the 32-bit IDT is read as one of 16-byte gates, and none
of those is present (`gates64`): a shutdown too.  After that they end in the handlers (`setup_event`).  No host was made to inject them: stock KVM
does not deliver an NMI to a guest there, and the handlers were tried with test ROMs.

## Draft top-level statements for the firmware

These are the statements someone signs off on. Everything else is lemmas. Each one is
quantified over every host behaviour: fw_cfg contents, GHCB answers, and a bounce buffer the
host may rewrite at any time.

1. **Measured boot.** If the firmware transfers control to the kernel:
   - the kernel image, initrd and command line it hands over sit in private, validated memory;
   - their SHA-256 values equal the entries of the SEV hashes table in the launch-measured
     image.

   SHA-256 is proved equal to its FIPS 180-4 specification (`sha256_correct`, done).
2. **Page discipline.** No page is PVALIDATEd twice. Every page the firmware reads after
   validating it is private and validated. The firmware never writes guest secrets to a
   shared page.
   (No page PVALIDATEd twice: done, for the whole run, `rom_main_once` in `Proofs/Once.lean`.
   Whether the run hands over or stops, its PVALIDATEs are whole, aligned 4 KB pages, all
   different, and none is a page the launch validated, the ROM, or a page `fw_setup` makes
   shared. `rom_entry_machine` and `rom_boot` carry it to the ROM's bytes. The only PVALIDATE
   instruction is the primitive's, in `rom/handlers.S`.
   The other two sentences: done, `rom_main_touches` in `Proofs/RomTouch.lean`. Every byte loaded
   or stored is private and validated, but the bounce buffer's, which are only loaded, and the DMA
   descriptor's, which are only stored; and none is in the secrets page.)
3. **Host input stays in bounds.** Everything derived from host data (fw_cfg directory,
   sizes, the e820 map, the ACPI table-loader commands) causes writes only inside buffers the
   firmware chose. The ACPI loader is the hardest part of this statement.
4. **Linux boot protocol.** `boot_params` and the setup header are filled in as the Linux x86
   boot protocol says. The CPUID and secrets pages are where the SNP hand-off says.
   (The zero page: done, `linux_zero_page_spec`, carried to hand-over by
   `measured_boot_handover`; the CC blob naming the CPUID and secrets pages: done,
   `cc_blob_spec`, carried to hand-over by `rom_main_handover`.)
5. **Otherwise it halts.** Every other run ends in a halt with a code. There is no third
   outcome: every FWL procedure terminates, because loops are counted.
   (For the boot path: done, `rom_main_outcome`.)

## The boot test under QEMU

`rom/qemu-test.sh` runs a measuring ROM that prints the digests of what fw_cfg serves, writes
them into the boot ROM's table as QEMU would under SEV (`rom/mktable.py`), and checks:
- the boot ROM reaches the test initrd's `/init`, which prints the command line it was given;
- a different command line or a different initrd stops the ROM with code 5;
- a ROM with no table stops with code 4.

It takes about 10 seconds.  QEMU's own hash table is only built for SEV guests, so without SEV
the test writes it and QEMU's `-device loader` puts it where the ROM's footer says (0x12000).

**SEV.** The ROM ends with an OVMF-style GUIDed footer naming the hashes table area, which QEMU
requires before it will boot `-kernel` in an SEV guest (`kernel-hashes=on` then writes and
measures the table there), and, for SEV-SNP, the SEV metadata and the SEV-ES reset block
(`Fwl/Footer.lean`; `footer_qemu` proves what QEMU's parsers, `Spec/OvmfTable.lean`, find in
it, and `rom/snp-offline.sh` runs QEMU's own parsers on the built ROM).  Under SEV `fw_reset32` sets the C-bit in every page-table entry except
the DMA descriptor's page and the bounce buffer, the two areas the host must reach.
`rom_main_handover` assumes exactly that: nothing else is shared.  When `/dev/sev` is usable,
`rom/qemu-test.sh` also boots the ROM as a real SEV guest's firmware, to the test initrd's
`/init` (with `-cpu EPYC`: QEMU's default CPU hides the SEV CPUID leaf from Linux).  The kernel's digest covers the setup sectors as fw_cfg serves them, after
QEMU has patched the header.
