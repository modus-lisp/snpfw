# SEV-SNP: what the ROM still needs, and in what order

The ROM boots Linux under plain QEMU and (by design, not yet run) under SEV.  An SEV-SNP launch
needs more, on three sides: QEMU's launch, the CPU while the ROM runs, and Linux after the
hand-over.  This is the list, with where each requirement comes from.  The design follows
modus's `snp-stage0` (`docs/snp-stage0.md` in the modus tree), an SNP launch ROM that was
written for the same host and checked offline the same way; this ROM differs in booting Linux
rather than a blob and in being proved.

The host has SNP since 2026-12-15 (kernel 6.14, `kvm_amd` `sev_snp=Y`, the PSP's `sev` device
10:122), passed through to this container since 2026-12-16.  `rom/snp-launch-test.sh KERNEL`
launches the boot ROM as an SNP guest's firmware (QEMU 11.1.3, `sev-snp-guest`,
`kernel-hashes=on`, memfd RAM, EPYC-Milan) and tells apart a refused launch, a stop at the
entry's `hlt`, a stop or exception the ROM prints, the hand-over (`KERNEL=stub`:
`rom/stub-kernel.sh`'s 5 KB bzImage, which only prints that it ran) and a boot that reaches
`/init`.  Without `/dev/sev` it is a dry run: QEMU must take every option and stop only at
opening the device.  A real kernel must be built with `CONFIG_AMD_MEM_ENCRYPT` (Alpine's `lts`
is not; Debian's `linux-image-6.1.0-50-cloud-amd64` is, but has no `sev-guest` driver for
reports from the guest).  Steps 1-5 have run on SNP hardware: Debian's kernel reaches `/init`; step 6 checks the
launch from inside the guest.

## 1. QEMU's launch -- done

Sources: QEMU 11.1.3, `hw/i386/pc_sysfw_ovmf.c`, `target/i386/sev.c`.

- QEMU refuses an SNP guest without the SEV metadata (`sev_snp_launch_finish`: "Failed to
  locate SEV metadata header") and an SEV-ES/SNP guest without the SEV-ES reset block.
- The metadata names the pages the PSP adds to the launch: pre-validated zero pages
  (`SNP_SEC_MEM`), the CPUID page, the secrets page, and the kernel hashes page
  (`SNP_KERNEL_HASHES`: under SNP QEMU puts the hashes table there and measures it).

`Fwl/Footer.lean` writes the last 480 bytes of the ROM: the metadata, an AP park loop, and the
GUIDed table (hashes area, metadata, reset block).  `Spec/OvmfTable.lean` is QEMU's parsing,
written from its source; `footer_qemu` proves that for any image ending in the footer QEMU
finds the hashes area at `0x12000`, these pages, and the reset address `0xFFFFFE70`.
`rom/snp-offline.sh` runs QEMU's own parsers (compiled from the 11.1.3 tree) on the built ROM
and checks they find the same, and that `sev-snp-measure` computes a launch measurement.

| GPA | size | what | SNP state |
|---|---|---|---|
| `0x1000` | 32 KB | page tables, zero page (`0x7000`) | pre-validated (SEC_MEM) |
| `0x10000` | 4 KB | fw_cfg DMA descriptor | shared (made so at run time) |
| `0x11000` | 4 KB | digest scratch; the CC blob and setup_data will go here | pre-validated |
| `0x12000` | 4 KB | SEV hashes table | KERNEL_HASHES (measured) |
| `0x13000` | 4 KB | CPUID page | PSP-checked |
| `0x14000` | 4 KB | secrets page | PSP-filled |
| `0x20000` | 64 KB | command line | pre-validated |
| `0x30000` | 64 KB | bounce buffer | shared (made so at run time) |
| `0x70000` | 64 KB | stack (its first page: the TSS and the exception handlers' stacks) | pre-validated |
| `0x1000000`, `0x8000000` | 64 + 128 MB | kernel, initrd buffers | validated at run time |

## 2. The reset code under SNP -- done, and run on SNP hardware

**Run 2026-12-16** (`rom/snp-launch-test.sh`, EPYC 7C13 Milan, PSP SEV API 1.55 build 29, QEMU
11.1.3, policy `0x30000`; QMP `query-sev` says `sev-snp`, `running`): the launch is accepted and
the guest shuts down at its first I/O, as expected before step 3.  Two controls bound where it
stops, both made by writing `hlt; jmp .-1` into the built ROM and launched with `SNP_ROM`: at the
reset vector the guest stays halted, and at `fw_entry` (`0xffff3f5d`, the first 64-bit
instruction) it stays halted too.  The ROMs are identical up to `fw_entry` and the launch is
deterministic, so on real SNP the reset code, `fw_reset32`'s entry (`SEV_STATUS` = SNP, the C-bit
from the PSP-checked CPUID page), the tables and the switch to long mode all run, and nothing
before `fw_entry` faults or stops.


Sources: AMD APM vol. 2, 15.35 (#VC); the SNP firmware ABI (CPUID page layout); `snp-stage0`.

- Under SEV-ES and SNP, CPUID is intercepted: the CPU raises #VC, and with no handler the guest
  dies.  So `fw_reset32`'s entry (`snpEntry`, `Fwl/Reset32.lean`, appended after the `ljmp` so
  the older offsets stay put) reads `SEV_STATUS` (MSR `C001_0131`) first.  `rom/start.S` sets
  ESP to 0x9000 and an IDT whose #GP handler makes a faulting RDMSR read 0 (KVM can fault on
  the MSR where SEV is not offered; KVM on this host and TCG answer 0).  Its frame,
  0x8ff0-0x8fff, is in the pre-validated SEC_MEM pages and the tables overwrite it.
- SEV_STATUS[2:0] < 2 (no SEV, or SEV alone): `sevDetect` as before, CPUID's C-bit.
  = 7 (SNP): the C-bit from the CPUID page at 0x13000 (the first entry for leaf `8000_001F`,
  subleaf 0, EBX[5:0]; the count must be 1-64, the position 32-51), which the PSP checked
  against the CPU, never the hypervisor's CPUID.  Anything else (ES without SNP): `hlt`.
- With paging off every data access is private, so everything `fw_reset32` writes must be
  pre-validated: the tables and the #GP frame are (SEC_MEM `0x1000`).  The CPUID page is only
  read.
- `M32`: `Cpu.statusFaults` and `Cpu.status` (0 when the read faults), the rdmsr rule lets a
  faulting read change only 0x8ff0-0x8fff, and the forms the entry needs (`mov r, [abs]`,
  `mov r, [r+d8]`, `cmp [r+d], imm`, `jmp`, `jne`, `hlt`).  `Proofs/Snp32.lean`: `entry_ok` /
  `entry_full`, every run from the entry stops at the `hlt`, only where `entryMask` is `none`,
  or reaches the `ljmp` with the tables for `entryMask`'s C-bit; `snpMask_cbit`, the page's
  mask is `2^cpos`, `32 ≤ cpos < 52`.  `rom_boot` (`Proofs/RomBoot.lean`) now starts at the
  entry; `rom_boot_snp` and `rom_boot_sev` discharge its hypotheses under SNP and SEV.
- `rom/snp-entry-test.sh` (KVM): the #GP handler on an MSR KVM faults on (EDX:EAX = 0, ESP
  back at 0x9000); the SNP path entered after the RDMSR with status 7 and a CPUID page loaded
  at 0x13000: the tables for C-bits 51 and 47 equal `PageTables.entry` (but for accessed and
  dirty bits), and six bad pages (count 0 or 65, no leaf, subleaf 1 only, C-bit 31 or 52)
  halt at the `hlt`.

## 3. I/O through the GHCB -- done, and run on SNP hardware

Sources: GHCB spec 2.0 (MSR protocol: SEV_INFO, GPA registration, page-state change; IOIO exit
`0x7B`, its SW_EXITINFO1 layout); AMD APM vol. 2, 15.35 (#VC); Linux's `vc_ioio_exitinfo`.

- Every `in`/`out` (fw_cfg, COM1) is a #VC under SEV-ES/SNP.  `Machine.lean` already modelled
  each as one GHCB IOIO exit, and `Fwl/Prims.lean` proves the routines against that, so the
  proved code is unchanged: a #VC handler makes the assumption true.  (snp-stage0 had the
  routines do the exit themselves; here that would have meant new instruction semantics and new
  routine proofs, for the same trusted step.)
- `rom/reset.S`, then trusted (its handlers and `fw_snp_entry`'s work, `fw_setup`, are in `rom/handlers.S` now, and proved: step 9): fw_reset32's far jump now goes to `fw_snp_entry` (build.sh renames the
  target), which loads a 64-bit IDT with only #VC and, under SNP (a C-bit in PML4[0], then
  SEV_STATUS bit 2), checks GHCB protocol version 2, page-state changes the descriptor page, the
  bounce buffer and the GHCB page (0x15000) to shared, maps the GHCB page without the C-bit
  (its entry in the table at 0x8000), zeroes and registers it, and jumps to `fw_entry`.
  `rom_boot` holds for every machine state at `fw_entry`; the stub keeps the tables of every page
  the program uses.  `vc_handler` decodes the six port instructions the routines use (EE, 66 EF,
  EF, EC, 66 ED, ED), does the IOIO exit, merges an IN's answer as the instruction would, and
  steps over it.  Any other #VC, a host error, or an IN without a valid answer: it prints
  `snpfw: #VC <exit code> rip <rip> cr2 <cr2>` on COM1 through the GHCB, asks the host to end
  the guest, and halts.  Without SEV the stub only loads the IDT; no #VC happens.

**Run 2026-12-16** (`rom/snp-launch-test.sh`, same host and QEMU as step 2): the ROM negotiates,
registers the GHCB, reads the four fw_cfg sizes (the size checks pass), writes the DMA
descriptor and asks for the first chunk, loads the bounce buffer's first byte, and stops at its
first store into the kernel buffer: `#VC 0x404` (page not validated), rip `fw_prim_store8`, cr2
`0x1000000`.  That is where step 4 starts.  Plain QEMU (`rom/qemu-test.sh`): unchanged, all pass.

Under plain SEV (no ES), `qemu-test.sh`'s SEV arm failed at this step, and before it: the guest
shut down at once with nothing on the serial port.  That shutdown was not reproduced later, so
its cause is not known.  After step 6 two things still stopped the arm, both fixed:
- `fresh-pages` zeroed 0xf0000-0xfffff, which under plain SEV is QEMU's writable alias of the ROM
  itself, so it wiped its own loop (a #PF in `fw_fresh_pages`).  `bios-pages` now zeroes that
  range only under SNP.
- The test ran QEMU's default CPU, qemu64, which hides CPUID 0x8000001f: the ROM handed over, but
  Linux printed nothing.  The test now asks for `-cpu EPYC` (`QEMU_SEV_CPU` picks another).

## 4. Memory for the kernel -- done, and run on SNP hardware

Sources: Linux 6.12 `arch/x86/boot/compressed/sev.c`, `arch/x86/coco/sev/shared.c`.

- Linux booted without EFI has no unaccepted-memory table: it takes every e820 RAM page as
  validated, and the kernel and initrd buffers are written before that.  So `rom-main`
  (`src/rom.fw`) now reads the RAM size once (fw_cfg item 3; page-aligned, 256 MB to 2 GB, or
  stop 9), and before anything else makes private and PVALIDATEs, each page once
  (`validate.fw`, proved: never twice, exactly the pages asked), all of the RAM the e820 map
  lists: 0x40000-0x6ffff, 0x80000-0x9ffff and 1 MB up to the RAM size.  0x70000-0x7ffff (the
  stack) the launch validated (`Footer.lean`'s `snpPages`); validating it again is what
  statement 2 forbids.
- The e820 map's low entry now starts at 0x40000, not 0: below it are the firmware's own pages,
  some shared (the descriptor, the GHCB, the bounce buffer), so Linux never takes them as RAM and
  nothing has to turn them back to private.  `measured_boot` takes the RAM size as an argument
  instead of reading fw_cfg again, so the map lists what was validated.
- The two primitives are `rom/handlers.S`'s (`fw_prim_vmgexit_msr`, `fw_prim_pvalidate`; `Machine.lean`
  says what they do, step 9 proves it).  Without SEV-SNP they answer as a host that grants every
  page-state change and as PVALIDATE of pages not yet valid, so the plain boot is unchanged.
- Proofs: `rom_main_handover` now carries the fw_cfg read, the three checks and the three
  validations, which neither write memory nor change what is shared (`validate_pages_mod`), into
  `measured_boot_handover`; `rom_main_outcome` and the machine-code theorems stop with 1, 2 or 4
  to 9 (`Proofs/Halt.lean`'s table); `fw_rom_main` needs 1424 bytes of stack.
- `rom/reset.S` (now `rom/handlers.S`) also has a gate for every other exception (vectors 0-31): it prints
  `snpfw: exception <vector> error <code> rip <rip> cr2 <cr2>` and stops, instead of a triple
  fault that ends the guest without a word.  `-DSNP_TRACE` builds a ROM that also prints at
  `fw_snp_entry` and at each page-state change and PVALIDATE below 1 MB or at a 1 MB boundary.

**Run 2026-12-16** (same host and QEMU as step 2, 512 MB): `KERNEL=stub` passes: the ROM
validates the RAM (591 traced exchanges with `-DSNP_TRACE`: 80 low pages and one per MB up to
512 MB, about two seconds), fetches the kernel, initrd and command line through the bounce
buffer, verifies them against QEMU's hashes table, writes the zero page and hands over; the
stub prints through the #VC handler that is still installed.  Debian's 6.1 kernel then ends the
guest with nothing on the serial port, as Linux does when it finds SNP but no CC blob: step 5.
Plain QEMU: `qemu-test.sh`, difftest (500 runs, identical), encoding (3452 instructions),
`pt-test`, `snp-entry-test`, `snp-offline`: all pass (the plain-SEV arm still failed then; fixed since, see step 3).

## 5. The hand-over -- done, and run on SNP hardware

Sources: Linux 6.1 and 6.12 `arch/x86/boot/compressed/sev.c` (`snp_init`,
`find_cc_blob_setup_data`), `arch/x86/kernel/sev.c`, `arch/x86/mm/mem_encrypt_amd.c`;
`arch/x86/include/asm/sev.h`, `arch/x86/include/uapi/asm/bootparam.h`.

- **The CC blob.**  Linux booted without EFI finds the SNP CPUID table and secrets page through
  a `setup_data` entry of type 7 (`SETUP_CC_BLOB`) chained from the zero page's `setup_data`
  (0x250), whose payload is the address of a `cc_blob_sev_info` (magic `0x45444d41` "AMDE",
  version, the secrets page and its length, the CPUID page and its length, at least 4 KB).
  Without it the decompressor ends the guest (GHCB terminate, set 0) before printing anything.
  `cc-blob` (`src/linux.fw`) writes both into one 0x48-byte area at 0x11800, in the descriptor
  page's launch-validated neighbour, naming `Footer.lean`'s CPUID page (0x13000) and secrets
  page (0x14000).  `rom-main` passes it only when the host answers the GHCB SEV_INFO request
  (the protocol's 0x002 / 0x001): Linux's `snp_init` runs before its SEV CPUID check, so a
  blob without SNP would take it down the SNP path.  Proofs: `cc_blob_spec` (`CcBlobOK`,
  field by field), `ZeroPageOK.setup_data`, and `rom_main_handover`: the hand-over's
  `setup_data` is 0 or the blob, unchanged since it was written.
- **The first MB as a BIOS leaves it.**  With only the e820 RAM validated, Linux still reads
  below 1 MB: the BIOS data area in page 0, the EBDA, and the tables and option ROMs it
  searches in 0xc0000-0xfffff.  Unvalidated, those reads are a #VC 0x404 the decompressor's
  handler does not serve (terminate, set 0, code 0); validated but not cleared they hold
  whatever the host left, which decrypts to noise: Linux then went after phantom tables
  (`ioremap: invalid physical address`) and hung at the i8042 probe.  `fresh-pages` makes
  private, validates and zeroes page 0, 0x9000-0xefff (0xf000 is left out: step 8), 0x16000-0x1ffff and 0xc0000-0xeffff,
  and `bios-pages` does the same to 0xf0000-0xfffff when SEV_INFO says SNP: every page below
  1 MB but the VGA hole, the launch's own and the shared ones, each still validated once.
  (Without SNP that range is QEMU's alias of the ROM, read-only under KVM and writable RAM under
  plain SEV, where zeroing it erases the running code; it is left as the ROM.)
  `fresh_pages_mod` and `bios_pages_mod` bound the writes; `rom_main_handover` carries them
  (none touch the hashes table or the CC blob).
- **The MTRRs.**  Linux 6.1 sets up PAT only when the MTRRs are on, and under SNP it needs
  PAT's write-protect type to decrypt early data in place (`__sme_early_enc_dec` maps it with
  `early_memremap_encrypted_wp`, which without PAT returns NULL: a BUG).  `fw_setup` (then in `rom/reset.S`) turns
  them on, default write-back, as a BIOS does, before `fw_entry`: a plain WRMSR, or under SNP a
  GHCB MSR exit (`ghcb_wrmsr`, trusted).  Its own termination requests now use reason set 0xf
  (code 1 the GHCB protocol version, 0 any other), which tells them from Linux's in QEMU's
  `-d guest_errors` log; `snp-launch-test.sh` reports them so.
- **An MP table** (gone since step 7: ACPI tables).  Not SNP's: the ROM gave no ACPI, so without an MP table Linux finds no
  IO-APIC and drives the PIT through the 8259 in virtual-wire mode.  Plain QEMU with KVM's
  in-kernel PIT then lost Linux's ticks in about half the boots (found while rerunning
  `qemu-test.sh`, present before step 5 too).  `mp-table` (`src/linux.fw`) writes a constant
  one at 0x9fc00 (`mp_table_spec`, `mp_bytes_ok`).  Under SNP Linux does not use it (found
  later, step 7): it skips the MP table scan there and runs with no IO-APIC.
- The GHCB the ROM registered stays shared; Linux registers its own.  The #VC handler in the
  ROM's IDT serves the decompressor's earliest port I/O until Linux installs its own.

**Run 2026-12-16** (same host, 512 MB): `KERNEL=stub` prints the `setup_data` it was handed
(0x11800, type 7 and length 4, a blob starting with the magic 0x45444d41).  Debian's
`vmlinuz-6.1.0-50-cloud-amd64` boots under SEV-SNP to the test initrd's `/init`, three runs
out of three: "Memory Encryption Features active: AMD SEV SEV-ES
SEV-SNP", "SEV: Using SNP CPUID table, 29 entries", "SEV: SNP guest platform device
initialized".

## 6. Attestation -- done, and run on SNP hardware

Sources: Linux 6.12 `drivers/virt/coco/sev-guest/sev-guest.c`, `include/uapi/linux/sev-guest.h`;
the SNP firmware ABI (AMD 56860: MSG_REPORT_REQ, ATTESTATION_REPORT); AMD's key server (KDS)
interface (`/vcek/v1/{product}/{chip id}`, `/cert_chain`).

What the proofs say holds for the ROM's code; what the PSP measured is what QEMU loaded.  The
report closes that gap: the launch measurement covers the ROM image, each CPU's VMSA and
the SEV hashes table (the kernel's, initrd's and command line's SHA-256, `kernel-hashes=on`),
so a report whose MEASUREMENT is the one computed offline for this ROM and these three blobs
says this ROM ran, with this table, and `rom_main_outcome` says what it then did: hand over
exactly those blobs, or stop.

- `SNP_REPORT=MODULES` (`rom/snp-launch-test.sh`) boots Debian 13's 6.12 cloud kernel
  (`linux-image-6.12.117+deb13-cloud-amd64`: `sev-guest` and `tsm` are modules; 6.1's cloud
  kernel has no `sev-guest`) with `rom/report-init.c` as `/init`.  It loads `sev-guest` and
  what it needs that is a module (`crypto_null`, `gf128mul`, `ghash-generic`, `gcm` for the
  AES-GCM messages to the PSP, `configfs`, `tsm`; without `gcm` the probe fails with -EIO and
  the load with ENODEV), asks for a report (`SNP_GET_REPORT`, VMPL 0, REPORT_DATA 0..63) and
  prints it.  The driver's VMPCK0 comes from the secrets page the CC blob names, so the
  report also checks step 5's blob.
- The test compares MEASUREMENT with `sev-snp-measure --mode snp --vcpus N --vcpu-type
  EPYC-Milan --ovmf ROM --kernel K --initrd I --append CMD` and REPORT_DATA with what was sent.
- With `SNP_VCEK=DIR`, `rom/verify-report.py` (now `rom/verify.lisp`, below) checked the signature: ECDSA P-384 over the
  report's first 0x2a0 bytes with the chip's VCEK, the VCEK signed by AMD's ASK, the ASK by the
  ARK, the ARK by itself (RSASSA-PSS, SHA-384).  The certificates are fetched once from KDS
  (the report's CHIP_ID and REPORTED_TCB pick the VCEK) and read from DIR after.  Not checked:
  that the ARK is AMD's, beyond KDS's HTTPS; the script prints its fingerprint to pin.

**Run 2026-12-16** (EPYC 7C13, Milan): the report is version 3, policy 0x30000, VMPL 0, and
its MEASUREMENT equals `sev-snp-measure`'s in every run (four runs; with another command line
the measurement changes and still matches; the initrd differs between runs, cpio keeping file
times).  The signature verifies to ARK-Milan (its certificate's SHA-256
`69d063b45344d26a2e94e1f4210de49ef555308287d4c174445c95639a540bcd`); one flipped MEASUREMENT bit
and it does not.

## 7. More than one CPU -- done, and run on SNP hardware

Sources: Linux 6.1 and 6.12 `arch/x86/kernel/sev.c` / `coco/sev/core.c` (`wakeup_cpu_via_vmgexit`),
6.12 `arch/x86/mm/mem_encrypt_amd.c`; KVM 6.14 `svm/sev.c` (`sev_snp_ap_creation`), `x86.c`
(`kvm_arch_vcpu_ioctl_run`), `lapic.c`; the ACPI specification 6.5, 5.2.

Under SNP Linux starts the other CPUs itself: it writes each one's VMSA and asks the host to run
it (AP Creation).  It needs two things from the firmware:

- **The list of CPUs, as ACPI tables.**  Under SNP Linux never looks for an MP table
  (`find_mptable` is a no-op, in Debian's 6.1 too).  `acpi-tables` (`src/linux.fw`) writes an RSDP,
  an XSDT and a MADT at 0x9fc00, for the number of CPUs fw_cfg item 5 gives (1 to 64, or stop 10),
  the zero page has their address (`acpi_rsdp_addr`), and an e820 entry of type 3 covers them, so
  that Linux maps them encrypted.  All three modes use them; the MP table is gone.  A CPU slot
  past the count has APIC id 0xff, which Linux skips, so the tables' length is constant.
  Proved: `acpi_tables_spec`, the bytes are those `Spec/Acpi.lean` builds from the specification.
- **Each CPU woken once and held.**  KVM acts on AP Creation only when the CPU has left
  KVM_MP_STATE_UNINITIALIZED, which takes an INIT and a SIPI.  Without them the CPU's thread spins
  in KVM_RUN, 0 exits, and Linux gives up after 10 s.  So under SNP `fw_setup` (then in `rom/reset.S`, trusted; now proved) turns
  the x2APIC on and sends INIT and SIPI to all the others through its ICR, by GHCB MSR exits.  Each
  runs the reset block's code, `Footer.lean`'s `apPark`: AP Reset Hold (GHCB MSR request 0x006) in
  a loop.  Proved: `apPark_holds`, it touches no memory (and step 8).

Linux finds the x2APIC on ("x2apic: enabled by BIOS").  Without a FADT it says "ACPI: Unable to
enable ACPI" and goes on with the MADT alone: no ACPI power-off or hotplug, as before.

An e820 entry of type 3 covers the CC blob's page (0x11000) too: without it Linux mapped the blob
shared when it read it again (`boot_params_ksysfs_init`) and warned `ioremap: invalid physical
address` seven times, with one CPU as well.

**Run 2026-12-16** (EPYC 7C13, KVM 6.14, QEMU 11.1.3, 512 MB): `SNP_CPUS=N rom/snp-launch-test.sh`
boots Debian's 6.1 and 6.12 kernels to `/init` with all CPUs up: 4 CPUs, three runs each; 64, one
each; 1, one (6.1).  The attestation report of a guest with 4 CPUs carries `sev-snp-measure --vcpus
4`'s measurement and verifies up to AMD's root key, as with 1.  `qemu-test.sh` (4 CPUs by default,
`QEMU_CPUS`): plain KVM and plain SEV, both kernels.  `iasl -d` reads the tables for 1, 4 and 64 CPUs
without a complaint.

## 8. Events the host injects -- done

Sources: AMD APM vol. 2, 15.20 (event injection), 15.36 (SNP, and the restrictions on injection
this guest does not ask for), and the chapters on exceptions (long-mode delivery, the TSS's IST); vol. 3, INT.

What reading the code with a hostile host in mind found, and what was done:

- **The waiting CPUs** run in real mode with the vector table in page 0, which the ROM validated and
  zeroed: an event would have run the zeros at 0:0, and repeated events would have walked the stack
  down through low memory.  Their first push is to 0xfffe.  So page 0xf000 is no longer validated
  (`src/rom.fw`), and no event can be delivered.  Both kernels boot without it: it was never in the
  e820 map.
- **The 32-bit #GP handler** served any address: EAX = EDX = 0 and two bytes skipped.  Two injected #GPs, at
  the RDMSR of SEV_STATUS and at the CPUID after it, would have made the code find no SEV and build
  page tables without the C-bit; others could have skipped instructions of the table build.  It now serves
  the one RDMSR and halts anywhere else.  With the first #GP alone the guest shuts down at the CPUID (run
  on the hardware: `-DSNP_TEST=0`).
- **The 64-bit handlers** ran on the interrupted code's stack, and a stopped CPU can be sent events without
  end, each one's frame below the last: down through the RAM below 0x70000 into the shared bounce buffer,
  where the host could change a return address.  Each vector now has an IST stack (IST1; IST2 for #VC),
  in the first page of the stack's 64 KB, so each event
  starts at the same address.

`rom/snp-entry-test.sh` tries the handlers on KVM: a #GP elsewhere halts with nothing changed; the ROM's own
handler has `fw_reset32`'s RDMSR's address; a 64-bit exception and an NMI after it stop at the same RSP.
Under SNP a ROM built with `-DEXC_TEST=2` prints its exception, each byte an exit through the GHCB, and asks to be ended.

## 9. The assembly, proved -- done

`rom/handlers.S` holds the 64-bit exception handlers, the GHCB's two protocols and the two primitives
without a routine (`vmgexit_msr`, `pvalidate`).  The ROM has its bytes from a Lean list
(`lean/mkhandlers.py`), and the proofs run those bytes on a 64-bit machine of their own
(`Fwl/Asm.lean`).  `docs/proofs.md`, "What is assumed", has the statements and what they rest on.

The handlers now print through the GHCB themselves instead of with OUT, which made a #VC inside a #VC;
the proof needs no such nesting.

The 64-bit set-up (TSS, IDT, the GHCB, the MTRRs, the other CPUs) was `rom/reset.S`'s `fw_snp_entry`.  It is
`rom/handlers.S`'s `fw_setup` now, proved in `Proofs/Setup.lean`; three instructions are left around it.
Two things changed for it: the TSS is at 0x70084, so that its IST entries are aligned, and only 256 bytes of
that page are zeroed (the rest is the two stacks).

Writing down what it leaves found a hypothesis that was not true: the ROM theorems said only the
descriptor page and the bounce buffer are shared, but under SEV-SNP the GHCB page is too.  The program never
touches it, so nothing was wrong but the statement; the theorems now allow it (`ghcb_page`, `ghcbOpen`).

**The start and the 32-bit #GP handler** were `rom/reset.S` too.  They are `rom/start.S` now, and the ROM has its bytes from a
Lean list as well, with the GDT and the IDT.  `fw_reset32` has a fixed address for that (0xfffff288, `rom/rom.ld`), as the
jump to it and the handler's comparison are among the bytes.  `Fwl/Start.lean` is the machine (real mode,
protected mode, segment loads that read and check the descriptors, delivery through a 32-bit gate),
`Proofs/Start.lean` and `Proofs/Gp32.lean` the theorems: `reset_ok` goes from the CPU's reset state to the jump into 64-bit code.

Writing down the delivery corrected a comment: a vector without a gate was said to end in a shutdown.  By the manual
a missing gate is a #GP, and #GP has one.  (For the #VC of a CPUID this CPU does shut down: step 8.)  The handler stops the CPU there as anywhere, or at the RDMSR does what an injected #GP
does, so `IRuns32`'s rules, which allow both, were right.

The last three instructions of `rom/reset.S` are in `rom/handlers.S` too (`fw_snp_entry`), and the file is gone: every byte of the ROM is
Lean's.  The address they jump to, `fw_entry`, is among the bytes, so it is fixed (`lean/mkhandlers.py`'s `FW_ENTRY`); if the
program changes length, `entry_at` (`Proofs/Whole.lean`) refuses the build.

**No assembler or linker.**  `fwlc --image` writes the 64 KB file itself (`Fwl/RomFile.lean`), and `Proofs/RomFile.lean` proves that
every part is at its address and every address one part has of another is right.  It is byte for byte what as, ld and
objcopy made before (`test/rom.sh`), so nothing the launch measures has changed.

**One theorem**, `whole` (`Proofs/Whole.lean`): from the CPU's reset state, with any events the host injects, the CPU is at every moment
in the ROM or stopped, having handed nothing over, or at the first instruction of a verified kernel.  `Fwl/Whole.lean` is the
machine: one CPU, whose steps are those of the four machines, and the joins between them.  An event in the compiled program,
its port instructions and its calls of the two primitives run the handlers' bytes there too, and come back or never do
(`Proofs/VcJoin.lean`).  Those calls need RSP in the
stack: the model's rule for such a call now asks it (`Room`), so the compiler's proof gives it at every call, from the 1424 bytes
the program needs.  And the program runs on one memory, as the CPU does (`Fwl/OneMem.lean`): that its data accesses are
never to its stack's pages is proved (`TouchOK`), and with it that the machine the program is proved on, whose stack is a
memory of its own, does what the one-memory machine does (`Proofs/OneMemory.lean`).  Nor does any store, of any of the
four parts or of an event's delivery, reach the ROM's pages, which under SEV-SNP are guest memory: `whole` also says that at
every moment they hold what they held at reset (`Proofs/RomKept.lean`; that this is the measured file, the bytes the
models fetch, is the launch's part, assumed with the CPU).  And the one-memory
machine is not stuck where the other runs: it has a step wherever that one has, so every run of it from `fw_entry`
enters the kernel or stops (`rom_entry_one`, `Proofs/OneReach.lean`).  With that, `boots` (`Proofs/Boots.lean`): every run of
the whole CPU in which the host injects nothing and does not stop it reaches the verified kernel or one of the firmware's
four refusals.  It does not say which: that an honest host gets the kernel is tested, not proved.

**The owner's side, in our own code.**  `rom/verify.lisp` computes the measurement to expect and checks the report's signature with
`cl-sev-snp` (pure Common Lisp).  `snp-launch-test.sh` runs it on a Modus binary that was itself built in an attested SEV-SNP guest and
is equal to SBCL's build of the same tree.  AMD's Milan root key is pinned in the file by its certificate's SHA-256 (taken from AMD's key server); the
rest of the chain may come from anywhere.  Beyond the signature it checks the signed fields: the measurement, REPORT_DATA, the
policy exactly, and that the reported and launch TCBs are at least a floor given.  AMD's revocation
list is required too: signed by the pinned root key, current by the owner's clock, with neither the ASK nor the VCEK on it.  It is
the root key's list, so it covers the ASK; a VCEK's certificate names no list, and one chip's stolen key is not something it would
be expected to show.  Someone between the owner and AMD's server can hold back a new list until the old one runs out (AMD's last
about six weeks), not longer.  `sev-snp-measure` is a cross-check, if installed.  None of this is proved.
