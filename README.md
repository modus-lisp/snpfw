# snpfw

A launch firmware for AMD SEV-SNP guests, with a machine-checked proof about the bytes that run. It is a 64 KB ROM that does
measured direct boot: QEMU hands it a Linux kernel, an initrd and a command line; it checks each against the hashes that the chip
measured at launch, and starts the kernel or stops.

The program is written in FWL, a small C-like language in Lisp syntax. Lean 4 holds the proofs, the compiler, and the ROM itself:
Lean writes the 64 KB file, and no assembler or linker takes part.

**Status: a prototype.** It boots Debian's 6.1 and 6.12 cloud kernels to `/init` on real SEV-SNP hardware (one machine, an EPYC 7C13
"Milan", with QEMU and KVM), with 1, 4 and 64 CPUs. Nobody outside the project has reviewed the proofs' statements yet. That
review is the useful one: Lean checks the proofs, but only people can check that the statements say the right thing.

## What is proved

`whole_rom` (`lean/Snpfw/Proofs/RomFile.lean`): take a CPU running under SEV-SNP, reading this file, from its reset state. Let the
host answer anything it likes and inject any exception at any moment. Then at every moment up to the kernel's first
instruction, one of two things holds:

- the CPU is at the first instruction of a kernel, and that kernel, its initrd and its command line match the hashes measured at
  launch;
- the CPU is in the ROM, or stopped, and nothing has been handed over.

"Stopped" is the host ending the guest, which it can do at any moment, after the hand-over too; the model has no kernel to
run, so it says nothing past that first instruction. The reset state is the one the SNP launch gives the boot CPU (CR0 0x10)
or a power-on reset (CR0 0x60000010).

Along the way, no page is validated twice, the firmware touches only private, validated memory (apart from the two buffers it
shares with the host), and it never reads the secrets page.

It says what can happen, not that every boot succeeds. A host can always stop a guest. That an undisturbed boot gets there is
`boots_rom` (`lean/Snpfw/Proofs/Boots.lean`): if the host injects no event and does not stop the CPU, whatever it answers, every
run reaches that kernel's first instruction, or stops for good at one of the firmware's four refusals (no C-bit in the CPUID
page, the GHCB set-up refused, a port access not done, or a check failed, said on COM1). So the CPU never gets stuck anywhere else. It does not say that an
honest host's answers lead to the kernel rather than a refusal: that is tested, not proved.

## What you have to trust

- **Lean**: its proof checker, with Lean's three standard axioms and no others; and its compiler and runtime, which run `fwlc` to
  write the proved list of bytes to a file.
- **The CPU**: that it behaves as the models here say. There are four, for 16/32-bit start-up, `fw_reset32`, the 64-bit handlers and
  the compiled program, and rules that join them. Each file lists its assumptions, and `docs/proofs.md` collects them. Two of
  them in particular:
  - The CPUID page, which the host fills and the launch does not measure, gives the C-bit's place truthfully: the PSP checks
    that leaf. A wrong one should only make the guest fault.
  - The launch validates the pages the ROM's footer lists, and after it pages become validated only by the guest's PVALIDATE. The host can take a page back at any time; the guest then faults
    on it, which is a stop, not a leak.
  From reset to the kernel, exceptions run the handlers' own bytes in the proof, and so do the program's port I/O and its calls
  of the two hand-written primitives (PVALIDATE, VMGEXIT).
- **The statements**: what "match the hashes" and "a correct zero page" mean (`lean/Snpfw/Spec/`).
- The compiled program runs on one memory, as the CPU does: that its data accesses never land in its own stack, which the
  compiler's model keeps apart, is proved (`lean/Snpfw/Proofs/OneMemory.lean`). So is that nothing writes the ROM's pages,
  which under SEV-SNP are ordinary guest memory: they stay as they were at reset (`lean/Snpfw/Proofs/RomKept.lean`). The
  models fetch the code from Lean's bytes of the ROM, not from memory; that the CPU fetches the same bytes, because the launch
  put the measured file there, is part of trusting the CPU.

Not covered at all: side channels, the kernel after it starts, and denial of service.

GNU tools, Python, SBCL, QEMU and KVM are not on the list. Some are used to generate Lean files or to test, but the proofs are about
what comes out, and the guest treats QEMU and KVM as the attacker.

## Checking a guest

The chip's attestation report says what was launched. `rom/verify.lisp` works out the measurement to expect. It checks the report's
signature up to AMD's Milan root key, whose hash is pinned in the script, and then the signed fields: the measurement, the
REPORT_DATA you asked the guest for, the exact policy (`SNP_POLICY`, default QEMU's 0x30000: no debugging, no migration agent),
and a lowest TCB you give. It also checks AMD's revocation list (`CRL`): signed by the same root key, current, and not listing the
key that signed the chip's. That list covers AMD's signing keys; a single chip's stolen key would not be expected on it. Fetch it
from `https://kdsintf.amd.com/vcek/v1/Milan/crl` each time, as an older one passes until it runs out. The verifier uses
[`cl-sev-snp`](https://github.com/modus-lisp/cl-sev-snp), in Common Lisp, and runs on SBCL or on
[Modus](https://github.com/modus-lisp/modus). This part is tested, not proved.

```sh
rom/verify.lisp measure ROM KERNEL INITRD CMDLINE CPUS
rom/verify.lisp report REPORT CERT_CHAIN VCEK CRL MEASUREMENT REPORT_DATA MIN_TCB
```

Set `CL_SEV_SNP` to a checkout of `cl-sev-snp`, and `MODUS_LISP` to the directory that holds its dependencies (`natrium`, `cram`,
`json-simple`, from the same organization).

## Build

You need [elan](https://github.com/leanprover/elan); the Lean version is pinned in `lean/lean-toolchain`. There is no Mathlib.

```sh
(cd lean && lake build)     # checks every proof; several minutes from clean
rom/build.sh boot.rom       # writes the ROM
```

Boot a kernel with it. The first needs QEMU and KVM; the second also needs an SEV-SNP host:

```sh
rom/qemu-test.sh BZIMAGE
QEMU=qemu-system-x86_64 rom/snp-launch-test.sh BZIMAGE
```

Other tests, which compare Lean with outside tools (binutils, SBCL, a C compiler and Python):

```sh
test/rom.sh                 # GNU as and ld make the same ROM from the same parts
test/encoding.sh            # objdump reads the compiled code as Lean does; also test/handlers.sh, test/start.sh
test/run.sh 500             # the compiled code against the Lean definitions, on 500 simulated hosts
rom/snp-offline.sh          # QEMU's own parsers on the ROM; needs QEMU_SRC, a QEMU source tree
```

## Reading it

- [`docs/proofs.md`](docs/proofs.md): every theorem, what it assumes, and what breaks it
- [`docs/snp.md`](docs/snp.md): SEV-SNP step by step, with what each hardware run showed
- [`docs/compiler.md`](docs/compiler.md): the verified compiler
- [`docs/files.md`](docs/files.md): what each file is

To review the claim rather than the proofs, read `whole_rom`, then `InKernel` and `InRom` in `lean/Snpfw/Proofs/Whole.lean`, the
machine in `lean/Snpfw/Fwl/Whole.lean`, and the specifications in `lean/Snpfw/Spec/`.

## License

MIT; see `LICENSE`.
