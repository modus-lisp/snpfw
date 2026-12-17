import Snpfw.Fwl.Encode
import Snpfw.Spec.OvmfTable
import Snpfw.KernelDecide

/-!
# The end of the ROM: what QEMU reads before the guest runs

The 480 bytes at ROM offset `0xFE00` (`0xFFFFFE00` to `0xFFFFFFE0`), as bytes Lean writes
(`fwlc --footer`).  QEMU reads them (`Spec/OvmfTable.lean`) to learn

* where the SEV hashes table goes (`0x12000`, 4 KB), for `kernel-hashes=on`;
* the SEV metadata, which an SNP launch needs (QEMU refuses one without it): the guest pages the
  PSP adds to the launch besides the ROM, after the snp-stage0 layout.  Pre-validated and
  measured as zeros (`SNP_SEC_MEM`): the page tables and the zero page (`0x1000`-`0x8fff`),
  the digest scratch (`0x11000`), the command line (`0x20000`, 64 KB) and the stack
  (`0x70000`, 64 KB).  The hashes table page (`0x12000`, `SNP_KERNEL_HASHES`), the CPUID page
  (`0x13000`) and the secrets page (`0x14000`), filled by the PSP.  Not in it: the fw_cfg
  descriptor page and the bounce buffer, which are shared, and the kernel and initrd buffers,
  validated at run time;
* the SEV-ES reset block, which an SNP launch needs: where the other CPUs start, `apPark`.
  `rom/handlers.S` starts them once, under SNP, so that Linux can (docs/snp.md, step 7): each asks
  the host to hold it (GHCB MSR protocol, AP Reset Hold), again whenever it returns, until Linux
  gives it other registers (AP Creation).  `Proofs/ApPark.lean`: it touches no memory.

`footer_qemu`: whatever the rest of a 64 KB image is, QEMU's parse of it finds exactly these.
-/

namespace Snpfw.Fwl
open Snpfw.Spec.OvmfTable

/-- The footer's place in the ROM. -/
def footerOff : Nat := 0xFE00
def footerLen : Nat := 480

/-- The SEV metadata's descriptors: base, length, type. -/
def snpPages : List (Nat × Nat × Nat) :=
  [(0x1000, 0x8000, secMem), (0x11000, 0x1000, secMem), (0x12000, 0x1000, kernelHashes),
   (0x13000, 0x1000, cpuid), (0x14000, 0x1000, secrets), (0x20000, 0x10000, secMem),
   (0x70000, 0x10000, secMem)]

def sevMetadata : List UInt8 :=
  [0x41, 0x53, 0x45, 0x56] ++ le 4 (16 + 12 * snpPages.length) ++ le 4 1 ++ le 4 snpPages.length ++
    (snpPages.map fun (b, l, t) => le 4 b ++ le 4 l ++ le 4 t).flatten

/-- Where the other CPUs start, 16-bit: `cli; mov ecx, 0xC0010130 (the GHCB MSR); mov eax, 6 (AP
Reset Hold); xor edx, edx; 1: wrmsr; vmgexit; jmp 1b`. -/
def apParkOff : Nat := 0x70
def apPark : List UInt8 :=
  [0xFA, 0x66, 0xB9, 0x30, 0x01, 0x01, 0xC0, 0x66, 0xB8, 0x06, 0x00, 0x00, 0x00, 0x66, 0x31, 0xD2,
   0x0F, 0x30, 0xF3, 0x0F, 0x01, 0xD9, 0xEB, 0xF8]
def apParkAddr : Nat := 0xFFFF0000 + footerOff + apParkOff

/-- The GUIDed table: each entry its data, its u16 length, its GUID; then the footer entry. -/
def ovmfEntry (data g : List UInt8) : List UInt8 := data ++ le 2 (data.length + 18) ++ g

def ovmfTable : List UInt8 :=
  let es := ovmfEntry (le 4 0x12000 ++ le 4 0x1000) hashGuid ++
    ovmfEntry (le 4 (0x10000 - footerOff)) metaGuid ++ ovmfEntry (le 4 apParkAddr) infoGuid
  es ++ le 2 (es.length + 18) ++ footerGuid

def footer : List UInt8 :=
  sevMetadata ++ List.replicate (apParkOff - sevMetadata.length) 0 ++ apPark ++
    List.replicate (footerLen - apParkOff - apPark.length - ovmfTable.length) 0 ++ ovmfTable

theorem footer_length : footer.length = footerLen := by decide +kernel

/-- For GNU as: the `.footer` section. -/
def footerAsm : String :=
  "# GENERATED from lean/Snpfw/Fwl/Footer.lean.  Do not edit.\n        .section .footer, \"a\"\n" ++
    String.join (footer.map fun b => s!"        .byte {b.toNat}\n") ++
    "        .section .note.GNU-stack,\"\",@progbits\n"

/-- The image QEMU sees, as far as the footer goes: `rest` elsewhere. -/
def withFooter (rest : Nat → UInt8) : Nat → UInt8 := fun k =>
  if footerOff ≤ k ∧ k < footerOff + footerLen then footer.getD (k - footerOff) 0 else rest k

theorem withFooter_eq (get : Nat → UInt8)
    (h : ∀ i, i < footerLen → get (footerOff + i) = footer.getD i 0) : withFooter get = get := by
  funext k; unfold withFooter
  split
  · rename_i hk; rw [← h (k - footerOff) (by omega), Nat.add_sub_cancel' hk.1]
  · rfl

kernel_decide footer_hash : ∀ get : Nat → UInt8,
  decide (hashArea (withFooter get) 0x10000 = some (0x12000, 0x1000)) = true
kernel_decide footer_meta : ∀ get : Nat → UInt8,
  decide (sevMeta (withFooter get) 0x10000 = some snpPages) = true
kernel_decide footer_reset : ∀ get : Nat → UInt8,
  decide (resetAddr (withFooter get) 0x10000 = some apParkAddr) = true

/-- **QEMU's view of the ROM.**  For any 64 KB image whose bytes at `0xFE00` are `footer`,
QEMU's parsers find the hashes table area `0x12000` (4 KB), the SEV metadata `snpPages`, and
the AP reset address of `apPark`. -/
theorem footer_qemu (get : Nat → UInt8)
    (h : ∀ i, i < footerLen → get (footerOff + i) = footer.getD i 0) :
    hashArea get 0x10000 = some (0x12000, 0x1000) ∧ sevMeta get 0x10000 = some snpPages ∧
      resetAddr get 0x10000 = some apParkAddr := by
  rw [← withFooter_eq get h]
  exact ⟨of_decide_eq_true (footer_hash get), of_decide_eq_true (footer_meta get),
    of_decide_eq_true (footer_reset get)⟩

end Snpfw.Fwl
