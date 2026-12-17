import Snpfw.Proofs.RomMachine
import Snpfw.Proofs.Snp32

/-!
# From the 32-bit code to the kernel

`rom_boot` joins `Proofs/Snp32.lean` (and `Proofs/Reset32.lean`) to `Proofs/RomMachine.lean`.
Every run of the reset code's 32-bit part (`fw_reset32`, Lean's bytes) on a CPU with SEV or
SEV-SNP on and the C-bit at `cpos ≥ 32` reaches its `ljmp 0x10:fw_entry` with paging on, CR3 = 0x1000 and memory `m.mem`,
and from there: any 64-bit start at `fw_entry` whose shared bytes are ones the CPU's walk from
CR3 over *that memory*, or over it with the GHCB page's entry changed as the 64-bit set-up does, leaves unencrypted either enters the kernel with verified images or
stops with a code 1, 2 or 4 to 10.  The tables and the switch to long mode are no longer
assumptions.

What joins the two machines is assumed, not proved: the far jump lands at `fw_entry` in
64-bit mode with memory as it was, and the model's `St.shared` is the walk's "not encrypted"
(the CPU's definition of the C-bit, AMD APM vol. 2, 15.34).
-/

namespace Snpfw.Proofs.RomBoot
open Snpfw Snpfw.Fwl Snpfw.Proofs.PageTables Snpfw.Proofs.Reset32 Snpfw.Proofs.RomMachine

/-- The C-bit position CPUID 0x8000001F EBX[5:0] reports, as `sevDetect` reads it. -/
def cposOf (cpu : Cpu) (c0 : UInt32) : Nat :=
  ((cpu.cpuid 0x8000001f (cpu.cpuid 0x80000000 c0).2.2.1).2.1 &&& 63).toNat

/-- **The boot, from the 32-bit code.**  Every run of `fw_reset32` from its entry, whatever the
registers and memory, on a CPU whose SEV_STATUS and CPUID (or CPUID page, under SNP) give the
entry a mask `E` (`Snp32.entryMask`) that is a C-bit at `cpos ≥ 32`, gets to its
`ljmp 0x10:fw_entry` with paging on (CR0.PG, CR4.PAE, EFER.LME) and CR3 = 0x1000, and a memory
`m.mem` such that the ROM's bytes, run from `fw_entry` with the shared pages the CPU's walk from
CR3 gives over `m.mem`, or over `m.mem` with the GHCB page opened (`ghcbOpen`: the set-up under SEV-SNP), enter the kernel with verified images or stop.  `rom_boot_snp` and
`rom_boot_sev` give `E` and `cpos` under SEV-SNP and plain SEV. -/
theorem rom_boot (cpu : Cpu) {img32 rest : List Piece} {b32 A : Nat} (hb32 : b32 ≤ A)
    (himg : img32.drop (A - b32) = reset32 ++ rest) (s : S32) (hs : s.eip = A + 264)
    (E : UInt32) (hE : Snp32.entryMask cpu s.mem = some E)
    (cpos : Nat) (hc : 32 ≤ cpos) (hcE : E.toNat * 4294967296 = 2 ^ cpos)
    (b : Nat) (hb : b + (image RomCode.romCode).length < 2 ^ 64) :
    Reaches32 img32 b32 cpu (fun m => m.eip = A + 257 ∧
      decode32 m.eip (img32.drop (m.eip - b32)) = some (.ljmp 0x10 "fw_snp_entry", 7) ∧
      m.cr3 = 0x1000 ∧ m.cr4 = s.cr4 ||| 0x20 ∧ m.efer = s.efer ||| 0x100 ∧
      m.cr0 = s.cr0 ||| 0x80000000 ∧
      ∀ (m64 : MX) (M : Nat → Nat), (M = word m.mem ∨ M = ghcbOpen (word m.mem)) →
        (∀ x : UInt64, m64.st.shared x = true → x.toNat < 2 ^ 32 ∧
          ∃ pa, walk cpos M m.cr3.toNat x.toNat = some (pa, false)) →
        m64.rip = b + codeAt RomCode.romCode (Program.code Linked.rom).length →
        MReaches (image RomCode.romCode) b
          (fun m' => Entered m64.st m' ∨ Stopped (image RomCode.romCode) b m64.st m') m64) s :=
  (Snp32.entry_full hb32 himg s hs).mono fun m h => by
    rcases h with ⟨_, hn⟩ | ⟨E', hE', he, hd, _, hw, _, hc3, hc4, hef, hc0⟩
    · rw [hE] at hn; cases hn
    rw [hE] at hE'; cases hE'
    exact ⟨he, hd, hc3, hc4, hef, hc0, fun m64 M hM hpt hpc =>
      rom_entry_machine b hb m64
        (hsh_of_mem _ hc (word m.mem) M (fun a ha1 ha2 ha8 => by
          rw [hw a ha1 ha2 ha8, hcE]) hM m64.st
          (by rw [hc3] at hpt; exact hpt)) hpc⟩

/-- **Under SEV-SNP**: SEV_STATUS[2:0] = 7 and a CPUID page whose leaf 0x8000001F entry gives a
C-bit at 32-51: `rom_boot`'s hypotheses hold with that C-bit. -/
theorem rom_boot_snp (cpu : Cpu) (mem : Nat → UInt8) (E : UInt32)
    (h7 : cpu.status.toUInt32 &&& 7 = 7) (hE : Snp32.snpMask mem = some E) :
    Snp32.entryMask cpu mem = some E ∧ ∃ cpos, 32 ≤ cpos ∧ E.toNat * 4294967296 = 2 ^ cpos := by
  obtain ⟨cpos, h1, _, h3⟩ := Snp32.snpMask_cbit hE
  exact ⟨by rw [Snp32.entryMask_snp _ _ h7, hE], cpos, h1, h3⟩

/-- **Under SEV** (SEV_STATUS bit 0, not ES or SNP), CPUID reporting SEV with the C-bit at
`cpos ≥ 32`: `rom_boot`'s hypotheses hold with `cposOf`. -/
theorem rom_boot_sev (cpu : Cpu) (mem : Nat → UInt8) (hst : cpu.status.toUInt32 &&& 7 < 2)
    (h0 : ¬ (cpu.cpuid 0x80000000 0xC0010131).1 < 0x8000001f)
    (h1 : ((cpu.cpuid 0x8000001f (cpu.cpuid 0x80000000 0xC0010131).2.2.1).1 >>> 1) &&& 1 == 1)
    (h2 : (cpu.status.toUInt32 >>> 0) &&& 1 == 1)
    (hc : 32 ≤ cposOf cpu 0xC0010131) :
    Snp32.entryMask cpu mem = some (sevMask cpu 0xC0010131) ∧
      (sevMask cpu 0xC0010131).toNat * 4294967296 = 2 ^ cposOf cpu 0xC0010131 :=
  ⟨Snp32.entryMask_sev _ _ hst, sevMask_sev cpu _ h0 h1 h2 hc⟩

end Snpfw.Proofs.RomBoot
