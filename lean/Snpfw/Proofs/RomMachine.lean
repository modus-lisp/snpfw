import Snpfw.Proofs.RomCode
import Snpfw.Fwl.Simulate
import Snpfw.Fwl.Stop
import Snpfw.Bytes
import Snpfw.Proofs.PageTables

/-!
# The ROM's bytes, run

`rom_entry_code_outcome` is about the model of the ROM's code (`Fwl/X64.lean`, code addresses
as instruction indices or any `AddrMap` that round-trips): the procedures, then the entry
`fwlc` appends (`entryCode`: RSP = 0x80000, call `fw_rom_main`, stop with what it returns).
`simulate` carries it to the machine of `Fwl/Machine.lean`, which decodes and runs the bytes
`fwlc --rom-bin` writes (`image`), loaded at any byte address `b`, with real return addresses.
The model's hand-over returns; the run is cut at it (`rom_entry_code_cut`), and the machine
runs the image's own hand-over routine, `cli; jmp rdi`, into the kernel.  So: every run of the
ROM's bytes from `fw_entry`, where `fw_reset32` jumps, with whatever registers and stack,
either enters the kernel with a verified kernel, initrd and command line and a correct zero
page, or ends at the `hlt` of the stop (`fw_prim_fail`, the image's own routine,
`Fwl/Stop.lean`), having written the stop message with one of the codes 1, 2 or 4 to 10 to COM1, having
not handed over.

Assumed beyond the proofs: the decoder and `MExec` are the manual's instructions; the stack is
its own memory and the image's bytes stay at `b` (both proved for the CPU: `Proofs/OneMemory.lean`,
`Proofs/RomKept.lean`); the ROM file has the image's bytes (`Proofs/RomFile.lean`);
the run starts at `fw_entry` in long mode with the shared pages as `hsh` says; `fw_reset32`'s
far jump gets there with the tables that make it so (`Proofs/RomBoot.lean`, `rom_boot`).
-/

namespace Snpfw.Proofs.RomMachine

set_option linter.deprecated false
open Snpfw Snpfw.Fwl Snpfw.Linked Snpfw.Proofs.Rom Snpfw.Proofs.Once Snpfw.Proofs.Boot Snpfw.Gen.Rom

theorem rom_targetsOk : targetsOk RomCode.romCode = true := by decide +kernel

/-- `cli; jmp rdi`: to the kernel's entry, registers and state as they were. -/
theorem routine_handover {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip)
    (himg : img.drop (m0.rip - b) = bytes [0xFA, 0xFF, 0xE7] ++ rest) :
    MReaches img b (fun m => m.rip = (m0.reg 7).toNat ∧ m.reg = m0.reg ∧ m.st = m0.st) m0 := by
  refine MReaches.at (r := m0.rip) (len := 1) (mi := .cli) rfl hb (by rw [himg]; simp [decode, Fwl.bytes])
    ⟨_, .cli⟩ fun m1 h1 => ?_
  cases h1
  refine MReaches.at (r := m0.rip + 1) (len := 2) (mi := .jmpR 7) rfl (by omega)
    (by rw [show m0.rip + 1 - b = (m0.rip - b) + 1 by omega, ← List.drop_drop, himg]
        simp [decode, Fwl.bytes]) ⟨_, .jmpR⟩ fun m2 h2 => ?_
  cases h2
  exact .done ⟨rfl, rfl, rfl⟩

/-- Every run from `fw_entry` reaches a call of the stop's routine with a code 1, 2 or 4 to 10 in
EDI, having not handed over, or a call of the hand-over's routine that hands over verified
images. -/
theorem rom_entry_call (b : Nat) (hb : b + (image RomCode.romCode).length < 2 ^ 64) (m : MX)
    (hsh : ∀ x, m.st.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x)
    (hpc : m.rip = b + codeAt RomCode.romCode (Program.code rom).length) :
    MReaches (image RomCode.romCode) b (fun m' => b ≤ m'.rip ∧ InStk (m'.reg 4 - 8) ∧
      ((decode m'.rip ((image RomCode.romCode).drop (m'.rip - b)) =
          some (.call ((b + tabAt RomCode.romCode "fw_prim_fail" : Nat) : Int), 5) ∧
        m'.reg 7 ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10] : List UInt64) ∧
          ∃ t, m'.st.trace = m.st.trace ++ t ∧ NoHand t ∧ ValidatesOnce t ∧ TouchesOK m.st m'.st) ∨
       (decode m'.rip ((image RomCode.romCode).drop (m'.rip - b)) =
          some (.call ((b + tabAt RomCode.romCode PrimOp.handover.sym : Nat) : Int), 5) ∧
        HandedOver m.st { m'.st with trace := m'.st.trace ++ [.handover (m'.reg 7) (m'.reg 6)] }))) m := by
  letI := byteMap RomCode.romCode b
  have hsz := sizes_le_image RomCode.romCode
  have hBR : Bytes.romCode.length = RomCode.romCode.length := rfl
  have hlen : RomCode.romCode.length = (Program.code rom).length + 4 := by
    simp [RomCode.romCode, Program.romCode, entryCode]
  let x0 : X := { pc := (Program.code rom).length, reg := fun r => m.reg r.num,
                  zf := m.zf, cf := m.cf, stk := m.stk, st := m.st }
  have hrel : Rel RomCode.romCode b x0 m :=
    ⟨by rw [hpc]; simp only [bpos, x0]; rw [if_pos (by omega)], fun _ => rfl, rfl, rfl, rfl, rfl⟩
  have h := RomCode.rom_entry_code_cut (byteMap_ok _ b (by omega)) x0 hsh rfl
  refine (simulate _ b Bytes.rom_encOk Bytes.rom_tabOk rom_targetsOk hb h m hrel).mono
    fun m' ⟨z, hz, hp⟩ => ?_
  have h7 := hz.reg .rdi
  have h6 := hz.reg .rsi
  have h4 := hz.reg .rsp
  simp only [Reg.num] at h7 h6 h4
  have key : ∀ i, RomCode.romCode.toArray[z.pc]? = some i →
      b ≤ m'.rip ∧ decodeL m'.rip ((image RomCode.romCode).drop (m'.rip - b)) (i.mach z.pc
        (fun t => b + codeAt RomCode.romCode t) (fun nm => b + tabAt RomCode.romCode nm)).length =
        some ((i.mach z.pc (fun t => b + codeAt RomCode.romCode t)
          (fun nm => b + tabAt RomCode.romCode nm)).zip i.lens) := by
    intro i hc
    have hpc' : z.pc < RomCode.romCode.length := by
      have := (Array.getElem?_eq_some_iff.mp hc).1; simpa using this
    have hi : RomCode.romCode[z.pc] = i := by
      have := hc; rw [List.getElem?_toArray, List.getElem?_eq_getElem hpc'] at this
      exact Option.some.inj this
    have hrip : m'.rip = b + codeAt RomCode.romCode z.pc := by
      rw [hz.rip, bpos, if_pos (by omega)]
    have hdec := image_decodeL _ Bytes.rom_encOk b z.pc hpc'
    rw [hi] at hdec
    rw [show codeAt RomCode.romCode z.pc = m'.rip - b by omega,
      show b + (m'.rip - b) = m'.rip by omega] at hdec
    exact ⟨by omega, hdec⟩
  rcases hp with ⟨hc, hsp, hd, t, ht, hn⟩ | ⟨ha, hsp, hv⟩
  · obtain ⟨hb', hdec⟩ := key _ hc
    exact ⟨hb', by rw [h4]; exact hsp, .inl ⟨decodeL_one hdec, by rw [h7]; exact hd, t, by rw [hz.st]; exact ht,
      by rw [hz.st]; exact hn⟩⟩
  · obtain ⟨hb', hdec⟩ := key _ ha
    simp only [Instr.mach, PrimOp.routine, Option.isSome_some, if_true] at hdec
    refine ⟨hb', by rw [h4]; exact hsp, .inr ⟨decodeL_one hdec, ?_⟩⟩
    rw [h7, h6, hz.st]; exact hv

/-- The run has stopped: at the `hlt` of `fw_prim_fail`'s routine, with COM1 written
`stopMsg c` after `s`, the state at the stop's call, `c` one of the codes 1, 2 or 4 to 10 and nothing
handed over since `s0`, and only what it may touch touched. -/
def Stopped (img : List Piece) (b : Nat) (s0 : St) (m : MX) : Prop :=
  b ≤ m.rip ∧ decode m.rip (img.drop (m.rip - b)) = some (.hlt, 1) ∧
  ∃ (c : UInt64) (s : St), m.st = { s with trace := s.trace ++ stopMsg c } ∧
    c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10] : List UInt64) ∧
    ∃ t, s.trace = s0.trace ++ t ∧ NoHand t ∧ ValidatesOnce t ∧ TouchesOK s0 s

/-- The run has entered the kernel: RIP is the entry `e`, RSI the zero page, and handing over
there, with the memory as it is, is what `HandedOver` asks of the run from `s0`. -/
def Entered (s0 : St) (m : MX) : Prop :=
  ∃ e : UInt64, m.rip = e.toNat ∧
    HandedOver s0 { m.st with trace := m.st.trace ++ [.handover e (m.reg 6)] }

/-- **Statements 1, 2, 4 and 5, for the ROM's bytes, from `fw_entry`.**  Every run of the machine
through the image `fwlc --rom-bin` writes, loaded at any byte address `b`, from the entry's
first byte (any registers, any stack), either enters the kernel (`cli; jmp rdi`, the image's
own hand-over routine) with a verified kernel, initrd and command line and a correct zero page
in RSI, or ends at the `hlt` of the stop (`fw_prim_fail`, the image's own proved routine),
having written `snpfw: stop 0x`, one of the codes 1, 2 or 4 to 10 and a newline to COM1, having not
handed over. -/
theorem rom_entry_machine (b : Nat) (hb : b + (image RomCode.romCode).length < 2 ^ 64) (m : MX)
    (hsh : ∀ x, m.st.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x)
    (hpc : m.rip = b + codeAt RomCode.romCode (Program.code rom).length) :
    MReaches (image RomCode.romCode) b
      (fun m' => Entered m.st m' ∨ Stopped (image RomCode.romCode) b m.st m') m := by
  refine (rom_entry_call b hb m hsh hpc).trans fun m' ⟨hb', hsp, hp⟩ => ?_
  rcases hp with ⟨hdec, hc, hq⟩ | ⟨hdec, hv⟩
  · obtain ⟨rest, hat⟩ := fail_at RomCode.romCode
    have hroom := fail_room RomCode.romCode
    generalize hT : tabAt RomCode.romCode "fw_prim_fail" = T at *
    refine MReaches.at (r := m'.rip) (len := 5) rfl hb' hdec ⟨_, .call hsp⟩ fun m1 h1 => ?_
    cases h1
    have hr : ripOf ((b + T : Nat) : Int) = b + T := by
      unfold ripOf; rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    have himg : (image RomCode.romCode).drop (b + T - b) = bytes failRoutine ++ rest := by
      rw [show b + T - b = T by omega]; exact hat
    refine (routine_fail (m0 := ⟨ripOf ((b + T : Nat) : Int), updN m'.reg 4 (m'.reg 4 - 8), m'.zf,
        m'.cf, updS m'.stk (m'.reg 4 - 8) (UInt64.ofNat (m'.rip + 5)), m'.st⟩)
      (by simp only; omega) (by simp only; omega) (by simp only; rw [hr]; exact himg)).mono
      fun m'' ⟨hrip, hst⟩ => ?_
    simp only [hr] at hrip hst
    have hh := fail_hlt (by omega) himg
    rw [← hrip] at hh
    exact .inr ⟨by omega, hh, m'.reg 7, m'.st, by simpa [updN] using hst, hc, hq⟩
  · obtain ⟨rest, hat⟩ := routine_at RomCode.romCode .handover rfl
    have hend := routine_end RomCode.romCode .handover rfl
    have hil : sizes RomCode.romCode + routines.length ≤ (image RomCode.romCode).length := by
      simp [image, encFrom_length, Fwl.bytes]
    generalize hT : tabAt RomCode.romCode PrimOp.handover.sym = T at *
    refine MReaches.at (r := m'.rip) (len := 5) rfl hb' hdec ⟨_, .call hsp⟩ fun m1 h1 => ?_
    cases h1
    have hr : ripOf ((b + T : Nat) : Int) = b + T := by
      unfold ripOf; rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    refine (routine_handover (rest := rest) (m0 := ⟨ripOf ((b + T : Nat) : Int),
        updN m'.reg 4 (m'.reg 4 - 8), m'.zf, m'.cf,
        updS m'.stk (m'.reg 4 - 8) (UInt64.ofNat (m'.rip + 5)), m'.st⟩)
      (by simp only; omega)
      (by simp only; rw [hr, show b + T - b = T by omega]; exact hat)).mono fun m'' ⟨hrip, hreg, hst⟩ => ?_
    refine .inl ⟨m'.reg 7, by rw [hrip]; simp [updN], ?_⟩
    rw [hst, hreg]
    simpa [updN] using hv

/-- **The same, from the page tables.**  Under SEV with the C-bit at `cpos`, if the bytes the
firmware sees as shared are those the walk over `fw_reset32`'s tables (`PageTables.entry`) leaves
unencrypted, the run from `fw_entry` ends as `rom_entry_machine` says: the only shared memory
is the fw_cfg descriptor page and the bounce buffer (`PageTables.hsh_of_tables`). -/
theorem rom_boot_machine (cpos : Nat) (hc : 32 ≤ cpos) (b : Nat)
    (hb : b + (image RomCode.romCode).length < 2 ^ 64) (m : MX)
    (hpt : ∀ x : UInt64, m.st.shared x = true → x.toNat < 2 ^ 32 ∧
      ∃ pa, PageTables.walk cpos (PageTables.entry (2 ^ cpos)) 0x1000 x.toNat = some (pa, false))
    (hpc : m.rip = b + codeAt RomCode.romCode (Program.code rom).length) :
    MReaches (image RomCode.romCode) b
      (fun m' => Entered m.st m' ∨ Stopped (image RomCode.romCode) b m.st m') m :=
  rom_entry_machine b hb m (PageTables.hsh_of_tables cpos hc m.st hpt) hpc

end Snpfw.Proofs.RomMachine
