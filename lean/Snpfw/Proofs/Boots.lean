import Snpfw.Proofs.RomFile
import Snpfw.Proofs.OneReach

/-!
# A CPU left alone boots

`whole` is about every run, with any events the host injects: at every moment the CPU is in a verified kernel, or in
the ROM, or stopped, having handed nothing over.  It does not say the kernel is reached, and with events it need not be:
the host can always stop the CPU.  Here, the runs in which it does neither (`Calm`: no event, no stop, each step one of
the four machines' or a join): every such run from the CPU's reset state, under SEV-SNP, reaches the first instruction
of a kernel entered as `Entered` says, or one of the four places where the firmware stops for good (`Halted`), each a
refusal it can tell apart:

* in `fw_reset32`, at its `hlt`, when the launch's CPUID page gives no C-bit;
* in the handlers, halted, when the host refuses the GHCB set-up;
* in the handlers, halted, when the host does not do the access of a port instruction in the program;
* in the program, at the `hlt` of `fw_prim_fail`, having written why to COM1 (`rom_boot`'s stop).

`boots`, from `start_ok` (the start), `entry_full` (`fw_reset32`, which under SEV-SNP runs no CPUID: `Reaches32`),
`setup_ok` (the 64-bit set-up), `rom_entry_one` (the program on the CPU's one memory), and `vc_event` and `call_ok` (its port
instructions and its calls of the primitives, through the handlers' bytes), with the joins between them.
-/

namespace Snpfw.Proofs.Boots
open Snpfw Snpfw.Fwl Snpfw.Fwl.Whole Snpfw.Gen Snpfw.Proofs.PageTables Snpfw.Proofs.Reset32 Snpfw.Proofs.Start
  Snpfw.Proofs.RomMachine Snpfw.Proofs.Events Snpfw.Proofs.Snp32 Snpfw.Proofs.OneMemory Snpfw.Proofs.OneReach
  Snpfw.Proofs.Whole

set_option linter.deprecated false
set_option autoImplicit false

/-- A step of the CPU left alone: `Step` without its events and without the stop. -/
inductive Calm (H : Hw) : W → W → Prop where
  | start {s s' cr3 cr4 efer} : Start.step H.o s = some s' → Calm H (.low s cr3 cr4 efer) (.low s' cr3 cr4 efer)
  | code32 {s s' cr3 cr4 efer m'} : ¬ AtCpuid reset32 reset32At (s.m32 cr3 cr4 efer) →
      Step32 reset32 reset32At H.cpu (s.m32 cr3 cr4 efer) m' → With32 s m' s' →
      Calm H (.low s cr3 cr4 efer) (.low s' m'.cr3 m'.cr4 m'.efer)
  | far {s cr3 cr4 efer sel n len d a} : reset32At ≤ s.eip →
      decode32 s.eip (reset32.drop (s.eip - reset32At)) = some (.ljmp sel n, len) →
      s.cr0 &&& 0x80000000 ≠ 0 → cr4 &&& 0x20 ≠ 0 → efer &&& 0x100 ≠ 0 →
      Start.desc s.gdtr sel = some (d, true) → Far n s a → Calm H (.low s cr3 cr4 efer) (.high cr3 a)
  | asm {cr3 a a'} : Asm.stepA H.E a = some a' → Calm H (.high cr3 a) (.high cr3 a')
  | enter {cr3 a c} : a.rip = Asm.fwEntry → Enter H.cpos H.rmp cr3 a c → Calm H (.high cr3 a) (.prog c)
  | prog {c c'} : Own c → RStep prog romBase c c' → Calm H (.prog c) (.prog c')
  /-- a port instruction: the CPU's own #VC, for port I/O, and the handlers' run, back to the program -/
  | port {c a0 a1 p} : portAt (prog.drop (c.rip - romBase)) = some p → romBase ≤ c.rip → c.rip < romBase + prog.length → View c a0 →
      Asm.deliver (vcE H.E c a0) a0 29 (some 0x7B) = some a1 → Calm H (.prog c) (.vc c a0 a1)
  | vcAsm {c a0 a a'} : Asm.stepA (vcE H.E c a0) a = some a' → Calm H (.vc c a0 a) (.vc c a0 a')
  | resume {c a0 a} : Asm.fetch a.rip = none → Calm H (.vc c a0 a) (.prog (back romBase prog c a))
  | pcall {c a0 a1 s len t} : romBase ≤ c.rip → decode c.rip (prog.drop (c.rip - romBase)) = some (.callSym s, len) → View c a0 →
      labelAt s = some t → Asm.execA (callE s H.E c a0) a0 len (.call t) = some a1 → Calm H (.prog c) (.call s c a0 a1)
  | callAsm {s c a0 a a'} : Asm.stepA (callE s H.E c a0) a = some a' → Calm H (.call s c a0 a) (.call s c a0 a')
  | ret {s c a0 a} : Asm.fetch a.rip = none → Calm H (.call s c a0 a) (.prog (callBack s c a))

theorem Calm.step {H : Hw} {w w' : W} (h : Calm H w w') : Step H w w' := by
  cases h with
  | start e => exact .start e
  | code32 a b c => exact .code32 a b c
  | far a b c d e f g => exact .far a b c d e f g
  | asm e => exact .asm e
  | enter a b => exact .enter a b
  | prog n e => exact .prog n e
  | port _ a b V d => exact .pevent 29 _ (by decide) a b V d
  | vcAsm e => exact .vcAsm e
  | resume e => exact .resume e
  | pcall a d V l e => exact .pcall a d V l e
  | callAsm e => exact .callAsm e
  | ret e => exact .ret e

/-- Every run of the CPU left alone from `w` reaches `P`. -/
inductive WReaches (H : Hw) (P : W → Prop) : W → Prop where
  | done {w} : P w → WReaches H P w
  | step {w} : (∃ w', Calm H w w') → (∀ w', Calm H w w' → WReaches H P w') → WReaches H P w

/-- Where the firmware stops for good, having handed nothing over, with `mem0` the memory at reset. -/
def Halted (H : Hw) (w0 : W) (mem0 : Nat → UInt8) : W → Prop
  -- `fw_reset32`'s `hlt`: the launch's CPUID page gives no C-bit
  | .low s _ _ _ => s.eip = reset32At + 368 ∧ snpMask mem0 = none
  -- the handlers' halt: the host refused the GHCB set-up
  | .high _ a => a.rip = Asm.hltA ∨ a.rip = Asm.hltA + 1
  -- the program's stop
  | .prog c => ∃ c0, EnteredAt H w0 c0 ∧ RRuns c0 c ∧ Entry mem0 c0 ∧ RStopped c0.st c
  -- the handlers' halt: the host did not do the access of the port instruction (`i`: `in`) the program is at
  | .vc c a0 a => ∃ c0, EnteredAt H w0 c0 ∧ RRuns c0 c ∧ Entry mem0 c0 ∧ (∃ (i : Bool) (w len : Nat),
      portAt (prog.drop (c.rip - romBase)) = some (if i then .inP w else .outP w, len) ∧ ¬ Asm.Served (vcE H.E c a0) a0 i) ∧
      Asm.Gone (vcE H.E c a0) a
  -- the primitives always return
  | .call .. => False
  | .off => False

/-! ## The program -/

theorem portAt_io {l : List Piece} {p : MInstr × Nat} (h : portAt l = some p) :
    ∃ (i : Bool) (w len : Nat), p = (if i then .inP w else .outP w, len) := by
  unfold portAt at h
  split at h
  · (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; exact ⟨true, _, _, rfl⟩)
      | (cases h; exact ⟨false, _, _, rfl⟩)
  · cases h

/-- The handlers' machine in the program's state. -/
theorem view_of (c : RX) : ∃ a, View c a := by
  obtain ⟨cell, h⟩ := cells_of fun n => c.st.mem (UInt64.ofNat n)
  exact ⟨⟨UInt64.ofNat c.rip, c.reg, c.zf, c.cf, cell, [], 0⟩, rfl, fun _ _ => rfl, rfl, rfl, fun x _ => by
    rw [h, UInt64.ofNat_toNat]⟩

/-- The program's run, its port instructions each a #VC, the handlers' instructions and the return. -/
theorem prog_reaches {H : Hw} (ok : H.E.Ok) (hrom : Asm.RomIs H.E prog romBase) {w0 : W} {mem0 : Nat → UInt8} {c0 : RX}
    (ea : EnteredAt H w0 c0) (hE : Entry mem0 c0) {Q : RX → Prop} {P : W → Prop} (hq : ∀ c, Q c → P (.prog c))
    (hP : ∀ w, Halted H w0 mem0 w → P w) {c : RX} (h : RReaches Q c) : RRuns c0 c → WReaches H P (.prog c) := by
  induction h with
  | done hc => exact fun _ => .done (hq _ hc)
  | @step c hex _ ih =>
    intro i
    obtain ⟨c1, mi, len, h0, hd, hx⟩ := hex
    have h1 := (MStep.inside_of h0 hd).2
    cases hp : portAt (prog.drop (c.rip - romBase)) with
    | none =>
      by_cases hs : ∃ s l, decode c.rip (prog.drop (c.rip - romBase)) = some (.callSym s, l)
      · obtain ⟨s, l, hs⟩ := hs
        have hc : Room 1 (c.reg 4) ∧ (s = "fw_prim_vmgexit_msr" ∨ s = "fw_prim_pvalidate" ∧ c.reg 6 = 0 ∧ c.reg 2 = 1) := by
          rcases prog_at ea hE i with ⟨-, h3⟩ | ⟨-, hc, -⟩
          · omega
          · exact hc _ _ hs
        have go := fun {a0 : Asm.A} (V : View c a0) => call_ok ok V (view_cbit hE i V) h0 h1 hs hc
        obtain ⟨a0, V⟩ := view_of c
        obtain ⟨t, a1, -, hl, e, -⟩ := go V
        refine .step ⟨_, .pcall h0 hs V hl e⟩ fun w' st' => ?_
        cases st' with
        | prog h => exact absurd hs (h.2 _ _)
        | port h => rw [hp] at h; cases h
        | @pcall _ a0 a1 s' l' t' _ hs' V hl' e' =>
          rw [hs] at hs'; cases hs'
          obtain ⟨t2, y, a2, hl2, e2, st, -, hf, hr⟩ := go V
          rw [hl'] at hl2; cases hl2
          rw [e'] at e2; cases e2
          clear e'
          induction st with
          | refl =>
            refine .step ⟨_, .ret hf⟩ fun w' st' => ?_
            cases st' with
            | callAsm e => simp only [Asm.stepA, hf] at e; cases e
            | ret _ => exact ih _ hr (i.step hr)
          | step hl e _ ih' =>
            refine .step ⟨_, .callAsm e⟩ fun w' st' => ?_
            cases st' with
            | callAsm e' => rw [e] at e'; cases e'; exact ih' hf hr
            | ret hf => obtain ⟨-, _, _, h, -⟩ := hl; rw [hf] at h; cases h
      · have own : Own c := ⟨hp, fun s l h => hs ⟨s, l, h⟩⟩
        refine .step ⟨_, .prog own ⟨mi, len, h0, hd, hx⟩⟩ fun w' st' => ?_
        cases st' with
        | prog _ e => exact ih _ e (i.step e)
        | port h => rw [hp] at h; cases h
        | pcall _ h => exact absurd h (own.2 _ _)
    | some p =>
      have hd' : decode c.rip (prog.drop (c.rip - romBase)) = some p := portAt_decode hp _
      -- what the #VC comes to, from any view of the program's state
      have go := fun {a0 : Asm.A} (V : View c a0) => vc_event ok hrom V (view_cbit hE i V) h0 h1 ⟨_, _, hd⟩ (v := 29) (by decide) (some 0x7B)
      obtain ⟨a0, V⟩ := view_of c
      obtain ⟨a1, e, -⟩ := go V
      refine .step ⟨_, .port hp h0 h1 V e⟩ fun w' st' => ?_
      cases st' with
      | prog h => rw [h.1] at hp; cases hp
      | pcall _ h =>
        obtain ⟨io, w, l, rfl⟩ := portAt_io hp
        rw [hd'] at h; cases io <;> cases h
      | @port _ a0 a1 _ _ _ _ V e =>
        obtain ⟨y, e', a2, st, -, g⟩ := go V
        rw [e] at e'; cases e'
        clear e
        induction st with
        | refl =>
          rcases g with ⟨g, hs⟩ | ⟨hf, hr⟩
          · obtain ⟨io, w, len, rfl⟩ := portAt_io hp
            exact .done (hP _ ⟨c0, ea, i, hE, ⟨io, w, len, hp, hs rfl rfl _ _ _ hp⟩, g⟩)
          · refine .step ⟨_, .resume hf⟩ fun w' st' => ?_
            cases st' with
            | vcAsm e => simp only [Asm.stepA, hf] at e; cases e
            | resume _ => exact ih _ hr (i.step hr)
        | step hl e _ ih' =>
          refine .step ⟨_, .vcAsm e⟩ fun w' st' => ?_
          cases st' with
          | vcAsm e' => rw [e] at e'; cases e'; exact ih' g
          | resume hf => obtain ⟨-, _, _, h, -⟩ := hl; rw [hf] at h; cases h

/-! ## 64-bit mode: the set-up, then `fw_entry` -/

theorem high_reaches {H : Hw} (ok : H.E.Ok) (hrom : Asm.RomIs H.E prog romBase) {w0 : W} {mem0 : Nat → UInt8}
    (hc : ∀ M, snpMask mem0 = some M → M.toNat * 4294967296 = 2 ^ H.cpos) (hl : Rom.AllValid H.rmp snpPages) {cr3 : UInt32} {a0 : Asm.A}
    (j : Jumped mem0 cr3 a0) (run : Run H w0 (.high cr3 a0)) :
    WReaches H (fun w => InKernel H w0 mem0 w ∨ Halted H w0 mem0 w) (.high cr3 a0) := by
  obtain ⟨a', st', -, h⟩ := Asm.setup_ok (E := H.E) j.rip
  have main : ∀ a, Asm.Steps H.E a0 a → Run H w0 (.high cr3 a) → Asm.Steps H.E a a' →
      WReaches H (fun w => InKernel H w0 mem0 w ∨ Halted H w0 mem0 w) (.high cr3 a) := by
    intro a r0 run r
    revert r0 run
    induction r with
    | refl =>
      intro r0 run
      rcases h with ⟨hs, -⟩ | ⟨-, hl, -⟩
      · -- at `fw_entry`: the program starts
        have hr := hs.rip
        obtain ⟨c, stc⟩ := enter_fires (H := H) (cr3 := cr3) hr
        cases stc with
        | enter hr' en =>
          refine .step ⟨_, .enter hr' en⟩ fun w' st => ?_
          cases st with
          | asm e => simp only [Asm.stepA, hr, no_fetch] at e; cases e
          | enter hr2 en2 =>
            have hE := entry_of ok hc hl j r0 hr2 en2
            have ea : EnteredAt H w0 _ := ⟨_, _, run, hr2, en2⟩
            exact prog_reaches ok hrom ea hE (fun c ⟨rr, hq⟩ => hq.elim (fun he => .inl ⟨_, c, rfl, ea, rr, hE, he⟩)
              (fun hs => .inr ⟨_, ea, rr, hE, hs⟩)) (fun _ h => .inr h)
              (rom_entry_one ⟨hE.rip.trans entry_at.symm, hE.shared⟩) .refl
      · exact .done (.inr (.inl hl))
    | step e r ih =>
      intro r0 run
      refine .step ⟨_, .asm e⟩ fun w' st => ?_
      cases st with
      | asm e' =>
        rw [e] at e'; cases e'
        exact ih st' h (r0.trans (.step e (.refl _))) (run.step (.asm e))
      | enter hr _ => simp only [Asm.stepA, hr, no_fetch] at e; cases e
  exact main a0 (.refl _) run st'

/-! ## 32-bit mode: `fw_reset32`, then the far jump -/

theorem or_bit32 (x : UInt32) : (x ||| 0x20) &&& 0x20 ≠ 0 := by
  intro h
  rw [and_or, UInt32.and_self] at h
  have h := congrArg UInt32.toNat h
  rw [UInt32.toNat_or] at h
  have : (0x20 : UInt32).toNat ≤ (x &&& 0x20).toNat ||| (0x20 : UInt32).toNat := Nat.right_le_or
  rw [h] at this; exact absurd this (by decide)

theorem or_bit64 (x : UInt64) : (x ||| 0x100) &&& 0x100 ≠ 0 := by
  intro h
  have h := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, UInt64.toNat_or, Nat.and_comm, Nat.and_or_distrib_left, Nat.and_self] at h
  have : (0x100 : UInt64).toNat ≤ ((0x100 : UInt64).toNat &&& x.toNat) ||| (0x100 : UInt64).toNat := Nat.right_le_or
  rw [h] at this; exact absurd this (by decide)

/-- What `fw_reset32`'s runs reach, the CPU left alone reaches, from a state that agrees. -/
theorem code_reach {H : Hw} {w0 : W} (h7 : H.cpu.status.toUInt32 &&& 7 = 7) {P32 : S32 → Prop} {Q : W → Prop}
    {m : S32} (hm : Reaches32 reset32 reset32At H.cpu P32 m)
    (k : ∀ s cr3 cr4 efer, P32 (s.m32 cr3 cr4 efer) → Segs s → Run H w0 (.low s cr3 cr4 efer) →
      WReaches H Q (.low s cr3 cr4 efer)) :
    ∀ s cr3 cr4 efer, s.m32 cr3 cr4 efer = m → Segs s → Run H w0 (.low s cr3 cr4 efer) →
      WReaches H Q (.low s cr3 cr4 efer) := by
  induction hm with
  | done hp => intro s cr3 cr4 efer e sg run; subst e; exact k _ _ _ _ hp sg run
  | @step m hcp hex _ ih =>
    intro s cr3 cr4 efer e sg run
    subst e
    have hn : ¬ AtCpuid reset32 reset32At (s.m32 cr3 cr4 efer) := fun ⟨len, hl⟩ => hcp h7 len hl
    obtain ⟨m', st⟩ := hex
    obtain ⟨i, len, hb, hd, hx⟩ := st
    have hd : decode32 s.eip (reset32.drop (s.eip - reset32At)) = some (i, len) := hd
    have hb : reset32At ≤ s.eip := hb
    have hlt : s.eip < reset32At + 371 := by
      rcases Nat.lt_or_ge s.eip (reset32At + 371) with hc | hc
      · exact hc
      · rw [List.drop_eq_nil_of_le (by rw [Start.reset32_length]; omega)] at hd; cases hd
    refine .step ?_ fun w' st => ?_
    · obtain ⟨f, h1, h2, h3⟩ := with_flags s.eflags m'.zf m'.cf
      have e : ({ s with eip := m'.eip, reg := m'.reg, eflags := f, cr0 := m'.cr0, mem := m'.mem } : Start.S).m32
          m'.cr3 m'.cr4 m'.efer = m' := by
        unfold Start.S.m32; simp only [h1, h2]
      exact ⟨_, .code32 hn ⟨i, len, hb, hd, hx⟩ ⟨e, rfl, rfl, rfl, rfl, h3⟩⟩
    · have run' := run.step st.step
      cases st with
      | start e => rw [no_start_step sg.cs hb hlt] at e; cases e
      | code32 _ st' w => exact ih _ st' _ _ _ _ w.m32 (sg.next w) run'
      | far _ hd' =>
        rw [hd] at hd'; cases hd'; cases hx

/-- From `fw_reset32`'s first instruction, with the state `rom/start.S` leaves. -/
theorem low_reaches {H : Hw} (ok : H.E.Ok) (hrom : Asm.RomIs H.E prog romBase) (h7 : H.cpu.status.toUInt32 &&& 7 = 7) {s0 : Start.S} (h0 : Start.Reset s0)
    (hc : ∀ M, snpMask s0.mem = some M → M.toNat * 4294967296 = 2 ^ H.cpos) (hl : Rom.AllValid H.rmp snpPages) {c3 c4 : UInt32} {ef : UInt64}
    {s1 : Start.S} (r : Start.run H.o 17 s0 = some s1) {w0 : W} (run : Run H w0 (.low s1 c3 c4 ef)) :
    WReaches H (fun w => InKernel H w0 s0.mem w ∨ Halted H w0 s0.mem w) (.low s1 c3 c4 ef) := by
  obtain ⟨p1, -, reach⟩ := code_reaches (H := H) (c3 := c3) (c4 := c4) (ef := ef) h0 r
  refine code_reach h7 reach (fun s cr3 cr4 efer hp sg run => ?_) s1 c3 c4 ef rfl (segs_of p1) run
  rcases hp with ⟨he, hE⟩ | ⟨E, hE, he, hdec, -, hw, hm, hc3, hc4, hef, hc0⟩
  · rw [entryMask_snp _ _ h7] at hE
    exact .done (.inr ⟨he, hE⟩)
  · have he : s.eip = reset32At + 257 := he
    have hlt : s.eip < reset32At + 371 := by rw [he]; unfold reset32At; omega
    obtain ⟨a, sta⟩ := far_fires (H := H) (cr3 := cr3) (cr4 := cr4) (efer := efer) sg he
      (by have : s.cr0 = s1.cr0 ||| 0x80000000 := hc0; rw [this]; exact or_pg _)
      (by have : cr4 = c4 ||| 0x20 := hc4; rw [this]; exact or_bit32 _)
      (by have : efer = ef ||| 0x100 := hef; rw [this]; exact or_bit64 _)
    cases sta with
    | far a1 a2 a3 a4 a5 a6 a7 =>
      refine .step ⟨_, .far a1 a2 a3 a4 a5 a6 a7⟩ fun w' st => ?_
      have run' := run.step st.step
      cases st with
      | start e => rw [no_start_step sg.cs (by rw [he]; exact Nat.le_add_right _ _) hlt] at e; cases e
      | code32 _ st' _ => exact absurd st' (no_step (Nat.le_refl _) img_self (.inr he))
      | far _ hd _ _ _ _ hf =>
        have hdec : decode32 s.eip (reset32.drop (s.eip - reset32At)) = some (.ljmp 0x10 "fw_snp_entry", 7) := hdec
        rw [hd] at hdec; cases hdec
        rw [entryMask_snp _ _ h7] at hE
        refine high_reaches ok hrom hc hl ⟨?_, hf.log, hc3, ⟨E, hE, fun k h1 h2 h3 => ?_⟩, fun x hx h' => ?_⟩ run'
        · have := hf.rip; rw [snp_entry_at] at this; exact (Option.some.inj this).symm
        · rw [cell_word hf.mem h3 (by omega)]; exact hw k h1 h2 h3
        · rw [hf.mem x hx]; exact hm _ h'

/-! ## The start, and all of it -/

theorem start_reach {H : Hw} {s0 : Start.S} (h0 : Start.Reset s0) {c3 c4 : UInt32} {ef : UInt64} {s1 : Start.S}
    (r : Start.run H.o 17 s0 = some s1) {w0 : W} {Q : W → Prop}
    (k1 : Run H w0 (.low s1 c3 c4 ef) → WReaches H Q (.low s1 c3 c4 ef)) :
    ∀ n k, n + k = 17 → ∀ s, Start.run H.o k s0 = some s → Run H w0 (.low s c3 c4 ef) →
      WReaches H Q (.low s c3 c4 ef) := by
  intro n
  induction n with
  | zero =>
    intro k hk s hs run
    obtain rfl : k = 17 := by omega
    rw [r] at hs; cases hs; exact k1 run
  | succ n ih =>
    intro k hk s hs run
    have hk' : k < 17 := by omega
    obtain ⟨s', hs'⟩ : ∃ s', Start.run H.o (k + 1) s0 = some s' := by
      by_cases h17 : k + 1 < 17
      · have := start_ip H.o h0.cr0 s0.reg s0.seg s0.mem (k + 1) h17
        rw [← reset_eq h0] at this
        obtain ⟨s', e, -⟩ := Option.map_eq_some_iff.mp this
        exact ⟨s', e⟩
      · obtain rfl : k = 16 := by omega
        exact ⟨s1, r⟩
    have hst : Start.step H.o s = some s' := by
      rw [run_succ', hs, Option.bind_some] at hs'; exact hs'
    have hin := (start_in H.o h0 hk' hs).1
    refine .step ⟨_, .start hst⟩ fun w' st => ?_
    cases st with
    | start e =>
      rw [hst] at e; cases e
      exact ih (k + 1) (by omega) _ hs' (run.step (.start hst))
    | code32 _ h1 _ =>
      obtain ⟨_, _, hb, _⟩ := h1
      have : reset32At ≤ s.eip := hb
      omega
    | far hb => omega

/-- **A CPU left alone boots.**  A CPU under SEV-SNP (SEV_STATUS[2:0] = 7) out of reset, with any registers and memory,
the launch's CPUID page giving the C-bit's place (`hc`) and the launch having validated the pages the footer lists (`hl`), the ROM
holding Lean's bytes (`ok`, `hrom`): every run in which the host
injects no event and does not stop the CPU, whatever else it answers, reaches the first instruction of a kernel entered
as `Entered` says (verified kernel, initrd and command line, a correct zero page), or stops for good in one of the
firmware's four refusals, having handed nothing over. -/
theorem boots {H : Hw} (ok : H.E.Ok) (hrom : Asm.RomIs H.E prog romBase) (h7 : H.cpu.status.toUInt32 &&& 7 = 7) {s : Start.S} (h0 : Start.Reset s)
    (hc : ∀ M, snpMask s.mem = some M → M.toNat * 4294967296 = 2 ^ H.cpos) (hl : Rom.AllValid H.rmp snpPages) (cr3 cr4 : UInt32) (efer : UInt64) :
    WReaches H (fun w => InKernel H (.low s cr3 cr4 efer) s.mem w ∨ Halted H (.low s cr3 cr4 efer) s.mem w)
      (.low s cr3 cr4 efer) := by
  obtain ⟨s1, r, -⟩ := start_ok H.o h0
  exact start_reach h0 r (low_reaches ok hrom h7 h0 hc hl r) 17 0 rfl s rfl .refl

/-- **A CPU that reads this file, left alone, boots** (`boots`, with `Proofs/RomFile.lean`'s file). -/
theorem boots_rom {H : Hw} (hr : RomFile.Reads H.E) (hs : H.E.status = H.cpu.status) (h7 : H.cpu.status.toUInt32 &&& 7 = 7)
    {s : Start.S} (h0 : Start.Reset s) (hc : ∀ M, snpMask s.mem = some M → M.toNat * 4294967296 = 2 ^ H.cpos) 
    (hl : ∀ pages, Spec.OvmfTable.sevMeta (RomFile.rom.getD · 0) 0x10000 = some pages → Rom.AllValid H.rmp pages)
    (cr3 cr4 : UInt32) (efer : UInt64) :
    WReaches H (fun w => InKernel H (.low s cr3 cr4 efer) s.mem w ∨ Halted H (.low s cr3 cr4 efer) s.mem w)
      (.low s cr3 cr4 efer) :=
  boots (RomFile.env_snp hr hs h7) (RomFile.rom_is hr) h7 h0 hc (hl _ RomFile.rom_qemu.2.1) cr3 cr4 efer

end Snpfw.Proofs.Boots
