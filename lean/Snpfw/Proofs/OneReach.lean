import Snpfw.Proofs.OneMemory

/-!
# The one-memory machine gets where the two-memory one does

`Proofs/OneMemory.lean` proves that every step of the one-memory machine (`Fwl/OneMem.lean`), on which the CPU runs
the program, is a step of the two-memory one, on which the program is proved.  That is half: a machine with no step
at all would satisfy it.  Here the other half: from a state that agrees with one of the two-memory machine's, with the
stack's words private, the one-memory machine has a step wherever the two-memory one has (`rexec_of`).  The stack's
words are private at every state on the way (`stack_private`), so every run of the one-memory machine from the program's
entry, like every run of the two-memory one (`rom_entry_machine`), enters the kernel or stops (`rom_entry_one`).
-/

namespace Snpfw.Proofs.OneReach
open Snpfw Snpfw.Fwl Snpfw.Fwl.Whole Snpfw.Proofs.OneMemory Snpfw.Proofs.RomMachine

set_option linter.deprecated false
set_option autoImplicit false

/-- A primitive without a routine does the same with any memory. -/
theorem prim_with {p : PrimOp} (hr : p.routine = none) {a : List UInt64} {s s2 : St} {v : UInt64}
    (h : p.run a s = .ok v s2) (M : UInt64 → UInt8) : p.run a { s with mem := M } = .ok v { s2 with mem := M } := by
  cases p <;> simp only [PrimOp.routine, reduceCtorEq] at hr
  · cases h; rfl
  · revert h
    simp only [PrimOp.run, Prim.pvalidate]
    by_cases h1 : ((a.getD 0 0 &&& 0xFFF != 0) || (a.getD 1 0 != 0)) = true
    · simp only [h1, if_true]; intro h; cases h; rfl
    · simp only [h1, Bool.false_eq_true, if_false]
      by_cases h2 : (s.rmp (a.getD 0 0) == (a.getD 2 0 != 0)) = true
      · simp only [h2, if_true]; intro h; cases h; rfl
      · simp only [h2, Bool.false_eq_true, if_false]; intro h; cases h; rfl

/-- **Progress**: where the two-memory machine has a step, from a state that agrees, with the stack's words private,
the one-memory machine has one. -/
theorem rexec_of {img : List Piece} {b next : Nat} {mi : MInstr} {c : RX} {m m' : MX} (h : Sim c m)
    (hp : ∀ a, InStk a → Priv c.st a) (hx : MExec img b next mi m m') : ∃ c', RExec img b next mi c c' := by
  obtain ⟨M, rfl, -, -⟩ := h
  cases hx with
  | movLoad hs => exact ⟨_, .movLoad hs (hp _ hs)⟩
  | movStore hs => exact ⟨_, .movStore hs⟩
  | push hs => exact ⟨_, .push hs⟩
  | pop hs => exact ⟨_, .pop hs (hp _ hs)⟩
  | call hs => exact ⟨_, .call hs⟩
  | cmpMem hs => exact ⟨_, .cmpMem hs (hp _ hs)⟩
  | addMem1 hs => exact ⟨_, .addMem1 (zf := false) (cf := false) hs (hp _ hs)⟩
  | ret hs => exact ⟨_, .ret hs (hp _ hs)⟩
  | callSym hsym hr hroom hrun hcs hv _ =>
    exact ⟨_, .callSym hsym hr hroom (prim_with hr hrun M) hcs hv (mem' := M) (zf := false) (cf := false) (fun _ _ => rfl)⟩
  | outP => exact ⟨_, .outP (mem' := M) (fun _ _ => rfl)⟩
  | inP => exact ⟨_, .inP (mem' := M) (fun _ _ => rfl)⟩
  | loadZx8 => exact ⟨_, .loadZx8 rfl⟩
  | loadRdi => exact ⟨_, .loadRdi rfl⟩
  | store8Rdi => exact ⟨_, .store8Rdi rfl⟩
  | storeRdi => exact ⟨_, .storeRdi rfl⟩
  | loadIdx h1 h2 => exact ⟨_, .loadIdx h1 h2⟩
  | alu => exact ⟨_, .alu (zf := false) (cf := false)⟩
  | subRsp => exact ⟨_, .subRsp (zf := false) (cf := false)⟩
  | addRsp => exact ⟨_, .addRsp (zf := false) (cf := false)⟩
  | xorEax1 => exact ⟨_, .xorEax1 (zf := false) (cf := false)⟩
  | shrImm => exact ⟨_, .shrImm (zf := false) (cf := false)⟩
  | andEaxImm8 => exact ⟨_, .andEaxImm8 (zf := false) (cf := false)⟩
  | addAlImm => exact ⟨_, .addAlImm (zf := false) (cf := false)⟩
  | _ => exact ⟨_, by constructor⟩

theorem rstep_of {img : List Piece} {b : Nat} {c : RX} {m m' : MX} (h : Sim c m)
    (hp : ∀ a, InStk a → Priv c.st a) (hs : MStep img b m m') : ∃ c', RStep img b c c' := by
  obtain ⟨mi, len, hb, hd, hx⟩ := hs
  have hrip : c.rip = m.rip := by obtain ⟨M, rfl, -⟩ := h; rfl
  obtain ⟨c', hc⟩ := rexec_of h hp hx
  exact ⟨c', mi, len, hrip ▸ hb, hrip ▸ hd, hrip ▸ hc⟩

/-- Every run of the one-memory machine from `c` reaches `P`. -/
inductive RReaches (P : RX → Prop) : RX → Prop where
  | done {c} : P c → RReaches P c
  | step {c} : (∃ c', RStep prog romBase c c') → (∀ c', RStep prog romBase c c' → RReaches P c') → RReaches P c

/-- What the two-memory machine reaches from a state on a run from the entry, the one-memory machine reaches from a
state that agrees. -/
theorem reaches_one {c0 : RX} (h0 : At c0.mx) {P : MX → Prop} {Q : RX → Prop} (hq : ∀ c m, RRuns c0 c → Sim c m → P m → Q c)
    {m : MX} (hm : MReaches prog romBase P m) :
    ∀ c, RRuns c0 c → IRuns prog romBase c0.mx (.run m) → Sim c m → RReaches Q c := by
  induction hm with
  | done hp => exact fun c r _ h => .done (hq _ _ r h hp)
  | @step m hex _ ih =>
    intro c r i h
    obtain ⟨m1, hs⟩ := hex
    refine .step (rstep_of h (fun a ha => stack_private h0 r ha) hs) fun c' st => ?_
    obtain ⟨m', hs', i', h'⟩ := sim_step h0 i h st
    exact ih m' hs' c' (.step r st) i' h'

/-- The run has stopped as `Stopped` says, on the one-memory machine. -/
def RStopped (s0 : St) (c : RX) : Prop := ∃ m, Sim c m ∧ Stopped prog romBase s0 m

/-- **The ROM's bytes from `fw_entry`, on the CPU's one memory.**  Every run of the one-memory machine from the
program's entry, with the shared pages as `At` says, comes to a state on a run from the entry (`RRuns`) where it enters the kernel with everything `REntered` says (`rom_boot`'s
good end), or stops at the `hlt` of `fw_prim_fail`, having written the stop message and handed nothing over. -/
theorem rom_entry_one {c0 : RX} (h0 : At c0.mx) :
    RReaches (fun c => RRuns c0 c ∧ (REntered c0.st c ∨ RStopped c0.st c)) c0 := by
  have hb : romBase + (image RomCode.romCode).length < 2 ^ 64 := by
    have := prog_fits
    unfold prog at this; omega
  exact reaches_one h0 (fun c m r h hp => ⟨r, hp.elim (fun he => .inl (entered_sim h he)) (fun hs => .inr ⟨m, h, hs⟩)⟩)
    (rom_entry_machine romBase hb c0.mx h0.shared h0.rip) c0 .refl .refl (sim_mx c0)

end Snpfw.Proofs.OneReach
