import Snpfw.Fwl.Cut
import Snpfw.Fwl.Prims
import Snpfw.Fwl.M32

/-!
# The machines, with events the host injects

Under SEV-SNP without the (optional) interrupt restrictions, the host may inject an interrupt or an
exception before any instruction, `cli` or not, with any vector and any error code.  These are the two
machines with such events; what an event does is what `rom/handlers.S`'s and `rom/start.S`'s handlers do.

**64-bit** (`IRuns`).  Every vector but 29 stops the CPU for good (`exc_N`: a message, a request to
end the guest, `hlt`), and so does 29, #VC, except when the error code says port I/O *and* the bytes
at RIP are one of the six port instructions (`portAt`, the handler's own test): then it does the port
access those bytes say and steps over them.  That is how the CPU gets through a port instruction
under SEV-SNP anyway, so it is the instruction's step in `Machine.lean`, at the same place.

**32-bit** (`IRuns32`).  Only #GP has a gate.  Its handler serves one address, `fw_reset32`'s RDMSR of
SEV_STATUS, which then reads 0; at any other it halts; any other vector finds no gate, which is a #GP in turn, or
a shutdown.  And CPUID, under SEV-SNP a #VC, has no gate either: stopped.

The 64-bit rules are proved of the handlers' bytes (`event_ok`, `vc_whole` in `Proofs/EventStep.lean`): they do
that, leave the program's memory, registers and stack alone when they return (they have their own stacks,
IST), and a CPU that has stopped runs nothing but the stop, however many more events come (each starts the
handler's stack from the top).  The 32-bit one is too: `gp_event`, `served_gp` (`Proofs/Gp32.lean`).
-/

namespace Snpfw.Fwl

/-! ## 64-bit -/

/-- Runs of the machine: `m'` is reached from `m` in some number of steps. -/
inductive Runs (img : List Piece) (b : Nat) : MX → MX → Prop where
  | refl {m} : Runs img b m m
  | step {m m1 m'} : MStep img b m m1 → Runs img b m1 m' → Runs img b m m'

theorem Runs.snoc {img : List Piece} {b : Nat} {m m1 m' : MX} (h : Runs img b m m1) (s : MStep img b m1 m') : Runs img b m m' := by
  induction h with
  | refl => exact .step s .refl
  | step h1 _ ih => exact .step h1 (ih s)

/-- A CPU that runs, or one an event has stopped, with the firmware's state at that moment. -/
inductive IState where
  | run (m : MX)
  | stopped (s : St)

/-- The firmware's state. -/
def IState.st : IState → St
  | .run m => m.st
  | .stopped s => s

/-- `vc_handler`'s test of the bytes at RIP: the port instruction they are, and its length. -/
def portAt : List Piece → Option (MInstr × Nat)
  | .byte b :: r =>
    if b = 0x66 then
      (if isByte r 0xED then some (.inP 2, 2) else if isByte r 0xEF then some (.outP 2, 2) else none)
    else if b = 0xEC then some (.inP 1, 1)
    else if b = 0xEE then some (.outP 1, 1)
    else if b = 0xED then some (.inP 4, 1)
    else if b = 0xEF then some (.outP 4, 1)
    else none
  | _ => none

/-- Runs with events. -/
inductive IRuns (img : List Piece) (b : Nat) : MX → IState → Prop where
  | refl {m} : IRuns img b m (.run m)
  | step {m m1 s} : MStep img b m m1 → IRuns img b m1 s → IRuns img b m s
  /-- an event that stops the CPU -/
  | stop {m} : IRuns img b m (.stopped m.st)
  /-- a #VC for port I/O where a port instruction is: the handler does it -/
  | port {m mi len m1 s} : b ≤ m.rip → portAt (img.drop (m.rip - b)) = some (mi, len) →
      MExec img b (m.rip + len) mi m m1 → IRuns img b m1 s → IRuns img b m s

/-- The handler reads a port instruction where the machine does, and the same one. -/
theorem portAt_decode {l : List Piece} {p : MInstr × Nat} (h : portAt l = some p) (r : Nat) :
    decode r l = some p := by
  unfold portAt at h
  split at h
  · rename_i b r'
    (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; simp_all [decode]; done)
      | (cases h
         have e : isByte r' 0xED = true := by assumption
         have e2 : isByte r' 0xEF = false := by
           unfold isByte at e ⊢
           split at e
           · simp only [beq_iff_eq] at e; simp only [e]; rfl
           · cases e
         simp_all [decode])
  · cases h

/-- A #VC for port I/O is a step of the machine. -/
theorem port_step {img : List Piece} {b : Nat} {m m1 : MX} {mi : MInstr} {len : Nat} (hb : b ≤ m.rip)
    (hp : portAt (img.drop (m.rip - b)) = some (mi, len)) (hx : MExec img b (m.rip + len) mi m m1) :
    MStep img b m m1 := ⟨mi, len, hb, portAt_decode hp _, hx⟩

/-- **Events add no new run**: with them, the CPU is where it could be without, or stopped there. -/
theorem IRuns.runs {img : List Piece} {b : Nat} {m : MX} {s : IState} (h : IRuns img b m s) :
    ∃ m', Runs img b m m' ∧ (s = .run m' ∨ s = .stopped m'.st) := by
  induction h with
  | refl => exact ⟨_, .refl, .inl rfl⟩
  | stop => exact ⟨_, .refl, .inr rfl⟩
  | step h1 _ ih => obtain ⟨m', r, e⟩ := ih; exact ⟨m', .step h1 r, e⟩
  | port hb hp hx _ ih => obtain ⟨m', r, e⟩ := ih; exact ⟨m', .step (port_step hb hp hx) r, e⟩

/-- A run with events either has been through `P`, or every run from where it is (or was, if stopped)
still reaches `P`. -/
theorem IRuns.through {img : List Piece} {b : Nat} {P : MX → Prop} {m : MX} {s : IState}
    (h : IRuns img b m s) (hm : MReaches img b P m) :
    (∃ p, P p ∧ Runs img b m p ∧ IRuns img b p s) ∨
    (∃ m', Runs img b m m' ∧ MReaches img b P m' ∧ (s = .run m' ∨ s = .stopped m'.st)) := by
  have key : ∀ {m m1 : MX} {s : IState}, MStep img b m m1 → IRuns img b m1 s →
      (MReaches img b P m1 → (∃ p, P p ∧ Runs img b m1 p ∧ IRuns img b p s) ∨
        (∃ m', Runs img b m1 m' ∧ MReaches img b P m' ∧ (s = .run m' ∨ s = .stopped m'.st))) →
      MReaches img b P m → (∃ p, P p ∧ Runs img b m p ∧ IRuns img b p s) ∨
        (∃ m', Runs img b m m' ∧ MReaches img b P m' ∧ (s = .run m' ∨ s = .stopped m'.st)) := by
    intro m m1 s h1 h2 ih hm
    cases hm with
    | done hp => exact .inl ⟨m, hp, .refl, .step h1 h2⟩
    | step _ hall =>
      rcases ih (hall _ h1) with ⟨p, hp, r, i⟩ | ⟨m', r, i, e⟩
      · exact .inl ⟨p, hp, .step h1 r, i⟩
      · exact .inr ⟨m', .step h1 r, i, e⟩
  induction h with
  | refl => exact .inr ⟨_, .refl, hm, .inl rfl⟩
  | stop => exact .inr ⟨_, .refl, hm, .inr rfl⟩
  | step h1 h2 ih => exact key h1 h2 ih hm
  | port hb hp hx h2 ih => exact key (port_step hb hp hx) h2 ih hm

/-- What every run reaches, some run does. -/
theorem MReaches.exists {img : List Piece} {b : Nat} {P : MX → Prop} {m : MX}
    (h : MReaches img b P m) : ∃ p, P p ∧ Runs img b m p := by
  induction h with
  | done hp => exact ⟨_, hp, .refl⟩
  | step he _ ih => obtain ⟨m', h1⟩ := he; obtain ⟨p, hp, r⟩ := ih _ h1; exact ⟨p, hp, .step h1 r⟩

/-- A step only adds to the trace and to the record of bytes touched, and never a hand-over (on the
machine that is a jump out of the image). -/
theorem mstep_ext {img : List Piece} {b : Nat} {m m' : MX} (h : MStep img b m m') :
    Ext m.st m'.st ∧ Quiet' m.st m'.st := by
  obtain ⟨mi, len, _, _, hx⟩ := h
  have same : Ext m.st m.st ∧ Quiet' m.st m.st := ⟨Ext.refl _, [], by simp, fun _ h => nomatch h⟩
  cases hx with
  | @callSym _ _ p _ _ _ _ _ _ _ hr _ hrun =>
    exact ⟨prim_ext hrun, prim_quiet (p := p) (by intro e; subst e; cases hr) hrun⟩
  | loadZx8 h => exact ⟨prim_ext (p := .load8) (a := [m.reg 7]) h, prim_quiet (p := .load8) (by decide) (a := [m.reg 7]) h⟩
  | loadRdi h => exact ⟨prim_ext (p := .load64) (a := [m.reg 7]) h, prim_quiet (p := .load64) (by decide) (a := [m.reg 7]) h⟩
  | store8Rdi h => cases h; exact ⟨⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_append _ _⟩, [_], rfl, fun e he a c => by simp at he; subst he; simp⟩
  | storeRdi h => cases h; exact ⟨⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_append _ _⟩, [_], rfl, fun e he a c => by simp at he; subst he; simp⟩
  | outP => exact ⟨⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_rfl⟩, [_], rfl, fun e he a c => by simp at he; subst he; simp⟩
  | inP => exact ⟨⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_rfl⟩, [_], rfl, fun e he a c => by simp at he; subst he; simp⟩
  | _ => exact same

theorem Runs.ext {img : List Piece} {b : Nat} {m m' : MX} (h : Runs img b m m') :
    Ext m.st m'.st ∧ Quiet' m.st m'.st := by
  induction h with
  | refl => exact ⟨Ext.refl _, [], by simp, fun _ h => nomatch h⟩
  | step h1 _ ih => exact ⟨(mstep_ext h1).1.trans ih.1, (mstep_ext h1).2.trans ih.2⟩

theorem decode_nil (r : Nat) : decode r [] = none := rfl

theorem MStep.inside_of {img : List Piece} {b r : Nat} (hb : b ≤ r) {p : MInstr × Nat} (hd : decode r (img.drop (r - b)) = some p) :
    b ≤ r ∧ r < b + img.length := by
  refine ⟨hb, ?_⟩
  by_cases hl : r < b + img.length
  · exact hl
  · rw [List.drop_eq_nil_of_le (by omega), decode_nil] at hd; cases hd

/-- The bytes a step runs are the image's. -/
theorem MStep.inside {img : List Piece} {b : Nat} {m m' : MX} (h : MStep img b m m') :
    b ≤ m.rip ∧ m.rip < b + img.length := by
  obtain ⟨mi, len, hb, hd, _⟩ := h
  exact inside_of hb hd

/-! ## 32-bit -/

inductive IState32 where
  | run (m : S32)
  | stopped

/-- The instruction at EIP is CPUID. -/
def AtCpuid (img : List Piece) (b : Nat) (m : S32) : Prop :=
  ∃ len, decode32 m.eip (img.drop (m.eip - b)) = some (.cpuid, len)

/-- Runs under SEV-SNP with events; `rd` is the address the #GP handler serves. -/
inductive IRuns32 (img : List Piece) (b : Nat) (cpu : Cpu) (rd : Nat) : S32 → IState32 → Prop where
  | refl {m} : IRuns32 img b cpu rd m (.run m)
  | step {m m1 s} : ¬ AtCpuid img b m → Step32 img b cpu m m1 → IRuns32 img b cpu rd m1 s →
      IRuns32 img b cpu rd m s
  /-- an event (or a CPUID, which stops it by itself) -/
  | stop {m} : IRuns32 img b cpu rd m .stopped
  /-- #GP at `rd`: EAX = EDX = 0, past the two bytes of the RDMSR; the frame is below 0x9000 -/
  | gp {m mem' s} : m.eip = rd → (∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → mem' x = m.mem x) →
      IRuns32 img b cpu rd { m with eip := rd + 2, reg := upd32 (upd32 m.reg 0 0) 2 0, mem := mem' } s →
      IRuns32 img b cpu rd m s

/-- `m` gets to a CPUID by steps, whichever way, and never comes to `rd`. -/
inductive ToCpuid (img : List Piece) (b : Nat) (cpu : Cpu) (rd : Nat) : S32 → Prop where
  | here {m} : m.eip ≠ rd → AtCpuid img b m → ToCpuid img b cpu rd m
  | step {m} : m.eip ≠ rd → (∃ m', Step32 img b cpu m m') →
      (∀ m', Step32 img b cpu m m' → ToCpuid img b cpu rd m') → ToCpuid img b cpu rd m

/-- From such a state a run ends stopped, or is still on its way to the CPUID. -/
theorem ToCpuid.runs {img : List Piece} {b : Nat} {cpu : Cpu} {rd : Nat} {m : S32} {s : IState32}
    (h : ToCpuid img b cpu rd m) (hr : IRuns32 img b cpu rd m s) :
    s = .stopped ∨ ∃ m', s = .run m' ∧ ToCpuid img b cpu rd m' := by
  induction hr with
  | refl => exact .inr ⟨_, rfl, h⟩
  | stop => exact .inl rfl
  | step hn h1 _ ih =>
    cases h with
    | here _ hc => exact absurd hc hn
    | step _ _ hall => exact ih (hall _ h1)
  | gp he => cases h with
    | here hne _ => exact absurd he hne
    | step hne _ _ => exact absurd he hne

end Snpfw.Fwl
