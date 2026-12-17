import Snpfw.Fwl.Footer
import Snpfw.Proofs.Once

/-!
# The other CPUs touch no memory while they wait

Under SEV-SNP `rom/handlers.S` starts the other CPUs once, and they run `apPark` (`Fwl/Footer.lean`)
until Linux gives them other registers.  Everything else proved here is about one CPU, so it
needs the others to leave memory alone: `apPark_holds` says each instruction they execute is
one of the six of `AP`, none of which has a memory operand, and that the only MSR they write is the
GHCB's, with the request AP Reset Hold.

The model is the few instructions `apPark` uses, in 16-bit mode: `decode` after the AMD APM vol. 3
(operand-size prefix 0x66: a 32-bit operand), and what they do to the four registers that matter.
ASSUMPTION (GHCB specification, MSR protocol; KVM's `sev_handle_vmgexit_msr_protocol`): a VMGEXIT
for AP Reset Hold, when it returns, has changed only the GHCB MSR.

Without events, that is.  A host can inject an interrupt or an exception at any instruction, `cli`
or not, and the CPU is in real mode: it pushes FLAGS, CS and IP at SS:SP and jumps to what page 0
says.  `apPark_events` covers those.  The launch measures SS = 0 and SP = 0, so the first word of any
such push goes to 0xfffe, in a page that is never made valid: not by the launch
(`launch_not_stack`), not by this firmware (`rom_not_stack`), and not by Linux, whose e820 map does
not list it.  The push fails, and with it the delivery, before anything is written or any jump.
ASSUMPTIONS for it: the CPU delivers as `deliver` says (APM vol. 3, INT, real mode: the push comes
before the jump); a write to a page that is not valid does not happen (APM vol. 2, 15.36: #VC or a
nested page fault); #VC there cannot be delivered either, for the same reason, and that ends in a
shutdown, from which a host can at most run the CPU again as it was.
-/

namespace Snpfw.Proofs.ApPark
open Snpfw.Fwl

/-- The instructions; none reads or writes memory. -/
inductive AP where
  | cli
  | movEcx (v : Nat)
  | movEax (v : Nat)
  | xorEdx
  | wrmsr
  | vmgexit
  | jmp (d : Int)
  deriving DecidableEq, Repr

def imm32 (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

/-- The instruction the bytes start with, and its length. -/
def decode : List UInt8 → Option (AP × Nat)
  | 0xFA :: _ => some (.cli, 1)
  | 0x66 :: 0xB9 :: a :: b :: c :: d :: _ => some (.movEcx (imm32 a b c d), 6)
  | 0x66 :: 0xB8 :: a :: b :: c :: d :: _ => some (.movEax (imm32 a b c d), 6)
  | 0x66 :: 0x31 :: 0xD2 :: _ => some (.xorEdx, 3)
  | 0x0F :: 0x30 :: _ => some (.wrmsr, 2)
  | 0xF3 :: 0x0F :: 0x01 :: 0xD9 :: _ => some (.vmgexit, 4)
  | 0xEB :: d :: _ => some (.jmp (if d.toNat < 128 then d.toNat else (d.toNat : Int) - 256), 2)
  | _ => none

/-- A waiting CPU: its IP from `apPark`'s first byte, and its registers. -/
structure S where
  ip : Nat
  eax : Nat
  ecx : Nat
  edx : Nat

/-- The instruction at the IP. -/
def at_ (s : S) : Option (AP × Nat) := decode (footer.drop (apParkOff + s.ip))

/-- The state after it. -/
def next (s : S) : AP × Nat → S
  | (.movEcx v, l) => { s with ip := s.ip + l, ecx := v }
  | (.movEax v, l) => { s with ip := s.ip + l, eax := v }
  | (.xorEdx, l) => { s with ip := s.ip + l, edx := 0 }
  | (.jmp d, l) => { s with ip := ((s.ip + l : Nat) + d).toNat }
  | (_, l) => { s with ip := s.ip + l }

/-- The state after `n` instructions, if each of them was one of the model's. -/
def run : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => (at_ s).bind fun i => run n (next s i)

/-- Where the loop can be, and what its registers hold there. -/
def Inv (s : S) : Prop :=
  s.ip = 0 ∨ s.ip = 1 ∨ (s.ip = 7 ∧ s.ecx = 0xC0010130) ∨ (s.ip = 13 ∧ s.ecx = 0xC0010130 ∧ s.eax = 6) ∨
    ((s.ip = 16 ∨ s.ip = 18 ∨ s.ip = 22) ∧ s.ecx = 0xC0010130 ∧ s.eax = 6 ∧ s.edx = 0)

theorem inv_step (s : S) (h : Inv s) :
    ∃ i, at_ s = some i ∧ Inv (next s i) ∧
      (i.1 = .wrmsr → s.ecx = 0xC0010130 ∧ s.edx = 0 ∧ s.eax = 6) := by
  have d0 : decode (footer.drop (apParkOff + 0)) = some (.cli, 1) := by decide +kernel
  have d1 : decode (footer.drop (apParkOff + 1)) = some (.movEcx 0xC0010130, 6) := by decide +kernel
  have d7 : decode (footer.drop (apParkOff + 7)) = some (.movEax 6, 6) := by decide +kernel
  have d13 : decode (footer.drop (apParkOff + 13)) = some (.xorEdx, 3) := by decide +kernel
  have d16 : decode (footer.drop (apParkOff + 16)) = some (.wrmsr, 2) := by decide +kernel
  have d18 : decode (footer.drop (apParkOff + 18)) = some (.vmgexit, 4) := by decide +kernel
  have d22 : decode (footer.drop (apParkOff + 22)) = some (.jmp (-8), 2) := by decide +kernel
  unfold at_
  rcases h with h | h | ⟨h, h1⟩ | ⟨h, h1, h2⟩ | ⟨h | h | h, h1, h2, h3⟩ <;> rw [h]
  · exact ⟨_, d0, by simp [Inv, next, h], by simp⟩
  · exact ⟨_, d1, by simp [Inv, next, h], by simp⟩
  · exact ⟨_, d7, by simp [Inv, next, h, h1], by simp⟩
  · exact ⟨_, d13, by simp [Inv, next, h, h1, h2], by simp⟩
  · exact ⟨_, d16, by simp [Inv, next, h, h1, h2, h3], fun _ => ⟨h1, h3, h2⟩⟩
  · exact ⟨_, d18, by simp [Inv, next, h, h1, h2, h3], by simp⟩
  · exact ⟨_, d22, by simp [Inv, next, h, h1, h2, h3], by simp⟩

/-- **The other CPUs, waiting, touch no memory.**  From `apPark`'s first byte, with any
registers, for ever: after any number `n` of instructions the next one is again one of `AP`'s, and
a WRMSR writes 6 (AP Reset Hold) to the GHCB MSR. -/
theorem apPark_holds (s0 : S) (h0 : s0.ip = 0) (n : Nat) :
    ∃ s i, run n s0 = some s ∧ at_ s = some i ∧
      (i.1 = .wrmsr → s.ecx = 0xC0010130 ∧ s.edx = 0 ∧ s.eax = 6) := by
  have key : ∀ n s, Inv s → ∃ s' i, run n s = some s' ∧ at_ s' = some i ∧
      (i.1 = .wrmsr → s'.ecx = 0xC0010130 ∧ s'.edx = 0 ∧ s'.eax = 6) := by
    intro n
    induction n with
    | zero =>
      intro s h
      obtain ⟨i, e, -, w⟩ := inv_step s h
      exact ⟨s, i, rfl, e, w⟩
    | succ n ih =>
      intro s h
      obtain ⟨i, e, h', -⟩ := inv_step s h
      obtain ⟨s', j, e1, e2, w⟩ := ih _ h'
      exact ⟨s', j, by simp only [run, e, Option.bind_some]; exact e1, e2, w⟩
  exact key n s0 (.inl h0)

/-! ## With events -/

/-- A waiting CPU with its stack, and the addresses its event deliveries have written. -/
structure W where
  s : S
  ss : Nat
  sp : Nat
  wrote : List Nat

/-- What happens next, of the host's choosing: the next instruction, or an event, with the pages that
are valid at that moment. -/
inductive Act where
  | instr
  | event (valid : Nat → Bool)

/-- Push the words of an event's frame that are left (`n` of 3): `none` once one is in a page that is not
valid, with what was written until then. -/
def push (valid : Nat → Bool) (ss : Nat) : Nat → Nat → List Nat → Bool × List Nat
  | 0, _, ws => (true, ws)
  | n + 1, sp, ws =>
    let sp' := (sp + 65536 - 2) % 65536
    let a := ss * 16 + sp'
    if valid (a / 4096) && valid ((a + 1) / 4096) then push valid ss n sp' (ws ++ [a, a + 1]) else (false, ws)

/-- Deliver an event: if the whole frame is pushed the CPU has left the loop (`none`); if not, it is
where it was, having written what `push` did before it failed. -/
def deliver (valid : Nat → Bool) (w : W) : Option W :=
  match push valid w.ss 3 w.sp w.wrote with
  | (true, _) => none
  | (false, ws) => some { w with wrote := ws }

/-- The state after the actions, or `none` if the CPU left the loop. -/
def runActs : List Act → W → Option W
  | [], w => some w
  | .instr :: l, w => (at_ w.s).bind fun i => runActs l { w with s := next w.s i }
  | .event valid :: l, w => (deliver valid w).bind (runActs l)

theorem deliver_fails (valid : Nat → Bool) (w : W) (h0 : w.ss = 0) (h1 : w.sp = 0)
    (hv : valid 0xF = false) : deliver valid w = some w := by
  obtain ⟨s, ss, sp, wr⟩ := w
  simp only at h0 h1
  subst h0; subst h1
  simp [deliver, push, hv]

/-- **The other CPUs, waiting, whatever events the host injects.**  From `apPark`'s first byte with
SS = SP = 0, after any sequence of instructions and events, if page 0xf000 was not valid at any of
the events: the CPU is in the loop, no event has written anything, and its next instruction is again
one of `AP`'s, a WRMSR being AP Reset Hold to the GHCB MSR. -/
theorem apPark_events (w0 : W) (h0 : w0.s.ip = 0) (hss : w0.ss = 0) (hsp : w0.sp = 0)
    (acts : List Act) (hv : ∀ valid, Act.event valid ∈ acts → valid 0xF = false) :
    ∃ w i, runActs acts w0 = some w ∧ w.wrote = w0.wrote ∧ at_ w.s = some i ∧
      (i.1 = .wrmsr → w.s.ecx = 0xC0010130 ∧ w.s.edx = 0 ∧ w.s.eax = 6) := by
  have key : ∀ acts : List Act, (∀ valid, Act.event valid ∈ acts → valid 0xF = false) →
      ∀ w : W, Inv w.s → w.ss = 0 → w.sp = 0 →
      ∃ w' i, runActs acts w = some w' ∧ w'.wrote = w.wrote ∧ at_ w'.s = some i ∧
        (i.1 = .wrmsr → w'.s.ecx = 0xC0010130 ∧ w'.s.edx = 0 ∧ w'.s.eax = 6) := by
    intro acts
    induction acts with
    | nil =>
      intro _ w h _ _
      obtain ⟨i, e, -, hw⟩ := inv_step w.s h
      exact ⟨w, i, rfl, rfl, e, hw⟩
    | cons a acts ih =>
      intro hv w h h1 h2
      have hv' := fun v hm => hv v (List.mem_cons_of_mem _ hm)
      cases a with
      | instr =>
        obtain ⟨i, e, h', -⟩ := inv_step w.s h
        obtain ⟨w', j, e1, e2, e3⟩ := ih hv' { w with s := next w.s i } h' h1 h2
        exact ⟨w', j, by simp only [runActs, e, Option.bind_some]; exact e1, e2, e3⟩
      | event valid =>
        have hd := deliver_fails valid w h1 h2 (hv valid List.mem_cons_self)
        obtain ⟨w', j, e1, e2, e3⟩ := ih hv' w h h1 h2
        exact ⟨w', j, by simp only [runActs, hd, Option.bind_some]; exact e1, e2, e3⟩
  exact key acts hv w0 (.inl h0) hss hsp

/-- The launch does not validate page 0xf000. -/
theorem launch_not_stack : ∀ d ∈ snpPages, ¬ (d.1 ≤ 0xF000 ∧ 0xF000 < d.1 + d.2.1) := by decide

/-- Nor does the firmware: every PVALIDATE of a run that `ValidatesOnce` (`rom_boot`'s) is of
another page. -/
theorem rom_not_stack {t : List Ev} (h : Once.ValidatesOnce t) {g z v : UInt64}
    (hm : Ev.pvalidate g z v ∈ t) : g.toNat ≠ 0xF000 := by
  have := (h.2 g z v hm).2.2.2
  intro e
  exact this (by rw [e]; exact .inr (.inr (.inl (by decide))))

end Snpfw.Proofs.ApPark
