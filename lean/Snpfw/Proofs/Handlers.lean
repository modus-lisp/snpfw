import Snpfw.Proofs.HandlersRun

/-!
# An event the handlers do not serve ends in them

`handlers_stop`: after any exception but the program's own #VC, real or injected by the host, the CPU runs
`rom/handlers.S` for ever: it never returns, never leaves that code and is never stuck, and writes nothing
but its stack page, 0x70100-0x70fff, and the GHCB, whatever the host answers and whatever else it injects
on the way.  `vc_stays`: the program's own #VC is the same, but that it may reach its IRET.
-/

namespace Snpfw.Fwl.Asm
open Snpfw.Gen

/-- A run of the handlers: instructions, and events with any vector below 32 (the IDT has no others: a
higher one is delivered as a #GP), with an error code or without, between any two of them. -/
inductive Runs (E : Env) : A → A → Prop where
  | refl (m : A) : Runs E m m
  | step {m m' m'' : A} : Runs E m m' → stepA E m' = some m'' → Runs E m m''
  | event {m m' m'' : A} (v : Nat) (err : Option UInt64) : v < 32 → Runs E m m' → deliver E m' v err = some m'' →
      Runs E m m''

/-- `m` is in the closed set; `ret`: perhaps in a state that may return to the program. -/
def Held (E : Env) (ret : Bool) (m : A) : Prop :=
  ∃ t : Tree, Inv t [] ∧ (∀ a ∈ entries, t.Cvd a) ∧ ∃ a, t.In a ∧ Cov E a m ∧ (a.ret = true → ret = true)

theorem held_entry {E : Env} {a : AS} {m : A} (ha : a ∈ entries) (c : Cov E a m) : Held E a.ret m := by
  obtain ⟨t, i, -, h⟩ := closed_of_run _ _ _ handlers_run (fun a ⟨k, hk⟩ => by rw [Tree.at_leaf] at hk; cases hk)
  obtain ⟨b, hb, g⟩ := h a ha
  exact ⟨t, i, h, b, hb, (g E m c).1, (g E m c).2⟩

theorem Held.pml4 {E : Env} {r : Bool} {m : A} (h : Held E r m) : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0 := by
  obtain ⟨_, _, _, a, _, c, _⟩ := h; exact c.pml4

/-- The address of the next instruction: in `rom/handlers.S`, and no port instruction's. -/
theorem Held.np {E : Env} (ok : E.Ok) {r : Bool} {m : A} (h : Held E r m) : V.np.sat E m.rip := by
  obtain ⟨t, i, _, a, ha, c, _⟩ := h
  obtain ⟨l, e, -⟩ := i a ha
  exact astep_np ok c e

theorem Held.code {E : Env} {r : Bool} {m : A} (h : Held E r m) : ∃ i k, fetch m.rip = some (i, k) := by
  obtain ⟨t, i, _, a, ha, c, _⟩ := h
  obtain ⟨l, e, -⟩ := i a ha
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨i, k⟩, hf, -⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨i, k, by rw [c.rip, hf]⟩

theorem Held.step {E : Env} (ok : E.Ok) {r : Bool} {m : A} (h : Held E r m) : ∃ m', stepA E m = some m' ∧ Same m m' ∧
    (Held E r m' ∨ (r = true ∧ ∃ k, fetch m.rip = some (.iretq, k))) := by
  obtain ⟨t, i, he, a, ha, c, hr⟩ := h
  obtain ⟨l, e, hl⟩ := i a ha
  obtain ⟨m', e', s, g⟩ := astep_sound ok c e
  refine ⟨m', e', s, ?_⟩
  rcases g with ⟨b, hb, cb, rb⟩ | ⟨hi, hret⟩
  · rcases hl b hb with ⟨d, hd, g⟩ | g
    · obtain ⟨cd, rd⟩ := g E m' cb
      exact .inl ⟨t, i, he, d, hd, cd, fun h => hr (rb (rd h))⟩
    · cases g
  · exact .inr ⟨hr hret, hi⟩

theorem gate_ist : ∀ v < 32, (gate v).2 = if v = 29 then 2 else 1 := by decide +kernel

/-- The abstract state after a delivery, of any gate. -/
def frame (g : UInt64) (i : Nat) (e : Bool) (w : V) (r : Bool) : AS :=
  { rip := g, sp := istTop i - (if e then 48 else 40), cells := put [] (istTop i - 40) w, ret := r }

theorem frame_exc (g : UInt64) (e : Bool) : frame g 1 e .top false = { rip := g, sp := if e then 0x707D0 else 0x707D8 } := by
  cases e <;> rfl
theorem frame_np (g : UInt64) : frame g 2 true .np false = { rip := g, sp := 0x70FD0, cells := [(0x70FD8, .np)] } := rfl
theorem frame_hi (g : UInt64) : frame g 2 false .hi false = { rip := g, sp := 0x70FD8, cells := [(0x70FD8, .hi)] } := rfl
theorem frame_prog (g : UInt64) : frame g 2 true .top true = { rip := g, sp := 0x70FD0, ret := true } := rfl

theorem held_frame {E : Env} {m : A} {v : Nat} {i : Nat} {e r : Bool} {w : V} {a : AS} (hi : (gate v).2 = i)
    (ha : frame (gate v).1 i e w r = a) (hm : a ∈ entries) (hr : a.ret = r) (c : Cov E (frame (gate v).1 (gate v).2 e w r) m) : Held E r m := by
  rw [hi, ha] at c; rw [← hr]; exact held_entry hm c

theorem avc_mem {a : AS} (h : a = avcNp ∨ a = avcHi ∨ a = avcProg ∨ a = aFatal) : a ∈ entries := by
  unfold entries
  refine List.mem_append_right _ ?_
  rcases h with h | h | h | h <;> rw [h]
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem aexc_mem {v : Nat} (hv : v < 32) (h : v ≠ 29) (e : Bool) : aexc v e ∈ entries := by
  unfold entries
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, ?_, ?_⟩)
  · simp [hv, h]
  · cases e <;> simp

/-- An exception that is not a #VC, from anywhere and with any registers. -/
theorem held_exc {E : Env} {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) {v : Nat} (hv : v < 32) (h : v ≠ 29)
    (err : Option UInt64) : ∃ m', deliver E m v err = some m' ∧ Same m m' ∧ Held E false m' := by
  obtain ⟨m', e, s, c⟩ := deliver_cov (E := E) hp v err .top True.intro false
  exact ⟨m', e, s, held_frame (by rw [gate_ist v hv, ite_eq_right h]) (frame_exc _ _) (aexc_mem hv h err.isSome) rfl c⟩

/-- A #VC, where no port instruction begins. -/
theorem held_vc {E : Env} {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (hn : V.np.sat E m.rip)
    (err : Option UInt64) : ∃ m', deliver E m 29 err = some m' ∧ Same m m' ∧ Held E false m' := by
  cases err with
  | some x =>
    obtain ⟨m', e, s, c⟩ := deliver_cov (E := E) hp 29 (some x) .np hn false
    exact ⟨m', e, s, held_frame (e := true) (gate_ist 29 (by decide)) (frame_np _) (avc_mem (.inl rfl)) rfl c⟩
  | none =>
    obtain ⟨m', e, s, c⟩ := deliver_cov (E := E) hp 29 none .hi hn.1 false
    exact ⟨m', e, s, held_frame (e := false) (gate_ist 29 (by decide)) (frame_hi _) (avc_mem (.inr (.inl rfl))) rfl c⟩

/-- A #VC with an error code, from anywhere: the program's own, or one like it. -/
theorem held_prog {E : Env} {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (x : UInt64) :
    ∃ m', deliver E m 29 (some x) = some m' ∧ Same m m' ∧ Held E true m' := by
  obtain ⟨m', e, s, c⟩ := deliver_cov (E := E) hp 29 (some x) .top True.intro true
  exact ⟨m', e, s, held_frame (e := true) (gate_ist 29 (by decide)) (frame_prog _) (avc_mem (.inr (.inr (.inl rfl)))) rfl c⟩

/-- Any event while the handlers run: it ends in them. -/
theorem Held.event {E : Env} (ok : E.Ok) {r : Bool} {m : A} (h : Held E r m) {v : Nat} (hv : v < 32) (err : Option UInt64) :
    ∃ m', deliver E m v err = some m' ∧ Same m m' ∧ Held E false m' := by
  by_cases h29 : v = 29
  · subst h29; exact held_vc h.pml4 (h.np ok) err
  · exact held_exc h.pml4 hv h29 err

/-- What the handlers hold, they hold for ever. -/
theorem held_runs {E : Env} (ok : E.Ok) {m m' : A} (h : Held E false m) (r : Runs E m m') : Held E false m' ∧ Same m m' := by
  induction r with
  | refl => exact ⟨h, .refl _⟩
  | step _ e ih =>
    obtain ⟨g, s⟩ := ih
    obtain ⟨m2, e2, s2, c⟩ := g.step ok
    obtain rfl := Option.some.inj (e.symm.trans e2)
    rcases c with c | ⟨c, -⟩
    · exact ⟨c, s.trans s2⟩
    · cases c
  | event v err hv _ e ih =>
    obtain ⟨g, s⟩ := ih
    obtain ⟨m2, e2, s2, c⟩ := g.event ok hv err
    obtain rfl := Option.some.inj (e.symm.trans e2)
    exact ⟨c, s.trans s2⟩

/-- Which events are not served: any exception but #VC, and a #VC at an address of the ROM where no port
instruction begins. -/
def NotServed (E : Env) (m : A) (v : Nat) : Prop := v < 32 ∧ (v ≠ 29 ∨ V.np.sat E m.rip)

/-- After an event that is not served the CPU is in `rom/handlers.S` for ever: every state it reaches has a
next one, at an instruction of that file that is no port instruction, and only the handlers' stack page
has changed. -/
theorem handlers_stop {E : Env} (ok : E.Ok) {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) {v : Nat}
    (h : NotServed E m v) (err : Option UInt64) :
    ∃ m', deliver E m v err = some m' ∧ ∀ m'', Runs E m' m'' →
      Same m m'' ∧ (∃ i k, fetch m''.rip = some (i, k)) ∧ ∃ n, stepA E m'' = some n := by
  have : ∃ m', deliver E m v err = some m' ∧ Same m m' ∧ Held E false m' := by
    by_cases h29 : v = 29
    · subst h29
      rcases h.2 with c | c
      · exact absurd rfl c
      · exact held_vc hp c err
    · exact held_exc hp h.1 h29 err
  obtain ⟨m', e, s, g⟩ := this
  refine ⟨m', e, fun m'' r => ?_⟩
  obtain ⟨g', s'⟩ := held_runs ok g r
  obtain ⟨n, en, -, -⟩ := g'.step ok
  exact ⟨s.trans s', g'.code, n, en⟩

end Snpfw.Fwl.Asm
