import Snpfw.Proofs.VcHandler

/-!
# An event, on the machine: `Fwl/Inject.lean`'s rules are what `rom/handlers.S` does

`event_ok`: the CPU is at an instruction of the image (`Sees`: the 64-bit machine of `Fwl/Machine.lean` and
that of the handlers agree on the registers, the flags and the memory), and an event comes, of any vector and
with any error code.  Then the handlers' bytes do what one of the two rules of `IRuns` says:

* `stop`: the CPU runs the handlers for ever (`Gone`), the program's memory unchanged; or
* `port`: the vector is 29, the error code 0x7B, the instruction a port instruction; and the CPU comes to
  the state after that instruction, as `MExec` has it, having sent the host the one request `portReq`; or, if the host
  did not do it, is `Gone`.

`vc_whole`: the port access is not divisible: an event while it is on its way ends in `Gone`.
-/

namespace Snpfw.Fwl.Asm
open Snpfw.Fwl

/-- In the handlers for ever, whatever the host answers and injects: there is always a next instruction, it is
one of `rom/handlers.S`'s and no port instruction, and outside the handlers' stack page no memory changes. -/
def Gone (E : Env) (a : A) : Prop := ∀ a', Runs E a a' →
  Same a a' ∧ (∃ i k, fetch a'.rip = some (i, k)) ∧ V.np.sat E a'.rip ∧ ∃ n, stepA E a' = some n

theorem gone_of_held {E : Env} (ok : E.Ok) {a : A} (h : Held E false a) : Gone E a := fun a' r => by
  obtain ⟨g, s⟩ := held_runs ok h r
  obtain ⟨n, e, -, -⟩ := g.step ok
  exact ⟨s, g.code, g.np ok, n, e⟩

/-- The ROM holds the image. -/
def RomIs (E : Env) (img : List Piece) (b : Nat) : Prop :=
  ∀ k x, img[k]? = some (.byte x) → E.rom (UInt64.ofNat (b + k)) = x

/-- The two machines' states agree: RIP, the 16 registers, the two flags, the stack. -/
structure Sees (m : MX) (a : A) : Prop where
  rip : a.rip = UInt64.ofNat m.rip
  reg : ∀ r < 16, a.reg r = m.reg r
  zf : a.zf = m.zf
  cf : a.cf = m.cf
  stk : ∀ x, okCell x = false → a.cell x = m.stk x

theorem portAt_portOf {img : List Piece} {b r : Nat} {E : Env} (hr : RomIs E img b) (hb : b ≤ r)
    {mi : MInstr} {len : Nat} (hd : decode r (img.drop (r - b)) = some (mi, len)) :
    (portOf (E.rom (UInt64.ofNat r)).toUInt64 (E.rom (UInt64.ofNat r + 1)).toUInt64 = none ∧ portAt (img.drop (r - b)) = none) ∨
    (∃ i w n, portOf (E.rom (UInt64.ofNat r)).toUInt64 (E.rom (UInt64.ofNat r + 1)).toUInt64 = some (i, w, n) ∧
      portAt (img.drop (r - b)) = some (if i then .inP w else .outP w, n)) := by
  have at0 : ∀ x l, img.drop (r - b) = .byte x :: l → E.rom (UInt64.ofNat r) = x := fun x l e => by
    have : img[r - b]? = some (.byte x) := by
      have := congrArg (·[0]?) e
      simpa [List.getElem?_drop] using this
    have := hr _ _ this
    rwa [show b + (r - b) = r by omega] at this
  have at1 : ∀ p x l, img.drop (r - b) = p :: .byte x :: l → E.rom (UInt64.ofNat r + 1) = x := fun p x l e => by
    have : img[r - b + 1]? = some (.byte x) := by
      have := congrArg (·[1]?) e
      simpa [List.getElem?_drop] using this
    have := hr _ _ this
    rwa [show b + (r - b + 1) = r + 1 by omega, show UInt64.ofNat (r + 1) = UInt64.ofNat r + 1 from UInt64.ofNat_add r 1] at this
  have inj : ∀ (x : UInt8) (c : UInt64), x.toUInt64 = c ↔ x.toNat = c.toNat := fun x c => by
    rw [← UInt64.toNat_inj, UInt8.toNat_toUInt64]
  generalize img.drop (r - b) = l at hd at0 at1 ⊢
  cases l with
  | nil => rw [decode_nil] at hd; cases hd
  | cons p l =>
    cases p with
    | rel => cases hd
    | abs => cases hd
    | byte x =>
      rw [at0 x l rfl]
      have ix := inj x
      unfold portOf portAt
      by_cases h66 : x.toNat = 0x66
      · have e66 : x = 0x66 := UInt8.toNat_inj.mp h66
        subst e66
        cases l with
        | nil => simp [decode, isByte] at hd
        | cons q l =>
          cases q with
          | rel => simp [decode, isByte] at hd
          | abs => simp [decode, isByte] at hd
          | byte y =>
            rw [at1 _ y l rfl]
            have iy := inj y
            rw [ite_eq_left (show (0x66 : UInt8).toUInt64 = 0x66 by decide)]
            dsimp only [isByte]
            rw [ite_eq_left (rfl : (0x66 : UInt8) = 0x66)]
            simp only [beq_iff_eq]
            by_cases h1 : y.toNat = 0xED
            · exact .inr ⟨true, 2, 2, by rw [ite_eq_left ((iy 0xED).mpr h1)], by rw [ite_eq_left h1]; rfl⟩
            · rw [ite_eq_right (fun e => h1 ((iy 0xED).mp e)), ite_eq_right h1]
              by_cases h2 : y.toNat = 0xEF
              · exact .inr ⟨false, 2, 2, by rw [ite_eq_left ((iy 0xEF).mpr h2)], by rw [ite_eq_left h2]; rfl⟩
              · exact .inl ⟨by rw [ite_eq_right (fun e => h2 ((iy 0xEF).mp e))], by rw [ite_eq_right h2]⟩
      · have n66 : ¬ x = 0x66 := fun e => h66 (by rw [e]; rfl)
        have j : ∀ (c : UInt64) (c' : UInt8), c'.toNat = c.toNat → x.toUInt64 = c → x = c' := fun c c' h e =>
          UInt8.toNat_inj.mp (((ix c).mp e).trans h.symm)
        dsimp only
        rw [ite_eq_right (fun e => n66 (j 0x66 0x66 rfl e)), ite_eq_right n66]
        by_cases c1 : x = 0xEC
        · subst c1; exact .inr ⟨true, 1, 1, rfl, rfl⟩
        rw [ite_eq_right (fun e => c1 (j 0xEC 0xEC rfl e)), ite_eq_right c1]
        by_cases c2 : x = 0xEE
        · subst c2; exact .inr ⟨false, 1, 1, rfl, rfl⟩
        rw [ite_eq_right (fun e => c2 (j 0xEE 0xEE rfl e)), ite_eq_right c2]
        by_cases c3 : x = 0xED
        · subst c3; exact .inr ⟨true, 4, 1, rfl, rfl⟩
        rw [ite_eq_right (fun e => c3 (j 0xED 0xED rfl e)), ite_eq_right c3]
        by_cases c4 : x = 0xEF
        · subst c4; exact .inr ⟨false, 4, 1, rfl, rfl⟩
        rw [ite_eq_right (fun e => c4 (j 0xEF 0xEF rfl e)), ite_eq_right c4]
        exact .inl ⟨rfl, rfl⟩

/-- From the first instruction after the delivery `a1` to `a2`, and then for ever in the handlers. -/
def GoesAway (E : Env) (a a1 : A) : Prop := ∃ a2, Steps E a1 a2 ∧ Same a a2 ∧ Gone E a2

/-- **An event is one of `IRuns`' two rules.** -/
theorem event_ok {E : Env} (ok : E.Ok) {img : List Piece} {b : Nat} (hr : RomIs E img b)
    {m : MX} {a : A} (s : Sees m a) (hpt : (a.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0)
    (hb : b ≤ m.rip) (h0 : 0xFFFF0000 ≤ m.rip) (h1 : m.rip < 0xFFFFFFFF)
    (hd : ∃ mi len, decode m.rip (img.drop (m.rip - b)) = some (mi, len)) {v : Nat} (hv : v < 32) (err : Option UInt64) :
    ∃ a1, deliver E a v err = some a1 ∧
      (GoesAway E a a1 ∨
       (v = 29 ∧ err = some 0x7B ∧ ∃ i w len a2,
          portAt (img.drop (m.rip - b)) = some (if i then .inP w else .outP w, len) ∧ Steps E a1 a2 ∧ Same a a2 ∧
          a2.log = a.log ++ portReq i w (m.reg 2) (m.reg 0) ∧
          -- with the host's answer the one the model's stream has next
          (m.st.host m.st.nexit = E.any (a.n + 5) →
            ∃ m', MExec img b (m.rip + len) (if i then .inP w else .outP w) m m' ∧ Sees m' a2))) := by
  have e0 : inRom a.rip := by
    rw [s.rip]; unfold inRom
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
  have e1 : inRom (a.rip + 1) := by
    rw [s.rip]; unfold inRom
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
  by_cases h29 : v = 29
  · subst h29
    cases err with
    | none =>
      -- no error code: the handler takes the address for one
      obtain ⟨a1, e, sm, c⟩ := deliver_cov (E := E) hpt 29 none .hi e0.1 false
      exact ⟨a1, e, .inl ⟨a1, .refl a1, sm, gone_of_held ok
        (held_frame (e := false) (gate_ist 29 (by decide)) (frame_hi _) (avc_mem (.inr (.inl rfl))) rfl c)⟩⟩
    | some x =>
      obtain ⟨mi, len, hd⟩ := hd
      have hp := portAt_portOf hr hb hd
      rw [← s.rip] at hp
      have bad : x ≠ 0x7B ∨ portOf (E.rom a.rip).toUInt64 (E.rom (a.rip + 1)).toUInt64 = none →
          ∃ a1, deliver E a 29 (some x) = some a1 ∧ GoesAway E a a1 := fun h => by
        obtain ⟨a1, a2, e, st, sm, g⟩ := vc_else hpt e0 e1 h
        exact ⟨a1, e, a2, st, sm, gone_of_held ok g⟩
      by_cases hx : x = 0x7B
      · rcases hp with ⟨hn, -⟩ | ⟨i, w, n, hp, hq⟩
        · obtain ⟨a1, e, g⟩ := bad (.inr hn); exact ⟨a1, e, .inl g⟩
        · subst hx
          obtain ⟨a1, a2, e, st, sm, hl, g⟩ := vc_port hpt e0 e1 hp
          refine ⟨a1, e, ?_⟩
          rcases g with ⟨-, g⟩ | ⟨-, g⟩
          · refine .inr ⟨rfl, rfl, i, w, n, a2, hq, st, sm, by rw [hl, s.reg 2 (by decide), s.reg 0 (by decide)], fun hh => ?_⟩
            have hrip : a2.rip = UInt64.ofNat (m.rip + n) := by rw [g.rip, s.rip, ← UInt64.ofNat_add]
            have stk : ∀ x, okCell x = false → a2.cell x = m.stk x := fun x hx => (sm x hx).trans (s.stk x hx)
            cases i
            · exact ⟨_, .outP, hrip, fun r hr => by
                by_cases h : r = 0
                · subst h; rw [g.rax]; exact s.reg 0 hr
                · rw [g.reg r hr h]; exact s.reg r hr, g.zf.trans s.zf, g.cf.trans s.cf, stk⟩
            · exact ⟨_, .inP, hrip, fun r hr => by
                show _ = updN _ _ _ r
                unfold updN
                by_cases h : r = 0
                · subst h; rw [g.rax, s.reg 0 hr, hh]; rfl
                · rw [g.reg r hr h, ite_eq_right h]; exact s.reg r hr, g.zf.trans s.zf, g.cf.trans s.cf, stk⟩
          · exact .inl ⟨a2, st, sm, gone_of_held ok g⟩
      · obtain ⟨a1, e, g⟩ := bad (.inl hx); exact ⟨a1, e, .inl g⟩
  · obtain ⟨a1, e, sm, g⟩ := held_exc (E := E) hpt hv h29 err
    exact ⟨a1, e, .inl ⟨a1, .refl a1, sm, gone_of_held ok g⟩⟩

/-- Events while a port access is on its way, up to its IRET: none, or the CPU is gone. -/
theorem vc_whole {E : Env} (ok : E.Ok) {a a1 : A} {x : UInt64} (hpt : (a.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0)
    (h : deliver E a 29 (some x) = some a1) {a' : A} (r : Runs E a1 a') :
    Steps E a1 a' ∨ (Same a1 a' ∧ Gone E a') ∨
    ∃ p q k, Steps E a1 p ∧ fetch p.rip = some (.iretq, k) ∧ stepA E p = some q ∧ Runs E q a' := by
  obtain ⟨a2, e, -, g⟩ := held_prog (E := E) hpt x
  obtain rfl := Option.some.inj (h.symm.trans e)
  have key : (Steps E a1 a' ∧ Same a1 a' ∧ Held E true a') ∨ (Same a1 a' ∧ Held E false a') ∨
      ∃ p q k, Steps E a1 p ∧ fetch p.rip = some (.iretq, k) ∧ stepA E p = some q ∧ Runs E q a' := by
    induction r with
    | refl => exact .inl ⟨.refl _, .refl _, g⟩
    | @step m' m'' _ hs ih =>
      rcases ih with ⟨st, sm, g'⟩ | ⟨sm, g'⟩ | ⟨p, q, k, h1, h2, h3, h4⟩
      · obtain ⟨n, en, s2, c⟩ := g'.step ok
        obtain rfl := Option.some.inj (hs.symm.trans en)
        rcases c with c | ⟨-, k, hk⟩
        · exact .inl ⟨st.trans (.step hs (.refl _)), sm.trans s2, c⟩
        · exact .inr (.inr ⟨m', m'', k, st, hk, hs, .refl _⟩)
      · obtain ⟨n, en, s2, c⟩ := g'.step ok
        obtain rfl := Option.some.inj (hs.symm.trans en)
        rcases c with c | ⟨c, -⟩
        · exact .inr (.inl ⟨sm.trans s2, c⟩)
        · cases c
      · exact .inr (.inr ⟨p, q, k, h1, h2, h3, .step h4 hs⟩)
    | @event m' m'' v err hv _ hs ih =>
      have ev : ∀ {r}, Same a1 m' → Held E r m' → Same a1 m'' ∧ Held E false m'' := fun sm g' => by
        obtain ⟨n, en, s2, c⟩ := g'.event ok hv err
        obtain rfl := Option.some.inj (hs.symm.trans en)
        exact ⟨sm.trans s2, c⟩
      rcases ih with ⟨-, sm, g'⟩ | ⟨sm, g'⟩ | ⟨p, q, k, h1, h2, h3, h4⟩
      · exact .inr (.inl (ev sm g'))
      · exact .inr (.inl (ev sm g'))
      · exact .inr (.inr ⟨p, q, k, h1, h2, h3, .event v err hv h4 hs⟩)
  rcases key with ⟨h, -, -⟩ | ⟨s, h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨s, gone_of_held ok h⟩)
  · exact .inr (.inr h)

end Snpfw.Fwl.Asm
