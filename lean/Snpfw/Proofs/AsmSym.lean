import Snpfw.Fwl.AsmSym
import Snpfw.Proofs.AsmAbs

/-! # The symbolic run is the machine's (`srun_sound`) -/

namespace Snpfw.Fwl.Asm
open Snpfw.Gen

/-- What the variables stand for. -/
structure Val where
  E : Env
  /-- the variables below 32 -/
  ρ : Nat → UInt64
  /-- what stack offsets count from -/
  base : UInt64
  /-- the first of `Env.any`'s values, and the log before -/
  n0 : Nat
  l0 : List Ex

def T.ev (ν : Val) : T → UInt64
  | .c x => x
  | .v i => if i < 32 then ν.ρ i else ν.E.any (ν.n0 + (i - 32))
  | .sp o => ν.base + o
  | .bin o a b => o.f (a.ev ν) (b.ev ν)

def B.ev (ν : Val) : B → Bool
  | .k b => b
  | .eq a v => a.ev ν == v
  | .lt a b => decide (a.ev ν < b.ev ν)
  | .bit a n => (a.ev ν >>> n) &&& 1 == 1
  | .not b => !b.ev ν
  | .or a b => a.ev ν || b.ev ν

def TEx.ev (ν : Val) : TEx → Ex
  | .ghcb a v => .ghcb a (v.ev ν)
  | .wrmsr m v => .wrmsr (m.ev ν) (v.ev ν)
  | .vmgexit => .vmgexit
  | .pvalidate p s v => .pvalidate (p.ev ν) (s.ev ν) (v.ev ν)
  | .fill a n v => .fill a n (v.ev ν)
  | .lgdt a => .lgdt (a.ev ν)
  | .lidt a => .lidt (a.ev ν)
  | .ltr r => .ltr (r.ev ν)
  | .invlpg a => .invlpg (a.ev ν)

/-- The context tells the truth. -/
structure Ctx.Ok (C : Ctx) (ν : Val) : Prop where
  stk : ∀ o, C.okOff o = true → (ν.base + o) % 8 = 0 ∧ ¬ inRom (ν.base + o) ∧ ¬ inGhcb (ν.base + o) ∧ ν.base + o ≠ 0x1000
  rom : ∀ p ∈ C.rom, inRom (p.1.ev ν) ∧ (ν.E.rom (p.1.ev ν)).toUInt64 = p.2.ev ν
  status : ν.ρ 17 = ν.E.status
  base0 : C.base0 = true → ν.base = 0

/-- The symbolic state is this machine state. -/
structure Rep (ν : Val) (s : S) (m : A) : Prop where
  rip : m.rip = s.rip.ev ν
  len : s.reg.length = 16
  reg : ∀ r < 16, m.reg r = (s.get r).ev ν
  zf : m.zf = s.zf.ev ν
  cf : m.cf = s.cf.ev ν
  cells : ∀ o t, find s.cells o = some t → m.cell (ν.base + o) = t.ev ν
  pml4 : m.cell 0x1000 = ν.ρ 18
  log : m.log = ν.l0 ++ s.log.map (·.ev ν)
  n : m.n = ν.n0 + s.n
  conds : ∀ p ∈ s.conds, p.1.ev ν = p.2

/-- Only the stack has changed. -/
def SameC (C : Ctx) (ν : Val) (m m' : A) : Prop := ∀ x, (∀ o, C.okOff o = true → x ≠ ν.base + o) → m'.cell x = m.cell x
theorem SameC.refl {C : Ctx} {ν : Val} (m : A) : SameC C ν m m := fun _ _ => rfl
theorem SameC.trans {C : Ctx} {ν : Val} {a b c : A} (h : SameC C ν a b) (h' : SameC C ν b c) : SameC C ν a c :=
  fun x hx => (h' x hx).trans (h x hx)

variable {ν : Val}

theorem op2_ev (o : Bop) (a b : T) : (op2 o a b).ev ν = o.f (a.ev ν) (b.ev ν) := by
  unfold op2
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [T.ev, Bop.f]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [Bop.f]
  split
  · rfl
  · split
    · rename_i h; subst h; simp only [T.ev, Bop.f, UInt64.add_assoc]
    · rfl
  · split
    · rename_i h; subst h; simp only [T.ev, Bop.f, UInt64.and_assoc]
    · rfl
  · split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [T.ev, Bop.f]
    · rfl
  · rfl

theorem lowT_ev (w : Bool) (t : T) : (lowT w t).ev ν = lowW w (t.ev ν) := by
  unfold lowT lowW; split
  · rfl
  · rw [op2_ev]; rfl

theorem mkEq_ev (a : T) (v : UInt64) : (mkEq a v).ev ν = (a.ev ν == v) := by unfold mkEq; split <;> rfl
theorem mkLt_ev (a b : T) : (mkLt a b).ev ν = decide (a.ev ν < b.ev ν) := by unfold mkLt; split <;> rfl
theorem mkBit_ev (a : T) (n : UInt64) : (mkBit a n).ev ν = ((a.ev ν >>> n) &&& 1 == 1) := by unfold mkBit; split <;> rfl
theorem mkNot_ev (b : B) : (mkNot b).ev ν = !b.ev ν := by unfold mkNot; split <;> rfl

theorem any_ev (k : Nat) : (vAny k).ev ν = ν.E.any (ν.n0 + k) := by
  have : ¬ (32 + k < 32) := by omega
  simp only [vAny, T.ev, this, ↓reduceIte, Nat.add_sub_cancel_left]

theorem Rep.go {s : S} {m : A} (h : Rep ν s m) {ip : UInt64} (hi : m.rip = ip) (k : Nat) : Rep ν (s.go ip k) (m.next k) :=
  { h with rip := by simp only [A.next, S.go, T.ev, hi] }

theorem Rep.set {s : S} {m : A} (h : Rep ν s m) (r : Nat) {t : T} {y : UInt64} (e : y = t.ev ν) :
    Rep ν (s.set r t) (m.set r y) := by
  refine { h with len := by simp [S.set, h.len], reg := fun q hq => ?_ }
  simp only [A.set, S.get, S.set, List.getD_eq_getElem?_getD, List.getElem?_set, h.len]
  by_cases hr : q = r
  · subst hr; simp [hq, e]
  · have hr' : ¬ r = q := fun e => hr e.symm
    simp only [hr, hr', ↓reduceIte]
    have := h.reg q hq
    simpa only [S.get, List.getD_eq_getElem?_getD] using this

theorem Rep.jump {s : S} {m : A} (h : Rep ν s m) {t : T} {y : UInt64} (e : y = t.ev ν) :
    Rep ν (s.jump t) { m with rip := y } := { h with rip := e }

theorem Rep.flags {s : S} {m : A} (h : Rep ν s m) {z c : B} {z' c' : Bool} (hz : z' = z.ev ν) (hc : c' = c.ev ν) :
    Rep ν { s with zf := z, cf := c } { m with zf := z', cf := c' } := { h with zf := hz, cf := hc }

theorem Rep.more {s : S} {m : A} (h : Rep ν s m) (k : Nat) : Rep ν { s with n := s.n + k } { m with n := m.n + k } :=
  { h with n := by simp only [h.n, Nat.add_assoc] }

theorem Rep.say {s : S} {m : A} (h : Rep ν s m) {e : TEx} {x : Ex} (he : x = e.ev ν) : Rep ν (s.say e) (m.say x) :=
  { h with log := by simp only [S.say, A.say, h.log, List.map_append, List.map_cons, List.map_nil, he, List.append_assoc] }

theorem Rep.ea {s : S} {m : A} (h : Rep ν s m) {a : Ea} (ha : a.regOk = true) : a.addr m = (s.ea a).ev ν := by
  cases a with
  | base r d => simp only [Ea.addr, S.ea, op2_ev, h.reg r (by simpa [Ea.regOk] using ha)]; rfl
  | abs => rfl
  | rip => rfl

theorem srd_sound {C : Ctx} (ok : C.Ok ν) {s s' : S} {m : A} (h : Rep ν s m) {a v : T} (hv : srd C s a = some (v, s')) :
    ∃ y m', rd ν.E m (a.ev ν) = some (y, m') ∧ y = v.ev ν ∧ Rep ν s' m' ∧ m'.cell = m.cell ∧ m'.reg = m.reg ∧ m'.rip = m.rip ∧ s'.reg = s.reg := by
  unfold srd at hv
  split at hv
  · split at hv
    · rename_i o ho
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp hv
      cases e
      obtain ⟨k1, k2, k3, -⟩ := ok.stk o ho
      refine ⟨_, m, ?_, h.cells o _ ht, h, rfl, rfl, rfl, rfl⟩
      unfold rd; rw [ite_eq_right (show ¬ ((T.sp o).ev ν % 8 ≠ 0 ∨ inRom ((T.sp o).ev ν)) from fun h => h.elim (fun h => h k1) k2),
        ite_eq_right (show ¬ inGhcb ((T.sp o).ev ν) from k3)]; rfl
    · cases hv
  · split at hv
    · rename_i x ho; cases hv
      obtain ⟨c1, c2⟩ := okGhcb_class ho
      refine ⟨ν.E.any m.n, _, ?_, ?_, h.more 1, rfl, rfl, rfl, rfl⟩
      · unfold rd; rw [ite_eq_right (show ¬ ((T.c x).ev ν % 8 ≠ 0 ∨ inRom ((T.c x).ev ν)) from c1),
          ite_eq_left (show inGhcb ((T.c x).ev ν) from c2)]
      · rw [any_ev, h.n]
    · split at hv
      · rename_i x _ hx; subst hx; cases hv
        refine ⟨_, m, ?_, h.pml4, h, rfl, rfl, rfl, rfl⟩
        unfold rd; rw [ite_eq_right (show ¬ ((T.c 0x1000).ev ν % 8 ≠ 0 ∨ inRom ((T.c 0x1000).ev ν)) from (by decide : ¬ ((0x1000 : UInt64) % 8 ≠ 0 ∨ inRom 0x1000))), ite_eq_right (show ¬ inGhcb ((T.c 0x1000).ev ν) from (by decide : ¬ inGhcb 0x1000))]; rfl
      · split at hv
        · rename_i x _ _ ho
          rw [Bool.and_eq_true] at ho
          obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp hv
          cases e
          obtain ⟨k1, k2, k3, -⟩ := ok.stk x ho.2
          have hc := h.cells x _ ht
          rw [ok.base0 ho.1, UInt64.zero_add] at k1 k2 k3 hc
          refine ⟨_, m, ?_, hc, h, rfl, rfl, rfl, rfl⟩
          unfold rd; rw [ite_eq_right (show ¬ ((T.c x).ev ν % 8 ≠ 0 ∨ inRom ((T.c x).ev ν)) from fun h => h.elim (fun h => h k1) k2),
            ite_eq_right (show ¬ inGhcb ((T.c x).ev ν) from k3)]; rfl
        · cases hv
  · cases hv

theorem add_left_inj' {a b c : UInt64} (h : a + b = a + c) : b = c := by
  have := congrArg (fun x => x - a) h
  simpa [UInt64.add_comm a, UInt64.add_sub_cancel] using this

/-- One of the cells the run may use, set. -/
theorem Rep.setCell {C : Ctx} (ok : C.Ok ν) {s : S} {m : A} (h : Rep ν s m) {o : UInt64} (ho : C.okOff o = true) {v : T} {y : UInt64}
    (hy : y = v.ev ν) : Rep ν { s with cells := (o, v) :: s.cells } { m with cell := fun x => if x = ν.base + o then y else m.cell x } ∧
      SameC C ν m { m with cell := fun x => if x = ν.base + o then y else m.cell x } := by
  obtain ⟨-, -, -, k4⟩ := ok.stk o ho
  constructor
  · refine { h with cells := fun q t ht => ?_, pml4 := ?_ }
    · simp only [find] at ht
      split at ht
      · rename_i e; subst e; cases ht; simp only [↓reduceIte]; exact hy
      · rename_i e
        have : ¬ ν.base + q = ν.base + o := fun x => e (add_left_inj' x)
        simp only [this, ↓reduceIte]; exact h.cells q t ht
    · have : ¬ (0x1000 = ν.base + o) := fun x => k4 x.symm
      simp only [this, ↓reduceIte]; exact h.pml4
  · intro x hx
    have := hx o ho
    simp only [this, ↓reduceIte]

theorem swr_sound {C : Ctx} (ok : C.Ok ν) {s s' : S} {m : A} (h : Rep ν s m) {a v : T} {y : UInt64} (hy : y = v.ev ν)
    (hv : swr C s a v = some s') :
    ∃ m', wr m (a.ev ν) y = some m' ∧ Rep ν s' m' ∧ SameC C ν m m' ∧ m'.reg = m.reg ∧ m'.rip = m.rip ∧ s'.reg = s.reg := by
  unfold swr at hv
  split at hv
  · split at hv
    · rename_i o ho; cases hv
      obtain ⟨k1, k2, k3, -⟩ := ok.stk o ho
      obtain ⟨g, sm⟩ := h.setCell ok ho hy
      refine ⟨_, ?_, g, sm, rfl, rfl, rfl⟩
      unfold wr; rw [ite_eq_right (show ¬ ((T.sp o).ev ν % 8 ≠ 0 ∨ inRom ((T.sp o).ev ν)) from fun h => h.elim (fun h => h k1) k2),
        ite_eq_right (show ¬ inGhcb ((T.sp o).ev ν) from k3)]; rfl
    · cases hv
  · split at hv
    · rename_i x ho; cases hv
      obtain ⟨c1, c2⟩ := okGhcb_class ho
      refine ⟨_, ?_, h.say (e := .ghcb x v) (x := .ghcb x y) (by rw [hy]; rfl), .refl _, rfl, rfl, rfl⟩
      unfold wr; rw [ite_eq_right (show ¬ ((T.c x).ev ν % 8 ≠ 0 ∨ inRom ((T.c x).ev ν)) from c1),
        ite_eq_left (show inGhcb ((T.c x).ev ν) from c2)]; rfl
    · split at hv
      · rename_i x _ ho; cases hv
        rw [Bool.and_eq_true] at ho
        obtain ⟨k1, k2, k3, -⟩ := ok.stk x ho.2
        obtain ⟨g, sm⟩ := h.setCell ok ho.2 hy
        have e0 := ok.base0 ho.1
        have ex : ν.base + x = x := by rw [e0, UInt64.zero_add]
        rw [ex] at k1 k2 k3
        refine ⟨_, ?_, g, sm, rfl, rfl, rfl⟩
        unfold wr; rw [ite_eq_right (show ¬ ((T.c x).ev ν % 8 ≠ 0 ∨ inRom ((T.c x).ev ν)) from fun h => h.elim (fun h => h k1) k2),
          ite_eq_right (show ¬ inGhcb ((T.c x).ev ν) from k3), ex]; rfl
      · cases hv
  · cases hv

/-- The cells below `n` quadwords from `a`, and only they, set to `y`. -/
theorem sfill_sound {C : Ctx} (ok : C.Ok ν) (h0 : C.base0 = true) {v : T} {y : UInt64} (hy : y = v.ev ν) :
    ∀ (n : Nat) (a : UInt64) (s s' : S) (m : A), a.toNat + 8 * n < 2 ^ 64 → a % 8 = 0 → Rep ν s m → sfill C v n a s = some s' →
      Rep ν s' { m with cell := fun x => if x % 8 = 0 ∧ a ≤ x ∧ x.toNat < a.toNat + 8 * n then y else m.cell x } ∧
      SameC C ν m { m with cell := fun x => if x % 8 = 0 ∧ a ≤ x ∧ x.toNat < a.toNat + 8 * n then y else m.cell x } := by
  intro n
  induction n with
  | zero =>
    intro a s s' m _ _ h hs
    obtain rfl := Option.some.inj hs
    have e : (fun x => if x % 8 = 0 ∧ a ≤ x ∧ x.toNat < a.toNat + 8 * 0 then y else m.cell x) = m.cell := by
      funext x
      rw [ite_eq_right]
      rintro ⟨-, h1, h2⟩; rw [UInt64.le_iff_toNat_le] at h1; omega
    rw [e]; exact ⟨h, .refl _⟩
  | succ n ih =>
    intro a s s' m hlt ha h hs
    unfold sfill at hs
    split at hs
    · rename_i ho
      obtain ⟨g, sm⟩ := h.setCell ok ho hy
      rw [ok.base0 h0, UInt64.zero_add] at g sm
      have a8 : (a + 8).toNat = a.toNat + 8 := by
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have ha' : (a + 8) % 8 = 0 := by
        rw [← UInt64.toNat_inj] at ha ⊢
        rw [UInt64.toNat_mod, a8]; rw [UInt64.toNat_mod] at ha
        simp only [UInt64.reduceToNat] at ha ⊢; omega
      obtain ⟨g', sm'⟩ := ih (a + 8) _ s' _ (by omega) ha' g hs
      have e : (fun x => if x % 8 = 0 ∧ a + 8 ≤ x ∧ x.toNat < (a + 8).toNat + 8 * n then y else if x = a then y else m.cell x) =
          (fun x => if x % 8 = 0 ∧ a ≤ x ∧ x.toNat < a.toNat + 8 * (n + 1) then y else m.cell x) := by
        funext x
        simp only [UInt64.le_iff_toNat_le, a8]
        by_cases hx : x = a
        · subst hx
          rw [ite_eq_right (show ¬ (x % 8 = 0 ∧ x.toNat + 8 ≤ x.toNat ∧ _) from by omega), ite_eq_left rfl,
            ite_eq_left ⟨ha, Nat.le_refl _, by omega⟩]
        · rw [ite_eq_right hx]
          have hx' : x.toNat ≠ a.toNat := fun e => hx (UInt64.toNat_inj.mp e)
          have : (x % 8 = 0 ∧ a.toNat + 8 ≤ x.toNat ∧ x.toNat < a.toNat + 8 + 8 * n) ↔
              (x % 8 = 0 ∧ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 * (n + 1)) := by
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h1, ?_, by omega⟩
              rw [← UInt64.toNat_inj, UInt64.toNat_mod] at h1 ha
              simp only [UInt64.reduceToNat] at h1 ha; omega
          simp only [this]
      simp only [e] at g' sm'
      exact ⟨g', sm.trans sm'⟩
    · cases hs

theorem spush_sound {C : Ctx} (ok : C.Ok ν) {s s' : S} {m : A} (h : Rep ν s m) {v : T} {y : UInt64} (hy : y = v.ev ν)
    (hv : spush C s v = some s') : ∃ m', push m y = some m' ∧ Rep ν s' m' ∧ SameC C ν m m' ∧ m'.rip = m.rip := by
  unfold spush at hv
  split at hv
  · rename_i o e
    have h4 : m.reg 4 - 8 = (T.sp (o - 8)).ev ν := by
      rw [h.reg 4 (by decide), e]; simp only [T.ev, UInt64.sub_eq_add_neg, UInt64.add_assoc]
    have g := h.set 4 h4
    obtain ⟨m', e', r, sm, -, hr, -⟩ := swr_sound ok g hy hv
    exact ⟨m', by unfold push; rw [← e', ← h4], r, sm, hr⟩
  · cases hv

theorem salu_sound {s : S} {m : A} (h : Rep ν s m) (op : Op) (w : Bool) {d : Nat} (hd : d < 16) {b : T} {y : UInt64}
    (hy : y = b.ev ν) : Rep ν (salu s op w d b) (alu m op w d y) := by
  have e1 : lowW w (m.reg d) = (lowT w (s.get d)).ev ν := by rw [lowT_ev, h.reg d hd]
  have e2 : (op.run w (lowW w (m.reg d)) y).1 = (op.srun w (lowT w (s.get d)) b).1.ev ν := by
    rw [e1, hy]; cases op <;> simp only [Op.run, Op.srun, lowT_ev, op2_ev] <;> rfl
  have e3 : (op.run w (lowW w (m.reg d)) y).2 = (op.srun w (lowT w (s.get d)) b).2.ev ν := by
    rw [e1, hy]; cases op <;> simp only [Op.run, Op.srun, mkLt_ev, lowT_ev, op2_ev] <;> rfl
  unfold salu alu
  dsimp only
  have g := h.flags (z := mkEq (op.srun w (lowT w (s.get d)) b).1 0) (c := (op.srun w (lowT w (s.get d)) b).2)
    (z' := (op.run w (lowW w (m.reg d)) y).1 == 0) (by rw [mkEq_ev, e2]) e3
  split
  · exact g.set d e2
  · exact g

theorem sholds_ev (c : Cc) (z f : B) : (c.sholds z f).ev ν = c.holds (z.ev ν) (f.ev ν) := by
  cases c <;> simp only [Cc.sholds, Cc.holds, mkNot_ev] <;> rfl

theorem bit1 (x : UInt64) : (x &&& 2 == 2) = ((x >>> 1) &&& 1 == 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj]
  have e1 : (x &&& 2).toNat = x.toNat / 2 % 2 * 2 := by
    rw [UInt64.toNat_and]
    apply Nat.eq_of_testBit_eq
    intro i
    have h2 : (2 : UInt64).toNat = 2 ^ 1 := rfl
    rw [Nat.testBit_and, h2, Nat.testBit_two_pow]
    rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2) with h | h <;> rw [h]
    · by_cases hi : 1 = i
      · subst hi; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, h]
      · simp [hi]
    · rw [Nat.one_mul, show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_two_pow]
      by_cases hi : 1 = i
      · subst hi; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, h]
      · simp [hi]
  have e2 : ((x >>> 1) &&& 1).toNat = x.toNat / 2 % 2 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  rw [e1, e2]; simp only [UInt64.reduceToNat]; omega

set_option maxHeartbeats 4000000 in
theorem sexec_sound {C : Ctx} (ok : C.Ok ν) {s s' : S} {m : A} (h : Rep ν s m) {ip : UInt64} (hi : m.rip = ip) {k : Nat}
    {i : I} (hr : i.regsOk = true) (hea : i.eaOk = true) (hs : sexec C s ip k i = some s') :
    ∃ m', execA ν.E m k i = some m' ∧ Rep ν s' m' ∧ SameC C ν m m' := by
  have R := fun r hr => h.reg r hr
  unfold sexec at hs
  cases i <;> dsimp only at hs <;> simp only [I.regsOk, I.eaOk, decide_eq_true_eq, Bool.and_eq_true] at hr hea
  case push r =>
    obtain ⟨s1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨m1, e, g, sm, hrip⟩ := spush_sound ok h (R r hr) h1
    exact ⟨_, by simp only [execA, e, Option.map_some], g.go (hrip.trans hi) k, sm⟩
  case pop r =>
    split at hs
    · rename_i o e4
      obtain ⟨⟨v, s1⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨y, m1, e, hy, g, hc, hreg, hrip, -⟩ := srd_sound ok h h1
      have h4 : m.reg 4 = (T.sp o).ev ν := by rw [R 4 (by decide), e4]
      have h5 : m.reg 4 + 8 = (T.sp (o + 8)).ev ν := by rw [h4]; simp only [T.ev, UInt64.add_assoc]
      refine ⟨_, by simp only [execA, h4, e, Option.map_some]; try rfl, ((g.set 4 (by rw [← h4]; exact h5)).set r hy).go (hrip.trans hi) k, ?_⟩
      intro x _; show m1.cell x = _; rw [hc]
    · cases hs
  case movRR w d r =>
    obtain rfl := Option.some.inj hs
    exact ⟨_, rfl, (h.set d (by rw [lowT_ev, R r hr.2])).go hi k, .refl _⟩
  case movRI d v => obtain rfl := Option.some.inj hs; exact ⟨_, rfl, (h.set d rfl).go hi k, .refl _⟩
  case load d a =>
    obtain ⟨⟨v, s1⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨y, m1, e, hy, g, hc, hreg, hrip, -⟩ := srd_sound ok h h1
    refine ⟨_, by simp only [execA, h.ea hea, e, Option.map_some]; try rfl, (g.set d hy).go (hrip.trans hi) k, ?_⟩
    intro x _; show m1.cell x = _; rw [hc]
  case load8 d a =>
    obtain ⟨b, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    have fm : ∀ l : List (T × T), find l (s.ea a) = some b → (s.ea a, b) ∈ l := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons p l ih =>
        obtain ⟨q, w⟩ := p
        intro h; simp only [find] at h; split at h
        · rename_i e; cases h; rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
    obtain ⟨r1, r2⟩ := ok.rom _ (fm _ h1)
    refine ⟨_, by simp only [execA, h.ea hea]; rw [ite_eq_left r1], (h.set d (t := b) ?_).go hi k, .refl _⟩
    exact r2
  case store a r =>
    obtain ⟨s1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨m1, e, g, sm, -, hrip, -⟩ := swr_sound ok h (R r hr) h1
    exact ⟨_, by simp only [execA, h.ea hea, e, Option.map_some], g.go (hrip.trans hi) k, sm⟩
  case storeI a v =>
    obtain ⟨s1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨m1, e, g, sm, -, hrip, -⟩ := swr_sound ok h (y := v) rfl h1
    exact ⟨_, by simp only [execA, h.ea hea, e, Option.map_some], g.go (hrip.trans hi) k, sm⟩
  case movzx b d r =>
    obtain rfl := Option.some.inj hs
    exact ⟨_, rfl, (h.set d (by rw [op2_ev, R r hr.2]; rfl)).go hi k, .refl _⟩
  case aluRR op w d r =>
    obtain rfl := Option.some.inj hs
    refine ⟨_, rfl, (salu_sound h op w hr.1 (by rw [lowT_ev, R r hr.2])).go ?_ k, ?_⟩
    · unfold alu; dsimp only; split <;> exact hi
    · intro x _; show (alu _ _ _ _ _).cell x = _; unfold alu; dsimp only; split <;> rfl
  case aluRI op w d v =>
    obtain rfl := Option.some.inj hs
    refine ⟨_, rfl, (salu_sound h op w hr (y := v) rfl).go ?_ k, ?_⟩
    · unfold alu; dsimp only; split <;> exact hi
    · intro x _; show (alu _ _ _ _ _).cell x = _; unfold alu; dsimp only; split <;> rfl
  case cmpMI a v =>
    obtain ⟨⟨t, s1⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨y, m1, e, hy, g, hc, hreg, hrip, -⟩ := srd_sound ok h h1
    refine ⟨_, by simp only [execA, h.ea hea, e, Option.map_some]; try rfl,
      (g.flags (z := mkEq t v) (c := mkLt t (.c v)) (z' := y == v) (c' := decide (y < v)) (by rw [mkEq_ev, hy]) (by rw [mkLt_ev, hy]; rfl)).go (hrip.trans hi) k, ?_⟩
    intro x _; show m1.cell x = _; rw [hc]
  case addMR a r =>
    obtain ⟨⟨t, s1⟩, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨s2, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨y, m1, e, hy, g, hc, hreg, hrip, -⟩ := srd_sound ok h h1
    have ey : y + m.reg r = (op2 .add t (s.get r)).ev ν := by rw [op2_ev, hy, R r hr]; rfl
    obtain ⟨m2, e2, g2, sm, -, hrip2, -⟩ := swr_sound ok g ey h2
    refine ⟨_, by simp only [execA, h.ea hea, e, Option.bind_some, e2, Option.map_some]; try rfl,
      (g2.flags (z := mkEq (op2 .add t (s.get r)) 0) (c := mkLt (op2 .add t (s.get r)) t) (z' := y + m.reg r == 0)
        (c' := decide (y + m.reg r < y)) (by rw [mkEq_ev, ey]) (by rw [mkLt_ev, ey, hy])).go (hrip2.trans (hrip.trans hi)) k, ?_⟩
    intro x hx; show m2.cell x = _; rw [sm x hx, hc]
  case cmpAl v =>
    obtain rfl := Option.some.inj hs
    refine ⟨_, rfl, (h.flags (z := mkEq (op2 .and (s.get 0) (.c 0xFF)) v) (c := mkLt (op2 .and (s.get 0) (.c 0xFF)) (.c v))
      (z' := m.reg 0 &&& 0xFF == v) (c' := decide (m.reg 0 &&& 0xFF < v)) ?_ ?_).go hi k, .refl _⟩
    · rw [mkEq_ev, op2_ev, R 0 (by decide)]; rfl
    · rw [mkLt_ev, op2_ev, R 0 (by decide)]; rfl
  case sh op w d c =>
    have e1 : lowW w (m.reg d) = (lowT w (s.get d)).ev ν := by rw [lowT_ev, R d hr]
    by_cases hn : c = 0 ∨ (if w then (64 : UInt64) else 32) ≤ UInt64.ofNat c
    · rw [ite_eq_left hn] at hs; cases hs
    · rw [ite_eq_right hn] at hs
      cases op
      case shl =>
        obtain rfl := Option.some.inj hs
        have ev : lowW w (lowW w (m.reg d) <<< UInt64.ofNat c) = (lowT w (op2 .shl (lowT w (s.get d)) (.c (UInt64.ofNat c)))).ev ν := by
          rw [lowT_ev, op2_ev, ← e1]; rfl
        refine ⟨_, by simp only [execA, hn, ↓reduceIte], ((h.flags (z := mkEq (lowT w (op2 .shl (lowT w (s.get d)) (.c (UInt64.ofNat c)))) 0)
          (c := mkBit (lowT w (s.get d)) ((if w then 64 else 32) - UInt64.ofNat c))
          (z' := lowW w (lowW w (m.reg d) <<< UInt64.ofNat c) == 0)
          (c' := (lowW w (m.reg d) >>> ((if w then 64 else 32) - UInt64.ofNat c)) &&& 1 == 1) ?_ ?_).set d ev).go hi k, .refl _⟩
        · rw [mkEq_ev, ev]
        · rw [mkBit_ev, e1]
      case shr =>
        obtain rfl := Option.some.inj hs
        have ev : lowW w (m.reg d) >>> UInt64.ofNat c = (op2 .shr (lowT w (s.get d)) (.c (UInt64.ofNat c))).ev ν := by
          rw [op2_ev, ← e1]; rfl
        refine ⟨_, by simp only [execA, hn, ↓reduceIte], ((h.flags (z := mkEq (op2 .shr (lowT w (s.get d)) (.c (UInt64.ofNat c))) 0)
          (c := mkBit (lowT w (s.get d)) (UInt64.ofNat c - 1)) (z' := lowW w (m.reg d) >>> UInt64.ofNat c == 0)
          (c' := (lowW w (m.reg d) >>> (UInt64.ofNat c - 1)) &&& 1 == 1) ?_ ?_).set d ev).go hi k, .refl _⟩
        · rw [mkEq_ev, ev]
        · rw [mkBit_ev, e1]
      case rol => cases hs
  case bt set d c =>
    obtain rfl := Option.some.inj hs
    have g := h.flags (z' := m.zf) h.zf (c := mkBit (s.get d) (UInt64.ofNat (c % 64)))
      (c' := (m.reg d >>> UInt64.ofNat (c % 64)) &&& 1 == 1) (by rw [mkBit_ev, R d hr])
    cases set
    · exact ⟨_, rfl, g.go hi k, .refl _⟩
    · refine ⟨_, rfl, (g.set d ?_).go hi k, .refl _⟩
      rw [op2_ev, R d hr]; rfl
  case cmc =>
    obtain rfl := Option.some.inj hs
    exact ⟨_, rfl, (h.flags (z' := m.zf) (c' := !m.cf) (z := s.zf) (c := mkNot s.cf) h.zf (by rw [mkNot_ev, h.cf])).go hi k, .refl _⟩
  case jmp t => obtain rfl := Option.some.inj hs; exact ⟨_, rfl, { h with rip := rfl }, .refl _⟩
  case call t =>
    obtain ⟨s1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨m1, e, g, sm, -⟩ := spush_sound ok h (y := m.rip + UInt64.ofNat k) (by rw [hi]; rfl) h1
    exact ⟨{ m1 with rip := t }, by simp only [execA, e, Option.map_some], g.jump (t := .c t) rfl, sm⟩
  case ret =>
    split at hs
    · rename_i o e4
      obtain ⟨⟨v, s1⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨y, m1, e, hy, g, hc, hreg, hrip, -⟩ := srd_sound ok h h1
      have h4 : m.reg 4 = (T.sp o).ev ν := by rw [R 4 (by decide), e4]
      have h5 : m.reg 4 + 8 = (T.sp (o + 8)).ev ν := by rw [h4]; simp only [T.ev, UInt64.add_assoc]
      refine ⟨{ m1.set 4 (m.reg 4 + 8) with rip := y }, by simp only [execA, h4, e, Option.map_some], (g.set 4 h5).jump hy, ?_⟩
      intro x _; show m1.cell x = _; rw [hc]
    · cases hs
  case iretq =>
    split at hs
    · rename_i o e4
      have h4 : m.reg 4 = (T.sp o).ev ν := by rw [R 4 (by decide), e4]
      have hd : ∀ d, (T.sp o).ev ν + d = (T.sp (o + d)).ev ν := fun d => by simp only [T.ev, UInt64.add_assoc]
      obtain ⟨⟨t1, s1⟩, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨⟨t2, s2⟩, h2, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨⟨t3, s3⟩, h3, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨⟨t4, s4⟩, h4', hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨⟨t5, s5⟩, h5, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨y1, m1, e1, v1, g1, c1, -⟩ := srd_sound ok h h1
      obtain ⟨y2, m2, e2, v2, g2, c2, -⟩ := srd_sound ok g1 h2
      obtain ⟨y3, m3, e3, v3, g3, c3, -⟩ := srd_sound ok g2 h3
      obtain ⟨y4, m4, e4, v4, g4, c4, -⟩ := srd_sound ok g3 h4'
      obtain ⟨y5, m5, e5, v5, g5, c5, -⟩ := srd_sound ok g4 h5
      refine ⟨{ m5.set 4 y4 with rip := y1, zf := (y3 >>> 6) &&& 1 == 1, cf := y3 &&& 1 == 1 },
        by simp only [execA, h4, hd, e1, Option.bind_some, e2, e3, e4, e5, Option.map_some],
        ((g5.set 4 v4).flags (z := mkBit t3 6) (c := mkBit t3 0) (z' := (y3 >>> 6) &&& 1 == 1) (c' := y3 &&& 1 == 1)
            (by rw [mkBit_ev, v3]) (by rw [mkBit_ev, v3]; simp)).jump v1, ?_⟩
      intro x _; show m5.cell x = _; rw [c5, c4, c3, c2, c1]
    · cases hs
  case rdmsr =>
    have e1 : lowW false (m.reg 1) = (lowT false (s.get 1)).ev ν := by rw [lowT_ev, R 1 (by decide)]
    have st : ν.E.status = vStatus.ev ν := by rw [← ok.status]; rfl
    split at hs
    · rename_i c hc
      rw [hc] at e1
      have e1 : lowW false (m.reg 1) = c := e1
      split at hs
      · rename_i hm; obtain rfl := Option.some.inj hs
        refine ⟨_, by simp only [execA, e1, hm, ↓reduceIte]; rfl, ((h.set 0 ?_).set 2 ?_).go hi k, .refl _⟩
        · rw [op2_ev, st]; rfl
        · rw [op2_ev, st]; rfl
      · rename_i hm; split at hs
        · rename_i hm'; obtain rfl := Option.some.inj hs
          refine ⟨_, by simp only [execA, e1]; rw [ite_eq_right hm, ite_eq_left hm'], (((h.more 1).set 0 ?_).set 2 ?_).go hi k, .refl _⟩
          · rw [op2_ev, any_ev, h.n]; rfl
          · rw [op2_ev, any_ev, h.n]; rfl
        · cases hs
    · cases hs
  case wrmsr =>
    obtain rfl := Option.some.inj hs
    refine ⟨_, rfl, (h.say ?_).go hi k, .refl _⟩
    simp only [TEx.ev, lowT_ev, op2_ev, R 1 (by decide), R 2 (by decide), R 0 (by decide)]; rfl
  case vmgexit => obtain rfl := Option.some.inj hs; exact ⟨_, rfl, (h.say rfl).go hi k, .refl _⟩
  case pvalidate =>
    obtain rfl := Option.some.inj hs
    refine ⟨_, rfl, ((((h.more 2).say (e := .pvalidate (s.get 0) (lowT false (s.get 1)) (lowT false (s.get 2)))
      (x := .pvalidate (m.reg 0) (lowW false (m.reg 1)) (lowW false (m.reg 2))) ?_).flags (z := mkBit (vAny (s.n + 1)) 1) (c := mkBit (vAny (s.n + 1)) 0)
      (z' := (ν.E.any (m.n + 1) &&& 2) == 2) (c' := (ν.E.any (m.n + 1) &&& 1) == 1) ?_ ?_).set 0 ?_).go hi k, .refl _⟩
    · simp only [TEx.ev, lowT_ev, R 1 (by decide), R 2 (by decide), R 0 (by decide)]
    · rw [mkBit_ev, any_ev, h.n, Nat.add_assoc]; exact bit1 _
    · rw [mkBit_ev, any_ev, h.n, Nat.add_assoc]; simp
    · rw [op2_ev, any_ev, h.n]; rfl
  case repStos =>
    split at hs
    · rename_i d c e7 e1
      have h7 : m.reg 7 = d := by rw [R 7 (by decide), e7]; rfl
      have h1 : m.reg 1 = c := by rw [R 1 (by decide), e1]; rfl
      have g := (h.set 7 (t := .c (d + 8 * c)) (y := d + 8 * c) rfl).set 1 (t := .c 0) (y := 0) rfl
      split at hs
      · cases hs
      · rename_i n1
        split at hs
        · rename_i n2; obtain rfl := Option.some.inj hs
          exact ⟨_, by simp only [execA, h7, h1]; rw [ite_eq_right n1, ite_eq_left n2],
            (g.say (e := .fill d c (s.get 0)) (by rw [R 0 (by decide)]; rfl)).go hi k, .refl _⟩
        · rename_i n2
          split at hs
          · rename_i n3
            obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.mp hs
            have n1' : d % 8 = 0 := Classical.byContradiction fun x => n1 (.inl x)
            obtain ⟨g', sm⟩ := sfill_sound ok n3.1 (R 0 (by decide)) c.toNat d _ s1 _ (by omega) n1' g hs1
            exact ⟨_, by simp only [execA, h7, h1]; rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left (.inr n3.2)]; rfl, g'.go hi k, sm⟩
          · cases hs
    · cases hs
  case lgdt a => obtain rfl := Option.some.inj hs; exact ⟨_, rfl, (h.say (by rw [h.ea hea]; rfl)).go hi k, .refl _⟩
  case lidt a => obtain rfl := Option.some.inj hs; exact ⟨_, rfl, (h.say (by rw [h.ea hea]; rfl)).go hi k, .refl _⟩
  case invlpg a => obtain rfl := Option.some.inj hs; exact ⟨_, rfl, (h.say (by rw [h.ea hea]; rfl)).go hi k, .refl _⟩
  case ltr r => obtain rfl := Option.some.inj hs; exact ⟨_, rfl, (h.say (by rw [R r hr]; simp only [TEx.ev, op2_ev]; rfl)).go hi k, .refl _⟩
  all_goals cases hs

/-- The machine's instructions, without events. -/
inductive Steps (E : Env) : A → A → Prop where
  | refl (m : A) : Steps E m m
  | step {m m1 m' : A} : stepA E m = some m1 → Steps E m1 m' → Steps E m m'

theorem Steps.trans {E : Env} {a b c : A} (h : Steps E a b) (h' : Steps E b c) : Steps E a c := by
  induction h with
  | refl => exact h'
  | step e _ ih => exact .step e (ih h')

/-- A run without events, every state of which but the last `P` holds of. -/
inductive StepsP (E : Env) (P : A → Prop) : A → A → Prop where
  | refl (m : A) : StepsP E P m m
  | step {m m1 m' : A} : P m → stepA E m = some m1 → StepsP E P m1 m' → StepsP E P m m'

theorem StepsP.steps {E : Env} {P : A → Prop} {a b : A} (h : StepsP E P a b) : Steps E a b := by
  induction h with
  | refl => exact .refl _
  | step _ e _ ih => exact .step e ih

theorem StepsP.mono {E : Env} {P Q : A → Prop} (hq : ∀ x, P x → Q x) {a b : A} (h : StepsP E P a b) : StepsP E Q a b := by
  induction h with
  | refl => exact .refl _
  | step hp e _ ih => exact .step (hq _ hp) e ih

/-- At an instruction of `rom/handlers.S` that is not `out`: the symbolic run has no `out`. -/
def Live (x : A) : Prop := ∃ i k, fetch x.rip = some (i, k) ∧ i ≠ .outAl

theorem Rep.cond {s : S} {m : A} (h : Rep ν s m) {b : B} {v : Bool} (e : b.ev ν = v) :
    Rep ν { s with conds := (b, v) :: s.conds } m := by
  have hc : ∀ p ∈ (b, v) :: s.conds, p.1.ev ν = p.2 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact e
    · exact h.conds p hp
  exact { h with conds := hc }

/-- **The machine does one of the symbolic run's ends**, its conditions true. -/
theorem srun_sound {C : Ctx} (ok : C.Ok ν) : ∀ (f : Nat) (s : S) (m : A) (l : List S), Rep ν s m → srun C f s = some l →
    ∃ s' ∈ l, ∃ m', StepsP ν.E (fun x => SameC C ν m x ∧ Live x) m m' ∧ Rep ν s' m' ∧ SameC C ν m m' := by
  intro f
  induction f with
  | zero => intro s m l _ h; cases h
  | succ f ih =>
    intro s m l h hl
    unfold srun at hl
    split at hl
    · rename_i ip hip
      have hi : m.rip = ip := by rw [h.rip, hip]; rfl
      split at hl
      · cases hl; exact ⟨s, List.mem_singleton.mpr rfl, m, .refl m, h, .refl m⟩
      · obtain ⟨⟨i, k⟩, hf, hl⟩ := Option.bind_eq_some_iff.mp hl
        have step : ∀ {m1 : A}, execA ν.E m k i = some m1 → stepA ν.E m = some m1 := fun e => by
          rw [stepA, hi, hf]; exact e
        -- a step, and the run from there
        have go : ∀ {s1 : S} {m1 : A} {l1 : List S}, i ≠ .outAl → execA ν.E m k i = some m1 → Rep ν s1 m1 → SameC C ν m m1 →
            srun C f s1 = some l1 → ∃ s' ∈ l1, ∃ m', StepsP ν.E (fun x => SameC C ν m x ∧ Live x) m m' ∧ Rep ν s' m' ∧
              SameC C ν m m' := by
          intro s1 m1 l1 hne e g sm r
          obtain ⟨s', hs', m', st, g', sm'⟩ := ih s1 m1 l1 g r
          exact ⟨s', hs', m', .step ⟨.refl m, i, k, by rw [hi, hf], hne⟩ (step e)
            (st.mono fun x hx => ⟨sm.trans hx.1, hx.2⟩), g', sm.trans sm'⟩
        dsimp only at hl
        split at hl
        · rename_i c t
          have hc := sholds_ev (ν := ν) c s.zf s.cf
          rw [← h.zf, ← h.cf] at hc
          have take : c.holds m.zf m.cf = true → execA ν.E m k (.jcc c t) = some { m with rip := t } := fun e => by
            simp only [execA, e, ↓reduceIte]
          have pass : c.holds m.zf m.cf = false → execA ν.E m k (.jcc c t) = some (m.next k) := fun e => by
            simp only [execA, e]; rfl
          split at hl
          · rename_i e; rw [e] at hc
            exact go (by intro h; cases h) (take hc.symm) (h.jump (t := .c t) rfl) (.refl _) hl
          · rename_i e; rw [e] at hc
            exact go (by intro h; cases h) (pass hc.symm) (h.go hi k) (.refl _) hl
          · obtain ⟨l1, h1, hl⟩ := Option.bind_eq_some_iff.mp hl
            obtain ⟨l2, h2, rfl⟩ := Option.map_eq_some_iff.mp hl
            cases hb : c.holds m.zf m.cf with
            | true =>
              obtain ⟨s', hs', r⟩ := go (by intro h; cases h) (take hb) ((h.cond (hc.trans hb)).jump (t := .c t) rfl) (.refl _) h1
              exact ⟨s', List.mem_append_left _ hs', r⟩
            | false =>
              obtain ⟨s', hs', r⟩ := go (by intro h; cases h) (pass hb) ((h.cond (hc.trans hb)).go hi k) (.refl _) h2
              exact ⟨s', List.mem_append_right _ hs', r⟩
        · split at hl
          · rename_i hok
            rw [Bool.and_eq_true] at hok
            obtain ⟨s1, h1, hl⟩ := Option.bind_eq_some_iff.mp hl
            obtain ⟨m1, e, g, sm⟩ := sexec_sound ok h hi hok.1 hok.2 h1
            exact go (by rintro rfl; cases h1) e g sm hl
          · cases hl
    · cases hl; exact ⟨s, List.mem_singleton.mpr rfl, m, .refl m, h, .refl m⟩

/-- **Every state on the way** is one that `P` holds of, or comes after an end that `P` holds of. -/
theorem srunAll_sound {C : Ctx} (ok : C.Ok ν) {P : S → Bool} : ∀ (f : Nat) (s : S) (m : A), Rep ν s m →
    srunAll C P f s = true → ∀ {m'}, Steps ν.E m m' →
    (∃ s', P s' = true ∧ Rep ν s' m' ∧ SameC C ν m m') ∨
    (∃ s1 m1 ip, s1.rip = .c ip ∧ C.stops.contains ip = true ∧ Rep ν s1 m1 ∧ Steps ν.E m1 m') := by
  intro f
  induction f with
  | zero => intro s m _ h; cases h
  | succ f ih =>
    intro s m h hl m' st
    unfold srunAll at hl
    rw [Bool.and_eq_true] at hl
    obtain ⟨hP, hl⟩ := hl
    cases st with
    | refl => exact .inl ⟨s, hP, h, .refl m⟩
    | @step _ m1 _ e st =>
      split at hl
      · rename_i ip hip
        have hi : m.rip = ip := by rw [h.rip, hip]; rfl
        rw [Bool.or_eq_true] at hl
        rcases hl with hl | hl
        · exact .inr ⟨s, m, ip, hip, hl, h, .step e st⟩
        · split at hl
          · cases hl
          · rename_i i k hf
            have step : ∀ {m2 : A}, execA ν.E m k i = some m2 → m1 = m2 := fun e' => by
              rw [stepA, hi, hf] at e; exact Option.some.inj (e.symm.trans e')
            have go : ∀ {s1 : S} {m2 : A}, execA ν.E m k i = some m2 → Rep ν s1 m2 → SameC C ν m m2 →
                srunAll C P f s1 = true → (∃ s', P s' = true ∧ Rep ν s' m' ∧ SameC C ν m m') ∨
                (∃ s1 m1 ip, s1.rip = .c ip ∧ C.stops.contains ip = true ∧ Rep ν s1 m1 ∧ Steps ν.E m1 m') := by
              intro s1 m2 e' g sm r
              obtain rfl := step e'
              rcases ih s1 m1 g r st with ⟨s', h1, h2, h3⟩ | h
              · exact .inl ⟨s', h1, h2, sm.trans h3⟩
              · exact .inr h
            split at hl
            · rename_i c t
              have hc := sholds_ev (ν := ν) c s.zf s.cf
              rw [← h.zf, ← h.cf] at hc
              have take : c.holds m.zf m.cf = true → execA ν.E m k (.jcc c t) = some { m with rip := t } := fun e => by
                simp only [execA, e, ↓reduceIte]
              have pass : c.holds m.zf m.cf = false → execA ν.E m k (.jcc c t) = some (m.next k) := fun e => by
                simp only [execA, e]; rfl
              split at hl
              · rename_i e; rw [e] at hc
                exact go (take hc.symm) (h.jump (t := .c t) rfl) (.refl _) hl
              · rename_i e; rw [e] at hc
                exact go (pass hc.symm) (h.go hi k) (.refl _) hl
              · rw [Bool.and_eq_true] at hl
                cases hb : c.holds m.zf m.cf with
                | true => exact go (take hb) ((h.cond (hc.trans hb)).jump (t := .c t) rfl) (.refl _) hl.1
                | false => exact go (pass hb) ((h.cond (hc.trans hb)).go hi k) (.refl _) hl.2
            · rw [Bool.and_eq_true, Bool.and_eq_true] at hl
              obtain ⟨⟨h1, h2⟩, hl⟩ := hl
              split at hl
              · rename_i s1 hs
                obtain ⟨m2, e', g, sm⟩ := sexec_sound ok h hi h1 h2 hs
                exact go e' g sm hl
              · cases hl
      · cases hl

end Snpfw.Fwl.Asm
