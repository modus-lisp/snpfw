import Snpfw.Fwl.AsmAbs

/-!
# The abstract run covers the machine's

`astep_sound`: if an abstract state covers a machine state (`Cov`) and `astep` knows its successors, then the
machine is not stuck, its next state is covered by one of them (or it is at the IRET that returns to the
program), and no memory outside the handlers' stack page has changed.
-/

namespace Snpfw.Fwl.Asm
open Snpfw.Gen

/-- What the proofs ask of the environment: the ROM has `rom/handlers.S`'s bytes, and SEV-SNP is on. -/
structure Env.Ok (E : Env) : Prop where
  rom : ∀ x b, codeByte x = some b → (E.rom x).toUInt64 = b
  snp : E.status &&& 4 = 4

def V.sat (E : Env) : V → UInt64 → Prop
  | .top, _ => True
  | .c v, x => x = v
  | .np, x => 0xFFFF0000 ≤ x ∧ x ≤ 0xFFFFFFFF ∧ portByte (E.rom x).toUInt64 = false
  | .nb, x => x < 256 ∧ portByte x = false
  | .hi, x => 0xFFFF0000 ≤ x
  | .pml4, x => (x >>> 32) &&& 0xFFFFF ≠ 0
  | .cbit, x => x &&& 0xFFFFF ≠ 0
  | .status, x => x &&& 4 = 4
  | .odd, x => x &&& 1 = 1

structure Cov (E : Env) (a : AS) (m : A) : Prop where
  rip : m.rip = a.rip
  sp : m.reg 4 = a.sp
  ax : a.ax.sat E (m.reg 0)
  cx : a.cx.sat E (m.reg 1)
  si : a.si.sat E (m.reg 6)
  zf : ∀ z, a.zf = some z → m.zf = z
  cells : ∀ x, (look a.cells x).sat E (m.cell x)
  pml4 : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0

/-- Memory outside the handlers' stack page is the same. -/
def Same (m m' : A) : Prop := ∀ x, okCell x = false → m'.cell x = m.cell x

theorem Same.refl (m : A) : Same m m := fun _ _ => rfl
theorem Same.trans {a b c : A} (h : Same a b) (h' : Same b c) : Same a c := fun x hx => (h' x hx).trans (h x hx)

theorem okCell_iff (x : UInt64) : okCell x = true ↔ 0x70100 ≤ x ∧ x < 0x71000 ∧ x % 8 = 0 := by
  simp [okCell, and_assoc]
theorem okGhcb_iff (x : UInt64) : okGhcb x = true ↔ 0x15000 ≤ x ∧ x < 0x16000 ∧ x % 8 = 0 := by
  simp [okGhcb, and_assoc]

theorem okCell_class {x : UInt64} (h : okCell x = true) : ¬ (x % 8 ≠ 0 ∨ inRom x) ∧ ¬ inGhcb x := by
  obtain ⟨h1, h2, h3⟩ := (okCell_iff x).mp h
  rw [UInt64.le_iff_toNat_le] at h1; rw [UInt64.lt_iff_toNat_lt] at h2
  simp only [UInt64.reduceToNat] at h1 h2
  constructor
  · rintro (h | h)
    · exact h h3
    · simp only [inRom, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h; omega
  · intro h
    simp only [inGhcb, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h; omega

theorem okGhcb_class {x : UInt64} (h : okGhcb x = true) : ¬ (x % 8 ≠ 0 ∨ inRom x) ∧ inGhcb x := by
  obtain ⟨h1, h2, h3⟩ := (okGhcb_iff x).mp h
  refine ⟨?_, h1, h2⟩
  rw [UInt64.le_iff_toNat_le] at h1; rw [UInt64.lt_iff_toNat_lt] at h2
  simp only [UInt64.reduceToNat] at h1 h2
  rintro (h | h)
  · exact h h3
  · simp only [inRom, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h; omega

theorem rd_sound {E : Env} {a : AS} {m : A} (h : Cov E a m) {x : UInt64} {v : V} (hv : ard a x = some v) :
    ∃ y n, rd E m x = some (y, { m with n := n }) ∧ v.sat E y := by
  unfold ard at hv
  split at hv
  · rename_i ho; cases hv
    obtain ⟨c1, c2⟩ := okCell_class ho
    exact ⟨m.cell x, m.n, by rw [rd, ite_eq_right c1, ite_eq_right c2], h.cells x⟩
  · split at hv
    · rename_i _ ho; cases hv
      obtain ⟨c1, c2⟩ := okGhcb_class ho
      exact ⟨E.any m.n, m.n + 1, by rw [rd, ite_eq_right c1, ite_eq_left c2], trivial⟩
    · split at hv
      · rename_i he; subst he; cases hv
        exact ⟨m.cell 0x1000, m.n, by rw [rd, ite_eq_right (by decide), ite_eq_right (by decide)], h.pml4⟩
      · cases hv

theorem look_filter (l : List (UInt64 × V)) (p : UInt64 → Bool) (x : UInt64) :
    look (l.filter fun q => p q.1) x = if p x then look l x else .top := by
  induction l with
  | nil => simp [look]
  | cons q l ih =>
    obtain ⟨b, v⟩ := q
    by_cases hb : p b
    · rw [List.filter_cons_of_pos (by simpa using hb)]
      simp only [look]
      by_cases hx : x = b
      · subst hx; simp [hb]
      · simp only [hx, ↓reduceIte]; exact ih
    · rw [List.filter_cons_of_neg (by simpa using hb), ih]
      simp only [look]
      by_cases hx : x = b
      · subst hx; simp [hb]
      · simp only [hx, ↓reduceIte]

theorem look_put (l : List (UInt64 × V)) (a : UInt64) (v : V) (x : UInt64) :
    look (put l a v) x = if x = a then v else look l x := by
  have hf : look (l.filter fun p => p.1 ≠ a) x = if x = a then .top else look l x := by
    have := look_filter l (fun y => decide (y ≠ a)) x
    rw [this]; by_cases hx : x = a <;> simp [hx]
  unfold put
  dsimp only
  split
  · rename_i h; subst h; exact hf
  · simp only [look]; rw [hf]; by_cases hx : x = a <;> simp [hx]

theorem wr_sound {E : Env} {a b : AS} {m : A} (h : Cov E a m) {x y : UInt64} {v : V} (hv : awr a x v = some b)
    (hy : v.sat E y) : ∃ m', wr m x y = some m' ∧ Cov E b m' ∧ Same m m' ∧ m'.reg = m.reg ∧ m'.rip = m.rip := by
  unfold awr at hv
  split at hv
  · rename_i ho; cases hv
    obtain ⟨c1, c2⟩ := okCell_class ho
    refine ⟨{ m with cell := fun z => if z = x then y else m.cell z }, by rw [wr, ite_eq_right c1, ite_eq_right c2], ?_, ?_, rfl, rfl⟩
    · refine { h with cells := fun z => ?_, pml4 := ?_ }
      · simp only [look_put]
        by_cases hz : z = x
        · simp only [hz, ↓reduceIte]; exact hy
        · simp only [hz, ↓reduceIte]; exact h.cells z
      · have : (0x1000 : UInt64) ≠ x := by rintro rfl; exact absurd ho (by decide)
        simp only [this, ↓reduceIte]; exact h.pml4
    · intro z hz
      have : z ≠ x := by rintro rfl; rw [ho] at hz; cases hz
      simp only [this, ↓reduceIte]
  · split at hv
    · rename_i _ ho; cases hv
      obtain ⟨c1, c2⟩ := okGhcb_class ho
      exact ⟨{ m with log := m.log ++ [.ghcb x y] }, by rw [wr, ite_eq_right c1, ite_eq_left c2], { h with }, fun _ _ => rfl, rfl, rfl⟩
    · cases hv

theorem Cov.get {E : Env} {a : AS} {m : A} (h : Cov E a m) (r : Nat) : (a.get r).sat E (m.reg r) := by
  unfold AS.get
  split
  · rename_i e; subst e; exact h.ax
  split
  · rename_i _ e; subst e; exact h.cx
  split
  · rename_i _ _ e; subst e; exact h.si
  split
  · rename_i _ _ _ e; subst e; exact h.sp
  · trivial

/-- A register other than RSP set to a value that is as the abstract state says. -/
theorem Cov.set {E : Env} {a : AS} {m : A} (h : Cov E a m) {r : Nat} (hr : r ≠ 4) {v : V} {y : UInt64}
    (hy : v.sat E y) : Cov E (a.set r v) (m.set r y) := by
  have e4 : (4 = r) = False := by simp; omega
  unfold AS.set
  split
  · rename_i e; subst e
    exact { h with sp := by simpa [A.set] using h.sp, ax := by simpa [A.set] using hy,
                   cx := by simpa [A.set] using h.cx, si := by simpa [A.set] using h.si }
  split
  · rename_i _ e; subst e
    exact { h with sp := by simpa [A.set] using h.sp, ax := by simpa [A.set] using h.ax,
                   cx := by simpa [A.set] using hy, si := by simpa [A.set] using h.si }
  split
  · rename_i _ _ e; subst e
    exact { h with sp := by simpa [A.set] using h.sp, ax := by simpa [A.set] using h.ax,
                   cx := by simpa [A.set] using h.cx, si := by simpa [A.set] using hy }
  · rename_i n0 n1 n6
    have e0 : (0 = r) = False := by simp; omega
    have e1 : (1 = r) = False := by simp; omega
    have e6 : (6 = r) = False := by simp; omega
    exact { h with sp := by simpa [A.set, e4] using h.sp, ax := by simpa [A.set, e0] using h.ax,
                   cx := by simpa [A.set, e1] using h.cx, si := by simpa [A.set, e6] using h.si }

theorem Cov.go {E : Env} {a : AS} {m : A} (h : Cov E a m) (k : Nat) : Cov E (a.go k) (m.next k) :=
  { h with rip := by simp [A.next, AS.go, h.rip] }

/-- Flags, the log and the count of answers are free; a ZF that is not known may be anything. -/
theorem Cov.flags {E : Env} {a : AS} {m : A} (h : Cov E a m) (z : Option Bool) (z' c : Bool) (l : List Ex) (n : Nat)
    (hz : ∀ q, z = some q → z' = q) : Cov E { a with zf := z } { m with zf := z', cf := c, log := l, n := n } :=
  { h with zf := hz }

theorem Cov.any {E : Env} {a : AS} {m : A} (h : Cov E a m) (n : Nat) : Cov E a { m with n := n } := { h with }

theorem Cov.setSp {E : Env} {a : AS} {m : A} (h : Cov E a m) (s : UInt64) : Cov E { a with sp := s } (m.set 4 s) :=
  { h with sp := by simp [A.set], ax := by simpa [A.set] using h.ax, cx := by simpa [A.set] using h.cx,
           si := by simpa [A.set] using h.si }

theorem push_sound {E : Env} {a b : AS} {m : A} (h : Cov E a m) {y : UInt64} {v : V} (hv : apush a v = some b)
    (hy : v.sat E y) : ∃ m', push m y = some m' ∧ Cov E b m' ∧ Same m m' := by
  unfold apush at hv
  rw [← h.sp] at hv
  obtain ⟨m', e, c, s, -, -⟩ := wr_sound (h.setSp (m.reg 4 - 8)) hv hy
  exact ⟨m', e, c, s⟩

theorem ea_sound {E : Env} {a : AS} {m : A} (h : Cov E a m) {e : Ea} {x : UInt64} (hx : a.ea e = some x) :
    e.addr m = x := by
  unfold AS.ea at hx
  split at hx
  · cases hx; simp [Ea.addr, h.sp]
  · cases hx; rfl
  · cases hx

theorem trim_cov {E : Env} {a : AS} {m : A} (h : Cov E a m) (r : Bool) : Cov E (a.trim r) m := by
  have hf : ∀ (b : AS), Cov E b m → Cov E { b with cells := b.cells.filter fun p => b.sp ≤ p.1 } m := fun b hb =>
    have hc : ∀ x, (look (b.cells.filter fun p => b.sp ≤ p.1) x).sat E (m.cell x) := fun x => by
      rw [look_filter b.cells (fun y => decide (b.sp ≤ y)) x]
      split
      · exact hb.cells x
      · trivial
    { hb with cells := hc }
  have h1 : Cov E (if r then { a with cx := .top, si := .top, zf := none } else a) m := by
    cases r
    · exact h
    · exact { h with cx := trivial, si := trivial, zf := fun _ e => nomatch e }
  unfold AS.trim
  dsimp only
  generalize (if r then { a with cx := .top, si := .top, zf := none } else a) = b at h1 ⊢
  split
  · exact ⟨h1.rip, h1.sp, trivial, trivial, trivial, fun _ e => (nomatch e), fun _ => trivial, h1.pml4⟩
  · exact hf _ h1

/-! ## Single instructions -/

theorem and_and_low (x m : UInt64) (h : (0xFFFFFFFF : UInt64) &&& m = m) : (x &&& 0xFFFFFFFF) &&& m = x &&& m := by
  rw [UInt64.and_assoc, h]

theorem and_ff {x : UInt64} (h : x < 256) : x &&& 0xFF = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.lt_iff_toNat_lt] at h
  rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt h

theorem shr2_odd {x : UInt64} (h : x &&& 4 = 4) : ((x &&& 0xFFFFFFFF) >>> (2 : UInt64)) &&& 1 = 1 := by
  have e : ((x &&& 0xFFFFFFFF) >>> (2 : UInt64)) &&& 1 = (x &&& 4) >>> (2 : UInt64) := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have c1 : ∀ i < 64, (1 : UInt64).toBitVec.getLsbD i = decide (i = 0) := by decide
    have c4 : ∀ i < 64, (4 : UInt64).toBitVec.getLsbD (2 + i) = decide (i = 0) := by decide
    have s2 : ((2 : UInt64).toBitVec % 64).toNat = 2 := by decide
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and, BitVec.ushiftRight_eq',
      BitVec.getLsbD_ushiftRight, s2, c1 i hi, c4 i hi]
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  rw [e, h]; decide

theorem codeByte_rom {x b : UInt64} (h : codeByte x = some b) : inRom x := by
  unfold codeByte at h
  split at h
  · rename_i hc
    cases hg : codeNat[x.toNat - Handlers.base]? with
    | none => rw [hg] at h; cases h
    | some c =>
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hg
      have e : codeNat.length = 2340 := by decide +kernel
      rw [e] at hl
      rw [UInt64.le_iff_toNat_le] at hc
      simp only [inRom, UInt64.le_iff_toNat_le, codeBase, Handlers.base, UInt64.reduceOfNat, UInt64.reduceToNat] at hc hl ⊢
      omega
  · cases h

theorem eq?_sound {E : Env} {v : V} {x k : UInt64} (h : v.sat E x) : ∀ q, v.eq? k = some q → (x == k) = q := by
  intro q hq
  have far : 0xFFFF0000 ≤ x → k < 0xFFFF0000 → (x == k) = false := fun a b => by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd (UInt64.lt_of_le_of_lt a b) (UInt64.lt_irrefl _)
  match v, h, hq with
  | .c _, h, hq => cases hq; rw [show x = _ from h]
  | .np, h, hq =>
    change (if k < 0xFFFF0000 then some false else none) = some q at hq; split at hq
    · cases hq; exact far h.1 (by assumption)
    · cases hq
  | .hi, h, hq =>
    change (if k < 0xFFFF0000 then some false else none) = some q at hq; split at hq
    · cases hq; exact far h (by assumption)
    · cases hq
  | .nb, h, hq =>
    change (if portByte k then some false else none) = some q at hq; split at hq
    · rename_i hp; cases hq
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [h.2] at hp; cases hp
    · cases hq
  | .top, _, hq | .pml4, _, hq | .cbit, _, hq | .status, _, hq | .odd, _, hq => cases hq

/-- What a byte load from RSI gives, in the ROM. -/
theorem byteAt_rom {E : Env} (ok : E.Ok) {v : V} {x : UInt64} (h : v.sat E x) : v.byteAt.sat E (E.rom x).toUInt64 := by
  match v, h with
  | .c _, h =>
    cases show x = _ from h
    change V.sat E (match codeByte _ with | some b => .c b | none => .top) _; split
    · rename_i b hb; exact ok.rom _ _ hb
    · exact True.intro
  | .np, h =>
    refine ⟨?_, h.2.2⟩
    have := (E.rom x).toNat_lt
    rw [UInt64.lt_iff_toNat_lt]; simpa using this
  | .top, _ | .nb, _ | .hi, _ | .pml4, _ | .cbit, _ | .status, _ | .odd, _ => exact True.intro

/-- Nothing is known of a byte from elsewhere. -/
theorem byteAt_else {E : Env} {v : V} {x y : UInt64} (h : v.sat E x) (hr : ¬ inRom x) : v.byteAt.sat E y := by
  match v, h with
  | .c _, h =>
    cases show x = _ from h
    change V.sat E (match codeByte _ with | some b => .c b | none => .top) _; split
    · rename_i b hb; exact absurd (codeByte_rom hb) hr
    · exact True.intro
  | .np, h => exact absurd ⟨h.1, h.2.1⟩ hr
  | .top, _ | .nb, _ | .hi, _ | .pml4, _ | .cbit, _ | .status, _ | .odd, _ => exact True.intro

theorem acc_sound {z : Option Bool} {zf cf : Bool} (hz : ∀ q, z = some q → zf = q) (c : Cc) :
    ∀ q, acc z c = some q → c.holds zf cf = q := by
  intro q hq
  cases c <;> simp only [acc] at hq <;> first | (cases hq; done) | skip
  · exact hz q hq
  · cases z with
    | none => cases hq
    | some y => cases hq; simp [Cc.holds, hz y rfl]

/-- What a step of the abstract run says of the machine's. -/
def Good (E : Env) (a : AS) (m : A) (i : I) (l : List AS) (o : Option A) : Prop :=
  ∃ m', o = some m' ∧ Same m m' ∧ ((∃ b ∈ l, Cov E b m') ∨ (i = .iretq ∧ a.ret = true))

theorem Good.one {E : Env} {a b : AS} {m m' : A} {i : I} (c : Cov E b m') (s : Same m m') : Good E a m i [b] (some m') :=
  ⟨m', rfl, s, .inl ⟨b, List.mem_singleton.mpr rfl, c⟩⟩

theorem Cov.kill {E : Env} {a : AS} {m : A} (h : Cov E a m) {d : Nat} (hd : d ≠ 4) (z c : Bool) (n : Nat) (y : UInt64)
    (k : Nat) (l : List Ex) : Cov E (({ a with zf := none }.set d .top).go k)
      ((({ m with zf := z, cf := c, n := n, log := l } : A).set d y).next k) :=
  ((h.flags none z c l n (fun _ e => nomatch e)).set hd (v := .top) trivial).go k

theorem cmpAl_sound {E : Env} {w : V} {x : UInt64} (hs : w.sat E x) (v : UInt64) : ∀ q,
    (match w with | .c x => some (x &&& 0xFF == v) | .nb => V.nb.eq? v | _ => none) = some q → (x &&& 0xFF == v) = q := by
  intro q hq
  cases w
  case c y => obtain rfl : x = y := hs; exact Option.some.inj hq
  case nb => have hb := hs.1; rw [and_ff hb]; exact eq?_sound (E := E) hs q hq
  all_goals exact nomatch hq

set_option maxHeartbeats 4000000 in
theorem aexec_sound {E : Env} (ok : E.Ok) {a : AS} {m : A} (h : Cov E a m) {k : Nat} {i : I} {l : List AS}
    (hl : aexec a k i = some l) : Good E a m i l (execA E m k i) := by
  unfold aexec at hl
  dsimp only at hl
  split at hl
  · -- push
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨m', e, c, s⟩ := push_sound h hb (h.get _)
    simp only [execA, e, Option.map_some]; exact .one (c.go k) s
  · rename_i v
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨m', e, c, s⟩ := push_sound h hb (y := v) trivial
    simp only [execA, e, Option.map_some]; exact .one (c.go k) s
  · -- pop
    split at hl
    · cases hl
    · rename_i hr
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [← h.sp] at hv
      obtain ⟨y, n, e, hy⟩ := rd_sound h hv
      simp only [execA, e, Option.map_some]
      rw [← h.sp]
      exact .one ((((h.any n).setSp (m.reg 4 + 8)).set hr hy).go k) (.refl _)
  · -- movRR
    rename_i w d s
    split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl
      refine .one ((h.set hd ?_).go k) (.refl _)
      cases w
      · trivial
      · exact h.get s
  · -- movRI
    rename_i d v
    split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl
      refine .one ((h.set hd ?_).go k) (.refl _)
      split
      · rfl
      · trivial
  · -- load
    split at hl
    · cases hl
    · rename_i hd
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨y, n, e, hy⟩ := rd_sound h hv
      simp only [execA, ea_sound h hx, e, Option.map_some]
      exact .one (((h.any n).set hd hy).go k) (.refl _)
  · -- load8 (%rsi)
    rename_i d
    split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl
      have e : Ea.addr m (.base 6 0) = m.reg 6 := by simp [Ea.addr]
      simp only [execA, e]
      split
      · exact .one ((h.set hd (byteAt_rom ok h.si)).go k) (.refl _)
      · rename_i hr; exact .one (((h.any _).set hd (byteAt_else h.si hr)).go k) (.refl _)
  · split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl
      simp only [execA]
      split
      · exact .one ((h.set hd (v := .top) trivial).go k) (.refl _)
      · exact .one (((h.any _).set hd (v := .top) trivial).go k) (.refl _)
  · -- store
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨m', e, c, s, -, -⟩ := wr_sound h hb (h.get _)
    simp only [execA, ea_sound h hx, e, Option.map_some]; exact .one (c.go k) s
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨m', e, c, s, -, -⟩ := wr_sound h hb (v := .c _) rfl
    simp only [execA, ea_sound h hx, e, Option.map_some]; exact .one (c.go k) s
  · -- movzx
    split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl
      exact .one ((h.set hd (v := .top) trivial).go k) (.refl _)
  · -- and eax, v
    rename_i v
    have e : execA E m k (.aluRI .and false 0 v) =
        some ((({ m with zf := (m.reg 0 &&& 0xFFFFFFFF) &&& v == 0, cf := false } : A).set 0
          ((m.reg 0 &&& 0xFFFFFFFF) &&& v)).next k) := rfl
    rw [e]
    split at hl
    · rename_i hc; obtain rfl := Option.some.inj hl
      obtain ⟨hc, rfl⟩ := hc
      have hs := h.ax; rw [hc] at hs
      refine .one (((h.flags (some false) _ _ m.log m.n ?_).set (by decide) (v := .top) trivial).go k) (.refl _)
      rintro q ⟨⟩
      rw [and_and_low _ _ (by decide), beq_eq_false_iff_ne]; exact hs
    split at hl
    · rename_i hc; obtain rfl := Option.some.inj hl
      obtain ⟨hc, rfl⟩ := hc
      have hs := h.ax; rw [hc] at hs
      refine .one (((h.flags none _ _ m.log m.n (fun _ e => nomatch e)).set (by decide) (v := .c 1) ?_).go k) (.refl _)
      show _ = (1 : UInt64)
      rw [and_and_low _ _ (by decide)]; exact hs
    · rw [ite_eq_right (by decide)] at hl; obtain rfl := Option.some.inj hl
      exact .one (h.kill (by decide) _ _ _ _ k _) (.refl _)
  · -- test eax, eax
    obtain rfl := Option.some.inj hl
    refine .one ((h.flags _ _ _ m.log m.n ?_).go k) (.refl _)
    intro q hq
    split at hq
    · rename_i hc; cases hq
      have hs := h.ax; rw [hc] at hs
      simp only [Op.run, lowW, show m.reg 0 = 1 from hs]; decide
    · cases hq
  · -- add rsp, v
    rename_i v; obtain rfl := Option.some.inj hl
    have e : execA E m k (.aluRI .add true 4 v) =
        some ((({ m with zf := m.reg 4 + v == 0, cf := decide (m.reg 4 + v < m.reg 4) } : A).set 4 (m.reg 4 + v)).next k) := rfl
    rw [e, ← h.sp]
    exact .one (((h.flags none _ _ m.log m.n (fun _ e => nomatch e)).setSp _).go k) (.refl _)
  · rename_i op w d s _
    split at hl
    · rename_i hw; split at hl
      · cases hl
      · rename_i hd; obtain rfl := Option.some.inj hl
        simp only [execA, alu, hw, ↓reduceIte]
        exact .one (h.kill hd _ _ _ _ k _) (.refl _)
    · rename_i hw; obtain rfl := Option.some.inj hl
      simp only [execA, alu, hw]
      exact .one ((h.flags none _ _ m.log m.n (fun _ e => nomatch e)).go k) (.refl _)
  · rename_i op w d s _ _
    split at hl
    · rename_i hw; split at hl
      · cases hl
      · rename_i hd; obtain rfl := Option.some.inj hl
        simp only [execA, alu, hw, ↓reduceIte]
        exact .one (h.kill hd _ _ _ _ k _) (.refl _)
    · rename_i hw; obtain rfl := Option.some.inj hl
      simp only [execA, alu, hw]
      exact .one ((h.flags none _ _ m.log m.n (fun _ e => nomatch e)).go k) (.refl _)
  · -- cmp [a], v
    obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨y, n, e, hy⟩ := rd_sound h hv
    simp only [execA, ea_sound h hx, e, Option.map_some]
    exact .one ((h.flags _ _ _ m.log n (eq?_sound hy)).go k) (.refl _)
  · -- add [a], r
    rename_i ea s
    obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨v, hv, hl⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨y, n, e, hy⟩ := rd_sound h hv
    have hg := h.get s
    obtain ⟨m', e', c, sm, hreg, -⟩ := wr_sound (h.any n) hb (y := y + m.reg s) (by
      split
      · rename_i e1 e2; rw [e2] at hg; cases hy; show _ = _; rw [show m.reg s = _ from hg]
      · trivial)
    simp only [execA, ea_sound h hx, e, Option.bind_some, e', Option.map_some]
    exact .one ((c.flags none _ _ m'.log m'.n (fun _ e => nomatch e)).go k) sm
  · -- cmp al, v
    rename_i v
    obtain rfl := Option.some.inj hl
    exact .one ((h.flags _ (m.reg 0 &&& 0xFF == v) (decide (m.reg 0 &&& 0xFF < v)) m.log m.n (cmpAl_sound h.ax v)).go k) (.refl _)
  · -- shr rax, 32
    obtain rfl := Option.some.inj hl
    have e : execA E m k (.sh .shr true 0 32) = some ((({ m with zf := m.reg 0 >>> 32 == 0, cf := (m.reg 0 >>> (32 - 1)) &&& 1 == 1 } : A).set 0 (m.reg 0 >>> 32)).next k) := rfl
    rw [e]
    refine .one (((h.flags none _ _ m.log m.n (fun _ e => nomatch e)).set (by decide) ?_).go k) (.refl _)
    split
    · rename_i hc; have hs := h.ax; rw [hc] at hs; exact hs
    · trivial
  · -- shr eax, 2
    obtain rfl := Option.some.inj hl
    have e : execA E m k (.sh .shr false 0 2) = some ((({ m with zf := (m.reg 0 &&& 0xFFFFFFFF) >>> 2 == 0, cf := ((m.reg 0 &&& 0xFFFFFFFF) >>> (2 - 1)) &&& 1 == 1 } : A).set 0 ((m.reg 0 &&& 0xFFFFFFFF) >>> 2)).next k) := rfl
    rw [e]
    refine .one (((h.flags none _ _ m.log m.n (fun _ e => nomatch e)).set (by decide) ?_).go k) (.refl _)
    split
    · rename_i hc; have hs := h.ax; rw [hc] at hs; exact shr2_odd hs
    · trivial
  · -- other shifts
    rename_i op w d n _ _
    by_cases hn : n = 0 ∨ (if w then 64 else 32) ≤ n
    · rw [ite_eq_left hn] at hl; cases hl
    · rw [ite_eq_right hn] at hl
      by_cases hd : d = 4
      · rw [ite_eq_left hd] at hl; cases hl
      · rw [ite_eq_right hd] at hl; obtain rfl := Option.some.inj hl
        have hn' : ¬ (n = 0 ∨ (if w then (64 : UInt64) else 32) ≤ UInt64.ofNat n) := by
          rintro (h0 | h1)
          · exact hn (.inl h0)
          · apply hn; right
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at h1
            have := Nat.mod_le n (2 ^ 64)
            cases w <;> simp only [↓reduceIte, Bool.false_eq_true, UInt64.reduceToNat] at h1 ⊢ <;> omega
        simp only [execA, hn', ↓reduceIte]
        cases op
        · exact .one (h.kill hd _ _ _ _ k _) (.refl _)
        · exact .one (h.kill hd _ _ _ _ k _) (.refl _)
        · exact .one (h.kill hd _ _ _ _ k _) (.refl _)
  · -- bt, bts
    rename_i set d n
    split at hl
    · rename_i hs; split at hl
      · cases hl
      · rename_i hd; obtain rfl := Option.some.inj hl
        simp only [execA, hs, ↓reduceIte]
        exact .one (((h.flags a.zf _ _ m.log m.n h.zf).set hd (v := .top) trivial).go k) (.refl _)
    · rename_i hs; obtain rfl := Option.some.inj hl
      simp only [execA, hs]
      exact .one ((h.flags a.zf _ _ m.log m.n h.zf).go k) (.refl _)
  · obtain rfl := Option.some.inj hl; exact .one ((h.flags a.zf _ _ m.log m.n h.zf).go k) (.refl _)
  · split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl; exact .one (h.kill hd _ _ _ _ k _) (.refl _)
  · split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl; exact .one (h.kill hd _ _ _ _ k _) (.refl _)
  · split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl; exact .one ((h.set hd (v := .top) trivial).go k) (.refl _)
  · -- jcc
    rename_i c t
    have hz := acc_sound (cf := m.cf) h.zf c
    simp only [execA]
    split at hl
    · rename_i e; obtain rfl := Option.some.inj hl; rw [hz _ e]; exact .one { h with rip := rfl } (.refl _)
    · rename_i e; obtain rfl := Option.some.inj hl; rw [hz _ e]; exact .one (h.go k) (.refl _)
    · cases hl
      refine ⟨_, rfl, ?_, .inl ?_⟩
      · split <;> exact .refl _
      · split
        · exact ⟨_, List.mem_cons_self, { h with rip := rfl }⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), h.go k⟩
  · obtain rfl := Option.some.inj hl; exact .one { h with rip := rfl } (.refl _)
  · -- call
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
    rw [← h.rip] at hb
    obtain ⟨m', e, c, s⟩ := push_sound h hb (v := .c _) rfl
    simp only [execA, e, Option.map_some]; exact .one { c with rip := rfl } s
  · -- ret
    obtain ⟨v, hv, hl⟩ := Option.bind_eq_some_iff.mp hl
    rw [← h.sp] at hv
    obtain ⟨y, n, e, hy⟩ := rd_sound h hv
    split at hl
    · obtain rfl := Option.some.inj hl; cases hy
      simp only [execA, e, Option.map_some]
      rw [← h.sp]
      exact .one { (h.any n).setSp (m.reg 4 + 8) with rip := rfl } (.refl _)
    · cases hl
  · -- iretq
    split at hl
    · rename_i hc
      obtain ⟨c0, c4⟩ := hc
      rw [← h.sp] at c0 c4 hl
      have R : ∀ x (m' : A), okCell x = true → rd E m' x = some (m'.cell x, m') := fun x m' hx => by
        obtain ⟨c1, c2⟩ := okCell_class hx; rw [rd, ite_eq_right c1, ite_eq_right c2]
      obtain ⟨p1, p2, p3⟩ := (okCell_iff _).mp c0
      obtain ⟨q1, q2, q3⟩ := (okCell_iff _).mp c4
      have mid : ∀ d : UInt64, d = 8 ∨ d = 16 ∨ d = 24 → okCell (m.reg 4 + d) = true := by
        intro d hd
        rw [okCell_iff]
        rw [UInt64.le_iff_toNat_le] at p1 q1 ⊢; rw [UInt64.lt_iff_toNat_lt] at p2 q2 ⊢
        rw [← UInt64.toNat_inj] at p3 q3 ⊢
        rcases hd with rfl | rfl | rfl <;>
          simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat] at p1 p2 p3 q1 q2 q3 ⊢ <;> omega
      have ex : execA E m k .iretq = some { m.set 4 (m.cell (m.reg 4 + 24)) with
          rip := m.cell (m.reg 4), zf := (m.cell (m.reg 4 + 16) >>> 6) &&& 1 == 1,
          cf := m.cell (m.reg 4 + 16) &&& 1 == 1 } := by
        simp only [execA, R _ _ c0, R _ _ (mid 8 (by simp)), R _ _ (mid 16 (by simp)), R _ _ (mid 24 (by simp)), R _ _ c4,
          Option.bind_some, Option.map_some]
      rw [ex]
      split at hl
      · rename_i ip sp e1 e2; obtain rfl := Option.some.inj hl
        have h1 := h.cells (m.reg 4); rw [e1] at h1
        have h2 := h.cells (m.reg 4 + 24); rw [e2] at h2
        rw [show m.cell (m.reg 4) = ip from h1, show m.cell (m.reg 4 + 24) = sp from h2]
        exact .one { h.setSp sp with rip := rfl, zf := fun _ e => nomatch e } (.refl _)
      · split at hl
        · rename_i hr; exact ⟨_, rfl, .refl _, .inr ⟨rfl, hr⟩⟩
        · cases hl
    · cases hl
  · -- rdmsr
    split at hl
    · rename_i hc; obtain rfl := Option.some.inj hl
      have hs := h.cx; rw [hc] at hs
      simp only [execA, show m.reg 1 = _ from hs]
      rw [ite_eq_left (by decide)]
      have c1 : Cov E (a.set 0 .status) (m.set 0 (E.status &&& 0xFFFFFFFF)) :=
        h.set (by decide) (show _ = _ by rw [and_and_low _ _ (by decide)]; exact ok.snp)
      exact .one ((c1.set (r := 2) (v := .top) (by decide) trivial).go k) (.refl _)
    split at hl
    · rename_i hc; obtain rfl := Option.some.inj hl
      have hs := h.cx; rw [hc] at hs
      simp only [execA, show m.reg 1 = _ from hs]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      exact .one ((((h.any _).set (r := 0) (v := .top) (by decide) trivial).set (r := 2) (v := .top) (by decide) trivial).go k) (.refl _)
    · cases hl
  · obtain rfl := Option.some.inj hl; exact .one ((h.flags a.zf m.zf m.cf _ m.n h.zf).go k) (.refl _)
  · obtain rfl := Option.some.inj hl; exact .one ((h.flags a.zf m.zf m.cf _ m.n h.zf).go k) (.refl _)
  · cases hl
  · cases hl
  · cases hl
  · cases hl
  · cases hl
  · cases hl
  · split at hl
    · cases hl
    · rename_i hd; obtain rfl := Option.some.inj hl; exact .one (((h.any _).set hd (v := .top) trivial).go k) (.refl _)
  · cases hl
  · obtain rfl := Option.some.inj hl; exact .one (h.go k) (.refl _)
  · obtain rfl := Option.some.inj hl; exact .one (h.go k) (.refl _)

/-- One instruction: the machine is not stuck, and is in a successor, or just returned to the program. -/
theorem astep_sound {E : Env} (ok : E.Ok) {a : AS} {m : A} (h : Cov E a m) {l : List AS} (hl : astep a = some l) :
    ∃ m', stepA E m = some m' ∧ Same m m' ∧
      ((∃ b ∈ l, Cov E b m' ∧ (b.ret = true → a.ret = true)) ∨ ((∃ k, fetch m.rip = some (.iretq, k)) ∧ a.ret = true)) := by
  obtain ⟨c, -, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨⟨i, k⟩, hf, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨l0, h0, hl⟩ := Option.bind_eq_some_iff.mp hl
  dsimp only at h0 hl
  split at hl
  · rename_i hc; obtain rfl := Option.some.inj hl
    rw [Bool.and_eq_true] at hc
    obtain ⟨m', e, s, g⟩ := aexec_sound ok h h0
    refine ⟨m', ?_, s, ?_⟩
    · rw [stepA, h.rip, hf]; exact e
    · rcases g with ⟨b, hb, c⟩ | ⟨rfl, hr⟩
      · have hm := List.mem_map_of_mem (f := fun a : AS => a.trim (isCall i)) hb
        refine .inl ⟨_, hm, trim_cov c _, fun hr => ?_⟩
        have := List.all_eq_true.mp hc.2 _ hm
        rw [hr] at this; simpa using this
      · exact .inr ⟨⟨k, by rw [h.rip, hf]⟩, hr⟩
  · cases hl

/-- The byte a covered state's instruction begins with. -/
theorem astep_np {E : Env} (ok : E.Ok) {a : AS} {m : A} (h : Cov E a m) {l : List AS} (hl : astep a = some l) :
    V.np.sat E m.rip := by
  obtain ⟨c, hc, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨⟨i, k⟩, -, hl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨l0, -, hl⟩ := Option.bind_eq_some_iff.mp hl
  dsimp only at hl
  split at hl
  · rename_i hp; rw [Bool.and_eq_true] at hp
    rw [h.rip]
    exact ⟨(codeByte_rom hc).1, (codeByte_rom hc).2, by rw [ok.rom _ _ hc]; simpa using hp.1⟩
  · cases hl

/-! ## Covering -/

theorem V.le_sat {E : Env} {v w : V} (h : v.le w = true) {x : UInt64} (hx : v.sat E x) : w.sat E x := by
  by_cases e : v = w
  · subst e; exact hx
  cases w
  case top => exact True.intro
  case nb =>
    cases v
    case c a =>
      obtain rfl : x = a := hx
      have h' := Bool.and_eq_true_iff.mp h
      refine ⟨of_decide_eq_true h'.1, ?_⟩
      have h2 := h'.2
      cases hp : portByte x
      · rfl
      · rw [hp] at h2; cases h2
    all_goals exact absurd (beq_iff_eq.mp h) e
  case hi =>
    cases v
    case np => have := hx.1; exact this
    all_goals exact absurd (beq_iff_eq.mp h) e
  all_goals cases v <;> exact absurd (beq_iff_eq.mp h) e

theorem look_all {E : Env} {c : UInt64 → UInt64} {f : UInt64 → V} (hf : ∀ x, (f x).sat E (c x)) :
    ∀ l : List (UInt64 × V), l.all (fun p => (f p.1).le p.2) = true → ∀ x, (look l x).sat E (c x)
  | [], _, _ => True.intro
  | (b, v) :: l, h, x => by
    rw [List.all_cons, Bool.and_eq_true] at h
    unfold look
    split
    · rename_i e; subst e; exact V.le_sat h.1 (hf _)
    · exact look_all hf l h.2 x

theorem AS.le_cov {E : Env} {a b : AS} (h : a.le b = true) {m : A} (c : Cov E a m) :
    Cov E b m ∧ (b.ret = true → a.ret = true) := by
  simp only [AS.le, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨c.rip.trans h1, c.sp.trans h2, V.le_sat h3 c.ax, V.le_sat h4 c.cx, V.le_sat h5 c.si, ?_,
    look_all c.cells _ h8, c.pml4⟩, fun hr => by rw [hr] at h7; simpa using h7⟩
  intro z hz
  rw [hz] at h6
  exact c.zf z (by simpa using h6)

/-! ## The closed set -/

def Tree.In (t : Tree) (a : AS) : Prop := ∃ k, a ∈ t.at 12 k

/-- Some member covers it. -/
def Tree.Cvd (t : Tree) (b : AS) : Prop := ∃ c, t.In c ∧ ∀ E m, Cov E b m → Cov E c m ∧ (c.ret = true → b.ret = true)

theorem Tree.at_leaf (f k : Nat) : Tree.leaf.at f k = [] := by cases f <;> rfl

theorem Tree.mem_ins {a b : AS} : ∀ (f k j : Nat) (t : Tree), b ∈ (t.ins a f k).at f j → b = a ∨ b ∈ t.at f j := by
  intro f
  induction f with
  | zero => intro k j t h; cases t <;> simpa [Tree.ins, Tree.at] using h
  | succ f ih =>
    intro k j t h
    cases t with
    | leaf =>
      simp only [Tree.ins] at h
      split at h
      · simp only [Tree.at] at h
        split at h
        · exact .inl (by simpa using h)
        · split at h <;> cases h
      · split at h <;> simp only [Tree.at] at h <;> split at h <;> try (cases h; done)
        all_goals split at h <;> first
          | (cases h; done)
          | (rcases ih _ _ _ h with r | r
             · exact .inl r
             · rw [Tree.at_leaf] at r; cases r)
    | node l v r =>
      simp only [Tree.ins] at h
      simp only [Tree.at]
      split at h
      · simp only [Tree.at] at h
        split at h
        · rename_i hj; rw [ite_eq_left hj]; simpa using h
        · rename_i hj; rw [ite_eq_right hj]; exact .inr h
      · split at h <;> simp only [Tree.at] at h <;> split at h
        all_goals first
          | (rename_i hj; rw [ite_eq_left hj]; exact .inr h)
          | (rename_i hj; rw [ite_eq_right hj]
             split at h
             · rename_i h2; rw [ite_eq_left h2]; first | exact ih _ _ _ h | exact .inr h
             · rename_i h2; rw [ite_eq_right h2]; first | exact ih _ _ _ h | exact .inr h)

theorem Tree.ins_mem {a b : AS} : ∀ (f k j : Nat) (t : Tree), b ∈ t.at f j → b ∈ (t.ins a f k).at f j := by
  intro f
  induction f with
  | zero => intro k j t h; cases t <;> simp_all [Tree.ins, Tree.at]
  | succ f ih =>
    intro k j t h
    cases t with
    | leaf => rw [Tree.at_leaf] at h; cases h
    | node l v r =>
      simp only [Tree.at] at h
      simp only [Tree.ins]
      split
      · simp only [Tree.at]
        split
        · rename_i hj; rw [ite_eq_left hj] at h; exact List.mem_cons_of_mem _ h
        · rename_i hj; rw [ite_eq_right hj] at h; exact h
      · split <;> simp only [Tree.at] <;> split
        all_goals first
          | (rename_i hj; rw [ite_eq_left hj] at h; exact h)
          | (rename_i hj; rw [ite_eq_right hj] at h
             split
             · rename_i h2; rw [ite_eq_left h2] at h; first | exact ih _ _ _ h | exact h
             · rename_i h2; rw [ite_eq_right h2] at h; first | exact ih _ _ _ h | exact h)

theorem Tree.ins_self (a : AS) : ∀ (f k : Nat) (t : Tree), a ∈ (t.ins a f k).at f k := by
  intro f
  induction f with
  | zero => intro k t; cases t <;> simp [Tree.ins, Tree.at]
  | succ f ih =>
    intro k t
    cases t <;> simp only [Tree.ins] <;> split
    all_goals first
      | (rename_i hk; simp [Tree.at, hk]; done)
      | (rename_i hk; split <;> rename_i h2 <;> simp only [Tree.at, hk, h2, ↓reduceIte] <;> exact ih _ _)

/-- Every member's successors are known, and are covered or still to do. -/
def Inv (t : Tree) (todo : List AS) : Prop :=
  ∀ a, t.In a → ∃ l, astep a = some l ∧ ∀ b ∈ l, t.Cvd b ∨ b ∈ todo

theorem Tree.has_cvd {t : Tree} {a : AS} (h : t.has a = true) : t.Cvd a := by
  obtain ⟨b, hb, hl⟩ := List.any_eq_true.mp h
  exact ⟨b, ⟨_, hb⟩, fun _ _ c => AS.le_cov hl c⟩

/-- `follow` found a closed set: one that holds what `t` did and covers all of `todo`. -/
theorem closed_of_run : ∀ (f : Nat) (todo : List AS) (t : Tree), follow f todo t = true → Inv t todo →
    ∃ t', Inv t' [] ∧ (∀ a, t.In a → t'.In a) ∧ ∀ a ∈ todo, t'.Cvd a := by
  intro f
  induction f with
  | zero =>
    intro todo t h hi
    cases todo with
    | nil => exact ⟨t, hi, fun _ h => h, fun _ h => nomatch h⟩
    | cons => cases h
  | succ f ih =>
    intro todo t h hi
    cases todo with
    | nil => exact ⟨t, hi, fun _ h => h, fun _ h => nomatch h⟩
    | cons a todo =>
      simp only [follow] at h
      split at h
      · rename_i hc
        obtain ⟨t', i', s, c⟩ := ih todo t h (fun x hx => by
          obtain ⟨l, e, hl⟩ := hi x hx
          refine ⟨l, e, fun b hb => ?_⟩
          rcases hl b hb with g | g
          · exact .inl g
          · rcases List.mem_cons.mp g with rfl | g
            · exact .inl (Tree.has_cvd hc)
            · exact .inr g)
        refine ⟨t', i', s, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨b, hb, g⟩ := Tree.has_cvd hc; exact ⟨b, s _ hb, g⟩
        · exact c x hx
      · split at h
        · rename_i l e
          have self : (t.ins a 12 a.key).In a := ⟨a.key, Tree.ins_self a 12 _ t⟩
          have up : ∀ x, t.In x → (t.ins a 12 a.key).In x := fun x ⟨j, hj⟩ => ⟨j, Tree.ins_mem 12 _ _ t hj⟩
          obtain ⟨t', i', s, c⟩ := ih (l ++ todo) (t.ins a 12 a.key) h (fun x ⟨j, hj⟩ => by
            rcases Tree.mem_ins 12 _ _ t hj with rfl | hj
            · exact ⟨l, e, fun b hb => .inr (List.mem_append_left _ hb)⟩
            · obtain ⟨l', e', hl⟩ := hi x ⟨j, hj⟩
              refine ⟨l', e', fun b hb => ?_⟩
              rcases hl b hb with ⟨d, hd, g⟩ | g
              · exact .inl ⟨d, up _ hd, g⟩
              · rcases List.mem_cons.mp g with rfl | g
                · exact .inl ⟨b, self, fun _ _ c => ⟨c, id⟩⟩
                · exact .inr (List.mem_append_right _ g))
          refine ⟨t', i', fun x hx => s x (up x hx), fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨x, s _ self, fun _ _ c => ⟨c, id⟩⟩
          · exact c x (List.mem_append_right _ hx)
        · cases h

/-! ## Delivery -/

theorem cov0 {E : Env} {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (n : Nat) (s : UInt64) :
    Cov E { rip := m.rip, sp := s } ({ m with n := n }.set 4 s) :=
  ⟨rfl, by simp [A.set], True.intro, True.intro, True.intro, fun _ e => (nomatch e), fun _ => True.intro, hp⟩

theorem apush_ok {a : AS} {v : V} (h : okCell (a.sp - 8) = true) :
    apush a v = some { a with sp := a.sp - 8, cells := put a.cells (a.sp - 8) v } := by
  unfold apush awr; dsimp only; rw [ite_eq_left h]

theorem put_top (x : UInt64) : put [] x .top = [] := rfl

theorem put_put {x y : UInt64} (h : x ≠ y) (w : V) : put (put [] x w) y .top = put [] x w := by
  unfold put; dsimp only [List.filter_nil]
  by_cases hw : w = .top
  · rw [ite_eq_left hw]; rfl
  · rw [ite_eq_right hw, ite_eq_left rfl]; simp [h]

/-- Delivery puts the frame on the gate's stack; `w` is what is known of the address it interrupts. -/
theorem deliver_cov {E : Env} {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (v : Nat) (err : Option UInt64)
    (w : V) (hw : w.sat E m.rip) (r : Bool) :
    ∃ m', deliver E m v err = some m' ∧ Same m m' ∧
      Cov E { rip := (gate v).1, sp := istTop (gate v).2 - (if err.isSome then 48 else 40),
              cells := put [] (istTop (gate v).2 - 40) w, ret := r } m' := by
  have key : ∀ T : UInt64, T = 0x71000 ∨ T = 0x70800 →
      ∃ b5 b6, (apush { rip := m.rip, sp := T } .top).bind (fun b => (apush b .top).bind fun b => (apush b .top).bind fun b =>
        (apush b .top).bind fun b => apush b w) = some b5 ∧ b5 = { rip := m.rip, sp := T - 40, cells := put [] (T - 40) w } ∧
        apush b5 .top = some b6 ∧ b6 = { rip := m.rip, sp := T - 48, cells := put [] (T - 40) w } := by
    intro T hT
    have ok : ∀ d : UInt64, d = 8 ∨ d = 16 ∨ d = 24 ∨ d = 32 ∨ d = 40 ∨ d = 48 → okCell (T - d) = true := by
      rcases hT with rfl | rfl <;> (rintro d (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)
    have ne : T - 40 ≠ T - 48 := by rcases hT with rfl | rfl <;> decide
    have st : ∀ (c : List (UInt64 × V)) (s d : UInt64) (u : V), s - 8 = T - d → okCell (T - d) = true →
        apush { rip := m.rip, sp := s, cells := c } u = some { rip := m.rip, sp := T - d, cells := put c (T - d) u } := by
      intro c s d u e o
      rw [apush_ok (a := { rip := m.rip, sp := s, cells := c }) (by rw [e]; exact o)]
      show some ({ rip := m.rip, sp := s - 8, cells := put c (s - 8) u } : AS) = _
      rw [e]
    have e16 : T - 8 - 8 = T - 16 := by rcases hT with rfl | rfl <;> decide
    have e24 : T - 16 - 8 = T - 24 := by rcases hT with rfl | rfl <;> decide
    have e32 : T - 24 - 8 = T - 32 := by rcases hT with rfl | rfl <;> decide
    have e40 : T - 32 - 8 = T - 40 := by rcases hT with rfl | rfl <;> decide
    have e48 : T - 40 - 8 = T - 48 := by rcases hT with rfl | rfl <;> decide
    refine ⟨_, _, ?_, rfl, ?_, rfl⟩
    · rw [st [] T 8 .top rfl (ok 8 (by simp)), Option.bind_some, put_top, st [] _ 16 .top e16 (ok 16 (by simp)),
        Option.bind_some, put_top, st [] _ 24 .top e24 (ok 24 (by simp)), Option.bind_some, put_top,
        st [] _ 32 .top e32 (ok 32 (by simp)), Option.bind_some, put_top, st [] _ 40 w e40 (ok 40 (by simp))]
    · rw [st _ _ 48 .top e48 (ok 48 (by simp)), put_put ne]
  have hT : istTop (gate v).2 = 0x71000 ∨ istTop (gate v).2 = 0x70800 := by unfold istTop; split <;> simp
  unfold deliver
  dsimp only
  generalize istTop (gate v).2 = T at hT ⊢
  obtain ⟨b5, b6, h5, e5, h6, e6⟩ := key T hT
  obtain ⟨b1, p1, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨b2, p2, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨b3, p3, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨b4, p4, p5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨m1, q1, c1, s1⟩ := push_sound (cov0 (E := E) hp (m.n + 3) T) p1 (y := E.any m.n) True.intro
  obtain ⟨m2, q2, c2, s2⟩ := push_sound c1 p2 (y := m.reg 4) True.intro
  obtain ⟨m3, q3, c3, s3⟩ := push_sound c2 p3 (y := flagsWord m (E.any (m.n + 1))) True.intro
  obtain ⟨m4, q4, c4, s4⟩ := push_sound c3 p4 (y := E.any (m.n + 2)) True.intro
  obtain ⟨m5, q5, c5, s5⟩ := push_sound c4 p5 hw
  have s : Same m m5 := fun x hx => (s5 x hx).trans ((s4 x hx).trans ((s3 x hx).trans ((s2 x hx).trans (s1 x hx))))
  simp only [q1, Option.bind_some, q2, q3, q4, q5]
  cases err with
  | none =>
    subst e5
    exact ⟨_, rfl, s, { c5 with rip := rfl }⟩
  | some e =>
    obtain ⟨m6, q6, c6, s6⟩ := push_sound c5 h6 (y := e) True.intro
    subst e6
    simp only [q6, Option.map_some]
    exact ⟨_, rfl, s.trans s6, { c6 with rip := rfl }⟩

end Snpfw.Fwl.Asm
