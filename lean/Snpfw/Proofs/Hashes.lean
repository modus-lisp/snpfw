import Snpfw.Lib
import Snpfw.Gen.Hashes
import Snpfw.Spec.SevHashes
import Snpfw.Proofs.Sha256

/-!
# `hashes.fw` accepts a blob exactly when the SEV hashes table says it should

The statement to review is `verify_blob_correct` at the bottom.
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.Hashes
open Snpfw Snpfw.Gen.Hashes Snpfw.Spec

/-! ## Small arithmetic -/

theorem toNat_ofNat_small {n : Nat} (h : n < 2^64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)

theorem ofNat_add' (a b : Nat) : UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  rw [UInt64.ofNat_add]

theorem zero_add_ofNat (j : Nat) : (0 : UInt64) + UInt64.ofNat j = UInt64.ofNat j :=
  UInt64.zero_add _

/-! ## "Every byte so far matched" -/

/-- What a compare loop carries after `j` steps: 1 while every step so far has matched. -/
def allE (P : Nat → Prop) [DecidablePred P] (j : Nat) : UInt64 :=
  if ∀ i, i < j → P i then 1 else 0

theorem allE_zero (P : Nat → Prop) [DecidablePred P] : allE P 0 = 1 := by
  simp [allE]

theorem allE_succ (P : Nat → Prop) [DecidablePred P] (j : Nat) :
    allE P (j + 1) = if P j then allE P j else 0 := by
  unfold allE
  by_cases hj : P j
  · simp only [hj, ↓reduceIte]
    congr 1
    exact propext ⟨fun h i hi => h i (by omega),
      fun h i hi => if e : i = j then e ▸ hj else h i (by omega)⟩
  · simp only [hj, ↓reduceIte]
    simp only [show ¬ (∀ i, i < j + 1 → P i) from fun h => hj (h j (by omega)), ↓reduceIte]

theorem allE_eq_one (P : Nat → Prop) [DecidablePred P] (j : Nat) :
    allE P j = 1 ↔ ∀ i, i < j → P i := by
  unfold allE; split <;> simp_all

/-- A compare loop: `step j` answers 1 or 0 for byte `j`; the loop is `allE`. -/
theorem compare_loop (R : Frame) (n : Nat) (f : UInt64 → UInt64 → M UInt64)
    (P : Nat → Prop) [DecidablePred P]
    (hf : ∀ j v, j < n → Ret R (f (UInt64.ofNat j) v) (if P j then v else 0)) :
    Ret R (forFold.loop f n 0 1) (allE P n) := by
  have h := Ret.foldSeq R f (allE P) n 0 0 fun j hj => by
    rw [zero_add_ofNat, Nat.zero_add, allE_succ]
    exact hf j _ hj
  rw [allE_zero, Nat.zero_add] at h
  exact h

/-! ## The leaf procedures -/

theorem guid_at_ret (R : Frame) (p gi : UInt64)
    (hp : ∀ j, j < 16 → R.shared (p + UInt64.ofNat j) = false) :
    Ret R (guid_at p gi)
      (allE (fun j => (R.mem (p + UInt64.ofNat j)).toUInt64 =
        guids.getD ((gi <<< 4) + UInt64.ofNat j).toNat 0) 16) := by
  rw [guid_at, forFold]
  simp only [UInt64.reduceToNat, Nat.sub_zero]
  refine compare_loop R 16 _ _ fun j v hj => ?_
  unfold guid_at.fold1
  refine Ret.bind (Ret.load8 R _ (hp j hj)) ?_
  by_cases e : (R.mem (p + UInt64.ofNat j)).toUInt64 = guids.getD ((gi <<< 4) + UInt64.ofNat j).toNat 0
  · simp only [e, beq_self_eq_true, ↓reduceIte]; exact Ret.pure R _
  · simp only [e, ↓reduceIte, beq_iff_eq]; exact Ret.pure R _

theorem bytes_eq_ret (R : Frame) (a b n : UInt64)
    (ha : ∀ j, j < n.toNat → R.shared (a + UInt64.ofNat j) = false)
    (hb : ∀ j, j < n.toNat → R.shared (b + UInt64.ofNat j) = false) :
    Ret R (bytes_eq a b n)
      (allE (fun j => R.mem (a + UInt64.ofNat j) = R.mem (b + UInt64.ofNat j)) n.toNat) := by
  rw [bytes_eq, forFold]
  simp only [UInt64.toNat_zero, Nat.sub_zero]
  refine compare_loop R n.toNat _
    (fun j => R.mem (a + UInt64.ofNat j) = R.mem (b + UInt64.ofNat j)) fun j v hj => ?_
  unfold bytes_eq.fold1
  refine Ret.bind (Ret.load8 R _ (ha j hj)) (Ret.bind (Ret.load8 R _ (hb j hj)) ?_)
  by_cases e : R.mem (a + UInt64.ofNat j) = R.mem (b + UInt64.ofNat j)
  · simp only [e, beq_self_eq_true, ↓reduceIte]; exact Ret.pure R _
  · have : (R.mem (a + UInt64.ofNat j)).toUInt64 ≠ (R.mem (b + UInt64.ofNat j)).toUInt64 :=
      fun h => e (UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat h))
    simp only [e, this, ↓reduceIte, beq_iff_eq]; exact Ret.pure R _

theorem load16_val (x y : UInt8) :
    x.toUInt64 ||| y.toUInt64 <<< 8 = UInt64.ofNat (x.toNat + 256 * y.toNat) := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [toNat_ofNat_small (by omega), UInt64.toNat_or, UInt64.toNat_shiftLeft]
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  have e := Nat.shiftLeft_add_eq_or_of_lt (i := 8) hx y.toNat
  rw [Nat.shiftLeft_eq] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← e]; omega

theorem load16_ret (R : Frame) (a : UInt64) (h0 : R.shared a = false)
    (h1 : R.shared (a + 1) = false) :
    Ret R (load16 a) (UInt64.ofNat ((R.mem a).toNat + 256 * (R.mem (a + 1)).toNat)) := by
  unfold load16
  exact Ret.bind (Ret.load8 R _ h0) (Ret.bind (Ret.load8 R _ h1)
    ((Ret.pure R _).of_eq (load16_val _ _)))

/-! ## The table's bytes, and the GUIDs -/

/-- The `area` bytes of memory at `tbl`: what the specification calls the table's area. -/
def areaOf (R : Frame) (tbl area : UInt64) : List UInt8 :=
  (List.range area.toNat).map fun i => R.mem (tbl + UInt64.ofNat i)

theorem areaOf_length (R : Frame) (tbl area : UInt64) : (areaOf R tbl area).length = area.toNat := by
  simp [areaOf]

theorem areaOf_getD (R : Frame) (tbl area : UInt64) (i : Nat) (h : i < area.toNat) :
    (areaOf R tbl area).getD i 0 = R.mem (tbl + UInt64.ofNat i) := by
  simp [areaOf, List.getD_eq_getElem?_getD, h]

theorem slice_eq (A : List UInt8) (i n : Nat) (h : i + n ≤ A.length) :
    SevHashes.slice A i n = (List.range n).map fun j => A.getD (i + j) 0 := by
  apply List.ext_getElem
  · simp [SevHashes.slice]; omega
  · intro j h1 h2
    simp only [SevHashes.slice, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp at h2; omega)]; rfl

/-- The firmware's GUID table, in its index order: kernel, initrd, command line, table. -/
def guidList : List UInt8 :=
  SevHashes.kernelGuid ++ SevHashes.initrdGuid ++ SevHashes.cmdlineGuid ++ SevHashes.tableGuid

/-- The GUID the firmware means by index `gi`. -/
def entryGuid (gi : Nat) : List UInt8 := SevHashes.slice guidList (16 * gi) 16

theorem entryGuid_names : entryGuid 0 = SevHashes.kernelGuid ∧ entryGuid 1 = SevHashes.initrdGuid ∧
    entryGuid 2 = SevHashes.cmdlineGuid ∧ entryGuid 3 = SevHashes.tableGuid := by decide

theorem guids_L : ∀ k, k < 64 → guids.getD k 0 = (guidList.getD k 0).toUInt64 := by decide

theorem guidList_length : guidList.length = 64 := by decide

/-- `guid-at` at offset `off` of the area answers 1 exactly when the 16 bytes there are the GUID. -/
theorem guid_at_spec (R : Frame) (tbl area : UInt64) (off gi : Nat) (hgi : gi < 4)
    (hoff : off + 16 ≤ area.toNat) :
    allE (fun j => (R.mem (tbl + UInt64.ofNat off + UInt64.ofNat j)).toUInt64 =
        guids.getD ((UInt64.ofNat gi <<< 4) + UInt64.ofNat j).toNat 0) 16 = 1 ↔
      SevHashes.slice (areaOf R tbl area) off 16 = entryGuid gi := by
  rw [allE_eq_one, slice_eq _ _ _ (by rw [areaOf_length]; omega), entryGuid,
    slice_eq _ _ _ (by rw [guidList_length]; omega), List.map_inj_left]
  simp only [List.mem_range]
  apply forall_congr'; intro j; apply imp_congr_right; intro hj
  have hidx : ((UInt64.ofNat gi <<< 4) + UInt64.ofNat j).toNat = 16 * gi + j := by
    simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, toNat_ofNat_small (by omega : gi < 2^64),
      toNat_ofNat_small (by omega : j < 2^64), UInt64.reduceToNat, Nat.shiftLeft_eq,
      Nat.reduceMod, Nat.reducePow]
    omega
  rw [hidx, guids_L _ (by omega), areaOf_getD _ _ _ _ (by omega), UInt64.add_assoc, ofNat_add']
  constructor
  · intro h; exact UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat h)
  · intro h; rw [h]

/-! ## One step of the walk -/

/-- One step of the walk over a table `t` bytes long, with the offset and the state as
numbers (0 looking, 1 found, 2 stopped). -/
def stepN (A : List UInt8) (t : Nat) (g : List UInt8) (os : Nat × Nat) : Nat × Nat :=
  if 0 < os.2 then os
  else if t < os.1 + 18 then (os.1, 2)
  else if SevHashes.u16 A (os.1 + 16) < 18 ∨ t - os.1 < SevHashes.u16 A (os.1 + 16) then (os.1, 2)
  else if SevHashes.slice A os.1 16 = g then
    (if SevHashes.u16 A (os.1 + 16) = 50 then (os.1, 1) else (os.1, 2))
  else (os.1 + SevHashes.u16 A (os.1 + 16), 0)

def lift (os : Nat × Nat) : UInt64 × UInt64 := (UInt64.ofNat os.1, UInt64.ofNat os.2)

/-- What every state of the walk satisfies. -/
def Inv (t : Nat) (os : Nat × Nat) : Prop :=
  os.1 ≤ t ∧ os.2 ≤ 2 ∧ (os.2 = 1 → os.1 + 50 ≤ t)

theorem stepN_inv (A : List UInt8) (t : Nat) (g : List UInt8) (os : Nat × Nat) (h : Inv t os) :
    Inv t (stepN A t g os) := by
  obtain ⟨o, s⟩ := os
  unfold stepN Inv at *
  simp only at *
  split
  · exact h
  split
  · omega
  split
  · omega
  split
  · split <;> simp_all <;> omega
  · simp only; omega

def TablePrivate (R : Frame) (tbl area : UInt64) : Prop :=
  ∀ i, i < area.toNat → R.shared (tbl + UInt64.ofNat i) = false

theorem u16_area (R : Frame) (tbl area : UInt64) (i : Nat) (h : i + 1 < area.toNat) :
    SevHashes.u16 (areaOf R tbl area) i =
      (R.mem (tbl + UInt64.ofNat i)).toNat + 256 * (R.mem (tbl + UInt64.ofNat i + 1)).toNat := by
  unfold SevHashes.u16
  rw [areaOf_getD _ _ _ _ (by omega), areaOf_getD _ _ _ _ h, ← ofNat_add', UInt64.add_assoc]; rfl

theorem u16_lt (A : List UInt8) (i : Nat) : SevHashes.u16 A i < 65536 := by
  unfold SevHashes.u16
  have := (A.getD i 0).toNat_lt; have := (A.getD (i + 1) 0).toNat_lt
  omega

theorem step_ret (R : Frame) (tbl area i : UInt64) (gi t : Nat) (os : Nat × Nat) (hgi : gi < 3)
    (ht : t ≤ area.toNat) (ht16 : t < 65536) (hpriv : TablePrivate R tbl area) (hinv : Inv t os) :
    Ret R (find_hash.fold1 tbl area (UInt64.ofNat gi) (UInt64.ofNat t) i (lift os))
      (lift (stepN (areaOf R tbl area) t (entryGuid gi) os)) := by
  obtain ⟨o, s⟩ := os
  obtain ⟨ho, hs, -⟩ := hinv
  simp only at ho hs
  have eo : (UInt64.ofNat o).toNat = o := toNat_ofNat_small (by omega)
  have es : (UInt64.ofNat s).toNat = s := toNat_ofNat_small (by omega)
  have et : (UInt64.ofNat t).toNat = t := toNat_ofNat_small (by omega)
  unfold find_hash.fold1 lift stepN
  simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, eo, es, et, UInt64.reduceToNat]
  by_cases h1 : 0 < s
  · simp only [h1, decide_true, ↓reduceIte]; exact Ret.pure R _
  simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : t < o + 18
  · simp only [Nat.mod_eq_of_lt (by omega : o + 18 < 2^64), h2, decide_true, ↓reduceIte]
    exact Ret.pure R _
  simp only [Nat.mod_eq_of_lt (by omega : o + 18 < 2^64), h2, decide_false, Bool.false_eq_true,
    ↓reduceIte]
  -- the entry's length
  have hl : Ret R (load16 (tbl + (UInt64.ofNat o + 16)))
      (UInt64.ofNat (SevHashes.u16 (areaOf R tbl area) (o + 16))) := by
    have ea : tbl + (UInt64.ofNat o + 16) = tbl + UInt64.ofNat (o + 16) := by
      rw [← ofNat_add']; rfl
    rw [ea, u16_area _ _ _ _ (by omega)]
    exact load16_ret R _ (hpriv _ (by omega)) (by
      rw [UInt64.add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ofNat_add']
      exact hpriv _ (by omega))
  refine Ret.bind hl ?_
  generalize he : SevHashes.u16 (areaOf R tbl area) (o + 16) = e
  have he16 : e < 65536 := he ▸ u16_lt _ _
  have ee : (UInt64.ofNat e).toNat = e := toNat_ofNat_small (by omega)
  have esub : (UInt64.ofNat t - UInt64.ofNat o).toNat = t - o := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [eo, et]; omega)), eo, et]
  simp only [ee, esub]
  by_cases h3 : e < 18 ∨ t - o < e
  · have d : (decide (e < 18) || decide (t - o < e)) = true := by simp; omega
    simp only [d, h3, ↓reduceIte]; exact Ret.pure R _
  have d : (decide (e < 18) || decide (t - o < e)) = false := by simp; omega
  simp only [d, h3, ↓reduceIte, Bool.false_eq_true]
  refine Ret.bind (guid_at_ret R _ _ fun j hj => ?_) ?_
  · rw [UInt64.add_assoc, ofNat_add']; exact hpriv _ (by omega)
  have hg := guid_at_spec R tbl area o gi (by omega) (by omega)
  by_cases h4 : SevHashes.slice (areaOf R tbl area) o 16 = entryGuid gi
  · rw [hg.mpr h4]
    simp only [h4, beq_self_eq_true, ↓reduceIte]
    by_cases h5 : e = 50
    · subst h5; simp only [↓reduceIte]; exact Ret.pure R _
    · have : (UInt64.ofNat e == 50) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply h5; have := congrArg UInt64.toNat h; rw [ee] at this; simpa using this
      simp only [this, h5, ↓reduceIte, Bool.false_eq_true]; exact Ret.pure R _
  · have : (allE (fun j => (R.mem (tbl + UInt64.ofNat o + UInt64.ofNat j)).toUInt64 =
        guids.getD ((UInt64.ofNat gi <<< 4) + UInt64.ofNat j).toNat 0) 16 == 1) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => h4 (hg.mp h)
    simp only [this, h4, ↓reduceIte, Bool.false_eq_true, ofNat_add']
    exact Ret.pure R _

/-! ## The walk is the specification's `find` -/

/-- `f` applied `n` times, the last application outermost (as a loop runs). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_front {α : Type} (f : α → α) (n : Nat) (x : α) : iter f (n + 1) x = iter f n (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter, ih]; rfl

theorem iter_inv (A : List UInt8) (t : Nat) (g : List UInt8) (n : Nat) (x : Nat × Nat)
    (h : Inv t x) : Inv t (iter (stepN A t g) n x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact stepN_inv A t g _ ih

theorem iter_stopped (A : List UInt8) (t : Nat) (g : List UInt8) (n o s : Nat) (hs : 0 < s) :
    iter (stepN A t g) n (o, s) = (o, s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih]; simp [stepN, hs]

/-- The walk's verdict: the digest's offset if it found the entry. -/
def res (os : Nat × Nat) : Option Nat := if os.2 = 1 then some (os.1 + 18) else none

theorem walk_find (A : List UInt8) (t : Nat) (g : List UInt8) :
    ∀ n o, o ≤ t → t - o < n → res (iter (stepN A t g) n (o, 0)) = SevHashes.find A t g o := by
  intro n
  induction n with
  | zero => intro o _ h; omega
  | succ n ih =>
    intro o ho hn
    rw [iter_front, SevHashes.find]
    have st2 : ∀ y, stepN A t g (o, 0) = (o, 2) → res (iter (stepN A t g) n (stepN A t g (o, 0))) = y →
        y = none := by
      intro y e hy; rw [e, iter_stopped _ _ _ _ _ _ (by decide)] at hy; rw [← hy]; rfl
    by_cases h1 : t < o + 18
    · simp only [h1, ↓reduceIte]
      exact st2 _ (by simp [stepN, h1]) rfl
    simp only [h1, ↓reduceIte]
    by_cases h2 : SevHashes.u16 A (o + 16) < 18 ∨ t - o < SevHashes.u16 A (o + 16)
    · simp only [h2, ↓reduceIte]
      exact st2 _ (by simp [stepN, h1, h2]) rfl
    simp only [h2, ↓reduceIte]
    by_cases h3 : SevHashes.slice A o 16 = g
    · simp only [h3, ↓reduceIte]
      by_cases h4 : SevHashes.u16 A (o + 16) = 50
      · rw [show stepN A t g (o, 0) = (o, 1) by simp [stepN, h1, h3, h4]; omega,
          iter_stopped _ _ _ _ _ _ (by decide)]
        simp [res, h4]
      · simp only [h4, ↓reduceIte]
        exact st2 _ (by simp [stepN, h1, h2, h3, h4]) rfl
    · simp only [h3, ↓reduceIte]
      rw [show stepN A t g (o, 0) = (o + SevHashes.u16 A (o + 16), 0) by simp [stepN, h1, h2, h3]]
      exact ih _ (by omega) (by omega)

theorem find_bound (A : List UInt8) (t : Nat) (g : List UInt8) (h : Nat) (ht : 18 ≤ t)
    (hf : SevHashes.find A t g 18 = some h) : h + 32 ≤ t := by
  rw [← walk_find A t g t 18 ht (by omega)] at hf
  have hi := iter_inv A t g t (18, 0) ⟨ht, by decide, by simp⟩
  revert hf hi
  generalize iter (stepN A t g) t (18, 0) = x
  obtain ⟨o, s⟩ := x
  unfold res Inv
  simp only
  split
  · intro hf ⟨_, _, h1⟩; cases hf; have := h1 (by assumption); omega
  · intro hf; cases hf

theorem digestAt_bound (A : List UInt8) (g : List UInt8) (h : Nat)
    (hd : SevHashes.digestAt A g = some h) : h + 32 ≤ A.length := by
  unfold SevHashes.digestAt at hd
  split at hd
  · simp only at hd
    split at hd
    · cases hd
    · have := find_bound _ _ _ _ (by omega) hd; omega
  · cases hd

/-! ## `find-hash` -/

theorem table_guid_spec (R : Frame) (tbl area : UInt64) (h : 16 ≤ area.toNat) :
    allE (fun j => (R.mem (tbl + UInt64.ofNat j)).toUInt64 =
        guids.getD (((3 : UInt64) <<< 4) + UInt64.ofNat j).toNat 0) 16 = 1 ↔
      SevHashes.slice (areaOf R tbl area) 0 16 = SevHashes.tableGuid := by
  have := guid_at_spec R tbl area 0 3 (by decide) (by omega)
  rw [entryGuid_names.2.2.2] at this
  simp only [UInt64.reduceOfNat, UInt64.add_zero] at this
  exact this

theorem find_hash_spec (R : Frame) (tbl area : UInt64) (gi : Nat) (hgi : gi < 3)
    (harea : 18 ≤ area.toNat) (hpriv : TablePrivate R tbl area) (s : St) (hs : R.holds s) :
    ∃ s', R.holds s' ∧ find_hash tbl area (UInt64.ofNat gi) s =
      match SevHashes.digestAt (areaOf R tbl area) (entryGuid gi) with
      | some h => .ok (tbl + UInt64.ofNat h) s'
      | none => .error 4 s' := by
  obtain ⟨s1, e1, hs1⟩ := guid_at_ret R tbl 3 (fun j hj => hpriv j (by omega)) s hs
  unfold find_hash
  rw [bind_ok e1]
  have hlen := areaOf_length R tbl area
  unfold SevHashes.digestAt
  by_cases hT : SevHashes.slice (areaOf R tbl area) 0 16 = SevHashes.tableGuid
  case neg =>
    have hv : (allE (fun j => (R.mem (tbl + UInt64.ofNat j)).toUInt64 =
        guids.getD (((3 : UInt64) <<< 4) + UInt64.ofNat j).toNat 0) 16 == 1) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun h => hT ((table_guid_spec R tbl area (by omega)).mp h)
    simp only [hv, hT, Bool.not_false, ↓reduceIte]
    exact ⟨s1, hs1, bind_err rfl⟩
  rw [(table_guid_spec R tbl area (by omega)).mpr hT]
  simp only [hT, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- the table's length
  have hl : Ret R (load16 (tbl + 16)) (UInt64.ofNat (SevHashes.u16 (areaOf R tbl area) 16)) := by
    rw [u16_area _ _ _ _ (by omega)]
    exact load16_ret R _ (hpriv 16 (by omega)) (by rw [UInt64.add_assoc]; exact hpriv 17 (by omega))
  obtain ⟨s2, e2, hs2⟩ := hl s1 hs1
  rw [bind_ok e2, hlen]
  have hT16 := u16_lt (areaOf R tbl area) 16
  generalize SevHashes.u16 (areaOf R tbl area) 16 = T at *
  have eT : (UInt64.ofNat T).toNat = T := toNat_ofNat_small (by omega)
  by_cases hb : T < 18 ∨ area.toNat < T
  · have d : (decide (UInt64.ofNat T < 18) || decide (UInt64.ofNat T > area)) = true := by
      simp only [GT.gt, UInt64.lt_iff_toNat_lt, eT, UInt64.reduceToNat]; simp; omega
    simp only [d, hb, ↓reduceIte]
    exact ⟨s2, hs2, bind_err rfl⟩
  have d : (decide (UInt64.ofNat T < 18) || decide (UInt64.ofNat T > area)) = false := by
    simp only [GT.gt, UInt64.lt_iff_toNat_lt, eT, UInt64.reduceToNat]; simp; omega
  simp only [d, hb, ↓reduceIte, Bool.false_eq_true]
  -- the walk
  have hw : Ret R (forFold 0 (UInt64.ofNat T) (18, 0)
      (find_hash.fold1 tbl area (UInt64.ofNat gi) (UInt64.ofNat T)))
      (lift (iter (stepN (areaOf R tbl area) T (entryGuid gi)) T (18, 0))) := by
    unfold forFold
    rw [eT, UInt64.toNat_zero, Nat.sub_zero]
    have h := Ret.foldSeq R (find_hash.fold1 tbl area (UInt64.ofNat gi) (UInt64.ofNat T))
      (fun j => lift (iter (stepN (areaOf R tbl area) T (entryGuid gi)) j (18, 0))) T 0 0
      fun j hj => by
        simp only [Nat.zero_add, iter]
        exact step_ret R tbl area _ gi T _ hgi (by omega) hT16 hpriv
          (iter_inv _ _ _ _ _ ⟨by omega, by decide, by simp⟩)
    simpa [iter, lift] using h
  obtain ⟨s3, e3, hs3⟩ := hw s2 hs2
  rw [bind_ok e3]
  have hf := walk_find (areaOf R tbl area) T (entryGuid gi) T 18 (by omega) (by omega)
  have hi := iter_inv (areaOf R tbl area) T (entryGuid gi) T (18, 0) ⟨by omega, by decide, by simp⟩
  rw [← hf]
  generalize iter (stepN (areaOf R tbl area) T (entryGuid gi)) T (18, 0) = x at *
  obtain ⟨o, st⟩ := x
  obtain ⟨ho, hst, -⟩ := hi
  simp only at ho hst
  unfold lift res
  simp only
  refine ⟨s3, hs3, ?_⟩
  by_cases h1 : st = 1
  · subst h1
    have : (UInt64.ofNat 1 == 1) = true := rfl
    simp only [this, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← ofNat_add']; rfl
  · have : (UInt64.ofNat st == 1) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; apply h1
      have := congrArg UInt64.toNat h; rwa [toNat_ofNat_small (by omega)] at this
    simp only [this, h1, Bool.not_false, ↓reduceIte]
    exact bind_err rfl

/-! ## `verify-blob` -/

theorem getD_map_range {α : Type} (f : Nat → α) (n j : Nat) (d : α) (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

theorem sha256_length (m : List UInt8) : (Spec.Sha256.sha256 m).length = 32 := by
  simp [Spec.Sha256.sha256, Spec.Sha256.be32]

/-- **The statement to review.**  Let `tbl` hold the table area (`area` bytes, at least 18, the
size the firmware image reserves), `src` the blob (`len` bytes), and `dig` 32 bytes of scratch,
all private, with the scratch outside the table.  Then `verify_blob` returns (with 0) exactly
when the specification accepts the blob for GUID `gi` (kernel, initrd or command line); every
other run stops.
-/
theorem verify_blob_correct (tbl area gi src len dig : UInt64) (s : St)
    (hgi : gi.toNat < 3) (harea : 18 ≤ area.toNat) (hlen : len.toNat < 2^60)
    (htbl : ∀ i, i < area.toNat → s.shared (tbl + UInt64.ofNat i) = false)
    (hsrc : ∀ j, j < len.toNat → s.shared (src + UInt64.ofNat j) = false)
    (hdig : ∀ k, k < 32 → s.shared (dig + UInt64.ofNat k) = false)
    (hdisj : ∀ k i, k < 32 → i < area.toNat → dig + UInt64.ofNat k ≠ tbl + UInt64.ofNat i) :
    (∃ s', verify_blob tbl area gi src len dig s = .ok 0 s') ↔
      SevHashes.accepts ((List.range area.toNat).map fun i => s.mem (tbl + UInt64.ofNat i))
        (entryGuid gi.toNat) ((List.range len.toNat).map fun j => s.mem (src + UInt64.ofNat j)) := by
  let R : Frame := ⟨s.mem, s.shared, s.trace⟩
  change _ ↔ SevHashes.accepts (areaOf R tbl area) _ _
  obtain ⟨s1, hs1, e1⟩ := find_hash_spec R tbl area gi.toNat hgi harea htbl s ⟨rfl, rfl, rfl⟩
  rw [UInt64.ofNat_toNat] at e1
  unfold verify_blob SevHashes.accepts
  generalize hd : SevHashes.digestAt (areaOf R tbl area) (entryGuid gi.toNat) = d at e1
  cases d with
  | none =>
    simp only at e1
    rw [bind_err e1]
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨h, hh, _⟩; cases hh
  | some h =>
    simp only at e1
    have hb := digestAt_bound _ _ _ hd
    rw [areaOf_length] at hb
    rw [bind_ok e1]
    obtain ⟨hm1, hsh1, -⟩ := hs1
    obtain ⟨s2, e2, hset, hkeep, -, hsh2⟩ := Proofs.Sha256.sha256_correct src len dig s1 hlen
      (fun j hj => by rw [hsh1]; exact hsrc j hj)
    rw [bind_ok e2]
    let R2 : Frame := ⟨s2.mem, s2.shared, s2.trace⟩
    obtain ⟨s3, e3, -⟩ := bytes_eq_ret R2 (tbl + UInt64.ofNat h) dig 32
      (fun j hj => by
        simp only [R2, hsh2, hsh1]
        rw [UInt64.add_assoc, ofNat_add']; exact htbl _ (by simp at hj; omega))
      (fun k hk => by simp only [R2, hsh2, hsh1]; exact hdig k (by simpa using hk))
      s2 ⟨rfl, rfl, rfl⟩
    rw [bind_ok e3]
    -- the compare answers 1 exactly when the table's digest is the blob's
    have hcmp : allE (fun j => R2.mem (tbl + UInt64.ofNat h + UInt64.ofNat j) =
          R2.mem (dig + UInt64.ofNat j)) (32 : UInt64).toNat = 1 ↔
        SevHashes.slice (areaOf R tbl area) h 32 =
          Spec.Sha256.sha256 ((List.range len.toNat).map fun j => s.mem (src + UInt64.ofNat j)) := by
      rw [allE_eq_one, slice_eq _ _ _ (by rw [areaOf_length]; omega)]
      constructor
      · intro hall
        apply List.ext_getElem (by rw [sha256_length]; simp)
        intro j h1 h2
        simp only [List.length_map, List.length_range] at h1
        have := hall j (by simpa using h1)
        simp only [R2] at this
        rw [UInt64.add_assoc, ofNat_add', hkeep _ fun k hk e => hdisj k _ hk (by omega) e.symm,
          hset j h1, hm1] at this
        simp only [List.getElem_map, List.getElem_range]
        rw [areaOf_getD _ _ _ _ (by omega), this, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2]; rfl
      · intro heq j hj
        simp only [UInt64.reduceToNat] at hj
        simp only [R2]
        rw [UInt64.add_assoc, ofNat_add', hkeep _ fun k hk e => hdisj k _ hk (by omega) e.symm,
          hset j hj, hm1]
        have := congrArg (fun l => l.getD j 0) heq
        rw [getD_map_range _ _ _ _ hj, areaOf_getD _ _ _ _ (by omega)] at this
        exact this
    by_cases hok : SevHashes.slice (areaOf R tbl area) h 32 =
        Spec.Sha256.sha256 ((List.range len.toNat).map fun j => s.mem (src + UInt64.ofNat j))
    · rw [hcmp.mpr hok]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => ⟨h, rfl, hok⟩, fun _ => ⟨s3, rfl⟩⟩
    · have : (allE (fun j => R2.mem (tbl + UInt64.ofNat h + UInt64.ofNat j) =
          R2.mem (dig + UInt64.ofNat j)) (32 : UInt64).toNat == 1) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hok (hcmp.mp e)
      simp only [this, Bool.not_false, ↓reduceIte]
      constructor
      · rintro ⟨_, e⟩
        rw [bind_err (m := (Prim.fail 5 : M PUnit)) (e := 5) (s1 := s3) rfl] at e; cases e
      · rintro ⟨h', hh, hs⟩; cases hh; exact absurd hs hok

end Snpfw.Proofs.Hashes
