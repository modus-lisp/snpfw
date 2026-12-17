import Snpfw.Halts
import Snpfw.Gen.Rom
import Snpfw.Proofs.Boot
import Snpfw.Proofs.Validate

/-!
# Which bytes each procedure touches

`Acc m A P`: in every run of `m`, returning or stopping, each byte loaded (`A false`) or stored
(`A true`) is one `A` allows; a byte whose page was validated when the run started is on a
validated page when it is touched (nothing on the boot path clears a Validated bit); and a value
returned satisfies `P`.  One lemma per construct, then one per procedure `rom-main` calls, with
the bytes as offsets from its arguments.  `Proofs/RomTouch.lean` puts in the ROM's layout.
-/

set_option maxRecDepth 100000

namespace Snpfw

def Acc {α : Type} (m : M α) (A : Bool → UInt64 → Prop) (P : α → Prop) : Prop := ∀ s,
  (∃ l, (stateOf (m s)).seen = s.seen ++ l ∧
    ∀ a ∈ l, A a.write a.addr ∧ (s.rmp (pageOf a.addr) = true → a.valid = true)) ∧
  (∀ g, s.rmp g = true → (stateOf (m s)).rmp g = true) ∧
  ∀ v s', m s = .ok v s' → P v

/-- `Acc`, nothing said of the value. -/
abbrev Acc1 {α : Type} (m : M α) (A : Bool → UInt64 → Prop) : Prop := Acc m A fun _ => True

variable {A : Bool → UInt64 → Prop}

theorem Acc.mono {α : Type} {m : M α} {P Q : α → Prop} (h : Acc m A P) (hp : ∀ a, P a → Q a) :
    Acc m A Q := fun s => ⟨(h s).1, (h s).2.1, fun v s' e => hp v ((h s).2.2 v s' e)⟩

theorem Acc.wider {α : Type} {B : Bool → UInt64 → Prop} {m : M α} {P : α → Prop} (h : Acc m A P)
    (hab : ∀ w x, A w x → B w x) : Acc m B P := fun s => by
  obtain ⟨⟨l, e, hl⟩, h2⟩ := h s
  exact ⟨⟨l, e, fun a ha => ⟨hab _ _ (hl a ha).1, (hl a ha).2⟩⟩, h2⟩

/-- Touches nothing. -/
theorem Acc.none {α : Type} {m : M α} (h1 : ∀ s, (stateOf (m s)).seen = s.seen)
    (h2 : ∀ s g, s.rmp g = true → (stateOf (m s)).rmp g = true) : Acc1 m A := fun s =>
  ⟨⟨[], by rw [h1]; simp, fun _ h => nomatch h⟩, h2 s, fun _ _ _ => trivial⟩

theorem Acc.pure {α : Type} {P : α → Prop} (a : α) (h : P a) : Acc (Pure.pure a : M α) A P :=
  fun s => ⟨⟨[], by simp [Pure.pure, EStateM.pure, stateOf], fun _ h => nomatch h⟩, fun _ h => h,
    fun v s' e => by cases e; exact h⟩

theorem Acc.fail {α : Type} {P : α → Prop} (n : Nat) : Acc (Prim.fail n : M α) A P :=
  fun s => ⟨⟨[], by simp [Prim.fail, throw, throwThe, MonadExceptOf.throw, EStateM.throw, stateOf],
    fun _ h => nomatch h⟩, fun _ h => h, fun v s' e => by cases e⟩

theorem Acc.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {m : M α} {f : α → M β}
    (hm : Acc m A P) (hf : ∀ a, P a → Acc (f a) A Q) : Acc (m >>= f) A Q := by
  intro s
  obtain ⟨⟨l1, e1, h1⟩, g1, p1⟩ := hm s
  cases h : m s with
  | error c s1 =>
    rw [bind_err h]
    simp only [h, stateOf] at e1 g1
    exact ⟨⟨l1, e1, h1⟩, g1, fun v s' e => by cases e⟩
  | ok a s1 =>
    rw [bind_ok h]
    simp only [h, stateOf] at e1 g1
    obtain ⟨⟨l2, e2, h2⟩, g2, p2⟩ := hf a (p1 a s1 h) s1
    refine ⟨⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x hx => ?_⟩,
      fun g hg => g2 g (g1 g hg), p2⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact ⟨(h2 x hx).1, fun hr => (h2 x hx).2 (g1 _ hr)⟩

theorem Acc.ite {α : Type} {P : α → Prop} (c : Prop) [Decidable c] {a b : M α}
    (ha : c → Acc a A P) (hb : ¬ c → Acc b A P) : Acc (if c then a else b) A P := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

theorem touch_one (s : St) (w : Bool) (a : UInt64) :
    Prim.touch s w a 1 = [⟨a, w, s.rmp (pageOf a)⟩] := by simp [Prim.touch]

theorem Acc.load8 (a : UInt64) (h : A false a) : Acc (Prim.load8 a) A fun v => v.toNat < 256 :=
  fun s => ⟨⟨[⟨a, false, s.rmp (pageOf a)⟩], by simp [Prim.load8, stateOf, touch_one],
    fun x hx => by cases List.mem_singleton.mp hx; exact ⟨h, fun h => h⟩⟩, fun _ h => h,
    fun v s' e => by
      cases e; simp only [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _⟩

theorem Acc.store8 (a v : UInt64) (h : A true a) : Acc1 (Prim.store8 a v) A :=
  fun s => ⟨⟨[⟨a, true, s.rmp (pageOf a)⟩], by simp [Prim.store8, stateOf, touch_one],
    fun x hx => by cases List.mem_singleton.mp hx; exact ⟨h, fun h => h⟩⟩, fun _ h => h,
    fun _ _ _ => trivial⟩

theorem Acc.ioIn (w p : UInt64) : Acc1 (Prim.ioIn w p) A := Acc.none (fun _ => rfl) fun _ _ h => h
theorem Acc.ioOut (w p v : UInt64) : Acc1 (Prim.ioOut w p v) A :=
  Acc.none (fun _ => rfl) fun _ _ h => h
theorem Acc.handover (a b : UInt64) : Acc1 (Prim.handover a b) A :=
  Acc.none (fun _ => rfl) fun _ _ h => h
theorem Acc.vmgexitMsr (r : UInt64) : Acc1 (Prim.vmgexitMsr r) A :=
  Acc.none (fun _ => rfl) fun _ _ h => h
theorem Acc.pvalidate (g : UInt64) : Acc1 (Prim.pvalidate g 0 1) A :=
  Acc.none (fun s => by simp only [Prim.pvalidate]; (repeat' split) <;> rfl) fun s x h => by
    simp only [Prim.pvalidate]
    (repeat' split) <;> first
      | exact h
      | (simp only [stateOf]; split <;> first | rfl | exact h)

/-- `for i from a below b`: each iteration, with `i`'s range known. -/
theorem Acc.forRange (a b : UInt64) (f : UInt64 → M Unit)
    (hf : ∀ k, k < b.toNat - a.toNat → Acc1 (f (a + UInt64.ofNat k)) A) :
    Acc1 (Snpfw.forRange a b f) A := by
  unfold Snpfw.forRange
  generalize b.toNat - a.toNat = n at hf
  induction n generalizing a with
  | zero => exact Acc.pure () trivial
  | succ n ih =>
    refine Acc.bind (by simpa using hf 0 (by omega)) fun _ _ => ih (a + 1) fun k hk => ?_
    have e : a + 1 + UInt64.ofNat k = a + UInt64.ofNat (k + 1) := by
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
    rw [e]; exact hf (k + 1) (by omega)

/-- A `fold` keeps an invariant of what it carries. -/
theorem Acc.forFold {σ : Type} (P : σ → Prop) (a b : UInt64) (x : σ) (f : UInt64 → σ → M σ)
    (hx : P x) (hf : ∀ k y, k < b.toNat - a.toNat → P y → Acc (f (a + UInt64.ofNat k) y) A P) :
    Acc (Snpfw.forFold a b x f) A P := by
  unfold Snpfw.forFold
  generalize b.toNat - a.toNat = n at hf
  induction n generalizing a x with
  | zero => exact Acc.pure x hx
  | succ n ih =>
    refine Acc.bind (by simpa using hf 0 x (by omega) hx) fun y hy => ih (a + 1) y hy
      fun k z hk hz => ?_
    have e : a + 1 + UInt64.ofNat k = a + UInt64.ofNat (k + 1) := by
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
    rw [e]; exact hf (k + 1) z (by omega) hz

/-- One construct that touches no memory, or a branch; loads, stores and loops are left. -/
macro "acc_step" : tactic => `(tactic| first
  | with_reducible exact Acc.pure _ trivial | with_reducible exact Acc.fail _
  | with_reducible exact Acc.ioIn _ _ | with_reducible exact Acc.ioOut _ _ _
  | with_reducible exact Acc.handover _ _ | with_reducible exact Acc.vmgexitMsr _
  | with_reducible exact Acc.pvalidate _
  | with_reducible refine Acc.bind (P := fun _ => True) ?_ fun _ _ => ?_
  | with_reducible refine Acc.ite _ (fun _ => ?_) (fun _ => ?_)
  | (dsimp only))

end Snpfw

namespace Snpfw.Proofs.Touch
open Snpfw Snpfw.Gen.Validate Snpfw.Gen.Fwcfg Snpfw.Gen.Sha256 Snpfw.Gen.Hashes
  Snpfw.Gen.Linux Snpfw.Gen.Boot Snpfw.Gen.Rom Snpfw.Proofs.Hashes Snpfw.Proofs.Boot

variable {A : Bool → UInt64 → Prop}

/-- `A` allows the `n` bytes at `a`. -/
def Ok (A : Bool → UInt64 → Prop) (w : Bool) (a : UInt64) (n : Nat) : Prop :=
  ∀ k, k < n → A w (a + UInt64.ofNat k)

theorem Ok.sub {w : Bool} {a : UInt64} {n : Nat} (h : Ok A w a n) (b : UInt64) (m : Nat)
    (hb : b.toNat + m ≤ n) : Ok A w (a + b) m := fun k hk => by
  have := h (b.toNat + k) (by omega)
  rwa [← ofNat_add', UInt64.ofNat_toNat, ← UInt64.add_assoc] at this

theorem Ok.at {w : Bool} {a : UInt64} {n : Nat} (h : Ok A w a n) (b : UInt64) (hb : b.toNat < n) :
    A w (a + b) := by
  have := h b.toNat hb
  rwa [UInt64.ofNat_toNat] at this

theorem Ok.zero {w : Bool} {a : UInt64} {n : Nat} (h : Ok A w a n) (hn : 0 < n) : A w a := by
  simpa using h 0 hn

theorem Ok.le {w : Bool} {a : UInt64} {n m : Nat} (h : Ok A w a n) (hm : m ≤ n) : Ok A w a m :=
  fun k hk => h k (by omega)

/-! ## No memory -/

theorem ghcb_msr_acc (r : UInt64) : Acc1 (ghcb_msr r) A := by
  unfold ghcb_msr; repeat' acc_step

theorem psc_acc (g op : UInt64) : Acc1 (psc g op) A := by
  unfold psc
  repeat' (first | with_reducible exact ghcb_msr_acc _ | acc_step)

theorem validate_pages_acc (b n : UInt64) : Acc1 (validate_pages b n) A := by
  unfold validate_pages
  refine Acc.bind (Acc.forRange _ _ _ fun k _ => ?_) fun _ _ => Acc.pure _ trivial
  unfold validate_pages.loop1
  repeat' (first | with_reducible exact psc_acc _ _ | acc_step)

theorem fwcfg_u32_acc (i : UInt64) : Acc1 (fwcfg_u32 i) A := by
  unfold fwcfg_u32; repeat' acc_step

/-! ## fw_cfg: the descriptor written, the bounce buffer read, the destination written -/

theorem store_be32_acc (a v : UInt64) (h : Ok A true a 4) : Acc1 (store_be32 a v) A := by
  unfold store_be32
  refine Acc.bind (Acc.store8 _ _ (h.zero (by omega))) fun _ _ =>
    Acc.bind (Acc.store8 _ _ (h.at 1 (by decide))) fun _ _ =>
    Acc.bind (Acc.store8 _ _ (h.at 2 (by decide))) fun _ _ =>
    Acc.bind (Acc.store8 _ _ (h.at 3 (by decide))) fun _ _ => Acc.pure _ trivial

theorem fwcfg_dma_acc (desc bounce n : UInt64) (h : Ok A true desc 16) :
    Acc1 (fwcfg_dma desc bounce n) A := by
  unfold fwcfg_dma
  refine Acc.bind (store_be32_acc _ _ (h.le (by omega))) fun _ _ =>
    Acc.bind (store_be32_acc _ _ (h.sub 4 4 (by decide))) fun _ _ =>
    Acc.bind (store_be32_acc _ _ (h.sub 8 4 (by decide))) fun _ _ =>
    Acc.bind (store_be32_acc _ _ (h.sub 0xC 4 (by decide))) fun _ _ => ?_
  repeat' acc_step

theorem fetch_body_acc (item size dst bounce bshift desc c off : UInt64)
    (hoff : off.toNat ≤ size.toNat) (hd : Ok A true dst size.toNat) (hq : Ok A true desc 16)
    (hb : Ok A false bounce ((1 : UInt64) <<< bshift).toNat) :
    Acc (fwcfg_fetch.fold1 item size dst bounce bshift desc c off) A
      (fun o => o.toNat ≤ size.toNat) := by
  unfold fwcfg_fetch.fold1
  have hsub : (size - off).toNat = size.toNat - off.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hoff)
  simp only [ite_pure, pure_bind']
  generalize hn : (if decide (size - off < (1 : UInt64) <<< bshift) = true then size - off
    else (1 : UInt64) <<< bshift) = n
  have hn' : n.toNat ≤ size.toNat - off.toNat ∧ n.toNat ≤ ((1 : UInt64) <<< bshift).toNat := by
    rw [← hn]; split <;> rename_i h <;>
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h <;> omega
  refine Acc.bind (fwcfg_dma_acc desc bounce n hq) fun _ _ => ?_
  refine Acc.bind (Acc.forRange _ _ _ fun k hk => ?_) fun _ _ => ?_
  · unfold fwcfg_fetch.loop2
    simp only [UInt64.toNat_zero, Nat.sub_zero] at hk
    rw [UInt64.zero_add]
    refine Acc.bind (Acc.load8 _ (hb k (by omega))) fun _ _ =>
      Acc.bind (Acc.store8 _ _ ?_) fun _ _ => Acc.pure _ trivial
    rw [← UInt64.add_assoc]
    exact hd.sub off (size.toNat - off.toNat) (by omega) k (by omega)
  · refine Acc.pure _ ?_
    have : (off + n).toNat = off.toNat + n.toNat := by
      rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt
      have := size.toNat_lt; unfold UInt64.size at this; omega
    omega

theorem fwcfg_fetch_acc (item size dst bounce bshift desc : UInt64)
    (hd : Ok A true dst size.toNat) (hq : Ok A true desc 16)
    (hb : Ok A false bounce ((1 : UInt64) <<< bshift).toNat) :
    Acc1 (fwcfg_fetch item size dst bounce bshift desc) A := by
  unfold fwcfg_fetch
  refine Acc.bind (Acc.ioOut _ _ _) fun _ _ => ?_
  refine Acc.bind (Acc.forFold (fun o : UInt64 => o.toNat ≤ size.toNat) _ _ _ _ (by simp)
    fun k off _ h => fetch_body_acc item size dst bounce bshift desc _ off h hd hq hb) fun _ _ => ?_
  repeat' acc_step

/-! ## SHA-256: the message read, the digest written -/

theorem padded_byte_acc (src len plen k : UInt64) (h : Ok A false src len.toNat) :
    Acc1 (padded_byte src len plen k) A := by
  unfold padded_byte
  refine Acc.ite _ (fun hk => ?_) fun _ => ?_
  · simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hk
    exact Acc.bind (Acc.load8 _ (h.at k hk)) fun _ _ => Acc.pure _ trivial
  · repeat' acc_step

theorem padded_word_acc (src len plen k : UInt64) (h : Ok A false src len.toNat) :
    Acc1 (padded_word src len plen k) A := by
  unfold padded_word
  repeat' (first | with_reducible exact padded_byte_acc _ _ _ _ h | acc_step)

theorem sha256_acc (src len dst : UInt64) (h : Ok A false src len.toNat) (hd : Ok A true dst 32) :
    Acc1 (sha256 src len dst) A := by
  unfold sha256
  dsimp only
  refine Acc.bind (Acc.forFold (fun _ => True) _ _ _ _ trivial fun _ y _ _ => ?_) fun y _ => ?_
  · unfold sha256.fold1
    obtain ⟨a, b, c, d, e, f, g, i⟩ := y
    dsimp only
    refine Acc.bind (Acc.forFold (fun _ => True) _ _ _ _ trivial fun _ z _ _ => ?_) fun _ _ =>
      Acc.pure _ trivial
    unfold sha256.fold2
    dsimp only
    repeat' (first | with_reducible exact padded_word_acc _ _ _ _ h | acc_step)
  · obtain ⟨a, b, c, d, e, f, g, i⟩ := y
    dsimp only
    refine Acc.bind (Acc.forRange _ _ _ fun k hk => ?_) fun _ _ => Acc.pure _ trivial
    unfold sha256.loop3
    rw [UInt64.zero_add]
    exact Acc.bind (Acc.store8 _ _ (hd k (by simpa using hk))) fun _ _ => Acc.pure _ trivial

/-! ## The hashes table, read inside its area -/

theorem load16_acc (a : UInt64) (h : Ok A false a 2) : Acc1 (load16 a) A := by
  unfold load16
  exact Acc.bind (Acc.load8 _ (h.zero (by omega))) fun _ _ =>
    Acc.bind (Acc.load8 _ (h.at 1 (by decide))) fun _ _ => Acc.pure _ trivial

theorem guid_at_acc (p gi : UInt64) (h : Ok A false p 16) : Acc1 (guid_at p gi) A := by
  unfold guid_at
  refine Acc.forFold (fun _ => True) _ _ _ _ trivial fun k _ hk _ => ?_
  unfold guid_at.fold1
  rw [UInt64.zero_add]
  refine Acc.bind (Acc.load8 _ (h k (by simpa using hk))) fun _ _ => ?_
  repeat' acc_step

theorem bytes_eq_acc (a b n : UInt64) (ha : Ok A false a n.toNat) (hb : Ok A false b n.toNat) :
    Acc1 (bytes_eq a b n) A := by
  unfold bytes_eq
  refine Acc.forFold (fun _ => True) _ _ _ _ trivial fun k _ hk _ => ?_
  unfold bytes_eq.fold1
  rw [UInt64.zero_add]
  simp only [UInt64.toNat_zero, Nat.sub_zero] at hk
  refine Acc.bind (Acc.load8 _ (ha k hk)) fun _ _ => Acc.bind (Acc.load8 _ (hb k hk)) fun _ _ => ?_
  repeat' acc_step

/-- The walk stays in the table; where it found the entry, all 50 bytes of it are there. -/
def WalkInv (tlen : UInt64) (x : UInt64 × UInt64) : Prop :=
  x.1.toNat ≤ tlen.toNat ∧ (x.2 = 1 → x.1.toNat + 50 ≤ tlen.toNat)

theorem find_body_acc (tbl area gi tlen i : UInt64) (x : UInt64 × UInt64) (hx : WalkInv tlen x)
    (hs : tlen.toNat < 2^60) (h : Ok A false tbl tlen.toNat) :
    Acc (find_hash.fold1 tbl area gi tlen i x) A (WalkInv tlen) := by
  obtain ⟨off, st⟩ := x
  obtain ⟨h1, h2⟩ := hx
  simp only at h1 h2
  have two : ¬ (2 : UInt64) = 1 := by decide
  have zero : ¬ (0 : UInt64) = 1 := by decide
  unfold find_hash.fold1
  dsimp only
  refine Acc.ite _ (fun _ => Acc.pure _ ⟨h1, h2⟩) fun _ => ?_
  refine Acc.ite _ (fun _ => Acc.pure _ ⟨h1, fun e => absurd e two⟩) fun c1 => ?_
  have e18 : (off + 0x12).toNat = off.toNat + 18 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  simp only [decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, e18] at c1
  have e16 : (off + 0x10).toNat = off.toNat + 16 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  refine Acc.bind (load16_acc _ (h.sub _ 2 (by omega))) fun elen _ => ?_
  refine Acc.ite _ (fun _ => Acc.pure _ ⟨h1, fun e => absurd e two⟩) fun c2 => ?_
  have esub : (tlen - off).toNat = tlen.toNat - off.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, esub,
    UInt64.reduceToNat] at c2
  refine Acc.bind (guid_at_acc _ _ (h.sub _ 16 (by omega))) fun _ _ => ?_
  refine Acc.ite _ (fun _ => Acc.ite _ (fun c3 => Acc.pure _ ⟨h1, fun _ => ?_⟩)
    fun _ => Acc.pure _ ⟨h1, fun e => absurd e two⟩) fun _ =>
    Acc.pure _ ⟨?_, fun e => absurd e zero⟩
  · have : elen.toNat = 50 := by rw [beq_iff_eq.mp c3]; rfl
    simp only; omega
  · simp only; rw [UInt64.toNat_add]; omega

/-- The digest found is 32 bytes inside the table. -/
theorem find_hash_acc (tbl area gi : UInt64) (ha : 18 ≤ area.toNat) (hs : area.toNat < 2^60)
    (h : Ok A false tbl area.toNat) :
    Acc (find_hash tbl area gi) A (fun v => ∃ o : UInt64, v = tbl + o ∧ o.toNat + 32 ≤ area.toNat) := by
  unfold find_hash
  refine Acc.bind (guid_at_acc _ _ (h.le (by omega))) fun _ _ => ?_
  dsimp only
  refine Acc.ite _ (fun _ => Acc.bind (P := fun _ => True) (Acc.fail _) fun _ _ => ?_) fun _ => ?_
  all_goals
    refine Acc.bind (load16_acc _ (h.sub _ 2 (by simp only [UInt64.reduceToNat]; omega))) fun tlen _ => ?_
    refine Acc.ite _ (fun _ => Acc.bind (P := fun _ => False) (Acc.fail _) fun _ hf => hf.elim)
      fun c => ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
      UInt64.reduceToNat] at c
    refine Acc.bind (Acc.forFold (WalkInv tlen) _ _ _ _
      ⟨by simp only [UInt64.reduceToNat]; omega, fun e => absurd e (by decide)⟩
      fun k y _ hy => find_body_acc _ _ _ _ _ y hy (by omega) (h.le (by omega))) fun y hy => ?_
    obtain ⟨off, st⟩ := y
    obtain ⟨_, h2⟩ := hy
    simp only at h2
    dsimp only
    refine Acc.ite _ (fun _ => Acc.bind (P := fun _ => False) (Acc.fail _) fun _ hf => hf.elim)
      fun c3 => Acc.pure _ ⟨_, rfl, ?_⟩
    have := h2 (by simpa using c3)
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega

theorem verify_blob_acc (tbl area gi src len dig : UInt64) (ha : 18 ≤ area.toNat)
    (hs : area.toNat < 2^60) (ht : Ok A false tbl area.toNat) (hm : Ok A false src len.toNat)
    (hw : Ok A true dig 32) (hr : Ok A false dig 32) :
    Acc1 (verify_blob tbl area gi src len dig) A := by
  unfold verify_blob
  refine Acc.bind (find_hash_acc _ _ _ ha hs ht) fun v ⟨o, e, ho⟩ => ?_
  subst e
  refine Acc.bind (sha256_acc _ _ _ hm hw) fun _ _ => ?_
  refine Acc.bind (bytes_eq_acc _ _ _ (ht.sub o 32 ho) hr) fun _ _ => ?_
  repeat' acc_step

/-! ## The zero page, the CC blob, the MP table -/

theorem store_le_acc (a v n : UInt64) (h : Ok A true a n.toNat) : Acc1 (store_le a v n) A := by
  unfold store_le
  refine Acc.bind (Acc.forRange _ _ _ fun k hk => ?_) fun _ _ => Acc.pure _ trivial
  unfold store_le.loop1
  rw [UInt64.zero_add]
  exact Acc.bind (Acc.store8 _ _ (h k (by simpa using hk))) fun _ _ => Acc.pure _ trivial

theorem e820_entry_acc (zp i addr size type : UInt64) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) (h : Ok A true zp 4096) :
    Acc1 (e820_entry zp i addr size type) A := by
  unfold e820_entry
  dsimp only
  rcases hi with rfl | rfl | rfl | rfl <;>
  · refine Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ => ?_
    rw [UInt64.add_assoc zp, UInt64.add_assoc zp]
    exact Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
      Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ => Acc.pure _ trivial

theorem linux_zero_page_acc (zp kbuf ibuf isize cbuf ramsize sd : UInt64) (h : Ok A true zp 4096)
    (hk : Ok A false kbuf 0x400) :
    Acc1 (linux_zero_page zp kbuf ibuf isize cbuf ramsize sd) A := by
  unfold linux_zero_page
  refine Acc.bind (Acc.forRange _ _ _ fun k hk => ?_) fun _ _ => ?_
  · unfold linux_zero_page.loop1
    rw [UInt64.zero_add]
    exact Acc.bind (Acc.store8 _ _ (h k (by simpa [zp_size] using hk))) fun _ _ =>
      Acc.pure _ trivial
  refine Acc.bind (Acc.load8 _ (hk.at _ (by decide))) fun t ht => ?_
  refine Acc.bind (Acc.forRange _ _ _ fun k hk' => ?_) fun _ _ => ?_
  · unfold linux_zero_page.loop2
    have e : ((0x202 : UInt64) + t).toNat = 0x202 + t.toNat := by
      rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    simp only [e, hdr_start, UInt64.reduceToNat] at hk'
    have e' : (hdr_start + UInt64.ofNat k).toNat = 0x1F1 + k := by
      rw [UInt64.toNat_add, toNat_ofNat_small (by omega)]
      simp only [hdr_start, UInt64.reduceToNat]; omega
    exact Acc.bind (Acc.load8 _ (hk.at _ (by omega))) fun _ _ =>
      Acc.bind (Acc.store8 _ _ (h.at _ (by omega))) fun _ _ => Acc.pure _ trivial
  exact Acc.bind (Acc.store8 _ _ (h.at _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (Acc.store8 _ _ (h.at _ (by decide))) fun _ _ =>
    Acc.bind (e820_entry_acc _ _ _ _ _ (by decide) h) fun _ _ =>
    Acc.bind (e820_entry_acc _ _ _ _ _ (by decide) h) fun _ _ =>
    Acc.bind (e820_entry_acc _ _ _ _ _ (by decide) h) fun _ _ =>
    Acc.bind (e820_entry_acc _ _ _ _ _ (by decide) h) fun _ _ => Acc.pure _ trivial

theorem acpi_tables_acc (n : UInt64) (h : Ok A true acpi_base 664) : Acc1 (acpi_tables n) A := by
  unfold acpi_tables
  refine Acc.bind (Acc.forRange _ _ _ fun k hk => ?_) fun _ _ => Acc.pure _ trivial
  rw [show acpi_size.toNat - (0 : UInt64).toNat = 664 from rfl] at hk
  unfold acpi_tables.loop1
  rw [UInt64.zero_add]
  exact Acc.bind (Acc.store8 _ _ (h k hk)) fun _ _ => Acc.pure _ trivial

theorem cc_blob_acc (p cpuid secrets : UInt64) (h : Ok A true p 0x48) :
    Acc1 (cc_blob p cpuid secrets) A := by
  unfold cc_blob
  exact Acc.bind (store_le_acc _ _ _ (h.le (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ =>
    Acc.bind (store_le_acc _ _ _ (h.sub _ _ (by decide))) fun _ _ => Acc.pure _ trivial

end Snpfw.Proofs.Touch
