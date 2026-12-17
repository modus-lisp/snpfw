import Snpfw.Lib
import Snpfw.Gen.Blob

/-!
# Proofs about `blob.fw`

The statement to review is `copy_blob_in_bounds`: whatever the host writes into shared memory,
and whenever it writes it, every store `copy_blob` makes is inside `[dst, dst + cap)`.
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.Blob
open Snpfw Snpfw.Gen.Blob

/-- Every store in `t` is inside the byte range `[lo, hi)`. -/
def StoresIn (lo hi : Nat) (t : List Ev) : Prop :=
  ∀ a w, Ev.store a w ∈ t → lo ≤ a.toNat ∧ a.toNat + w.toNat ≤ hi

theorem storesIn_additive (lo hi : Nat) : Additive (StoresIn lo hi) where
  nil := by simp [StoresIn]
  append := fun a b ha hb x w hx => by
    rcases List.mem_append.mp hx with h | h
    · exact ha x w h
    · exact hb x w h

theorem storesIn_widen {lo hi hi' : Nat} (h : hi ≤ hi') {t : List Ev} (ht : StoresIn lo hi t) :
    StoresIn lo hi' t := fun a w hm => by
  have := ht a w hm; omega

/-- `copy_bytes` stores only inside `[dst, dst + len)`. -/
theorem copy_bytes_in_bounds (dst src len : UInt64) (hfit : dst.toNat + len.toNat ≤ 2^64) :
    TraceProp (copy_bytes dst src len) (StoresIn dst.toNat (dst.toNat + len.toNat)) := by
  have hA := storesIn_additive dst.toNat (dst.toNat + len.toNat)
  unfold copy_bytes
  refine TraceProp.bind hA (TraceProp.forRange hA _ _ _ ?_) (fun _ => TraceProp.pure hA ())
  intro j _ hj
  unfold copy_bytes.loop1
  refine TraceProp.bind hA (TraceProp.load8 hA _) fun v => ?_
  refine TraceProp.bind hA (TraceProp.store8 _ _ ?_) fun _ => TraceProp.pure hA ()
  intro a w h
  simp only [List.mem_singleton, Ev.store.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have : (dst + j).toNat = dst.toNat + j.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  simp only [this, UInt64.reduceToNat]
  omega

/-- **The statement to review.**  For every host behaviour -- any size word, any blob bytes,
rewritten at any moment -- every store `copy_blob` makes is inside `[dst, dst + cap)`
(provided that range does not wrap). -/
theorem copy_blob_in_bounds (hdr src dst cap : UInt64) (hfit : dst.toNat + cap.toNat ≤ 2^64) :
    TraceProp (copy_blob hdr src dst cap) (StoresIn dst.toNat (dst.toNat + cap.toNat)) := by
  have hA := storesIn_additive dst.toNat (dst.toNat + cap.toNat)
  unfold copy_blob
  refine TraceProp.bind hA (TraceProp.load64 hA _) fun size => ?_
  dsimp only
  apply TraceProp.ite
  · intro _; exact TraceProp.fail_bind hA 3 _
  · intro hle
    have hle : size.toNat ≤ cap.toNat := by
      simp only [decide_eq_true_eq, gt_iff_lt] at hle
      exact Nat.not_lt.mp fun h => hle (UInt64.lt_iff_toNat_lt.mpr h)
    refine TraceProp.bind hA ?_ fun _ => TraceProp.pure hA size
    exact (copy_bytes_in_bounds dst src size (by omega)).mono
      fun t ht => storesIn_widen (by omega) ht

end Snpfw.Proofs.Blob
