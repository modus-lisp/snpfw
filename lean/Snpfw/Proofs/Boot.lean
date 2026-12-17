import Snpfw.Mod
import Snpfw.Gen.Boot
import Snpfw.Gen.Linux
import Snpfw.Proofs.Hashes

/-!
# Measured direct boot

The frame lemmas for `measured_boot_handover` (in `Proofs.Handover`): if the firmware hands over to the kernel, the kernel (setup sectors
followed by the rest), initrd and command line it hands over are, byte for byte, blobs the
hashes table accepts for those three entries.  Whatever the host answered: every size, every
byte it DMAs, the bounce buffer changing under the copy.

The argument is about WHERE the firmware writes.  Each blob is copied into private memory and
then verified there (`verify_blob_correct`); after that, nothing the firmware does writes into
that buffer (the later copies write their own buffers and the 16-byte DMA descriptor, the
later checks write the 32-byte digest scratch).  So the bytes that were verified are the bytes
handed over.  `fwcfg_fetch` writes only `dst[0, size)`: the bytes copied so far never pass
`size` (`fetch_body`), whatever the chunk size and however the loop count rounds.
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.Boot
open Snpfw Snpfw.Gen.Fwcfg Snpfw.Gen.Hashes Snpfw.Gen.Linux Snpfw.Gen.Boot Snpfw.Spec
  Snpfw.Proofs.Hashes

/-- The `n` bytes at `a`. -/
def Region (a : UInt64) (n : Nat) (x : UInt64) : Prop := ∃ k, k < n ∧ x = a + UInt64.ofNat k

theorem region_at (a : UInt64) (i k n : Nat) (h : i + k < n) :
    Region a n (a + UInt64.ofNat i + UInt64.ofNat k) :=
  ⟨i + k, h, by rw [UInt64.add_assoc, ofNat_add']⟩

theorem region_mono {a : UInt64} {n m : Nat} (h : n ≤ m) {x : UInt64} (hx : Region a n x) :
    Region a m x := by
  obtain ⟨k, hk, e⟩ := hx; exact ⟨k, by omega, e⟩

/-! ## fw_cfg -/

theorem fwcfg_u32_mod (S : UInt64 → Prop) (item : UInt64) : Mod (fwcfg_u32 item) S := by
  unfold fwcfg_u32
  refine Mod.bind (Mod.ioOut _ _ _ _) fun _ => Mod.bind (Mod.ioIn _ _ _) fun _ => ?_
  refine Mod.bind (Mod.ioIn _ _ _) fun _ => Mod.bind (Mod.ioIn _ _ _) fun _ => ?_
  exact Mod.bind (Mod.ioIn _ _ _) fun _ => Mod.pure _ _

theorem store_be32_mod (S : UInt64 → Prop) (a v : UInt64) (h : ∀ k, k < 4 → S (a + UInt64.ofNat k)) :
    Mod (store_be32 a v) S := by
  unfold store_be32
  refine Mod.bind (Mod.store8 _ _ (by simpa using h 0 (by omega))) fun _ => ?_
  refine Mod.bind (Mod.store8 _ _ (h 1 (by omega))) fun _ => ?_
  refine Mod.bind (Mod.store8 _ _ (h 2 (by omega))) fun _ => ?_
  refine Mod.bind (Mod.store8 _ _ (h 3 (by omega))) fun _ => ?_
  exact Mod.pure _ _

theorem fwcfg_dma_mod (desc bounce n : UInt64) : Mod (fwcfg_dma desc bounce n) (Region desc 16) := by
  unfold fwcfg_dma
  refine Mod.bind (store_be32_mod _ _ _ fun k hk => ⟨k, by omega, rfl⟩) fun _ => ?_
  refine Mod.bind (store_be32_mod _ _ _ fun k hk => region_at desc 4 k 16 (by omega)) fun _ => ?_
  refine Mod.bind (store_be32_mod _ _ _ fun k hk => region_at desc 8 k 16 (by omega)) fun _ => ?_
  refine Mod.bind (store_be32_mod _ _ _ fun k hk => region_at desc 12 k 16 (by omega)) fun _ => ?_
  repeat mod_step

/-- Where a fetch writes: the destination, and the descriptor. -/
def FetchW (dst : UInt64) (size : Nat) (desc : UInt64) (x : UInt64) : Prop :=
  Region dst size x ∨ Region desc 16 x

theorem fetch_body (item size dst bounce bshift desc c off : UInt64)
    (hoff : off.toNat ≤ size.toNat) :
    ModP (fwcfg_fetch.fold1 item size dst bounce bshift desc c off)
      (FetchW dst size.toNat desc) (fun o => o.toNat ≤ size.toNat) := by
  unfold fwcfg_fetch.fold1
  have hsub : (size - off).toNat = size.toNat - off.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hoff)
  simp only [ite_pure, pure_bind']
  generalize hn : (if decide (size - off < (1 : UInt64) <<< bshift) = true then size - off
    else (1 : UInt64) <<< bshift) = n
  have hn' : n.toNat ≤ size.toNat - off.toNat := by
    rw [← hn]; split
    · omega
    · rename_i h
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h; omega
  refine ModP.bind ((fwcfg_dma_mod desc bounce n).mono fun x hx => Or.inr hx).toModP fun _ _ => ?_
  refine ModP.bind (Mod.toModP (Mod.forRange _ _ _ fun k hk => ?_)) fun _ _ => ?_
  · unfold fwcfg_fetch.loop2
    simp only [UInt64.toNat_zero, Nat.sub_zero] at hk
    refine Mod.bind (Mod.load8 _ _) fun _ => Mod.bind (Mod.store8 _ _ ?_) fun _ => Mod.pure _ _
    refine Or.inl ⟨off.toNat + k, by omega, ?_⟩
    rw [UInt64.zero_add, ← ofNat_add', UInt64.ofNat_toNat]
  · refine ModP.pure _ _ ?_
    have : (off + n).toNat = off.toNat + n.toNat := by
      rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt
      have := size.toNat_lt; unfold UInt64.size at this; omega
    omega

theorem fwcfg_fetch_mod (item size dst bounce bshift desc : UInt64) :
    Mod (fwcfg_fetch item size dst bounce bshift desc) (FetchW dst size.toNat desc) := by
  unfold fwcfg_fetch
  refine Mod.bind (Mod.ioOut _ _ _ _) fun _ => ?_
  refine Mod.bind (ModP.forFold (fun o : UInt64 => o.toNat ≤ size.toNat) _ _ _ _ (by simp)
    fun c off h => fetch_body item size dst bounce bshift desc c off h).toMod fun _ => ?_
  repeat mod_step


/-! ## The zero page -/

theorem region_off (a b : UInt64) (k n : Nat) (h : b.toNat + k < n) :
    Region a n (a + b + UInt64.ofNat k) :=
  ⟨b.toNat + k, h, by rw [← ofNat_add', UInt64.ofNat_toNat, UInt64.add_assoc]⟩

theorem region_lit (a b : UInt64) (n : Nat) (h : b.toNat < n) : Region a n (a + b) :=
  ⟨b.toNat, h, by rw [UInt64.ofNat_toNat]⟩

theorem ModP.load8 (S : UInt64 → Prop) (a : UInt64) :
    ModP (Prim.load8 a) S (fun v => v.toNat < 256) := by
  intro s v s' e; cases e
  exact ⟨⟨rfl, fun _ _ => rfl⟩, by simp only [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _⟩

theorem Mod.bindP {α β : Type} {S : UInt64 → Prop} {P : α → Prop} {m : M α} {f : α → M β}
    (hm : ModP m S P) (hf : ∀ a, P a → Mod (f a) S) : Mod (m >>= f) S :=
  (ModP.bind (Q := fun _ => True) hm fun a ha => (hf a ha).toModP).toMod

theorem store_le_mod (S : UInt64 → Prop) (a v n : UInt64)
    (h : ∀ k, k < n.toNat → S (a + UInt64.ofNat k)) : Mod (store_le a v n) S := by
  unfold store_le
  refine Mod.bind (Mod.forRange _ _ _ fun k hk => ?_) fun _ => Mod.pure _ _
  unfold store_le.loop1
  refine Mod.bind (Mod.store8 _ _ ?_) fun _ => Mod.pure _ _
  rw [UInt64.zero_add]; exact h k (by simpa using hk)

/-- The zero page's `n` bytes at offset `c` (a closed term), as a region of the page. -/
macro "zp_at" : tactic => `(tactic| first
  | exact region_off _ _ _ _ (by
      simp only [e820_table, e820_count, UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceToNat] at *
      omega)
  | exact region_lit _ _ _ (by
      simp only [e820_table, e820_count, UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceToNat]
      omega))

theorem e820_entry_mod (zp i addr size type : UInt64) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
    Mod (e820_entry zp i addr size type) (Region zp 4096) := by
  unfold e820_entry
  dsimp only
  rcases hi with rfl | rfl | rfl | rfl <;>
  · refine Mod.bind (store_le_mod _ _ _ _ fun k hk => ?_) fun _ => ?_
    · zp_at
    refine Mod.bind (store_le_mod _ _ _ _ fun k hk => ?_) fun _ => ?_
    · rw [UInt64.add_assoc zp]; zp_at
    refine Mod.bind (store_le_mod _ _ _ _ fun k hk => ?_) fun _ => Mod.pure _ _
    · rw [UInt64.add_assoc zp]; zp_at

/-- `linux-zero-page` writes only the zero page, whatever the kernel's header says. -/
theorem linux_zero_page_mod (zp kbuf ibuf isize cbuf ramsize sd : UInt64) :
    Mod (linux_zero_page zp kbuf ibuf isize cbuf ramsize sd) (Region zp 4096) := by
  unfold linux_zero_page
  refine Mod.bind (Mod.forRange _ _ _ fun k hk => ?_) fun _ => ?_
  · unfold linux_zero_page.loop1
    refine Mod.bind (Mod.store8 _ _ ⟨k, ?_, by rw [UInt64.zero_add]⟩) fun _ => Mod.pure _ _
    simpa [zp_size] using hk
  refine Mod.bindP (ModP.load8 _ _) fun t ht => ?_
  refine Mod.bind (Mod.forRange _ _ _ fun k hk => ?_) fun _ => ?_
  · unfold linux_zero_page.loop2
    refine Mod.bind (Mod.load8 _ _) fun _ => Mod.bind (Mod.store8 _ _ ?_) fun _ => Mod.pure _ _
    have e : ((0x202 : UInt64) + t).toNat = 0x202 + t.toNat := by
      rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    simp only [e, hdr_start, UInt64.reduceToNat] at hk
    rw [← UInt64.add_assoc]; exact region_off _ _ _ _ (by simp only [hdr_start, UInt64.reduceToNat]; omega)
  refine Mod.bind (Mod.store8 _ _ (by zp_at)) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ fun k hk => by zp_at) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ fun k hk => by zp_at) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ fun k hk => by zp_at) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ fun k hk => by zp_at) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ fun k hk => by zp_at) fun _ => ?_
  refine Mod.bind (Mod.store8 _ _ (by zp_at)) fun _ => ?_
  refine Mod.bind (e820_entry_mod _ _ _ _ _ (by decide)) fun _ => ?_
  refine Mod.bind (e820_entry_mod _ _ _ _ _ (by decide)) fun _ => ?_
  refine Mod.bind (e820_entry_mod _ _ _ _ _ (by decide)) fun _ => ?_
  exact Mod.bind (e820_entry_mod _ _ _ _ _ (by decide)) fun _ => Mod.pure _ _

/-- `acpi-tables` writes its 664 bytes at `acpi_base` only. -/
theorem acpi_tables_mod (n : UInt64) : Mod (acpi_tables n) (Region acpi_base 664) := by
  unfold acpi_tables
  refine Mod.bind (Mod.forRange _ _ _ fun k hk => ?_) fun _ => Mod.pure _ _
  rw [show acpi_size.toNat - (0 : UInt64).toNat = 664 from rfl] at hk
  unfold acpi_tables.loop1
  exact Mod.bind (Mod.store8 _ _ ⟨k, hk, by simp⟩) fun _ => Mod.pure _ _

/-- `cc-blob` writes only its 72 bytes at `p`. -/
theorem cc_blob_mod (p cpuid secrets : UInt64) : Mod (cc_blob p cpuid secrets) (Region p 0x48) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have at0 : ∀ k, k < (8 : UInt64).toNat → Region p 0x48 (p + UInt64.ofNat k) :=
    fun k hk => ⟨k, by omega, rfl⟩
  have at_ : ∀ off : UInt64, off.toNat + 8 ≤ 0x48 →
      ∀ k, k < (8 : UInt64).toNat → Region p 0x48 (p + off + UInt64.ofNat k) :=
    fun off ho k hk => region_off _ _ _ _ (by omega)
  unfold cc_blob
  refine Mod.bind (store_le_mod _ _ _ _ at0) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ (at_ _ (by decide))) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ (at_ _ (by decide))) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ (at_ _ (by decide))) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ (at_ _ (by decide))) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ (at_ _ (by decide))) fun _ => ?_
  refine Mod.bind (store_le_mod _ _ _ _ (at_ _ (by decide))) fun _ => ?_
  exact Mod.bind (store_le_mod _ _ _ _ (at_ _ (by decide))) fun _ => Mod.pure _ _

/-! ## A check that passes writes only the digest scratch -/

theorem verify_blob_frame (tbl area gi src len dig : UInt64) (s : St) {v : UInt64} {s' : St}
    (hgi : gi.toNat < 3) (harea : 18 ≤ area.toNat) (hlen : len.toNat < 2^60)
    (htbl : ∀ i, i < area.toNat → s.shared (tbl + UInt64.ofNat i) = false)
    (hsrc : ∀ j, j < len.toNat → s.shared (src + UInt64.ofNat j) = false)
    (hdig : ∀ k, k < 32 → s.shared (dig + UInt64.ofNat k) = false)
    (e : verify_blob tbl area gi src len dig s = .ok v s') :
    v = 0 ∧ Unchanged s s' (Region dig 32) := by
  let R : Frame := ⟨s.mem, s.shared, s.trace⟩
  obtain ⟨s1, hs1, e1⟩ := find_hash_spec R tbl area gi.toNat hgi harea htbl s ⟨rfl, rfl, rfl⟩
  rw [UInt64.ofNat_toNat] at e1
  unfold verify_blob at e
  generalize hd : SevHashes.digestAt (areaOf R tbl area) (entryGuid gi.toNat) = d at e1
  cases d with
  | none => simp only at e1; rw [bind_err e1] at e; cases e
  | some h =>
    simp only at e1
    have hb := digestAt_bound _ _ _ hd
    rw [areaOf_length] at hb
    rw [bind_ok e1] at e
    obtain ⟨hm1, hsh1, -⟩ := hs1
    obtain ⟨s2, e2, -, hkeep, -, hsh2⟩ := Proofs.Sha256.sha256_correct src len dig s1 hlen
      (fun j hj => by rw [hsh1]; exact hsrc j hj)
    rw [bind_ok e2] at e
    let R2 : Frame := ⟨s2.mem, s2.shared, s2.trace⟩
    obtain ⟨s3, e3, hm3, hsh3, -⟩ := bytes_eq_ret R2 (tbl + UInt64.ofNat h) dig 32
      (fun j hj => by
        simp only [R2, hsh2, hsh1]
        rw [UInt64.add_assoc, ofNat_add']; exact htbl _ (by simp at hj; omega))
      (fun k hk => by simp only [R2, hsh2, hsh1]; exact hdig k (by simpa using hk))
      s2 ⟨rfl, rfl, rfl⟩
    rw [bind_ok e3] at e
    have u : Unchanged s s3 (Region dig 32) := by
      refine ⟨by rw [hsh3]; simp only [R2]; rw [hsh2, hsh1], fun x hx => ?_⟩
      rw [hm3]; simp only [R2]
      rw [hkeep x fun k hk ex => hx ⟨k, hk, ex⟩, hm1]
    split at e
    · obtain ⟨_, _, e4, -⟩ := bind_ok_inv e; cases e4
    · cases e; exact ⟨rfl, u⟩


/-! ## Handing over -/

/-- The `n` bytes of memory at `a`. -/
def bytes (s : St) (a : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun j => s.mem (a + UInt64.ofNat j)

theorem _root_.Snpfw.Unchanged.union {s1 s2 s3 : St} {S T : UInt64 → Prop} (h1 : Unchanged s1 s2 S)
    (h2 : Unchanged s2 s3 T) : Unchanged s1 s3 (fun x => S x ∨ T x) :=
  (h1.mono fun _ h => Or.inl h).trans (h2.mono fun _ h => Or.inr h)

theorem _root_.Snpfw.Unchanged.trans' {s1 s2 s3 : St} {S T : UInt64 → Prop} (h1 : Unchanged s1 s2 S)
    (h2 : Unchanged s2 s3 T) : Unchanged s1 s3 (fun x => S x ∨ T x) := h1.union h2

theorem bytes_keep {s s' : St} {S : UInt64 → Prop} (u : Unchanged s s' S) (a : UInt64) (n : Nat)
    (h : ∀ j, j < n → ¬ S (a + UInt64.ofNat j)) : bytes s' a n = bytes s a n := by
  unfold bytes
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  exact u.2 _ (h j hj)

theorem guard_ok {c : Bool} {n : Nat} {k : M UInt64} {s s' : St} {v : UInt64}
    (e : (if c = true then (Prim.fail n >>= fun (_ : PUnit) => k) else k) s = .ok v s') :
    c = false ∧ k s = .ok v s' := by
  cases c
  · exact ⟨rfl, e⟩
  · obtain ⟨_, _, e1, -⟩ := bind_ok_inv e; cases e1

theorem not_or_intro {A B : Prop} (a : ¬ A) (b : ¬ B) : ¬ (A ∨ B) := fun h => h.elim a b

/-- `¬ (S₁ x ∨ S₂ x ∨ ...)` from the disjointness facts in context. -/
macro "disjoint" : tactic => `(tactic| (
  repeat' (refine not_or_intro ?_ ?_)
  all_goals first | assumption | exact id))

theorem not_gt {a b : UInt64} (h : decide (a > b) = false) : a.toNat ≤ b.toNat := by
  simp only [decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt] at h; omega

theorem u32_mod' (item : UInt64) : Mod (fwcfg_u32 item) (fun _ => False) := fwcfg_u32_mod _ _

end Snpfw.Proofs.Boot
