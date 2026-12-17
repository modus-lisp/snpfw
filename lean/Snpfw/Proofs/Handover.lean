import Snpfw.Proofs.ZeroPage

/-!
# Measured direct boot, end to end

`measured_boot_handover`: if the firmware hands over to the kernel, the kernel (setup sectors
followed by the rest), initrd and command line it hands over are, byte for byte, blobs the
hashes table accepts for those three entries, and the zero page it hands over with them says
what the Linux boot protocol asks (`ZeroPageOK`) about that kernel's header, that initrd and
that command line.  Whatever the host answered.  The frame argument is in `Proofs.Boot`, the
zero page's contents in `Proofs.ZeroPage`.
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.Boot
open Snpfw Snpfw.Gen.Fwcfg Snpfw.Gen.Hashes Snpfw.Gen.Linux Snpfw.Gen.Boot Snpfw.Spec
  Snpfw.Proofs.Hashes Snpfw.Proofs.ZeroPage

/-- **What the firmware hands over is what the hashes table accepts.**  If `measured_boot`
reaches the kernel, its last act is handing over three buffers, of sizes no bigger than their
capacities, and they hold exactly a kernel (setup sectors, then the rest), an initrd and a
command line that the table, as it was when the firmware started, accepts for those entries;
and the zero page at `zp` says what the boot protocol asks about that kernel's setup header,
that initrd and that command line (`ZeroPageOK`; the RAM size in the e820 map is the host's).

Assumed about the layout the caller (the ROM's entry code) chose: the table, the three
buffers and the 32-byte digest scratch are private; they, the 16-byte DMA descriptor and each
other do not overlap where a later step writes over an earlier one (`dt`, `dk`, `di`, `dc`);
capacities below 2^60; the zero page clear of the three buffers.  Nothing is assumed about the host. -/
theorem measured_boot_handover
    (tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd : UInt64) (s : St)
    {v : UInt64} {s' : St}
    (harea : 18 ≤ area.toNat)
    (hk : kcap.toNat < 2^60) (hi : icap.toNat < 2^60) (hc : ccap.toNat < 2^60)
    (ptbl : ∀ x, Region tbl area.toNat x → s.shared x = false)
    (pk : ∀ x, Region kbuf kcap.toNat x → s.shared x = false)
    (pi : ∀ x, Region ibuf icap.toNat x → s.shared x = false)
    (pc : ∀ x, Region cbuf ccap.toNat x → s.shared x = false)
    (pd : ∀ x, Region dig 32 x → s.shared x = false)
    (dt : ∀ x, Region tbl area.toNat x → ¬ Region kbuf kcap.toNat x ∧ ¬ Region ibuf icap.toNat x ∧
      ¬ Region cbuf ccap.toNat x ∧ ¬ Region desc 16 x ∧ ¬ Region dig 32 x)
    (dk : ∀ x, Region kbuf kcap.toNat x → ¬ Region ibuf icap.toNat x ∧ ¬ Region cbuf ccap.toNat x ∧
      ¬ Region desc 16 x ∧ ¬ Region dig 32 x ∧ ¬ Region zp 4096 x)
    (di : ∀ x, Region ibuf icap.toNat x → ¬ Region cbuf ccap.toNat x ∧ ¬ Region desc 16 x ∧
      ¬ Region dig 32 x ∧ ¬ Region zp 4096 x)
    (dc : ∀ x, Region cbuf ccap.toNat x → ¬ Region dig 32 x ∧ ¬ Region zp 4096 x)
    (e : measured_boot tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd s =
      .ok v s') :
    (∃ ssz ksz isz csz : UInt64, ∃ pre, s'.trace = pre ++ [.handover (kbuf + (ssz + 0x200)) zp] ∧
      ssz.toNat + ksz.toNat ≤ kcap.toNat ∧ isz.toNat ≤ icap.toNat ∧ csz.toNat ≤ ccap.toNat ∧
      SevHashes.accepts (bytes s tbl area.toNat) SevHashes.kernelGuid
        (bytes s' kbuf (ssz.toNat + ksz.toNat)) ∧
      SevHashes.accepts (bytes s tbl area.toNat) SevHashes.initrdGuid (bytes s' ibuf isz.toNat) ∧
      SevHashes.accepts (bytes s tbl area.toNat) SevHashes.cmdlineGuid (bytes s' cbuf csz.toNat) ∧
      ZeroPageOK (pg s' zp) (fun j => s'.mem (kbuf + UInt64.ofNat j)) ibuf isz cbuf ram sd) ∧
    -- and nothing else in memory changed: outside the three buffers, the descriptor, the
    -- digest scratch and the zero page, memory is as it was
    (∀ x, ¬ Region kbuf kcap.toNat x → ¬ Region ibuf icap.toNat x → ¬ Region cbuf ccap.toNat x →
      ¬ Region desc 16 x → ¬ Region dig 32 x → ¬ Region zp 4096 x → s'.mem x = s.mem x) := by
  unfold measured_boot at e
  obtain ⟨ssize, s1, e1, e⟩ := bind_ok_inv e; try dsimp only at e
  obtain ⟨ksize, s2, e2, e⟩ := bind_ok_inv e; try dsimp only at e
  obtain ⟨isize, s3, e3, e⟩ := bind_ok_inv e; try dsimp only at e
  obtain ⟨csize, s4, e4, e⟩ := bind_ok_inv e; try dsimp only at e
  have u4 : Unchanged s s4 (fun _ => False) :=
    ((((u32_mod' _) s _ _ e1).trans ((u32_mod' _) _ _ _ e2)).trans
      ((u32_mod' _) _ _ _ e3)).trans ((u32_mod' _) _ _ _ e4)
  obtain ⟨g0, e⟩ := guard_ok e
  obtain ⟨g1, e⟩ := guard_ok e
  obtain ⟨g2, e⟩ := guard_ok e
  obtain ⟨g3, e⟩ := guard_ok e
  obtain ⟨g4, e⟩ := guard_ok e
  have g1 := not_gt g1
  have g3 := not_gt g3
  have g4 := not_gt g4
  have g2 := not_gt g2
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g1)] at g2
  have hL : (ssize + ksize).toNat = ssize.toNat + ksize.toNat := by
    rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; omega
  -- what any step writes, and the parts that must not move
  let T : UInt64 → Prop := fun x => Region kbuf kcap.toNat x ∨ Region ibuf icap.toNat x ∨
    Region cbuf ccap.toNat x ∨ Region desc 16 x ∨ Region dig 32 x
  have hT : ∀ i, i < area.toNat → ¬ T (tbl + UInt64.ofNat i) := by
    intro i hi h
    obtain ⟨a1, a2, a3, a4, a5⟩ := dt _ ⟨i, hi, rfl⟩
    rcases h with h | h | h | h | h <;> contradiction
  have fw : ∀ {s1 s2 : St} {item size dst : UInt64} {B : UInt64 → Prop},
      (∀ x, Region dst size.toNat x → B x) →
      fwcfg_fetch item size dst bounce bshift desc s1 = .ok () s2 →
      Unchanged s1 s2 (fun x => B x ∨ Region desc 16 x) := by
    intro s1 s2 item size dst B hB ef
    exact (fwcfg_fetch_mod _ _ _ _ _ _ s1 _ s2 ef).mono fun x h => h.elim (Or.inl ∘ hB x) Or.inr
  -- setup sectors and kernel, into kbuf
  obtain ⟨_, s5, e5, e⟩ := bind_ok_inv e
  obtain ⟨_, s6, e6, e⟩ := bind_ok_inv e
  have u5 := fw (B := Region kbuf kcap.toNat) (fun x h => region_mono g1 h) e5
  have u6 := fw (B := Region kbuf kcap.toNat) (fun x h => by
    obtain ⟨k, hk, rfl⟩ := h
    have := region_at kbuf ssize.toNat k kcap.toNat (by omega)
    rwa [UInt64.ofNat_toNat] at this) e6
  have uA : Unchanged s s6 T := (u4.trans' (u5.trans u6)).mono fun x h => by
    rcases h with h | h | h
    · exact h.elim
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  -- the checks' privacy facts, at any state whose sharing is the start's
  have vt : ∀ s1 : St, s1.shared = s.shared → ∀ i, i < area.toNat →
      s1.shared (tbl + UInt64.ofNat i) = false := fun s1 h i hi => by
    rw [h]; exact ptbl _ ⟨i, hi, rfl⟩
  have vd : ∀ s1 : St, s1.shared = s.shared → ∀ k, k < 32 →
      s1.shared (dig + UInt64.ofNat k) = false := fun s1 h k hk => by
    rw [h]; exact pd _ ⟨k, hk, rfl⟩
  have vdisj : ∀ k i, k < 32 → i < area.toNat → dig + UInt64.ofNat k ≠ tbl + UInt64.ofNat i :=
    fun k i hk hi eq => (dt _ ⟨i, hi, rfl⟩).2.2.2.2 ⟨k, hk, eq.symm⟩
  -- check the kernel
  obtain ⟨v7, s7, e7, e⟩ := bind_ok_inv e
  have hs7 : ∀ j, j < (ssize + ksize).toNat → s6.shared (kbuf + UInt64.ofNat j) = false :=
    fun j hj => by rw [uA.1]; exact pk _ ⟨j, by omega, rfl⟩
  obtain ⟨rfl, u7⟩ := verify_blob_frame tbl area 0 kbuf _ dig s6 (by decide) harea (by omega)
    (vt s6 uA.1) hs7 (vd s6 uA.1) e7
  have acc1 := (verify_blob_correct tbl area 0 kbuf _ dig s6 (by decide) harea (by omega)
    (vt s6 uA.1) hs7 (vd s6 uA.1) vdisj).mp ⟨s7, e7⟩
  -- the initrd
  obtain ⟨_, s8, e8, e⟩ := bind_ok_inv e
  have u8 := fw (B := Region ibuf icap.toNat) (fun x h => region_mono g3 h) e8
  have uB : Unchanged s s8 T := (uA.trans' (u7.trans' u8)).mono fun x h => by
    rcases h with h | h | h | h
    · exact h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨v9, s9, e9, e⟩ := bind_ok_inv e
  have hs9 : ∀ j, j < isize.toNat → s8.shared (ibuf + UInt64.ofNat j) = false :=
    fun j hj => by rw [uB.1]; exact pi _ ⟨j, by omega, rfl⟩
  obtain ⟨rfl, u9⟩ := verify_blob_frame tbl area 1 ibuf _ dig s8 (by decide) harea (by omega)
    (vt s8 uB.1) hs9 (vd s8 uB.1) e9
  have acc2 := (verify_blob_correct tbl area 1 ibuf _ dig s8 (by decide) harea (by omega)
    (vt s8 uB.1) hs9 (vd s8 uB.1) vdisj).mp ⟨s9, e9⟩
  -- the command line
  obtain ⟨_, s10, e10, e⟩ := bind_ok_inv e
  have u10 := fw (B := Region cbuf ccap.toNat) (fun x h => region_mono g4 h) e10
  have uC : Unchanged s s10 T := (uB.trans' (u9.trans' u10)).mono fun x h => by
    rcases h with h | h | h | h
    · exact h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨v11, s11, e11, e⟩ := bind_ok_inv e
  have hs11 : ∀ j, j < csize.toNat → s10.shared (cbuf + UInt64.ofNat j) = false :=
    fun j hj => by rw [uC.1]; exact pc _ ⟨j, by omega, rfl⟩
  obtain ⟨rfl, u11⟩ := verify_blob_frame tbl area 2 cbuf _ dig s10 (by decide) harea (by omega)
    (vt s10 uC.1) hs11 (vd s10 uC.1) e11
  have acc3 := (verify_blob_correct tbl area 2 cbuf _ dig s10 (by decide) harea (by omega)
    (vt s10 uC.1) hs11 (vd s10 uC.1) vdisj).mp ⟨s11, e11⟩
  -- the kernel's header, the zero page, hand over
  obtain ⟨_, s12, e12, e⟩ := bind_ok_inv e; try dsimp only at e
  have u12 : Unchanged s11 s12 (fun _ => False) := Mod.load8 _ _ _ _ _ e12
  obtain ⟨-, e⟩ := guard_ok e
  obtain ⟨_, s14, e14, e⟩ := bind_ok_inv e
  have u14 := linux_zero_page_mod _ _ _ _ _ _ _ _ _ _ e14
  obtain ⟨_, s15, e15, e⟩ := bind_ok_inv e
  cases e15
  cases e
  have u15 : Unchanged s14 { s14 with trace := s14.trace ++
      [.handover (kbuf + (ssize + 0x200)) zp] } (fun _ => False) := ⟨rfl, fun _ _ => rfl⟩
  have uZ := (u12.trans' u14).trans' u15
  have g0 : 0x400 ≤ ssize.toNat := by
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at g0; simpa using g0
  have zpk := linux_zero_page_spec zp kbuf ibuf isize cbuf _ _
    (fun j => s14.mem (kbuf + UInt64.ofNat j))
    (fun j h1 h2 => by
      rw [(uC.trans' (u11.trans' u12)).1]; exact pk _ ⟨j, by omega, rfl⟩)
    (fun j k h1 h2 hk eq => (dk _ ⟨j, by omega, rfl⟩).2.2.2.2 ⟨k, hk, eq⟩)
    (fun j h1 h2 => u14.2 _ fun ⟨k, hk, eq⟩ => (dk _ ⟨j, by omega, rfl⟩).2.2.2.2 ⟨k, hk, eq⟩)
    e14
  refine ⟨⟨ssize, ksize, isize, csize, s14.trace, rfl, by omega, g3, g4, ?_, ?_, ?_, zpk⟩, ?_⟩
  · have hk' := bytes_keep ((((u7.trans' u8).trans' u9).trans' u10).trans' (u11.trans' uZ))
      kbuf (ssize.toNat + ksize.toNat) fun j hj => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := dk _ ⟨j, by omega, rfl⟩
        disjoint
    have ht := bytes_keep uA tbl area.toNat hT
    rw [← entryGuid_names.1, hk', ← ht, ← hL]; exact acc1
  · have hi' := bytes_keep (((u9.trans' u10).trans' u11).trans' uZ)
      ibuf isize.toNat fun j hj => by
        obtain ⟨a1, a2, a3, a4⟩ := di _ ⟨j, by omega, rfl⟩
        disjoint
    have ht := bytes_keep uB tbl area.toNat hT
    rw [← entryGuid_names.2.1, hi', ← ht]; exact acc2
  · have hc' := bytes_keep (u11.trans' uZ) cbuf csize.toNat fun j hj => by
        obtain ⟨a1, a2⟩ := dc _ ⟨j, by omega, rfl⟩
        disjoint
    have ht := bytes_keep uC tbl area.toNat hT
    rw [← entryGuid_names.2.2.1, hc', ← ht]; exact acc3
  · intro x h1 h2 h3 h4 h5 h6
    refine (uC.trans' (u11.trans' uZ)).2 x ?_
    simp only [T]
    rintro ((h | h | h | h | h) | h | (h | h) | h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h5 h
    · exact h
    · exact h6 h
    · exact h

end Snpfw.Proofs.Boot
