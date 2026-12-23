import Snpfw.Proofs.Handover
import Snpfw.Proofs.Halt
import Snpfw.Gen.Rom
import Snpfw.Mod
import Snpfw.Proofs.Grows
import Snpfw.Proofs.Validate
import Snpfw.Proofs.Once

/-!
# The ROM's measured boot, with its actual layout

`rom_main_handover` is `measured_boot_handover` for `rom-main`'s constants (src/rom.fw): the
layout assumptions about overlap and size are discharged here, by arithmetic on the
constants.  What is left is what the reset code's page tables do under SEV (`Proofs/Reset32.lean`): the only shared
memory is the DMA descriptor's page and the bounce buffer.  (Under plain QEMU nothing is
shared.  Under SEV-SNP the same must hold of the RMP as well: statement 2.)
-/

namespace Snpfw.Proofs.Rom
open Snpfw Snpfw.Gen.Rom Snpfw.Proofs.Boot Snpfw.Spec Snpfw.Proofs.Hashes Snpfw.Proofs.ZeroPage
  Snpfw.Proofs.Once

theorem region_bounds {a : UInt64} {n : Nat} {x : UInt64} (h : Region a n x)
    (ha : a.toNat + n ≤ 2^64) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [UInt64.toNat_add, toNat_ofNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two regions that do not wrap and do not meet. -/
theorem apart (a b : UInt64) (n m : Nat) (ha : a.toNat + n ≤ 2^64) (hb : b.toNat + m ≤ 2^64)
    (h : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) : ∀ x, Region a n x → ¬ Region b m x :=
  fun _ hx hy => by
    have := region_bounds hx ha
    have := region_bounds hy hb
    omega

macro "apart" : tactic => `(tactic| (refine apart _ _ _ _ ?_ ?_ ?_ _ ‹_› <;> decide))

/-- The GHCB page, which `rom/handlers.S` uses under SEV-SNP: shared too, and no part of the program. -/
def ghcb_page : UInt64 := 0x15000

/-- The compiled code's stack, 0x70000-0x7ffff: its pages, which no load or store of the firmware touches. -/
def stack_pages : UInt64 := 0x70000

/-- The page tables `fw_reset32` builds: PML4, PDPT and four PDs, 0x1000-0x6fff, and the page table of the low 2 MB,
0x8000-0x8fff (`Proofs/PageTables.lean`; the zero page is between them).  No load or store of the program touches them,
so what the CPU translates by is what the set-up left. -/
def tables_pages : UInt64 := 0x1000
def pt_page : UInt64 := 0x8000

/-- The ROM's pages, 4 GB - 64 KB to 4 GB, which hold the code: no load or store of the firmware touches them. -/
def rom_pages : UInt64 := 0xFFFF0000

/-- Anything outside the three shared areas is private. -/
theorem private_of {s : St} (hsh : ∀ x, s.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x)
    (x : UInt64) (h1 : ¬ Region desc 4096 x) (h2 : ¬ Region bounce 0x10000 x)
    (h3 : ¬ Region ghcb_page 4096 x) : s.shared x = false := by
  cases e : s.shared x
  · rfl
  · exact absurd (hsh x e) (fun h => h.elim h1 fun h => h.elim h2 h3)

macro "priv" : tactic => `(tactic| exact private_of ‹_› _ (by apart) (by apart) (by apart))

/-- Every 4 KB page holding a byte of the e820 map's RAM, [0x40000, 0x9fc00) and [1 MB, `ram`),
is validated: Linux takes all of it as validated, there being no unaccepted-memory table
without EFI (docs/snp.md, step 4). -/
def RamValidated (s : St) (ram : UInt64) : Prop :=
  ∀ p : Nat, (0x40 ≤ p ∧ p < 0xA0 ∨ 0x100 ≤ p ∧ p * 4096 < ram.toNat) →
    s.rmp (UInt64.ofNat (p * 4096)) = true

/-- Every page of `pages` (base, length, type) is validated. -/
def AllValid (rmp : UInt64 → Bool) (pages : List (Nat × Nat × Nat)) : Prop :=
  ∀ d ∈ pages, ∀ p : Nat, d.1 ≤ p * 4096 → p * 4096 < d.1 + d.2.1 → rmp (UInt64.ofNat (p * 4096)) = true

/-- What an SNP launch leaves in the RMP: every page the footer's metadata lists
(`Fwl/Footer.lean`'s `snpPages`, which `footer_qemu` proves QEMU reads from the ROM) is validated.
(ASSUMPTION, AMD SNP firmware ABI, SNP_LAUNCH_UPDATE: the PSP validates the pages it adds.  The
attestation report's measurement says which pages those were.) -/
def Launched (s : St) : Prop := AllValid s.rmp Snpfw.Fwl.snpPages

/-- The stack's pages, 0x70000-0x7ffff, are the launch's; the ROM, which runs on them, does not
validate them again. -/
theorem Launched.stack {s : St} (h : Launched s) (p : Nat) (h1 : 0x70 ≤ p) (h2 : p < 0x80) :
    s.rmp (UInt64.ofNat (p * 4096)) = true :=
  h (0x70000, 0x10000, Snpfw.Spec.OvmfTable.secMem) (by decide) p (by simp only; omega)
    (by simp only; omega)

/-- What a run of the ROM that hands over has done: handed over, last, a kernel, initrd and
command line the hashes table in `s` accepts, with a zero page that says what the boot
protocol asks about them, the CC blob and the ACPI tables, for 1 to 64 CPUs, in place, and the RAM the zero page
lists validated. -/
def HandsOverVerified (s s' : St) : Prop :=
  ∃ ssz ksz isz csz : UInt64, ∃ pre, s'.trace = pre ++ [.handover (kbuf + (ssz + 0x200)) zp] ∧
    ssz.toNat + ksz.toNat ≤ kcap.toNat ∧ isz.toNat ≤ icap.toNat ∧ csz.toNat ≤ ccap.toNat ∧
    SevHashes.accepts (bytes s hash_table hash_area.toNat) SevHashes.kernelGuid
      (bytes s' kbuf (ssz.toNat + ksz.toNat)) ∧
    SevHashes.accepts (bytes s hash_table hash_area.toNat) SevHashes.initrdGuid
      (bytes s' ibuf isz.toNat) ∧
    SevHashes.accepts (bytes s hash_table hash_area.toNat) SevHashes.cmdlineGuid
      (bytes s' cbuf csz.toNat) ∧
    (∃ n, 1 ≤ n ∧ n ≤ 64 ∧ AcpiOK s' n) ∧
    ∃ sd, (sd = 0 ∨ sd = cc_page ∧
        CcBlobOK (pg s' cc_page) (cc_page + 0x20) cpuid_page secrets_page) ∧
    ∃ ram, ZeroPageOK (pg s' zp) (fun j => s'.mem (kbuf + UInt64.ofNat j)) ibuf isz cbuf ram sd ∧
      (Launched s → RamValidated s' ram)

/-! ## What comes before `measured_boot`: the RAM size, its checks, the validation

None of it writes memory or changes what is shared (`Mod … (fun _ => False)`), says nothing on
the trace a reviewer has to look at for a hand-over (`Quiet`), and stops only with 1, 2 or 9. -/

theorem validate_pages_mod (base n : UInt64) :
    Mod (Snpfw.Gen.Validate.validate_pages base n) (fun _ => False) := by
  unfold Snpfw.Gen.Validate.validate_pages Snpfw.Gen.Validate.validate_pages.loop1
    Snpfw.Gen.Validate.psc Snpfw.Gen.Validate.ghcb_msr
  refine Mod.bind (Mod.forRange _ _ _ fun _ _ => ?_) fun _ => Mod.pure _ _
  repeat' mod_step

theorem validate_pages_quiet (base n : UInt64) :
    Quiet (Snpfw.Gen.Validate.validate_pages base n) := by
  unfold Snpfw.Gen.Validate.validate_pages Snpfw.Gen.Validate.validate_pages.loop1
    Snpfw.Gen.Validate.psc Snpfw.Gen.Validate.ghcb_msr
  repeat' quiet_step

theorem validate_pages_stops (base n : UInt64) :
    Stops (Snpfw.Gen.Validate.validate_pages base n) [1, 2, 4, 5, 6, 7, 8, 9, 10] := by
  unfold Snpfw.Gen.Validate.validate_pages Snpfw.Gen.Validate.validate_pages.loop1
    Snpfw.Gen.Validate.psc Snpfw.Gen.Validate.ghcb_msr
  repeat' stops_step

theorem ok_after {α β : Type} {m : M α} {f : α → M β} {s s' : St} {v : β}
    {S : UInt64 → Prop} (hm : Mod m S) (e : (m >>= f) s = .ok v s') :
    ∃ a s1, m s = .ok a s1 ∧ Unchanged s s1 S ∧ f a s1 = .ok v s' := by
  obtain ⟨a, s1, e1, e2⟩ := bind_ok_inv e
  exact ⟨a, s1, e1, hm s a s1 e1, e2⟩

set_option maxRecDepth 100000 in
/-- The pages of `pageRun`, by number. -/
theorem pageRun_has (base : UInt64) : ∀ (m : Nat) (i : UInt64) (j : Nat), j < m →
    base.toNat + (i.toNat + m) * 4096 ≤ 2^64 →
    ∃ g ∈ Snpfw.Proofs.Validate.pageRun base i m, g.toNat = base.toNat + (i.toNat + j) * 4096 := by
  intro m
  induction m with
  | zero => intro i j hj; omega
  | succ m ih =>
    intro i j hj hb
    simp only [Snpfw.Proofs.Validate.pageRun, List.mem_cons]
    cases j with
    | zero =>
      exact ⟨_, Or.inl rfl, by rw [Snpfw.Proofs.Validate.page_toNat base i (by omega)]; omega⟩
    | succ k =>
      have hi := Snpfw.Proofs.Validate.toNat_succ i (by omega)
      obtain ⟨g, hg, hgn⟩ := ih (i + 1) k (by omega) (by rw [hi]; omega)
      exact ⟨g, Or.inr hg, by rw [hgn, hi]; omega⟩

/-- A run of `validate-pages` that returns leaves each of its pages validated. -/
theorem validated_of_ok {base n : UInt64} {s s1 : St} {v : UInt64}
    (e : Snpfw.Gen.Validate.validate_pages base n s = .ok v s1)
    (hfit : base.toNat + n.toNat * 4096 ≤ 2^64) :
    ∀ j, j < n.toNat → s1.rmp (UInt64.ofNat (base.toNat + j * 4096)) = true := by
  intro j hj
  obtain ⟨-, m, t, -, -, -, hok⟩ := Snpfw.Proofs.Validate.validate_pages_spec base n s
  simp only [e, stateOf, isOk] at hok
  obtain ⟨rfl, hall⟩ := hok trivial
  obtain ⟨g, hg, hgn⟩ := pageRun_has base _ 0 j hj (by simpa using hfit)
  have : g = UInt64.ofNat (base.toNat + j * 4096) := UInt64.toNat_inj.mp (by
    rw [hgn, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; simp)
  rw [← this]; exact hall g hg

theorem HandsOverVerified.of_table {s s1 s' : St}
    (hb : bytes s1 hash_table hash_area.toNat = bytes s hash_table hash_area.toNat)
    (hg : ∀ g, s.rmp g = true → s1.rmp g = true)
    (h : HandsOverVerified s1 s') : HandsOverVerified s s' := by
  unfold HandsOverVerified at *
  rw [hb] at h
  obtain ⟨a, b, c, d, pre, h1, h2, h3, h4, h5, h6, h7, h8, sd, h9, ram, zpk, hr⟩ := h
  exact ⟨a, b, c, d, pre, h1, h2, h3, h4, h5, h6, h7, h8, sd, h9, ram, zpk,
    fun hs => hr fun d hd p p1 p2 => hg _ (hs d hd p p1 p2)⟩

theorem le_congr (z z' : Nat → UInt8) : ∀ n off, (∀ j, j < n → z' (off + j) = z (off + j)) →
    le z' off n = le z off n
  | 0, _, _ => rfl
  | n + 1, off, h => by
    simp only [le]
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, le_congr z z' n (off + 1) fun j hj => by
      rw [show off + 1 + j = off + (j + 1) by omega]; exact h (j + 1) (by omega)]

theorem ccBlobOK_congr {z z' : Nat → UInt8} {b c t : UInt64} (h : CcBlobOK z b c t)
    (hz : ∀ k, k < 0x48 → z' k = z k) : CcBlobOK z' b c t := by
  have l : ∀ off, off + 8 ≤ 0x48 → le z' off 8 = le z off 8 := fun off ho =>
    le_congr z z' 8 off fun j hj => hz _ (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨by rw [l _ (by omega)]; exact h1, by rw [l _ (by omega)]; exact h2,
    by rw [l _ (by omega)]; exact h3, by rw [l _ (by omega)]; exact h4,
    by rw [l _ (by omega)]; exact h5, by rw [l _ (by omega)]; exact h6,
    by rw [l _ (by omega)]; exact h7, by rw [l _ (by omega)]; exact h8⟩

/-- `fresh-pages` writes its N pages only. -/
theorem fresh_pages_mod (base n : UInt64) (N : Nat) (hN : n.toNat * 4096 = N := by decide) :
    Mod (fresh_pages base n) (Region base N) := by
  unfold fresh_pages
  refine Mod.bind ((validate_pages_mod base n).mono fun _ h => h.elim) fun _ =>
    Mod.bind (Mod.forRange _ _ _ fun k hk => ?_) fun _ => Mod.pure _ _
  unfold fresh_pages.loop1
  refine Mod.bind (Mod.store8 _ _ ⟨k, ?_, by simp⟩) fun _ => Mod.pure _ _
  have : (n * 0x1000).toNat ≤ n.toNat * 4096 := by
    rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  simp only [UInt64.toNat_zero, Nat.sub_zero] at hk
  omega

theorem fresh_pages_quiet (base n : UInt64) : Quiet (fresh_pages base n) := by
  unfold fresh_pages fresh_pages.loop1
  repeat' (first | with_reducible exact validate_pages_quiet _ _ | quiet_step)

theorem fresh_pages_stops (base n : UInt64) : Stops (fresh_pages base n) [1, 2, 4, 5, 6, 7, 8, 9, 10] := by
  unfold fresh_pages fresh_pages.loop1
  repeat' (first | with_reducible exact validate_pages_stops _ _ | stops_step)

/-- `bios-pages` writes the BIOS area only, and only under SNP. -/
theorem bios_pages_mod (info : UInt64) : Mod (bios_pages info) (Region 0xF0000 0x10000) := by
  unfold bios_pages
  refine Mod.bind ((validate_pages_mod _ _).mono fun _ h => h.elim) fun _ => ?_
  dsimp only
  refine Mod.ite _ (fun _ => ?_) (fun _ => Mod.pure _ _)
  refine Mod.bind (Mod.forRange _ _ _ fun k hk => ?_) fun _ => Mod.pure _ _
  unfold bios_pages.loop1
  refine Mod.bind (Mod.store8 _ _ ⟨k, ?_, by simp⟩) fun _ => Mod.pure _ _
  simpa using hk

theorem bios_pages_quiet (info : UInt64) : Quiet (bios_pages info) := by
  unfold bios_pages bios_pages.loop1
  repeat' (first | with_reducible exact validate_pages_quiet _ _ | quiet_step)

theorem bios_pages_stops (info : UInt64) : Stops (bios_pages info) [1, 2, 4, 5, 6, 7, 8, 9, 10] := by
  unfold bios_pages bios_pages.loop1
  repeat' (first | with_reducible exact validate_pages_stops _ _ | stops_step)

theorem cc_blob_quiet (p c t : UInt64) : Quiet (Snpfw.Gen.Linux.cc_blob p c t) := by
  unfold Snpfw.Gen.Linux.cc_blob Snpfw.Gen.Linux.store_le Snpfw.Gen.Linux.store_le.loop1
  repeat' quiet_step

theorem cc_blob_stops (p c t : UInt64) {L : List UInt64} :
    Stops (Snpfw.Gen.Linux.cc_blob p c t) L := by
  unfold Snpfw.Gen.Linux.cc_blob Snpfw.Gen.Linux.store_le Snpfw.Gen.Linux.store_le.loop1
  repeat' stops_step

theorem acpi_tables_quiet (n : UInt64) : Quiet (Snpfw.Gen.Linux.acpi_tables n) := by
  unfold Snpfw.Gen.Linux.acpi_tables Snpfw.Gen.Linux.acpi_tables.loop1
  repeat' quiet_step

theorem acpi_tables_stops (n : UInt64) {L : List UInt64} : Stops (Snpfw.Gen.Linux.acpi_tables n) L := by
  unfold Snpfw.Gen.Linux.acpi_tables Snpfw.Gen.Linux.acpi_tables.loop1
  repeat' stops_step

theorem rom_main_handover (s : St) {v : UInt64} {s' : St}
    (hsh : ∀ x, s.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x)
    (e : rom_main s = .ok v s') : HandsOverVerified s s' := by
  unfold rom_main at e
  -- what rom-main writes before measured-boot: the fresh low pages and the CC blob
  let W : UInt64 → Prop := fun x => Region cc_page 0x48 x ∨ Region 0 0x1000 x ∨
    Region 0x9000 0x6000 x ∨ Region 0x16000 0xA000 x ∨ Region 0xC0000 0x30000 x ∨
    Region 0xF0000 0x10000 x ∨ Region 0x9FC00 664 x
  have no : ∀ {s1 s2 : St}, Unchanged s1 s2 (fun _ => False) → Unchanged s1 s2 W :=
    fun u => u.mono fun _ h => h.elim
  obtain ⟨ram, s1, e1, u1, e⟩ := ok_after (Snpfw.Proofs.Boot.fwcfg_u32_mod _ _) e
  try dsimp only at e
  obtain ⟨cpus, s1c, e1c, u1c, e⟩ := ok_after (Snpfw.Proofs.Boot.fwcfg_u32_mod _ _) e
  try dsimp only at e
  obtain ⟨gA, e⟩ := Snpfw.Proofs.Boot.guard_ok e
  obtain ⟨gB, e⟩ := Snpfw.Proofs.Boot.guard_ok e
  obtain ⟨gC, e⟩ := Snpfw.Proofs.Boot.guard_ok e
  obtain ⟨gD, e⟩ := Snpfw.Proofs.Boot.guard_ok e
  obtain ⟨gE, e⟩ := Snpfw.Proofs.Boot.guard_ok e
  obtain ⟨_, f1, ef1, v1, e⟩ := ok_after ((fresh_pages_mod 0 1 0x1000).mono
    (T := W) fun _ h => Or.inr (Or.inl h)) e
  obtain ⟨_, f2, ef2, v2, e⟩ := ok_after ((fresh_pages_mod 0x9000 6 0x6000).mono
    (T := W) fun _ h => Or.inr (Or.inr (Or.inl h))) e
  obtain ⟨_, f3, ef3, v3, e⟩ := ok_after ((fresh_pages_mod 0x16000 0xA 0xA000).mono
    (T := W) fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) e
  obtain ⟨_, sI, eI, uI, e⟩ := ok_after (S := fun _ => False) (by repeat' mod_step) e
  try dsimp only at e
  obtain ⟨_, s2, es2, u2, e⟩ := ok_after ((fresh_pages_mod 0xC0000 0x30 0x30000).mono
    (T := W) fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) e
  obtain ⟨_, sB, eB, uB, e⟩ := ok_after ((bios_pages_mod _).mono
    (T := W) fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) e
  obtain ⟨_, s4, e4, u4, e⟩ := ok_after (validate_pages_mod _ _) e
  obtain ⟨_, s5, e5, u5, e⟩ := ok_after (validate_pages_mod _ _) e
  obtain ⟨_, s6, e6, u6, e⟩ := ok_after (validate_pages_mod _ _) e
  obtain ⟨_, s7, e7, e⟩ := bind_ok_inv e
  have cc7 := cc_blob_spec _ _ _ e7
  have u7 : Unchanged s6 s7 W := (Snpfw.Proofs.Boot.cc_blob_mod _ _ _ _ _ _ e7).mono
    fun _ h => Or.inl h
  obtain ⟨_, s8, em, e⟩ := bind_ok_inv e
  have acok := acpi_tables_spec (by simpa [cpus_max] using Snpfw.Proofs.Boot.not_gt gD) em
  have um0 := Snpfw.Proofs.Boot.acpi_tables_mod _ _ _ _ em
  have um : Unchanged s7 s8 W :=
    um0.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  obtain ⟨sdv, s9, e9, e⟩ := bind_ok_inv e
  have hsd : (sdv = cc_page ∨ sdv = 0) ∧ s9 = s8 := by
    split at e9 <;> (cases e9; simp)
  obtain ⟨hsd, hs9⟩ := hsd
  rw [hs9] at e
  have u : Unchanged s s8 W :=
    ((((((((((((no u1).trans (no u1c)).trans v1).trans v2).trans v3).trans (no uI)).trans u2).trans uB).trans
      (no u4)).trans (no u5)).trans (no u6)).trans u7).trans um
  have hsh8 : ∀ x, s8.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x := by
    rw [u.1]; exact hsh
  obtain ⟨h, fr⟩ := measured_boot_handover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s8 (by decide) (by decide)
    (by decide) (by decide) (fun x hx => by priv) (fun x hx => by priv) (fun x hx => by priv)
    (fun x hx => by priv) (fun x hx => by priv)
    (fun x hx => ⟨by apart, by apart, by apart, by apart, by apart⟩)
    (fun x hx => ⟨by apart, by apart, by apart, by apart, by apart⟩)
    (fun x hx => ⟨by apart, by apart, by apart, by apart⟩)
    (fun x hx => ⟨by apart, by apart⟩) e
  -- the hashes table is not in W
  have hb : bytes s8 hash_table hash_area.toNat = bytes s hash_table hash_area.toNat :=
    bytes_keep u _ _ fun j hj => by
      have hx : Region hash_table hash_area.toNat (hash_table + UInt64.ofNat j) := ⟨j, hj, rfl⟩
      have n1 : ¬ Region cc_page 0x48 (hash_table + UInt64.ofNat j) := by apart
      have n2 : ¬ Region 0 0x1000 (hash_table + UInt64.ofNat j) := by apart
      have n3 : ¬ Region 0x9000 0x6000 (hash_table + UInt64.ofNat j) := by apart
      have n4 : ¬ Region 0x16000 0xA000 (hash_table + UInt64.ofNat j) := by apart
      have n5 : ¬ Region 0xC0000 0x30000 (hash_table + UInt64.ofNat j) := by apart
      have n6 : ¬ Region 0xF0000 0x10000 (hash_table + UInt64.ofNat j) := by apart
      have n7 : ¬ Region 0x9FC00 664 (hash_table + UInt64.ofNat j) := by apart
      rintro (h | h | h | h | h | h | h)
      · exact n1 h
      · exact n2 h
      · exact n3 h
      · exact n4 h
      · exact n5 h
      · exact n6 h
      · exact n7 h
  -- the RMP only gains Validated bits on the way (`Grows`)
  have gr1 := Snpfw.Proofs.Grows.fwcfg_u32_grows _ _ _ _ e1
  have gr1c := Snpfw.Proofs.Grows.fwcfg_u32_grows _ _ _ _ e1c
  have grf1 := Snpfw.Proofs.Grows.fresh_pages_grows _ _ _ _ _ ef1
  have grf2 := Snpfw.Proofs.Grows.fresh_pages_grows _ _ _ _ _ ef2
  have grf3 := Snpfw.Proofs.Grows.fresh_pages_grows _ _ _ _ _ ef3
  have grI := Snpfw.Proofs.Grows.ghcb_msr_grows _ _ _ _ eI
  have grs2 := Snpfw.Proofs.Grows.fresh_pages_grows _ _ _ _ _ es2
  have grB := Snpfw.Proofs.Grows.bios_pages_grows _ _ _ _ eB
  have gr4 := Snpfw.Proofs.Grows.validate_pages_grows _ _ _ _ _ e4
  have gr5 := Snpfw.Proofs.Grows.validate_pages_grows _ _ _ _ _ e5
  have gr6 := Snpfw.Proofs.Grows.validate_pages_grows _ _ _ _ _ e6
  have gr7 := Snpfw.Proofs.Grows.cc_blob_grows _ _ _ _ _ _ e7
  have grm := Snpfw.Proofs.Grows.acpi_tables_grows _ _ _ _ em
  have grF := Snpfw.Proofs.Grows.measured_boot_grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
  have to8 : ∀ g, s6.rmp g = true → s8.rmp g = true := fun g h => grm g (gr7 g h)
  have from6 : ∀ g, s6.rmp g = true → s'.rmp g = true := fun g h => grF g (to8 g h)
  have from5 : ∀ g, s5.rmp g = true → s'.rmp g = true := fun g h => from6 g (gr6 g h)
  have from4 : ∀ g, s4.rmp g = true → s'.rmp g = true := fun g h => from5 g (gr5 g h)
  have to4 : ∀ g, s.rmp g = true → s4.rmp g = true :=
    fun g h => gr4 g (grB g (grs2 g (grI g (grf3 g (grf2 g (grf1 g (gr1c g (gr1 g h))))))))
  -- the RAM size's checks
  have r1 : ram.toNat ≤ 0x80000000 := by
    have := Snpfw.Proofs.Boot.not_gt gA; simpa [ram_max] using this
  have r2 : 0x10000000 ≤ ram.toNat := by
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at gB; simpa using gB
  have r3 : ram.toNat % 4096 = 0 := by
    have := Snpfw.Proofs.Boot.not_gt gC
    rw [UInt64.toNat_and] at this
    have h12 : ram.toNat &&& 4095 = ram.toNat % 4096 := Nat.and_two_pow_sub_one_eq_mod ram.toNat 12
    simp only [UInt64.reduceToNat] at this
    omega
  have hn : (((ram - 0x100000) >>> 0xC) : UInt64).toNat = (ram.toNat - 0x100000) / 4096 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp [Nat.shiftRight_eq_div_pow]
  have hrv : Launched s8 → RamValidated s' ram := by
    intro hst p hp
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · by_cases a : p < 0x70
      · have := validated_of_ok e4 (by decide) (p - 0x40) (by simp; omega)
        rw [show (0x40000 : UInt64).toNat + (p - 0x40) * 4096 = p * 4096 by simp; omega] at this
        exact from4 _ this
      · by_cases b : p < 0x80
        · exact grF _ (hst.stack p (by omega) b)
        · have := validated_of_ok e5 (by decide) (p - 0x80) (by simp; omega)
          rw [show (0x80000 : UInt64).toNat + (p - 0x80) * 4096 = p * 4096 by simp; omega] at this
          exact from5 _ this
    · have := validated_of_ok e6 (by rw [hn]; simp; omega) (p - 0x100) (by rw [hn]; omega)
      rw [show (0x100000 : UInt64).toNat + (p - 0x100) * 4096 = p * 4096 by simp; omega] at this
      exact from6 _ this
  refine HandsOverVerified.of_table hb (fun g h => to8 g (gr6 g (gr5 g (to4 g h)))) ?_
  obtain ⟨ssz, ksz, isz, csz, pre, ht, h1, h2, h3, a1, a2, a3, zpk⟩ := h
  refine ⟨ssz, ksz, isz, csz, pre, ht, h1, h2, h3, a1, a2, a3, ?_, sdv, ?_, ram, zpk, hrv⟩
  · refine ⟨cpus.toNat, ?_, by simpa [cpus_max] using Snpfw.Proofs.Boot.not_gt gD, fun k hk => ?_⟩
    · simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at gE; simp only [UInt64.reduceToNat] at gE; omega
    have hx : Region Snpfw.Gen.Linux.acpi_base 664 (Snpfw.Gen.Linux.acpi_base + UInt64.ofNat k) := ⟨k, hk, rfl⟩
    rw [fr _ (by apart) (by apart) (by apart) (by apart) (by apart) (by apart)]
    exact acok k hk
  rcases hsd with rfl | rfl
  · refine Or.inr ⟨rfl, ccBlobOK_congr cc7 fun k hk => ?_⟩
    have hx : Region cc_page 0x48 (cc_page + UInt64.ofNat k) := ⟨k, hk, rfl⟩
    show s'.mem _ = s7.mem _
    rw [fr _ (by apart) (by apart) (by apart) (by apart) (by apart) (by apart)]
    exact um0.2 _ (by apart)
  · exact Or.inl rfl

/-- A run of `rom-main` that returns has handed over once, as its last event. -/
theorem rom_main_ok_last : OkLast rom_main := by
  unfold rom_main Snpfw.Gen.Validate.ghcb_msr
  repeat' (first
    | with_reducible refine OkLast.bind ?_ fun _ => ?_
    | with_reducible exact Snpfw.Proofs.Halt.fwcfg_u32_quiet
    | with_reducible exact validate_pages_quiet _ _
    | with_reducible exact fresh_pages_quiet _ _
    | with_reducible exact bios_pages_quiet _
    | with_reducible exact cc_blob_quiet _ _ _
    | with_reducible exact acpi_tables_quiet _
    | exact Snpfw.Proofs.Halt.measured_boot_ok_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | quiet_step)

theorem measured_boot_stops' (tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd : UInt64) :
    Stops (Snpfw.Gen.Boot.measured_boot tbl area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp ram sd)
      [1, 2, 4, 5, 6, 7, 8, 9, 10] :=
  (Snpfw.Proofs.Halt.measured_boot_stops _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mono fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with h | h | h | h | h <;> simp [h]

theorem rom_main_stops : Stops rom_main [1, 2, 4, 5, 6, 7, 8, 9, 10] := by
  unfold rom_main Snpfw.Gen.Validate.ghcb_msr
  repeat' (first
    | with_reducible exact Snpfw.Proofs.Halt.fwcfg_u32_stops
    | with_reducible exact validate_pages_stops _ _
    | with_reducible exact fresh_pages_stops _ _
    | with_reducible exact bios_pages_stops _
    | with_reducible exact cc_blob_stops _ _ _
    | with_reducible exact acpi_tables_stops _
    | with_reducible exact measured_boot_stops' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | stops_step)

theorem rom_main_stop_quiet : StopQuiet rom_main := by
  unfold rom_main Snpfw.Gen.Validate.ghcb_msr
  repeat' (first
    | with_reducible refine StopQuiet.bind ?_ fun _ => ?_
    | with_reducible refine StopQuiet.ite _ ?_ ?_
    | with_reducible exact StopQuiet.of_quiet (Quiet.pure _)
    | with_reducible exact StopQuiet.of_quiet (Quiet.fail _)
    | with_reducible exact Snpfw.Proofs.Halt.fwcfg_u32_quiet
    | with_reducible exact validate_pages_quiet _ _
    | with_reducible exact fresh_pages_quiet _ _
    | with_reducible exact bios_pages_quiet _
    | with_reducible exact cc_blob_quiet _ _ _
    | with_reducible exact acpi_tables_quiet _
    | exact Snpfw.Proofs.Halt.measured_boot_stop_quiet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | quiet_step)

/-- `HandsOverVerified` is about the trace and the memory only. -/
theorem HandsOverVerified.congr {s s1 s2 : St} (h : HandsOverVerified s s1)
    (ht : s2.trace = s1.trace) (hm : s2.mem = s1.mem) (hr : s2.rmp = s1.rmp) :
    HandsOverVerified s s2 := by
  obtain ⟨a, b, c, d, pre, h1, h2⟩ := h
  refine ⟨a, b, c, d, pre, by rw [ht]; exact h1, ?_⟩
  have hpg : pg s2 zp = pg s1 zp := by funext k; show s2.mem _ = s1.mem _; rw [hm]
  have hpc : pg s2 cc_page = pg s1 cc_page := by funext k; show s2.mem _ = s1.mem _; rw [hm]
  simp only [bytes, AcpiOK, RamValidated, hm, hr, hpg, hpc] at h2 ⊢
  exact h2

end Snpfw.Proofs.Rom
