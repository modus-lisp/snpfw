import Snpfw.Halts
import Snpfw.Gen.Rom
import Snpfw.Proofs.Validate
import Snpfw.Fwl.Footer

/-!
# No page is PVALIDATEd twice, over the whole run

`rom_main_once`: whatever the host does, and whether the run hands over or stops, the PVALIDATEs
of `rom-main` are 4 KB pages, aligned, each validated (never rescinded), all different, and none
of them a page that must not be validated (`Kept`): one the launch validated, the ROM, or one the
reset code made shared.  Why it matters: if the host puts another physical page under an address,
the new page is not validated and touching it faults; firmware that validated the address again
would accept the swap.

`Vals m L`: the pages `m` PVALIDATEs are `L`, in order, or a prefix of `L` if it stops.
`rom-main`'s list is `romPages`; `NoVal` procedures contribute nothing to it.  Nothing else in the
ROM executes PVALIDATE (`rom/handlers.S` has the instruction once, in the primitive).
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.Once
open Snpfw Snpfw.Gen.Validate Snpfw.Gen.Fwcfg Snpfw.Gen.Sha256 Snpfw.Gen.Hashes
  Snpfw.Gen.Linux Snpfw.Gen.Boot Snpfw.Gen.Rom Snpfw.Proofs.Validate

/-! ## The statement -/

/-- Pages the firmware must not PVALIDATE: the launch's (`Footer.lean`'s `snpPages`), the ROM, and
the ones `rom/handlers.S`'s `fw_setup` makes shared (`shared_kept`, `Proofs/Setup.lean`: the fw_cfg descriptor, the GHCB, the bounce buffer), and
0xf000, the page the waiting CPUs' stack would be in, which must stay not valid (`Proofs/ApPark.lean`). -/
def Kept (a : Nat) : Prop :=
  (∃ d ∈ Snpfw.Fwl.snpPages, d.1 ≤ a ∧ a < d.1 + d.2.1) ∨ 0xFFFF0000 ≤ a ∨
  (0xF000 ≤ a ∧ a < 0x11000) ∨ (0x15000 ≤ a ∧ a < 0x16000) ∨ (0x30000 ≤ a ∧ a < 0x40000)

/-- The PVALIDATEs in `t` are of different pages, each a whole, aligned 4 KB page asked to become
valid, none of them `Kept`. -/
def ValidatesOnce (t : List Ev) : Prop :=
  (pvals t).Nodup ∧ ∀ g z v, Ev.pvalidate g z v ∈ t →
    z = 0 ∧ v = 1 ∧ g.toNat % 4096 = 0 ∧ ¬ Kept g.toNat

/-- Since `s`, the firmware has PVALIDATEd as `ValidatesOnce` says. -/
def ValidatedOnce (s s' : St) : Prop := ∃ t, s'.trace = s.trace ++ t ∧ ValidatesOnce t

/-! ## Procedures that do not PVALIDATE -/

def NoPval (t : List Ev) : Prop := ∀ e ∈ t, ∀ g z v, e ≠ .pvalidate g z v

theorem noPval_additive : Additive NoPval where
  nil := fun _ h => nomatch h
  append := fun a b ha hb e he => (List.mem_append.mp he).elim (ha e) (hb e)

def NoVal {α : Type} (m : M α) : Prop := TraceProp m NoPval

private theorem noval_of {α : Type} {m : M α} (t : St → List Ev) (ht : ∀ s, NoPval (t s))
    (h : ∀ s, (stateOf (m s)).trace = s.trace ++ t s) : NoVal m :=
  fun s => ⟨t s, h s, ht s⟩

theorem NoVal.pure {α : Type} (a : α) : NoVal (Pure.pure a : M α) := TraceProp.pure noPval_additive a
theorem NoVal.fail {α : Type} (n : Nat) : NoVal (Prim.fail n : M α) := TraceProp.fail noPval_additive n
theorem NoVal.bind {α β : Type} {m : M α} {f : α → M β} (hm : NoVal m) (hf : ∀ a, NoVal (f a)) :
    NoVal (m >>= f) := TraceProp.bind noPval_additive hm hf
theorem NoVal.load8 (a : UInt64) : NoVal (Prim.load8 a) := TraceProp.load8 noPval_additive a
theorem NoVal.load64 (a : UInt64) : NoVal (Prim.load64 a) := TraceProp.load64 noPval_additive a
theorem NoVal.store8 (a v : UInt64) : NoVal (Prim.store8 a v) :=
  noval_of (fun _ => [.store a 1]) (fun _ e he x y z => by simp at he; subst he; simp)
    (fun s => by simp [Prim.store8, stateOf])
theorem NoVal.store64 (a v : UInt64) : NoVal (Prim.store64 a v) :=
  noval_of (fun _ => [.store a 8]) (fun _ e he x y z => by simp at he; subst he; simp)
    (fun s => by simp [Prim.store64, stateOf])
theorem NoVal.ioOut (w p v : UInt64) : NoVal (Prim.ioOut w p v) :=
  noval_of (fun _ => [.ioOut (Prim.ioWidth w) (p &&& 0xFFFF) (v &&& Prim.ioMask w)])
    (fun _ e he x y z => by simp at he; subst he; simp) (fun s => by simp [Prim.ioOut, stateOf])
theorem NoVal.ioIn (w p : UInt64) : NoVal (Prim.ioIn w p) :=
  noval_of (fun _ => [.ioIn (Prim.ioWidth w) (p &&& 0xFFFF)])
    (fun _ e he x y z => by simp at he; subst he; simp) (fun s => by simp [Prim.ioIn, stateOf])
theorem NoVal.vmgexitMsr (r : UInt64) : NoVal (Prim.vmgexitMsr r) :=
  noval_of (fun _ => [.msr r]) (fun _ e he x y z => by simp at he; subst he; simp)
    (fun s => by simp [Prim.vmgexitMsr, stateOf])
theorem NoVal.handover (a b : UInt64) : NoVal (Prim.handover a b) :=
  noval_of (fun _ => [.handover a b]) (fun _ e he x y z => by simp at he; subst he; simp)
    (fun s => by simp [Prim.handover, stateOf])

theorem NoVal.forRange (a b : UInt64) (f : UInt64 → M Unit) (hf : ∀ i, NoVal (f i)) :
    NoVal (Snpfw.forRange a b f) :=
  TraceProp.forRange noPval_additive f a b fun j _ _ => hf j

theorem NoVal.forFold {σ : Type} (a b : UInt64) (x : σ) (f : UInt64 → σ → M σ)
    (hf : ∀ i y, NoVal (f i y)) : NoVal (Snpfw.forFold a b x f) := by
  unfold Snpfw.forFold
  generalize b.toNat - a.toNat = n
  induction n generalizing a x with
  | zero => exact NoVal.pure x
  | succ n ih => exact NoVal.bind (hf a x) fun y => ih (a + 1) y

macro "noval_step" : tactic => `(tactic| first
  | with_reducible refine NoVal.bind ?_ fun _ => ?_
  | with_reducible exact NoVal.pure _ | with_reducible exact NoVal.fail _
  | with_reducible exact NoVal.load8 _ | with_reducible exact NoVal.load64 _
  | with_reducible exact NoVal.store8 _ _ | with_reducible exact NoVal.store64 _ _
  | with_reducible exact NoVal.ioIn _ _ | with_reducible exact NoVal.ioOut _ _ _
  | with_reducible exact NoVal.vmgexitMsr _ | with_reducible exact NoVal.handover _ _
  | with_reducible refine NoVal.forRange _ _ _ fun _ => ?_
  | with_reducible refine NoVal.forFold _ _ _ _ fun _ _ => ?_
  | split
  | (dsimp only))

theorem ghcb_msr_noval (r : UInt64) : NoVal (ghcb_msr r) := by
  unfold ghcb_msr
  repeat' (first
    | noval_step)

theorem psc_noval (g op : UInt64) : NoVal (psc g op) := by
  unfold psc
  repeat' (first
    | with_reducible exact ghcb_msr_noval _
    | noval_step)

theorem fwcfg_u32_noval (i : UInt64) : NoVal (fwcfg_u32 i) := by
  unfold fwcfg_u32
  repeat' (first
    | noval_step)

theorem store_be32_noval (a v : UInt64) : NoVal (store_be32 a v) := by
  unfold store_be32
  repeat' (first
    | noval_step)

theorem fwcfg_dma_noval (d b n : UInt64) : NoVal (fwcfg_dma d b n) := by
  unfold fwcfg_dma
  repeat' (first
    | with_reducible exact store_be32_noval _ _
    | noval_step)

theorem fwcfg_fetch_noval (i z d b sh de : UInt64) : NoVal (fwcfg_fetch i z d b sh de) := by
  unfold fwcfg_fetch
  repeat' (first
    | with_reducible exact fwcfg_dma_noval _ _ _
    | noval_step
    | unfold fwcfg_fetch.loop2
    | unfold fwcfg_fetch.fold1)

theorem padded_byte_noval (s l p k : UInt64) : NoVal (padded_byte s l p k) := by
  unfold padded_byte
  repeat' (first
    | noval_step)

theorem padded_word_noval (s l p k : UInt64) : NoVal (padded_word s l p k) := by
  unfold padded_word
  repeat' (first
    | with_reducible exact padded_byte_noval _ _ _ _
    | noval_step)

theorem sha256_noval (s l d : UInt64) : NoVal (sha256 s l d) := by
  unfold sha256
  repeat' (first
    | with_reducible exact padded_word_noval _ _ _ _
    | with_reducible exact padded_byte_noval _ _ _ _
    | noval_step
    | unfold sha256.fold1
    | unfold sha256.fold2
    | unfold sha256.loop3)

theorem load16_noval (a : UInt64) : NoVal (load16 a) := by
  unfold load16
  repeat' (first
    | noval_step)

theorem guid_at_noval (p g : UInt64) : NoVal (guid_at p g) := by
  unfold guid_at
  repeat' (first
    | noval_step
    | unfold guid_at.fold1)

theorem bytes_eq_noval (a b n : UInt64) : NoVal (bytes_eq a b n) := by
  unfold bytes_eq
  repeat' (first
    | noval_step
    | unfold bytes_eq.fold1)

theorem find_hash_noval (t a g : UInt64) : NoVal (find_hash t a g) := by
  unfold find_hash
  repeat' (first
    | with_reducible exact load16_noval _
    | with_reducible exact guid_at_noval _ _
    | noval_step
    | unfold find_hash.fold1)

theorem verify_blob_noval (t a g s l d : UInt64) : NoVal (verify_blob t a g s l d) := by
  unfold verify_blob
  repeat' (first
    | with_reducible exact find_hash_noval _ _ _
    | with_reducible exact sha256_noval _ _ _
    | with_reducible exact bytes_eq_noval _ _ _
    | noval_step)

theorem store_le_noval (a v n : UInt64) : NoVal (store_le a v n) := by
  unfold store_le
  repeat' (first
    | noval_step
    | unfold store_le.loop1)

theorem e820_entry_noval (z i a s t : UInt64) : NoVal (e820_entry z i a s t) := by
  unfold e820_entry
  repeat' (first
    | with_reducible exact store_le_noval _ _ _
    | noval_step)

theorem linux_zero_page_noval (z k i s c r d : UInt64) : NoVal (linux_zero_page z k i s c r d) := by
  unfold linux_zero_page
  repeat' (first
    | with_reducible exact store_le_noval _ _ _
    | with_reducible exact e820_entry_noval _ _ _ _ _
    | noval_step
    | unfold linux_zero_page.loop1
    | unfold linux_zero_page.loop2)

theorem cc_blob_noval (p c t : UInt64) : NoVal (cc_blob p c t) := by
  unfold cc_blob
  repeat' (first
    | with_reducible exact store_le_noval _ _ _
    | noval_step)

theorem acpi_tables_noval (n : UInt64) : NoVal (acpi_tables n) := by
  unfold acpi_tables
  repeat' (first
    | noval_step
    | unfold acpi_tables.loop1)

theorem measured_boot_noval (a b c d e f g h i j k l m n o : UInt64) : NoVal (measured_boot a b c d e f g h i j k l m n o) := by
  unfold measured_boot
  repeat' (first
    | with_reducible exact fwcfg_u32_noval _
    | with_reducible exact fwcfg_fetch_noval _ _ _ _ _ _
    | with_reducible exact verify_blob_noval _ _ _ _ _ _
    | with_reducible exact linux_zero_page_noval _ _ _ _ _ _ _
    | noval_step)

/-! ## The pages a procedure validates, in order -/

/-- Every PVALIDATE in `t` is of a 4 KB page, asked to become valid. -/
def Only4K (t : List Ev) : Prop := ∀ g z v, Ev.pvalidate g z v ∈ t → z = 0 ∧ v = 1

/-- The pages `m` PVALIDATEs are `L`, in order, or a prefix of `L` if it stops. -/
def Vals {α : Type} (m : M α) (L : List UInt64) : Prop :=
  ∀ s, ∃ t, (stateOf (m s)).trace = s.trace ++ t ∧ Only4K t ∧ pvals t <+: L ∧
    (isOk (m s) = true → pvals t = L)

theorem pvals_noPval : ∀ t, NoPval t → pvals t = []
  | [], _ => rfl
  | e :: t, h => by
    have ht := pvals_noPval t fun e' he' => h e' (List.mem_cons_of_mem _ he')
    cases e with
    | pvalidate g z v => exact absurd rfl (h _ List.mem_cons_self g z v)
    | _ => simpa [pvals] using ht

theorem mem_pvals {g z v : UInt64} : ∀ {t : List Ev}, Ev.pvalidate g z v ∈ t → g ∈ pvals t
  | e :: t, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [pvals]
    · have := mem_pvals h
      cases e <;> simp [pvals, this]

theorem Vals.of_noval {α : Type} {m : M α} (h : NoVal m) : Vals m [] := fun s => by
  obtain ⟨t, ht, hn⟩ := h s
  have hp := pvals_noPval t hn
  exact ⟨t, ht, fun g z v he => absurd rfl (hn _ he g z v), by rw [hp]; exact List.nil_prefix, fun _ => hp⟩

theorem Vals.fail_bind {α β : Type} (c : Nat) (f : α → M β) (L : List UInt64) :
    Vals (Prim.fail c >>= f) L := fun s =>
  ⟨[], (List.append_nil _).symm, (fun _ _ _ h => nomatch h), List.nil_prefix, fun h => by cases h⟩

theorem Vals.bind {α β : Type} {m : M α} {f : α → M β} {L1 L2 : List UInt64} (hm : Vals m L1)
    (hf : ∀ a, Vals (f a) L2) : Vals (m >>= f) (L1 ++ L2) := by
  intro s
  obtain ⟨t1, ht1, h41, hp1, ho1⟩ := hm s
  cases h : m s with
  | error e s1 =>
    rw [bind_err h]
    simp only [h, stateOf] at ht1
    exact ⟨t1, ht1, h41, hp1.trans (List.prefix_append _ _), fun h => nomatch h⟩
  | ok a s1 =>
    rw [bind_ok h]
    simp only [h, stateOf] at ht1
    have e1 := ho1 (by rw [h]; rfl)
    obtain ⟨t2, ht2, h42, hp2, ho2⟩ := hf a s1
    refine ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc], fun g z v he =>
      (List.mem_append.mp he).elim (h41 g z v) (h42 g z v), ?_, fun h' => ?_⟩
    · rw [pvals_append, e1]; exact (List.prefix_append_right_inj L1).mpr hp2
    · rw [pvals_append, e1, ho2 h']

/-- What follows `m` validates nothing. -/
theorem Vals.last {α β : Type} {m : M α} {f : α → M β} {L : List UInt64} (hm : Vals m L)
    (hf : ∀ a, NoVal (f a)) : Vals (m >>= f) L := by
  have := hm.bind fun a => Vals.of_noval (hf a)
  rwa [List.append_nil] at this

/-- `m` validates nothing. -/
theorem Vals.after {α β : Type} {m : M α} {f : α → M β} {L : List UInt64} (hm : NoVal m)
    (hf : ∀ a, Vals (f a) L) : Vals (m >>= f) L := (Vals.of_noval hm).bind hf

theorem Vals.ite {α : Type} {L : List UInt64} (c : Prop) [Decidable c] {a b : M α}
    (ha : c → Vals a L) (hb : ¬ c → Vals b L) : Vals (if c then a else b) L := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

/-! ## validate-pages, fresh-pages, bios-pages -/

theorem only4K_additive : Additive Only4K where
  nil := fun _ _ _ h => nomatch h
  append := fun _ _ ha hb g z v he => (List.mem_append.mp he).elim (ha g z v) (hb g z v)

theorem noPval_only4K {t : List Ev} (h : NoPval t) : Only4K t :=
  fun g z v he => absurd rfl (h _ he g z v)

theorem pvalidate_4K (g : UInt64) : TraceProp (Prim.pvalidate g 0 1) Only4K := fun s =>
  ⟨[.pvalidate g 0 1], by simp only [Prim.pvalidate]; (repeat' split) <;> simp [stateOf],
    fun _ _ _ he => by simp at he; exact he.2⟩

theorem validate_pages_4K (b n : UInt64) : TraceProp (validate_pages b n) Only4K := by
  unfold validate_pages
  refine TraceProp.bind only4K_additive
    (TraceProp.forRange only4K_additive _ _ _ fun i _ _ => ?_) fun _ => TraceProp.pure only4K_additive _
  unfold validate_pages.loop1
  refine TraceProp.bind only4K_additive ((psc_noval _ _).mono fun _ => noPval_only4K) fun _ =>
    TraceProp.bind only4K_additive (pvalidate_4K _) fun _ => ?_
  refine TraceProp.mono (P := NoPval) ?_ fun _ => noPval_only4K
  show NoVal _
  repeat' noval_step

theorem pageRun_prefix (b : UInt64) : ∀ (m n : Nat) (i : UInt64), m ≤ n →
    pageRun b i m <+: pageRun b i n
  | 0, _, _, _ => List.nil_prefix
  | m + 1, n + 1, i, h => by
    simp only [pageRun]
    exact (List.prefix_cons_inj _).mpr (pageRun_prefix b m n (i + 1) (by omega))

theorem validate_pages_vals (b n : UInt64) : Vals (validate_pages b n) (pageRun b 0 n.toNat) := by
  intro s
  obtain ⟨-, m, t, hm, ht, hp, hok⟩ := validate_pages_spec b n s
  obtain ⟨t', ht', h4⟩ := validate_pages_4K b n s
  have : t' = t := List.append_cancel_left (ht'.symm.trans ht)
  subst this
  exact ⟨t', ht, h4, by rw [hp]; exact pageRun_prefix _ _ _ _ hm,
    fun h => by rw [hp, (hok h).1]⟩

theorem fresh_pages_vals (b n : UInt64) : Vals (fresh_pages b n) (pageRun b 0 n.toNat) := by
  unfold fresh_pages
  refine (validate_pages_vals b n).last fun _ => ?_
  unfold fresh_pages.loop1
  repeat' noval_step

theorem bios_pages_vals (info : UInt64) : Vals (bios_pages info) (pageRun 0xF0000 0 0x10) := by
  unfold bios_pages
  refine (validate_pages_vals _ _).last fun _ => ?_
  unfold bios_pages.loop1
  repeat' noval_step

/-! ## rom-main -/

/-- The pages `rom-main` validates, in order, with `ram` bytes of RAM. -/
def romPages (ram : UInt64) : List UInt64 :=
  pageRun 0 0 1 ++ (pageRun 0x9000 0 6 ++ (pageRun 0x16000 0 10 ++ (pageRun 0xC0000 0 0x30 ++
    (pageRun 0xF0000 0 0x10 ++ (pageRun 0x40000 0 0x30 ++ (pageRun 0x80000 0 0x20 ++
      pageRun 0x100000 0 ((ram - 0x100000) >>> 0xC).toNat))))))

/-- The RAM sizes `rom-main` goes on with. -/
def RamOK (ram : UInt64) : Prop := 0x10000000 ≤ ram.toNat ∧ ram.toNat ≤ 0x80000000

instance (ram : UInt64) : Decidable (RamOK ram) := by unfold RamOK; infer_instance

theorem rom_main_vals (s : St) : ∃ ram, RamOK ram ∧ ∃ t,
    (stateOf (rom_main s)).trace = s.trace ++ t ∧ Only4K t ∧ pvals t <+: romPages ram := by
  unfold rom_main
  obtain ⟨t1, ht1, hn1⟩ := fwcfg_u32_noval ram_size_item s
  cases h : fwcfg_u32 ram_size_item s with
  | error e s1 =>
    rw [bind_err h]
    simp only [h, stateOf] at ht1
    exact ⟨0x10000000, by decide, t1, ht1, noPval_only4K hn1, by
      rw [pvals_noPval _ hn1]; exact List.nil_prefix⟩
  | ok ram s1 =>
    rw [bind_ok h]
    simp only [h, stateOf] at ht1
    -- what follows validates nothing unless the size passed the checks
    have key : ∀ {f : M UInt64}, Vals f (if RamOK ram then romPages ram else []) →
        ∃ ram, RamOK ram ∧ ∃ t, (stateOf (f s1)).trace = s.trace ++ t ∧ Only4K t ∧
          pvals t <+: romPages ram := fun {f} hf => by
      obtain ⟨t2, ht2, h4, hp, -⟩ := hf s1
      have ht : (stateOf (f s1)).trace = s.trace ++ (t1 ++ t2) := by
        rw [ht2, ht1, List.append_assoc]
      have h4' := only4K_additive.append _ _ (noPval_only4K hn1) h4
      by_cases hr : RamOK ram
      · rw [ite_eq_left hr] at hp
        exact ⟨ram, hr, _, ht, h4', by rw [pvals_append, pvals_noPval _ hn1]; exact hp⟩
      · rw [ite_eq_right hr] at hp
        exact ⟨0x10000000, by decide, _, ht, h4', by
          rw [pvals_append, pvals_noPval _ hn1, List.prefix_nil.mp hp]; exact List.nil_prefix⟩
    refine key ?_
    refine Vals.after (fwcfg_u32_noval _) fun cpus => ?_
    dsimp only
    refine Vals.ite _ (fun _ => Vals.fail_bind _ _ _) fun gA => ?_
    refine Vals.ite _ (fun _ => Vals.fail_bind _ _ _) fun gB => ?_
    refine Vals.ite _ (fun _ => Vals.fail_bind _ _ _) fun _ => ?_
    refine Vals.ite _ (fun _ => Vals.fail_bind _ _ _) fun _ => ?_
    refine Vals.ite _ (fun _ => Vals.fail_bind _ _ _) fun _ => ?_
    have hr : RamOK ram := by
      simp only [decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, ram_max, Nat.not_lt] at gA gB
      exact ⟨gB, gA⟩
    rw [ite_eq_left hr]
    unfold romPages
    refine (fresh_pages_vals _ _).bind fun _ => (fresh_pages_vals _ _).bind fun _ =>
      (fresh_pages_vals _ _).bind fun _ => Vals.after (ghcb_msr_noval _) fun info =>
      (fresh_pages_vals _ _).bind fun _ => (bios_pages_vals _).bind fun _ =>
      (validate_pages_vals _ _).bind fun _ => (validate_pages_vals _ _).bind fun _ =>
      (validate_pages_vals _ _).last fun _ => ?_
    repeat' (first
      | with_reducible exact cc_blob_noval _ _ _
      | with_reducible exact acpi_tables_noval _
      | with_reducible exact measured_boot_noval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | noval_step)

/-! ## The pages are different, and not `Kept` -/

theorem nodup_append' {a b : List UInt64} (ha : a.Nodup) (hb : b.Nodup)
    (h : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨ha, hb, fun x hx y hy e => h x hx (e ▸ hy)⟩

/-- Where the pages of a run are. -/
theorem run_at {b : UInt64} {m : Nat} {g : UInt64} (h : g ∈ pageRun b 0 m)
    (hb : b.toNat + m * 4096 ≤ 2^64) : ∃ j, j < m ∧ g.toNat = b.toNat + j * 4096 := by
  obtain ⟨j, hj, hg⟩ := pageRun_mem b m 0 g (by simpa using hb) h
  exact ⟨j, hj, by simpa using hg⟩

theorem high_count {ram : UInt64} (h : RamOK ram) :
    ((ram - 0x100000) >>> 0xC).toNat ≤ 0x7FF00 := by
  obtain ⟨h1, h2⟩ := h
  rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; simp; omega)]
  simp [Nat.shiftRight_eq_div_pow]
  omega

/-- A run's bounds and alignment, the fit discharged on the spot. -/
macro "fits" : tactic => `(tactic| first | decide | (simp; done) | (simp; omega))

/-- The page numbers of `romPages`. -/
theorem romPages_at {ram : UInt64} (h : RamOK ram) {g : UInt64} (hg : g ∈ romPages ram) :
    ∃ p, g.toNat = p * 4096 ∧ (p < 1 ∨ 9 ≤ p ∧ p < 0xF ∨ 0x16 ≤ p ∧ p < 0x20 ∨
      0xC0 ≤ p ∧ p < 0xF0 ∨ 0xF0 ≤ p ∧ p < 0x100 ∨ 0x40 ≤ p ∧ p < 0x70 ∨ 0x80 ≤ p ∧ p < 0xA0 ∨
      0x100 ≤ p ∧ p < 0x80000) := by
  have hc := high_count h
  unfold romPages at hg
  generalize ((ram - 0x100000) >>> 0xC).toNat = n at hg hc
  simp only [List.mem_append] at hg
  rcases hg with hg | hg | hg | hg | hg | hg | hg | hg <;>
    obtain ⟨j, hj, e⟩ := run_at hg (by fits) <;>
    simp only [UInt64.reduceToNat, UInt64.toNat_zero] at e
  · exact ⟨j, by omega, by omega⟩
  · exact ⟨9 + j, by omega, by omega⟩
  · exact ⟨0x16 + j, by omega, by omega⟩
  · exact ⟨0xC0 + j, by omega, by omega⟩
  · exact ⟨0xF0 + j, by omega, by omega⟩
  · exact ⟨0x40 + j, by omega, by omega⟩
  · exact ⟨0x80 + j, by omega, by omega⟩
  · exact ⟨0x100 + j, by omega, by omega⟩

theorem romPages_nodup {ram : UInt64} (h : RamOK ram) : (romPages ram).Nodup := by
  have hc := high_count h
  unfold romPages
  generalize ((ram - 0x100000) >>> 0xC).toNat = n at hc
  have nd : ∀ (b : UInt64) (m : Nat), b.toNat + m * 4096 ≤ 2^64 → (pageRun b 0 m).Nodup :=
    fun b m hb => pageRun_nodup b m 0 (by simpa using hb)
  -- two runs whose ranges do not meet share no page
  have ap : ∀ {b c : UInt64} {m k : Nat} {x : UInt64}, x ∈ pageRun b 0 m → x ∈ pageRun c 0 k →
      b.toNat + m * 4096 ≤ 2^64 → c.toNat + k * 4096 ≤ 2^64 →
      (b.toNat + m * 4096 ≤ c.toNat ∨ c.toNat + k * 4096 ≤ b.toNat) → False := by
    intro b c m k x hx hy h1 h2 h3
    obtain ⟨i, hi, e⟩ := run_at hx h1
    obtain ⟨j, hj, e'⟩ := run_at hy h2
    omega
  refine nodup_append' (nd _ _ (by fits)) (nodup_append' (nd _ _ (by fits))
    (nodup_append' (nd _ _ (by fits)) (nodup_append' (nd _ _ (by fits))
    (nodup_append' (nd _ _ (by fits)) (nodup_append' (nd _ _ (by fits))
    (nodup_append' (nd _ _ (by fits)) (nd _ _ (by fits)) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
  · intro x hx hy
    try simp only [List.mem_append] at hy
    repeat' first
      | exact ap hx hy (by fits) (by fits) (by fits)
      | (rcases hy with hy | hy)

theorem romPages_not_kept {ram : UInt64} (h : RamOK ram) {g : UInt64} (hg : g ∈ romPages ram) :
    g.toNat % 4096 = 0 ∧ ¬ Kept g.toNat := by
  obtain ⟨p, e, hp⟩ := romPages_at h hg
  refine ⟨by omega, ?_⟩
  simp only [Kept, Snpfw.Fwl.snpPages, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  omega

/-- **No page is PVALIDATEd twice, over the whole run.**  Every run of `rom-main`, whatever the
host does and whether it hands over or stops. -/
theorem rom_main_once (s : St) :
    ∃ t, (stateOf (rom_main s)).trace = s.trace ++ t ∧ ValidatesOnce t := by
  obtain ⟨ram, hr, t, ht, h4, hp⟩ := rom_main_vals s
  refine ⟨t, ht, (romPages_nodup hr).sublist hp.sublist, fun g z v he => ?_⟩
  obtain ⟨hz, hv⟩ := h4 g z v he
  exact ⟨hz, hv, romPages_not_kept hr (hp.subset (mem_pvals he))⟩

end Snpfw.Proofs.Once
