import Snpfw.Proofs.Rom
import Snpfw.Proofs.Touch

/-!
# The firmware touches only private, validated memory, but for two shared buffers

`rom_main_touches`: in every run of `rom-main`, whatever the host does and whether it hands over
or stops, each byte loaded or stored (`St.seen`) is `TouchOK`:

* the only shared bytes loaded are the bounce buffer's, and the only shared bytes stored are the
  16 of the fw_cfg DMA descriptor (`fw_reset32` maps those two areas without the C-bit);
* every other byte is private and, if the launch validated the pages the footer lists
  (`Launched`), on a page validated at that moment, so no load or store faults (#VC 0x404);
* no byte of the secrets page is touched, so nothing the firmware writes anywhere depends on it;
* no byte of the stack's pages (0x70000-0x7ffff) or of the GHCB page is touched, so the compiled
  code's stack, which its model keeps apart, can be in the same memory (`Proofs/OneMemory.lean`);
* no byte of the ROM's pages is touched, so the memory there stays as at reset;
* no byte of the page tables (0x1000-0x6fff, 0x8000-0x8fff) is touched, so the mappings stay as the set-up left them.

The stack's own accesses and the code are not in the record: the compiled code's stack is
0x70000-0x7ffff, which the launch validated, and the code is the ROM.
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.Rom
open Snpfw Snpfw.Gen.Validate Snpfw.Gen.Fwcfg Snpfw.Gen.Linux Snpfw.Gen.Boot Snpfw.Gen.Rom
  Snpfw.Proofs.Boot Snpfw.Proofs.Hashes Snpfw.Proofs.Touch

/-- A byte the firmware may touch, in a run from `s0`. -/
def TouchOK (s0 : St) (a : Access) : Prop :=
  ¬ Region secrets_page 4096 a.addr ∧ ¬ Region stack_pages 0x10000 a.addr ∧ ¬ Region ghcb_page 4096 a.addr ∧ ¬ Region rom_pages 0x10000 a.addr ∧ ¬ Region tables_pages 0x6000 a.addr ∧ ¬ Region pt_page 0x1000 a.addr ∧
  ((a.write = false ∧ Region bounce 0x10000 a.addr) ∨ (a.write = true ∧ Region desc 16 a.addr) ∨
    (s0.shared a.addr = false ∧ (Launched s0 → a.valid = true)))

/-- Every byte touched since `s0` was one the firmware may touch. -/
def TouchesOK (s0 s : St) : Prop := ∃ l, s.seen = s0.seen ++ l ∧ ∀ a ∈ l, TouchOK s0 a

theorem TouchesOK.before {s0 s1 s2 : St} (h : TouchesOK s0 s2) (h1 : s0.seen <+: s1.seen)
    (h2 : s1.seen <+: s2.seen) : TouchesOK s0 s1 := by
  obtain ⟨l, e, hl⟩ := h
  obtain ⟨l1, e1⟩ := h1
  obtain ⟨l2, e2⟩ := h2
  refine ⟨l1, e1.symm, fun a ha => hl a ?_⟩
  have : l = l1 ++ l2 := by
    rw [← e1, e, List.append_assoc] at e2
    exact (List.append_cancel_left e2).symm
  rw [this]; exact List.mem_append_left _ ha

/-! ## Walking the run -/

/-- The run so far, from `s0` to `s`. -/
def Path (s0 s : St) : Prop := TouchesOK s0 s ∧ ∀ g, s0.rmp g = true → s.rmp g = true

/-- A byte that may be touched now. -/
def Fine (s0 s : St) (w : Bool) (x : UInt64) : Prop :=
  ¬ Region secrets_page 4096 x ∧ ¬ Region stack_pages 0x10000 x ∧ ¬ Region ghcb_page 4096 x ∧ ¬ Region rom_pages 0x10000 x ∧ ¬ Region tables_pages 0x6000 x ∧ ¬ Region pt_page 0x1000 x ∧
  ((w = false ∧ Region bounce 0x10000 x) ∨ (w = true ∧ Region desc 16 x) ∨
    (s0.shared x = false ∧ (Launched s0 → s.rmp (pageOf x) = true)))

theorem Path.run {α : Type} {s0 s : St} {m : M α} {A : Bool → UInt64 → Prop} {P : α → Prop}
    (h : Path s0 s) (hm : Acc m A P) (hA : ∀ w x, A w x → Fine s0 s w x) :
    Path s0 (stateOf (m s)) := by
  obtain ⟨⟨l, e, hl⟩, g⟩ := h
  obtain ⟨⟨l2, e2, hl2⟩, g2, -⟩ := hm s
  refine ⟨⟨l ++ l2, by rw [e2, e, List.append_assoc], fun a ha => ?_⟩, fun x hx => g2 x (g x hx)⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact hl a ha
  · obtain ⟨h1, h2⟩ := hl2 a ha
    obtain ⟨n, n', n'', n''', n4, n5, f⟩ := hA _ _ h1
    refine ⟨n, n', n'', n''', n4, n5, f.imp id (Or.imp id fun ⟨p, v⟩ => ⟨p, fun hL => h2 (v hL)⟩)⟩

theorem Path.then {α β : Type} {s0 s : St} {m : M α} {f : α → M β}
    (h : Path s0 (stateOf (m s)))
    (k : ∀ a s1, m s = .ok a s1 → Path s0 s1 → Path s0 (stateOf (f a s1))) :
    Path s0 (stateOf ((m >>= f) s)) := by
  cases e : m s with
  | error c s1 => rw [bind_err e]; rw [e] at h; exact h
  | ok a s1 => rw [bind_ok e]; rw [e] at h; exact k a s1 e h

/-- A step, and what comes after it, which may use that the RMP only grew. -/
theorem Path.step {α β : Type} {s0 s : St} {m : M α} {f : α → M β} {A : Bool → UInt64 → Prop}
    {P : α → Prop} (h : Path s0 s) (hm : Acc m A P) (hA : ∀ w x, A w x → Fine s0 s w x)
    (k : ∀ a s1, m s = .ok a s1 → (∀ g, s.rmp g = true → s1.rmp g = true) → Path s0 s1 →
      Path s0 (stateOf (f a s1))) : Path s0 (stateOf ((m >>= f) s)) :=
  (h.run hm hA).then fun a s1 e h1 => k a s1 e (by
    have := (hm s).2.1; rw [e] at this; exact this) h1

/-- A check that stops. -/
theorem Path.guard {α β : Type} {s0 s : St} (h : Path s0 s) (c : Prop) [Decidable c] {n : Nat}
    {f : α → M β} {m : M β} (k : ¬ c → Path s0 (stateOf (m s))) :
    Path s0 (stateOf ((if c then Prim.fail n >>= f else m) s)) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h
  · rw [ite_eq_right hc]; exact k hc

/-- Nothing touched. -/
theorem nothing {s0 s : St} : ∀ (w : Bool) x, (fun _ _ => False : Bool → UInt64 → Prop) w x →
    Fine s0 s w x := fun _ _ h => h.elim

/-! ## Validated pages -/

/-- The pages numbered `lo` to `hi - 1` are validated. -/
def PagesValid (s : St) (lo hi : Nat) : Prop :=
  ∀ p, lo ≤ p → p < hi → s.rmp (UInt64.ofNat (p * 4096)) = true

theorem pageOf_eq (x : UInt64) : pageOf x = UInt64.ofNat (x.toNat / 4096 * 4096) := by
  have hx := x.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [toNat_ofNat_small (by omega)]
  unfold pageOf
  have hm : (x % 0x1000).toNat = x.toNat % 4096 := by rw [UInt64.toNat_mod]; rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hm]; exact Nat.mod_le _ _), hm]
  omega

theorem PagesValid.at {s : St} {lo hi : Nat} (h : PagesValid s lo hi) {x : UInt64}
    (h1 : lo * 4096 ≤ x.toNat) (h2 : x.toNat < hi * 4096) : s.rmp (pageOf x) = true := by
  rw [pageOf_eq]; exact h _ (by omega) (by omega)

theorem PagesValid.grow {s s1 : St} {lo hi : Nat} (h : PagesValid s lo hi)
    (g : ∀ x, s.rmp x = true → s1.rmp x = true) : PagesValid s1 lo hi :=
  fun p h1 h2 => g _ (h p h1 h2)

/-- A run of `validate-pages` that returns. -/
theorem pages_of_ok {base n : UInt64} {s s1 : St} {v : UInt64} (e : validate_pages base n s = .ok v s1)
    (lo hi : Nat) (hb : base.toNat = lo * 4096) (hn : hi ≤ lo + n.toNat)
    (hfit : base.toNat + n.toNat * 4096 ≤ 2^64) : PagesValid s1 lo hi := fun p h1 h2 => by
  have := validated_of_ok e hfit (p - lo) (by omega)
  rwa [show base.toNat + (p - lo) * 4096 = p * 4096 by omega] at this

/-- The launch's pages, as they are later. -/
theorem launch_at {s0 s : St} (g : ∀ x, s0.rmp x = true → s.rmp x = true) (hL : Launched s0)
    (d : Nat × Nat × Nat) (hd : d ∈ Snpfw.Fwl.snpPages) (hd4 : d.1 % 4096 = 0) {x : UInt64}
    (h1 : d.1 ≤ x.toNat) (h2 : x.toNat < d.1 + d.2.1) : s.rmp (pageOf x) = true := by
  rw [pageOf_eq]; exact g _ (hL d hd _ (by omega) (by omega))

/-! ## fresh-pages and bios-pages: validated, then zeroed -/

/-- Zeroing the pages just validated. -/
theorem zero_path {s0 s s1 : St} {v : UInt64} (b n : UInt64) (N : Nat) (lo : Nat)
    (hb : b.toNat = lo * 4096) (hN : N ≤ n.toNat * 4096) (hfit : b.toNat + n.toNat * 4096 ≤ 2^64)
    (hr : ∀ x, Region b N x → ¬ Region secrets_page 4096 x ∧ ¬ Region stack_pages 0x10000 x ∧ ¬ Region ghcb_page 4096 x ∧ ¬ Region rom_pages 0x10000 x ∧ ¬ Region tables_pages 0x6000 x ∧ ¬ Region pt_page 0x1000 x ∧ s0.shared x = false)
    (e : validate_pages b n s = .ok v s1) :
    ∀ w x, (w = true ∧ Region b N x) → Fine s0 s1 w x := by
  intro w x ⟨_, hx⟩
  obtain ⟨h1, h1', h1'', h1''', h4, h5, h2⟩ := hr x hx
  obtain ⟨b1, b2⟩ := region_bounds hx (by omega)
  exact ⟨h1, h1', h1'', h1''', h4, h5, .inr (.inr ⟨h2, fun _ =>
    (pages_of_ok e lo (lo + n.toNat) hb (by omega) hfit).at (by omega) (by omega)⟩)⟩

theorem fresh_path {s0 s : St} (h : Path s0 s) (b n : UInt64) (N : Nat) (lo : Nat)
    (hb : b.toNat = lo * 4096) (hN : N = n.toNat * 4096) (hfit : b.toNat + n.toNat * 4096 ≤ 2^64)
    (hr : ∀ x, Region b N x → ¬ Region secrets_page 4096 x ∧ ¬ Region stack_pages 0x10000 x ∧ ¬ Region ghcb_page 4096 x ∧ ¬ Region rom_pages 0x10000 x ∧ ¬ Region tables_pages 0x6000 x ∧ ¬ Region pt_page 0x1000 x ∧ s0.shared x = false) :
    Path s0 (stateOf (fresh_pages b n s)) := by
  unfold fresh_pages
  refine h.step (validate_pages_acc _ _) nothing fun v s1 e _ h1 => ?_
  refine h1.run (P := fun _ => True) (Acc.bind (Acc.forRange _ _ _ fun k hk => ?_) fun _ _ =>
    Acc.pure _ trivial) (zero_path b n N lo hb (by omega) hfit hr e)
  unfold fresh_pages.loop1
  refine Acc.bind (Acc.store8 _ _ ⟨rfl, k, ?_, by simp⟩) fun _ _ => Acc.pure _ trivial
  have : (n * 0x1000).toNat ≤ n.toNat * 4096 := by
    rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  simp only [UInt64.toNat_zero, Nat.sub_zero] at hk
  omega

theorem bios_path {s0 s : St} (h : Path s0 s) (info : UInt64)
    (hr : ∀ x, Region 0xF0000 0x10000 x → ¬ Region secrets_page 4096 x ∧ ¬ Region stack_pages 0x10000 x ∧ ¬ Region ghcb_page 4096 x ∧ ¬ Region rom_pages 0x10000 x ∧ ¬ Region tables_pages 0x6000 x ∧ ¬ Region pt_page 0x1000 x ∧ s0.shared x = false) :
    Path s0 (stateOf (bios_pages info s)) := by
  unfold bios_pages
  refine h.step (validate_pages_acc _ _) nothing fun v s1 e _ h1 => ?_
  refine h1.run (P := fun _ => True) ?_
    (zero_path 0xF0000 0x10 0x10000 0xF0 (by decide) (by decide) (by decide) hr e)
  dsimp only
  refine Acc.ite _ (fun _ => ?_) fun _ => Acc.pure _ trivial
  refine Acc.bind (Acc.forRange _ _ _ fun k hk => ?_) fun _ _ => Acc.pure _ trivial
  unfold bios_pages.loop1
  exact Acc.bind (Acc.store8 _ _ ⟨rfl, k, by simpa using hk, by simp⟩) fun _ _ =>
    Acc.pure _ trivial

/-! ## measured-boot, with the ROM's buffers -/

/-- What `measured-boot` loads and stores. -/
def BootTouch : Bool → UInt64 → Prop
  | false, x => Region bounce 0x10000 x ∨ Region hash_table 256 x ∨ Region kbuf 0x4000000 x ∨
      Region ibuf 0x8000000 x ∨ Region cbuf 0x10000 x ∨ Region dig 32 x
  | true, x => Region desc 16 x ∨ Region kbuf 0x4000000 x ∨ Region ibuf 0x8000000 x ∨
      Region cbuf 0x10000 x ∨ Region dig 32 x ∨ Region zp 4096 x

theorem measured_boot_acc (ram sd : UInt64) :
    Acc1 (measured_boot hash_table hash_area kbuf kcap ibuf icap cbuf ccap bounce bshift desc dig zp
      ram sd) BootTouch := by
  have rb : Ok BootTouch false bounce ((1 : UInt64) <<< bshift).toNat := fun k hk => .inl ⟨k, hk, rfl⟩
  have rt : Ok BootTouch false hash_table hash_area.toNat := fun k hk => .inr (.inl ⟨k, hk, rfl⟩)
  have rk : Ok BootTouch false kbuf 0x4000000 := fun k hk => .inr (.inr (.inl ⟨k, hk, rfl⟩))
  have ri : Ok BootTouch false ibuf 0x8000000 := fun k hk => .inr (.inr (.inr (.inl ⟨k, hk, rfl⟩)))
  have rc : Ok BootTouch false cbuf 0x10000 :=
    fun k hk => .inr (.inr (.inr (.inr (.inl ⟨k, hk, rfl⟩))))
  have rd : Ok BootTouch false dig 32 := fun k hk => .inr (.inr (.inr (.inr (.inr ⟨k, hk, rfl⟩))))
  have wq : Ok BootTouch true desc 16 := fun k hk => .inl ⟨k, hk, rfl⟩
  have wk : Ok BootTouch true kbuf 0x4000000 := fun k hk => .inr (.inl ⟨k, hk, rfl⟩)
  have wi : Ok BootTouch true ibuf 0x8000000 := fun k hk => .inr (.inr (.inl ⟨k, hk, rfl⟩))
  have wc : Ok BootTouch true cbuf 0x10000 := fun k hk => .inr (.inr (.inr (.inl ⟨k, hk, rfl⟩)))
  have wd : Ok BootTouch true dig 32 := fun k hk => .inr (.inr (.inr (.inr (.inl ⟨k, hk, rfl⟩))))
  have wz : Ok BootTouch true zp 4096 := fun k hk => .inr (.inr (.inr (.inr (.inr ⟨k, hk, rfl⟩))))
  have vb : ∀ (gi src len : UInt64), Ok BootTouch false src len.toNat →
      Acc1 (Snpfw.Gen.Hashes.verify_blob hash_table hash_area gi src len dig) BootTouch :=
    fun gi src len h => verify_blob_acc _ _ _ _ _ _ (by decide) (by decide) rt h wd rd
  unfold measured_boot
  refine Acc.bind (fwcfg_u32_acc _) fun ssize _ => Acc.bind (fwcfg_u32_acc _) fun ksize _ =>
    Acc.bind (fwcfg_u32_acc _) fun isize _ => Acc.bind (fwcfg_u32_acc _) fun csize _ => ?_
  dsimp only
  have stop : ∀ (n : Nat) (f : Unit → M UInt64), Acc1 (Prim.fail n >>= f) BootTouch := fun n f =>
    Acc.bind (P := fun _ => False) (Acc.fail _) fun _ h => h.elim
  refine Acc.ite _ (fun _ => stop _ _) fun _ => ?_
  refine Acc.ite _ (fun _ => stop _ _) fun g1 => ?_
  refine Acc.ite _ (fun _ => stop _ _) fun g2 => ?_
  refine Acc.ite _ (fun _ => stop _ _) fun g3 => ?_
  refine Acc.ite _ (fun _ => stop _ _) fun g4 => ?_
  simp only [decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, Nat.not_lt] at g1 g2 g3 g4
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g1)] at g2
  simp only [kcap, icap, ccap, UInt64.reduceToNat] at g1 g2 g3 g4
  have esum : (ssize + ksize).toNat = ssize.toNat + ksize.toNat := by
    rw [UInt64.toNat_add]; omega
  refine Acc.bind (fwcfg_fetch_acc _ _ _ _ _ _ (wk.le (by omega)) wq rb) fun _ _ => ?_
  refine Acc.bind (fwcfg_fetch_acc _ _ _ _ _ _ (wk.sub ssize _ (by omega)) wq rb) fun _ _ => ?_
  refine Acc.bind (vb _ _ _ (rk.le (by omega))) fun _ _ => ?_
  refine Acc.bind (fwcfg_fetch_acc _ _ _ _ _ _ (wi.le (by omega)) wq rb) fun _ _ => ?_
  refine Acc.bind (vb _ _ _ (ri.le (by omega))) fun _ _ => ?_
  refine Acc.bind (fwcfg_fetch_acc _ _ _ _ _ _ (wc.le (by omega)) wq rb) fun _ _ => ?_
  refine Acc.bind (vb _ _ _ (rc.le (by omega))) fun _ _ => ?_
  refine Acc.bind (Acc.load8 _ (rk.at _ (by decide))) fun _ _ => ?_
  refine Acc.ite _ (fun _ => stop _ _) fun _ => ?_
  refine Acc.bind (linux_zero_page_acc _ _ _ _ _ _ _ wz (rk.le (by omega))) fun _ _ => ?_
  exact Acc.bind (Acc.handover _ _) fun _ _ => Acc.pure _ trivial

/-! ## rom-main -/

theorem rom_main_path (s0 : St)
    (hsh : ∀ x, s0.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x) :
    Path s0 (stateOf (rom_main s0)) := by
  unfold rom_main
  have h0 : Path s0 s0 := ⟨⟨[], by simp, fun _ h => nomatch h⟩, fun _ h => h⟩
  refine h0.step (fwcfg_u32_acc _) nothing fun ram s0' _ _ h0' => ?_
  refine h0'.step (fwcfg_u32_acc _) nothing fun cpus s1 _ _ h1 => ?_
  dsimp only
  refine h1.guard _ fun gA => ?_
  refine h1.guard _ fun gB => ?_
  refine h1.guard _ fun _ => ?_
  refine h1.guard _ fun _ => ?_
  refine h1.guard _ fun _ => ?_
  have hram : Snpfw.Proofs.Once.RamOK ram := by
    simp only [decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, ram_max, Nat.not_lt] at gA gB
    exact ⟨gB, gA⟩
  have hhi := Snpfw.Proofs.Once.high_count hram
  have hlo : 0xFF00 ≤ ((ram - 0x100000) >>> 0xC).toNat := by
    obtain ⟨r1, r2⟩ := hram
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp [Nat.shiftRight_eq_div_pow]
    omega
  refine (fresh_path h1 _ _ 0x1000 0 (by decide) (by decide) (by decide)
    fun x hx => ⟨by apart, by apart, by apart, by apart, by apart, by apart, by priv⟩).then fun _ s2 _ h2 => ?_
  refine (fresh_path h2 _ _ 0x6000 9 (by decide) (by decide) (by decide)
    fun x hx => ⟨by apart, by apart, by apart, by apart, by apart, by apart, by priv⟩).then fun _ s3 _ h3 => ?_
  refine (fresh_path h3 _ _ 0xA000 0x16 (by decide) (by decide) (by decide)
    fun x hx => ⟨by apart, by apart, by apart, by apart, by apart, by apart, by priv⟩).then fun _ s4 _ h4 => ?_
  refine h4.step (ghcb_msr_acc _) nothing fun info s5 _ _ h5 => ?_
  refine (fresh_path h5 _ _ 0x30000 0xC0 (by decide) (by decide) (by decide)
    fun x hx => ⟨by apart, by apart, by apart, by apart, by apart, by apart, by priv⟩).then fun _ s6 _ h6 => ?_
  refine (bios_path h6 _ fun x hx => ⟨by apart, by apart, by apart, by apart, by apart, by apart, by priv⟩).then fun _ s7 _ h7 => ?_
  refine h7.step (validate_pages_acc _ _) nothing fun _ s8 _ _ h8 => ?_
  refine h8.step (validate_pages_acc _ _) nothing fun _ s9 e9 _ h9 => ?_
  have v9 : PagesValid s9 0x80 0xA0 := pages_of_ok e9 _ _ (by decide) (by decide) (by decide)
  refine h9.step (validate_pages_acc _ _) nothing fun _ s10 e10 g10 h10 => ?_
  have v10 : PagesValid s10 0x100 0x10000 :=
    pages_of_ok e10 _ _ (by decide) (by omega) (by simp only [UInt64.reduceToNat]; omega)
  have w10 := v9.grow g10
  -- the CC blob, in the launch's page 0x11000
  refine h10.step (A := fun w x => w = true ∧ Region cc_page 0x48 x)
    (cc_blob_acc _ _ _ fun k hk => ⟨rfl, k, hk, rfl⟩) (fun w x ⟨_, hx⟩ => ?_)
    fun _ s11 _ g11 h11 => ?_
  · obtain ⟨b1, b2⟩ := region_bounds hx (by decide)
    simp only [cc_page, UInt64.reduceToNat] at b1 b2
    exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, fun hL => launch_at h10.2 hL
      (0x11000, 0x1000, Snpfw.Spec.OvmfTable.secMem) (by decide) (by decide)
      (by simp only; omega) (by simp only; omega)⟩)⟩
  -- the ACPI tables, in a page validated above
  refine h11.step (A := fun w x => w = true ∧ Region acpi_base 664 x)
    (acpi_tables_acc _ fun k hk => ⟨rfl, k, hk, rfl⟩) (fun w x ⟨_, hx⟩ => ?_)
    fun _ s12 _ g12 h12 => ?_
  · obtain ⟨b1, b2⟩ := region_bounds hx (by decide)
    simp only [acpi_base, UInt64.reduceToNat] at b1 b2
    exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, fun _ =>
      (w10.grow g11).at (by omega) (by omega)⟩)⟩
  have v12 := (v10.grow g11).grow g12
  refine h12.step (m := ite _ _ _) (A := fun _ _ => False)
    (Acc.ite (P := fun _ => True) _ (fun _ => Acc.pure _ trivial) fun _ => Acc.pure _ trivial)
    nothing fun sd s13 _ g13 h13 => ?_
  have v13 := v12.grow g13
  refine h13.run (measured_boot_acc ram sd) fun w x hx => ?_
  -- a page of RAM validated above
  have high : ∀ (a : UInt64) (n : Nat), 0x100000 ≤ a.toNat → a.toNat + n ≤ 0x10000000 →
      Region a n x → Launched s0 → s13.rmp (pageOf x) = true := fun a n h1 h2 hr _ => by
    obtain ⟨b1, b2⟩ := region_bounds hr (by omega)
    exact v13.at (by omega) (by omega)
  -- a page of the launch's
  have low : ∀ (d : Nat × Nat × Nat) (a : UInt64) (n : Nat), d ∈ Snpfw.Fwl.snpPages →
      d.1 % 4096 = 0 → d.1 ≤ a.toNat → a.toNat + n ≤ d.1 + d.2.1 → d.1 + d.2.1 ≤ 2^64 →
      Region a n x → Launched s0 → s13.rmp (pageOf x) = true := fun d a n hd h4 h1 h2 h3 hr hL => by
    obtain ⟨b1, b2⟩ := region_bounds hr (by omega)
    exact launch_at h13.2 hL d hd h4 (by omega) (by omega)
  have table := low (0x12000, 0x1000, Snpfw.Spec.OvmfTable.kernelHashes) hash_table 256 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have cmd := low (0x20000, 0x10000, Snpfw.Spec.OvmfTable.secMem) cbuf 0x10000 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have scratch := low (0x11000, 0x1000, Snpfw.Spec.OvmfTable.secMem) dig 32 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have zero := low (0x1000, 0x8000, Snpfw.Spec.OvmfTable.secMem) zp 4096 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have kern := high kbuf 0x4000000 (by decide) (by decide)
  have init := high ibuf 0x8000000 (by decide) (by decide)
  cases w with
  | false =>
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inl ⟨rfl, hx⟩⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, table hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, kern hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, init hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, cmd hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, scratch hx⟩)⟩
  | true =>
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inl ⟨rfl, hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, kern hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, init hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, cmd hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, scratch hx⟩)⟩
    · exact ⟨by apart, by apart, by apart, by apart, by apart, by apart, .inr (.inr ⟨by priv, zero hx⟩)⟩

/-- **Every byte the firmware touches is private and validated, but the bounce buffer it reads and
the DMA descriptor it writes; and it never touches the secrets page.** -/
theorem rom_main_touches (s : St)
    (hsh : ∀ x, s.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x) :
    TouchesOK s (stateOf (rom_main s)) := (rom_main_path s hsh).1

end Snpfw.Proofs.Rom
