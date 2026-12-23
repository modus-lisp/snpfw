import Snpfw.Proofs.OneMemory

/-!
# The ROM's bytes stay as the launch put them

Under SEV-SNP the ROM's pages, 4 GB - 64 KB to 4 GB, are guest memory like any other: the CPU fetches the
code from them, and a store could change them.  The four machines fetch the code from the ROM's bytes
(`romFrom`, `reset32`, `Env.rom`, the program's image).  Here: no store of any of them, nor of an event's
delivery, reaches those pages, so at every moment the memory there is what it was at reset.  The machines
fetch from Lean's bytes, not from that memory: that the CPU's fetches see the same bytes (the launch put the
measured file there) is assumed with the CPU, and this is what keeps the firmware from undoing it.

* `rom/start.S` (`Fwl/Start.lean`) stores only to RAM (`ram`), and an event's frame is below the stack
  pointer, which is checked to be below the ROM;
* `fw_reset32` (`Fwl/M32.lean`) has a step for a store only below the ROM, and the proofs give one at every
  state on the way;
* `rom/handlers.S` (`Fwl/Asm.lean`) stores only to cells outside the ROM;
* the compiled program's loads and stores never touch the ROM's pages (`TouchOK`), its stack is below them,
  and so is what the #VC handler writes.
-/

namespace Snpfw.Proofs.RomKept
open Snpfw Snpfw.Fwl Snpfw.Fwl.Whole Snpfw.Proofs.OneMemory Snpfw.Proofs.RomMachine Snpfw.Proofs.Events

set_option linter.deprecated false
set_option autoImplicit false

/-! ## 16- and 32-bit mode: `rom/start.S` -/

theorem write32_off {m : Nat → UInt8} {a : Nat} {v : UInt32} (ha : a + 4 ≤ 0xFFFF0000) {x : Nat} (hx : 0xFFFF0000 ≤ x) :
    write32 m a v x = m x := by
  unfold write32; rw [if_neg (by omega)]

theorem exec_keeps {o : UInt32} {next : Nat} {i : Start.I} {s s' : Start.S} (h : Start.exec o next i s = some s')
    {x : Nat} (hx : 0xFFFF0000 ≤ x) : s'.mem x = s.mem x := by
  cases i <;> simp only [Start.exec, bind] at h
  all_goals
    (repeat' split at h) <;>
      first
      | (cases h; done)
      | (simp only [Option.some.injEq] at h; subst h; rfl)
      | (rename_i hr; simp only [Option.some.injEq] at h; subst h
         exact write32_off (by unfold Start.ram at hr; omega) hx)
      | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
         first
         | (obtain ⟨_, _, _, _, h⟩ := h; simp only [Option.some.injEq] at h; subst h; rfl)
         | (obtain ⟨_, _, h⟩ := h; subst h; rfl)
         | (obtain ⟨_, _, h⟩ := h; split at h <;> first | (cases h; done) | (simp only [Option.some.injEq] at h; subst h; rfl)))

theorem step_keeps {o : Start.S → UInt32} {s s' : Start.S} (h : Start.step o s = some s')
    {x : Nat} (hx : 0xFFFF0000 ≤ x) : s'.mem x = s.mem x := by
  unfold Start.step at h
  split at h
  · obtain ⟨⟨i, k⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact exec_keeps h hx
  · cases h

theorem push_keeps {s : Start.S} {v : UInt32} (h1 : 4 ≤ (s.reg 4).toNat) (h2 : (s.reg 4).toNat ≤ 0xFFFF0000)
    {x : Nat} (hx : 0xFFFF0000 ≤ x) :
    (Start.push s v).mem x = s.mem x ∧ (Start.push s v).reg 4 = s.reg 4 - 4 := by
  have e : (s.reg 4 - 4).toNat = (s.reg 4).toNat - 4 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact h1)]; rfl
  refine ⟨write32_off (by rw [e]; omega) hx, ?_⟩
  show upd32 s.reg 4 (s.reg 4 - 4) 4 = _
  simp [upd32]

theorem push_reg {s : Start.S} {v : UInt32} : (Start.push s v).reg 4 = s.reg 4 - 4 := by
  show upd32 s.reg 4 (s.reg 4 - 4) 4 = _
  simp [upd32]

theorem sub4 {e : UInt32} (h : 4 ≤ e.toNat) : (e - 4).toNat = e.toNat - 4 := by
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact h)]; rfl

/-- Four pushes from an ESP of at least 0x1010 and at most the ROM's start leave the ROM alone. -/
theorem frame_keeps {s : Start.S} (h1 : 0x1010 ≤ (s.reg 4).toNat) (h2 : (s.reg 4).toNat ≤ 0xFFFF0000)
    (v1 v2 v3 : UInt32) (err : Option UInt32) {x : Nat} (hx : 0xFFFF0000 ≤ x) :
    (match err with
      | some c => Start.push (Start.push (Start.push (Start.push s v1) v2) v3) c
      | none => Start.push (Start.push (Start.push s v1) v2) v3).mem x = s.mem x := by
  have k1 := push_keeps (v := v1) (by omega) h2 hx
  have r1 := sub4 (e := s.reg 4) (by omega)
  generalize Start.push s v1 = f1 at k1
  have k2 := push_keeps (s := f1) (v := v2) (by rw [k1.2, r1]; omega) (by rw [k1.2, r1]; omega) hx
  have r2 := sub4 (e := f1.reg 4) (by rw [k1.2, r1]; omega)
  generalize Start.push f1 v2 = f2 at k2
  have k3 := push_keeps (s := f2) (v := v3) (by rw [k2.2, r2, k1.2, r1]; omega) (by rw [k2.2, r2, k1.2, r1]; omega) hx
  have r3 := sub4 (e := f2.reg 4) (by rw [k2.2, r2, k1.2, r1]; omega)
  generalize Start.push f2 v3 = f3 at k3
  have k : f3.mem x = s.mem x := by rw [k3.1, k2.1, k1.1]
  cases err with
  | none => exact k
  | some c =>
    show (Start.push f3 c).mem x = _
    rw [(push_keeps (s := f3) (v := c) (by rw [k3.2, r3, k2.2, r2, k1.2, r1]; omega)
      (by rw [k3.2, r3, k2.2, r2, k1.2, r1]; omega) hx).1, k]

/-- An event's frame: at most four dwords below ESP, which is at least 0x1010 and at most the ROM's start. -/
theorem deliver_keeps {e : Start.Event} {s s' : Start.S} (h : Start.deliver e s = some s')
    {x : Nat} (hx : 0xFFFF0000 ≤ x) : s'.mem x = s.mem x := by
  unfold Start.deliver at h
  by_cases hc : Start.PE s ∧ (s.seg 2).flat ∧ s.cs.flat ∧ 0x1010 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat ≤ 0xFFFF0000
  · rw [if_pos hc] at h
    obtain ⟨-, -, -, h1, h2⟩ := hc
    obtain ⟨⟨sel, off⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hl : off ≤ d.limit
    · simp only [hl, if_true, Option.some.injEq] at h
      subst h
      exact frame_keeps h1 h2 _ _ _ e.err hx
    · simp only [hl, if_false] at h; cases h
  · rw [if_neg hc] at h; cases h

/-! ## 32-bit mode: `fw_reset32` -/

theorem exec32_keeps {cpu : Cpu} {next : Nat} {i : I32} {m m' : S32} (h : Exec32 cpu next i m m')
    {x : Nat} (hx : 0xFFFF0000 ≤ x) : m'.mem x = m.mem x := by
  cases h with
  | rdmsr h1 h2 =>
    rename_i mem'
    show mem' x = _
    by_cases hc : m.reg 1 = 0xC0010131 ∧ cpu.statusFaults = true
    · exact h1 hc x (by omega)
    · rw [h2 hc]
  | repStosd ha => show stos _ _ _ _ x = _; unfold stos; rw [if_neg (by omega)]
  | movAbsImm ha => exact write32_off ha hx
  | movAbsR ha => exact write32_off ha hx
  | movMemR ha => exact write32_off ha hx
  | movMemImm ha => exact write32_off ha hx
  | _ => rfl

theorem step32_keeps {img : List Piece} {b : Nat} {cpu : Cpu} {m m' : S32} (h : Step32 img b cpu m m')
    {x : Nat} (hx : 0xFFFF0000 ≤ x) : m'.mem x = m.mem x := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact exec32_keeps h hx

/-! ## 64-bit mode: `rom/handlers.S` -/

/-- The cells of the ROM are as they were. -/
def CK (a a' : Asm.A) : Prop := ∀ y, Asm.inRom y → a'.cell y = a.cell y

theorem CK.trans {a b c : Asm.A} (h1 : CK a b) (h2 : CK b c) : CK a c := fun y hy => (h2 y hy).trans (h1 y hy)

theorem rd_ck {E : Asm.Env} {m m' : Asm.A} {a v : UInt64} (h : Asm.rd E m a = some (v, m')) : CK m m' := by
  intro y _
  unfold Asm.rd at h
  (repeat' split at h) <;> (simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h) <;>
    (obtain ⟨-, rfl⟩ := h; rfl)

theorem wr_ck {m m' : Asm.A} {a v : UInt64} (h : Asm.wr m a v = some m') : CK m m' := by
  intro y hy
  unfold Asm.wr at h
  split at h
  · cases h
  · rename_i ha
    split at h
    · cases h; rfl
    · cases h
      show (if y = a then v else m.cell y) = _
      rw [if_neg (fun (e : y = a) => ha (.inr (e ▸ hy)))]

theorem push_ck {m m' : Asm.A} {v : UInt64} (h : Asm.push m v = some m') : CK m m' := by
  unfold Asm.push at h; exact fun y hy => wr_ck h y hy

theorem deliver_ck {E : Asm.Env} {m m' : Asm.A} {v : Nat} {err : Option UInt64} (h : Asm.deliver E m v err = some m') :
    CK m m' := by
  unfold Asm.deliver at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨m1, h1, m2, h2, m3, h3, m4, h4, m5, h5, m6, h6, e⟩ := h
  subst e
  have k : CK m m5 := (push_ck h1 : CK _ m1).trans ((push_ck h2).trans ((push_ck h3).trans ((push_ck h4).trans (push_ck h5))))
  cases err with
  | none => simp only [Option.some.injEq] at h6; subst h6; exact k
  | some e => simp only at h6; exact k.trans (fun y hy => push_ck h6 y hy)

set_option maxRecDepth 20000 in
theorem execA_ck {E : Asm.Env} {m m' : Asm.A} {k : Nat} {i : Asm.I} (h : Asm.execA E m k i = some m') : CK m m' := by
  cases i <;> simp only [Asm.execA] at h
  all_goals
    (repeat' split at h) <;>
      first
      | (cases h; done)
      | (simp only [Option.some.injEq] at h; subst h; intro y _
         simp only [Asm.A.next, Asm.A.set, Asm.A.say, Asm.alu]; all_goals ((repeat' split) <;> rfl))
      | exact deliver_ck h
      | (simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
         first
         | (obtain ⟨m1, h1, rfl⟩ := h; exact fun y hy => push_ck h1 y hy)
         | (obtain ⟨m1, h1, rfl⟩ := h; exact fun y hy => wr_ck h1 y hy)
         | (obtain ⟨⟨_, m1⟩, h1, rfl⟩ := h; exact fun y hy => rd_ck h1 y hy)
         | (obtain ⟨⟨_, m1⟩, h1, m2, h2, rfl⟩ := h; exact fun y hy => ((rd_ck h1).trans (wr_ck h2)) y hy)
         | (obtain ⟨⟨_, m1⟩, h1, ⟨_, m2⟩, h2, ⟨_, m3⟩, h3, ⟨_, m4⟩, h4, ⟨_, m5⟩, h5, rfl⟩ := h
            exact fun y hy => ((rd_ck h1).trans ((rd_ck h2).trans ((rd_ck h3).trans ((rd_ck h4).trans (rd_ck h5))))) y hy))
      | skip
  -- `rep stosq`, below the ROM
  all_goals
    rename_i hr
    simp only [Option.some.injEq] at h; subst h; intro y hy
    show (if y % 8 = 0 ∧ m.reg 7 ≤ y ∧ y.toNat < (m.reg 7).toNat + 8 * (m.reg 1).toNat then m.reg 0 else m.cell y) = m.cell y
    have : 0xFFFF0000 ≤ y.toNat := by have := hy.1; rw [UInt64.le_iff_toNat_le] at this; exact this
    rw [if_neg (by omega)]

theorem stepA_ck {E : Asm.Env} {m m' : Asm.A} (h : Asm.stepA E m = some m') : CK m m' := by
  unfold Asm.stepA at h
  obtain ⟨⟨i, k⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact execA_ck h

/-! ## 64-bit mode: the compiled program -/

/-- A byte of the ROM, in 64-bit terms. -/
abbrev RomB (x : UInt64) : Prop := 0xFFFF0000 ≤ x.toNat ∧ x.toNat < 2 ^ 32

theorem romB_region {x : UInt64} (h : RomB x) : Boot.Region Proofs.Rom.rom_pages 0x10000 x := by
  refine ⟨x.toNat - 0xFFFF0000, by omega, ?_⟩
  apply UInt64.toNat_inj.mp
  simp only [Proofs.Rom.rom_pages, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
  omega

theorem romB_d {x : UInt64} (h : RomB x) : ¬ InD x := by
  rintro (hx | hx) <;> omega

/-- No byte touched from `s` to `s'` is the ROM's. -/
def NoRom (s s' : St) : Prop := ∀ l, s'.seen = s.seen ++ l → ∀ a ∈ l, ¬ Boot.Region Proofs.Rom.rom_pages 0x10000 a.addr

theorem NoRom.split {s0 s1 s2 : St} (h : NoRom s0 s2) (h1 : s0.seen <+: s1.seen) (h2 : s1.seen <+: s2.seen) :
    NoRom s0 s1 ∧ NoRom s1 s2 := by
  obtain ⟨l1, e1⟩ := h1
  obtain ⟨l2, e2⟩ := h2
  refine ⟨fun l e a ha => h (l ++ l2) (by rw [← e2, e, List.append_assoc]) a (List.mem_append_left _ ha),
    fun l e a ha => h (l1 ++ l) (by rw [e, ← e1, List.append_assoc]) a (List.mem_append_right _ ha)⟩

theorem noRom_of {s0 s : St} (h : Proofs.Rom.TouchesOK s0 s) : NoRom s0 s := by
  obtain ⟨L, eL, hL⟩ := h
  intro l e a ha
  rw [e] at eL
  exact (hL a (by rw [← List.append_cancel_left eL]; exact ha)).2.2.2.1

theorem noRom_touch {s s' : St} {w : Bool} {a : UInt64} {n : Nat} (h : NoRom s s')
    (e : s'.seen = s.seen ++ Prim.touch s w a n) {i : Nat} (hi : i < n) :
    ¬ Boot.Region Proofs.Rom.rom_pages 0x10000 (a + UInt64.ofNat i) :=
  h _ e _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- A step of the program changes no byte of the ROM, if it touches none. -/
theorem mexec_rom {img : List Piece} {b next : Nat} {mi : MInstr} {m m' : MX} (h : MExec img b next mi m m')
    (hn : NoRom m.st m'.st) {x : UInt64} (hx : RomB x) : m'.st.mem x = m.st.mem x := by
  cases h with
  | callSym _ hr _ hrun _ _ _ =>
    obtain ⟨s2, -, rfl, -, -⟩ := prim_none (M := m.st.mem) hr hrun
    rfl
  | loadZx8 h => cases h; rfl
  | loadRdi h => rw [load64_eq] at h; cases h; rfl
  | store8Rdi h =>
    cases h
    show (if x == m.reg 7 then _ else _) = _
    have := noRom_touch hn rfl (i := 0) (by decide)
    rw [if_neg]
    intro e
    rw [beq_iff_eq] at e
    subst e
    exact this (by rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact romB_region hx)
  | storeRdi h =>
    cases h
    show (if (x - m.reg 7).toNat < 8 then _ else _) = _
    rw [if_neg]
    intro hl
    have := noRom_touch hn rfl hl
    rw [UInt64.ofNat_toNat, add_sub_self] at this
    exact this (romB_region hx)
  | _ => rfl

theorem runs_rom {img : List Piece} {b : Nat} {m m' : MX} (h : Runs img b m m') (hn : NoRom m.st m'.st)
    {x : UInt64} (hx : RomB x) : m'.st.mem x = m.st.mem x := by
  induction h with
  | refl => rfl
  | step h1 r ih =>
    obtain ⟨_, _, _, _, hx1⟩ := h1
    have p1 := (mstep_ext ⟨_, _, ‹_›, ‹_›, hx1⟩).1.2
    obtain ⟨n1, n2⟩ := hn.split p1 r.ext.1.2
    rw [ih n2, mexec_rom hx1 n1 hx]

/-- **The program changes no byte of the ROM**, whatever the host does and whatever events it injects. -/
theorem prog_rom {c0 c : RX} (h0 : At c0.mx) (r : RRuns c0 c) {x : UInt64} (hx : RomB x) : c.st.mem x = c0.st.mem x := by
  obtain ⟨p, ip, M, rfl, hM, -⟩ := one_memory h0 r
  have hb : romBase + (image RomCode.romCode).length < 2 ^ 64 := by
    have := prog_fits
    unfold prog at this; omega
  obtain ⟨p1, r1, e1⟩ := ip.runs
  have e : p1 = p := by rcases e1 with e | e <;> cases e; rfl
  subst e
  have ht : NoRom c0.mx.st p1.st := by
    rcases rom_entry_events romBase hb c0.mx h0.shared h0.rip ip with ⟨p', hp, -, ip'⟩ | ⟨hw, -⟩
    · have hout := entered_out hp
      cases ip' with
      | refl => obtain ⟨_, -, -, -, ht⟩ := hp; exact noRom_of ht
      | step h1 _ => exact absurd h1.inside.1 (Nat.not_le.mpr hout)
      | port hb' _ _ _ => exact absurd hb' (Nat.not_le.mpr hout)
    · obtain ⟨_, _, _, _, ht⟩ := hw; exact noRom_of ht
  show M x = _
  rw [hM x (romB_d hx), runs_rom r1 ht hx]
  rfl

/-! ## The page tables, in the program -/

/-- A byte of the page tables `fw_reset32` builds. -/
abbrev TabB (x : UInt64) : Prop := (0x1000 ≤ x.toNat ∧ x.toNat < 0x7000) ∨ (0x8000 ≤ x.toNat ∧ x.toNat < 0x9000)

theorem tabB_region {x : UInt64} (h : TabB x) :
    Boot.Region Proofs.Rom.tables_pages 0x6000 x ∨ Boot.Region Proofs.Rom.pt_page 0x1000 x := by
  rcases h with h | h
  · refine .inl ⟨x.toNat - 0x1000, by omega, ?_⟩
    apply UInt64.toNat_inj.mp
    simp only [Proofs.Rom.tables_pages, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
    omega
  · refine .inr ⟨x.toNat - 0x8000, by omega, ?_⟩
    apply UInt64.toNat_inj.mp
    simp only [Proofs.Rom.pt_page, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
    omega

theorem tabB_d {x : UInt64} (h : TabB x) : ¬ InD x := by
  intro hd
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- No byte touched from `s` to `s'` is the tables'. -/
def NoTab (s s' : St) : Prop := ∀ l, s'.seen = s.seen ++ l → ∀ a ∈ l,
  ¬ Boot.Region Proofs.Rom.tables_pages 0x6000 a.addr ∧ ¬ Boot.Region Proofs.Rom.pt_page 0x1000 a.addr

theorem NoTab.split {s0 s1 s2 : St} (h : NoTab s0 s2) (h1 : s0.seen <+: s1.seen) (h2 : s1.seen <+: s2.seen) :
    NoTab s0 s1 ∧ NoTab s1 s2 := by
  obtain ⟨l1, e1⟩ := h1
  obtain ⟨l2, e2⟩ := h2
  refine ⟨fun l e a ha => h (l ++ l2) (by rw [← e2, e, List.append_assoc]) a (List.mem_append_left _ ha),
    fun l e a ha => h (l1 ++ l) (by rw [e, ← e1, List.append_assoc]) a (List.mem_append_right _ ha)⟩

theorem noTab_of {s0 s : St} (h : Proofs.Rom.TouchesOK s0 s) : NoTab s0 s := by
  obtain ⟨L, eL, hL⟩ := h
  intro l e a ha
  rw [e] at eL
  have := hL a (by rw [← List.append_cancel_left eL]; exact ha)
  exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.1⟩

theorem noTab_touch {s s' : St} {w : Bool} {a : UInt64} {n : Nat} (h : NoTab s s')
    (e : s'.seen = s.seen ++ Prim.touch s w a n) {i : Nat} (hi : i < n) {x : UInt64} (hx : TabB x)
    (hxa : x = a + UInt64.ofNat i) : False := by
  have := h _ e _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  simp only at this
  rw [← hxa] at this
  rcases tabB_region hx with r | r
  · exact this.1 r
  · exact this.2 r

/-- A step of the program changes no byte of the tables, if it touches none. -/
theorem mexec_tab {img : List Piece} {b next : Nat} {mi : MInstr} {m m' : MX} (h : MExec img b next mi m m')
    (hn : NoTab m.st m'.st) {x : UInt64} (hx : TabB x) : m'.st.mem x = m.st.mem x := by
  cases h with
  | callSym _ hr _ hrun _ _ _ =>
    obtain ⟨s2, -, rfl, -, -⟩ := prim_none (M := m.st.mem) hr hrun
    rfl
  | loadZx8 h => cases h; rfl
  | loadRdi h => rw [load64_eq] at h; cases h; rfl
  | store8Rdi h =>
    cases h
    show (if x == m.reg 7 then _ else _) = _
    rw [if_neg]
    intro e
    rw [beq_iff_eq] at e
    exact noTab_touch hn rfl (i := 0) (by decide) hx (by rw [e, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero])
  | storeRdi h =>
    cases h
    show (if (x - m.reg 7).toNat < 8 then _ else _) = _
    rw [if_neg]
    intro hl
    exact noTab_touch hn rfl hl hx (by rw [UInt64.ofNat_toNat, add_sub_self])
  | _ => rfl

theorem runs_tab {img : List Piece} {b : Nat} {m m' : MX} (h : Runs img b m m') (hn : NoTab m.st m'.st)
    {x : UInt64} (hx : TabB x) : m'.st.mem x = m.st.mem x := by
  induction h with
  | refl => rfl
  | step h1 r ih =>
    obtain ⟨_, _, _, _, hx1⟩ := h1
    have p1 := (mstep_ext ⟨_, _, ‹_›, ‹_›, hx1⟩).1.2
    obtain ⟨n1, n2⟩ := hn.split p1 r.ext.1.2
    rw [ih n2, mexec_tab hx1 n1 hx]

/-- **The program changes no byte of the page tables**, whatever the host does and whatever events it injects. -/
theorem prog_tab {c0 c : RX} (h0 : At c0.mx) (r : RRuns c0 c) {x : UInt64} (hx : TabB x) : c.st.mem x = c0.st.mem x := by
  obtain ⟨p, ip, M, rfl, hM, -⟩ := one_memory h0 r
  have hb : romBase + (image RomCode.romCode).length < 2 ^ 64 := by
    have := prog_fits
    unfold prog at this; omega
  obtain ⟨p1, r1, e1⟩ := ip.runs
  have e : p1 = p := by rcases e1 with e | e <;> cases e; rfl
  subst e
  have ht : NoTab c0.mx.st p1.st := by
    rcases rom_entry_events romBase hb c0.mx h0.shared h0.rip ip with ⟨p', hp, -, ip'⟩ | ⟨hw, -⟩
    · have hout := entered_out hp
      cases ip' with
      | refl => obtain ⟨_, -, -, -, ht⟩ := hp; exact noTab_of ht
      | step h1 _ => exact absurd h1.inside.1 (Nat.not_le.mpr hout)
      | port hb' _ _ _ => exact absurd hb' (Nat.not_le.mpr hout)
    · obtain ⟨_, _, _, _, ht⟩ := hw; exact noTab_of ht
  show M x = _
  rw [hM x (tabB_d hx), runs_tab r1 ht hx]
  rfl

/-! ## The whole machine -/

/-- The ROM's bytes are as at reset (`mem0`), in each machine's terms. -/
def RomKept (mem0 : Nat → UInt8) : W → Prop
  | .low s _ _ _ => ∀ x, 0xFFFF0000 ≤ x → x < 2 ^ 32 → s.mem x = mem0 x
  | .high _ a => ∀ x : UInt64, RomB x → byteOf a.cell x = mem0 x.toNat
  | .prog c => ∀ x : UInt64, RomB x → c.st.mem x = mem0 x.toNat
  | .vc _ _ a => ∀ x : UInt64, RomB x → byteOf a.cell x = mem0 x.toNat
  | .call _ _ _ a => ∀ x : UInt64, RomB x → byteOf a.cell x = mem0 x.toNat
  | .off => True

/-- The cell a byte of the ROM is in is the ROM's. -/
theorem cell_rom {x : UInt64} (h : RomB x) : Asm.inRom (x - x % 8) := by
  have e8 : (x % 8).toNat = x.toNat % 8 := UInt64.toNat_mod _ _
  have e : (x - x % 8).toNat = x.toNat - x.toNat % 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e8]; omega), e8]
  unfold Asm.inRom
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, e]
  simp only [UInt64.reduceToNat]
  omega

theorem byteOf_ck {a a' : Asm.A} (h : CK a a') {x : UInt64} (hx : RomB x) : byteOf a'.cell x = byteOf a.cell x := by
  unfold byteOf; rw [h _ (cell_rom hx)]

/-- **Before the program**, in 16-, 32- and 64-bit mode, from reset: the ROM's bytes are as they were. -/
theorem kept_before {H : Hw} {s0 : Start.S} {c3 c4 : UInt32} {ef : UInt64} {w : W} (r : Run H (.low s0 c3 c4 ef) w)
    (hp : ∀ c, w ≠ .prog c) (hv : ∀ c a0 a, w ≠ .vc c a0 a) (hc : ∀ s c a0 a, w ≠ .call s c a0 a) : RomKept s0.mem w := by
  revert hp hv hc
  induction r with
  | refl => intro _ _ _ x _ _; rfl
  | step _ st ih =>
    intro hp hv hc
    cases st with
    | start e =>
      intro x h1 h2
      rw [step_keeps e h1]; exact ih (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) x h1 h2
    | @code32 _ s' _ _ _ _ _ st w32 =>
      intro x h1 h2
      have e : s'.mem x = _ := congrFun (congrArg S32.mem w32.m32) x
      rw [e, step32_keeps st h1]; exact ih (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) x h1 h2
    | event32 e _ hd =>
      intro x h1 h2
      rw [deliver_keeps hd h1]; exact ih (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) x h1 h2
    | far _ _ _ _ _ _ fa =>
      intro x hx
      rw [fa.mem x hx.2]; exact ih (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) x.toNat hx.1 hx.2
    | asm e =>
      intro x hx
      rw [byteOf_ck (stepA_ck e) hx]; exact ih (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) x hx
    | event64 _ _ _ _ _ hd =>
      intro x hx
      rw [byteOf_ck (deliver_ck hd) hx]; exact ih (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) x hx
    | enter => exact absurd rfl (hp _)
    | prog => exact absurd rfl (hp _)
    | pevent => exact absurd rfl (hv _ _ _)
    | vcAsm => exact absurd rfl (hv _ _ _)
    | vcEvent => exact absurd rfl (hv _ _ _)
    | resume => exact absurd rfl (hp _)
    | pcall => exact absurd rfl (hc _ _ _ _)
    | callAsm => exact absurd rfl (hc _ _ _ _)
    | callEvent => exact absurd rfl (hc _ _ _ _)
    | ret => exact absurd rfl (hp _)
    | off => trivial

end Snpfw.Proofs.RomKept
