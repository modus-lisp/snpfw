import Snpfw.Fwl.AsmSetup
import Snpfw.Proofs.PrimCalls
import Snpfw.Proofs.PageTables
import Snpfw.Proofs.Once

/-!
# The 64-bit set-up: `rom/handlers.S`'s `fw_setup`

`fw_reset32`'s far jump lands at `fw_snp_entry`, which sets RSP, calls it, and jumps to the proved program, `fw_entry`.

* `setup_ok`: it gets to `fw_entry`, and then under SEV-SNP it has done `snpLog` and nothing else, and taken the C-bit off the
  GHCB page's table entry; without, `plainLog`, and the entry is as it was.  Or, under SEV-SNP, the host refused
  something, and it ends at a `hlt`, for good (`halted`), having done no more than a first part of `snpLog` and asked the
  host to end the guest.  In every case
  the private memory it changed is `setupOff`'s: 256 bytes at 0x70000, that one entry, 128 bytes of stack.
* `setup_tables`: so the page tables are `ghcbOpen` of what `fw_reset32` left, which `rom_boot` allows.
* `setup_event`: an event the host injects, from the moment the IDT is loaded (`setup_mid`), ends in the handlers, for good.
* `idt_ok`, `gdt_ok`, `ist_ok`: the descriptor tables it loads are the ones `deliver` (`Fwl/Asm.lean`) takes.

ASSUMED: what LGDT, LIDT, LTR and INVLPG do; and that an event before the IDT is loaded, for which the 32-bit
IDT has no 64-bit gate, shuts the guest down.  Until the GHCB page is open the handlers' own stores to it fault:
a #VC in the handlers, which is one more event there (`Held.event`), so still for good.
-/

namespace Snpfw.Fwl.Asm
open Snpfw Snpfw.Fwl Snpfw.Gen

set_option linter.deprecated false

variable {E : Env}

theorem setup_check : setupCheck 2000 = true := by decide +kernel
theorem setup_mid_check : srunAll setupCtx setupMid 2000 setupStart = true := by decide +kernel

theorem all_ends {o : Option (List S)} {f : S → Bool} (h : (match o with | some r => r.all f | none => false) = true) :
    ∃ r, o = some r ∧ ∀ s ∈ r, f s = true := by
  cases o with
  | none => cases h
  | some r => exact ⟨r, rfl, List.all_eq_true.mp h⟩

theorem ends_of {f : Nat} (h : setupCheck f = true) : ∃ r, srun setupCtx f setupStart = some r ∧
    ∀ s ∈ r, (s.neverN || setupBack s || setupDead s) = true := by
  unfold setupCheck at h
  exact all_ends (f := fun s => s.neverN || setupBack s || setupDead s) h

def setupVal (E : Env) (a : A) : Val :=
  { E, base := 0, n0 := a.n, l0 := a.log,
    ρ := fun i => if i < 16 then a.reg i else if i = 17 then E.status else if i = 18 then a.cell 0x1000
      else if i = 20 then (if a.zf then 1 else 0) else if i = 21 then (if a.cf then 1 else 0)
      else if i = 26 then a.cell 0x80A8 else 0 }

theorem setupOff_nat {x : UInt64} (h : setupOff x = true) : x.toNat % 8 = 0 ∧
    ((0x70000 ≤ x.toNat ∧ x.toNat < 0x70100) ∨ x.toNat = 0x80A8 ∨ (0x7FF80 ≤ x.toNat ∧ x.toNat ≤ 0x7FFF8)) := by
  simp only [setupOff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h
  obtain ⟨h1, h2⟩ := h
  rw [← UInt64.toNat_inj, UInt64.toNat_mod] at h1
  refine ⟨h1, ?_⟩
  rcases h2 with (h | h) | h
  · exact .inl h
  · exact .inr (.inl (by rw [h]; rfl))
  · exact .inr (.inr h)

theorem setup_ctx {a : A} : setupCtx.Ok (setupVal E a) := by
  refine ⟨fun o ho => ?_, fun p hp => (nomatch hp), rfl, fun _ => rfl⟩
  have h := setupOff_nat ho
  show ((0 : UInt64) + o) % 8 = 0 ∧ ¬ inRom (0 + o) ∧ ¬ inGhcb (0 + o) ∧ 0 + o ≠ 0x1000
  rw [UInt64.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← UInt64.toNat_inj, UInt64.toNat_mod]; exact h.1
  · simp only [inRom, UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega
  · simp only [inGhcb, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega
  · rintro rfl; simp only [UInt64.reduceToNat] at h; omega

theorem norm_ev (ν : Val) : ∀ (b : B) (v : Bool), b.ev ν = v → (b.norm v).1.ev ν = (b.norm v).2 := by
  intro b
  induction b with
  | not b ih => intro v h; exact ih (!v) (by rw [← h]; simp [B.ev])
  | _ => intro v h; exact h

theorem neverN_false {ν : Val} {s : S} {a : A} (g : Rep ν s a) : s.neverN = false := by
  cases h : s.neverN
  · rfl
  · obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp h
    have ev : ∀ p ∈ s.conds.map (fun p => p.1.norm p.2), p.1.ev ν = p.2 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact norm_ev ν _ _ (g.conds q hq)
    have h1 := ev p hp
    have h2 := ev _ (List.contains_iff_mem.mp hc)
    simp only at h2
    rw [h1] at h2
    cases hv : p.2 <;> rw [hv] at h2 <;> cases h2

theorem t_ev (ν : Val) (e : Ex) : e.t.ev ν = e := by cases e <;> rfl
theorem t_evs (ν : Val) (l : List Ex) : (l.map Ex.t).map (·.ev ν) = l := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.map_cons, t_ev, ih]

/-- It is done: the CPU is at `fw_entry`; RSP; and the page at 0x70000 as `ist_ok` reads it. -/
structure SetUp (a' : A) : Prop where
  rip : a'.rip = fwEntry
  sp : a'.reg 4 = 0x80000
  ist : ∀ x ∈ istCells, a'.cell x = istCell x

/-- `fw_snp_entry`'s first instruction sets RSP. -/
theorem entry_first {a : A} (hp : a.rip = codeBase + UInt64.ofNat Handlers.fw_snp_entry) :
    stepA E a = some ((a.set 4 0x80000).next 5) := by
  have : fetch (codeBase + UInt64.ofNat Handlers.fw_snp_entry) = some (.movRI 4 0x80000, 5) := by decide +kernel
  simp only [stepA, hp, this, Option.bind_some]; rfl

theorem setup_rep {a : A} (hp : a.rip = codeBase + UInt64.ofNat Handlers.fw_snp_entry) :
    Rep (setupVal E a) setupStart ((a.set 4 0x80000).next 5) := by
  refine ⟨?_, rfl, fun r hr => ?_, (bit0_if a.zf).symm, (bit0_if a.cf).symm, fun o t ht => ?_, rfl, (List.append_nil _).symm, rfl, fun _ h => (nomatch h)⟩
  · have e : codeBase + UInt64.ofNat Handlers.fw_snp_entry + UInt64.ofNat 5 = setupAfter := by decide +kernel
    show a.rip + _ = _; rw [hp]; exact e
  · by_cases h : r = 4
    · subst h; exact (UInt64.zero_add _).symm
    · have : setupStart.get r = .v r := by
        unfold S.get setupStart
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun e => h e.symm), ← List.getD_eq_getElem?_getD, regs0_get r hr]
      rw [this]
      have : r < 32 := by omega
      simp only [T.ev, setupVal, hr, this, ↓reduceIte, A.next, A.set, h]
  · simp only [setupStart, find] at ht
    split at ht
    · rename_i e; subst e; cases ht; exact congrArg a.cell (UInt64.zero_add _)
    · cases ht

/-- **The set-up does what it says, and nothing else**, from `fw_snp_entry` to `fw_entry`, or to the `hlt` where the
guest has ended. -/
theorem setup_ok {a : A} (hp : a.rip = codeBase + UInt64.ofNat Handlers.fw_snp_entry) :
    ∃ a', Steps E a a' ∧ (∀ x, setupOff x = false → a'.cell x = a.cell x) ∧
      ((SetUp a' ∧ ((Snp E a ∧ a'.log = a.log ++ snpLog ∧ a'.cell 0x80A8 = 0x15003) ∨
          (¬ Snp E a ∧ a'.log = a.log ++ plainLog ∧ a'.cell 0x80A8 = a.cell 0x80A8))) ∨
       (Snp E a ∧ a'.rip = hltA ∧ ∃ l r, (r = 0xF100 ∨ r = 0x1F100) ∧ l <+: snpLog ∧ a'.log = a.log ++ l ++ msrReq r)) := by
  have r0 := setup_rep (E := E) hp
  obtain ⟨r, hr, hc⟩ := ends_of setup_check
  · obtain ⟨s, hs, a', stp, g, sm⟩ := srun_sound setup_ctx _ _ _ r r0 hr
    have st := stp.steps
    have hs := hc s hs
    rw [neverN_false g, Bool.false_or, Bool.or_eq_true] at hs
    have cells : ∀ {x t}, find s.cells x = some t → a'.cell x = t.ev (setupVal E a) := fun {x t} h => by
      have := g.cells x t h
      rwa [show (setupVal E a).base + x = x from UInt64.zero_add x] at this
    have gl : a'.log = a.log ++ s.log.map (·.ev (setupVal E a)) := g.log
    have e17 : (setupVal E a).ρ 17 = E.status := rfl
    have e18 : (setupVal E a).ρ 18 = a.cell 0x1000 := rfl
    refine ⟨a', .step (entry_first hp) st, fun x hx => sm x fun o ho e => ?_, ?_⟩
    · have e : x = 0 + o := e
      rw [UInt64.zero_add] at e; subst e
      have ho : setupOff x = true := ho
      rw [hx] at ho; cases ho
    · rcases hs with hs | hs
      · simp only [setupBack, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := hs
        refine .inl ⟨⟨by rw [g.rip, h1]; rfl, by rw [g.reg 4 (by decide), h2]; exact UInt64.zero_add _, fun x hx => cells (h3 x hx)⟩, ?_⟩
        rcases h with ⟨⟨i1, i2⟩, i3⟩ | ⟨⟨i1, i2⟩, i3⟩
        · exact .inl ⟨snp_of' e17 e18 g i1, by rw [gl, i2, t_evs], cells i3⟩
        · exact .inr ⟨noSnp_of' e17 e18 g i1, by rw [gl, i2, t_evs], cells i3⟩
      · simp only [setupDead, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := hs
        refine .inr ⟨snp_of' e17 e18 g h2, by rw [g.rip, h1]; rfl, ?_⟩
        obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp h3
        have e : s.log = s.log.take (s.log.length - 2) ++ s.log.drop (s.log.length - 2) := (List.take_append_drop _ _).symm
        have pre : (s.log.take (s.log.length - 2)).map (·.ev (setupVal E a)) <+: snpLog :=
          ⟨t.map (·.ev (setupVal E a)), by rw [← List.map_append, ht, t_evs]⟩
        rw [e, List.map_append, ← List.append_assoc] at gl
        rcases h with h | h
        · exact ⟨_, _, .inl rfl, pre, by rw [gl, h, t_evs]⟩
        · exact ⟨_, _, .inr rfl, pre, by rw [gl, h, t_evs]⟩

/-- **The page tables after it**: what they were, but for the GHCB page's entry. -/
theorem setup_tables {a a' : A} {M : Nat → Nat} (hm : ∀ x, setupOff x = false → a'.cell x = a.cell x)
    (h1 : a'.cell 0x80A8 = 0x15003) (hM : ∀ x, 0x1000 ≤ x → x < 0x9000 → x % 8 = 0 → (a.cell (UInt64.ofNat x)).toNat = M x) :
    ∀ x, 0x1000 ≤ x → x < 0x9000 → x % 8 = 0 → (a'.cell (UInt64.ofNat x)).toNat = Proofs.PageTables.ghcbOpen M x := by
  intro x x1 x2 x3
  unfold Proofs.PageTables.ghcbOpen
  by_cases h : x = 0x80A8
  · subst h; rw [if_pos rfl]; exact congrArg UInt64.toNat h1
  · rw [if_neg h, hm, hM x x1 x2 x3]
    cases hs : setupOff (UInt64.ofNat x) with
    | false => rfl
    | true =>
      have := setupOff_nat hs
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
      omega

/-- The pages it makes shared are those the tables then map without the C-bit, and none is ever PVALIDATEd. -/
theorem shared_kept : ((List.range 0x200).all fun k => Proofs.PageTables.sharedPageG k == sharedPages.contains (UInt64.ofNat (k * 4096))) = true ∧
    ∀ p ∈ sharedPages, Proofs.Once.Kept p.toNat := by
  constructor
  · decide +kernel
  · intro p hp
    have e : sharedPages.map (·.toNat) = 0x10000 :: ((List.range 16).map fun i => 0x30000 + 0x1000 * i) ++ [0x15000] := by
      decide +kernel
    have m : p.toNat ∈ sharedPages.map (·.toNat) := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [e] at m
    generalize p.toNat = n at m
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at m
    unfold Proofs.Once.Kept
    rcases m with (h | ⟨i, hi, h⟩) | h
    · right; right; left; omega
    · right; right; right; right; omega
    · right; right; right; left; omega

/-! ## The end of the guest -/

theorem hlt_code : fetch hltA = some (.hlt, 1) ∧ fetch (hltA + 1) = some (.jmp hltA, 2) := by decide +kernel

/-- Nothing more happens: every later state has a next one, and the same memory and log. -/
def Halted (E : Env) (a : A) : Prop := ∀ a', Steps E a a' → a'.cell = a.cell ∧ a'.log = a.log ∧ ∃ n, stepA E a' = some n

theorem halt_stays {m a' : A} (st : Steps E m a') : (m.rip = hltA ∨ m.rip = hltA + 1) →
    (a'.rip = hltA ∨ a'.rip = hltA + 1) ∧ a'.cell = m.cell ∧ a'.log = m.log := by
  induction st with
  | refl => exact fun h => ⟨h, rfl, rfl⟩
  | @step m m1 m' e _ ih =>
    intro h
    rcases h with h | h
    · have : stepA E m = some (m.next 1) := by simp only [stepA, h, hlt_code.1, Option.bind_some]; rfl
      obtain rfl := Option.some.inj (e.symm.trans this)
      obtain ⟨i1, i2, i3⟩ := ih (.inr (by simp only [A.next, h]; rfl))
      exact ⟨i1, i2, i3⟩
    · have : stepA E m = some { m with rip := hltA } := by simp only [stepA, h, hlt_code.2, Option.bind_some]; rfl
      obtain rfl := Option.some.inj (e.symm.trans this)
      obtain ⟨i1, i2, i3⟩ := ih (.inl rfl)
      exact ⟨i1, i2, i3⟩

theorem halted {a : A} (h : a.rip = hltA) : Halted E a := by
  intro a' st
  obtain ⟨h1, h2, h3⟩ := halt_stays st (.inl h)
  refine ⟨h2, h3, ?_⟩
  rcases h1 with h | h
  · exact ⟨a'.next 1, by simp only [stepA, h, hlt_code.1, Option.bind_some]; rfl⟩
  · exact ⟨{ a' with rip := hltA }, by simp only [stepA, h, hlt_code.2, Option.bind_some]; rfl⟩

/-! ## Events on the way -/

theorem setupAt_ok : noPort setupAt = true ∧
    [Handlers.setup_idt, Handlers.snp_terminate, Handlers.snp_terminate_version, Handlers.snp_active, Handlers.msr_proto,
     Handlers.make_shared, Handlers.ghcb_wrmsr].all (setupAt.contains ·) = true := by
  constructor <;> decide +kernel

/-- **An event at one of them** ends in the handlers for ever. -/
theorem setup_event (ok : E.Ok) {a : A} (hpt : (a.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) {o : Nat} (ho : o ∈ setupAt)
    (hr : a.rip = codeBase + UInt64.ofNat o) {v : Nat} (hv : v < 32) (err : Option UInt64) :
    ∃ a1, deliver E a v err = some a1 ∧ Same a a1 ∧ Gone E a1 := event_gone ok hpt setupAt_ok.1 ho hr hv err

theorem lidt_ev {ν : Val} (e : TEx) : (e.ev ν).isLidt = e.isLidt := by cases e <;> rfl

/-- **Every state on the way**, however far, until `fw_entry`: the table at 0x1000 is as it was, and once the IDT is loaded, the
CPU is at one of `setupAt`. -/
theorem setup_mid {a a' : A} (hp : a.rip = codeBase + UInt64.ofNat Handlers.fw_snp_entry) (h0 : a.log = [])
    (st : Steps E a a') : a'.cell 0x1000 = a.cell 0x1000 ∧
      (a'.log.any Ex.isLidt = true → ∃ o ∈ setupAt, a'.rip = codeBase + UInt64.ofNat o) ∨
    ∃ a1, a1.rip = fwEntry ∧ Steps E a1 a' := by
  cases st with
  | refl => exact .inl ⟨rfl, fun h => by rw [h0] at h; cases h⟩
  | step e st =>
    obtain rfl := Option.some.inj ((entry_first hp).symm.trans e)
    rcases srunAll_sound (setup_ctx (E := E) (a := a)) _ _ _ (setup_rep (E := E) hp) setup_mid_check st with
      ⟨s, hP, g, -⟩ | ⟨s1, m1, ip, hip, hs, g, st'⟩
    · simp only [setupMid, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true] at hP
      have gl : a'.log.any Ex.isLidt = s.log.any TEx.isLidt := by
        rw [g.log, show (setupVal E a).l0 = [] from h0, List.nil_append, List.any_map]
        congr 1; funext e; exact lidt_ev e
      have gm : a'.cell 0x1000 = a.cell 0x1000 := g.pml4
      rcases hP with (h | h) | ⟨o, ho, h⟩
      · exact .inl ⟨gm, fun h' => by rw [gl, h] at h'; cases h'⟩
      · exact .inr ⟨a', by rw [g.rip, h]; rfl, .refl _⟩
      · exact .inl ⟨gm, fun _ => ⟨o, ho, by rw [g.rip, h]; rfl⟩⟩
    · have hr : m1.rip = ip := by rw [g.rip, hip]; rfl
      simp only [setupCtx, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with h | h
      · -- at the `hlt`, for good
        have gm : m1.cell 0x1000 = a.cell 0x1000 := g.pml4
        obtain ⟨h1, h2, -⟩ := halt_stays st' (.inl (hr.trans h))
        refine .inl ⟨by rw [h2, gm], fun _ => ?_⟩
        rcases h1 with h1 | h1
        · exact ⟨Handlers.snp_terminate + 0x15, by decide +kernel, h1⟩
        · exact ⟨Handlers.snp_terminate + 0x16, by decide +kernel, by rw [h1]; decide +kernel⟩
      · exact .inr ⟨m1, hr.trans h, st'⟩

/-! ## The tables it loads -/

/-- `n` bytes of the code at offset `o`, little-endian. -/
def codeLe (o n : Nat) : Nat := ((codeNat.drop o).take n).foldr (fun b r => b + 256 * r) 0

/-- The IDT: 32 gates at `idt64`, the one `gate` reads. -/
theorem idt_ok : codeLe Handlers.idt64_desc 2 = 32 * 16 - 1 ∧ codeLe (Handlers.idt64_desc + 2) 8 = Handlers.base + Handlers.idt64 := by
  decide +kernel

/-- Every gate: present, an interrupt gate, code segment 0x10. -/
theorem gates_ok : (List.range 32).all (fun v => codeLe (Handlers.idt64 + 16 * v + 2) 2 == 0x10 &&
    codeLe (Handlers.idt64 + 16 * v + 5) 1 == 0x8E && codeLe (Handlers.idt64 + 16 * v + 8) 8 == 0) = true := by decide +kernel

/-- The GDT: segment 0x10 is 64-bit code, 0x18 flat data.  And LTR's: two entries at 0x70000. -/
theorem gdt_ok : codeLe Handlers.gdt64_desc 2 = 31 ∧ codeLe (Handlers.gdt64_desc + 2) 8 = Handlers.base + Handlers.gdt64 ∧
    codeLe (Handlers.gdt64 + 0x10) 8 = 0x00AF9B000000FFFF ∧ codeLe (Handlers.gdt64 + 0x18) 8 = 0x00CF93000000FFFF ∧
    codeLe Handlers.ist_gdt_desc 2 = 0x17 ∧ codeLe (Handlers.ist_gdt_desc + 2) 8 = 0x70000 := by decide +kernel

/-- The base of the TSS a descriptor names: its bits 16-39 and 56-63. -/
def tssBase (d : UInt64) : UInt64 := ((d >>> (16 : UInt64)) &&& (0xFFFFFF : UInt64)) ||| ((d >>> (56 : UInt64)) <<< (24 : UInt64))

/-- **The TSS**: selector 8 is a present 64-bit TSS of 0x68 bytes, below 4 GB, and its IST1 and IST2 (at 36 and
44) are the stacks `deliver` uses. -/
theorem ist_ok {a' : A} (h : SetUp a') :
    a'.cell 0x70010 = 0 ∧ a'.cell 0x70008 &&& 0xFFFF = 0x67 ∧ (a'.cell 0x70008 >>> (40 : UInt64)) &&& (0xFF : UInt64) = 0x89 ∧
    a'.cell (tssBase (a'.cell 0x70008) + 36) = istTop 1 ∧ a'.cell (tssBase (a'.cell 0x70008) + 44) = istTop 2 := by
  have e : ∀ x ∈ istCells, a'.cell x = istCell x := h.ist
  have d : a'.cell 0x70008 = 0x0000890700840067 := e _ (by decide)
  rw [d]
  rw [show tssBase 0x0000890700840067 + 36 = 0x700A8 by decide, show tssBase 0x0000890700840067 + 44 = 0x700B0 by decide]
  exact ⟨e _ (by decide), by decide, by decide, e _ (by decide), e _ (by decide)⟩

end Snpfw.Fwl.Asm
