import Snpfw.Proofs.RomBoot
import Snpfw.Fwl.Inject

/-!
# The boot, whatever events the host injects

`rom_boot` is about a CPU left alone.  Here the host may inject an interrupt or an exception before any
instruction (`Fwl/Inject.lean` says what the handlers do with one; `Proofs/EventStep.lean` proves it of the 64-bit ones' bytes).

* `reset32_events`: under SEV-SNP, every run of the 32-bit code that gets to its far jump, with any
  events on the way, gets there with the page tables, the C-bit in them, and the control registers
  that `rom_boot` needs.  In particular a #GP at the RDMSR of SEV_STATUS, which makes it read 0
  ("no SEV"), leads only to a stop.
* `rom_entry_events`: from `fw_entry`, at any moment of any run with any events, either the kernel has been
  entered as `rom_boot` says (verified images, a correct zero page), or the CPU is in the ROM's code or has
  stopped, not having handed over, having PVALIDATEd no page twice and touched only what it may.
* `rom_boot_events` joins the two.

So what the host gains by injecting events is that the boot stops, which it can always have.
-/

namespace Snpfw.Proofs.Events
open Snpfw Snpfw.Fwl Snpfw.Linked Snpfw.Proofs.Rom Snpfw.Proofs.Once Snpfw.Proofs.RomMachine
  Snpfw.Proofs.Reset32 Snpfw.Proofs.Snp32 Snpfw.Proofs.PageTables Snpfw.Proofs.Validate Snpfw.Gen.Rom

set_option linter.deprecated false

/-! ## 64-bit -/

/-- The run so far, since `s0`: nothing handed over, no page PVALIDATEd twice nor one that must not be,
and only what may be touched touched. -/
def Within (s0 s : St) : Prop :=
  ∃ t, s.trace = s0.trace ++ t ∧ NoHand t ∧ ValidatesOnce t ∧ TouchesOK s0 s

theorem once_prefix {t u : List Ev} (h : ValidatesOnce (t ++ u)) : ValidatesOnce t := by
  obtain ⟨h1, h2⟩ := h
  rw [pvals_append] at h1
  exact ⟨(List.nodup_append.mp h1).1, fun g z v hm => h2 g z v (List.mem_append_left _ hm)⟩

theorem stopMsg_noPval (c : UInt64) : NoPval (stopMsg c) := by
  intro e he g z v
  simp only [stopMsg, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> simp [comEv]

/-- Where a run ends, what `Within` says of PVALIDATE and of the bytes touched holds. -/
theorem end_ok {img : List Piece} {b : Nat} {s0 : St} {p : MX} (hx : ∃ t, p.st.trace = s0.trace ++ t)
    (h : Entered s0 p ∨ Stopped img b s0 p) :
    ∃ t, p.st.trace = s0.trace ++ t ∧ ValidatesOnce t ∧ TouchesOK s0 p.st := by
  rcases h with ⟨e, _, _, ⟨t, ht, hv⟩, hto⟩ | ⟨_, _, c, s, hs, _, t, ht, _, hv, hto⟩
  · obtain ⟨t', ht'⟩ := hx
    simp only [ht', List.append_assoc] at ht
    cases List.append_cancel_left ht
    exact ⟨t', ht', once_prefix hv, hto⟩
  · refine ⟨t ++ stopMsg c, by rw [hs]; simp only [ht, List.append_assoc], ⟨?_, fun g z v hm => ?_⟩, ?_⟩
    · rw [pvals_append, pvals_noPval _ (stopMsg_noPval c), List.append_nil]; exact hv.1
    · rcases List.mem_append.mp hm with hm | hm
      · exact hv.2 g z v hm
      · exact absurd rfl (stopMsg_noPval c _ hm g z v)
    · rw [hs]; exact hto

/-- A state on the way to such an end is `Within`. -/
theorem within_of {img : List Piece} {b : Nat} {s0 : MX} {m p : MX} (h0 : Runs img b s0 m)
    (h1 : Runs img b m p) (h : Entered s0.st p ∨ Stopped img b s0.st p) : Within s0.st m.st := by
  obtain ⟨t, ht, hv, hto⟩ := end_ok (by
    obtain ⟨⟨⟨t0, e0, -⟩, -⟩, -⟩ := h0.ext
    obtain ⟨⟨⟨t1, e1, -⟩, -⟩, -⟩ := h1.ext
    exact ⟨t0 ++ t1, by rw [e1, e0, List.append_assoc]⟩) h
  obtain ⟨⟨-, g0⟩, t0, e0, n0⟩ := h0.ext
  obtain ⟨⟨-, g1⟩, t1, e1, -⟩ := h1.ext
  refine ⟨t0, e0, n0, ?_, hto.before g0 g1⟩
  have : t = t0 ++ t1 := by
    rw [e1, e0, List.append_assoc] at ht
    exact (List.append_cancel_left ht).symm
  rw [this] at hv; exact once_prefix hv

/-- The stop's `hlt` is the end: only an event's stop comes after. -/
theorem stopped_end {img : List Piece} {b : Nat} {s0 : St} {p : MX} {s : IState}
    (h : Stopped img b s0 p) (hr : IRuns img b p s) : s = .run p ∨ s = .stopped p.st := by
  obtain ⟨_, hd, _⟩ := h
  cases hr with
  | refl => exact .inl rfl
  | stop => exact .inr rfl
  | step h1 _ =>
    obtain ⟨_, _, _, hd', hx⟩ := h1
    rw [hd] at hd'; cases hd'; cases hx
  | port _ hp hx _ =>
    have := portAt_decode hp p.rip
    rw [hd] at this; cases this; cases hx

/-- At a call of the primitive `n` of `rom/handlers.S`: RSP is in the stack, with room; and `n` is one of the two, PVALIDATE's
only to make a 4 KB page valid. -/
def CallOk (n : String) (m : MX) : Prop :=
  Room 1 (m.reg 4) ∧ (n = "fw_prim_vmgexit_msr" ∨ n = "fw_prim_pvalidate" ∧ m.reg 6 = 0 ∧ m.reg 2 = 1)

/-- A state the model's machine can step from, at a call of a primitive, is `CallOk`, if what follows validates as it may. -/
theorem call_at {img : List Piece} {b : Nat} {s0 : St} {m m' : MX} (h0 : ∃ t, m.st.trace = s0.trace ++ t) (h : MStep img b m m')
    (hv : ∃ t, m'.st.trace = s0.trace ++ t ∧ ValidatesOnce t) {n : String} {len : Nat}
    (hd : decode m.rip (img.drop (m.rip - b)) = some (.callSym n, len)) : CallOk n m := by
  obtain ⟨_, _, _, hd', hx⟩ := h
  rw [hd] at hd'; cases hd'
  cases hx with
  | @callSym _ _ p _ s' _ _ _ _ hsym hr hroom hrun =>
    refine ⟨hroom, ?_⟩
    cases p <;> simp only [PrimOp.routine, reduceCtorEq] at hr
    · exact .inl hsym.symm
    · refine .inr ⟨hsym.symm, ?_⟩
      obtain ⟨t0, e0⟩ := h0
      obtain ⟨t, e, -, hv⟩ := hv
      have ht : s'.trace = m.st.trace ++ [.pvalidate (m.reg 7) (m.reg 6) (m.reg 2)] := by
        have hrun : Prim.pvalidate (m.reg 7) (m.reg 6) (m.reg 2) m.st = _ := hrun
        unfold Prim.pvalidate at hrun
        dsimp only at hrun
        (repeat' split at hrun) <;> (cases hrun; rfl)
      have e : s'.trace = s0.trace ++ t := e
      rw [ht, e0, List.append_assoc] at e
      have := hv (m.reg 7) (m.reg 6) (m.reg 2) (by rw [← List.append_cancel_left e]; simp)
      exact ⟨this.1, this.2.1⟩

/-- **The ROM's bytes from `fw_entry`, with events.**  At any moment `s` of any run, with any events:
either the kernel has been entered, at a state `p` that is `Entered` (`rom_boot`'s good end), or nothing has
been handed over and the run is `Within` what it may do; and then, if the CPU still runs, it runs the
ROM's bytes, and at a call of a primitive of `rom/handlers.S`, RSP is in the stack, with room, and the arguments are the two's (`CallOk`). -/
theorem rom_entry_events (b : Nat) (hb : b + (image RomCode.romCode).length < 2 ^ 64) (m : MX)
    (hsh : ∀ x, m.st.shared x = true → Boot.Region desc 4096 x ∨ Boot.Region bounce 0x10000 x ∨ Boot.Region ghcb_page 4096 x)
    (hpc : m.rip = b + codeAt RomCode.romCode (Program.code rom).length) {s : IState}
    (hr : IRuns (image RomCode.romCode) b m s) :
    (∃ p, Entered m.st p ∧ Runs (image RomCode.romCode) b m p ∧ IRuns (image RomCode.romCode) b p s) ∨
    (Within m.st s.st ∧ ∀ m', s = .run m' →
      (b ≤ m'.rip ∧ m'.rip < b + (image RomCode.romCode).length) ∧
      (∃ mi len, decode m'.rip ((image RomCode.romCode).drop (m'.rip - b)) = some (mi, len)) ∧
      ∀ n len, decode m'.rip ((image RomCode.romCode).drop (m'.rip - b)) = some (.callSym n, len) →
        CallOk n m') := by
  have noCall : ∀ {p}, Stopped (image RomCode.romCode) b m.st p → ∀ n len,
      decode p.rip ((image RomCode.romCode).drop (p.rip - b)) = some (.callSym n, len) →
        CallOk n p := fun {p} ⟨_, hd, _⟩ n len h => by rw [hd] at h; cases h
  have inHlt : ∀ {p}, Stopped (image RomCode.romCode) b m.st p →
      b ≤ p.rip ∧ p.rip < b + (image RomCode.romCode).length := fun {p} ⟨h1, hd, _⟩ => by
    refine ⟨h1, ?_⟩
    by_cases hl : p.rip < b + (image RomCode.romCode).length
    · exact hl
    · rw [List.drop_eq_nil_of_le (by omega), decode_nil] at hd; cases hd
  have inDec : ∀ {p}, Stopped (image RomCode.romCode) b m.st p →
      ∃ mi len, decode p.rip ((image RomCode.romCode).drop (p.rip - b)) = some (mi, len) := fun {p} ⟨_, hd, _⟩ => ⟨_, _, hd⟩
  rcases hr.through (rom_entry_machine b hb m hsh hpc) with ⟨p, hp | hp, h1, h2⟩ | ⟨m', h1, hm, e⟩
  · exact .inl ⟨p, hp, h1, h2⟩
  · refine .inr ?_
    have hw := within_of h1 .refl (.inr hp)
    rcases stopped_end hp h2 with rfl | rfl
    · exact ⟨hw, fun m' e => by cases e; exact ⟨inHlt hp, inDec hp, noCall hp⟩⟩
    · exact ⟨hw, fun m' e => nomatch e⟩
  · obtain ⟨p, hp, h2⟩ := hm.exists
    have hw := within_of h1 h2 hp
    rcases e with rfl | rfl
    · cases hm with
      | done hp' =>
        rcases hp' with hp' | hp'
        · exact .inl ⟨m', hp', h1, .refl⟩
        · exact .inr ⟨hw, fun _ e => by cases e; exact ⟨inHlt hp', inDec hp', noCall hp'⟩⟩
      | step he hall =>
        obtain ⟨_, hs⟩ := he
        have hd : ∃ mi len, decode m'.rip ((image RomCode.romCode).drop (m'.rip - b)) = some (mi, len) := by
          obtain ⟨mi, len, _, hd, _⟩ := hs; exact ⟨mi, len, hd⟩
        obtain ⟨p', hp', h3⟩ := (hall _ hs).exists
        obtain ⟨t1, e1, -, hv, -⟩ := within_of (h1.snoc hs) h3 hp'
        have ⟨t0, e0, _⟩ := hw
        exact .inr ⟨hw, fun _ e => by cases e; exact ⟨hs.inside, hd, fun n len hc => call_at ⟨t0, e0⟩ hs ⟨t1, e1, hv⟩ hc⟩⟩
    · exact .inr ⟨hw, fun _ e => nomatch e⟩

/-! ## 32-bit -/

theorem ToCpuid.at {img : List Piece} {b : Nat} {cpu : Cpu} {rd : Nat} {m : S32} {r : Nat}
    {i : I32} {len : Nat} (hr : m.eip = r) (hne : r ≠ rd)
    (hb : b ≤ r) (hd : decode32 r (img.drop (r - b)) = some (i, len)) (hex : ∃ m', Exec32 cpu (r + len) i m m')
    (h : ∀ m', Exec32 cpu (r + len) i m m' → ToCpuid img b cpu rd m') : ToCpuid img b cpu rd m := by
  subst hr
  obtain ⟨m1, h1⟩ := hex
  refine .step hne ⟨m1, i, len, hb, hd, h1⟩ fun m' ⟨i', len', _, hd', hm'⟩ => ?_
  rw [hd] at hd'; cases hd'
  exact h _ hm'

set_option hygiene false in
/-- One step at offset `k` of the code, on the way to the CPUID. -/
macro "tc32" k:term "," ex:term : tactic => `(tactic|
  (refine ToCpuid.at (r := A + $k) (by first | assumption | rfl | omega | (simp only; omega)) (by omega) (by omega)
    (by rw [drop32 hb himg $k (by decide)]; rfl) ⟨_, $ex⟩ fun m hx => ?_; cases hx <;> try contradiction))

set_option maxRecDepth 20000 in
/-- After a #GP at the RDMSR of SEV_STATUS: EAX is 0, "no SEV", and the code goes to `sevDetect`,
whose first CPUID is as far as it gets under SEV-SNP. -/
theorem faked_gp {img rest : List Piece} {b A : Nat} {cpu : Cpu} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (s : S32) (hs : s.eip = A + 271) (h0 : s.reg 0 = 0) :
    ToCpuid img b cpu (A + 269) s := by
  tc32 271, .movRR
  tc32 273, .alu (zf := false) (cf := false) (by decide)
  tc32 276, .cmp
  tc32 279, .jcc
  refine ToCpuid.at (r := A + 281) (i := .jmp (A : Int)) (len := 5) ?_ (by omega) (by omega)
    (by rw [drop32 hb himg 281 (by decide)]
        have : decode32 (A + 281) (reset32.drop 281 ++ rest) =
          some (.jmp ((A + 281 : Nat) + 5 + sextI 0xFFFFFEE2), 5) := rfl
        rw [this]; congr 3; simp [sextI]; omega) ⟨_, .jmp⟩ fun m hx => ?_
  · refine if_neg ?_
    simp only [upd32, h0, UInt8.reduceToNat, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte]
    decide
  cases hx
  tc32 0, .xorRR (zf := false) (cf := false)
  tc32 2, .movImm
  refine .here (by simp only; omega) ⟨2, ?_⟩
  simp only
  rw [show A + 2 + 5 = A + 7 by omega, drop32 hb himg 7 (by decide)]
  rfl

set_option maxRecDepth 20000 in
/-- The 32-bit code's two ends are ends: no step leaves the `hlt` or the far jump. -/
theorem no_step {img rest : List Piece} {b A : Nat} {cpu : Cpu} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) {m m' : S32} (he : m.eip = A + 368 ∨ m.eip = A + 257) :
    ¬ Step32 img b cpu m m' := by
  rintro ⟨i, len, _, hd, hx⟩
  rcases he with he | he
  · rw [he, drop32 hb himg 368 (by decide)] at hd
    have : decode32 (A + 368) (reset32.drop 368 ++ rest) = some (.hlt, 1) := rfl
    rw [this] at hd; cases hd; cases hx
  · rw [he, drop32 hb himg 257 (by decide)] at hd
    have : decode32 (A + 257) (reset32.drop 257 ++ rest) = some (.ljmp 0x10 "fw_snp_entry", 7) := rfl
    rw [this] at hd; cases hd; cases hx

set_option maxRecDepth 20000 in
/-- From a state whose runs without events end in `P`, `P` only at the code's two ends: a run with events
that is at the far jump is at a `P`. -/
theorem runs32_end {img rest : List Piece} {b A : Nat} {cpu : Cpu} {P : S32 → Prop} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (hP : ∀ m, P m → m.eip = A + 368 ∨ m.eip = A + 257)
    {m m' : S32} {s : IState32} (hr : IRuns32 img b cpu (A + 269) m s) (hm : Reaches32 img b cpu P m)
    (hs : s = .run m') (he : m'.eip = A + 257) : P m' := by
  induction hr with
  | refl =>
    cases hs
    cases hm with
    | done h => exact h
    | step _ h _ => obtain ⟨_, h⟩ := h; exact absurd h (no_step hb himg (.inr he))
  | stop => cases hs
  | step _ h1 _ ih =>
    cases hm with
    | done h => exact absurd h1 (no_step hb himg (hP _ h))
    | step _ _ hall => exact ih (hall _ h1) hs
  | gp h0 _ hr _ =>
    rcases (faked_gp hb himg _ rfl rfl).runs hr with e | ⟨m1, e, hc⟩
    · rw [hs] at e; cases e
    · rw [hs] at e; cases e
      -- on the way to the CPUID, and at the far jump: no, that decodes as neither
      exfalso
      cases hc with
      | here _ h =>
        obtain ⟨len, h⟩ := h
        rw [he, drop32 hb himg 257 (by decide)] at h
        have : decode32 (A + 257) (reset32.drop 257 ++ rest) = some (.ljmp 0x10 "fw_snp_entry", 7) := rfl
        rw [this] at h; cases h
      | step _ h _ => obtain ⟨_, h⟩ := h; exact no_step hb himg (.inr he) h


/-- The address the #GP handler serves holds the RDMSR of SEV_STATUS, two bytes long. -/
theorem served_rdmsr {img rest : List Piece} {b A : Nat} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) :
    decode32 (A + 269) (img.drop (A + 269 - b)) = some (.rdmsr, 2) := by
  rw [drop32 hb himg 269 (by decide)]; rfl

/-- **The boot under SEV-SNP, with events.**  A CPU with SEV_STATUS[2:0] = 7 (SEV, ES, SNP), from
`fw_reset32`, with any events the host injects, at any moment: if it is at the far jump to
`fw_entry`, then the CPUID page gave a C-bit at `cpos`, 32 to 51, paging is on with CR3 = 0x1000, and
the ROM's bytes run from there, again with any events, are at every moment `s'` as
`rom_entry_events` says: in or past a kernel entered as `rom_boot` says, or `Within` what the firmware may
do, the CPU in the ROM's code or stopped. -/
theorem rom_boot_events (cpu : Cpu) {img32 rest : List Piece} {b32 A : Nat} (hb32 : b32 ≤ A)
    (himg : img32.drop (A - b32) = reset32 ++ rest) (s : S32) (hs : s.eip = A + 264)
    (h7 : cpu.status.toUInt32 &&& 7 = 7)
    (b : Nat) (hb : b + (image RomCode.romCode).length < 2 ^ 64)
    {m : S32} (hr : IRuns32 img32 b32 cpu (A + 269) s (.run m)) (he : m.eip = A + 257) :
    ∃ E cpos, snpMask s.mem = some E ∧ 32 ≤ cpos ∧ cpos < 52 ∧ E.toNat * 4294967296 = 2 ^ cpos ∧
      m.cr3 = 0x1000 ∧ m.cr4 = s.cr4 ||| 0x20 ∧ m.efer = s.efer ||| 0x100 ∧ m.cr0 = s.cr0 ||| 0x80000000 ∧
      ∀ (m64 : MX) (M : Nat → Nat), (M = word m.mem ∨ M = ghcbOpen (word m.mem)) →
        (∀ x : UInt64, m64.st.shared x = true → x.toNat < 2 ^ 32 ∧
          ∃ pa, walk cpos M m.cr3.toNat x.toNat = some (pa, false)) →
        m64.rip = b + codeAt RomCode.romCode (Program.code Linked.rom).length →
        ∀ s', IRuns (image RomCode.romCode) b m64 s' →
          (∃ p, Entered m64.st p ∧ Runs (image RomCode.romCode) b m64 p ∧
            IRuns (image RomCode.romCode) b p s') ∨
          (Within m64.st s'.st ∧ ∀ m', s' = .run m' →
            (b ≤ m'.rip ∧ m'.rip < b + (image RomCode.romCode).length) ∧
            (∃ mi len, decode m'.rip ((image RomCode.romCode).drop (m'.rip - b)) = some (mi, len)) ∧
            ∀ n len, decode m'.rip ((image RomCode.romCode).drop (m'.rip - b)) = some (.callSym n, len) →
              CallOk n m') := by
  have hP := runs32_end hb32 himg (fun m h => by
    rcases h with ⟨h, -⟩ | ⟨_, -, h, -⟩
    · exact .inl h
    · exact .inr h) hr (entry_full (cpu := cpu) hb32 himg s hs) rfl he
  rcases hP with ⟨h, -⟩ | ⟨E, hE, -, -, -, hw, -, hc3, hc4, hef, hc0⟩
  · omega
  rw [entryMask_snp _ _ h7] at hE
  obtain ⟨cpos, h1, h2, h3⟩ := snpMask_cbit hE
  refine ⟨E, cpos, hE, h1, h2, h3, hc3, hc4, hef, hc0, fun m64 M hM hpt hpc s' hr' => ?_⟩
  exact rom_entry_events b hb m64
    (hsh_of_mem _ h1 (word m.mem) M (fun a ha1 ha2 ha8 => by rw [hw a ha1 ha2 ha8, h3]) hM m64.st
      (by rw [hc3] at hpt; exact hpt)) hpc hr'

end Snpfw.Proofs.Events
