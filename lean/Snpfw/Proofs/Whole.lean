import Snpfw.Fwl.Whole
import Snpfw.Proofs.Setup
import Snpfw.Proofs.Gp32
import Snpfw.Proofs.Events
import Snpfw.Proofs.OneMemory
import Snpfw.Proofs.RomKept
import Snpfw.Proofs.VcJoin

/-!
# From the reset vector to the kernel, whatever the host injects

`whole`: every state the machine of `Fwl/Whole.lean` can come to from the CPU's reset state, under SEV-SNP, with any
event at any moment, is one of two:

* it is in the kernel, entered as `rom_boot`'s good end says (`Entered`: the kernel, initrd and command line are those of the
  hashes table, which is the one the launch measured; a correct zero page; pages validated once; only what may be touched touched);
* it runs the ROM's own instructions, or has stopped, and nothing has been handed over.

So the host's events can stop the boot, and can do nothing else.  It is a statement about every run; that a run left alone does
get there is `boots` (`Proofs/Boots.lean`).
-/

namespace Snpfw.Proofs.Whole
open Snpfw Snpfw.Fwl Snpfw.Fwl.Whole Snpfw.Gen Snpfw.Proofs.PageTables Snpfw.Proofs.Reset32 Snpfw.Proofs.Start
  Snpfw.Proofs.RomMachine Snpfw.Proofs.Events Snpfw.Proofs.Snp32 Snpfw.Proofs.OneMemory

set_option linter.deprecated false

/-! ## Addresses -/

theorem entry_at : romBase + codeAt RomCode.romCode (Program.code Linked.rom).length = Asm.fwEntry.toNat := by decide +kernel
theorem snp_entry_at : labelAt "fw_snp_entry" = some (Asm.codeBase + UInt64.ofNat Handlers.fw_snp_entry) := by decide +kernel

/-! ## Memory as bytes and as cells -/

theorem byte_nat64 (v : UInt64) (j : Nat) (hj : j < 8) : (v >>> (8 * UInt64.ofNat j)).toUInt8.toNat = v.toNat / 2 ^ (8 * j) % 256 := by
  have e : (8 * UInt64.ofNat j).toNat = 8 * j := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat']
    show 8 * (j % 2 ^ 64) % 2 ^ 64 = 8 * j
    omega
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (by omega : 8 * j < 64), Nat.shiftRight_eq_div_pow]

theorem cell_split {x : UInt64} (a j : Nat) (hx : x.toNat = a + j) (ha : a % 8 = 0) (hj : j < 8) :
    x - x % 8 = UInt64.ofNat a ∧ x % 8 = UInt64.ofNat j := by
  have hl := x.toNat_lt
  have e : (x % 8).toNat = j := by rw [UInt64.toNat_mod, hx]; show (a + j) % 8 = j; omega
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; omega), e, hx, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · apply UInt64.toNat_inj.mp
    rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem byteOf_nat (cell : UInt64 → UInt64) {x : UInt64} (a j : Nat) (hx : x.toNat = a + j) (ha : a % 8 = 0) (hj : j < 8) :
    (byteOf cell x).toNat = (cell (UInt64.ofNat a)).toNat / 2 ^ (8 * j) % 256 := by
  obtain ⟨h1, h2⟩ := cell_split a j hx ha hj
  unfold byteOf
  rw [h1, h2, byte_nat64 _ _ hj]

/-- A cell whose eight bytes are `m`'s is `m`'s quadword. -/
theorem cell_word {cell : UInt64 → UInt64} {m : Nat → UInt8} (h : ∀ x : UInt64, x.toNat < 2 ^ 32 → byteOf cell x = m x.toNat)
    {a : Nat} (ha : a % 8 = 0) (hl : a + 8 ≤ 2 ^ 32) : (cell (UInt64.ofNat a)).toNat = word m a := by
  have b : ∀ j < 8, (m (a + j)).toNat = (cell (UInt64.ofNat a)).toNat / 2 ^ (8 * j) % 256 := fun j hj => by
    have e : (UInt64.ofNat (a + j)).toNat = a + j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [← byteOf_nat cell (x := UInt64.ofNat (a + j)) a j e ha hj, h _ (by rw [e]; omega), e]
  have hv := (cell (UInt64.ofNat a)).toNat_lt
  unfold word
  rw [show m a = m (a + 0) from rfl, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide),
    b 5 (by decide), b 6 (by decide), b 7 (by decide)]
  generalize (cell (UInt64.ofNat a)).toNat = v at hv
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow]
  omega

/-- The quadword of a cell's bytes is the cell. -/
theorem rdW_cell {mem : UInt64 → UInt8} {cell : UInt64 → UInt64} {a : Nat} (ha : a % 8 = 0) (hl : a + 8 ≤ 2 ^ 32)
    (h : ∀ x : UInt64, a ≤ x.toNat → x.toNat < a + 8 → mem x = byteOf cell x) : rdW mem (UInt64.ofNat a) = cell (UInt64.ofNat a) := by
  have b : ∀ j < 8, (mem (UInt64.ofNat a + UInt64.ofNat j)).toNat = (cell (UInt64.ofNat a)).toNat / 2 ^ (8 * j) % 256 := fun j hj => by
    have e : (UInt64.ofNat a + UInt64.ofNat j).toNat = a + j := by
      rw [← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [h _ (by omega) (by omega), byteOf_nat cell a j e ha hj]
  have hv := (cell (UInt64.ofNat a)).toNat_lt
  have b0 := b 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
  apply UInt64.toNat_inj.mp
  unfold rdW
  rw [b0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, show (2 : UInt64) = UInt64.ofNat 2 from rfl,
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, show (4 : UInt64) = UInt64.ofNat 4 from rfl, show (5 : UInt64) = UInt64.ofNat 5 from rfl,
    show (6 : UInt64) = UInt64.ofNat 6 from rfl, show (7 : UInt64) = UInt64.ofNat 7 from rfl,
    b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide), b 5 (by decide), b 6 (by decide), b 7 (by decide),
    UInt64.toNat_ofNat']
  generalize (cell (UInt64.ofNat a)).toNat = v at hv
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow]
  omega

/-! ## 16- and 32-bit mode -/

/-- `Prot`, but for CR0. -/
structure Segs (s : Start.S) : Prop where
  cs : s.cs = Start.flatCode
  seg : ∀ r, r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 → s.seg r = Start.flatData
  gdtr : s.gdtr = ⟨Start.base + Start.gdt, 31⟩
  idtr : s.idtr = ⟨Start.base + Start.idt, 111⟩
  fl : s.eflags &&& 0x24600 = 0

theorem Segs.prot {s s1 : Start.S} (h : Segs s) (h1 : Start.Prot s1) (e : s.cr0 = s1.cr0) : Start.Prot s :=
  ⟨by rw [e]; exact h1.pe, h.cs, h.seg, h.gdtr, h.idtr, h.fl⟩

theorem segs_of {s : Start.S} (h : Start.Prot s) : Segs s := ⟨h.cs, h.seg, h.gdtr, h.idtr, h.fl⟩

theorem Segs.next {s s' : Start.S} {m' : S32} (h : Segs s) (w : With32 s m' s') : Segs s' :=
  ⟨w.cs.trans h.cs, fun r hr => by rw [w.seg]; exact h.seg r hr, w.gdtr.trans h.gdtr, w.idtr.trans h.idtr, w.fl.trans h.fl⟩

theorem irun_trans {img : List Piece} {b : Nat} {cpu : Cpu} {rd : Nat} {m0 : S32} {t : IState32} (r : IRuns32 img b cpu rd m0 t) :
    ∀ {m u}, t = .run m → IRuns32 img b cpu rd m u → IRuns32 img b cpu rd m0 u := by
  induction r with
  | refl => intro m u e h; cases e; exact h
  | stop => intro m u e; cases e
  | step hn h1 _ ih => intro m u e h; exact .step hn h1 (ih e h)
  | gp h0 h1 _ ih => intro m u e h; exact .gp h0 h1 (ih e h)

theorem img_self : reset32.drop (reset32At - reset32At) = reset32 ++ [] := by
  rw [Nat.sub_self, List.drop_zero, List.append_nil]

set_option maxRecDepth 20000 in
/-- The CPU runs `fw_reset32`'s instructions all the way. -/
theorem in_code {cpu : Cpu} {P : S32 → Prop} {m0 : S32} {t : IState32} (hP : ∀ m, P m → m.eip = reset32At + 368 ∨ m.eip = reset32At + 257)
    (r : IRuns32 reset32 reset32At cpu (reset32At + 269) m0 t) (hm : Reaches32 reset32 reset32At cpu P m0) :
    ∀ m, t = .run m → reset32At ≤ m.eip ∧ m.eip < reset32At + 371 := by
  have inside : ∀ {m : S32} {i len}, reset32At ≤ m.eip → decode32 m.eip (reset32.drop (m.eip - reset32At)) = some (i, len) →
      reset32At ≤ m.eip ∧ m.eip < reset32At + 371 := fun {m i len} h1 h2 => by
    refine ⟨h1, ?_⟩
    by_cases hl : m.eip - reset32At < 371
    · omega
    · rw [List.drop_eq_nil_of_le (by rw [Start.reset32_length]; omega)] at h2; cases h2
  induction r with
  | refl =>
    intro m e; cases e
    cases hm with
    | done h => rcases hP _ h with h | h <;> omega
    | step _ h _ => obtain ⟨_, i, len, hb, hd, _⟩ := h; exact inside hb hd
  | stop => intro m e; cases e
  | step _ h1 _ ih =>
    intro m e
    cases hm with
    | done h => exact absurd h1 (no_step (Nat.le_refl _) img_self (hP _ h))
    | step _ _ hall => exact ih (hall _ h1) m e
  | gp h0 _ hr _ =>
    intro m e
    rcases (faked_gp (Nat.le_refl _) img_self _ rfl rfl).runs hr with e' | ⟨m1, e', hc⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'; cases e'
      cases hc with
      | here _ h =>
        obtain ⟨len, h⟩ := h
        by_cases hb : reset32At ≤ m.eip
        · exact inside hb h
        · rw [show m.eip - reset32At = 0 by omega, List.drop_zero] at h
          have : decode32 m.eip reset32 = some (.xorRR 0 0, 2) ∨ ∃ a b, decode32 m.eip reset32 = some (.xorRR a b, 2) := .inr ⟨_, _, rfl⟩
          rcases this with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h
      | step _ h _ => obtain ⟨_, i, len, hb, hd, _⟩ := h; exact inside hb hd

/-- An instruction that writes CR0. -/
def writesCr0 : I32 → Bool
  | .movToCr 0 _ => true
  | _ => false

/-- The one that does is the last before the far jump. -/
theorem one_cr0 : ∀ k < 371, (match decode32 (reset32At + k) (reset32.drop k) with
    | some (i, len) => !writesCr0 i || k + len == 257 | none => true) = true := by decide +kernel

theorem exec_cr0 {cpu : Cpu} {n : Nat} {i : I32} {m m' : S32} (h : Exec32 cpu n i m m') :
    m'.cr0 = m.cr0 ∨ (writesCr0 i = true ∧ m'.eip = n) := by
  cases h with
  | @movToCr _ c r =>
    by_cases hc : c = 0
    · subst hc; exact .inr ⟨rfl, rfl⟩
    · exact .inl (if_neg hc)
  | _ => exact .inl rfl

theorem step_cr0 {cpu : Cpu} {m m' : S32} (h : Step32 reset32 reset32At cpu m m') :
    m'.cr0 = m.cr0 ∨ m'.eip = reset32At + 257 := by
  obtain ⟨i, len, hb, hd, hx⟩ := h
  rcases exec_cr0 hx with h | ⟨h, e⟩
  · exact .inl h
  · right
    by_cases hl : m.eip - reset32At < 371
    · have := one_cr0 _ hl
      rw [show reset32At + (m.eip - reset32At) = m.eip by omega, hd] at this
      simp only [h, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      omega
    · rw [List.drop_eq_nil_of_le (by rw [Start.reset32_length]; omega)] at hd; cases hd

/-- And there is one far jump. -/
theorem one_far : ∀ k < 371, (match decode32 (reset32At + k) (reset32.drop k) with
    | some (.ljmp _ _, _) => k == 257 | _ => true) = true := by decide +kernel

theorem or_pg (x : UInt32) : ¬ (x ||| 0x80000000) &&& 0x80000000 = 0 := by
  intro h
  rw [and_or, UInt32.and_self] at h
  have h := congrArg UInt32.toNat h
  rw [UInt32.toNat_or] at h
  have : (0x80000000 : UInt32).toNat ≤ (x &&& 0x80000000).toNat ||| (0x80000000 : UInt32).toNat := Nat.right_le_or
  rw [h] at this; exact absurd this (by decide)

/-- Where the start's instructions are: offset and segment base. -/
def startAt : List (Nat × Nat) := [(0xfff0, 0xFFFF0000), (0xf000, 0xFFFF0000), (0xf001, 0xFFFF0000), (0xf002, 0xFFFF0000), (0xf009, 0xFFFF0000), (0xf00c, 0xFFFF0000), (0xf010, 0xFFFF0000), (0xf013, 0xFFFF0000), (0xfffff01b, 0), (0xfffff01f, 0), (0xfffff021, 0), (0xfffff023, 0), (0xfffff025, 0), (0xfffff027, 0), (0xfffff029, 0), (0xfffff02e, 0), (0xfffff035, 0)]

theorem start_ip (o : Start.S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) :
    ∀ k < 17, (Start.run o k (s0 c reg seg mem)).map Start.S.eip = some (startAt.getD k (0, 0)).1 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨
    k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases hc with rfl | rfl <;>
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kernel_rfl

theorem start_cs (o : Start.S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) :
    ∀ k < 17, (Start.run o k (s0 c reg seg mem)).map Start.S.cs =
    some (if k < 8 then ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩ else Start.flatCode) := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨
    k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases hc with rfl | rfl <;>
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kernel_rfl

/-- The start's instructions are in the ROM, below `fw_reset32`. -/
theorem start_in (o : Start.S → UInt32) {s : Start.S} (h : Start.Reset s) {k : Nat} (hk : k < 17) {s' : Start.S}
    (r : Start.run o k s = some s') : s'.eip < reset32At ∧ romBase ≤ s'.cs.base + s'.eip ∧ s'.cs.base + s'.eip < 2 ^ 32 := by
  have h1 := start_ip o h.cr0 s.reg s.seg s.mem k hk
  have h2 := start_cs o h.cr0 s.reg s.seg s.mem k hk
  rw [← reset_eq h, r] at h1 h2
  simp only [Option.map_some, Option.some.injEq] at h1 h2
  rw [h1, h2]
  have key : ∀ k < 17, (startAt.getD k (0, 0)).1 < reset32At ∧
      romBase ≤ (if k < 8 then (⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩ : Start.Seg) else Start.flatCode).base + (startAt.getD k (0, 0)).1 ∧
      (if k < 8 then (⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩ : Start.Seg) else Start.flatCode).base + (startAt.getD k (0, 0)).1 < 2 ^ 32 := by decide
  exact key k hk

/-- With the IDT the CPU has at reset, at 0, nothing can be delivered. -/
theorem gate_reset (v : Nat) : Start.gate ⟨0, 0xFFFF⟩ v = none := by
  unfold Start.gate
  by_cases h : 0xFFFF < 8 * v + 7
  · rw [if_pos h]
  · rw [if_neg h]
    have : Start.romAt (0 + 8 * v) = none := by
      unfold Start.romAt
      rw [if_neg (by unfold Start.resetAt; omega), if_neg (by unfold Start.base; omega)]
    simp only [Start.rom32, this]; rfl

theorem start_code_length : Start.code.length ≤ 0x180 := by decide +kernel

/-- `rom/start.S`'s machine has no step in `fw_reset32`. -/
theorem no_start_step {o : Start.S → UInt32} {s : Start.S} (hc : s.cs = Start.flatCode) (h1 : reset32At ≤ s.eip) (h2 : s.eip < reset32At + 371) :
    Start.step o s = none := by
  have : Start.romFrom (s.cs.base + s.eip) = [] := by
    rw [hc]
    show Start.romFrom (0 + s.eip) = []
    unfold Start.romFrom
    unfold reset32At at h1 h2
    have l := start_code_length
    rw [if_neg (by unfold Start.resetAt; omega), if_pos (by unfold Start.base; omega),
      List.drop_eq_nil_of_le (by unfold Start.base; omega)]; rfl
  unfold Start.step
  rw [this]
  split <;> rfl

/-- Where 16- and 32-bit mode can be, from the reset state `s0` and the control registers at reset. -/
inductive Low (H : Hw) (s0 : Start.S) (c3 c4 : UInt32) (ef : UInt64) : Start.S → UInt32 → UInt32 → UInt64 → Prop where
  /-- in the start -/
  | start {k s} : k < 17 → Start.run H.o k s0 = some s → Low H s0 c3 c4 ef s c3 c4 ef
  /-- in `fw_reset32` -/
  | code {s1 s cr3 cr4 efer} : Start.run H.o 17 s0 = some s1 →
      IRuns32 reset32 reset32At H.cpu gpAt (s1.m32 c3 c4 ef) (.run (s.m32 cr3 cr4 efer)) → Segs s →
      (s.cr0 = s1.cr0 ∨ s.eip = reset32At + 257) → Low H s0 c3 c4 ef s cr3 cr4 efer
  /-- in the #GP handler, for the RDMSR of SEV_STATUS -/
  | serve {s1 x s2 s cr3 cr4 efer k e} : Start.run H.o 17 s0 = some s1 →
      IRuns32 reset32 reset32At H.cpu gpAt (s1.m32 c3 c4 ef) (.run (x.m32 cr3 cr4 efer)) → Start.Prot x → x.cr0 = s1.cr0 →
      x.eip = gpAt → e.err ≠ none → Start.deliver e x = some s2 → k < 7 → Start.run H.o k s2 = some s →
      Low H s0 c3 c4 ef s cr3 cr4 efer
  /-- in the #GP handler, for good -/
  | dead {s cr3 cr4 efer} : Dead s → Low H s0 c3 c4 ef s cr3 cr4 efer

/-- What the far jump into 64-bit code leaves, with `mem0` the memory at reset. -/
structure Jumped (mem0 : Nat → UInt8) (cr3 : UInt32) (a : Asm.A) : Prop where
  rip : a.rip = Asm.codeBase + UInt64.ofNat Handlers.fw_snp_entry
  log : a.log = []
  cr3 : cr3 = 0x1000
  tables : ∃ E, snpMask mem0 = some E ∧ ∀ k, 0x1000 ≤ k → k < 0x9000 → k % 8 = 0 →
    (a.cell (UInt64.ofNat k)).toNat = entry (E.toNat * 4294967296) k
  mem : ∀ x : UInt64, x.toNat < 2 ^ 32 → (x.toNat < 0x1000 ∨ 0x9000 ≤ x.toNat) → byteOf a.cell x = mem0 x.toNat

section
variable {H : Hw} {s0 : Start.S} {c3 c4 : UInt32} {ef : UInt64} (h0 : Start.Reset s0)
include h0

theorem code_reaches {s1 : Start.S} (r : Start.run H.o 17 s0 = some s1) : Start.Prot s1 ∧ s1.reg 4 = 0x9000 ∧
    Reaches32 reset32 reset32At H.cpu (fun m => (m.eip = reset32At + 368 ∧ entryMask H.cpu s0.mem = none) ∨
        ∃ E, entryMask H.cpu s0.mem = some E ∧ m.eip = reset32At + 257 ∧
        decode32 m.eip (reset32.drop (m.eip - reset32At)) = some (.ljmp 0x10 "fw_snp_entry", 7) ∧
        m.reg 6 = E ∧
        (∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → word m.mem a = entry (E.toNat * 4294967296) a) ∧
        (∀ x, x < 0x1000 ∨ 0x9000 ≤ x → m.mem x = s0.mem x) ∧
        m.cr3 = 0x1000 ∧ m.cr4 = c4 ||| 0x20 ∧ m.efer = ef ||| 0x100 ∧
        m.cr0 = s1.cr0 ||| 0x80000000) (s1.m32 c3 c4 ef) := by
  obtain ⟨s', e, p, h4, q⟩ := reset_ok H.o H.cpu h0 c3 c4 ef
  rw [r] at e; cases e
  exact ⟨p, h4, q⟩

theorem code_in {s1 : Start.S} (r : Start.run H.o 17 s0 = some s1) {m : S32}
    (i : IRuns32 reset32 reset32At H.cpu gpAt (s1.m32 c3 c4 ef) (.run m)) : reset32At ≤ m.eip ∧ m.eip < reset32At + 371 :=
  in_code (fun m h => by
    rcases h with ⟨h, -⟩ | ⟨_, -, h, -⟩
    · exact .inl h
    · exact .inr h) i (code_reaches h0 r).2.2 m rfl

/-- **One step in 16- or 32-bit mode**: another such state, off, or the far jump with the tables built. -/
theorem low_step (h7 : H.cpu.status.toUInt32 &&& 7 = 7) {s : Start.S} {cr3 cr4 : UInt32} {efer : UInt64}
    (h : Low H s0 c3 c4 ef s cr3 cr4 efer) {w : W} (st : Step H (.low s cr3 cr4 efer) w) :
    w = .off ∨ (∃ s' cr3' cr4' efer', w = .low s' cr3' cr4' efer' ∧ Low H s0 c3 c4 ef s' cr3' cr4' efer') ∨
    ∃ cr3' a, w = .high cr3' a ∧ Jumped s0.mem cr3' a := by
  have low : ∀ {s' cr3' cr4' efer'}, Low H s0 c3 c4 ef s' cr3' cr4' efer' →
      (W.low s' cr3' cr4' efer' = .off ∨ (∃ s'' cr3'' cr4'' efer'', W.low s' cr3' cr4' efer' = .low s'' cr3'' cr4'' efer'' ∧
        Low H s0 c3 c4 ef s'' cr3'' cr4'' efer'') ∨ ∃ cr3'' a, W.low s' cr3' cr4' efer' = .high cr3'' a ∧ Jumped s0.mem cr3'' a) :=
    fun h => .inr (.inl ⟨_, _, _, _, rfl, h⟩)
  have gpe : gpAt = reset32At + 269 := rfl
  cases h with
  | @start k _ hk hr =>
    have hin := start_in H.o h0 hk hr
    cases st with
    | off => exact .inl rfl
    | start e =>
      have hr' := run_succ' H.o k s0
      rw [hr, Option.bind_some, e] at hr'
      by_cases hk' : k + 1 < 17
      · exact low (.start hk' hr')
      · obtain rfl : k = 16 := by omega
        exact low (.code hr' .refl (segs_of (code_reaches (c3 := c3) (c4 := c4) (ef := ef) h0 hr').1) (.inl rfl))
    | code32 _ h1 _ =>
      obtain ⟨_, _, hb, _⟩ := h1
      have : reset32At ≤ s.eip := hb
      omega
    | far hb => omega
    | event32 e _ hd =>
      by_cases hk' : k < 16
      · obtain ⟨s', e', hi, _⟩ := start_idt H.o h0 hk'
        rw [hr] at e'; cases e'
        unfold Start.deliver at hd
        split at hd
        · rw [hi, gate_reset] at hd; cases hd
        · cases hd
      · obtain rfl : k = 16 := by omega
        obtain ⟨x, e', _, _, _, hx⟩ := start_last H.o h0
        rw [hr] at e'; cases e'
        exact low (.dead (hx e _ _ hd .refl))
  | @code s1 _ _ _ _ hr i sg hcr =>
    obtain ⟨p1, h4, reach⟩ := code_reaches (H := H) (c3 := c3) (c4 := c4) (ef := ef) h0 hr
    have hin : reset32At ≤ s.eip ∧ s.eip < reset32At + 371 := code_in h0 hr i
    have h4' : s.reg 4 = 0x9000 := (sp_kept i _ rfl).trans h4
    have at_end : s.eip = reset32At + 257 → _ := fun e =>
      runs32_end (m' := s.m32 cr3 cr4 efer) (Nat.le_refl _) img_self (fun m h => by
        rcases h with ⟨h, -⟩ | ⟨_, -, h, -⟩
        · exact .inl h
        · exact .inr h) (gpe ▸ i) reach rfl e
    cases st with
    | off => exact .inl rfl
    | start e => rw [no_start_step sg.cs hin.1 hin.2] at e; cases e
    | @code32 _ s' _ _ _ m' hn h1 w =>
      refine low (.code hr (irun_trans i rfl (.step hn h1 (by rw [w.m32]; exact .refl))) (sg.next w) ?_)
      have e1 : s'.cr0 = m'.cr0 := congrArg S32.cr0 w.m32
      have e2 : s'.eip = m'.eip := congrArg S32.eip w.m32
      rw [e1, e2]
      rcases step_cr0 h1 with h | h
      · rcases hcr with hcr | hcr
        · exact .inl (h.trans hcr)
        · exact absurd h1 (no_step (Nat.le_refl _) img_self (.inr hcr))
      · exact .inr h
    | event32 e hpg hd =>
      have hcr : s.cr0 = s1.cr0 := by
        rcases hcr with h | h
        · exact h
        · exfalso
          rcases at_end h with ⟨h', -⟩ | ⟨_, -, -, -, -, -, -, -, -, -, hc0⟩
          · have : s.eip = reset32At + 368 := h'; omega
          · have : s.cr0 = s1.cr0 ||| 0x80000000 := hc0
            rw [this] at hpg
            exact or_pg _ hpg
      have p := sg.prot p1 hcr
      have hlt : s.eip < 2 ^ 32 := by unfold reset32At at hin; omega
      by_cases hg : s.eip = gpAt ∧ e.err ≠ none
      · exact low (.serve (k := 0) hr i p hcr hg.1 hg.2 hd (by decide) rfl)
      · refine low (.dead (deliver_dead p hlt ?_ hd))
        by_cases he : s.eip = gpAt
        · exact .inr (Classical.not_not.mp fun hn => hg ⟨he, hn⟩)
        · exact .inl he
    | @far _ _ _ _ sel n len d a hb hd hpg hpae hlme hds hf =>
      have he : s.eip = reset32At + 257 := by
        have := one_far _ (show s.eip - reset32At < 371 by omega)
        rw [show reset32At + (s.eip - reset32At) = s.eip by omega, hd] at this
        have := beq_iff_eq.mp this
        omega
      rcases at_end he with ⟨h', -⟩ | ⟨E, hE, -, hdec, -, hw, hm, hc3, -⟩
      · have : s.eip = reset32At + 368 := h'; omega
      · have hdec : decode32 s.eip (reset32.drop (s.eip - reset32At)) = some (.ljmp 0x10 "fw_snp_entry", 7) := hdec
        rw [hd] at hdec; cases hdec
        rw [entryMask_snp _ _ h7] at hE
        refine .inr (.inr ⟨_, _, rfl, ⟨?_, hf.log, hc3, ⟨E, hE, fun k h1 h2 h3 => ?_⟩, fun x hx h' => ?_⟩⟩)
        · have := hf.rip; rw [snp_entry_at] at this; exact (Option.some.inj this).symm
        · rw [cell_word hf.mem h3 (by omega)]; exact hw k h1 h2 h3
        · rw [hf.mem x hx]; exact hm _ h'
  | @serve s1 x s2 _ _ _ _ k e hr i px hcr he herr hd hk hrun =>
    obtain ⟨p1, h4, reach⟩ := code_reaches (H := H) (c3 := c3) (c4 := c4) (ef := ef) h0 hr
    have h4' : x.reg 4 = 0x9000 := (sp_kept i _ rfl).trans h4
    obtain ⟨sF, hF, hks, pF, eF, rF, fF, cF, gF, mF⟩ := gp_serve H.o px he h4' herr hd
    obtain ⟨y, hy, py, lo, hi⟩ := hks k hk
    rw [hrun] at hy; cases hy
    cases st with
    | off => exact .inl rfl
    | start e' =>
      have hr' := run_succ' H.o k s2
      rw [hrun, Option.bind_some, e'] at hr'
      by_cases hk' : k + 1 < 7
      · exact low (.serve hr i px hcr he herr hd hk' hr')
      · obtain rfl : k = 6 := by omega
        rw [show 6 + 1 = 7 from rfl, hF] at hr'; cases hr'
        have sv : Served x sF := ⟨pF, by rw [rF]; exact h4', mF, fun _ _ _ => by
          unfold Start.S.m32
          rw [eF, rF, fF, cF, rf_bits _ _ _ (by decide), rf_bits _ _ _ (by decide)]⟩
        exact low (.code hr (irun_trans i rfl (served_gp he sv .refl)) (segs_of pF) (.inl (cF.trans hcr)))
    | code32 _ h1 _ =>
      obtain ⟨_, _, hb, _⟩ := h1
      have : reset32At ≤ s.eip := hb
      omega
    | far hb => omega
    | event32 e' _ hd' =>
      refine low (.dead (deliver_dead py (by unfold reset32At at hi; omega) (.inl ?_) hd'))
      rw [gpe]; omega
  | dead hd =>
    have hlt : s.eip < reset32At := by
      rcases hd.at_ with h | h | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
    cases st with
    | off => exact .inl rfl
    | start e =>
      obtain ⟨s', e', d', _⟩ := hd.step (o := H.o)
      rw [e] at e'; cases e'
      exact low (.dead d')
    | code32 _ h1 _ =>
      obtain ⟨_, _, hb, _⟩ := h1
      have : reset32At ≤ s.eip := hb
      omega
    | far hb => omega
    | event32 e _ h1 => exact low (.dead (deliver_dead hd.prot hd.lt.1 (.inl hd.lt.2) h1))

end

/-! ## 64-bit mode, in `rom/handlers.S` -/

/-- Without events there is one run. -/
theorem steps_linear {E : Asm.Env} {a x y : Asm.A} (h : Asm.Steps E a x) (h' : Asm.Steps E a y) : Asm.Steps E x y ∨ Asm.Steps E y x := by
  induction h with
  | refl => exact .inl h'
  | step e h ih =>
    cases h' with
    | refl => exact .inr (.step e h)
    | step e' h' => rw [e] at e'; cases e'; exact ih h'

theorem no_fetch : Asm.fetch Asm.fwEntry = none := by decide +kernel

/-- At `fw_entry` this machine has no step: the program's goes on. -/
theorem stuck {E : Asm.Env} {a a' : Asm.A} (h : a.rip = Asm.fwEntry) (st : Asm.Steps E a a') : a' = a := by
  cases st with
  | refl => rfl
  | step e _ => simp only [Asm.stepA, h, no_fetch] at e; cases e

theorem tables_cbit : ∀ c < 52, 32 ≤ c → (UInt64.ofNat (entry (2 ^ c) 0x1000) >>> 32) &&& 0xFFFFF ≠ 0 := by decide +kernel

/-- Where 64-bit mode can be before the program: on the one way from the far jump, or in the handlers for good. -/
inductive High (E : Asm.Env) (mem0 : Nat → UInt8) (cr3 : UInt32) : Asm.A → Prop where
  | on {a0 a} : Jumped mem0 cr3 a0 → Asm.Steps E a0 a → High E mem0 cr3 a
  | gone {a} : Asm.Gone E a → High E mem0 cr3 a

/-- The program's machine at `fw_entry`, with `mem0` the memory at reset: of the program's memory, only the 32-bit
code's tables and the stack's pages, 0x1000-0x8fff and 0x70000-0x7ffff, may differ from it, so the page at 0x12000 with the
kernel's hashes, for one, is as the launch measured it. -/
structure Entry (mem0 : Nat → UInt8) (c : RX) : Prop where
  rip : c.rip = Asm.fwEntry.toNat
  shared : ∀ x, c.st.shared x = true → Boot.Region Rom.desc 4096 x ∨ Boot.Region Rom.bounce 0x10000 x ∨
    Boot.Region Proofs.Rom.ghcb_page 4096 x
  mem : ∀ x : UInt64, (0x9000 ≤ x.toNat ∧ x.toNat < 0x70000) ∨ (0x80000 ≤ x.toNat ∧ x.toNat < 2 ^ 32) → c.st.mem x = mem0 x.toNat
  -- the page tables' first entry has a C-bit, which is what the handlers look at
  cbit : (rdW c.st.mem 0x1000 >>> 32) &&& 0xFFFFF ≠ 0
  -- the pages the footer lists are validated: the launch's, and nothing before the program does a PVALIDATE
  launched : Rom.Launched c.st

theorem jumped_cbit {mem0 : Nat → UInt8} {cr3 : UInt32} {a : Asm.A} (h : Jumped mem0 cr3 a) :
    (a.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0 := by
  obtain ⟨E, hE, ht⟩ := h.tables
  obtain ⟨c, h1, h2, h3⟩ := snpMask_cbit hE
  have e := ht 0x1000 (by decide) (by decide) (by decide)
  rw [h3] at e
  have : a.cell 0x1000 = UInt64.ofNat (entry (2 ^ c) 0x1000) := by
    rw [← e]; exact (UInt64.ofNat_toNat (x := a.cell 0x1000)).symm
  rw [this]; exact tables_cbit c h2 h1

/-- On the way there is always an instruction of `rom/handlers.S` to run, until `fw_entry`. -/
theorem on_code {E : Asm.Env} {a0 a : Asm.A} (hp : a0.rip = Asm.codeBase + UInt64.ofNat Handlers.fw_snp_entry)
    (st : Asm.Steps E a0 a) : a.rip = Asm.fwEntry ∨ ∃ i k, Asm.fetch a.rip = some (i, k) := by
  obtain ⟨a', st', -, h⟩ := Asm.setup_ok (E := E) hp
  have last : a'.rip = Asm.fwEntry ∨ a'.rip = Asm.hltA := by
    rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact .inl h.rip
    · exact .inr h
  have code : a.rip = Asm.hltA ∨ a.rip = Asm.hltA + 1 → ∃ i k, Asm.fetch a.rip = some (i, k) := fun h => by
    rcases h with h | h <;> rw [h]
    · exact ⟨_, _, Asm.hlt_code.1⟩
    · exact ⟨_, _, Asm.hlt_code.2⟩
  rcases steps_linear st st' with r | r
  · cases r with
    | refl =>
      rcases last with h | h
      · exact .inl h
      · exact .inr (code (.inl h))
    | step e _ =>
      refine .inr ?_
      unfold Asm.stepA at e
      obtain ⟨⟨i, k⟩, e, -⟩ := Option.bind_eq_some_iff.mp e
      exact ⟨i, k, e⟩
  · rcases last with h | h
    · rw [stuck h r]; exact .inl h
    · exact .inr (code (Asm.halt_stays r (.inl h)).1)

/-- What the program starts with: the pages the tables leave without the C-bit are the three it knows are shared, and its
memory is the launch's. -/
theorem entry_of {E : Asm.Env} (ok : E.Ok) {mem0 : Nat → UInt8} {cr3 : UInt32} {cpos : Nat}
    (hc : ∀ M, snpMask mem0 = some M → M.toNat * 4294967296 = 2 ^ cpos) {rmp : UInt64 → Bool} (hl : Rom.AllValid rmp snpPages) {a0 a : Asm.A} (j : Jumped mem0 cr3 a0)
    (st : Asm.Steps E a0 a) (hr : a.rip = Asm.fwEntry) {m : RX} (en : Enter cpos rmp cr3 a m) : Entry mem0 m := by
  obtain ⟨a', st', hm, h⟩ := Asm.setup_ok (E := E) j.rip
  have snp : Asm.Snp E a0 := ⟨jumped_cbit j, ok.snp⟩
  -- the run's end is this state
  have e : a' = a := by
    rcases steps_linear st st' with r | r
    · exact stuck hr r
    · rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact (stuck h.rip r).symm
      · have := (Asm.halt_stays r (.inl h)).1
        rw [hr] at this
        exact absurd this (by decide +kernel)
  subst e
  have pte : a'.cell 0x80A8 = 0x15003 := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rcases h with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd snp h
    · rw [hr] at h; exact absurd h (by decide +kernel)
  have rmpE : m.st.rmp = rmp := en.rmp (by
    have l : a'.log = a0.log ++ Asm.snpLog := by
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
      · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd snp h
      · rw [hr] at h; exact absurd h (by decide +kernel)
    rw [l, j.log]; decide +kernel)
  obtain ⟨M, hM, ht⟩ := j.tables
  have hE := hc M hM
  have h32 : 32 ≤ cpos := by
    obtain ⟨c, h1, -, h3⟩ := snpMask_cbit hM
    rw [hE] at h3
    rw [(Nat.pow_right_inj (by decide : 1 < 2)).mp h3]; exact h1
  rw [hE] at ht
  refine ⟨by rw [en.rip, hr], ?_, fun x hx => ?_, ?_, by unfold Rom.Launched; rw [rmpE]; exact hl⟩
  · let T : Nat → Nat := fun k => if k = 0x80A8 then entry (2 ^ cpos) k else (a'.cell (UInt64.ofNat k)).toNat
    have hT : (fun k => (a'.cell (UInt64.ofNat k)).toNat) = ghcbOpen T := by
      funext k
      unfold ghcbOpen
      by_cases hk : k = 0x80A8
      · subst hk; rw [if_pos rfl]; exact congrArg UInt64.toNat pte
      · rw [if_neg hk]; exact (if_neg hk).symm
    refine hsh_of_mem cpos h32 T (ghcbOpen T) (fun k h1 h2 h3 => ?_) (.inr rfl) m.st fun x hx => ?_
    · show (if k = 0x80A8 then _ else _) = _
      by_cases hk : k = 0x80A8
      · rw [if_pos hk]
      · have hs : Asm.setupOff (UInt64.ofNat k) = false := by
          cases hs : Asm.setupOff (UInt64.ofNat k) with
          | false => rfl
          | true =>
            have := Asm.setupOff_nat hs
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
            omega
        rw [if_neg hk, hm _ hs]; exact ht k h1 h2 h3
    · have := en.shared x hx
      rw [hT, j.cr3] at this; exact this
  · have hl : x.toNat < 2 ^ 32 := by omega
    rw [en.mem x hl, ← j.mem x hl (by omega)]
    have hs : Asm.setupOff (x - x % 8) = false := by
      have e8 : (x % 8).toNat = x.toNat % 8 := UInt64.toNat_mod _ _
      have e : (x - x % 8).toNat = x.toNat - x.toNat % 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e8]; omega), e8]
      cases hs : Asm.setupOff (x - x % 8) with
      | false => rfl
      | true =>
        have := Asm.setupOff_nat hs
        rw [e] at this
        omega
    unfold byteOf; rw [hm _ hs]
  · rw [show (0x1000 : UInt64) = UInt64.ofNat 0x1000 from rfl,
      rdW_cell (cell := a'.cell) (by decide) (by decide) fun x _ h => en.mem x (by omega)]
    show (a'.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0
    rw [hm 0x1000 (by decide)]; exact jumped_cbit j

/-- **One step in 64-bit mode before the program.** -/
theorem high_step {H : Hw} (ok : H.E.Ok) {mem0 : Nat → UInt8} (hc : ∀ M, snpMask mem0 = some M → M.toNat * 4294967296 = 2 ^ H.cpos)
    (hv : Rom.AllValid H.rmp snpPages) {cr3 : UInt32} {a : Asm.A} (h : High H.E mem0 cr3 a) {w : W} (st : Step H (.high cr3 a) w) :
    w = .off ∨ (∃ a', w = .high cr3 a' ∧ High H.E mem0 cr3 a') ∨ ∃ m, w = .prog m ∧ Entry mem0 m := by
  cases h with
  | @on a0 _ j r =>
    cases st with
    | off => exact .inl rfl
    | asm e => exact .inr (.inl ⟨_, rfl, .on j (r.trans (.step e (.refl _)))⟩)
    | event64 v err hv' hl hne hd =>
      rcases Asm.setup_mid j.rip j.log r with ⟨h1, h2⟩ | ⟨a1, h1, r1⟩
      · obtain ⟨o, ho, hr⟩ := h2 hl
        obtain ⟨a1, e, -, g⟩ := Asm.setup_event ok (by rw [h1]; exact jumped_cbit j) ho hr hv' err
        rw [hd] at e; cases e
        exact .inr (.inl ⟨_, rfl, .gone g⟩)
      · rw [stuck h1 r1] at hne; exact absurd h1 hne
    | enter hr en => exact .inr (.inr ⟨_, rfl, entry_of ok hc hv j r hr en⟩)
  | gone g =>
    cases st with
    | off => exact .inl rfl
    | asm e => exact .inr (.inl ⟨_, rfl, .gone (gone_next g (.step (.refl _) e))⟩)
    | event64 v err hv _ _ hd => exact .inr (.inl ⟨_, rfl, .gone (gone_next g (.event v err hv (.refl _) hd))⟩)
    | enter hr _ =>
      obtain ⟨-, ⟨i, k, hf⟩, -⟩ := g a (.refl _)
      rw [hr, no_fetch] at hf; cases hf

/-! ## The program, and all of it -/

/-- On a run from `w0`, the CPU entered the program at `c0`: the join at `fw_entry`.  So what `InRom` and `InKernel` say
of the run since `c0` is of this run's own entry, not of some state chosen to suit. -/
def EnteredAt (H : Hw) (w0 : W) (c0 : RX) : Prop :=
  ∃ cr3 a, Run H w0 (.high cr3 a) ∧ a.rip = Asm.fwEntry ∧ Enter H.cpos H.rmp cr3 a c0

/-- The program is at `c`, in the ROM, on a run from its entry that has handed nothing over; and the stack's words are
private memory, so what a pop or a `ret` reads is what was pushed (`Priv`). -/
def InProg (H : Hw) (w0 : W) (mem0 : Nat → UInt8) (c : RX) : Prop :=
  romBase ≤ c.rip ∧ c.rip < romBase + prog.length ∧
    (∀ a, InStk a → Priv c.st a) ∧ ∃ c0, EnteredAt H w0 c0 ∧ RRuns c0 c ∧ Entry mem0 c0 ∧ Within c0.st c.st

/-- The CPU is in the ROM, or stopped, and has handed nothing over. -/
def InRom (H : Hw) (w0 : W) (mem0 : Nat → UInt8) : W → Prop
  | .low s _ _ _ => romBase ≤ s.cs.base + s.eip ∧ s.cs.base + s.eip < 2 ^ 32
  | .high _ a => a.rip = Asm.fwEntry ∨ ∃ i k, Asm.fetch a.rip = some (i, k)
  | .prog c => InProg H w0 mem0 c
  -- in the handlers after an event in the program: nothing but the handlers' stack page has changed since; and the CPU
  -- is at one of their instructions, or back in the program with its port instruction done
  | .vc c a0 a => InProg H w0 mem0 c ∧ View c a0 ∧ Asm.Same a0 a ∧
      ((∃ i k, Asm.fetch a.rip = some (i, k)) ∨ RStep prog romBase c (back romBase prog c a))
  -- in a primitive the program calls: nothing but the stack below RSP and the handlers' page has changed since; and the CPU
  -- is at one of their instructions, or back in the program with the call done
  | .call s c a0 a => InProg H w0 mem0 c ∧ View c a0 ∧ Asm.KeptC a0 a ∧
      ((∃ i k, Asm.fetch a.rip = some (i, k)) ∨ RStep prog romBase c (callBack s c a))
  -- stopped for good: the host may stop the CPU at any moment, after the hand-over too, so this says nothing
  | .off => True

/-- The CPU is at the first instruction of a kernel entered as `Entered` says, of the run since the program's entry `c0`. -/
def InKernel (H : Hw) (w0 : W) (mem0 : Nat → UInt8) (w : W) : Prop :=
  ∃ c0 c, w = .prog c ∧ EnteredAt H w0 c0 ∧ RRuns c0 c ∧ Entry mem0 c0 ∧ REntered c0.st c

/-- Where the program is, on a run from its entry: at the first instruction of the kernel, or in the ROM at an instruction; at
a call of a primitive of `rom/handlers.S`, with RSP in the stack and room below it, and with the arguments the two take. -/
theorem prog_at {H : Hw} {w0 : W} {mem0 : Nat → UInt8} {c0 c : RX} (he : EnteredAt H w0 c0) (h : Entry mem0 c0) (i : RRuns c0 c) :
    (REntered c0.st c ∧ c.rip < romBase) ∨
    ((∃ mi len, decode c.rip (prog.drop (c.rip - romBase)) = some (mi, len)) ∧
      (∀ s len, decode c.rip (prog.drop (c.rip - romBase)) = some (.callSym s, len) →
        Room 1 (c.reg 4) ∧ (s = "fw_prim_vmgexit_msr" ∨ s = "fw_prim_pvalidate" ∧ c.reg 6 = 0 ∧ c.reg 2 = 1)) ∧
      InProg H w0 mem0 c) := by
  have hb : romBase + (image RomCode.romCode).length < 2 ^ 64 := by
    have := prog_fits
    unfold prog at this; omega
  have h0 : At c0.mx := ⟨h.rip.trans entry_at.symm, h.shared⟩
  have hpriv := fun a ha => stack_private h0 i (a := a) ha
  obtain ⟨p, ip, hsim⟩ := one_memory h0 i
  rcases rom_entry_events romBase hb c0.mx h.shared (h.rip.trans entry_at.symm) ip with ⟨p', hp, -, i'⟩ | ⟨hw, hin⟩
  · -- from the kernel's entry there is no step in the ROM
    have hout := entered_out hp
    have e : p' = p := by
      cases i' with
      | refl => rfl
      | step h1 _ => exact absurd h1.inside.1 (Nat.not_le.mpr hout)
      | port hb' _ _ _ => exact absurd hb' (Nat.not_le.mpr hout)
    subst e
    refine .inl ⟨entered_sim hsim hp, ?_⟩
    obtain ⟨M, rfl, -⟩ := hsim; exact hout
  · obtain ⟨⟨h1, h2⟩, hd, h3⟩ := hin p rfl
    have h2 : p.rip < romBase + prog.length := by unfold prog; exact h2
    obtain ⟨M, rfl, -⟩ := hsim
    exact .inr ⟨hd, h3, h1, h2, hpriv, c0, he, i, h, hw⟩

/-- The page tables' first entry still has its C-bit, in the handlers' machine's terms. -/
theorem view_cbit {mem0 : Nat → UInt8} {c0 c : RX} (h : Entry mem0 c0) (i : RRuns c0 c) {a0 : Asm.A} (V : View c a0) :
    (a0.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0 := by
  have e : rdW c0.st.mem (UInt64.ofNat 0x1000) = a0.cell (UInt64.ofNat 0x1000) := rdW_cell (by decide) (by decide) fun x h1 h2 => by
    rw [V.mem x (by omega), RomKept.prog_tab ⟨h.rip.trans entry_at.symm, h.shared⟩ i (.inl ⟨h1, by omega⟩)]
  have := h.cbit
  rw [show (0x1000 : UInt64) = UInt64.ofNat 0x1000 from rfl, e] at this
  exact this

/-- **From the reset vector to the kernel.**  A CPU under SEV-SNP (SEV_STATUS[2:0] = 7) out of reset (`Reset`), with any
registers and memory, the launch's CPUID page giving the C-bit's place (`hc`) and the launch having
validated the pages the footer lists (`hl`), the ROM holding Lean's bytes (`ok`, `hrom`): whatever the host
answers, and whatever events it injects at whatever moments, at every moment after the CPU is at the first instruction of a
kernel that the launch's hashes verify, with everything `Entered` says; or it is in the ROM, or stopped,
and has handed nothing over.  And the ROM's pages in memory are as they were at reset (`RomKept`): nothing has written them. -/
theorem whole {H : Hw} (ok : H.E.Ok) (hrom : Asm.RomIs H.E prog romBase) (h7 : H.cpu.status.toUInt32 &&& 7 = 7) {s : Start.S} (h0 : Start.Reset s)
    (hc : ∀ M, snpMask s.mem = some M → M.toNat * 4294967296 = 2 ^ H.cpos) (hl : Rom.AllValid H.rmp snpPages) (cr3 cr4 : UInt32) (efer : UInt64) {w : W}
    (r : Run H (.low s cr3 cr4 efer) w) :
    (InKernel H (.low s cr3 cr4 efer) s.mem w ∨ InRom H (.low s cr3 cr4 efer) s.mem w) ∧ RomKept.RomKept s.mem w := by
  -- where the CPU can be
  have key : w = .off ∨ (∃ s' c3 c4 ef, w = .low s' c3 c4 ef ∧ Low H s cr3 cr4 efer s' c3 c4 ef) ∨
      (∃ c3 a, w = .high c3 a ∧ High H.E s.mem c3 a) ∨
      (∃ c0 c, w = .prog c ∧ EnteredAt H (.low s cr3 cr4 efer) c0 ∧ Entry s.mem c0 ∧ RRuns c0 c) ∨
      (∃ c0 c a0 a, w = .vc c a0 a ∧ EnteredAt H (.low s cr3 cr4 efer) c0 ∧ Entry s.mem c0 ∧ RRuns c0 c ∧
        InProg H (.low s cr3 cr4 efer) s.mem c ∧ View c a0 ∧ VcInv H.E c a0 a) ∨
      ∃ n c0 c a0 a, w = .call n c a0 a ∧ EnteredAt H (.low s cr3 cr4 efer) c0 ∧ Entry s.mem c0 ∧ RRuns c0 c ∧
        InProg H (.low s cr3 cr4 efer) s.mem c ∧ Room 1 (c.reg 4) ∧ View c a0 ∧ CallInv H.E n c a0 a := by
    induction r with
    | refl => exact .inr (.inl ⟨_, _, _, _, rfl, .start (k := 0) (by decide) rfl⟩)
    | step r' st ih =>
      rcases ih with rfl | ⟨s', c3, c4, ef, rfl, h⟩ | ⟨c3, a, rfl, h⟩ | ⟨m0, m, rfl, he, h, i⟩ |
        ⟨m0, m, a0, a, rfl, he, h, i, hin, V, I⟩ | ⟨n, m0, m, a0, a, rfl, he, h, i, hin, rm, V, I⟩
      · cases st; exact .inl rfl
      · rcases low_step h0 h7 h st with rfl | ⟨_, _, _, _, rfl, h⟩ | ⟨_, _, rfl, h⟩
        · exact .inl rfl
        · exact .inr (.inl ⟨_, _, _, _, rfl, h⟩)
        · exact .inr (.inr (.inl ⟨_, _, rfl, .on h (.refl _)⟩))
      · rcases high_step ok hc hl h st with rfl | ⟨_, rfl, h⟩ | ⟨m, rfl, h⟩
        · exact .inl rfl
        · exact .inr (.inr (.inl ⟨_, _, rfl, h⟩))
        · cases st with
          | enter hr en => exact .inr (.inr (.inr (.inl ⟨m, m, rfl, ⟨_, _, r', hr, en⟩, h, .refl⟩)))
      · cases st with
        | off => exact .inl rfl
        | prog _ e => exact .inr (.inr (.inr (.inl ⟨m0, _, rfl, he, h, .step i e⟩)))
        | @pevent _ a0 a1 v err hv h1 h2 V hd =>
          rcases prog_at he h i with ⟨-, h3⟩ | ⟨hdec, -, hin⟩
          · omega
          · exact .inr (.inr (.inr (.inr (.inl ⟨m0, m, a0, a1, rfl, he, h, i, hin, V,
              VcInv.start ok hrom V (view_cbit h i V) h1 h2 hdec hv hd⟩))))
        | @pcall _ a0 a1 n _ _ h1 hd V hl hx =>
          rcases prog_at he h i with ⟨-, h3⟩ | ⟨-, hc, hin⟩
          · omega
          · exact .inr (.inr (.inr (.inr (.inr ⟨n, m0, m, a0, a1, rfl, he, h, i, hin, (hc _ _ hd).1, V,
              CallInv.start ok V (view_cbit h i V) h1 hin.2.1 hd (hc _ _ hd) hl hx⟩))))
      · cases st with
        | off => exact .inl rfl
        | vcAsm e => exact .inr (.inr (.inr (.inr (.inl ⟨m0, m, a0, _, rfl, he, h, i, hin, V, I.asm (fun _ _ => Asm.Same.trans) e⟩))))
        | vcEvent v err hv hf hd =>
          exact .inr (.inr (.inr (.inr (.inl ⟨m0, m, a0, _, rfl, he, h, i, hin, V, I.event (vcE_ok ok m a0) (fun _ _ => Asm.Same.trans)
            (fun x hx => by rw [hx 0x1000 (by decide)]; exact view_cbit h i V) hf hv hd⟩))))
        | resume hf => exact .inr (.inr (.inr (.inl ⟨m0, _, rfl, he, h, .step i (I.out hf)⟩)))
      · cases st with
        | off => exact .inl rfl
        | callAsm e => exact .inr (.inr (.inr (.inr (.inr ⟨n, m0, m, a0, _, rfl, he, h, i, hin, rm, V, I.asm (fun _ _ => keptC_same) e⟩))))
        | callEvent v err hv hf hd =>
          exact .inr (.inr (.inr (.inr (.inr ⟨n, m0, m, a0, _, rfl, he, h, i, hin, rm, V, I.event (callE_ok ok n m a0) (fun _ _ => keptC_same)
            (fun x hx => by rw [keptC_pml4 hx]; exact view_cbit h i V) hf hv hd⟩))))
        | ret hf => exact .inr (.inr (.inr (.inl ⟨m0, _, rfl, he, h, .step i (I.out hf)⟩)))
  -- the ROM's bytes
  have rom_mem : ∀ {m0 m : RX}, Entry s.mem m0 → RRuns m0 m → ∀ x : UInt64, RomKept.RomB x → m.st.mem x = s.mem x.toNat :=
    fun h i x hx => by
      rw [RomKept.prog_rom ⟨h.rip.trans entry_at.symm, h.shared⟩ i hx]
      exact h.mem x (.inr ⟨by omega, hx.2⟩)
  have kept : RomKept.RomKept s.mem w := by
    rcases key with rfl | ⟨s', c3, c4, ef, rfl, -⟩ | ⟨c3, a, rfl, -⟩ | ⟨m0, m, rfl, -, h, i⟩ | ⟨m0, m, a0, a, rfl, -, h, i, -, V, I⟩ |
      ⟨n, m0, m, a0, a, rfl, -, h, i, -, rm, V, I⟩
    · trivial
    · exact RomKept.kept_before r (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact RomKept.kept_before r (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact rom_mem h i
    · intro x hx
      rw [same_byte I.kept (by unfold HandlerByte; omega), V.mem x hx.2]; exact rom_mem h i x hx
    · intro x hx
      obtain ⟨r1, r2, r3⟩ := rm
      rw [keptC_byte I.kept (by rw [V.reg 4 (by decide)]; omega) (by omega) (.inl (by rw [V.reg 4 (by decide)]; omega)), V.mem x hx.2]
      exact rom_mem h i x hx
  refine ⟨?_, kept⟩
  rcases key with rfl | ⟨s', c3, c4, ef, rfl, h⟩ | ⟨c3, a, rfl, h⟩ | ⟨m0, m, rfl, he, h, i⟩ | ⟨m0, m, a0, a, rfl, -, -, -, hin, V, I⟩ |
    ⟨n, m0, m, a0, a, rfl, -, -, -, hin, -, V, I⟩
  · exact .inr trivial
  · refine .inr ?_
    show romBase ≤ _ ∧ _
    have low : s'.cs = Start.flatCode → 0xFFFFF000 ≤ s'.eip → s'.eip < reset32At + 371 →
        romBase ≤ s'.cs.base + s'.eip ∧ s'.cs.base + s'.eip < 2 ^ 32 := fun hcs h1 h2 => by
      rw [hcs, show Start.flatCode.base = 0 from rfl]; unfold romBase; unfold reset32At at h2; omega
    cases h with
    | start hk hr => exact (start_in H.o h0 hk hr).2
    | code hr i sg _ =>
      have hin : reset32At ≤ s'.eip ∧ s'.eip < reset32At + 371 := code_in h0 hr i
      exact low sg.cs (by unfold reset32At at hin; omega) hin.2
    | serve hr i px hcr he herr hd hk hrun =>
      have h4' := (sp_kept i _ rfl).trans (code_reaches (c3 := cr3) (c4 := cr4) (ef := efer) h0 hr).2.1
      obtain ⟨-, -, hks, -⟩ := gp_serve H.o px he h4' herr hd
      obtain ⟨y, hy, py, lo, hi⟩ := hks _ hk
      rw [hrun] at hy; cases hy
      exact low py.cs lo (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    | dead d =>
      have hd : 0xFFFFF03A ≤ s'.eip ∧ s'.eip ≤ 0xFFFFF051 := by
        rcases d.at_ with h | h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      exact low d.prot.cs (by omega) (by unfold reset32At; omega)
  · refine .inr ?_
    cases h with
    | on j st => exact on_code j.rip st
    | gone g => exact .inr (g a (.refl _)).2.1
  · rcases prog_at he h i with ⟨hk, -⟩ | ⟨-, -, hin⟩
    · exact .inl ⟨m0, m, rfl, he, i, h, hk⟩
    · exact .inr hin
  · exact .inr ⟨hin, V, I.kept, I.code⟩
  · exact .inr ⟨hin, V, I.kept, I.code⟩

/-- **In the kernel, every page it may take as validated is.**  The RAM its zero page lists is validated, all of it; and
every byte the firmware loaded or stored was private and validated when it did, but for the DMA descriptor and the bounce
buffer. (`REntered` says it if the launch validated the footer's pages; `Entry.launched` is that it did.) -/
theorem kernel_valid {H : Hw} {w0 w : W} {mem0 : Nat → UInt8} (h : InKernel H w0 mem0 w) :
    ∃ c0 c, w = .prog c ∧ RRuns c0 c ∧
      (∃ ibuf isz cbuf ram sd, ZeroPage.ZeroPageOK (ZeroPage.pg c.st Gen.Rom.zp) (fun j => c.st.mem (Gen.Rom.kbuf + UInt64.ofNat j)) ibuf isz cbuf ram sd ∧
        Rom.RamValidated c.st ram) ∧
      ∃ l, c.st.seen = c0.st.seen ++ l ∧ ∀ a ∈ l, Boot.Region Rom.bounce 0x10000 a.addr ∨ Boot.Region Rom.desc 16 a.addr ∨
        (c0.st.shared a.addr = false ∧ a.valid = true) := by
  obtain ⟨c0, c, hw, -, i, hE, _, -, ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, sd, -, ram, hz, hv⟩, -, l, hl, ha⟩ := h
  refine ⟨c0, c, hw, i, ⟨_, _, _, ram, sd, hz, hv hE.launched⟩, l, hl, fun a h => ?_⟩
  rcases (ha a h).2.2.2.2.2.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, h2 hE.launched⟩)

/-! ## The joins do happen -/

/-- Flags with ZF and CF as they are to be. -/
theorem with_flags (e : UInt32) (z c : Bool) : ∃ f : UInt32, (f &&& 0x40 != 0) = z ∧ (f &&& 1 != 0) = c ∧ f &&& 0x24600 = e &&& 0x24600 := by
  refine ⟨(e &&& 0x24600) ||| (if z then 0x40 else 0) ||| (if c then 1 else 0), ?_, ?_, ?_⟩
  all_goals
    cases z <;> cases c <;>
    simp only [and_or, UInt32.and_assoc, if_true, Bool.false_eq_true, if_false, UInt32.reduceAnd, UInt32.and_zero, UInt32.or_zero, UInt32.zero_or] <;> rfl

/-- Every instruction of `fw_reset32` there is in `M32.lean`, but CPUID, is a step here. -/
theorem code32_fires {H : Hw} {s : Start.S} {cr3 cr4 : UInt32} {efer : UInt64} {m' : S32}
    (hn : ¬ AtCpuid reset32 reset32At (s.m32 cr3 cr4 efer)) (h : Step32 reset32 reset32At H.cpu (s.m32 cr3 cr4 efer) m') :
    ∃ s', Step H (.low s cr3 cr4 efer) (.low s' m'.cr3 m'.cr4 m'.efer) ∧ s'.m32 m'.cr3 m'.cr4 m'.efer = m' := by
  obtain ⟨f, h1, h2, h3⟩ := with_flags s.eflags m'.zf m'.cf
  have e : ({ s with eip := m'.eip, reg := m'.reg, eflags := f, cr0 := m'.cr0, mem := m'.mem } : Start.S).m32 m'.cr3 m'.cr4 m'.efer = m' := by
    unfold Start.S.m32; simp only [h1, h2]
  exact ⟨_, .code32 hn h ⟨e, rfl, rfl, rfl, rfl, h3⟩, e⟩

/-- A memory of cells with given bytes. -/
theorem cells_of (m : Nat → UInt8) : ∃ cell : UInt64 → UInt64, ∀ x : UInt64, byteOf cell x = m x.toNat := by
  refine ⟨fun a => UInt64.ofNat (word m a.toNat), fun x => ?_⟩
  have hl := x.toNat_lt
  apply UInt8.toNat_inj.mp
  rw [byteOf_nat _ (x.toNat / 8 * 8) (x.toNat % 8) (by omega) (by omega) (by omega)]
  have hw : word m (x.toNat / 8 * 8) < 2 ^ 64 := by
    unfold word
    have h := fun k => (m (x.toNat / 8 * 8 + k)).toNat_lt
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp only [Nat.add_zero] at h0
    omega
  rw [UInt64.toNat_ofNat', show (UInt64.ofNat (x.toNat / 8 * 8)).toNat = x.toNat / 8 * 8 by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)], Nat.mod_eq_of_lt hw]
  have hx : x.toNat = x.toNat / 8 * 8 + x.toNat % 8 := by omega
  have hj : x.toNat % 8 < 8 := by omega
  rw [congrArg m hx]
  generalize x.toNat / 8 * 8 = a
  generalize x.toNat % 8 = j at hj
  have h := fun k => (m (a + k)).toNat_lt
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp only [Nat.add_zero] at h0
  unfold word
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow] <;> omega

/-- `fw_reset32`'s end (`reset_ok`) makes the far jump. -/
theorem far_fires {H : Hw} {s : Start.S} {cr3 cr4 : UInt32} {efer : UInt64} (sg : Segs s) (he : s.eip = reset32At + 257)
    (h0 : s.cr0 &&& 0x80000000 ≠ 0) (h4 : cr4 &&& 0x20 ≠ 0) (hl : efer &&& 0x100 ≠ 0) :
    ∃ a, Step H (.low s cr3 cr4 efer) (.high cr3 a) := by
  obtain ⟨cell, hcell⟩ := cells_of s.mem
  have d : decode32 s.eip (reset32.drop (s.eip - reset32At)) = some (.ljmp 0x10 "fw_snp_entry", 7) := by
    rw [he]; decide +kernel
  refine ⟨⟨Asm.codeBase + UInt64.ofNat Handlers.fw_snp_entry, fun r => (s.reg r).toUInt64, false, false, cell, [], 0⟩,
    .far (by omega) d h0 h4 hl (by rw [sg.gdtr]; exact desc64) ⟨snp_entry_at, fun r _ => ?_, fun x _ => hcell x, rfl⟩⟩
  apply UInt64.toNat_inj.mp
  have := (s.reg r).toNat_lt
  show ((s.reg r).toUInt64 &&& 0xFFFFFFFF).toNat = _
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_toUInt64]
  omega

open Classical in
/-- At `fw_entry` the program starts. -/
theorem enter_fires {H : Hw} {cr3 : UInt32} {a : Asm.A} (h : a.rip = Asm.fwEntry) : ∃ m, Step H (.high cr3 a) (.prog m) := by
  refine ⟨⟨a.rip.toNat, a.reg, a.zf, a.cf, { host := fun _ => 0, nexit := 0, rmp := H.rmp, trace := [], mem := byteOf a.cell, shared := fun x => decide (x.toNat < 2 ^ 32 ∧
    ∃ pa, walk H.cpos (fun k => (a.cell (UInt64.ofNat k)).toNat) cr3.toNat x.toNat = some (pa, false)) }⟩, .enter h
    ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, fun x hx => of_decide_eq_true hx, fun _ => rfl⟩⟩

end Snpfw.Proofs.Whole
