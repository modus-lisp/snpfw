import Snpfw.Fwl.Start
import Snpfw.Fwl.Inject
import Snpfw.Fwl.OneMem
import Snpfw.Fwl.AsmSetup
import Snpfw.Proofs.EventStep
import Snpfw.Proofs.RomCode
import Snpfw.Proofs.PageTables

/-!
# The whole machine, from the reset vector on, under SEV-SNP

The ROM's parts run on four machines: `Fwl/Start.lean` (16- and 32-bit mode, with `rom/start.S`'s bytes),
`Fwl/M32.lean` (32-bit mode, `fw_reset32`), `Fwl/Asm.lean` (64-bit mode, `rom/handlers.S`) and `Fwl/OneMem.lean` (64-bit mode, the
compiled program, with the stack in the memory).  Here they are one CPU (`W`), each instruction and each event one `Step`:

* in 16- and 32-bit mode the state is `Start.lean`'s with CR3, CR4 and EFER; `fw_reset32`'s instructions are
  done as `M32.lean` says, on the same registers and memory; an event runs `rom/start.S`'s handler, by its bytes;
* the far jump to a 64-bit code segment, paging and long mode on (`Far`): the same memory, the low halves of the same registers;
* in `rom/handlers.S`, an event, once the 64-bit IDT is loaded, runs its handlers, by their bytes;
* at `fw_entry` (`Enter`) the program's machine starts: the same registers, flags and memory; and what it calls
  shared is what the CPU's page walk, over the tables there are, finds no C-bit on; the pages validated are the launch's (`Hw.rmp`);
* an event in the program, the #VC of each of its port instructions (`pevent`), and its calls of the two primitives (`pcall`)
  run the bytes of `rom/handlers.S`, on the program's registers, flags and memory (`View`), with any further events, until the
  CPU is out of them; then the program goes on from what they left (`back`, `callBack`).

At any moment the CPU may also stop for good (`off`): the host stops running it, or an event comes
that cannot be delivered.

ASSUMED, besides what each machine's file says: an event while long mode is on and the IDT is still the 32-bit one shuts the guest down (its entries
are no 64-bit gates: `gates64`); and PVALIDATE's answer (`callE`).

That the parts are in the ROM where these machines run them, with each other's addresses, is proved of the file: `Proofs/RomFile.lean`;
and that no step writes the ROM's pages, so they stay as at reset: `Proofs/RomKept.lean`.
-/

namespace Snpfw.Fwl.Whole
open Snpfw Snpfw.Fwl Snpfw.Gen Snpfw.Proofs Snpfw.Proofs.PageTables

/-- What is around the CPU, all of it arbitrary but for the hypotheses of `Proofs/Whole.lean`. -/
structure Hw where
  /-- what CPUID and RDMSR answer -/
  cpu : Cpu
  /-- flags the manual leaves undefined -/
  o : Start.S → UInt32
  /-- in 64-bit mode: the host's answers, the ROM's bytes, SEV_STATUS -/
  E : Asm.Env
  /-- the bit of a page table entry that is the C-bit -/
  cpos : Nat
  /-- which pages are validated at reset: the RMP the launch leaves -/
  rmp : UInt64 → Bool

/-- The ROM is mapped at 4 GB - 64 KB. -/
def romBase : Nat := 0xFFFF0000

/-- The compiled program's bytes. -/
def prog : List Piece := image RomCode.romCode

inductive W where
  /-- 16- and 32-bit mode -/
  | low (s : Start.S) (cr3 cr4 : UInt32) (efer : UInt64)
  /-- 64-bit mode, in `rom/handlers.S` -/
  | high (cr3 : UInt32) (a : Asm.A)
  /-- 64-bit mode, in the compiled program, or in what it has jumped to -/
  | prog (c : RX)
  /-- 64-bit mode, in `rom/handlers.S` after an event in the program at `c`, `a0` the CPU then -/
  | vc (c : RX) (a0 a : Asm.A)
  /-- 64-bit mode, in the primitive `s` of `rom/handlers.S`, which the program calls at `c`, `a0` the CPU then -/
  | call (s : String) (c : RX) (a0 a : Asm.A)
  | off

/-- `s'` is `s` after an instruction of `fw_reset32` that leaves `m'` in `M32.lean`'s terms: the segments and
descriptor tables are the same, and of the flags only the arithmetic ones may differ. -/
structure With32 (s : Start.S) (m' : S32) (s' : Start.S) : Prop where
  m32 : s'.m32 m'.cr3 m'.cr4 m'.efer = m'
  cs : s'.cs = s.cs
  seg : s'.seg = s.seg
  gdtr : s'.gdtr = s.gdtr
  idtr : s'.idtr = s.idtr
  fl : s'.eflags &&& 0x24600 = s.eflags &&& 0x24600

/-- The byte at `x` of a memory of 64-bit cells. -/
def byteOf (cell : UInt64 → UInt64) (x : UInt64) : UInt8 := (cell (x - x % 8) >>> (8 * (x % 8))).toUInt8

/-- The address of a label of `rom/handlers.S` (in the file: `Proofs/RomFile.lean`). -/
def labelAt (n : String) : Option UInt64 := (Handlers.labels.lookup n).map fun o => Asm.codeBase + UInt64.ofNat o

/-- After the far jump to the label `n`. -/
structure Far (n : String) (s : Start.S) (a : Asm.A) : Prop where
  rip : labelAt n = some a.rip
  reg : ∀ r < 8, a.reg r &&& 0xFFFFFFFF = (s.reg r).toUInt64
  mem : ∀ x : UInt64, x.toNat < 2 ^ 32 → byteOf a.cell x = s.mem x.toNat
  log : a.log = []

/-- The program's machine in the state the CPU has at `fw_entry`. -/
structure Enter (cpos : Nat) (rmp : UInt64 → Bool) (cr3 : UInt32) (a : Asm.A) (c : RX) : Prop where
  reg : ∀ q, q < 16 → c.reg q = a.reg q
  zf : c.zf = a.zf
  cf : c.cf = a.cf
  rip : c.rip = a.rip.toNat
  mem : ∀ x : UInt64, x.toNat < 2 ^ 32 → c.st.mem x = byteOf a.cell x
  shared : ∀ x : UInt64, c.st.shared x = true →
    x.toNat < 2 ^ 32 ∧ ∃ pa, walk cpos (fun k => (a.cell (UInt64.ofNat k)).toNat) cr3.toNat x.toNat = some (pa, false)
  -- the pages validated are the launch's, if no PVALIDATE has been done (none is: `Entry.launched`, `Proofs/Whole.lean`)
  rmp : a.log.any Asm.Ex.isPval = false → c.st.rmp = rmp

/-- The CPU in the program's state `c`, in the handlers' machine's terms: the same RIP, registers, flags and memory below
4 GB (`n` and `log`, the handlers' machine's bookkeeping, anything). -/
structure View (c : RX) (a : Asm.A) : Prop where
  rip : a.rip = UInt64.ofNat c.rip
  reg : ∀ q, q < 16 → a.reg q = c.reg q
  zf : a.zf = c.zf
  cf : a.cf = c.cf
  mem : ∀ x : UInt64, x.toNat < 2 ^ 32 → byteOf a.cell x = c.st.mem x

/-- The host's answers to the handlers after an event in the program at `c`, with the CPU then `a0`: as the host's, but the
one a port instruction's #VC asks for is the program's next one (`c.st.host c.st.nexit`).  Each answer is the host's to
choose, so for any one run of the CPU the program's stream can be the one that holds that answer: no run is lost. -/
def vcE (E : Asm.Env) (c : RX) (a0 : Asm.A) : Asm.Env :=
  { E with any := fun n => if n = a0.n + 5 then c.st.host c.st.nexit else E.any n }

/-- The memory after the handlers ran for the program at `c`, the CPU now `a`: below 4 GB the handlers' cells. -/
def backMem (c : RX) (a : Asm.A) : UInt64 → UInt8 := fun x => if x.toNat < 2 ^ 32 then byteOf a.cell x else c.st.mem x

/-- The firmware's state when the handlers return: the memory; and, of what only the proofs look at (the trace, the count of
the host's answers), what the port instruction at `c`, if it is one, does. -/
def backSt (romBase : Nat) (img : List Piece) (c : RX) (a : Asm.A) : St :=
  match portAt (img.drop (c.rip - romBase)) with
  | some (.inP w, _) =>
    { c.st with mem := backMem c a, nexit := c.st.nexit + 1, trace := c.st.trace ++ [.ioIn (UInt64.ofNat w) (c.reg 2 &&& 0xFFFF)] }
  | some (.outP w, _) =>
    { c.st with mem := backMem c a,
                trace := c.st.trace ++ [.ioOut (UInt64.ofNat w) (c.reg 2 &&& 0xFFFF) (c.reg 0 &&& portMask w)] }
  | _ => { c.st with mem := backMem c a }

/-- The program's state when the handlers return to it: the CPU's RIP, registers, flags and memory (`backSt`). -/
def back (romBase : Nat) (img : List Piece) (c : RX) (a : Asm.A) : RX :=
  ⟨a.rip.toNat, fun q => if q < 16 then a.reg q else c.reg q, a.zf, a.cf, backSt romBase img c a⟩

/-- The answers to the primitive `s` that the program calls at `c`, with the CPU then `a0`: the host's, but that to the GHCB
MSR request is the program's next one, as in `vcE`; and PVALIDATE's, which are the CPU's: ASSUMED (AMD APM vol. 3) EAX is
FAIL_INPUT (1) for a misaligned page, else 0, and CF says that the page was validated already (`c.st.rmp`). -/
def callE (s : String) (E : Asm.Env) (c : RX) (a0 : Asm.A) : Asm.Env :=
  { E with any := fun n =>
      if s = "fw_prim_vmgexit_msr" then (if n = a0.n then c.st.host c.st.nexit else E.any n)
      else if n = a0.n then (if c.reg 7 &&& 0xFFF = 0 then 0 else 1)
      else if n = a0.n + 1 then (E.any n &&& 0xFFFFFFFFFFFFFFFE) ||| (if c.st.rmp (c.reg 7) then 1 else 0)
      else E.any n }

/-- The firmware's state after the primitive `s`: what only the proofs look at (the trace, the count of the host's answers,
which pages are validated) as `Machine.lean` says of it. -/
def callSt (s : String) (c : RX) : St :=
  match (if s = "fw_prim_vmgexit_msr" then Prim.vmgexitMsr (c.reg 7) c.st else Prim.pvalidate (c.reg 7) (c.reg 6) (c.reg 2) c.st) with
  | .ok _ t => t
  | .error _ t => t

/-- The program's state when the primitive returns to it: the CPU's RIP, registers, flags and memory (`callSt`). -/
def callBack (s : String) (c : RX) (a : Asm.A) : RX :=
  ⟨a.rip.toNat, fun q => if q < 16 then a.reg q else c.reg q, a.zf, a.cf, { callSt s c with mem := backMem c a }⟩

/-- The instruction the program is at is no port instruction, which under SEV-SNP is a #VC, and no call of a primitive of
`rom/handlers.S`: it stays in the program. -/
def Own (c : RX) : Prop :=
  portAt (prog.drop (c.rip - romBase)) = none ∧ ∀ s len, decode c.rip (prog.drop (c.rip - romBase)) ≠ some (.callSym s, len)

inductive Step (H : Hw) : W → W → Prop where
  /-- `rom/start.S` -/
  | start {s s' cr3 cr4 efer} : Start.step H.o s = some s' → Step H (.low s cr3 cr4 efer) (.low s' cr3 cr4 efer)
  /-- `fw_reset32`.  (Not its CPUIDs: under SEV-SNP they are a #VC, which has no gate.) -/
  | code32 {s s' cr3 cr4 efer m'} : ¬ AtCpuid reset32 reset32At (s.m32 cr3 cr4 efer) →
      Step32 reset32 reset32At H.cpu (s.m32 cr3 cr4 efer) m' → With32 s m' s' →
      Step H (.low s cr3 cr4 efer) (.low s' m'.cr3 m'.cr4 m'.efer)
  /-- an event before paging, and with it long mode, is on -/
  | event32 {s s' cr3 cr4 efer} (e : Start.Event) : s.cr0 &&& 0x80000000 = 0 → Start.deliver e s = some s' →
      Step H (.low s cr3 cr4 efer) (.low s' cr3 cr4 efer)
  /-- the far jump, with CR0.PG, CR4.PAE and EFER.LME set, to a 64-bit code segment -/
  | far {s cr3 cr4 efer sel n len d a} : reset32At ≤ s.eip →
      decode32 s.eip (reset32.drop (s.eip - reset32At)) = some (.ljmp sel n, len) →
      s.cr0 &&& 0x80000000 ≠ 0 → cr4 &&& 0x20 ≠ 0 → efer &&& 0x100 ≠ 0 →
      Start.desc s.gdtr sel = some (d, true) → Far n s a → Step H (.low s cr3 cr4 efer) (.high cr3 a)
  /-- `rom/handlers.S` -/
  | asm {cr3 a a'} : Asm.stepA H.E a = some a' → Step H (.high cr3 a) (.high cr3 a')
  /-- an event there, once the 64-bit IDT is loaded; at `fw_entry` the CPU is in the program -/
  | event64 {cr3 a a'} (v : Nat) (err : Option UInt64) : v < 32 → a.log.any Asm.Ex.isLidt = true →
      a.rip ≠ Asm.fwEntry → Asm.deliver H.E a v err = some a' → Step H (.high cr3 a) (.high cr3 a')
  /-- `fw_entry` -/
  | enter {cr3 a c} : a.rip = Asm.fwEntry → Enter H.cpos H.rmp cr3 a c → Step H (.high cr3 a) (.prog c)
  /-- the compiled program, but for its port instructions and its calls of the two primitives -/
  | prog {c c'} : Own c → RStep prog romBase c c' → Step H (.prog c) (.prog c')
  /-- an event in the program, the CPU's own #VC at a port instruction too: the handlers' machine takes it.  (In what the
  program has jumped to, events are that code's.) -/
  | pevent {c a0 a1} (v : Nat) (err : Option UInt64) : v < 32 → romBase ≤ c.rip → c.rip < romBase + prog.length → View c a0 → Asm.deliver (vcE H.E c a0) a0 v err = some a1 →
      Step H (.prog c) (.vc c a0 a1)
  /-- the handlers, for the program -/
  | vcAsm {c a0 a a'} : Asm.stepA (vcE H.E c a0) a = some a' → Step H (.vc c a0 a) (.vc c a0 a')
  /-- an event there -/
  | vcEvent {c a0 a a'} (v : Nat) (err : Option UInt64) : v < 32 → (∃ i k, Asm.fetch a.rip = some (i, k)) →
      Asm.deliver (vcE H.E c a0) a v err = some a' → Step H (.vc c a0 a) (.vc c a0 a')
  /-- out of the handlers: the program goes on -/
  | resume {c a0 a} : Asm.fetch a.rip = none → Step H (.vc c a0 a) (.prog (back romBase prog c a))
  /-- the program's `call` of a primitive of `rom/handlers.S`: the handlers' machine does it (that its bytes in the file are a
  `call` to that label: `call_lands`, `Proofs/RomFile.lean`) -/
  | pcall {c a0 a1 s len t} : romBase ≤ c.rip → decode c.rip (prog.drop (c.rip - romBase)) = some (.callSym s, len) → View c a0 →
      labelAt s = some t → Asm.execA (callE s H.E c a0) a0 len (.call t) = some a1 → Step H (.prog c) (.call s c a0 a1)
  /-- the primitive -/
  | callAsm {s c a0 a a'} : Asm.stepA (callE s H.E c a0) a = some a' → Step H (.call s c a0 a) (.call s c a0 a')
  /-- an event there -/
  | callEvent {s c a0 a a'} (v : Nat) (err : Option UInt64) : v < 32 → (∃ i k, Asm.fetch a.rip = some (i, k)) →
      Asm.deliver (callE s H.E c a0) a v err = some a' → Step H (.call s c a0 a) (.call s c a0 a')
  /-- out of it: the program goes on -/
  | ret {s c a0 a} : Asm.fetch a.rip = none → Step H (.call s c a0 a) (.prog (callBack s c a))
  /-- the CPU stops for good -/
  | off {w} : Step H w .off

/-- Any number of steps. -/
inductive Run (H : Hw) : W → W → Prop where
  | refl {w} : Run H w w
  | step {w w1 w'} : Run H w w1 → Step H w1 w' → Run H w w'

theorem Run.trans {H : Hw} {a b c : W} (h : Run H a b) (h' : Run H b c) : Run H a c := by
  induction h' with
  | refl => exact h
  | step _ s ih => exact .step ih s

end Snpfw.Fwl.Whole
