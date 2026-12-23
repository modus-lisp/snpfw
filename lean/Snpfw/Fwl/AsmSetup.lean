import Snpfw.Fwl.AsmSym

/-!
# The 64-bit set-up, run symbolically

`rom/handlers.S`'s `fw_snp_entry` (RSP, the call of `fw_setup`, the jump to `fw_entry`), from its second
instruction to that jump's target or to the `hlt` where the guest has ended.  `setupCheck` says what each end looks like; `Proofs/Setup.lean` has it checked by the kernel
and says it of the machine.
-/

namespace Snpfw.Fwl.Asm
open Snpfw.Gen

/-- The private memory it writes: 256 bytes at IST_PAGE, the GHCB page's table entry, the stack. -/
def setupOff (x : UInt64) : Bool :=
  x % 8 == 0 && ((0x70000 ≤ x && x < 0x70100) || x == 0x80A8 || (0x7FF80 ≤ x && x ≤ 0x7FFF8))

/-- The `hlt` at the end of `snp_terminate`. -/
def hltA : UInt64 := codeBase + UInt64.ofNat (Handlers.snp_terminate + 0x15)

/-- The compiled program's entry, `fw_entry` (`entry_at`, `Proofs/Whole.lean`). -/
def fwEntry : UInt64 := 0xFFFF514E

/-- The instruction after `fw_snp_entry`'s first, which sets RSP. -/
def setupAfter : UInt64 := codeBase + UInt64.ofNat (Handlers.fw_snp_entry + 5)

def setupCtx : Ctx := { okOff := setupOff, stops := [hltA, fwEntry], base0 := true }

/-- The table entry before. -/
def vPte : T := .v 26

def setupStart : S :=
  { rip := .c setupAfter, reg := regs0.set 4 (.sp 0x80000), zf := zf0, cf := cf0, cells := [(0x80A8, vPte)] }

/-- The GHCB MSR protocol with the request `r`. -/
def msrReq (r : UInt64) : List Ex := [.wrmsr 0xC0010130 r, .vmgexit]

/-- The page-state change of `page` to shared. -/
def pscReq (page : UInt64) : UInt64 := ((2 : UInt64) <<< 52) ||| page ||| 0x014

/-- An MSR write through the GHCB. -/
def ghcbMsr (msr v : UInt64) : List Ex :=
  [.ghcb 0x151F8 v, .ghcb 0x15308 msr, .ghcb 0x15310 0, .ghcb 0x15390 0x7C, .ghcb 0x15398 1, .ghcb 0x153A0 0,
   .ghcb 0x153F0 0x8000000000000000, .ghcb 0x153F8 0x1C000600000000, .ghcb 0x15FF8 0x20000] ++ msrReq 0x15000

/-- The descriptor tables and the task register. -/
def tablesLog : List Ex :=
  [.lgdt (codeBase + UInt64.ofNat Handlers.ist_gdt_desc), .ltr 8, .lgdt (codeBase + UInt64.ofNat Handlers.gdt64_desc),
   .lidt (codeBase + UInt64.ofNat Handlers.idt64_desc)]

/-- The pages made shared: the DMA descriptor, the bounce buffer, the GHCB. -/
def sharedPages : List UInt64 := 0x10000 :: ((List.range 16).map fun i => 0x30000 + 0x1000 * UInt64.ofNat i) ++ [0x15000]

/-- **All it does under SEV-SNP.** -/
def snpLog : List Ex :=
  tablesLog ++ msrReq 0x002 ++ (sharedPages.map fun p => msrReq (pscReq p)).flatten ++
  [.invlpg 0x15000, .fill 0x15000 512 0] ++ msrReq 0x15012 ++
  ghcbMsr 0x2FF 0x806 ++ ghcbMsr 0x1B 0xFEE00D00 ++ ghcbMsr 0x830 0xC4500 ++ ghcbMsr 0x830 0xC4600

/-- And without. -/
def plainLog : List Ex := tablesLog ++ [.wrmsr 0x2FF 0x806]

def Ex.t : Ex → TEx
  | .ghcb a v => .ghcb a (.c v)
  | .wrmsr m v => .wrmsr (.c m) (.c v)
  | .vmgexit => .vmgexit
  | .pvalidate p s v => .pvalidate (.c p) (.c s) (.c v)
  | .fill a n v => .fill a n (.c v)
  | .lgdt a => .lgdt (.c a)
  | .lidt a => .lidt (.c a)
  | .ltr r => .ltr (.c r)
  | .invlpg a => .invlpg (.c a)

/-- What is at IST_PAGE after it: LTR's GDT (its entry 1 the TSS descriptor), and the TSS, with the two IST
stacks' tops; zero elsewhere. -/
def istCell (x : UInt64) : UInt64 :=
  if x = 0x70008 then 0x0000890700840067
  else if x = 0x700A8 then istTop 1 else if x = 0x700B0 then istTop 2 else 0

def istCells : List UInt64 := (List.range 32).map fun i => 0x70000 + 8 * UInt64.ofNat i

def setupBack (s : S) : Bool :=
  s.rip = .c fwEntry && s.get 4 = .sp 0x80000 && (istCells.all fun x => find s.cells x = some (.c (istCell x))) &&
  ((s.snp && s.log = snpLog.map Ex.t && find s.cells 0x80A8 = some (.c 0x15003)) ||
   (s.noSnp && s.log = plainLog.map Ex.t && find s.cells 0x80A8 = some vPte))

/-- The host refused something: at the `hlt`, having done no more than a first part of `snpLog` and asked the host
to end the guest. -/
def setupDead (s : S) : Bool :=
  s.rip = .c hltA && s.snp && (s.log.take (s.log.length - 2)).isPrefixOf (snpLog.map Ex.t) &&
  (s.log.drop (s.log.length - 2) = (msrReq 0xF100).map Ex.t || s.log.drop (s.log.length - 2) = (msrReq 0x1F100).map Ex.t)

/-- A condition without its negations. -/
def B.norm : B → Bool → B × Bool
  | .not b, v => b.norm !v
  | b, v => (b, v)

/-- A path no machine takes, negated conditions seen through. -/
def S.neverN (s : S) : Bool :=
  let l := s.conds.map fun p => p.1.norm p.2
  l.any fun p => l.contains (p.1, !p.2)

/-- Every end of the run, of at most `f` instructions, is one of these. -/
def setupCheck (f : Nat) : Bool :=
  match srun setupCtx f setupStart with
  | some r => r.all fun s => s.neverN || setupBack s || setupDead s
  | none => false

/-! ### Every state on the way -/

/-- The instructions from the one after `lidt` to the end of `fw_setup`, those of all it calls and ends in, and
`fw_snp_entry`'s last. -/
def setupAt : List Nat := (Handlers.fw_snp_entry + 10) :: starts 200 Handlers.setup_idt Handlers.exc_msg ++
  starts 200 Handlers.snp_terminate Handlers.vc_handler

def Ex.isLidt : Ex → Bool
  | .lidt _ => true
  | _ => false
/-- A PVALIDATE: the only thing the guest does that changes which pages are validated. -/
def Ex.isPval : Ex → Bool
  | .pvalidate .. => true
  | _ => false

def TEx.isLidt : TEx → Bool
  | .lidt _ => true
  | _ => false

/-- Once the IDT is loaded it is at one of `setupAt`, or at `fw_entry`. -/
def setupMid (s : S) : Bool :=
  !s.log.any TEx.isLidt || s.rip = .c fwEntry || setupAt.any fun o => s.rip = .c (codeBase + UInt64.ofNat o)

end Snpfw.Fwl.Asm
