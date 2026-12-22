# A proved FWL compiler

`fwl.lisp` used to turn each FWL unit into two things: the Lean definitions the proofs are
about, and the x86-64 that runs, with nothing but the differential test connecting the two.
This replaced the x86 half with a compiler written in Lean and proved once, for every program:
running the code it emits does what the FWL program's semantics says.  (Done: steps 1-7
below.)

## The pieces

```
src/*.fw --fwl.lisp--> Gen/*.lean       shallow definitions (as now; the proofs use these)
         --fwl.lisp--> Ast/*.lean       the same program as data: Fwl.Proc values
Fwl/Syntax.lean     the AST
Fwl/Sem.lean        its semantics, in the same monad M as the shallow definitions
Fwl/X64.lean        the x86-64 subset the compiler emits, as a relation (a step may
                    have several outcomes: a primitive call clobbers caller-saved registers)
Fwl/Compile.lean    the compiler: AST -> instructions, and the printer to GNU as syntax
Fwl/Correct.lean    the theorem
Fwl/Encode.lean     instructions to bytes; Fwl/Decode.lean the decoder from the manual;
Fwl/EncodeOk.lean   the bytes decode to the program (enc_decode, image_decode)
Fwl/Machine.lean    the machine that runs the bytes; simulate: it follows the model
```

The theorem, per procedure `f` of a program `P`, for every host:

* if `Sem P f args s = .ok v s'`, then the compiled code, called with `args` under the SysV
  convention, returns `v` in RAX with the machine in `s'`;
* if `Sem P f args s = .error c s'`, it reaches `fw_prim_fail` with `c` in EDI, in `s'`.

and nothing else: the code does not touch the firmware's memory except through the
primitives, in the order the semantics says.

Then, per unit, `Gen.f = Sem P f` (shallow = deep), proved by a tactic that unfolds both.
After that the trusted part of the toolchain is the parser from FWL text to AST, and both sides
come from the same AST, so a parser bug cannot make the proofs and the binary disagree.  No
printer or assembler is trusted: the ROM's bytes are Lean's encoding of the instructions, proved
to decode to them (`Fwl/EncodeOk.lean`), and `fwlc --image` writes them (`docs/proofs.md`, the
file).  The printer to GNU as syntax is used only by tests.  In the ROM the primitives, the stop
`fw_prim_fail` and the hand-over are routines in the image, proved in `Fwl/Prims.lean`,
`Fwl/Stop.lean` and `Proofs/RomMachine.lean`.

## Assumptions of the x86 model

* The stack is its own memory here, of 8-byte words, and every access to it is to a word of the
  ROM's stack pages, 0x71000-0x7ffff (`InStk`: the model has no step otherwise, and the compiler's
  proof shows each access is one).  Not an assumption for the ROM: `Proofs/OneMemory.lean` proves
  that the firmware's loads and stores never touch 0x70000-0x7ffff (`TouchOK`), so the CPU's one
  memory, with the stack's words in it (`Fwl/OneMem.lean`), does what this one does; the whole-CPU
  theorem runs the program on that machine.
* The tables are read-only memory, disjoint from the stack and from the firmware's memory
  (`Snpfw/Bytes.lean` proves the image holds their words at their addresses).  Not an assumption for
  the ROM: no load or store of the firmware touches the ROM's pages (`TouchOK`), and
  `Proofs/RomKept.lean` proves that no store of any part of it reaches them, so the memory there
  stays as it was at reset.  The model reads the tables from the image's bytes; that memory at reset
  holds them is the launch's part, assumed with the CPU.
* A primitive call returns, preserves RBX, RBP, RSP, R12-R15 and the stack, may change any
  caller-saved register, and does to the firmware state exactly what `Prim.*` does.
  `fw_prim_fail` does not return.  `fw_prim_handover` returns in the model; the byte-level
  theorem cuts every run at it (`Fwl/Cut.lean`), since the real one does not.
* The instructions mean what the AMD manual says; the model covers only those emitted.
* Code addresses: the model is generic in how a return address is written (`AddrMap`: `call`
  pushes `ra (k + 1)`, `ret` goes to `dec v`), and the proofs need only that `ret` finds what
  `call` pushed.  `Fwl/Machine.lean` removes the rest of this assumption: its machine decodes
  and runs the image's bytes at byte addresses, with real return addresses, and `simulate`
  proves every run of it follows the model with `byteMap` (instruction `k` at byte
  `b + codeAt code k`).  `Proofs/RomMachine.lean` states the ROM theorem of that machine.
  What remains assumed there is the decoder and `MExec` (each decoded instruction does what
  the manual says).
* The stack does not wrap: the proof asks for `8 * need` bytes below RSP at entry, and `need`
  counts each callee's frame, so the bound covers the whole call tree.

## Order of work

A vertical slice first, then one construct at a time, each a price-list entry:

1. literals, variables, `+ - * and or xor shl shr`, `let`, sequencing, primitive calls (done);
2. comparisons, `not`, `and`/`or`, `if`, `when`/`unless` (done);
3. `for` (done: the index and bound live in two slots; the loop is a `Reaches` induction on the trips left);
4. `fold` and `next` (done: a step is its own syntax, `FStep`, whose every path ends in `next`;
   `next` leaves the new values pushed, as arguments are, and one pop sequence moves them to
   the carried slots after the inits and after each step.  The deep semantics carries a
   `List UInt64` where the shallow Lean has a tuple; step 7 relates them.  Order: the Lean
   (and this compiler) evaluates `from`, `below`, then the inits; the Lisp x86 emitter
   evaluates the inits first.  They differ only if an init has an effect; that emitter is
   to be retired);
5. calls to other procedures (done: a call node carries the callee's parameters and body, so
   the proof is structural, plus the address of its code, which `wf` checks.  SysV: the
   arguments are evaluated left to right into slots, the 7th on pushed last first, the first
   six loaded into registers, so arguments after the sixth may have effects, unlike in the
   Lisp emitter.  `proc_ok` is the callee's whole run: frame, parameters, body, `leave`, `ret`;
   it is also the spec for an entry called from C);
6. `defpure`, `tref` tables, `fail` (done: a `defpure` is compiled as a procedure, so it is a
   call; only its shallow form differs, which is step 7's business.  `tref` is a bounds check
   then the table load, which the model only defines in range, so the proof shows the check is
   there.  `fail` ends at `call fw_prim_fail` with the code in RDI: every postcondition's error
   case is now "halted there, in the state the semantics fails with", carried out through
   every construct, loops and calls included);
7. the AST exporter, shallow = deep for every unit, the ROM built from the Lean compiler's
   output, the QEMU test and the difftest on it; retire the Lisp x86 emitter (done):
   `fwl.lisp deep` writes `Deep/*.lean` (each procedure a `Proc`; a call node
   names its callee's `Proc`); a `fold` at the end of a step is `FStep.foldS`, proved like
   `foldE`.  `Fwl/Link.lean` lays the procedures out, fills every call's address
   (`relink`, into the carried callee bodies too) and prints GNU as; the `fwlc` exe writes
   it.  `SNPFW_COMPILER=lean` makes `rom/build.sh` and `test/run.sh` use it.  The ROM
   built that way passes `rom/qemu-test.sh` (Linux reaches /init; the refusals stop), and
   `test/run.sh` on its code matches the Lean definitions (100 seeds, 17,633 lines).
   Shallow = deep: for all 36 procedures of the 8 units, `Equiv.<Unit>.<f>_eq` proves
   `Deep.f.sem args = Gen.f args` (for a procedure without a value, `Gen.f args >>= fun _ =>
   pure 0`).  `lean/mkequiv.py` writes those files; each proof is the one tactic `deep_eq`
   (Fwl/Shallow.lean), which unfolds both sides and normalizes: a call is its callee's `sem`
   (so each proof uses its callees' theorems), and a shallow fold carrying a tuple is turned
   into a fold carrying a list (`Carry`, `forFold_carry`), as the deep one is.  Standard axioms
   only.
   The linked program (`Fwl/Program.lean`): `relink` changes only call addresses (so not
   `eval`, `lets`, `need` or code lengths); with distinct names each procedure's code is at
   its address (`seg_proc`); `okIn` (each call names a procedure of the program, arities
   and table sizes in range) gives `wf` of the linked code; so `program_ok`: a SysV call of
   any procedure of a program that is `Program.Ok` ends as its `sem` says.  `Linked.lean`
   (written by `lean/mklinked.py`) proves `Program.Ok` of the ROM's program (`okIn` by
   `simp`, distinct names and the code size by `decide`) and, per procedure, with the
   `Equiv` theorems: its linked code does what its `Gen` definition says.  `fwlc --rom`
   prints exactly that program (the ROM has its bytes, `fwlc --image`); the Lisp x86 emitter is gone.
   Standard axioms only throughout.  Not covered: the printer to text, which only tests use (what runs before
   `fw_entry`, the entry `fwlc` appends, is proved separately and joined in `Proofs/Whole.lean`;
   `rom_entry_code_outcome` covers the entry), and the step from `Linked`'s per-procedure theorems to the
   statements in `Proofs/` about the whole run.
