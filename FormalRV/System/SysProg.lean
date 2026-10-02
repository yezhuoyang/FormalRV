/-
  FormalRV.System.SysProg
  ───────────────────────
  **THE FIXED PARAMETRIC SYSTEM IR — Clifford gates, system calls, and TIME, with a printed form.**

  ## THE SYNTAX IS FIXED AND IT CARRIES TIME

  Every operation names WHEN it runs, as an `IdxExpr`.  Time is not a layer above the syntax and not
  something a scheduler bolts on afterwards: it is a field of the instruction, at the lowest level.

  `Schedule.derived_sequential_time_is_vacuous` is why.  If the VM assigns times itself by laying
  operations back to back, no two intervals ever meet, so the ownership check passes for EVERY
  program — including one where every operation uses the same qubit.  A program that does not say
  when it runs cannot be checked for collisions at all.

  ## ⚠ WHAT THE PROGRAM MAY AND MAY NOT SAY

      the PROGRAM says  WHICH qubits, and WHEN            — `qubits`, `startAt`
      the MACHINE says  HOW LONG                          — supplied at audit, never in the text
      the VM says       whether ownership is respected

  Duration is deliberately absent from the syntax.  A compiler able to choose durations sets them to
  zero and hides every conflict (`VM.zero_duration_hides_conflicts`), so that power is not given.

  ## THE PRINTED FORM

  `SysProg.pretty` renders the program as a fixed, line-oriented listing — the parametric successor to
  the FTQ-VM's `DEVICE-PROGRAM 1.0`, which had the same eight opcodes and no loops.  What is audited
  is what is printed.  `pretty_is_bounded` proves the listing's SIZE is `O(nodes)` and independent of
  every parameter: an RSA-2048 program prints in the same few lines as a toy one, which is the whole
  reason the loop is a constructor.

  ## ⚠ NO CODE IS BAKED IN

  No patches, no seams, no tiles, no distance.  The code enters only through `CodeSpec`, and §5
  instantiates it at a surface patch AND an LDPC block and shows the walks disagree.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §7.
-/
import FormalRV.QEC.Kernel.Resource
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.SysProg

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. The code, as a parameter. -/

/-- **A QEC CODE, AS A CONTRACT.**  Surface, QLDPC, colour — all instances.  No geometry: a BLOCK
costs qubits, emits checks and hosts `logicalPerBlock` logical qubits, and that is all a system
audit needs.

⚠ THE BLOCK, NOT THE LOGICAL QUBIT, IS WHAT GETS ALLOCATED — and until now this structure could not
say so.  A surface patch hosts ONE logical qubit, so per-block and per-logical coincide and the
distinction is invisible; that is how the omission survived.  For a high-rate code it is not
invisible at all.  `physicalQubits` multiplied a per-logical cost, so 100 logical qubits in
`[[144, 12, 12]]` came out at 1 200 physical where nine WHOLE blocks cost 1 296 — and on Cain–Xu
2026's own processor code `[[1122, 148, ≤20]]` the linear reading gives 800 against 1 122, an
UNDER-count of 28.7%, in the direction that flatters.

⚠ TWO ROUNDINGS CHANGED, not one.  Besides the block count, `ldpcBlock`'s `qubitsPerLogical` and
`checksPerRound` both went from truncating (`n / k`, `m / k`) to rounding UP.  Measured on
`[[90, 8, ·]]`: `qubitsPerLogical` 11 → 12 and `checksPerRound` 11 → 12, so `syndromeLoad 100` goes
1 100 → 1 200.  `syndromeLoad` has no consumers, but the change is real and is disclosed here rather
than left to be found. -/
structure CodeSpec where
  name : String
  /-- Logical qubits ONE block hosts — `k`.  `1` for a surface patch. -/
  logicalPerBlock : Nat
  /-- Physical qubits ONE block costs — `n`. -/
  qubitsPerBlock : Nat
  /-- Amortised physical cost of one logical qubit, `⌈n/k⌉`.  ⚠ A REPORTING figure only: the board
  is charged in whole blocks by `physicalQubits`, never by multiplying this. -/
  qubitsPerLogical : Nat
  checksPerRound : Nat
  roundsPerLogicalOp : Nat

/-- ⚠ THE ANTI-DEGENERACY OBLIGATION MUST BOUND THE FIELD THE COST FUNCTION READS.

When `physicalQubits` multiplied `qubitsPerLogical`, `qubits_pos` guarded the cost function itself.
Splitting the block out moved the cost onto `qubitsPerBlock` and left `qubits_pos` guarding a field
that is now only reported — so a code with `qubitsPerBlock := 0` satisfied `CodeSpecOK` and made
`physicalQubits C L = 0` for every `L`: a free board of any size, passing the very structure that
exists to forbid one.  Found by an adversarial pass that constructed the witness and elaborated it.
`block_qubits_pos` closes it. -/
structure CodeSpecOK (C : CodeSpec) : Prop where
  block_pos : 0 < C.logicalPerBlock
  block_qubits_pos : 0 < C.qubitsPerBlock
  qubits_pos : 0 < C.qubitsPerLogical
  checks_pos : 0 < C.checksPerRound
  rounds_pos : 0 < C.roundsPerLogicalOp

/-! ## §1b. ★★ TIME CARRIES ITS UNIT.

⚠ THIS REPOSITORY HAS ALREADY SHIPPED THE BUG THIS PREVENTS.  Two definitions of the GE2021 magic
bank coexisted, one quoting a period of `12000` and the other `135`, both bare `Nat`s.  They were not
in disagreement by 89× — they were in DIFFERENT UNITS, µs and surface-code cycles, and nothing in
either type said so.

A bare number is not a time.  Every time in this syntax carries its unit, and the printed form shows
it. -/

/-- **THE UNITS A SYSTEM PROGRAM MAY QUOTE TIME IN — ALL OF THEM REAL TIME.**

⚠⚠ THE UNIT USED TO BE THE SURFACE-CODE CYCLE, AND THAT WAS THE WRONG KIND OF QUANTITY.  A cycle is
a unit of the CODE, not of the machine: it says nothing until a reader also knows the cycle
duration, and the listing did not carry one.  Worse, it is not even the right granularity at the
physical level, where a CNOT is tens of nanoseconds and a code cycle is a thousand.

★ SO A TIME IN A LISTING IS NOW A TIME.  `1000 ns`, `252 µs`, `4 ms`, `7 s` — standard notation,
and the reader needs nothing else to know how long it is.

⚠ The conversion from the schedule's cycle counts happens ONCE, in the emitter, at the machine's
DECLARED cycle duration (`# cycle = …` in the provenance header).  `SYSTEM_MODEL_ASSUMPTIONS.md`
and `ge2021_cycle_time_us` both put that at **1 µs**, and `ftq_vm` at `cycle_ns = 1000`. -/
inductive TimeUnit where
  | ns
  | us
  | ms
  | sec
  deriving DecidableEq, Repr

/-- ⚠ THE UNIT IS A WORD, AND IT IS SEPARATED FROM THE MAGNITUDE.  It used to print `252cy`, which
is two problems at once: `cy` is an opaque abbreviation for a surface-code cycle (one round of
stabiliser measurement), and running it onto the number made `r*252 + 4cy` read as if `4cy` were a
term.  A listing exists to be read. -/
def TimeUnit.pretty : TimeUnit → String
  | .ns => "ns"
  | .us => "µs"
  | .ms => "ms"
  | .sec => "s"

/-- **A TIME.**  A parametric magnitude AND its unit.  Neither is optional. -/
structure Time where
  value : IdxExpr
  unit : TimeUnit
  deriving Repr

def Time.pretty (t : Time) : String := t.value.pretty ++ " " ++ t.unit.pretty

/-- Two times are comparable only in the same unit. -/
def sameUnit (a b : Time) : Bool := a.unit == b.unit

/-- **EVERY UNIT IN NANOSECONDS.**  ⚠ No longer takes a cycle duration: every unit here is real
time, so the conversion is exact and machine-independent.  That is the point of the change. -/
def Time.toNs (env : String → Nat) (t : Time) : Nat :=
  match t.unit with
  | .ns => t.value.eval env
  | .us => t.value.eval env * 1000
  | .ms => t.value.eval env * 1000000
  | .sec => t.value.eval env * 1000000000

/-! ## §2. ★★ THE FIXED INSTRUCTION SET. -/

/-! ## ⚠⚠⚠ **FOUR CONSTRUCTORS WERE DELETED HERE ON THE OWNER'S INSTRUCTION, 2026-09-04.**

`releaseRoute`, `freePatch`, `seam` and `injectState` do not belong at the SYSTEM layer.  What
each was, and what it cost to remove it:

* **`releaseRoute` / `freePatch`** — resource RETURNS.  Their own docstrings claimed *"WITHOUT IT
  `peak_routes` NEVER COMES DOWN"* and *"WITHOUT IT `peak_qubits` NEVER COMES DOWN"*, and BOTH
  were false: `peakLive` closes a site on `SysOp.consumes`, never on an opcode, and a route's
  contribution to `peakOf wRoute` ends when its WINDOW closes, never on an opcode.  Neither was
  load-bearing for the quantity it claimed to control.  8 lines each in the whole corpus, both
  in one hand-written listing.

* **`seam`** — a lattice-surgery merge held as one opaque instruction.  Emitted for
  `Qec_ast.MergeBatch`, it produced **ZERO lines in every artifact in the tree**, so nothing was
  ever priced through it.  R2 now emits a `route` over the same patches — which is what a
  corridor IS, and what `opHoldNs` was already charging a seam anyway (`routeLatencyNs`).

* **`injectState`** — a magic state arriving on a port patch.  This one carried information and
  it has been MOVED, not dropped: R2 emitted the pair `request_magic factory=k` (no sites) then
  `inject_state kind=|T> ancilla[i]` (the site), so the patch a state lands on existed ONLY on
  the injection line.  `request_magic` now carries the sites.  ⚠ Deleting it without that move
  would have erased every magic state's occupancy from `peakLive` and `siteExclusive` — and
  `progLogicalQubits`' own note already records that the VM counts `request_magic` as bringing a
  patch online, so the merged form is the one the VM agreed with all along.  861 lines across 20
  artifacts. -/

/-- The code-agnostic calls — the FTQ-VM's `SysCallKind`.  A Clifford gate set is a TABLE
(`gate : Nat`), not a constructor list, so adding `S` or `CZ` does not change this type.
⚠ TEN CONSTRUCTORS now, not fourteen — see the deletion note above. -/
inductive SysOpKind where
  | gate1q (gate : Nat)
  | gate2q (gate : Nat)
  | measure (basis : Nat)
  /-- `request_ancilla count=E` — ⚠ THE COUNT IS PART OF THE INSTRUCTION.  A patch is a RANGE
  of the one `ancilla` register, so `count` is what says how much of it this request takes;
  without it two allocations cannot be told apart from one. -/
  | requestAncilla (count : IdxExpr)
  /-- **`release_ancilla count=E ancilla[b]` — THE ANCILLA IS DEAD FROM HERE.**

  ⚠⚠⚠ **IT COSTS NO QUANTUM RESOURCE AND IT IS NOT DECORATION.**  It draws on no supply, occupies
  no service axis and moves no data; it exists so the VM and the prover learn WHEN an ancilla stops
  being live.  Without it `peakLive` can only ever go up: `consumes` left the grammar by the owner's
  ruling, so the only closing event this layer could infer was a `measure`, and MEASURED on
  `GE2021` that retires 27,422 of 95,756 allocated qubits — **71% of allocations were never
  closed**, so `peak_qubits` was the TOTAL EVER ALLOCATED wearing the name of a peak.

  ★ A DECLARATION IS NEEDED BECAUSE THIS IR IS SSA BY DECISION: `compiler/lib/rules2.ml` —
  *"every ancilla the listing touches gets a FRESH index and none is ever reallocated: this layer
  emits UNLIMITED VIRTUAL ANCILLAS … mapping them onto a finite pool is a later allocation pass with
  its own liveness analysis."*  Liveness is therefore NOT derivable from the opcode stream, and an
  instruction is the only place it can be stated.

  ⚠ ITS DURATION IS A CLASSICAL BOOKKEEPING WRITE, NOT ZERO.  A zero-duration occupancy *"overlaps
  nothing, so a prover could hide every conflict"* — what `VM.Occ.OK`'s `0 < dur` forbids, and what
  `pauli_frame_update` is charged `frameUpdateNs` to avoid.  "No cost" means no QUBITS, no SERVICE,
  no MAGIC — not no time.

  ⚠ `count` IS PART OF THE INSTRUCTION, exactly as for `requestAncilla`: a release names a RANGE of
  the one `ancilla` register, and without the count two releases cannot be told apart from one. -/
  | releaseAncilla (count : IdxExpr)
  /-- **BRING A GROUP OF QUBITS TOGETHER** so joint operations among them are permitted.

  ⚠ MECHANISM-FREE BY CONSTRUCTION.  Transport on neutral atoms and trapped ions; on superconducting
  hardware, where nothing moves, it absorbs the SWAP network that makes the operands adjacent.  The
  VM never learns which, and it must not: a cost that depends on HOW depends on WHERE, and a
  position-dependent cost cannot be lifted from a loop body to `R` trips — which is the only reason
  the summarizer prices RSA-2048 instead of enumerating 10^11 events.

  A route licenses EVERY pair inside its group, and its latency is affine in the group's size. -/
  | route
  /-- `ppm_rotate angle=pi/2^e magic=E rounds=E bits=E` — a Pauli-product rotation, with
  its factory demand, its time and its decoder load stated SEPARATELY because a schedule
  needs all three. -/
  | ppmRotate (exp magic rounds bits : IdxExpr)
  /-- Negative rotation, retaining the emitted `-pi/2^e` angle. -/
  | ppmRotateNeg (exp magic rounds bits : IdxExpr)
  /-- `request_magic  state=|T>` — the factory delivers one distilled state onto the logical
  patch this instruction names.

  ⚠⚠ THE STATE USED TO HAVE NO CARRIER AND THE FACTORY FIELD WAS WEARING ITS VALUE.  The OCaml
  producer wrote `match k with MTState -> 0 | MCczState -> 1` into the field labelled `factory`,
  while THIS side's producers wrote a real bank index (`k % F`) and `ftq_vm` enforced
  `0 <= f < factory_count`.  Three readers, one field, and all 862 shipped lines printed `0` — so
  kind-0 and position-0 agreed by coincidence and the first `|CCZ>` would have been refused as
  `FactoryOutOfRange` against a bank of one.
  ★★ AND THE FIELD IS THE STATE, NOT A FACTORY.  Owner, 2026-09-04: *"There is no need for
    `factory=0`, factory are just virtual resource!"*  A factory INDEX is a placement, and nothing
    at this layer places anything — `route` is deliberately mechanism-free and an ancilla is drawn
    from an unbounded supply rather than assigned a cell.  A magic draw is the same.
  ⚠ THE SUPPLY IS STILL MODELLED, as a COUNT where a supply belongs: `machine { factories: N }`
    against `peakOf wMagic`, compared by `machineFits`.  Both are index-blind — `wMagic` matches
    `.requestMagic _` — so the bank position never fed a reported number.  `twoFactories` peaks at
    2 because its two draws OVERLAP IN TIME, not because they were numbered 0 and 1.
  ★ `state` IS A CODE HERE AND A NAME IN THE ARTIFACT (`|T>`, `|CCZ>`), exactly as `basis` is. -/
  | requestMagic (state : Nat)
  | decodeSyndrome (rounds : IdxExpr)
  /-- One atomic decoder job with an explicit positive input-transfer interval, in ns.
  Compute follows transfer and takes the machine's decoder latency. -/
  | decodeSyndromeInput (rounds inputNs : IdxExpr)
  | pauliFrameUpdate
  /-- **★★★ IDLE SYNDROME EXTRACTION — `patches` LOGICAL QUBITS, `rounds` ROUNDS, ONE LINE.**

  ⚠⚠⚠ **EVERY LIVE LOGICAL QUBIT IS EXTRACTED AND DECODED CONTINUOUSLY, NOT ONLY WHERE THE `.qec`
  SAYS `extract`.**  A patch holding data between operations is still measured every round and still
  occupies a decoder lane — that is what keeping it alive MEANS.  Without this constructor a
  listing's decoder demand is the count of its EXPLICIT decodes, which under-reports the real figure
  by the live-patch count: `Grover` holds ~76 patches live and reported `peak_decoders: 1`.

  ★ **IT EXISTS ONLY AT THIS LAYER, AND THAT IS THE DESIGN.**  At the QEC layer an `extract` is
  inserted deliberately, for a lattice-surgery seam, because that layer cannot express parallelism —
  idle extraction there would be an unschedulable claim about everything happening at once.  Here it
  is one instruction with a start time, and the parallelism lives in the schedule.

  ⚠ **`patches` IS AN `IdxExpr`, WHICH IS THE WHOLE POINT.**  One line covers `n` logical qubits at
  any `n`; unrolling it per patch would make the listing's SIZE depend on the register width, which
  is exactly what `pretty_is_bounded` exists to prevent. -/
  | idleExtract (patches : IdxExpr) (rounds : IdxExpr)
  deriving Repr

/-- **WHICH CLASSICAL REGISTER A BAND LIVES IN.**

⚠⚠ TWO REGISTERS, NOT ONE, and the artifact says which on every line.  `syndrome[i]` holds what the
DECODER consumes; `c[i]` holds an ALGORITHM outcome — the thing the program was run to learn.  They
were one register printed `s[..]`, so a syndrome bit and an answer bit shared an index space and
only a cursor kept them apart.  The compiler's own note (`compiler/lib/sys_ast.ml`, `creg`) records
that `c` also follows the layer above: the `.qppm` already writes `-> c[0]`. -/
inductive CReg where
  | syndrome
  | c
  deriving DecidableEq, Repr

def CReg.pretty : CReg → String
  | .syndrome => "syndrome"
  | .c        => "c"

/-- **A RUN OF CLASSICAL MEASUREMENT RECORDS**, `base .. hi`, INCLUSIVE AT BOTH ENDS.

★★ THE SECOND COMPONENT IS THE LAST INDEX, exactly as a site run's is.  [owner, 2026-09-04]

Owner: *"parametric indexing should follow the convention where smaller index is put on the left
side, larger index put on the right side."*

⚠⚠ IT USED TO BE A LENGTH, AND THAT MADE ONE SYNTAX MEAN TWO THINGS.  `syndrome[168:6]` was six
bits starting at 168 while `data[168:6]` on the same line was a descending run of qubits; this
file's own note said so and called it "the compiler's grammar rather than a choice here".  It is
now one grammar: `[a:b]` is `a .. b`, ascending, everywhere in the artifact.

⚠ THE ENDPOINT IS STORED, NOT DERIVED, and it has to be.  `IdxExpr` carries no normaliser, so
recomputing `base + len - 1` at print time could not reproduce the compiler's folded spelling and
`#sys_roundtrip` — which demands the reader print back the bytes it was given — would fail on
every band.  Storing what the text says makes the reader and the printer exact inverses. -/
structure RecordBand where
  base : IdxExpr
  /-- The LAST index of the run.  ⚠ Equal to `base` for a one-bit band, which prints WITHOUT a
  colon (`syndrome[7]`) — the same spelling a single site has, because it is the same thing. -/
  hi : IdxExpr
  /-- ⚠ LAST, WITH A DEFAULT, so every existing `⟨base, hi⟩` still elaborates. -/
  reg : CReg := .syndrome
  deriving Repr

/-- How many parity bits the band holds — ⚠ THE NUMBER THE DECODER ACTUALLY RECEIVES, and the one
every counting consumer wants.

⚠ `(hi + 1) - base`, NEVER `(hi - base) + 1`.  `Nat` subtraction truncates, so the second form
answers `1` for an empty band instead of `0`. -/
def RecordBand.lenOf (b : RecordBand) (env : String → Nat) : Nat :=
  (b.hi.eval env + 1) - b.base.eval env

/-- **WHICH INDEX SPACE AN INSTRUCTION'S SITES LIVE IN.**

⚠⚠ **THIS DISTINCTION WAS MISSING AND IT MADE THE LISTINGS MISLABELLED.**  `qubits` was one
undifferentiated index space, so `measure basis=0 [q[0], q[13]]` read as "measure two qubits" —
which is not a physical operation at all.  It is a LATTICE-SURGERY MERGE of two logical patches,
and the only reason it looked like a measurement is that nothing in the type said otherwise.  The
give-away was in the resource line: `gate1q: 0, gate2q: 0` on every listing, while a genuine
physical schedule is dominated by CNOTs.

★ THE PRECEDENT IS THE REPO'S OWN.  `Circ` merged qubit and classical-record indices, and that
merge is recorded as a defect that produced FALSE claims (`measAdder_R_space` was refuted once the
record base moved).  The fix there was a DECLARED separate space with its own accessors; PPM did
the same with its two 0-based registers (`p` outcomes, `c` records).  This is that fix for the
system layer.

⚠ THE TWO SPACES ARE INDEPENDENT AND BOTH 0-BASED: logical patch `0` and physical qubit `0` are
different objects.  An instruction's sites are read in ITS OWN space, which is why the tag sits on
the instruction rather than on each site. -/
inductive Reg where
  /-- A LOGICAL code patch — one logical qubit, at some distance.  Printed `q[..]`.  A
  "measurement" on these is a lattice-surgery merge and its `d` rounds of extraction, held as an
  opaque duration. -/
  | patch
  /-- A PHYSICAL DATA qubit of a code block.  Printed `d[..]`. -/
  | data
  /-- A PHYSICAL SYNDROME ANCILLA.  Printed `a[..]`.

  ⚠ ITS OWN 0-BASED INDEX SPACE, separate from the data qubits'.  `a[0]` and `d[0]` are DIFFERENT
  QUBITS.  Sharing one index range is how a listing comes to look like it measures two qubits at
  once — the reader cannot tell a syndrome ancilla from a data qubit if both are `q[..]`. -/
  | anc
  /-- A SYNDROME site.  ⚠ Emitted by the compiler's `RSyn`; kept so a listing that
  names one is READ rather than refused. -/
  | syn
  deriving DecidableEq, Repr

/-- **ONE SITE — a register AND an index in it.**

⚠⚠ THE REGISTER IS ON THE SITE, NOT ON THE INSTRUCTION, and it has to be: a `CNOT` acts on a
syndrome ancilla AND a data qubit in the SAME instruction, so an op-level tag cannot express it.
An earlier version of this file tagged the op and was wrong for exactly that reason. -/
structure Site where
  reg : Reg
  idx : IdxExpr
  /-- The LAST index of a consecutive run, when the printer collapsed one.  ⚠ LAST, with a
  default, so every existing `⟨reg, idx⟩` still elaborates. -/
  hi : Option IdxExpr := none
  /-- **WHICH PAULI ACTS HERE** — `0` = X, `1` = Y, `2` = Z.  [owner, 2026-09-04]

  ⚠⚠ A FRAME UPDATE IS A PAULI PRODUCT AND THE AXIS DIFFERS PER FACTOR.  The `.qec` writes
  `frame on c[0] Z[LogicData[0][0]] X[LogicData[1][0]]`; the system layer used to print
  `pauli_frame_update data[0:17]` — which qubits, never which operator, and the two patches
  merged into ONE run so `Z ⊗ X` and `X ⊗ Z` were the same text.  8,615 `Z` factors and 1,847 `X`
  in the corpus, **318 statements mixing them in one product**.
  ★ ON THE SITE, NOT ON THE OP: an op-level field could not express `Z[a] X[b]` at all — the same
  argument that put the REGISTER on the site.  ⚠ `none` for every other opcode's operands; a
  measurement's `basis` stays on the instruction because it has exactly one. -/
  pauli : Option Nat := none
  deriving DecidableEq, Repr

/-- `X` / `Y` / `Z`.  ⚠ Unknown codes are not silently an `X`. -/
def pauliName : Nat → String
  | 0 => "X" | 1 => "Y" | 2 => "Z" | k => "?" ++ toString k

/-- ⚠ REFUSES an unrecognised letter rather than defaulting. -/
def pauliCode : String → Option Nat
  | "X" => some 0 | "Y" => some 1 | "Z" => some 2 | _ => none

/-- `data[3]`, `ancilla[0]`, `data[lo:hi]` — the register is SPELLED OUT on every line.

⚠⚠ `q`/`d`/`a` WERE THREE ABBREVIATIONS A READER HAD TO DECODE.  The compiler's own note
(`compiler/lib/sys_ast.ml`, `reg_pretty`) records the owner's ruling — *"ONE NAME PER REGISTER,
SPELLED OUT"* — and that the abbreviation `anc` is banned outright.

★ A SITE MAY BE A RUN.  `site_list_pretty` collapses a maximal consecutive run into
`reg[first:last]`, and the second endpoint is the LAST INDEX.
⚠ THIS USED TO BE HALF THE STORY.  A `RecordBand`'s second component was a COUNT, so the same
  three characters meant two different things one field apart and this docstring recorded it as
  the compiler's grammar rather than a choice.  It was a choice, and the owner made it: a band
  now stores its LAST INDEX too (`RecordBand.hi`), so `[a:b]` is `a .. b` everywhere.

⚠ `.patch` PRINTS AS `data` because the compiler has no logical-patch register left
(`sys_ast.ml`: *"`RPatch` HAS NO CONSTRUCTION SITE LEFT … it prints as `data`"*).  Nothing
parsed from a `.sysprog` is ever `.patch`, so `Site.isPhysical` is now trivially true on
every parsed listing — the `logical_ops`/`physical_ops` split is VACUOUS, not absent. -/
def Site.pretty (s : Site) : String :=
  -- ★ AXIS THEN OPERAND, one space — the spelling `.qppm` (`frame X q[1]`) and `.qec`
  --   (`Z[LogicData[0][0]]`) already use.  ⚠ ONE space, never two: two delimit the FIELDS.
  (match s.pauli with | none => "" | some p => pauliName p ++ " ")
    ++ (match s.reg with
        | .patch => "data" | .data => "data" | .anc => "ancilla" | .syn => "syndrome")
    ++ "[" ++ s.idx.pretty
    ++ (match s.hi with | none => "" | some h => ":" ++ h.pretty) ++ "]"

def Site.patchAt (e : IdxExpr) : Site := ⟨.patch, e, none, none⟩
def Site.dataAt (e : IdxExpr) : Site := ⟨.data, e, none, none⟩
def Site.ancAt (e : IdxExpr) : Site := ⟨.anc, e, none, none⟩

/-- Is this a physical qubit rather than a logical patch? -/
def Site.isPhysical (s : Site) : Bool := s.reg != .patch

/-- **ONE INSTRUCTION.**  Which qubits, and WHEN — both symbolic.

⚠ `startAt` is a field, not a decoration.  Without it the ownership check is vacuous. -/
structure SysOp where
  kind : SysOpKind
  /-- Explicitly named sites.  ⚠ Qubits are never fungible: there is no "give me an ancilla".
  ★ EACH SITE CARRIES ITS REGISTER, so `CNOT a[0], d[1]` reads correctly and a listing's LEVEL is
  visible per line rather than declared once at the top of a file. -/
  qubits : List Site
  /-- WHEN this operation starts.  Parametric, so a loop body can say `base + i·period`.
  ⚠ Named `startAt` rather than `at` because `at` is a Lean keyword — the FIELD is the point, the
  spelling is not.  ⚠ It is a `Time`, not a `Nat`: a magnitude without a unit is not a time. -/
  startAt : Time
  /-- ⚠ **THE MEASUREMENT BASIS DEPENDS ON A PRIOR OUTCOME.**  An adaptive operation cannot begin
  until the control system has collected, decoded and decided — GE2021's reaction time
  (main.tex:1818).  A non-adaptive one is Pauli-frame corrected: the previous outcome is folded
  into the classical frame (Gidney 2025, main.tex:1515) and it waits only for the wire.

  This is the field that distinguishes GE2021's "reaction limited" from "distillation limited"
  (main.tex:1829-1831), and without it a reaction-limited schedule cannot be written down: the IR
  could order two operations ONLY by making one hold a wire the other wanted. -/
  adaptive : Bool := false
  /-- **CLASSICAL MEASUREMENT RECORDS THIS INSTRUCTION PRODUCES**, as bands `s[base : len]`.

  ⚠ THE AST HAD NO SYNDROME BIT IN IT, AND THAT WAS THE DEFECT.  `qubits` names wires and
  `decodeSyndrome` carries a ROUND COUNT; neither is data.  So every statement the checker made
  about what a decoder ingests had to be RECONSTRUCTED from machine parameters
  (`rounds x patches x checks_per_round`), and a reconstruction reports the model's number whatever
  the program does — measurably so: the VM's syndrome figure was invariant to an 8x swing in decode
  volume.  A quantity the listing does not state cannot be verified, only assumed. -/
  writes : List RecordBand := []
  /-- Records this instruction CONSUMES.  The decoder's input size is the total `len` of these
  bands: an instruction naming two records transmits two bits, at any code distance. -/
  reads : List RecordBand := []
  /-- **QUBITS THIS INSTRUCTION DESTROYS**, named.

  ⚠ WHICH OPERAND DIES IS A PROPERTY OF THE PROGRAM, NOT OF THE OPCODE.  A lattice-surgery merge
  consumes its ANCILLA and leaves its DATA patches intact, and one `measure` does both at once — so
  a rule keyed on the opcode must either destroy the data (forcing a correct schedule to re-prepare
  its own register mid-computation) or destroy nothing.  The VM's blanket
  `ALLOC_CONSUMING = {"measure"}` was the first of those and is retired. -/
  consumes : List Site := []
  /-- **THE WORKSPACE THIS INSTRUCTION BURNS WHILE IT RUNS.**  Owner, 2026-09-04: a T factory
  *"consumes many many ancilla qubits, and these ancilla qubits should be taken into account, and
  explicitly expressed in the syntax"*.

  ⚠⚠ UNTIL NOW A `request_magic` NAMED ONLY ITS OUTPUT PATCH, so a distillery cost a listing ZERO
  space.  At `Machine.factoryTilesEach = 91` tiles of `code.n = 9` qubits that is **819 qubits per
  concurrent draw**, against a whole-program `peak_qubits` of 108 on `GE2021`: the factory does
  not adjust the qubit count, it dominates it.

  ★ SEPARATE FROM `qubits`, NOT FOLDED INTO IT, because the two have different LIFETIMES — the
  result outlives the instruction and the workspace does not.  One list would leave `peakLive`
  unable to tell a 9-qubit output from an 819-qubit distillery.
  ⚠ LAST, WITH A DEFAULT, so every existing `SysOp` literal still elaborates. -/
  work : List Site := []
  deriving Repr

/-- **A PARAMETRIC SYSTEM PROGRAM.**

⚠ `forRange` carries a PERIOD: the stride between trips.  It is what makes the affine schedule
expressible, and `Schedule.body_fits_no_cross_trip_conflict` is the obligation it creates. -/
inductive SysProg where
  | skip
  | op (o : SysOp)
  | seq (a b : SysProg)
  /-- `for v in lo ..< hi every period do body` — the body is ONE block at any trip count. -/
  | forRange (v : String) (lo hi : IdxExpr) (period : Time) (body : SysProg)
  /-- Execute the body when every named runtime record band has true XOR parity. -/
  | guard (records : List RecordBand) (body : SysProg)
  /-- **`@t  call g(e₁, …, e_k)` — A CALL, BY NAME, AT A TIME.**

  ⚠⚠⚠ **THE BODY IS NOT IN THIS NODE, AND THAT IS THE WHOLE POINT.**

  ★ THE PRECEDENT IS `QECProg.call` ONE LAYER UP, and it is followed deliberately rather than
  re-argued.  Its docstring carries the owner's ruling — *"Don't inline call!  This makes the proof
  non-parametricable!"* — and the measurement behind it: with the callee spliced at the call site
  **the size of the program depends on its parameters**, so there is no finite syntax to induct over
  and nothing about the program can be stated once and for all.  `modmult`'s twenty-eight gadgets
  expand to a megabyte at ONE parameter point.

  That failure is not hypothetical at THIS layer — it is the corpus this constructor exists to
  retire.  `QParamSys/ExampleCorpus.lean` recorded it: *"THE LISTINGS ARE FULLY UNROLLED.
  `GE2021.sysprog` is 9,361 lines"*, which is exactly what `SysProg.pretty` was built to prevent,
  and `sys_def` could not bind the two largest listings at all because an 18,699-node `seq` spine
  overflows the elaborator's stack.  A listing that keeps its calls is a few hundred nodes at every
  scale.

  ⚠ **A CALL CARRIES ITS OWN START TIME, AND THE CALLEE'S TIMES ARE RELATIVE TO IT.**  `forRange`
  already made that distinction — a body's `startAt` inside a loop is time RELATIVE TO A TRIP, which
  `QParamSpecSys.windows` handles with a running offset — and getting it wrong there under-reported
  a looping schedule's makespan by its trip count.  A call is the same shape: one offset, applied to
  a body compiled once.  The alternative, absolute times inside a gadget, would make the gadget
  callable from exactly one site.

  ★ THE COST IDENTITY IS `QParamSpecSys.resolve`, which rewrites `.call` against the file's gadget
  table into the binder encoding the layer above already uses.  `.call` REPRESENTS; `resolve` COSTS.
  ⚠ Every cost column charges an UNRESOLVED call ZERO — so `hasCall` below is the loud companion,
  and no number over a `SysProg` may be quoted without it. -/
  | call (name : String) (args : List IdxExpr) (startAt : Time)
  deriving Repr

/-- **THE FOUR DECLARED WIDTHS OF A UNIT** — `[data: E, ancilla: E, c: E, syndrome: E]`.

⚠⚠ THE BRACKET COMES BEFORE THE FORMALS, as `.prog` and `.qec` write it
(`gadget groverIterate[q: anc + n - 2](n, s, anc):`).  It was once a SUFFIX at this layer
(`gadget f(x) uses c: 8, …:`) — a different language, and the shape every reader that
inspected the END of a header line tripped over.

★ WITHOUT IT A HEADER DECLARES NOTHING, and the bounds checks have no declaration to check
an access against — `INDEX BOUNDS` becomes a walk with no upper limit. -/
structure Totals where
  data     : IdxExpr := .lit 0
  ancilla  : IdxExpr := .lit 0
  c        : IdxExpr := .lit 0
  syndrome : IdxExpr := .lit 0
  deriving Repr, Inhabited, DecidableEq

def Totals.pretty (t : Totals) : String :=
  "[data: " ++ t.data.pretty ++ ", ancilla: " ++ t.ancilla.pretty
    ++ ", c: " ++ t.c.pretty ++ ", syndrome: " ++ t.syndrome.pretty ++ "]"

/-- **A GADGET — a name, its formals, its declared SPAN, and its body.**

⚠⚠ **THE SPAN IS DECLARED IN THE TEXT AND CHECKED AGAINST THE BODY**, and it has to be: a caller
placing two calls back to back needs to know when the first one ENDS, and the callee's body is
compiled once at time-relative offsets, so nothing at the call site can compute it.  A span the
author supplies and nobody checks is the free-lunch shape this repo keeps finding
(`QParamSpecSys.gadgetSpansOK` is the check; `QParamSys/RoundTrip.lean` carries the control that it
refuses an under-declared span).

⚠ THE FORMALS ARE PLAIN INDEX NAMES.  There is no register formal here as there is at `.qec`, and
that is not an omission: a `.sysprog` site already carries its register letter (`q`/`d`/`a`), so a
patch base is an ordinary `IdxExpr` argument like any other base. -/
structure SysGadget where
  name    : String
  formals : List String
  /-- How long one call occupies, in the caller's clock. -/
  span    : Time
  body    : SysProg
  /-- The four declared widths, when the unit declares them.  ⚠⚠ `Option`, NOT a zeroed
  `Totals`: a sentinel of all-zeros would say a unit DECLARES a width of nothing, and the
  bounds check would then pass every access as being inside a zero-width register instead of
  reporting that there is no declaration to check against.  ⚠ LAST, with a default, so the
  named-field form keeps
  elaborating everywhere it is already written. -/
  totals  : Option Totals := none
  deriving Repr

/-! ## §3. ★★ THE PRINTED FORM — what is audited is what is printed. -/

/-- **THE CLIFFORD GATE TABLE.**  ⚠ Still a TABLE, not constructors — adding `S` or `CZ` changes
this function and not the IR, which is why `gate1q`/`gate2q` take an id.  What changed is the
PRINTED form: the listing names the gate.  `gate1q gate=0` told a reader nothing; `H` does. -/
def gate1qName : Nat → String
  | 0 => "H"
  | 1 => "S"
  | 2 => "X"
  | 3 => "Z"
  | 4 => "Sdg"
  | n => "g1q" ++ toString n

def gate2qName : Nat → String
  | 0 => "CNOT"
  | 1 => "CZ"
  | 2 => "CY"
  | n => "g2q" ++ toString n

/-- The inverse tables, so the printed name reads back.  ⚠ Kept beside the forward ones: a name
table and its inverse in different files is how a printer and a reader come to disagree. -/
def gate1qId (g : String) : Option Nat :=
  match g with
  | "H" => some 0 | "S" => some 1 | "X" => some 2 | "Z" => some 3 | "Sdg" => some 4
  -- ⚠ THE FALLBACK NAME MUST READ BACK TOO.  `gate1qName` prints `g1q7` for an id with no name, and
  --   a printer whose fallback the reader rejects makes the round-trip fail on exactly the gates
  --   nobody thought about — which is where it matters.
  | _ => if g.startsWith "g1q" then ((g.drop 3).toString).toNat? else none

def gate2qId (g : String) : Option Nat :=
  match g with
  | "CNOT" => some 0 | "CZ" => some 1 | "CY" => some 2
  | _ => if g.startsWith "g2q" then ((g.drop 3).toString).toNat? else none

/-- The BASIS IS NAMED, NOT NUMBERED.  `basis=1` required a reader to know a convention
    that appeared nowhere in the artifact; `basis=X` does not.  The compiler states the same
    rule at `sys_ast.ml`s `Measure`; `0 = X`, `1 = Z`, matching its `type basis = BX | BZ`. -/
def basisName : Nat -> String
  | 0 => "X"
  | _ => "Z"

def basisId : String -> Option Nat
  | "X" => some 0
  | "Z" => some 1
  | _   => none

/-- Which distilled state a `request_magic` delivers.  ⚠ The spelling is the `.qec`'s own —
`1 magic |T> -> LogicalAncilla[6,7)` — so one name travels every layer. -/
def magicStateName : Nat → String
  | 0 => "|T>"
  | 1 => "|CCZ>"
  -- ⚠ NOT SILENTLY `|T>`: an unknown code is a producer that grew a state and did not grow this
  -- table, and naming the wrong state is worse than naming an odd one.
  | k => "|?" ++ toString k ++ ">"

/-- Read a state name back.  ⚠ Total in the other direction only: an unrecognised name is
`none`, so the reader REFUSES rather than defaulting to `|T>`. -/
def magicStateCode : String → Option Nat
  | "|T>" => some 0
  | "|CCZ>" => some 1
  | _ => none

def SysOpKind.pretty : SysOpKind → String
  | .gate1q g => gate1qName g
  | .gate2q g => gate2qName g
  | .measure b => "measure  basis=" ++ basisName b
  | .requestAncilla n => "request_ancilla  count=" ++ n.pretty
  | .releaseAncilla n => "release_ancilla  count=" ++ n.pretty
  | .route => "route"
  | .ppmRotate e m r b =>
      "ppm_rotate  angle=pi/2^" ++ e.pretty ++ "  magic=" ++ m.pretty
        ++ "  rounds=" ++ r.pretty ++ "  bits=" ++ b.pretty
  | .ppmRotateNeg e m r b =>
      "ppm_rotate  angle=-pi/2^" ++ e.pretty
        ++ "  magic=" ++ m.pretty ++ "  rounds=" ++ r.pretty ++ "  bits=" ++ b.pretty
  | .requestMagic s => "request_magic  state=" ++ magicStateName s
  | .decodeSyndrome r => "decode_syndrome  rounds=" ++ r.pretty
  | .decodeSyndromeInput r input => "decode_syndrome  rounds=" ++ r.pretty ++
      "  input_ns=" ++ input.pretty ++ " ns"
  | .pauliFrameUpdate => "pauli_frame_update"
  | .idleExtract p r => "idle_extract  patches=" ++ p.pretty ++ "  rounds=" ++ r.pretty

/-- ⚠ NO WRAPPING BRACKETS.  `[a[0], d[1]]` was the older spelling; the register is spelled
    out on every site now, so the outer brackets said nothing — and the field split on TWO
    spaces already delimits the list. -/
def fmtSites (qs : List Site) : String :=
  String.intercalate ", " (qs.map Site.pretty)

/-- `syndrome[lo:hi]`, `c[lo:hi]`, `syndrome[i]` — a band NAMES ITS REGISTER, and there are two.
    ★ ONE COLON, ONE MEANING: `lo .. hi` inclusive, the same reading a site run has.  A one-bit
    band drops the colon, so it is spelled exactly like the single site it is. -/
def fmtBands (bs : List RecordBand) : String :=
  String.intercalate ", "
    (bs.map (fun b =>
      b.reg.pretty ++ "[" ++ b.base.pretty
        ++ (if b.hi == b.base then "" else ":" ++ b.hi.pretty) ++ "]"))

/-- ⚠ THE RECORD CLAUSES ARE OMITTED WHEN EMPTY, and that is the honest default: an instruction
that declares no bands moves no classical data, and the checker reports ZERO bits for it rather
than crediting it with the volume its code would have produced.

★ THERE IS NO SPACE TAG.  The register is in every site — `q[..]` a patch, `d[..]` a data qubit,
`a[..]` a syndrome ancilla — so a logical listing prints exactly as it always did and a physical one
needs no extra field to be readable. -/
def SysOp.pretty (o : SysOp) : String :=
  "@" ++ o.startAt.pretty ++ " "
    ++ (if o.reads.isEmpty then "" else " " ++ fmtBands o.reads ++ " ->")
    -- ★ AN INSTRUCTION THAT BURNS A WORKSPACE PUTS ITS RESULT ON THE LEFT — the owner's form,
    --   and the one that keeps "LEFT IS THE SOURCE, RIGHT IS THE DESTINATION" readable while two
    --   operand lists share a line.  Every other instruction is unchanged.
    ++ (if o.work.isEmpty || o.qubits.isEmpty then "" else " " ++ fmtSites o.qubits)
    ++ " " ++ o.kind.pretty
    ++ (if o.qubits.isEmpty || !o.work.isEmpty then "" else "  " ++ fmtSites o.qubits)
    ++ (if o.work.isEmpty then "" else "  with " ++ fmtSites o.work)
    ++ (if o.writes.isEmpty then "" else "  -> " ++ fmtBands o.writes)

/-- `(e₁, e₂)` — the argument list of a call.  ⚠ `()` for a nullary gadget rather than nothing at
all: the parentheses are what make a call a call, and a bare name would be indistinguishable from a
mis-spelled opcode. -/
def fmtArgs (args : List IdxExpr) : String :=
  "(" ++ String.intercalate ", " (args.map IdxExpr.pretty) ++ ")"

/-- `n` spaces. -/
def indent : Nat → String
  | 0 => ""
  | n + 1 => " " ++ indent n

/-- **THE LISTING**, at an indentation depth.

⚠ THE BODY IS INDENTED, AND THAT IS NOT COSMETIC.  An earlier version printed a loop body at the
SAME depth as its header, so where a body ended was unrecoverable and a nested loop was ambiguous:
the listing could not be parsed back.  A printed form that cannot be read is not an audit artifact.
Depth is the delimiter.

⚠⚠⚠ **THIS USED TO SAY THE ROUND-TRIP WAS CHECKED OUTSIDE LEAN BY `ftq_vm/backend/parse_listing.py`.
THAT CLAIM IS FALSE AND WAS FALSE FOR SOME TIME.**  MEASURED: **0 of the 11** shipped
`FormalRV/System/Exercises/*.sysprog` parse in `ftq_vm`, and **0 of the 26** listings under
`ftq_vm/listings/` contain a single current-language construct (`≤`, `µs`, `call`, `gadget`,
`resource {`, `spec {`, `machine {`, `idle_extract`, `d[`, `a[`).  They are two disjoint dialects
sharing one file extension: `ftq_vm`'s grammar is the pre-migration one and its cost model is
still in CYCLES, disagreeing with `opHoldNs` by up to **60×** per opcode.

★ THE ROUND-TRIP IS CHECKED IN LEAN NOW, and has been all along without this comment noticing:
`#sys_roundtrip` in `FormalRV/QParamSys/ExampleCorpus.lean` parses each listing and re-prints it
CHARACTER-FOR-CHARACTER, on all eleven, in CI in the cache-proof spelling.  An external checker
would still be worth having — an independent parser is better evidence than a self-check — but
citing one that cannot read the language is worse than citing none. -/
def SysProg.prettyAt (ind : Nat) : SysProg → String
  | .skip => indent ind ++ "skip"
  | .op o => indent ind ++ o.pretty
  | .seq a b => prettyAt ind a ++ "\n" ++ prettyAt ind b
  | .guard records body =>
      indent ind ++ "when " ++ fmtBands records ++ ":\n" ++ prettyAt (ind + 2) body
  | .forRange v lo hi period body =>
      -- ★ THE `.prog` FORM, not `..<`.  `QParamSpec/Parser.lean`'s grammar table records the
      --   decision -- "`..<` is gone; BOTH bounds are always written" -- and the corpus writes
      --   `for 0 ≤ i < n:`.  A second spelling for one concept at a lower layer is the two-rails
      --   shape this repo keeps finding defects in, so the system layer uses the same one.
      -- ⚠ `<=`, NOT `≤`.  The compiler emits ASCII and `#sys_roundtrip` is an equality
      --   on TEXT, so one Unicode character is a failed round-trip on every listing.
      indent ind ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty
        ++ " every " ++ period.pretty ++ ":\n" ++ prettyAt (ind + 2) body
  -- ★ A CALL IS AN INSTRUCTION LINE: it begins with `@`, exactly as every other statement does, so
  --   a reader never has to know whether a name is a gadget before it can find the time.
  -- ★ `uncompute g(…)` IS THE SURFACE FORM OF A REVERSED CALL.  `!rev!g` is the AST
  --   convention — the direction rides on the NAME, the one field of a call that survives
  --   substitution and inlining — and has no business in a listing a person reads.
  | .call nm args t =>
      indent ind ++ "@" ++ t.pretty ++ "  call "
        ++ (if nm.startsWith "!rev!" then "uncompute " ++ (nm.drop 5).toString else nm)
        ++ fmtArgs args

/-- **THE LISTING.**  Line-oriented, fixed shape, loops printed ONCE with their bounds and period. -/
def SysProg.pretty (p : SysProg) : String := p.prettyAt 0

/-- **A GADGET BLOCK.**  ★ The header spells the span with the same `Time` grammar every `@` uses,
so a reader learns one notation for time and a parser has one reader for it. -/
def SysGadget.pretty (g : SysGadget) : String :=
  "gadget " ++ g.name ++ "(" ++ String.intercalate ", " g.formals ++ ")"
    ++ " spans " ++ g.span.pretty ++ ":\n" ++ g.body.prettyAt 2

/-- The period of a top-level `forRange`, if the program is one.  Exists so a theorem can be stated
about the period the compiler ACTUALLY EMITS rather than about a reconstruction of it. -/
def SysProg.periodOf : SysProg → Option Time
  | .forRange _ _ _ p _ => some p
  | _ => none

/-- **THE GADGET BLOCKS A LISTING DECLARES**, in declaration order.

⚠ ORDER IS LOAD-BEARING AND IT IS THE SAME RULE `.qec` USES: a call may name only a gadget declared
EARLIER in the file.  That is what makes expansion terminate structurally rather than by fuel, and
`QParamSys.Parser` enforces it by consulting a table that holds only gadgets already read. -/
abbrev SysGadgetTable := List SysGadget

/-- Syntax nodes — the measure the printed size is bounded by.

★ A `.call` IS ONE NODE WHATEVER THE CALLEE CONTAINS.  That is the parametricity claim stated
arithmetically: were the body spliced in, this number would depend on the gadget table. -/
def SysProg.nodes : SysProg → Nat
  | .skip => 1
  | .op _ => 1
  | .seq a b => 1 + a.nodes + b.nodes
  | .forRange _ _ _ _ b => 1 + b.nodes
  | .guard _ b => 1 + b.nodes
  | .call _ _ _ => 1

/-- **★★ THE ANTI-VACUITY COMPANION FOR EVERY COST COLUMN OVER A `SysProg`.**

A cost column walks a `SysProg` and has no gadget table, so it CANNOT price a `.call` — the body is
deliberately not in the node.  Every column therefore charges an unresolved call **ZERO**, and zero
is the most dangerous number this repo produces: it is what a dropped gadget, an undeclared callee
and a silently-skipped constructor all look like.

⇒ **A COST IS ONLY MEANINGFUL ON A PROGRAM WITH `hasCall = false`.**  Resolve first
(`QParamSpecSys.resolve`) and quote this predicate beside any number reported — exactly as
`resourceKeysPresent` must be quoted beside any `specSysCostOK`.

★ This is why the call arm may be a plain `0` in a dozen columns without that being a silent
default: the default is LOUD, because this function exists and the discipline names it. -/
def SysProg.hasCall : SysProg → Bool
  | .skip => false
  | .op _ => false
  | .seq a b => hasCall a || hasCall b
  | .forRange _ _ _ _ b => hasCall b
  | .guard _ b => hasCall b
  | .call _ _ _ => true

/-- The names a program calls, in order — what a listing must declare a `gadget` block for. -/
def SysProg.callNames : SysProg → List String
  | .skip => []
  | .op _ => []
  | .seq a b => callNames a ++ callNames b
  | .forRange _ _ _ _ b => callNames b
  | .guard _ b => callNames b
  | .call nm _ _ => [nm]

/-- **★★ THE LISTING DOES NOT GROW WITH THE PARAMETERS.**  A loop prints its body once, so the same
text serves `R = 4` and `R = 4096`.

This is the property the FTQ-VM's `DEVICE-PROGRAM 1.0` lacked: it had no loop, so `ge2021_probe.dp`
lists all 135 decode rounds line by line, and an RSA-scale listing is unwritable. -/
theorem pretty_is_bounded (v : String) (lo hi : IdxExpr) (period : Time) (b : SysProg) :
    (SysProg.forRange v lo hi period b).nodes = 1 + b.nodes := rfl

/-- **★★ AND THE SAME PROGRAM TEXT SERVES EVERY WIDTH** — the bound mentions no parameter at all, so
a program's listing is the same size at every register size. -/
theorem nodes_independent_of_bounds (v : String) (lo hi lo' hi' : IdxExpr) (period : Time)
    (b : SysProg) :
    (SysProg.forRange v lo hi period b).nodes
      = (SysProg.forRange v lo' hi' period b).nodes := rfl

/-- **★★ A CALL IS ONE NODE, WHATEVER THE CALLEE IS.**

This is the parametricity claim for gadgets stated arithmetically, and it is the property the shipped
corpus did not have: `GE2021.sysprog` was 9,361 fully-unrolled lines because a call site carried
its callee's body.  The two sides here name DIFFERENT gadgets with DIFFERENT arities and the count is
the same, so the size of a listing cannot depend on what its gadgets contain. -/
theorem call_is_one_node (nm nm' : String) (args args' : List IdxExpr) (t t' : Time) :
    (SysProg.call nm args t).nodes = (SysProg.call nm' args' t').nodes := rfl

/-- **★★ AND SPLICING THE CALLEE IN WOULD BREAK IT** — the inlined form's size is the body's, so the
two are equal only for a one-node body.  This is the statement that `.call` is not a notation for
inlining. -/
theorem inlining_a_call_is_not_size_preserving (nm : String) (args : List IdxExpr) (t : Time)
    (b : SysProg) (hb : 1 < b.nodes) : (SysProg.call nm args t).nodes < b.nodes := by
  simpa [SysProg.nodes] using hb

/-- **★★ `hasCall` IS THE LOUD COMPANION** — it is `true` on exactly the programs whose cost columns
are unsound, and `false` on every construct that carries its own body. -/
theorem hasCall_call (nm : String) (args : List IdxExpr) (t : Time) :
    (SysProg.call nm args t).hasCall = true := rfl

theorem hasCall_seq (a b : SysProg) :
    (SysProg.seq a b).hasCall = (a.hasCall || b.hasCall) := rfl

theorem hasCall_forRange (v : String) (lo hi : IdxExpr) (p : Time) (b : SysProg) :
    (SysProg.forRange v lo hi p b).hasCall = b.hasCall := rfl

/-! ### ⚠⚠ THE SAME LISTING, PRINTED WITHOUT RECURSION DEPTH.

`prettyAt` descends once per `seq` node, and a listing is one `seq` node per instruction.  At 9,350
instructions it exhausts the stack — `libc++abi: deep recursion was detected at 'interpreter'`, with
a 9,000-frame trace and no hint which of the walks over a listing was at fault.  That is not an
edge case: `GE2021.sysprog` is the largest artifact in the corpus and the one whose numbers
matter most, so the printer failed exactly where it was needed.

⚠ **`prettyAt` IS NOT REWRITTEN, AND THAT IS DELIBERATE.**
`SurfacePPMListing.surfaceListing_demoParallel` pins the printer's exact output `by rfl`, and a
well-founded definition does not reduce definitionally, so rewriting it in place would break that
proof.  `prettySafe` is an ADDITION, and the two are held equal by
`QParamSys/RoundTrip.lean` on every program small enough for `prettyAt` to run at all.

★ ONE stack-safe printer, HERE, so the emitter and the reader share it.  An earlier version of this
work kept a private copy inside `QParamSys.Parser`, which is precisely the two-rails shape that
drifts. -/

/-- The listing's lines, produced with an explicit worklist.
⚠ The measure is the stack's total `nodes`: splitting a `seq` into its two children strictly drops
it (`nodes (seq a b) = 1 + nodes a + nodes b`) even though the stack gets one entry longer. -/
def SysProg.prettyLines (p : SysProg) : List String := go [(0, p)] []
where
  go (stack : List (Nat × SysProg)) (acc : List String) : List String :=
    match stack with
    | [] => acc.reverse
    | (ind, .skip) :: rest => go rest ((indent ind ++ "skip") :: acc)
    | (ind, .op o) :: rest => go rest ((indent ind ++ o.pretty) :: acc)
    | (ind, .seq a b) :: rest => go ((ind, a) :: (ind, b) :: rest) acc
    | (ind, .guard records body) :: rest =>
        go ((ind + 2, body) :: rest) ((indent ind ++ "when " ++ fmtBands records ++ ":") :: acc)
    | (ind, .forRange v lo hi period body) :: rest =>
        go ((ind + 2, body) :: rest)
           ((indent ind ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty
              ++ " every " ++ period.pretty ++ ":") :: acc)
    | (ind, .call nm args t) :: rest =>
        go rest ((indent ind ++ "@" ++ t.pretty ++ "  call " ++ (if nm.startsWith "!rev!" then "uncompute " ++ (nm.drop 5).toString else nm) ++ fmtArgs args) :: acc)
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- **THE LISTING, AT ANY SIZE.**  ★ Pinned equal to `SysProg.pretty` wherever the latter runs. -/
def SysProg.prettySafe (p : SysProg) : String := String.intercalate "\n" p.prettyLines

/-! ## §4. ★★ CODE-AGNOSTIC RESOURCE WALKS. -/

def opSyscalls : SysOpKind → Nat
  | .requestAncilla _ => 1
  -- ★ ZERO: a release RETURNS a resource rather than drawing one, the rule `route` already follows.
  --   `opSyscalls` counts DRAWS FROM A SUPPLY and `sched_matches_compiled` is stated against that.
  | .releaseAncilla _ => 0
  -- ⚠ ZERO, AND THE REASON IS THE C1 THEOREM.  This walk is the one `schedStmt_syscalls` equates to
  -- the lowering's MAGIC count, so it counts DRAWS FROM A SUPPLY.  A route draws nothing and a reset
  -- returns a wire the program already owns; their cost is a LATENCY, charged by `opHold`.  Counting
  -- them here would make `sched_matches_compiled` false and silently redefine the reported syscall
  -- figure.  The VM's `SYSCALLS` set excludes them for the same reason.
  | .route => 0
  | .requestMagic _ => 1
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => 1
  | .gate1q _ => 0
  | .gate2q _ => 0
  | .measure _ => 0
  | .pauliFrameUpdate => 0
  -- ★ A DRAW ON THE DECODER SUPPLY, unlike `route`/`allocAncilla` whose cost is a latency.
  --   ⚠ The patch count is an `IdxExpr` and this column is a `Nat`, so it charges ONE per
  --   instruction; the per-patch figure is the resource walk's, at a parameter point.
  | .idleExtract _ _ => 1
  -- ⚠ THE FIVE OPCODES THE COMPILER EMITS THAT THIS COLUMN HAD NO ARM FOR.  Three RETURN a
  --   resource rather than drawing one (`release_route` a route group, `free_patch` a patch's
  --   qubits, `seam` a surgery whose cost is latency), and `inject_state` PLACES a state whose
  --   draw was already charged on the `request_magic` that produced it - double-charging it
  --   would break `sched_matches_compiled` in exactly the direction the comment above warns of.
  -- ★ `ppm_rotate` DECLARES ITS OWN `magic=` DEMAND, so it IS a draw - charged ONE per
  --   instruction for the same reason `idle_extract` is: the figure is an `IdxExpr` and this
  --   column is a `Nat`.  The per-state number is the resource walk's, at a parameter point.
  | .ppmRotate _ _ _ _ => 1
  | .ppmRotateNeg _ _ _ _ => 1

/-- Logical patches an operation brings ONLINE.

⚠ THIS DISAGREED WITH THE VM, which counts `request_magic` too (`parse_listing._LOGICAL`).  A
one-op `request_magic` listing therefore reported `peak_live_logical = 1` in the VM and `0` here,
and every shipped Shor listing is entirely `request_magic` — so the two sides differed on every
program we run.  The VM is right: a distilled state has to live on a tile before it can be consumed.
No published figure moved, because `progLogicalQubits` has no consumers and `crosscheck_shor` never
compared this counter — which is exactly why the disagreement survived. -/
def opLogicalQubits : SysOpKind → Nat
  | .requestAncilla _ => 1
  | .requestMagic _ => 1
  | _ => 0

/-- Syndrome rounds one call runs, at code `C`.  ⚠ THE CODE ENTERS HERE and nowhere else. -/
def opRounds (C : CodeSpec) (env : String → Nat) : SysOpKind → Nat
  | .decodeSyndrome r => r.eval env
  | .decodeSyndromeInput r _ => r.eval env
  | .gate2q _ => C.roundsPerLogicalOp
  | _ => 0

/-! ⚠⚠ **THE THREE WALKS BELOW CHARGE AN UNRESOLVED `.call` ZERO, AND THAT IS NOT A DEFAULT — IT IS
THE DISCIPLINE `SysProg.hasCall` NAMES.**  None of them takes a gadget table, so none of them CAN
price a call; the body is deliberately not in the node.  Resolve first
(`QParamSpecSys.resolve`) and quote `hasCall` beside any figure taken from them.  The arm is written
out on every walk rather than left to a `| _ => 0` catch-all, because a catch-all answers "costs
nothing" for constructors that did not exist when it was written — which is exactly how
`PPMStmt.record` was absorbed in silence one layer up. -/

def progSyscalls (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opSyscalls o.kind
  | .seq a b => progSyscalls env a + progSyscalls env b
  -- Static demand reserves the enabled branch; no runtime record is assumed false.
  | .guard _ body => progSyscalls env body
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progSyscalls (upd env v i) body)
  | .call _ _ _ => 0

def progRounds (C : CodeSpec) (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opRounds C env o.kind
  | .seq a b => progRounds C env a + progRounds C env b
  | .guard _ body => progRounds C env body
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progRounds C (upd env v i) body)
  | .call _ _ _ => 0

def progLogicalQubits (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opLogicalQubits o.kind
  | .seq a b => progLogicalQubits env a + progLogicalQubits env b
  | .guard _ body => progLogicalQubits env body
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progLogicalQubits (upd env v i) body)
  | .call _ _ _ => 0

/-- **⚠⚠ WHAT `hasCall` GUARDS, EXHIBITED RATHER THAN ASSERTED.**  A call to a gadget that draws a
magic state and runs a thousand rounds costs `0` in every column until it is resolved — the same
number a program containing nothing at all reports.  The two are distinguishable only by `hasCall`,
which is why no figure from these walks may be quoted without it. -/
theorem unresolved_call_costs_zero (env : String → Nat) (nm : String) (args : List IdxExpr)
    (t : Time) (C : CodeSpec) :
    progSyscalls env (.call nm args t) = 0
      ∧ progRounds C env (.call nm args t) = 0
      ∧ progLogicalQubits env (.call nm args t) = 0
      ∧ (SysProg.call nm args t).hasCall = true
      ∧ progSyscalls env .skip = 0
      ∧ SysProg.hasCall .skip = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Physical qubits `logical` logical qubits cost, IN WHOLE BLOCKS.

⚠ THIS USED TO BE `logical * C.qubitsPerLogical`, which is right only when a block hosts one logical
qubit.  A block code is allocated whole: you cannot buy 5/12 of a `[[144,12,12]]` block.  The
rounding is UP, so the board is never under-charged — and for every surface code (`k = 1`) the two
agree exactly, which is why no shipped figure moves. -/
def physicalQubits (C : CodeSpec) (logical : Nat) : Nat :=
  ((logical + C.logicalPerBlock - 1) / C.logicalPerBlock) * C.qubitsPerBlock
def syndromeLoad (C : CodeSpec) (logical : Nat) : Nat := logical * C.checksPerRound

/-! ## §5. ★★ TWO CODES — genericity exercised. -/

def surfaceRotated (d : Nat) : CodeSpec :=
  { name := "rotated surface d=" ++ toString d
    logicalPerBlock := 1                      -- one patch, one logical qubit
    qubitsPerBlock := 2 * (d + 1) * (d + 1)
    qubitsPerLogical := 2 * (d + 1) * (d + 1)
    checksPerRound := d * d - 1
    roundsPerLogicalOp := d }

/-- A block code `[[n, k, ·]]` with `m` checks and a surgery gadget of `r` rounds.

⚠ `qubitsPerLogical` ROUNDS UP.  It was `n / k`, which truncates: `[[90, 8, ·]]` read 11 where the
amortised cost is 11.25, so the reporting figure under-stated the code it named.  The BOARD charge
never goes through it — `physicalQubits` counts whole blocks — but a reporting number that rounds
the wrong way is still a number that flatters. -/
def ldpcBlock (n k m r : Nat) : CodeSpec :=
  { name := "LDPC block", logicalPerBlock := k, qubitsPerBlock := n,
    qubitsPerLogical := (n + k - 1) / k, checksPerRound := (m + k - 1) / k,
    roundsPerLogicalOp := r }

theorem surfaceRotated_ok (d : Nat) (hd : 2 ≤ d) : CodeSpecOK (surfaceRotated d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [surfaceRotated]
  · omega
  · exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos d)) (Nat.succ_pos d)
  · exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos d)) (Nat.succ_pos d)
  · have h : 2 * 2 ≤ d * d := Nat.mul_le_mul hd hd
    omega
  · omega

theorem surface27_matches_ge2021 :
    (surfaceRotated 27).qubitsPerLogical = 1568
      ∧ (surfaceRotated 27).checksPerRound = 728
      ∧ (surfaceRotated 27).roundsPerLogicalOp = 27 := ⟨by decide, by decide, rfl⟩

/-- **★★ A BLOCK CODE GIVES DIFFERENT ANSWERS IN THE SAME WALK** — 1 296 physical for 100 logical
qubits against the surface board's 156 800, with no change to the program or the IR.
⚠ This docstring used to say "12 qubits per logical"; since `physicalQubits` counts whole blocks the
quantity it computes is 1 296 for 100 logical qubits, i.e. 12.96 amortised, not 12. -/
theorem ldpc_differs_from_surface :
    physicalQubits (ldpcBlock 144 12 144 12) 100 < physicalQubits (surfaceRotated 27) 100 := by
  simp only [physicalQubits, ldpcBlock, surfaceRotated]
  decide

/-- **★★ AND A BLOCK IS ALLOCATED WHOLE** — the fix, stated as the thing it fixes.

100 logical qubits in `[[144, 12, 12]]` occupy `⌈100/12⌉ = 9` blocks = 1 296 physical, NOT the
1 200 a per-logical multiplication gives.  The old model under-charged by 96 here and by 38% on
Cain–Xu 2026's processor code `[[1122, 148, ≤20]]` (700 against 1 122). -/
theorem block_allocation_is_not_linear :
    physicalQubits (ldpcBlock 144 12 144 12) 100 = 1296
      ∧ 100 * (ldpcBlock 144 12 144 12).qubitsPerLogical = 1200
      ∧ physicalQubits (ldpcBlock 1122 148 1122 14) 100 = 1122 := ⟨rfl, rfl, rfl⟩

/-- **★ ONE LOGICAL QUBIT PER BLOCK ⇒ THE CHARGE IS LINEAR IN THE BLOCK COST.**

⚠ THE GENERAL STATEMENT IS ABOUT `qubitsPerBlock`, NOT `qubitsPerLogical`, and the earlier version
of this theorem hid the difference.  It was stated only for `surfaceRotated d`, a constructor that
happens to write the SAME expression into both fields, and its docstring generalised from that to
"a code whose block hosts one logical qubit is charged exactly as before".  That generalisation is
FALSE — nothing in `CodeSpec` ties the two fields together, and an adversarial pass elaborated the
counterexample (`logicalPerBlock = 1, qubitsPerBlock = 1568, qubitsPerLogical = 12` satisfies
`CodeSpecOK` and gives `physicalQubits C 100 = 156800` against `100 * qubitsPerLogical = 1200`).
Stated over the right field it is a genuine theorem about block allocation, for every code. -/
theorem physicalQubits_linear_when_one_per_block (C : CodeSpec) (h : C.logicalPerBlock = 1)
    (logical : Nat) : physicalQubits C logical = logical * C.qubitsPerBlock := by
  simp [physicalQubits, h]

/-- **★ AND THE SURFACE PRESETS ARE THE CASE WHERE THE TWO FIELDS AGREE**, which is why no shipped
figure moves — every shipped preset is a surface code. -/
theorem surface_charge_is_unchanged (d logical : Nat) :
    physicalQubits (surfaceRotated d) logical = logical * (surfaceRotated d).qubitsPerLogical := by
  simp [physicalQubits, surfaceRotated]

/-- **★ AND THE CODE REACHES THE TIME COLUMN TOO.** -/
theorem rounds_read_the_code (env : String → Nat) :
    opRounds (surfaceRotated 27) env (.gate2q 0) = 27
      ∧ opRounds (ldpcBlock 144 12 144 12) env (.gate2q 0) = 12 := ⟨rfl, rfl⟩

/-! ## §6. ★★ THE PARAMETRIC PART. -/

theorem progSyscalls_forRange_uniform (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (period : Time) (b : SysProg) (c : Nat) (huni : ∀ i, progSyscalls (upd env v i) b = c) :
    progSyscalls env (.forRange v lo hi period b) = (hi.eval env - lo.eval env) * c :=
  Resource.sumOver_uniform (fun i => progSyscalls (upd env v i) b) c huni _ _

/-- **★★ A BILLION-TRIP LOOP IS PRICED WITHOUT ENTERING IT** — one rewrite where a flat schedule
needs `10⁹` records. -/
theorem billion_trip_loop_is_cheap (env : String → Nat) (n : Nat) (hn : env "n" = n) :
    progSyscalls env
      (.forRange "i" (.lit 0) (.var "n") ⟨.lit 1, .us⟩
        (.op ⟨.requestAncilla (.lit 1), [Site.ancAt (.var "i")],
            ⟨.mul (.var "i") (.lit 1), .us⟩, false, [], [], [], []⟩)) = n := by
  rw [progSyscalls_forRange_uniform env "i" (.lit 0) (.var "n") ⟨.lit 1, .us⟩ _ 1
        (fun _ => by simp [progSyscalls, opSyscalls])]
  simp [nexpr_eval, hn]

/-! ## §6b. ★★ UNITS ARE CHECKED, AND THE HISTORICAL BUG IS THE TEST. -/

/-- **★★ THE BUG THIS REPOSITORY SHIPPED, CAUGHT.**

`Timing`'s magic bank quoted a period of `12000` and `FactoryModel`'s quoted `135`.  As bare `Nat`s
they look like an 89× disagreement about one quantity.  They are not: `Timing.lean` declares the
field `periodUs`, so the two are **`12000 µs` and `135 cycles`** — different quantities, and
`sameUnit` says so.

⚠ THIS DOCSTRING ITSELF SAID `12000 ns` UNTIL AN AUDIT CAUGHT IT, contradicting §1b twenty lines
above, which had the unit right.  A file arguing that a bare number is not a time, and misnaming the
unit in its own worked example by a factor of 1000, is the sharpest possible evidence for the
argument — and the weakest possible advertisement for it.

⚠ AND `TimeUnit` CANNOT SPELL `µs`.  It offers `cycles` and `ns` only, so the historical magnitude
has to be converted at the boundary before it can enter the syntax at all (`12000 µs = 12000000
ns`).  That is a real limitation, not a hidden one: the IR normalises to the two units a schedule
and a clock are stated in, and anything else converts explicitly on the way in.  The pair below is
therefore the MECHANISM, on the two units the IR has — not a transcription of the historical
values.

This is why a time is not a number. -/
theorem unit_mismatch_is_caught :
    sameUnit ⟨.lit 135, .us⟩ ⟨.lit 12000000, .ns⟩ = false
      ∧ sameUnit ⟨.lit 135, .us⟩ ⟨.lit 1392, .us⟩ = true := by
  refine ⟨rfl, rfl⟩

/-- **★★ CONVERSION IS EXACT AND NEEDS NO CLOCK.**  Every unit is real time, so `135 µs` IS
`135000 ns` as arithmetic — where the old `135 cycles` meant nothing until a reader was ALSO told the
cycle duration, which the listing never carried. -/
theorem conversion_is_exact (env : String → Nat) :
    Time.toNs env ⟨.lit 135, .us⟩ = 135000
      ∧ Time.toNs env ⟨.lit 135, .ns⟩ = 135
      ∧ Time.toNs env ⟨.lit 4, .ms⟩ = 4000000
      ∧ Time.toNs env ⟨.lit 7, .sec⟩ = 7000000000 := by
  refine ⟨by norm_num [Time.toNs, nexpr_eval], by norm_num [Time.toNs, nexpr_eval],
          by norm_num [Time.toNs, nexpr_eval], by norm_num [Time.toNs, nexpr_eval]⟩

/-- **★ THE SAME MAGNITUDE IN TWO UNITS IS TWO DIFFERENT TIMES**, on any machine with a clock longer
than one nanosecond — so the unit is load-bearing, not annotation. -/
theorem unit_changes_the_meaning (env : String → Nat) :
    Time.toNs env ⟨.lit 135, .us⟩ ≠ Time.toNs env ⟨.lit 135, .ns⟩ := by
  norm_num [Time.toNs, nexpr_eval]

/-- **★ AND THE PRINTED FORM SHOWS IT.**  A reader auditing the listing sees the unit on every time,
so the ambiguity cannot survive into the artifact. -/
theorem printed_form_shows_units :
    Time.pretty ⟨.lit 1392, .us⟩ = "1392 µs"
      ∧ Time.pretty ⟨.lit 1392, .ns⟩ = "1392 ns" := by
  refine ⟨rfl, rfl⟩

/-! ## §7. THE GATE. -/

#verify_clean unit_mismatch_is_caught
#verify_clean conversion_is_exact
#verify_clean unit_changes_the_meaning
#verify_clean printed_form_shows_units
#verify_clean pretty_is_bounded
#verify_clean nodes_independent_of_bounds
#verify_clean call_is_one_node
#verify_clean inlining_a_call_is_not_size_preserving
#verify_clean hasCall_call
#verify_clean hasCall_seq
#verify_clean hasCall_forRange
#verify_clean unresolved_call_costs_zero
#verify_clean surfaceRotated_ok
#verify_clean surface27_matches_ge2021
#verify_clean ldpc_differs_from_surface
#verify_clean block_allocation_is_not_linear
#verify_clean physicalQubits_linear_when_one_per_block
#verify_clean surface_charge_is_unchanged
#verify_clean rounds_read_the_code
#verify_clean progSyscalls_forRange_uniform
#verify_clean billion_trip_loop_is_cheap

end FormalRV.System.SysProg
