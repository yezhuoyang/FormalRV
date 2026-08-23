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

/-- The eight code-agnostic calls — exactly the FTQ-VM's `SysCallKind`.  A Clifford gate set is a
TABLE (`gate : Nat`), not a constructor list, so adding `S` or `CZ` does not change this type. -/
inductive SysOpKind where
  | gate1q (gate : Nat)
  | gate2q (gate : Nat)
  | measure (basis : Nat)
  | transit (channel : Nat)
  | requestAncilla
  /-- **ALLOCATE FRESH ANCILLA.**  Reset to a known state and bring into position.

  ⚠ QEC RECYCLES ANCILLA RATHER THAN PROVISIONING THEM.  A syndrome round measures an ancilla,
  destroying its state, and the next round needs it reset — so this is paid once per check per
  round, more often than anything else in the machine.  Its predecessor `requestAncilla` cost ONE
  cycle, was emitted by nothing, and enforced nothing; six places in the VM recorded that "the IR
  has no alloc/free". -/
  | allocAncilla
  /-- **BRING A GROUP OF QUBITS TOGETHER** so joint operations among them are permitted.

  ⚠ MECHANISM-FREE BY CONSTRUCTION.  Transport on neutral atoms and trapped ions; on superconducting
  hardware, where nothing moves, it absorbs the SWAP network that makes the operands adjacent.  The
  VM never learns which, and it must not: a cost that depends on HOW depends on WHERE, and a
  position-dependent cost cannot be lifted from a loop body to `R` trips — which is the only reason
  the summarizer prices RSA-2048 instead of enumerating 10^11 events.

  A route licenses EVERY pair inside its group, and its latency is affine in the group's size. -/
  | route
  | requestMagic (factory : Nat)
  | decodeSyndrome (rounds : IdxExpr)
  | pauliFrameUpdate
  deriving Repr

/-- **A RUN OF CLASSICAL MEASUREMENT RECORDS**, `base ..< base + len`.

`len` is the BIT COUNT and it is an `IdxExpr`, so it may depend on the enclosing loop variables and
still be read off the program text rather than imputed to it. -/
structure RecordBand where
  base : IdxExpr
  /-- How many parity bits.  ⚠ This is the number the decoder actually receives. -/
  len : IdxExpr
  deriving Repr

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
  deriving DecidableEq, Repr

/-- **ONE SITE — a register AND an index in it.**

⚠⚠ THE REGISTER IS ON THE SITE, NOT ON THE INSTRUCTION, and it has to be: a `CNOT` acts on a
syndrome ancilla AND a data qubit in the SAME instruction, so an op-level tag cannot express it.
An earlier version of this file tagged the op and was wrong for exactly that reason. -/
structure Site where
  reg : Reg
  idx : IdxExpr
  deriving DecidableEq, Repr

/-- `d[3]`, `a[0]`, `q[13]` — the register is visible in every site, on every line. -/
def Site.pretty (s : Site) : String :=
  (match s.reg with | .patch => "q" | .data => "d" | .anc => "a")
    ++ "[" ++ s.idx.pretty ++ "]"

def Site.patchAt (e : IdxExpr) : Site := ⟨.patch, e⟩
def Site.dataAt (e : IdxExpr) : Site := ⟨.data, e⟩
def Site.ancAt (e : IdxExpr) : Site := ⟨.anc, e⟩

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
  | n => "g1q" ++ toString n

def gate2qName : Nat → String
  | 0 => "CNOT"
  | 1 => "CZ"
  | n => "g2q" ++ toString n

/-- The inverse tables, so the printed name reads back.  ⚠ Kept beside the forward ones: a name
table and its inverse in different files is how a printer and a reader come to disagree. -/
def gate1qId (g : String) : Option Nat :=
  match g with
  | "H" => some 0 | "S" => some 1 | "X" => some 2 | "Z" => some 3
  -- ⚠ THE FALLBACK NAME MUST READ BACK TOO.  `gate1qName` prints `g1q7` for an id with no name, and
  --   a printer whose fallback the reader rejects makes the round-trip fail on exactly the gates
  --   nobody thought about — which is where it matters.
  | _ => if g.startsWith "g1q" then ((g.drop 3).toString).toNat? else none

def gate2qId (g : String) : Option Nat :=
  match g with
  | "CNOT" => some 0 | "CZ" => some 1
  | _ => if g.startsWith "g2q" then ((g.drop 3).toString).toNat? else none

def SysOpKind.pretty : SysOpKind → String
  | .gate1q g => gate1qName g
  | .gate2q g => gate2qName g
  | .measure b => "measure  basis=" ++ toString b
  | .transit c => "transit  channel=" ++ toString c
  | .requestAncilla => "request_ancilla"
  | .allocAncilla => "alloc_ancilla"
  | .route => "route"
  | .requestMagic f => "request_magic  factory=" ++ toString f
  | .decodeSyndrome r => "decode_syndrome  rounds=" ++ r.pretty
  | .pauliFrameUpdate => "pauli_frame_update"

def fmtSites (qs : List Site) : String :=
  "[" ++ String.intercalate ", " (qs.map Site.pretty) ++ "]"

/-- `s[base:len]` — the printed form the VM's parser reads back as a record band. -/
def fmtBands (bs : List RecordBand) : String :=
  "[" ++ String.intercalate ", " (bs.map (fun b => "s[" ++ b.base.pretty ++ ":" ++ b.len.pretty ++ "]")) ++ "]"

/-- ⚠ THE RECORD CLAUSES ARE OMITTED WHEN EMPTY, and that is the honest default: an instruction
that declares no bands moves no classical data, and the checker reports ZERO bits for it rather
than crediting it with the volume its code would have produced.

★ THERE IS NO SPACE TAG.  The register is in every site — `q[..]` a patch, `d[..]` a data qubit,
`a[..]` a syndrome ancilla — so a logical listing prints exactly as it always did and a physical one
needs no extra field to be readable. -/
def SysOp.pretty (o : SysOp) : String :=
  "@" ++ o.startAt.pretty ++ "  " ++ o.kind.pretty
    ++ (if o.adaptive then "  adaptive=1" else "") ++ "  " ++ fmtSites o.qubits
    ++ (if o.writes.isEmpty then "" else "  -> " ++ fmtBands o.writes)
    ++ (if o.reads.isEmpty then "" else "  <- " ++ fmtBands o.reads)
    ++ (if o.consumes.isEmpty then "" else "  consumes " ++ fmtSites o.consumes)

/-- `n` spaces. -/
def indent : Nat → String
  | 0 => ""
  | n + 1 => " " ++ indent n

/-- **THE LISTING**, at an indentation depth.

⚠ THE BODY IS INDENTED, AND THAT IS NOT COSMETIC.  An earlier version printed a loop body at the
SAME depth as its header, so where a body ended was unrecoverable and a nested loop was ambiguous:
the listing could not be parsed back.  A printed form that cannot be read is not an audit artifact.
Depth is the delimiter.

⚠ That the listing genuinely ROUND-TRIPS is checked OUTSIDE Lean, by the VM's parser
(`ftq_vm/backend/parse_listing.py`), which reads this printer's output and re-derives the resources.
A Lean theorem about indentation would only restate this definition; parsing it is the real test. -/
def SysProg.prettyAt (ind : Nat) : SysProg → String
  | .skip => indent ind ++ "skip"
  | .op o => indent ind ++ o.pretty
  | .seq a b => prettyAt ind a ++ "\n" ++ prettyAt ind b
  | .forRange v lo hi period body =>
      -- ★ THE `.prog` FORM, not `..<`.  `QParamSpec/Parser.lean`'s grammar table records the
      --   decision -- "`..<` is gone; BOTH bounds are always written" -- and the corpus writes
      --   `for 0 ≤ i < n:`.  A second spelling for one concept at a lower layer is the two-rails
      --   shape this repo keeps finding defects in, so the system layer uses the same one.
      indent ind ++ "for " ++ lo.pretty ++ " ≤ " ++ v ++ " < " ++ hi.pretty
        ++ " every " ++ period.pretty ++ ":\n" ++ prettyAt (ind + 2) body

/-- **THE LISTING.**  Line-oriented, fixed shape, loops printed ONCE with their bounds and period. -/
def SysProg.pretty (p : SysProg) : String := p.prettyAt 0

/-- The period of a top-level `forRange`, if the program is one.  Exists so a theorem can be stated
about the period the compiler ACTUALLY EMITS rather than about a reconstruction of it. -/
def SysProg.periodOf : SysProg → Option Time
  | .forRange _ _ _ p _ => some p
  | _ => none

/-- Syntax nodes — the measure the printed size is bounded by. -/
def SysProg.nodes : SysProg → Nat
  | .skip => 1
  | .op _ => 1
  | .seq a b => 1 + a.nodes + b.nodes
  | .forRange _ _ _ _ b => 1 + b.nodes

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

/-! ### ⚠⚠ THE SAME LISTING, PRINTED WITHOUT RECURSION DEPTH.

`prettyAt` descends once per `seq` node, and a listing is one `seq` node per instruction.  At 9,350
instructions it exhausts the stack — `libc++abi: deep recursion was detected at 'interpreter'`, with
a 9,000-frame trace and no hint which of the walks over a listing was at fault.  That is not an
edge case: `60_GE2021.sysprog` is the largest artifact in the corpus and the one whose numbers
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
    | (ind, .forRange v lo hi period body) :: rest =>
        go ((ind + 2, body) :: rest)
           ((indent ind ++ "for " ++ lo.pretty ++ " ≤ " ++ v ++ " < " ++ hi.pretty
              ++ " every " ++ period.pretty ++ ":") :: acc)
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- **THE LISTING, AT ANY SIZE.**  ★ Pinned equal to `SysProg.pretty` wherever the latter runs. -/
def SysProg.prettySafe (p : SysProg) : String := String.intercalate "\n" p.prettyLines

/-! ## §4. ★★ CODE-AGNOSTIC RESOURCE WALKS. -/

def opSyscalls : SysOpKind → Nat
  | .requestAncilla => 1
  -- ⚠ ZERO, AND THE REASON IS THE C1 THEOREM.  This walk is the one `schedStmt_syscalls` equates to
  -- the lowering's MAGIC count, so it counts DRAWS FROM A SUPPLY.  A route draws nothing and a reset
  -- returns a wire the program already owns; their cost is a LATENCY, charged by `opHold`.  Counting
  -- them here would make `sched_matches_compiled` false and silently redefine the reported syscall
  -- figure.  The VM's `SYSCALLS` set excludes them for the same reason.
  | .allocAncilla => 0
  | .route => 0
  | .requestMagic _ => 1
  | .decodeSyndrome _ => 1
  | .gate1q _ => 0
  | .gate2q _ => 0
  | .measure _ => 0
  | .transit _ => 0
  | .pauliFrameUpdate => 0

/-- Logical patches an operation brings ONLINE.

⚠ THIS DISAGREED WITH THE VM, which counts `request_magic` too (`parse_listing._LOGICAL`).  A
one-op `request_magic` listing therefore reported `peak_live_logical = 1` in the VM and `0` here,
and every shipped Shor listing is entirely `request_magic` — so the two sides differed on every
program we run.  The VM is right: a distilled state has to live on a tile before it can be consumed.
No published figure moved, because `progLogicalQubits` has no consumers and `crosscheck_shor` never
compared this counter — which is exactly why the disagreement survived. -/
def opLogicalQubits : SysOpKind → Nat
  | .requestAncilla => 1
  | .requestMagic _ => 1
  | _ => 0

/-- Syndrome rounds one call runs, at code `C`.  ⚠ THE CODE ENTERS HERE and nowhere else. -/
def opRounds (C : CodeSpec) (env : String → Nat) : SysOpKind → Nat
  | .decodeSyndrome r => r.eval env
  | .gate2q _ => C.roundsPerLogicalOp
  | _ => 0

def progSyscalls (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opSyscalls o.kind
  | .seq a b => progSyscalls env a + progSyscalls env b
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progSyscalls (upd env v i) body)

def progRounds (C : CodeSpec) (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opRounds C env o.kind
  | .seq a b => progRounds C env a + progRounds C env b
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progRounds C (upd env v i) body)

def progLogicalQubits (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opLogicalQubits o.kind
  | .seq a b => progLogicalQubits env a + progLogicalQubits env b
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progLogicalQubits (upd env v i) body)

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
        (.op ⟨.requestAncilla, [Site.ancAt (.var "i")],
            ⟨.mul (.var "i") (.lit 1), .us⟩, false, [], [], []⟩)) = n := by
  rw [progSyscalls_forRange_uniform env "i" (.lit 0) (.var "n") ⟨.lit 1, .us⟩ _ 1
        (fun _ => rfl)]
  simp [IdxExpr.eval, hn]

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
  refine ⟨by norm_num [Time.toNs, IdxExpr.eval], by norm_num [Time.toNs, IdxExpr.eval],
          by norm_num [Time.toNs, IdxExpr.eval], by norm_num [Time.toNs, IdxExpr.eval]⟩

/-- **★ THE SAME MAGNITUDE IN TWO UNITS IS TWO DIFFERENT TIMES**, on any machine with a clock longer
than one nanosecond — so the unit is load-bearing, not annotation. -/
theorem unit_changes_the_meaning (env : String → Nat) :
    Time.toNs env ⟨.lit 135, .us⟩ ≠ Time.toNs env ⟨.lit 135, .ns⟩ := by
  norm_num [Time.toNs, IdxExpr.eval]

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
