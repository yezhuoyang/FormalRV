import FormalRV.QEC.Kernel.Resource
import FormalRV.Verifier.ProofGate

/-!
# The timed parametric system IR `SysProg`

This module defines the fixed system IR: operations (`SysOp`, with kinds `SysOpKind`) over sites
(`Site`) of a code given as a parameter (`CodeSpec`), each naming its qubits and its start time as
an expression with a unit (`Time`, `TimeUnit`), while durations come from the machine at audit. It
defines the printed form (`SysProg.prettyLines`) that is audited, code-agnostic resource walks
(`progSyscalls`, `progRounds`, `physicalQubits`), and two codes, `surfaceRotated` and `ldpcBlock`,
to exercise genericity. Its checks include `billion_trip_loop_is_cheap` for parametric loops and
`unit_mismatch_is_caught` for time units.
-/

namespace FormalRV.System.SysProg

open FormalRV.Core
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. The code, as a parameter. -/

/-- **A QEC code, as a contract.**  Surface, QLDPC, colour — all instances.  No geometry: a block
costs qubits, emits checks and hosts `logicalPerBlock` logical qubits, and that is all a system
audit needs.

Qubits are allocated in whole blocks (`physicalQubits`), and one block holds `logicalPerBlock`
logical qubits. For a surface code a block is one patch with one logical qubit. For a high-rate code
the difference matters: 100 logical qubits in `[[1122, 148, ≤20]]`, the processor code of Cain–Xu
2026, need one block of 1 122 qubits, while 100 times the amortised cost `⌈1122/148⌉ = 8` gives
only 800. -/
structure CodeSpec where
  name : String
  /-- Logical qubits one block hosts — `k`.  `1` for a surface patch. -/
  logicalPerBlock : Nat
  /-- Physical qubits one block costs — `n`. -/
  qubitsPerBlock : Nat
  /-- Amortised physical cost of one logical qubit, `⌈n/k⌉`.  A reporting figure only: the board
  is charged in whole blocks by `physicalQubits`, never by multiplying this. -/
  qubitsPerLogical : Nat
  checksPerRound : Nat
  roundsPerLogicalOp : Nat

/-- The positive fields a code needs.

`physicalQubits` charges `qubitsPerBlock`, while `qubitsPerLogical` is only reported, so both must
be positive. With `qubitsPerBlock := 0` every register would cost no physical qubits. -/
structure CodeSpecOK (C : CodeSpec) : Prop where
  block_pos : 0 < C.logicalPerBlock
  block_qubits_pos : 0 < C.qubitsPerBlock
  qubits_pos : 0 < C.qubitsPerLogical
  checks_pos : 0 < C.checksPerRound
  rounds_pos : 0 < C.roundsPerLogicalOp

/-! ## §1b. Time carries its unit.

A period of `135` can mean microseconds or surface-code cycles, and without a unit nothing tells
which.

Every time in this syntax carries its unit, and the printed form shows it. -/

/-- The units of time in a system program, all of them real time.

The surface-code cycle is not a unit here. It belongs to the code, and a time in cycles means
nothing without the duration of a cycle. A compiler converts its cycle counts once, at the cycle
duration of the machine, which the header of a listing gives as `# cycle = …`. -/
inductive TimeUnit where
  | ns
  | us
  | ms
  | sec
  deriving DecidableEq, Repr

/-- The printed unit, separated from the magnitude by a space. -/
def TimeUnit.pretty : TimeUnit → String
  | .ns => "ns"
  | .us => "µs"
  | .ms => "ms"
  | .sec => "s"

/-- **A time.**  A parametric magnitude and its unit.  Neither is optional. -/
structure Time where
  value : IdxExpr
  unit : TimeUnit
  deriving Repr

def Time.pretty (t : Time) : String := t.value.pretty ++ " " ++ t.unit.pretty

/-- Two times are comparable only in the same unit. -/
def sameUnit (a b : Time) : Bool := a.unit == b.unit

/-- **Every unit in nanoseconds.**  Takes no cycle duration: every unit here is real time, so the
conversion is exact and machine-independent. -/
def Time.toNs (env : String → Nat) (t : Time) : Nat :=
  match t.unit with
  | .ns => t.value.eval env
  | .us => t.value.eval env * 1000
  | .ms => t.value.eval env * 1000000
  | .sec => t.value.eval env * 1000000000

/-! ## Resource returns, merges and injections at the system layer

No instruction returns a route or a patch: `peakLive` closes a site on `SysOp.consumes`, never on
an opcode, and a route's contribution to `peakOf wRoute` ends when its window closes.  A
lattice-surgery merge is a `route` over the merged patches.  A magic state's landing patch is a
site of its `request_magic`, so every magic state's occupancy reaches `peakLive` and
`siteExclusive`, as the VM counts `request_magic` as bringing a patch online. -/

/-- The kinds of system calls, which do not depend on the code.  Clifford gates are given by an id
(`gate : Nat`), so adding a gate does not change this type. -/
inductive SysOpKind where
  | gate1q (gate : Nat)
  | gate2q (gate : Nat)
  | measure (basis : Nat)
  /-- `request_ancilla count=E` — the count is part of the instruction.  A patch is a range
  of the one `ancilla` register, so `count` is what says how much of it this request takes;
  without it two allocations cannot be told apart from one. -/
  | requestAncilla (count : IdxExpr)
  /-- **`release_ancilla count=E ancilla[b]` — the ancilla is not used after this point.** It uses
  no qubits, no decoder and no magic state. It tells the checker when an ancilla stops being live,
  which `peakLive` needs, because a `measure` does not close every allocation.

  The compiler gives every ancilla a fresh index and never reuses one, so the end of its life cannot
  be derived from the opcodes.

  It takes no time: `QParamSpecSys.opHoldNs` is `0` for it.

  `count` is part of the instruction, exactly as for `requestAncilla`: a release names a range of
  the one `ancilla` register, and without the count two releases cannot be told apart from one. -/
  | releaseAncilla (count : IdxExpr)
  /-- **Bring a group of qubits together** so joint operations among them are permitted.

  The instruction does not say how. On neutral atoms and trapped ions it is transport, and on
  superconducting hardware it is the SWAP network that makes the operands adjacent. The cost does
  not depend on positions, because a cost that did could not be lifted from a loop body to all
  trips.

  A route licenses every pair inside its group, and its latency is affine in the group's size. -/
  | route
  /-- `ppm_rotate angle=pi/2^e magic=E rounds=E bits=E` — a Pauli-product rotation, with
  its factory demand, its time and its decoder load stated separately because a schedule
  needs all three. -/
  | ppmRotate (exp magic rounds bits : IdxExpr)
  /-- Negative rotation, retaining the emitted `-pi/2^e` angle. -/
  | ppmRotateNeg (exp magic rounds bits : IdxExpr)
  /-- `request_magic  state=|T>` — the factory delivers one distilled state onto the logical
  patch this instruction names.

  The field is the state, not a factory index.  A factory index is a placement, and nothing at
  this layer places anything: `route` is mechanism-free and an ancilla is drawn from an unbounded
  supply rather than assigned a cell; a magic draw is the same.  The supply is modelled as a count:
  `machine { factories: N }` against `peakOf wMagic`, compared by `machineFits`.  Both are
  index-blind (`wMagic` matches `.requestMagic _`), so a peak of 2 means two draws overlap in time.
  `state` is a code here and a name in the artifact (`|T>`, `|CCZ>`), as `basis` is. -/
  | requestMagic (state : Nat)
  | decodeSyndrome (rounds : IdxExpr)
  /-- One atomic decoder job with an explicit positive input-transfer interval, in ns.
  Compute follows transfer and takes the machine's decoder latency. -/
  | decodeSyndromeInput (rounds inputNs : IdxExpr)
  | pauliFrameUpdate
  /-- **Idle syndrome extraction — `patches` logical qubits, `rounds` rounds, one line.**

  A patch that holds data between operations is still measured every round and still occupies a
  decoder. This instruction states that load, which the explicit decodes of a listing do not
  include.

  It exists only at this layer. The QEC layer has no parallelism and writes `extract` only where a
  lattice-surgery step needs it. Here it is one instruction with a start time.

  `patches` is an `IdxExpr`, so one line covers `n` logical qubits for every `n`, and the size of
  the listing does not depend on the register width. -/
  | idleExtract (patches : IdxExpr) (rounds : IdxExpr)
  deriving Repr

/-- **Which classical register a band lives in.**

`syndrome[i]` holds what the decoder reads, and `c[i]` holds an outcome of the algorithm. The two
have separate index spaces, as in the `.qppm` layer, which writes `-> c[0]`. -/
inductive CReg where
  | syndrome
  | c
  deriving DecidableEq, Repr

def CReg.pretty : CReg → String
  | .syndrome => "syndrome"
  | .c        => "c"

/-- **A run of classical measurement records**, `base .. hi`, inclusive at both ends.

The second component is the last index, as a site run's is: the smaller index is on the left and
the larger on the right.  `[a:b]` is `a .. b`, ascending, everywhere in the artifact.

The last index is stored as written. An index computed as `base + len - 1` could print differently
from the source, and `#sys_roundtrip` compares texts. -/
structure RecordBand where
  base : IdxExpr
  /-- The last index of the run.  Equal to `base` for a one-bit band, which prints without a
  colon (`syndrome[7]`) — the same spelling a single site has, because it is the same thing. -/
  hi : IdxExpr
  /-- Last, with a default, so every existing `⟨base, hi⟩` still elaborates. -/
  reg : CReg := .syndrome
  deriving Repr

/-- How many parity bits the band holds — the number the decoder actually receives, and the one
every counting consumer wants.

The formula is `(hi + 1) - base`. With truncated subtraction, `(hi - base) + 1` would give `1` for
an empty band. -/
def RecordBand.lenOf (b : RecordBand) (env : String → Nat) : Nat :=
  (b.hi.eval env + 1) - b.base.eval env

/-- The register of a site.

Each register has its own index space starting at 0: patch `0` and data qubit `0` are different
objects. A `measure` of two patches is a lattice-surgery merge, while a `measure` of a data or
ancilla site acts on physical qubits. The register is stored in each `Site`, because one instruction
can name sites of different registers. -/
inductive Reg where
  /-- A logical code patch — one logical qubit, at some distance.  Printed `q[..]`.  A
  "measurement" on these is a lattice-surgery merge and its `d` rounds of extraction, held as an
  opaque duration. -/
  | patch
  /-- A physical data qubit of a code block.  Printed `d[..]`. -/
  | data
  /-- A physical syndrome ancilla.  Printed `a[..]`.

  Its index space is separate from that of the data qubits. -/
  | anc
  /-- A syndrome site.  Emitted by the compiler's `RSyn`; kept so a listing that
  names one is read rather than refused. -/
  | syn
  deriving DecidableEq, Repr

/-- **One site — a register and an index in it.**

The register is stored in the site and not in the instruction, because a `CNOT` can act on a
syndrome ancilla and a data qubit. -/
structure Site where
  reg : Reg
  idx : IdxExpr
  /-- The last index of a consecutive run, when the printer collapsed one.  Last, with a
  default, so every existing `⟨reg, idx⟩` still elaborates. -/
  hi : Option IdxExpr := none
  /-- **Which Pauli acts here** — `0` = X, `1` = Y, `2` = Z.

  A frame update is a Pauli product and the axis differs per factor.  The `.qec` writes
  `frame on c[0] Z[LogicData[0][0]] X[LogicData[1][0]]`; without a per-site axis, `Z ⊗ X` and
  `X ⊗ Z` print as the same text.  The axis is on the site, not on the op: an op-level field could
  not express `Z[a] X[b]` at all, the same argument that put the register on the site.  `none` for
  every other opcode's operands; a measurement's `basis` stays on the instruction because it has
  exactly one. -/
  pauli : Option Nat := none
  deriving DecidableEq, Repr

/-- `X` / `Y` / `Z`.  Unknown codes are not silently an `X`. -/
def pauliName : Nat → String
  | 0 => "X" | 1 => "Y" | 2 => "Z" | k => "?" ++ toString k

/-- Refuses an unrecognised letter rather than defaulting. -/
def pauliCode : String → Option Nat
  | "X" => some 0 | "Y" => some 1 | "Z" => some 2 | _ => none

/-- `data[3]`, `ancilla[0]`, `data[lo:hi]` — the register is spelled out on every line.

Each register has one name, spelled out, as in the compiler (`compiler/lib/syntax/sys/sys_ast.ml`,
`reg_pretty`).

A site may be a run.  `site_list_pretty` collapses a maximal consecutive run into
`reg[first:last]`, and the second endpoint is the last index.
A `RecordBand` stores its last index too (`RecordBand.hi`), so `[a:b]` is `a .. b` everywhere.

`.patch` prints as `data` because the compiler has no logical-patch register
(`sys_ast.ml`: *"`RPatch` has no construction site left … it prints as `data`"*).  Nothing
parsed from a `.sysprog` is ever `.patch`, so `Site.isPhysical` is trivially true on
every parsed listing — the `logical_ops`/`physical_ops` split is vacuous, not absent. -/
def Site.pretty (s : Site) : String :=
  -- Axis then operand, one space — the spelling `.qppm` (`frame X q[1]`) and `.qec`
  --   (`Z[LogicData[0][0]]`) already use.  One space, never two: two delimit the fields.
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

/-- One instruction: which qubits it uses and when it starts, both symbolic. The ownership check
needs `startAt`, since two instructions conflict only if they overlap in time. -/
structure SysOp where
  kind : SysOpKind
  /-- Explicitly named sites.  An instruction cannot ask for an arbitrary ancilla. Each site carries
  its register. -/
  qubits : List Site
  /-- When this operation starts.  Parametric, so a loop body can say `base + i·period`.
  The name is `startAt` because `at` is a Lean keyword. -/
  startAt : Time
  /-- **The measurement basis depends on a prior outcome.**  An adaptive operation cannot begin
  until the control system has collected, decoded and decided — GE2021's reaction time
  (main.tex:1818).  A non-adaptive one is Pauli-frame corrected: the previous outcome is folded
  into the classical frame (Gidney 2025, main.tex:1515) and it waits only for the wire.

  GE2021 distinguishes reaction-limited from distillation-limited schedules (main.tex:1829-1831).
  This field is needed to express the first kind. -/
  adaptive : Bool := false
  /-- **Classical measurement records this instruction produces**, as bands such as
  `syndrome[lo:hi]`.

  The listing states the syndrome bits, so the input of a decoder can be counted from the program. A
  figure reconstructed from machine parameters (`rounds × patches × checks_per_round`) would not
  depend on what the program does. -/
  writes : List RecordBand := []
  /-- Records this instruction consumes.  The decoder's input size is the total `len` of these
  bands: an instruction naming two records transmits two bits, at any code distance. -/
  reads : List RecordBand := []
  /-- **Qubits this instruction destroys**, named.

  This depends on the program and not on the opcode: a lattice-surgery merge consumes its ancilla
  and keeps its data patches, in one `measure`. -/
  consumes : List Site := []
  /-- The workspace this instruction uses while it runs, such as the qubits of a T factory. This can
  dominate the qubit count of a listing.

  It is separate from `qubits` because the result outlives the instruction and the workspace does
  not. -/
  work : List Site := []
  deriving Repr

/-- **A parametric system program.**

`forRange` carries a period: the stride between trips.  It is what makes the affine schedule
expressible, and `Schedule.body_fits_no_cross_trip_conflict` is the obligation it creates. -/
inductive SysProg where
  | skip
  | op (o : SysOp)
  | seq (a b : SysProg)
  /-- `for v in lo ..< hi every period do body` — the body is one block at any trip count. -/
  | forRange (v : String) (lo hi : IdxExpr) (period : Time) (body : SysProg)
  /-- Execute the body when every named runtime record band has true XOR parity. -/
  | guard (records : List RecordBand) (body : SysProg)
  /-- **`@t  call g(e₁, …, e_k)` — A call, by name, at a time.**

  The body is not in this node, as with `QECProg.call` one layer up. If the callee were copied to
  the call site, the size of the program would depend on its parameters.

  The call carries its own start time, and the times of the callee are relative to it, as the times
  in a loop body are relative to a trip. So a gadget can be called from several places.

  `QParamSpecSys.resolve` replaces a call by the body of its gadget, and the costs are taken after
  that. Every cost walk below counts zero for an unresolved call, so a figure is valid only when
  `hasCall` is `false`. -/
  | call (name : String) (args : List IdxExpr) (startAt : Time)
  deriving Repr

/-- **The four declared widths of a unit** — `[data: E, ancilla: E, c: E, syndrome: E]`.

The bracket comes before the formals, as `.prog` and `.qec` write it
(`gadget groverIterate[q: anc + n - 2](n, s, anc):`).

A check of index bounds needs these widths. -/
structure Totals where
  data     : IdxExpr := .lit 0
  ancilla  : IdxExpr := .lit 0
  c        : IdxExpr := .lit 0
  syndrome : IdxExpr := .lit 0
  deriving Repr, Inhabited, DecidableEq

def Totals.pretty (t : Totals) : String :=
  "[data: " ++ t.data.pretty ++ ", ancilla: " ++ t.ancilla.pretty
    ++ ", c: " ++ t.c.pretty ++ ", syndrome: " ++ t.syndrome.pretty ++ "]"

/-- **A gadget — a name, its formals, its declared span, and its body.**

The span is declared in the text, because a caller that places two calls one after the other must
know when the first one ends. `QParamSpecSys.gadgetSpansOK` checks it against the body.

The formals are plain index names. A `.qec` gadget also has register formals. They are not needed
here, because every site carries its register and a base is an ordinary `IdxExpr` argument. -/
structure SysGadget where
  name    : String
  formals : List String
  /-- How long one call occupies, in the caller's clock. -/
  span    : Time
  body    : SysProg
  /-- The four declared widths, when the unit declares them.  `none` means that there is no
  declaration, which is different from widths of zero. -/
  totals  : Option Totals := none
  deriving Repr

/-! ## §3. The printed form. -/

/-- **The Clifford gate table.**  The listing prints the name of the gate. Adding a gate changes
this function and not the IR. -/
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

/-- The inverse table, which reads the printed name back. -/
def gate1qId (g : String) : Option Nat :=
  match g with
  | "H" => some 0 | "S" => some 1 | "X" => some 2 | "Z" => some 3 | "Sdg" => some 4
  -- `gate1qName` prints an id without a name as `g1q7`, and this must read back too.
  | _ => if g.startsWith "g1q" then ((g.drop 3).toString).toNat? else none

def gate2qId (g : String) : Option Nat :=
  match g with
  | "CNOT" => some 0 | "CZ" => some 1 | "CY" => some 2
  | _ => if g.startsWith "g2q" then ((g.drop 3).toString).toNat? else none

/-- The printed name of a measurement basis: `0` is X, and every other code is Z. -/
def basisName : Nat -> String
  | 0 => "X"
  | _ => "Z"

def basisId : String -> Option Nat
  | "X" => some 0
  | "Z" => some 1
  | _   => none

/-- Which distilled state a `request_magic` delivers.  The spelling is the `.qec`'s own —
`1 magic |T> -> LogicalAncilla[6,7)` — so one name travels every layer. -/
def magicStateName : Nat → String
  | 0 => "|T>"
  | 1 => "|CCZ>"
  -- An unknown code is printed as such and not as `|T>`.
  | k => "|?" ++ toString k ++ ">"

/-- Read a state name back.  Total in the other direction only: an unrecognised name is
`none`, so the reader refuses rather than defaulting to `|T>`. -/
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

/-- A list of sites, separated by commas and without outer brackets. -/
def fmtSites (qs : List Site) : String :=
  String.intercalate ", " (qs.map Site.pretty)

/-- `syndrome[lo:hi]`, `c[lo:hi]`, `syndrome[i]` — a band names its register, and there are two.
    One colon, one meaning: `lo .. hi` inclusive, the same reading a site run has.  A one-bit
    band drops the colon, so it is spelled exactly like the single site it is. -/
def fmtBands (bs : List RecordBand) : String :=
  String.intercalate ", "
    (bs.map (fun b =>
      b.reg.pretty ++ "[" ++ b.base.pretty
        ++ (if b.hi == b.base then "" else ":" ++ b.hi.pretty) ++ "]"))

/-- The printed form of one instruction.

Empty record clauses are omitted. An instruction that declares no bands moves no classical data, and
the checker counts zero bits for it. -/
def SysOp.pretty (o : SysOp) : String :=
  "@" ++ o.startAt.pretty ++ " "
    ++ (if o.reads.isEmpty then "" else " " ++ fmtBands o.reads ++ " ->")
    -- An instruction that uses up a workspace puts its result on the left.
    ++ (if o.work.isEmpty || o.qubits.isEmpty then "" else " " ++ fmtSites o.qubits)
    ++ " " ++ o.kind.pretty
    ++ (if o.qubits.isEmpty || !o.work.isEmpty then "" else "  " ++ fmtSites o.qubits)
    ++ (if o.work.isEmpty then "" else "  with " ++ fmtSites o.work)
    ++ (if o.writes.isEmpty then "" else "  -> " ++ fmtBands o.writes)

/-- `(e₁, e₂)` — the argument list of a call.  A nullary gadget prints `()`. -/
def fmtArgs (args : List IdxExpr) : String :=
  "(" ++ String.intercalate ", " (args.map IdxExpr.pretty) ++ ")"

/-- `n` spaces. -/
def indent : Nat → String
  | 0 => ""
  | n + 1 => " " ++ indent n

/-- **The listing**, at an indentation depth.

The body is indented: depth is the delimiter, so the listing can be parsed back.

The round-trip is checked in Lean: `#sys_roundtrip` (`FormalRV/QParamSys/FromSys.lean`) parses a
listing, prints it again and compares the text. -/
def SysProg.prettyAt (ind : Nat) : SysProg → String
  | .skip => indent ind ++ "skip"
  | .op o => indent ind ++ o.pretty
  | .seq a b => prettyAt ind a ++ "\n" ++ prettyAt ind b
  | .guard records body =>
      indent ind ++ "when " ++ fmtBands records ++ ":\n" ++ prettyAt (ind + 2) body
  | .forRange v lo hi period body =>
      -- The bounds are written as in `.prog`, `0 <= i < n`, with ASCII `<=` as the compiler writes
      -- them.
      indent ind ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty
        ++ " every " ++ period.pretty ++ ":\n" ++ prettyAt (ind + 2) body
  -- A call is an instruction line and begins with `@`.
  -- `uncompute g(…)` is the surface form of a reversed call.  In the AST the name of the gadget
  -- carries the prefix `!rev!`.
  | .call nm args t =>
      indent ind ++ "@" ++ t.pretty ++ "  call "
        ++ (if nm.startsWith "!rev!" then "uncompute " ++ (nm.drop 5).toString else nm)
        ++ fmtArgs args

/-- **The listing.**  Line-oriented, fixed shape, loops printed once with their bounds and
period. -/
def SysProg.pretty (p : SysProg) : String := p.prettyAt 0

/-- **A gadget block.**  The header writes the span in the same `Time` grammar as every `@`. -/
def SysGadget.pretty (g : SysGadget) : String :=
  "gadget " ++ g.name ++ "(" ++ String.intercalate ", " g.formals ++ ")"
    ++ " spans " ++ g.span.pretty ++ ":\n" ++ g.body.prettyAt 2

/-- The period of a top-level `forRange`, if the program is one.  -/
def SysProg.periodOf : SysProg → Option Time
  | .forRange _ _ _ p _ => some p
  | _ => none

/-- **The gadget blocks a listing declares**, in declaration order.

The order matters: a call may name only a gadget declared earlier in the file, as in `.qec`.
`QParamSys.Parser` enforces this, and so the expansion of calls ends. -/
abbrev SysGadgetTable := List SysGadget

/-- Syntax nodes — the measure the printed size is bounded by.

A `.call` is one node, whatever the callee contains. -/
def SysProg.nodes : SysProg → Nat
  | .skip => 1
  | .op _ => 1
  | .seq a b => 1 + a.nodes + b.nodes
  | .forRange _ _ _ _ b => 1 + b.nodes
  | .guard _ b => 1 + b.nodes
  | .call _ _ _ => 1

/-- Whether the program contains a call.

The cost walks below have no gadget table and count zero for a call. A cost is therefore meaningful
only for a program with `hasCall = false`. Apply `QParamSpecSys.resolve` first. -/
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

/-- **The listing does not grow with the parameters.**  A loop prints its body once, so the same
text serves `R = 4` and `R = 4096`.

The statement is about the number of syntax nodes. -/
theorem pretty_is_bounded (v : String) (lo hi : IdxExpr) (period : Time) (b : SysProg) :
    (SysProg.forRange v lo hi period b).nodes = 1 + b.nodes := rfl

/-- **And the same program text serves every width** — the bound mentions no parameter at all, so
a program's listing is the same size at every register size. -/
theorem nodes_independent_of_bounds (v : String) (lo hi lo' hi' : IdxExpr) (period : Time)
    (b : SysProg) :
    (SysProg.forRange v lo hi period b).nodes
      = (SysProg.forRange v lo' hi' period b).nodes := rfl

/-- **A call is one node, whatever the callee is.**

The two sides name different gadgets with different arguments and the count is the same, so the size
of a listing does not depend on what its gadgets contain. -/
theorem call_is_one_node (nm nm' : String) (args args' : List IdxExpr) (t t' : Time) :
    (SysProg.call nm args t).nodes = (SysProg.call nm' args' t').nodes := rfl

/-- A call has fewer nodes than the body of its gadget, if that body has more than one node. -/
theorem inlining_a_call_is_not_size_preserving (nm : String) (args : List IdxExpr) (t : Time)
    (b : SysProg) (hb : 1 < b.nodes) : (SysProg.call nm args t).nodes < b.nodes := by
  simpa [SysProg.nodes] using hb

/-- `hasCall` is `true` on a call. -/
theorem hasCall_call (nm : String) (args : List IdxExpr) (t : Time) :
    (SysProg.call nm args t).hasCall = true := rfl

theorem hasCall_seq (a b : SysProg) :
    (SysProg.seq a b).hasCall = (a.hasCall || b.hasCall) := rfl

theorem hasCall_forRange (v : String) (lo hi : IdxExpr) (p : Time) (b : SysProg) :
    (SysProg.forRange v lo hi p b).hasCall = b.hasCall := rfl

/-! ### The same listing, printed with an explicit worklist.

`prettyAt` recurses once per `seq` node, and a listing has one such node per instruction, so it
overflows the stack on a listing of several thousand instructions. `prettySafe` prints the same text
without this recursion. `QParamSys/RoundTrip.lean` checks on its examples that the two agree. No
theorem states it. -/

/-- The listing's lines, produced with an explicit worklist.
The measure is the stack's total `nodes`: splitting a `seq` into its two children strictly drops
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
        go rest ((indent ind ++ "@" ++ t.pretty ++ "  call " ++
          (if nm.startsWith "!rev!" then "uncompute " ++ (nm.drop 5).toString else nm) ++
          fmtArgs args) :: acc)
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp only [SysProg.nodes, List.map_cons, List.sum_cons]; omega)

/-- The listing as one string, printed with the worklist of `prettyLines`. -/
def SysProg.prettySafe (p : SysProg) : String := String.intercalate "\n" p.prettyLines

/-! ## §4. Code-agnostic resource walks. -/

def opSyscalls : SysOpKind → Nat
  | .requestAncilla _ => 1
  -- Zero, because `opSyscalls` counts draws from a supply and a release returns a resource.
  | .releaseAncilla _ => 0
  -- Zero, because a route draws nothing from a supply. Its cost is time.
  | .route => 0
  | .requestMagic _ => 1
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => 1
  | .gate1q _ => 0
  | .gate2q _ => 0
  | .measure _ => 0
  | .pauliFrameUpdate => 0
  -- A draw on the decoder supply. It counts one per instruction, whatever the number of patches.
  | .idleExtract _ _ => 1
  -- A rotation draws magic states. It counts one per instruction, whatever the number of states it
  -- declares.
  | .ppmRotate _ _ _ _ => 1
  | .ppmRotateNeg _ _ _ _ => 1

/-- Logical patches an operation brings online.

`request_magic` counts as well, because a distilled state occupies a patch before it is consumed. -/
def opLogicalQubits : SysOpKind → Nat
  | .requestAncilla _ => 1
  | .requestMagic _ => 1
  | _ => 0

/-- Syndrome rounds one call runs, at code `C`.  The code enters here and nowhere else. -/
def opRounds (C : CodeSpec) (env : String → Nat) : SysOpKind → Nat
  | .decodeSyndrome r => r.eval env
  | .decodeSyndromeInput r _ => r.eval env
  | .gate2q _ => C.roundsPerLogicalOp
  | _ => 0

/-! The three walks below count zero for an unresolved `.call`, because they have no gadget table.
Apply `QParamSpecSys.resolve` first and check `hasCall`. -/

def progSyscalls (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opSyscalls o.kind
  | .seq a b => progSyscalls env a + progSyscalls env b
  -- Static demand reserves the enabled branch; no runtime record is assumed false.
  | .guard _ body => progSyscalls env body
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progSyscalls (Symbolic.Env.update env v i) body)
  | .call _ _ _ => 0

def progRounds (C : CodeSpec) (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opRounds C env o.kind
  | .seq a b => progRounds C env a + progRounds C env b
  | .guard _ body => progRounds C env body
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progRounds C (Symbolic.Env.update env v i) body)
  | .call _ _ _ => 0

def progLogicalQubits (env : String → Nat) : SysProg → Nat
  | .skip => 0
  | .op o => opLogicalQubits o.kind
  | .seq a b => progLogicalQubits env a + progLogicalQubits env b
  | .guard _ body => progLogicalQubits env body
  | .forRange v lo hi _ body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progLogicalQubits (Symbolic.Env.update env v i) body)
  | .call _ _ _ => 0

/-- An unresolved call counts `0` in each of the three walks, as an empty program does. Only
`hasCall` tells the two apart. -/
theorem unresolved_call_costs_zero (env : String → Nat) (nm : String) (args : List IdxExpr)
    (t : Time) (C : CodeSpec) :
    progSyscalls env (.call nm args t) = 0
      ∧ progRounds C env (.call nm args t) = 0
      ∧ progLogicalQubits env (.call nm args t) = 0
      ∧ (SysProg.call nm args t).hasCall = true
      ∧ progSyscalls env .skip = 0
      ∧ SysProg.hasCall .skip = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Physical qubits `logical` logical qubits cost, in whole blocks.

The number of blocks is rounded up. For a code with one logical qubit per block this is
`logical * C.qubitsPerBlock`. -/
def physicalQubits (C : CodeSpec) (logical : Nat) : Nat :=
  ((logical + C.logicalPerBlock - 1) / C.logicalPerBlock) * C.qubitsPerBlock
def syndromeLoad (C : CodeSpec) (logical : Nat) : Nat := logical * C.checksPerRound

/-! ## §5. Two codes — genericity exercised. -/

def surfaceRotated (d : Nat) : CodeSpec :=
  { name := "rotated surface d=" ++ toString d
    logicalPerBlock := 1                      -- one patch, one logical qubit
    qubitsPerBlock := 2 * (d + 1) * (d + 1)
    qubitsPerLogical := 2 * (d + 1) * (d + 1)
    checksPerRound := d * d - 1
    roundsPerLogicalOp := d }

/-- A block code `[[n, k, ·]]` with `m` checks and a surgery gadget of `r` rounds.

`qubitsPerLogical` rounds up.  For `[[90, 8, ·]]` the amortised cost is 11.25 and the field is 12.
`physicalQubits` does not use this field, since it counts whole blocks. -/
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

/-- **A block code gives different answers in the same walk** — 1 296 physical for 100 logical
qubits against the surface board's 156 800, with no change to the program or the IR.
Since `physicalQubits` counts whole blocks, the quantity it computes is 1 296 for 100 logical
qubits, i.e. 12.96 amortised, not 12 per logical. -/
theorem ldpc_differs_from_surface :
    physicalQubits (ldpcBlock 144 12 144 12) 100 < physicalQubits (surfaceRotated 27) 100 := by
  simp only [physicalQubits, ldpcBlock, surfaceRotated]
  decide

/-- **And a block is allocated whole.**

100 logical qubits in `[[144, 12, 12]]` occupy `⌈100/12⌉ = 9` blocks = 1 296 physical, not the
1 200 a per-logical multiplication gives.  In `[[1122, 148, ≤20]]`, the processor code of Cain–Xu
2026, they occupy one block of 1 122 qubits. -/
theorem block_allocation_is_not_linear :
    physicalQubits (ldpcBlock 144 12 144 12) 100 = 1296
      ∧ 100 * (ldpcBlock 144 12 144 12).qubitsPerLogical = 1200
      ∧ physicalQubits (ldpcBlock 1122 148 1122 14) 100 = 1122 := ⟨rfl, rfl, rfl⟩

/-- **One logical qubit per block ⇒ the charge is linear in the block cost.**

The cost is stated with `qubitsPerBlock`, because `CodeSpec` does not relate this field to
`qubitsPerLogical`. -/
theorem physicalQubits_linear_when_one_per_block (C : CodeSpec) (h : C.logicalPerBlock = 1)
    (logical : Nat) : physicalQubits C logical = logical * C.qubitsPerBlock := by
  simp [physicalQubits, h]

/-- For the rotated surface code the two fields agree, so the charge is also
`logical * qubitsPerLogical`. -/
theorem surface_charge_is_unchanged (d logical : Nat) :
    physicalQubits (surfaceRotated d) logical = logical * (surfaceRotated d).qubitsPerLogical := by
  simp [physicalQubits, surfaceRotated]

/-- The number of rounds of a two-qubit gate is read from the code. -/
theorem rounds_read_the_code (env : String → Nat) :
    opRounds (surfaceRotated 27) env (.gate2q 0) = 27
      ∧ opRounds (ldpcBlock 144 12 144 12) env (.gate2q 0) = 12 := ⟨rfl, rfl⟩

/-! ## §6. The parametric part. -/

theorem progSyscalls_forRange_uniform (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (period : Time) (b : SysProg) (c : Nat)
    (huni : ∀ i, progSyscalls (Symbolic.Env.update env v i) b = c) :
    progSyscalls env (.forRange v lo hi period b) = (hi.eval env - lo.eval env) * c :=
  Resource.sumOver_uniform (fun i => progSyscalls (Symbolic.Env.update env v i) b) c huni _ _

/-- **A billion-trip loop is priced without entering it** — one rewrite where a flat schedule
needs `10⁹` records. -/
theorem billion_trip_loop_is_cheap (env : String → Nat) (n : Nat) (hn : env "n" = n) :
    progSyscalls env
      (.forRange "i" (.lit 0) (.var "n") ⟨.lit 1, .us⟩
        (.op ⟨.requestAncilla (.lit 1), [Site.ancAt (.var "i")],
            ⟨.mul (.var "i") (.lit 1), .us⟩, false, [], [], [], []⟩)) = n := by
  rw [progSyscalls_forRange_uniform env "i" (.lit 0) (.var "n") ⟨.lit 1, .us⟩ _ 1
        (fun _ => by simp [progSyscalls, opSyscalls])]
  simp [nexpr_eval, hn]

/-! ## §6b. Units are checked. -/

/-- **Two magnitudes in different units are not compared as one quantity.**  As bare `Nat`s, a
period of `135` and one of `12000000` look like a disagreement about one quantity; with their units
attached (`135 µs`, `12000000 ns`) `sameUnit` tells them apart, and it accepts two `µs` times. -/
theorem unit_mismatch_is_caught :
    sameUnit ⟨.lit 135, .us⟩ ⟨.lit 12000000, .ns⟩ = false
      ∧ sameUnit ⟨.lit 135, .us⟩ ⟨.lit 1392, .us⟩ = true := by
  refine ⟨rfl, rfl⟩

/-- **Conversion is exact and needs no clock.**  Every unit is real time, so `135 µs` is
`135000 ns` as arithmetic; a cycle count would mean nothing without the cycle duration, which a
listing does not carry. -/
theorem conversion_is_exact (env : String → Nat) :
    Time.toNs env ⟨.lit 135, .us⟩ = 135000
      ∧ Time.toNs env ⟨.lit 135, .ns⟩ = 135
      ∧ Time.toNs env ⟨.lit 4, .ms⟩ = 4000000
      ∧ Time.toNs env ⟨.lit 7, .sec⟩ = 7000000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Time.toNs, nexpr_eval]

/-- **The same magnitude in two units is two different times**, here 135 µs and 135 ns. -/
theorem unit_changes_the_meaning (env : String → Nat) :
    Time.toNs env ⟨.lit 135, .us⟩ ≠ Time.toNs env ⟨.lit 135, .ns⟩ := by
  simp only [Time.toNs, nexpr_eval]
  decide

/-- The printed form of a time shows its unit. -/
theorem printed_form_shows_units :
    Time.pretty ⟨.lit 1392, .us⟩ = "1392 µs"
      ∧ Time.pretty ⟨.lit 1392, .ns⟩ = "1392 ns" := by
  refine ⟨rfl, rfl⟩

/-! ## §7. The gate. -/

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
