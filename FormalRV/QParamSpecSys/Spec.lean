/-
  FormalRV.QParamSpecSys.Spec
  ───────────────────────────
  **THE SPEC LANGUAGE OVER `QParamSys` — what a `.sysprog` may CLAIM, and the check that holds it
  to it.**

  At every layer above, the spec rail asks the same question in the layer's own currency:
  `QParamSpec` asks what a `.prog` computes, `QParamSpecPPM` and `QParamSpecQEC` ask what a block
  costs.  At the system layer the currency changes, and the user's framing is the right one: what
  survives here is **resource and system invariant**.  A listing is already a fully-placed, fully-
  timed schedule — there is no semantics left to state that the layers above have not stated.  What
  there IS to state is whether the schedule FITS: whether it draws more magic than the factories
  produce, whether two operations hold the same patch at the same time, whether time runs forward.

  ## Two-reader split

  ⚠ `QParamSys.Parser` SKIPS the `resource { … }` block (`isBodyLine`) because THIS reader owns it
  — the same split `.qec` uses for `resource` and `.prog` uses for `define`.

  ## What a claim is worth here

  ⚠⚠ **AN ABSENT `resource` LINE PASSES VACUOUSLY**, exactly as at PPM and QEC.  `specSysCostOK` is
  a conjunction over the keys a file WRITES.  `resourceKeysPresent` is the companion that makes
  that visible and no listing should be called checked without it.

  ⚠⚠⚠ **AND THERE IS A SECOND, SHARPER VACUITY HERE THAT DOES NOT EXIST AT THE LAYERS ABOVE.**  An
  invariant over a listing that never exercises the resource it constrains is REFUSAL-SATISFIABLE:
  `magicSupplyOK` is trivially true of a program that requests no magic, and `decodeBits` is 0 for
  a program that declares no record bands — which is every listing currently shipped.  `SysProg`'s
  own docstring records what that costs: *"the VM's syndrome figure was invariant to an 8× swing in
  decode volume"* precisely because the quantity was reconstructed rather than stated.  So every
  invariant in §4 is returned BESIDE its exercise count in `SysWitness`, and `Pins.lean` quotes the
  two together.  A `true` whose witness is `0` is a claim about nothing.
-/
import FormalRV.QParamSys.FromSys
import FormalRV.System.Compile

namespace FormalRV.QParamSpecSys

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser
open FormalRV.QEC.Parametric

/-! ## §1. The counted resource of a parsed listing.

Every field is a TREE-WALK over the operations the parser produced.  Nothing is declared, assumed
or transcribed — the same rule `QParamSpecQEC.costOf` follows. -/

/-- The resource of a `.sysprog`, counted. -/
structure SysCost where
  /-- Instructions, all kinds. -/
  ops        : Nat
  /-- Logical measurements — at the system layer, one lattice-surgery merge readout. -/
  measures   : Nat
  /-- Decoder invocations. -/
  decodes    : Nat
  /-- Magic-state draws from a factory. -/
  magic      : Nat
  /-- One- and two-qubit physical Clifford gates. -/
  gate1q     : Nat
  gate2q     : Nat
  /-- Transits between zones. -/
  transits   : Nat
  /-- Fresh-ancilla requests and in-place allocations. -/
  ancillas   : Nat
  allocs     : Nat
  /-- Routing groups. -/
  routes     : Nat
  /-- Pauli-frame updates. -/
  frameUpds  : Nat
  /-- ★ `opSyscalls` — DRAWS FROM A SUPPLY, which is deliberately NOT the instruction count.
  `System/Compile.lean` records why `route` and `alloc_ancilla` count zero: their cost is a
  latency, charged by `opHold`, and counting them here would make `sched_matches_compiled` false. -/
  syscalls   : Nat
  deriving DecidableEq, Repr

def SysCost.zero : SysCost := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩

def SysCost.add (x y : SysCost) : SysCost :=
  ⟨x.ops + y.ops, x.measures + y.measures, x.decodes + y.decodes, x.magic + y.magic,
   x.gate1q + y.gate1q, x.gate2q + y.gate2q, x.transits + y.transits, x.ancillas + y.ancillas,
   x.allocs + y.allocs, x.routes + y.routes, x.frameUpds + y.frameUpds, x.syscalls + y.syscalls⟩

/-- One instruction's contribution. -/
def kindCost (k : SysOpKind) : SysCost :=
  let base : SysCost := { SysCost.zero with ops := 1, syscalls := opSyscalls k }
  match k with
  | .measure _        => { base with measures := 1 }
  | .decodeSyndrome _ => { base with decodes := 1 }
  | .requestMagic _   => { base with magic := 1 }
  | .gate1q _         => { base with gate1q := 1 }
  | .gate2q _         => { base with gate2q := 1 }
  | .transit _        => { base with transits := 1 }
  | .requestAncilla   => { base with ancillas := 1 }
  | .allocAncilla     => { base with allocs := 1 }
  | .route            => { base with routes := 1 }
  | .pauliFrameUpdate => { base with frameUpds := 1 }

/-! ### ⚠⚠ THE WALKS ARE STACK-SAFE, AND THAT IS NOT A MICRO-OPTIMISATION.

A `.sysprog` is a RIGHT-NESTED `seq` spine one node deep per instruction, so the obvious structural
walk `costOf (.seq a b) = add (costOf a) (costOf b)` recurses once per instruction.  At 9,350
instructions that survived; at 9,728 — after `60_GE2021` gained its 378 `request_magic` calls — it
overflowed the stack (Windows `0xC0000409`) and the whole obligation went dark on the largest
listing in the corpus, which is exactly the one whose numbers matter most.

⚠ A walk that dies on big inputs is a walk that silently stops checking the interesting cases.  So
every walk below goes through `opsOf`, which flattens with an EXPLICIT WORKLIST and is a genuine
tail call. -/

/-! ★ `opsOf` and `countLoopsOf` live in `QParamSys.Parser` — ONE flattener, shared with
`#sys_roundtrip`, rather than a second copy here that could drift from it. -/

/-- **THE READ-OFF.**  A left fold over `opsOf` — no recursion on the program tree. -/
def costOf (p : SysProg) : SysCost :=
  (opsOf p).foldl (fun acc o => SysCost.add acc (kindCost o.kind)) SysCost.zero

/-! ## §1b. ★★ WHICH LEVEL IS THIS LISTING ACTUALLY AT?

⚠⚠ THE SIX SHIPPED LISTINGS ARE **LOGICAL**, NOT PHYSICAL, AND THEY WERE PRESENTED AS SYSTEM-LEVEL.
A line reading `measure basis=0 [q[0], q[13]]` is not a measurement of two qubits — no such physical
operation exists.  It is a LATTICE-SURGERY MERGE of two code patches, measuring Z̄⊗Z̄, whose `d`
rounds of syndrome extraction are folded into an opaque 27-cycle hold.  The give-away is in the
resource line: `gate1q: 0, gate2q: 0` on every one of them, while a genuine physical schedule is
dominated by CNOTs.

★ So the level stops being a matter of interpretation and becomes a COUNT.  `SysOp.space` tags each
instruction's index space and these read it off; `#sys_resource` reports both, and a listing that
claims to be lowered can be held to it. -/

/-- Instructions naming at least one CODE PATCH.
★ Read off the SITES, since that is where the register lives — an op-level tag could not express a
`CNOT a[0], d[1]`, which names an ancilla and a data qubit at once. -/
def logicalOps (p : SysProg) : Nat :=
  ((Parser.opsOf p).filter (fun o => o.qubits.any (fun q => q.reg == .patch))).length

/-- Instructions naming at least one PHYSICAL qubit — data or syndrome ancilla.

⚠⚠ THESE TWO DO NOT SUM TO `ops`, AND THE GAP IS A FINDING.  An instruction naming NO SITE AT ALL is
in neither census, and the shipped corpus has some: `10_DJ` carries SIX (`measure []`,
`decode_syndrome []`), which come from `PPMStmt.record` statements whose `stmtQubits` is empty — a
record names classical slots and touches no qubit, so the lowering emitted a merge and a decode over
nothing.  `siteless` counts them rather than letting the two columns quietly not add up. -/
def physicalOps (p : SysProg) : Nat :=
  ((Parser.opsOf p).filter (fun o => !o.qubits.isEmpty && o.qubits.all Site.isPhysical)).length

/-- **IS THIS LISTING ACTUALLY LOWERED?**  Every instruction in the physical space, and at least
one instruction — an empty program is not a lowered program, it is an empty one.

⚠ THIS IS NECESSARY, NOT SUFFICIENT.  It says the listing SPEAKS about physical qubits.  It does
not say the extraction circuits are correct, that every ancilla was allocated before use, or that
operands were routed before a two-qubit gate acted on them — those are separate obligations. -/

def fullyPhysical (p : SysProg) : Bool :=
  let ops := Parser.opsOf p
  !ops.isEmpty && ops.all (fun o => !o.qubits.isEmpty && o.qubits.all Site.isPhysical)

/-- Instructions naming NO site.  ⚠ `logicalOps + physicalOps + siteless = ops` is the accounting
identity; `Pins` checks it so the three cannot drift. -/
def siteless (p : SysProg) : Nat :=
  ((Parser.opsOf p).filter (fun o => o.qubits.isEmpty)).length

/-! ## §2. ⚠⚠ CLASSICAL VOLUME — the quantity that must be STATED, not reconstructed.

`SysOp.writes`/`reads` exist because a decoder's input size reconstructed from `rounds × patches ×
checks_per_round` reports the MODEL's number whatever the program does.  These walks read the
program's own declaration instead — and return, beside the total, HOW MANY instructions declared
anything at all. -/

/-- Total declared band width, at a parameter point. -/
def bandBits (env : String → Nat) (bs : List RecordBand) : Nat :=
  bs.foldl (fun acc b => acc + b.len.eval env) 0

/-- Bits written, bits read, and ⚠ THE NUMBER OF INSTRUCTIONS THAT DECLARED A BAND AT ALL. -/
structure Volume where
  writeBits : Nat
  readBits  : Nat
  /-- ★ THE ANTI-VACUITY COMPANION.  Zero means every bit total above is a claim about nothing. -/
  declaring : Nat
  /-- Instructions naming a `consumes` list. -/
  consuming : Nat
  deriving DecidableEq, Repr

def Volume.zero : Volume := ⟨0, 0, 0, 0⟩
def Volume.add (x y : Volume) : Volume :=
  ⟨x.writeBits + y.writeBits, x.readBits + y.readBits, x.declaring + y.declaring,
   x.consuming + y.consuming⟩

def volumeOf (env : String → Nat) (p : SysProg) : Volume :=
  (opsOf p).foldl (fun acc o => Volume.add acc
    ⟨bandBits env o.writes, bandBits env o.reads,
     (if o.writes.isEmpty && o.reads.isEmpty then 0 else 1),
     (if o.consumes.isEmpty then 0 else 1)⟩) Volume.zero

/-! ## §3. Timing.

⚠ REUSED, NOT RE-DERIVED.  `System/Compile.lean` already owns the timing model — `opHold` is the
per-opcode hold and `lastEndAt` the makespan — and it is the model the emitted `# holds` header
line reports.  A second timing walk here would be a rival rail for the resource judgment to
disagree with. -/

/-- Every instruction's `[start, start + hold)` window, at its ABSOLUTE time.

★ THE HOLD MODEL IS `Compile.opHold` — reused, not re-chosen.  It is the same table the listing's
own `# holds` header reports.

⚠⚠ **A LOOP BODY IS VISITED AT ITS LAST TRIP'S OFFSET, AND THAT IS A REAL FIX, NOT A REFINEMENT.**
This walk previously took each op's `startAt` as its absolute time, which inside a `forRange` is the
time RELATIVE TO A TRIP.  On a 4-trip loop of period 54 it reported a makespan of 54 where the true
extent is 216 — an under-report by the trip count, on the one quantity every timing claim rests on.
It was invisible only because no shipped listing loops, which is the same reason the loop invariants
are vacuous: one gap was hiding the other.

⚠ WHAT THIS DOES AND DOES NOT COVER.  Visiting the LAST trip is exact for the makespan (trips are
uniform and the last is latest) and it checks ONE REPRESENTATIVE TRIP for `serialFits` /
`siteExclusive` / `reactionOK`.  It does NOT check conflicts BETWEEN trips — that is
`Schedule.body_fits_no_cross_trip_conflict`, which exists and is the obligation `forRange`'s period
carries.  Enumerating every trip is not an option: `hi` is an `IdxExpr` and need not be a literal.

⚠ THE LOOP VARIABLE IS UNBOUND HERE, so `env` sends it to 0 — which is exactly right for a
body-relative `startAt`, and is why the trip offset is added rather than substituted. -/
def windows (d : Nat) (env : String → Nat) (p : SysProg) : List (Nat × Nat × SysOp) :=
  go [(0, p)] []
where
  go (stack : List (Nat × SysProg)) (acc : List (Nat × Nat × SysOp)) : List (Nat × Nat × SysOp) :=
    match stack with
    | [] => acc.reverse
    | (_, .skip) :: rest => go rest acc
    | (off, .op o) :: rest =>
      let s := off + o.startAt.value.eval env
      -- ★ `opHoldOf`, NOT `opHold`: a `route` costs `base + 3·n` and an `allocAncilla`
      --   `base + n`, so pricing them by opcode alone under-charges every multi-qubit route.
      --   `Compile.opHold`'s own comment demanded this the moment a lowering emits either.
      go rest ((s, s + FormalRV.System.Compile.opHoldOf d o, o) :: acc)
    | (off, .seq a b) :: rest => go ((off, a) :: (off, b) :: rest) acc
    | (off, .forRange _ lo hi period body) :: rest =>
      let n := hi.eval env - lo.eval env
      if n == 0 then go rest acc
      else go ((off + (n - 1) * period.value.eval env, body) :: rest) acc
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- The listing's makespan in cycles: the last window to close.

⚠ THIS IS NOT LITERALLY `Compile.lastEndAt`, AND THE DIFFERENCE IS STATED RATHER THAN HIDDEN.
`lastEndAt` recurses structurally on the `seq` spine — which overflows the stack on `60_GE2021` —
and it answers **0** on a `forRange`, leaving loop bodies to `Compile.sched_forRange_ops_fit`.  This
folds `Compile.opHold` over `opsOf` instead, so it is stack-safe and it DOES see loop bodies.
★ On any loop-free program the two agree, and `Pins.lean` checks that agreement against
`lastEndAt` directly rather than asserting it. -/
def makespan (d : Nat) (env : String → Nat) (p : SysProg) : Nat :=
  (windows d env p).foldl (fun acc w => max acc w.2.1) 0

/-! ## §4. ★★ THE SYSTEM INVARIANTS.

Each is a decidable check over the parsed listing, and each is reported beside the count of
instructions that could have violated it. -/

/-- Time runs forward: starts are non-decreasing down the listing.
★ NOT refusal-satisfiable in an interesting way — every instruction is a chance to violate it. -/
def startsMonotone (d : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  let ss := (windows d env p).map (fun w => w.1)
  (ss.zip (ss.drop 1)).all (fun q => q.1 ≤ q.2)

/-- **NO TWO CONSECUTIVE INSTRUCTIONS OVERLAP.**  ⚠ This is a SERIAL-schedule property, not a
soundness requirement: a genuinely parallel listing SHOULD violate it, and the parallel-PPM work
exists to produce exactly that.  It is stated because every shipped listing IS serial, and a
regression that started overlapping windows would otherwise be invisible. -/
def serialFits (d : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  let ws := windows d env p
  (ws.zip (ws.drop 1)).all (fun q => q.1.2.1 ≤ q.2.1)

/-- Instructions sharing a named site must not hold it at the same time.

⚠ O(n²) in the worst case — it compares each instruction against LATER ones sharing a site.  Use
it on listings of a few thousand instructions; `Pins.lean` records which corpora it was run on. -/
def siteExclusive (d : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  let ws := (windows d env p).map (fun w => (w.1, w.2.1, -- ★ a site is identified by its REGISTER AND index: `a[0]` and `d[0]` are different
  --   qubits, so exclusivity must not confuse them.
  w.2.2.qubits.map (fun q => (q.reg, q.idx.eval env))))
  let rec go : List (Nat × Nat × List (Reg × Nat)) → Bool
    | [] => true
    | (s, e, qs) :: rest =>
      rest.all (fun w => w.1 ≥ e || w.2.1 ≤ s || (w.2.2.all (fun q => !qs.contains q)))
        && go rest
  go ws

/-- **MAGIC SUPPLY.**  `F` factories each yield one state every `distillPeriod` cycles, so a
schedule of makespan `M` may draw at most `F · ⌊M / distillPeriod⌋`.

⚠ `135` is `System/Compile.lean`'s own distillation period — the constant in `strideF`'s
`(135 + F - 1) / F`.  Quoted from there rather than re-chosen, so the two cannot drift.
⚠⚠ REFUSAL-SATISFIABLE: trivially true when `magic = 0`, which is every shipped listing.  Always
quote `SysWitness.magicDraws` beside it. -/
def distillPeriod : Nat := 135

def magicSupplyOK (d F : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  (costOf p).magic ≤ F * (makespan d env p / distillPeriod)

/-- **DECODER BACKLOG.**  A decode must finish within the reaction budget before anything may
condition on it, so an ADAPTIVE instruction must start at least `react` cycles after the end of the
decode that precedes it.

⚠⚠ REFUSAL-SATISFIABLE, and severely: no shipped listing marks a single instruction `adaptive`, so
this is true of all of them by having nothing to check.  `SysWitness.adaptiveOps` is the companion.
This is the check that distinguishes GE2021's "reaction limited" from "distillation limited", and
on the current corpus it distinguishes nothing. -/
def reactionOK (d react : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  let ws := windows d env p
  let decodeEnds := ws.filterMap (fun w =>
    match w.2.2.kind with | .decodeSyndrome _ => some w.2.1 | _ => none)
  ws.all (fun w =>
    if w.2.2.adaptive then
      (decodeEnds.filter (fun e => e ≤ w.1)).all (fun e => e + react ≤ w.1)
    else true)

/-- ⚠ THE EXERCISE COUNTS.  Every invariant above is returned with the number of instructions that
could have falsified it; a `true` beside a `0` is a claim about nothing. -/
structure SysWitness where
  instructions : Nat
  magicDraws   : Nat
  adaptiveOps  : Nat
  bandDecls    : Nat
  loops        : Nat
  deriving DecidableEq, Repr

def countAdaptive (p : SysProg) : Nat :=
  ((opsOf p).filter (fun o => o.adaptive)).length

/-- ⚠ Loops need their own walk: `opsOf` deliberately forgets that a body was a loop body. -/
def countLoops (p : SysProg) : Nat := Parser.countLoopsOf p

def witnessOf (env : String → Nat) (p : SysProg) : SysWitness :=
  ⟨(costOf p).ops, (costOf p).magic, countAdaptive p, (volumeOf env p).declaring, countLoops p⟩

/-! ## §5. The `resource` line, read off the same text. -/

private def noComment (s : String) : String := (s.splitOn "#").headD s

/-- Parse `resource { ops: 190, measures: 95, … }`.  Tolerant of the block spanning lines. -/
def parseResource (src : String) : List (String × Nat) :=
  let ls : List String := (src.splitOn "\n").map (fun l => tr (noComment l))
  let bodies : List String := ls.filterMap (fun l =>
    if l.startsWith "resource" then
      let r := tr (drp 8 l)
      let r := if r.startsWith "{" then tr (drp 1 r) else r
      let r := if r.endsWith "}" then tr (dpe 1 r) else r
      some r
    else none)
  (bodies.flatMap (fun b => b.splitOn ",")).filterMap (fun kv =>
    match kv.splitOn ":" with
    | [k, v] => ((tr v).toNat?).map (fun n => (tr k, n))
    | _      => none)

/-- Look up a declared key. -/
def declared (rs : List (String × Nat)) (k : String) : Option Nat :=
  (rs.find? (fun p => p.1 == k)).map Prod.snd

/-- Every countable key, paired with what the program says.

★★ THE LAST THREE ARE THE CLASSICAL VOLUME, AND THEY ARE THE POINT OF THIS LAYER.  `decode_bits`
is the total width of the bands the DECODES declare they ingest — read off the listing, not
recomputed from `rounds × patches × checks`.  `System/SysProg.lean` records what the recomputed
version was worth: *"the VM's syndrome figure was invariant to an 8× swing in decode volume"*.
Once the listing states it, a wrong program yields a wrong number and the two can DISAGREE.

⚠ `bands_declared` travels with them and must be quoted alongside: `decode_bits: 0` is what a
listing declaring nothing looks like, and it is indistinguishable from a listing that genuinely
decodes nothing unless the band count is beside it.

⚠ Evaluated at `litEnv`.  Sound because the listings carry no free index — `hasFreeIndex` is the
control for exactly that, and `Pins.lean` runs it. -/
def countedKeys (p : SysProg) : List (String × Nat) :=
  let c := costOf p
  let v := volumeOf (fun _ => 0) p
  [("ops", c.ops), ("measures", c.measures), ("decodes", c.decodes), ("magic", c.magic),
   ("gate1q", c.gate1q), ("gate2q", c.gate2q), ("transits", c.transits),
   ("ancillas", c.ancillas), ("allocs", c.allocs), ("routes", c.routes),
   ("frame_updates", c.frameUpds), ("syscalls", c.syscalls),
   ("decode_bits", v.readBits), ("record_bits", v.writeBits), ("bands_declared", v.declaring),
   -- ★ THE LEVEL, AS A NUMBER.  A listing that calls itself system-level and reports
   --   `physical_ops: 0` is contradicting itself in its own resource line.
   ("logical_ops", logicalOps p), ("physical_ops", physicalOps p)]

/-- The key NAMES, independent of any program. -/
def keyNames : List String :=
  ["ops", "measures", "decodes", "magic", "gate1q", "gate2q", "transits", "ancillas", "allocs",
   "routes", "frame_updates", "syscalls", "decode_bits", "record_bits", "bands_declared",
   "logical_ops", "physical_ops"]

/-- **EVERY KEY THE LISTING WRITES MUST EQUAL WHAT THE PROGRAM COUNTS.**

⚠ A key the listing does NOT write is not checked, so a listing writing nothing passes.  That is
why `resourceKeysPresent` exists and why no listing may be called checked without it. -/
def specSysCostOK (p : SysProg) (rs : List (String × Nat)) : Bool :=
  (countedKeys p).all (fun kv =>
    match declared rs kv.1 with
    | some dv => dv == kv.2
    | none    => true)

/-- Which countable keys the listing actually writes.  ★ The anti-vacuity companion. -/
def resourceKeysPresent (rs : List (String × Nat)) : List String :=
  keyNames.filter (fun k => (declared rs k).isSome)

/-- Render the counted resource line — ★ so a listing's declaration can be DERIVED from its own
parse rather than from an emitter's private bookkeeping.  `QParamSpecQEC` records why that matters:
its emitter computed the line from its own counters and was wrong on two keys. -/
def renderResource (p : SysProg) : String :=
  "resource { " ++ String.intercalate ", "
    ((countedKeys p).map (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

/-! ## §6. The whole obligation, over a parsed file. -/

/-- The verdict for one listing: cost, volume, timing, invariants, and the witnesses that say
whether any of it was exercised. -/
structure SysVerdict where
  cost      : SysCost
  volume    : Volume
  witness   : SysWitness
  span      : Nat
  monotone  : Bool
  serial    : Bool
  exclusive : Bool
  magicOK   : Bool
  reaction  : Bool
  deriving DecidableEq, Repr

/-- ⚠ `d`, `react` and `F` come from the listing's OWN header (`# schedule …`), not from a caller's
choice — a verdict computed at a different distance than the one the listing was compiled at is the
defect `system-layer` errata already found once (a d=27 schedule priced as d=51). -/
def verdictOf (f : SysFile) (env : String → Nat) : SysVerdict :=
  let d := f.header.d.getD 27
  let react := f.header.react.getD 10
  let F := f.header.factories.getD 1
  { cost := costOf f.body, volume := volumeOf env f.body, witness := witnessOf env f.body,
    span := makespan d env f.body,
    monotone := startsMonotone d env f.body,
    serial := serialFits d env f.body,
    exclusive := siteExclusive d env f.body,
    magicOK := magicSupplyOK d F env f.body,
    reaction := reactionOK d react env f.body }

/-- The parameter point the shipped corpus was emitted at.  ⚠ Every symbolic name resolves to 0
here because the listings are fully instantiated — they contain no free variable.  `Pins.lean`
checks that claim rather than assuming it. -/
def litEnv : String → Nat := fun _ => 0

/-- Does the program mention any variable?  ★ The control for `litEnv`: if a listing DID contain a
free index, every number computed at `litEnv` would silently be wrong. -/
def idxHasVar : IdxExpr → Bool
  | .lit _ => false
  | .var _ => true
  | .add a b | .sub a b | .mul a b | .pow a b => idxHasVar a || idxHasVar b

/-- Does this instruction mention a variable? -/
def opHasVar (o : SysOp) : Bool :=
  idxHasVar o.startAt.value || o.qubits.any (fun q => idxHasVar q.idx)
    || o.consumes.any (fun q => idxHasVar q.idx)
    || o.writes.any (fun b => idxHasVar b.base || idxHasVar b.len)
    || o.reads.any (fun b => idxHasVar b.base || idxHasVar b.len)
    || (match o.kind with | .decodeSyndrome r => idxHasVar r | _ => false)

/-- **DOES ANY NUMBER IN THIS LISTING DEPEND ON A PARAMETER?**  The control for `litEnv`: every
figure computed at `litEnv` sends each variable to 0, which is sound only for a listing that has
none.

⚠⚠ **THIS WALKED `opsOf` AND SO COULD NOT SEE A LOOP BOUND.**  `opsOf` flattens to instructions
and discards `lo`/`hi`/`period` — so `for r in 0 ..< R` answered `false`, `litEnv` sent `R` to 0,
and the loop contributed NOTHING to the makespan.  A parametric listing was priced at `span = 0`
and the check that exists to catch exactly that mispricing waved it through.  Found the moment the
first genuinely parametric listing was emitted: the construct most likely to be mispriced was the
one construct the control was blind to. -/
def hasFreeIndex (p : SysProg) : Bool := go [p]
where
  go (stack : List SysProg) : Bool :=
    match stack with
    | [] => false
    | .skip :: rest => go rest
    | .op o :: rest => opHasVar o || go rest
    | .seq a b :: rest => go (a :: b :: rest)
    | .forRange _ lo hi period b :: rest =>
        idxHasVar lo || idxHasVar hi || idxHasVar period.value || go (b :: rest)
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

end FormalRV.QParamSpecSys
