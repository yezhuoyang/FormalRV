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
-- 26a026a0 REMOVED: all 13 `Compile.*` mentions in this file are COMMENTS. Nothing here calls it.
--   That dead import was the sole reason the legacy scheduling cluster looked load-bearing.
-- ★★ THE SUPPLY SIDE IS A `Machine` RECORD, NOT NUMBERS DECLARED HERE.  `System/Machine.lean` has
--    carried `maxPatches`/`decoderService`/`factoryCount`/`syndromeBandwidth`/`routingBandwidth` all
--    along and nothing read a `.sysprog`; that gap is why the System layer grew 46 SUPERSEDED
--    modules re-modelling the same quantities with figures that contradict each other.  See
--    `machineSupply`.
import FormalRV.System.Machine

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
  -- ⚠⚠ COUNTED AS **ONE** INSTRUCTION, NOT AS `patches * rounds` DECODES.  `SysCost` is a `Nat`
  --   record and `patches` is an `IdxExpr`; multiplying here would need a parameter point, which
  --   `costOf` does not take.  ★ The per-patch figure IS available — `idleDecodes` below, at an
  --   `env` — and `Pins` must quote that beside `decodes`, or a listing whose whole decoder load is
  --   idle extraction reports one decode.
  | .idleExtract _ _ => { base with decodes := 1 }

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

/-! ## §0b. ★★★ `resolve` — WHAT A CALL COSTS.

⚠⚠ **EVERY COLUMN IN THIS FILE IS BUILT ON `opsOf`, AND `opsOf` YIELDS NOTHING FOR A `.call`.**  That
is not a defect in `opsOf`: the callee's body is deliberately not in the node, which is the whole
reason a listing with gadgets is a few hundred nodes at every scale.  But it means a listing whose
work sits inside gadgets prices at **all zeros**, satisfies every invariant by having nothing to
check, and can state a `resource` line that agrees with its own emptiness.

⇒ `resolve` is the COST IDENTITY, and it is the same one the layer above uses.  `QECProg.call`'s
docstring states it exactly: *"`callProg` IS NOT DELETED.  It stops being how a call is REPRESENTED
and stays what it always was semantically: the COST identity."*  Here it rewrites each `.call`
against the gadget table into the callee's body with the formals bound and the body shifted to the
call's start time — so every column above keeps its meaning, unchanged, on the resolved program.

★ **`.call` REPRESENTS; `resolve` COSTS.**  Two objects, one arrow between them, and
`SysProg.hasCall` is the predicate that says which one you are holding. -/

/-- Substitute an environment of index expressions through an `IdxExpr`.

⚠ THE ARMS ARE WRITTEN OUT.  `IdxExpr` gained `div`/`mod`/`arr` after this rail was first built, and
a catch-all here would have sent a `div` to itself — dropping the substitution on exactly the
expressions most likely to carry a formal. -/
def substIdx (σ : List (String × IdxExpr)) : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var v => (σ.find? (fun p => p.1 == v)).map Prod.snd |>.getD (.var v)
  | .add a b => .add (substIdx σ a) (substIdx σ b)
  | .sub a b => .sub (substIdx σ a) (substIdx σ b)
  | .mul a b => .mul (substIdx σ a) (substIdx σ b)
  | .pow a b => .pow (substIdx σ a) (substIdx σ b)
  | .div a b => .div (substIdx σ a) (substIdx σ b)
  | .mod a b => .mod (substIdx σ a) (substIdx σ b)
  | .arr t e => .arr t (substIdx σ e)

/-- Substitute through one instruction — every field that can carry an index. -/
def substOp (σ : List (String × IdxExpr)) (o : SysOp) : SysOp :=
  { o with
    kind := match o.kind with
            | .decodeSyndrome r => .decodeSyndrome (substIdx σ r)
            | k => k
    qubits   := o.qubits.map (fun q => ⟨q.reg, substIdx σ q.idx⟩)
    startAt  := ⟨substIdx σ o.startAt.value, o.startAt.unit⟩
    writes   := o.writes.map (fun b => ⟨substIdx σ b.base, substIdx σ b.len⟩)
    reads    := o.reads.map (fun b => ⟨substIdx σ b.base, substIdx σ b.len⟩)
    consumes := o.consumes.map (fun q => ⟨q.reg, substIdx σ q.idx⟩) }

/-- Substitute through a program, and SHIFT every start time by `off`.

⚠ THE LOOP VARIABLE SHADOWS.  A gadget body containing `for 0 ≤ i < n` called with an argument
mentioning `i` must not have the caller's `i` substituted into the body — the binder is the callee's.
Dropping `v` from `σ` at the loop is what implements that, and it is the same capture hazard
`QParamQEC/File.lean` records as needing the argument SNAPSHOT: *"a caller whose loop variable shares
a name with an earlier formal reads the WRONG value — no parse error, and a plausible number."* -/
def substProg (σ : List (String × IdxExpr)) (off : IdxExpr) : SysProg → SysProg
  | .skip => .skip
  | .op o => .op (substOp σ { o with startAt := ⟨.add off o.startAt.value, o.startAt.unit⟩ })
  | .seq a b => .seq (substProg σ off a) (substProg σ off b)
  | .forRange v lo hi per body =>
      .forRange v (substIdx σ lo) (substIdx σ hi)
        ⟨substIdx σ per.value, per.unit⟩
        (substProg (σ.filter (fun p => p.1 != v)) off body)
  | .call nm args t =>
      .call nm (args.map (substIdx σ)) ⟨.add off (substIdx σ t.value), t.unit⟩

/-! ### **RESOLVE EVERY CALL AGAINST THE GADGET TABLE.**

⚠ `/-! … -/`, not `/-- … -/`: this note now documents the PAIR below, not one definition.

⚠ **FUEL IS THE GADGET COUNT, AND IT CANNOT BIND.**  A call may name only a gadget declared EARLIER
(`Parser.parseBlockAcc` refuses otherwise), so the call graph is a DAG whose longest chain is at most
the number of gadgets.  Running out is therefore a reader defect, not a file defect — and it is
reported as one rather than returning a partially-resolved program, which would price a listing at
whatever depth the budget happened to reach.

⚠ A CALL TO AN UNDECLARED GADGET IS LEFT AS A `.call`, so `hasCall` still answers `true` on the
result and no caller can mistake an unresolvable listing for a resolved one.  The parser refuses that
case outright; this is the belt to its braces.

⚠⚠⚠ **SPLIT INTO ONE-STEP AND ITERATE, AND THAT IS NOT STYLE — IT IS WHAT MAKES A SPEC PROVABLE.**

The first version was one function matching on `(fuel, program)` together, with `.seq a b =>
.seq (resolve G (f+1) a) (resolve G (f+1) b)`.  That is terminating, but the fuel does not decrease
and the program is not the recursion argument, so **Lean compiled it by WELL-FOUNDED RECURSION** —
`#print axioms resolve` showed `Classical.choice`, the tell.  A WF definition does not reduce, so
every downstream figure became opaque to `rfl`, to `decide`, and even to `decide +kernel`: not one
fact about a listing's spec could be stated as a THEOREM rather than evaluated by a `#guard`.

★ `resolveStep` is STRUCTURAL ON THE PROGRAM and `resolve` is STRUCTURAL ON THE FUEL.  Both reduce.
This is the `expand1`/`expand` shape `Circ` already uses one layer down, for the same reason. -/

/-- **ONE LEVEL.**  Every `.call` is replaced by its callee's body, once.
⚠ Structural on `SysProg` — no fuel, no measure, nothing for Lean to need `Classical.choice` for. -/
def resolveStep (G : List SysGadget) : SysProg → SysProg
  | .skip => .skip
  | .op o => .op o
  | .seq a b => .seq (resolveStep G a) (resolveStep G b)
  | .forRange v lo hi per body => .forRange v lo hi per (resolveStep G body)
  | .call nm args t =>
      match G.find? (fun g => g.name == nm) with
      | none => .call nm args t
      | some g =>
        if args.length != g.formals.length then .call nm args t else
        -- ★ THE BODY, WITH THE FORMALS BOUND AND SHIFTED TO THE CALL'S START.  `sumOver s 1 f = f s`
        --   at the layer above; here the same identity is the substitution itself.
        substProg (g.formals.zip args) t.value g.body

/-- **ITERATE TO A FIXED POINT.**  ⚠ Structural on the fuel — a plain `Nat` recursion. -/
def resolve (G : List SysGadget) : Nat → SysProg → SysProg
  | 0, p => p
  | f + 1, p => resolve G f (resolveStep G p)

/-- The fuel a listing needs: one level per declared gadget, plus one.  ★ Derived from the table
rather than chosen, so it cannot be too small. -/
def resolveFuel (G : List SysGadget) : Nat := G.length + 1

/-- **THE RESOLVED PROGRAM OF A FILE** — what every column in this file must be applied to. -/
def resolved (f : SysFile) : SysProg :=
  resolve f.gadgets (resolveFuel f.gadgets) f.body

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

/-! ### ★★★ THE TIMING MODEL — ATOMIC, IN NANOSECONDS, AND WITH NO `d` IN IT.

⚠⚠⚠ **`d` IS A CODE PARAMETER AND HAS NO BUSINESS IN THE SYSTEM LAYER.**  `Compile.opHold d` prices
`gate2q` at `d`, `measure` at `d`, `route` at `d + 3n` — every duration in units of a surface-code
round.  That is the LOGICAL cost model, and it is wrong here twice over:

1. **THE LISTINGS ARE PHYSICAL.**  A census of `10_DJ` finds `H`, `CNOT`, `measure`,
   `alloc_ancilla`, `route`, `decode_syndrome`, `request_magic`, `pauli_frame_update` — and NOT ONE
   of them is a logical operation.  The `d` rounds are already unrolled into the extraction gadget's
   `for 0 ≤ r < 3` loop.  Pricing a physical CNOT at `d = 3` cycles charged it 3 µs where its own
   machine says 50 ns — a factor of SIXTY, on every gate in the corpus.
2. **THE SYSTEM LAYER DOES NOT KNOW ABOUT CODES.**  What survives here is hardware: how long a gate
   takes, how long a measurement takes, how long the decoder needs.  A code distance reaching this
   far down is the layering violation `Machine`'s own header warns about in the other direction.

★ SO EVERY HOLD IS AN ATOMIC MACHINE PARAMETER, READ FROM THE `machine { … }` BLOCK.  No `d`, no
cycles, no derived round counts — nanoseconds, from the parse. -/

/-- **THE PARSED MACHINE PARAMETERS** — everything the timing model needs, and nothing else.

⚠ NO `d`, NO `cycle_ns`.  A cycle is derived from these (`Machine.derivedCycleNs`) and a distance
belongs to the code; neither is an input here. -/
structure SysParams where
  gate1qNs : Nat
  gate2qNs : Nat
  measureNs : Nat
  resetNs : Nat
  routeLatencyNs : Nat
  decoderLatencyNs : Nat
  magicLatencyNs : Nat
  /-- ⚠ NONZERO BY CONSTRUCTION AT THE READER.  A Pauli-frame update is classical bookkeeping, but a
  ZERO duration is an occupancy that overlaps nothing — the exact cheat `VM.Occ.OK`'s `0 < dur`
  forbids and `VM.zero_duration_hides_conflicts` exhibits.  `Compile.opHold` sets it to `1` for
  precisely this reason, after being caught at `0`. -/
  frameUpdateNs : Nat
  deriving DecidableEq, Repr

/-- Read the parameters out of a parsed `machine { … }` block.  ⚠ `none` if any is missing — the
caller refuses rather than defaulting, which is `missingTunables`' whole job. -/
def paramsOf (ms : List (String × Nat)) : Option SysParams := do
  -- ⚠ THE LOOKUP IS INLINED: `declared` is defined in §5, below this section.
  let look : String → Option Nat := fun k => (ms.find? (fun q => q.1 == k)).map Prod.snd
  let g1 ← look "gate1q_ns"
  let g2 ← look "gate2q_ns"
  let me ← look "measure_ns"
  let re ← look "reset_ns"
  let ro ← look "route_latency_ns"
  let de ← look "decoder_latency_ns"
  let mg ← look "magic_state_latency_ns"
  some ⟨g1, g2, me, re, ro, de, mg, g1⟩

/-- **ONE INSTRUCTION'S DURATION, IN NANOSECONDS.**

★ THE ROUTE IS CONSTANT IN THE OPERAND COUNT — `Compile.routeHold d n = d + 3*n` is affine and this
deliberately is not.  The owner's model: bringing a group together costs a fixed average time
whatever its size.  `Compile.route_hold_grows_with_arity` remains true of the OLD model and is no
longer the one this layer uses. -/
def opHoldNs (P : SysParams) (k : SysOpKind) : Nat :=
  match k with
  | .gate1q _         => P.gate1qNs
  | .gate2q _         => P.gate2qNs
  | .measure _        => P.measureNs
  | .allocAncilla     => P.resetNs
  | .requestAncilla   => P.resetNs
  | .route            => P.routeLatencyNs
  | .decodeSyndrome _ => P.decoderLatencyNs
  | .requestMagic _   => P.magicLatencyNs
  | .pauliFrameUpdate => P.frameUpdateNs
  -- ⚠ A TRANSIT IS A MOVE BETWEEN ZONES and this corpus contains none; priced as a route, which is
  --   the same mechanism-free "bring things together" cost.  Stated rather than defaulted silently.
  | .transit _        => P.routeLatencyNs
  -- ★ `rounds` ROUNDS OF THE SURFACE CYCLE, and the cycle is DERIVED from the atomic latencies
  --   (4 CNOT layers + measure + reset) rather than declared.  ⚠ `rounds` is symbolic; a hold is a
  --   `Nat`, so this arm prices ONE round and `windows` multiplies at the parameter point.
  | .idleExtract _ _  => 4 * P.gate2qNs + P.measureNs + P.resetNs

/-- **THE HOLD, WHERE A SYMBOLIC FIELD CAN BE EVALUATED.**

⚠⚠⚠ `opHoldNs` TAKES NO `env`, SO `idle_extract`'s `rounds` WAS READ BY NOTHING.  A census of the
constructor found `rounds` bound as `_` at EVERY site: `kindCost`, `opHoldNs`, `occsOf`, `dropIdle`.
It parsed, pretty-printed and round-tripped, and no code consulted it — the same
written-in-every-listing-and-parsed-by-nothing shape `cycle_ns` had.

⚠⚠ AND `opHoldNs`'s OWN COMMENT ASSERTED A COMPENSATION THAT DID NOT EXIST: "this arm prices ONE
round and `windows` multiplies at the parameter point".  `windows` never multiplied.  So
`idle_extract patches=6 rounds=6767` occupied **1 000 ns** instead of 6.767 ms: the decoder load was
charged for ONE surface-code cycle at the start of the program rather than continuously, which is
the opposite of what "every logical qubit is constantly extracted" means.

★ `decode_syndrome` IS DELIBERATELY *NOT* SCALED.  `decoderLatencyNs` is a tunable CONSTANT — the
reaction budget — not a per-round cost, so scaling it by `rounds` would double-count. -/
def opHoldNsAt (P : SysParams) (env : String → Nat) (k : SysOpKind) : Nat :=
  match k with
  | .idleExtract _ r => max 1 (r.eval env) * (4 * P.gate2qNs + P.measureNs + P.resetNs)
  | k => opHoldNs P k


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
def windows (P : SysParams) (env : String → Nat) (p : SysProg) : List (Nat × Nat × SysOp) :=
  go [(0, p)] []
where
  go (stack : List (Nat × SysProg)) (acc : List (Nat × Nat × SysOp)) : List (Nat × Nat × SysOp) :=
    match stack with
    | [] => acc.reverse
    | (_, .skip) :: rest => go rest acc
    | (off, .op o) :: rest =>
      -- ⚠⚠⚠ **`Time.toNs`, NOT `.value.eval` — THE UNIT IS PART OF THE NUMBER.**  This walk read
      --   the numeral and DISCARDED the unit, while `opHoldNs` returns nanoseconds; a listing
      --   timed in µs therefore had its starts read as ns and its holds in ns, compressing the
      --   whole schedule by 1000×.  `95_ParallelExtraction_d3` peaked at **32** concurrent gates
      --   and **32** routing corridors under that reading against a supply of 4 — an entirely
      --   manufactured over-subscription.  `Time.toNs` had been PROVED CORRECT at `SysProg.lean:849`
      --   and had ZERO CALLERS ON THIS RAIL, which is the shape this repo keeps finding: the fix
      --   was written, verified, and never wired in.
      let s := off + Time.toNs env o.startAt
      -- ★ `opHoldOf`, NOT `opHold`: a `route` costs `base + 3·n` and an `allocAncilla`
      --   `base + n`, so pricing them by opcode alone under-charges every multi-qubit route.
      --   `Compile.opHold`'s own comment demanded this the moment a lowering emits either.
      -- ★ `opHoldNsAt`, so `idle_extract`'s `rounds` is finally READ.  Every other opcode is
      --   unchanged: `opHoldNsAt` falls through to `opHoldNs` for all of them.
      go rest ((s, s + opHoldNsAt P env o.kind, o) :: acc)
    | (off, .seq a b) :: rest => go ((off, a) :: (off, b) :: rest) acc
    | (off, .forRange _ lo hi period body) :: rest =>
      let n := hi.eval env - lo.eval env
      if n == 0 then go rest acc
      -- ⚠ THE PERIOD CARRIES A UNIT TOO, and a loop is where discarding it compounds by the
      --   trip count.  `01_primer.sysprog` writes `every 47100 µs` over an ns value.
      else go ((off + (n - 1) * Time.toNs env period, body) :: rest) acc
    -- ⚠⚠ AN UNRESOLVED CALL CONTRIBUTES NO WINDOW, so `makespan` under-reports by the callee's whole
    --   span and `serialFits`/`siteExclusive` see nothing to conflict.  This walk takes no gadget
    --   table by design — `resolve` is the one place the table is consulted, so there is one
    --   expansion and not two that can disagree.  Callers pass `resolved f`, and `hasCall` on the
    --   result is what proves they did.
    | (_, .call _ _ _) :: rest => go rest acc
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- The listing's makespan in cycles: the last window to close.

⚠ THIS IS NOT LITERALLY `Compile.lastEndAt`, AND THE DIFFERENCE IS STATED RATHER THAN HIDDEN.
`lastEndAt` recurses structurally on the `seq` spine — which overflows the stack on `60_GE2021` —
and it answers **0** on a `forRange`, leaving loop bodies to `Compile.sched_forRange_ops_fit`.  This
folds `Compile.opHold` over `opsOf` instead, so it is stack-safe and it DOES see loop bodies.
★ On any loop-free program the two agree, and `Pins.lean` checks that agreement against
`lastEndAt` directly rather than asserting it. -/
def makespan (P : SysParams) (env : String → Nat) (p : SysProg) : Nat :=
  (windows P env p).foldl (fun acc w => max acc w.2.1) 0

/-! ## §4. ★★ THE SYSTEM INVARIANTS.

Each is a decidable check over the parsed listing, and each is reported beside the count of
instructions that could have violated it. -/

/-- Time runs forward: starts are non-decreasing down the listing.
★ NOT refusal-satisfiable in an interesting way — every instruction is a chance to violate it. -/
def startsMonotone (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  let ss := (windows P env p).map (fun w => w.1)
  (ss.zip (ss.drop 1)).all (fun q => q.1 ≤ q.2)

/-- **NO TWO CONSECUTIVE INSTRUCTIONS OVERLAP.**  ⚠ This is a SERIAL-schedule property, not a
soundness requirement: a genuinely parallel listing SHOULD violate it, and the parallel-PPM work
exists to produce exactly that.  It is stated because every shipped listing IS serial, and a
regression that started overlapping windows would otherwise be invisible. -/
def serialFits (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  let ws := windows P env p
  (ws.zip (ws.drop 1)).all (fun q => q.1.2.1 ≤ q.2.1)

/-! ### Instructions sharing a named site must not hold it at the same time.

⚠ O(n²) in the worst case — it compares each instruction against LATER ones sharing a site.  Use
it on listings of a few thousand instructions; `Pins.lean` records which corpora it was run on. -/

/-- A window reduced to what exclusivity needs: `(start, end, the sites it holds)`.
★ A site is `(register, index)` — `a[0]` and `d[0]` are DIFFERENT QUBITS, and exclusivity must not
confuse them. -/
abbrev Occ := Nat × Nat × List (Reg × Nat)

/-- **THE PAIRWISE CHECK, AS A TOP-LEVEL FUNCTION.**

⚠ EXTRACTED FROM INSIDE `siteExclusive`, WHERE IT WAS A `let rec` AND THEREFORE UNNAMEABLE.  A
property of it could not be stated at all, so the SPACE dimension had a decidable check and no
theorem while the TIME dimension had `loadAt_le_peakSpec`.  `Laws.exclusive_sound` is what this
extraction is for. -/
def occDisjoint : List Occ → Bool
  | [] => true
  | (s, e, qs) :: rest =>
    rest.all (fun w => w.1 ≥ e || w.2.1 ≤ s || (w.2.2.all (fun q => !qs.contains q)))
      && occDisjoint rest

/-- The occupancy view of a program.

⚠⚠⚠ **`idleExtract` IS NOT AN EXCLUSIVE OCCUPANCY AND IS EXCLUDED HERE.**  Idle extraction is
what a patch does when nothing else claims it — it is the BACKGROUND SERVICE, not a claim on the
site.  Were it an occupancy, a listing that protects `q[0]` for its whole makespan would collide
with every operation on `q[0]`, and the only way to pass `siteExclusive` would be to leave logical
qubits unprotected — the exact opposite of the obligation `idleExtractOK` states.

★ IT STILL COSTS: `opHoldNs` gives it a real hold, `wDecodeAt` gives it `patches` decoders, and
`kindCost` gives it a syndrome round.  It is excluded from EXCLUSION only. -/
def occsOf (P : SysParams) (env : String → Nat) (p : SysProg) : List Occ :=
  ((windows P env p).filter (fun w => match w.2.2.kind with
      | .idleExtract _ _ => false
      | _ => true)).map (fun w =>
    (w.1, w.2.1, w.2.2.qubits.map (fun q => (q.reg, q.idx.eval env))))

def siteExclusive (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  occDisjoint (occsOf P env p)

/-- **MAGIC SUPPLY.**  `F` factories each yield one state every `distillPeriod` cycles, so a
schedule of makespan `M` may draw at most `F · ⌊M / distillPeriod⌋`.

⚠ `135` is `System/Compile.lean`'s own distillation period — the constant in `strideF`'s
`(135 + F - 1) / F`.  Quoted from there rather than re-chosen, so the two cannot drift.
⚠⚠ REFUSAL-SATISFIABLE: trivially true when `magic = 0`, which is every shipped listing.  Always
quote `SysWitness.magicDraws` beside it. -/
def distillPeriod : Nat := 135

/-- **THE SUPPLY CHECK AT A DECLARED PERIOD.**

⚠⚠ `distillPeriod := 135` IS A LEAN CONSTANT AND WAS THE ONLY PERIOD ANY LISTING COULD BE CHECKED
AT.  It is quoted from `Compile.strideF`, which is right for the GE2021 surface presets and wrong for
any machine with a different factory latency — and a listing had no way to say otherwise.  ★ The
period is a `machine { distill_period: … }` key now, and this is the arm that reads it. -/
def magicSupplyOKAt (P : SysParams) (F period : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  (costOf p).magic ≤ F * (makespan P env p / period)

/-- ⚠ THE LEGACY ARM, at the built-in period.  Kept so existing controls keep their meaning; every
file-level path goes through `magicSupplyOKAt` with the listing's own `distill_period`. -/
def magicSupplyOK (P : SysParams) (F : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  -- ⚠⚠⚠ **`P.magicLatencyNs`, NOT `distillPeriod`.**  `distillPeriod := 135` is a count of
  --   CYCLES and `makespan` is in NANOSECONDS, so this divided a nanosecond makespan by 135 and
  --   credited a 1 ms schedule with 7 444 distillation slots against 30 draws.  The check had
  --   STOPPED REFUSING — silently, at the ns migration, on a listing that had not changed.
  -- ★ `magicLatencyNs` is the machine's own factory latency, read from its `machine` block, so
  --   the period and the makespan are now the same kind of number by construction.
  magicSupplyOKAt P F P.magicLatencyNs env p

/-- **DECODER BACKLOG.**  A decode must finish within the reaction budget before anything may
condition on it, so an ADAPTIVE instruction must start at least `react` cycles after the end of the
decode that precedes it.

⚠⚠ REFUSAL-SATISFIABLE, and severely: no shipped listing marks a single instruction `adaptive`, so
this is true of all of them by having nothing to check.  `SysWitness.adaptiveOps` is the companion.
This is the check that distinguishes GE2021's "reaction limited" from "distillation limited", and
on the current corpus it distinguishes nothing. -/
def reactionOK (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  let ws := windows P env p
  let decodeEnds := ws.filterMap (fun w =>
    match w.2.2.kind with | .decodeSyndrome _ => some w.2.1 | _ => none)
  ws.all (fun w =>
    if w.2.2.adaptive then
      (decodeEnds.filter (fun e => e ≤ w.1)).all (fun e => e + P.decoderLatencyNs ≤ w.1)
    else true)

/-- **★★ A GADGET'S DECLARED SPAN MUST COVER ITS BODY.**

⚠⚠ **THIS IS THE ONE NUMBER IN A `.sysprog` THAT A HUMAN SUPPLIES AND NOTHING ELSE DERIVES**, which
makes it the free-lunch shape this repo keeps finding: an author who writes `spans 1 µs` over a
300 µs body gets a listing whose every call is priced at a three-hundredth of its cost, and every
downstream figure — makespan, serial fit, reaction budget — inherits it.  Nothing else in the file
can catch that, because the caller cannot see the body and the body cannot see the caller.

So the span is CHECKED against the body's own makespan, at the file's parameter point, with the same
`opHoldOf` model every other timing figure uses.  ★ `≤`, not `=`: a gadget may declare slack (a
caller wanting round numbers, a body whose last op is a `pauli_frame_update`), and slack is safe in
the direction that over-charges.  An UNDER-declared span is what this refuses.

⚠ A GADGET WHOSE BODY CONTAINS A CALL IS RESOLVED FIRST — otherwise its span would be checked against
a body priced at zero, which is the vacuity that would let the check pass on exactly the nested
gadgets it matters most for. -/
def gadgetSpanOK (P : SysParams) (env : String → Nat) (G : List SysGadget) (g : SysGadget) : Bool :=
  -- ⚠⚠ `Time.toNs`, NOT `.value.eval` — the SAME defect `windows` carried.  Harmless only while
  --   every listing happens to write `ns`; a gadget declaring `spans 4 µs` was compared against a
  --   nanosecond makespan and refused for being 1000× too short.
  makespan P env (resolve G (resolveFuel G) g.body) ≤ Time.toNs env g.span

def gadgetSpansOK (P : SysParams) (env : String → Nat) (G : List SysGadget) : Bool :=
  G.all (gadgetSpanOK P env G)

/-- The gadgets whose declared span is SHORT, with the two numbers — so a refusal names the gadget
and the gap rather than reporting a bare `false`. -/
def badSpans (P : SysParams) (env : String → Nat) (G : List SysGadget) : List (String × Nat × Nat) :=
  (G.filter (fun g => !gadgetSpanOK P env G g)).map (fun g =>
    (g.name, Time.toNs env g.span, makespan P env (resolve G (resolveFuel G) g.body)))

/-! ## §4b. ★★★ THE SPEC LAYER — THE SYSTEM PARAMETERS, AS PEAKS OVER TIME.

Everything above this point is an EXTENSIVE TOTAL: how many operations, how many bits, how long
altogether.  The quantities a machine is actually sized by are not totals — they are **maxima over
time**, and they are what a listing must be held to if "will this run on that machine" is to be a
question with an answer:

| the spec | what it is | the supply it is checked against |
|---|---|---|
| syndrome data bandwidth | peak bits/µs into the decoder | `Machine.syndromeBandwidth` |
| total running time | the makespan, WITH ITS UNIT | — (it is the answer) |
| max qubits in parallel | peak simultaneously-LIVE sites | `Machine.maxPatches` |
| max decoder service | peak concurrent `decode_syndrome` | `Machine.decoderService` |
| max T-factory service | peak concurrent `request_magic` | `Machine.factoryCount` |
| max routing service | peak concurrent `route` groups | `Machine.routingBandwidth` |

## ⚠⚠⚠ READ THIS BEFORE QUOTING ANY NUMBER BELOW

**ON A SERIAL LISTING EVERY PEAK IS THE LARGEST SINGLE INSTRUCTION'S WEIGHT.**  `serialFits` passes
on every listing in the corpus, which means no two windows overlap, which means every column here
degenerates to a maximum over ONE instruction at a time.  That is not a defect in these walks — it
is a true statement about a serial schedule — but a `peak_decoders: 1` obtained that way says
nothing about a decoder farm.  `overlapWitness` is the companion that makes it visible, and it must
be quoted beside every figure here exactly as `bands_declared` must be quoted beside `decode_bits`.

## ★ ONE WALK, SIX COLUMNS

All six are the peak of a step function over the same `windows`, differing only in the WEIGHT each
instruction contributes.  A separate walk per column is how six numbers come to disagree about what
"at the same time" means. -/

/-- One instruction's occupancy interval `[start, end)` and the instruction itself. -/
abbrev Window := Nat × Nat × SysOp

/-! ### ⚠⚠⚠ THE SORT IS INSERTION, NOT `List.mergeSort`, AND THAT IS WHAT MAKES A SPEC PROVABLE.

`List.mergeSort` **DOES NOT REDUCE IN THE KERNEL** — measured, and not at scale: `decide +kernel`
fails on `[3,1,2].mergeSort (· ≤ ·) = [1,2,3]`.  Every column built on it was therefore opaque to
`rfl`, to `decide` and to `decide +kernel`, so not one fact about a listing's SPEC could be a
theorem; only a `#guard`.  `windows` and `costOf` reduce fine, so the sort was the whole remainder.

★ INSERTION SORT IS STRUCTURAL ON THE LIST and reduces.

⚠ **AND IT IS O(n²) IN THE WORST CASE, WHICH IS ACCEPTABLE HERE FOR A REASON THAT IS ABOUT THE DATA,
NOT ABOUT THE ALGORITHM.**  `windows` yields events in PROGRAM ORDER, and a listing's start times are
non-decreasing down the text — `startsMonotone` is checked, and every serial listing satisfies it —
so the input is already sorted and `sortBy` is O(n) on it: `sortBy (x :: xs)` sorts the tail and
inserts `x`, and on ascending input `x` belongs at the front.  The listings that are NOT sorted are
the deliberately-parallel ones, and they are tiny (212 and 8 instructions).  A future listing that is
both large AND badly out of order would degrade, and this is the note that says so. -/

/-- Insert into a DESCENDING list.  ⚠ `le` is a `Bool`, so no `Decidable` instance has to reduce. -/
def insertDesc {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le y x then x :: y :: ys else y :: insertDesc le x ys

/-- **INSERTION SORT, DESCENDING-ACCUMULATOR THEN REVERSED.**

⚠⚠ **THE SHAPE IS FORCED BY A STACK OVERFLOW, NOT CHOSEN.**  The obvious
`sortBy le (x :: xs) = insertBy le x (sortBy le xs)` recurses once per element, and `20_Grover`
resolves to 38 879 instructions = 77 758 sweep events: Lean died with `0xC0000409` — the very
failure this rail already documents for `prettyAt`, `costOf` and `parseBlock`.

★ SO THE OUTER LOOP IS A `foldl` (tail-recursive, no stack growth) OVER A **DESCENDING**
ACCUMULATOR, REVERSED AT THE END.  `List.reverse` is tail-recursive too, so the only recursion left
is `insertDesc`, whose depth is the INSERTION POSITION.

⚠ AND THAT DEPTH IS `1` ON THE DATA THIS ACTUALLY RUNS ON, which is why descending-then-reverse
rather than ascending.  `windows` yields events in PROGRAM ORDER and `startsMonotone` — checked on
every serial listing — says start times are non-decreasing down the text.  So each new event is the
new maximum, `le y x` holds at the head, and it is placed in O(1) without recursing.  An ascending
accumulator would put every element at the END and recurse the full length: the same overflow, moved.

⚠ A listing that is BOTH large AND badly out of time order would still recurse deeply.  That listing
would already have failed `startsMonotone`, and this note is the record that the bound is a property
of the DATA, not of the algorithm. -/
def sortBy {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  (l.foldl (fun acc x => insertDesc le x acc) []).reverse

/-- **THE SWEEP LINE.**  The maximum, over all instants, of the total weight of the windows covering
that instant.

⚠⚠ **AT EQUAL TIME, ENDS ARE PROCESSED BEFORE STARTS, AND THAT IS LOAD-BEARING.**  A window is
HALF-OPEN `[s, e)`, so an instruction ending at `t` does NOT overlap one starting at `t`.  Ordering
starts first would report an overlap of one on every back-to-back pair — which is to say it would
make every SERIAL listing in this corpus look parallel, and every column below would be off by one
in the direction that flatters.

⚠ `O(n log n)`, not the obvious `O(n²)` "for each start, sum the covering windows".  `20_Grover`
resolves to 38 879 instructions; the quadratic form is 1.5 × 10⁹ steps and does not elaborate. -/
def peakOf (w : SysOp → Nat) (ws : List Window) : Nat :=
  -- (time, isStart, weight)
  let evs : List (Nat × Bool × Nat) :=
    ws.flatMap (fun x => [(x.1, true, w x.2.2), (x.2.1, false, w x.2.2)])
  let key : (Nat × Bool × Nat) → Nat × Nat := fun e => (e.1, if e.2.1 then 1 else 0)
  let sorted := sortBy (fun a b =>
    decide ((key a).1 < (key b).1)
      || ((key a).1 == (key b).1 && decide ((key a).2 ≤ (key b).2))) evs
  (sorted.foldl (fun (acc : Nat × Nat) e =>
    let cur := if e.2.1 then acc.1 + e.2.2 else acc.1 - e.2.2
    (cur, max acc.2 cur)) (0, 0)).2

/-- **⚠ THE ANTI-VACUITY COMPANION — how many windows overlap ANY other.**

`0` means the schedule is serial and every peak above is a maximum over one instruction at a time.
A `peak_decoders: 1` beside an `overlap: 0` is a statement about a single decode, not about a
decoder farm.

⚠⚠ **A SWEEP, NOT THE OBVIOUS `ws.filter (ws.any …)`.**  I wrote the quadratic form first, two lines
under the comment on `peakOf` explaining why the quadratic form does not elaborate.  At 38 879
windows it is 1.5 × 10⁹ interval tests and it hangs.

★ SORTED BY START, one pass.  A window overlaps something EARLIER iff its start precedes the
greatest end seen so far; it overlaps something LATER iff the NEXT window's start precedes its own
end — and because the starts are sorted, the next start is the earliest of all later starts, so that
single comparison covers every later window. -/
def overlapWitness (ws : List Window) : Nat :=
  let sorted := sortBy (fun a b => decide (a.1 ≤ b.1)) ws
  -- ⚠ `decide`, not `<`: `Nat`'s `<` is a `Prop`, and a `List Prop` is not a `List Bool`.
  -- ⚠⚠ **CONSED AND REVERSED, NOT `acc ++ [x]`.**  A list append inside a fold is O(n²) — the SAME
  --    quadratic this function was rewritten to avoid, reintroduced two lines below the comment
  --    explaining it.  At 38 879 windows the append form does not terminate in any useful time.
  let earlier : List Bool :=
    (sorted.foldl (fun (acc : Nat × List Bool) x =>
      (max acc.1 x.2.1, decide (x.1 < acc.1) :: acc.2)) (0, [])).2.reverse
  let later : List Bool :=
    (sorted.zip (sorted.drop 1)).map (fun q => decide (q.2.1 < q.1.2.1)) ++ [false]
  ((earlier.zip later).filter (fun q => q.1 || q.2)).length

/-! ### The six weights. -/

/-- ⚠⚠ **AN `idle_extract` OCCUPIES ONE DECODER LANE PER PATCH, CONCURRENTLY.**  That is the whole
reason the instruction exists: `20_Grover` holds ~76 patches live, so its real decoder demand is ~76
continuous lanes, and the corpus reported `peak_decoders: 1` because only EXPLICIT decodes counted.
⚠ Needs the parameter point to evaluate `patches`, which is why this weight takes `env`. -/
def wDecodeAt (env : String → Nat) (o : SysOp) : Nat :=
  match o.kind with
  | .decodeSyndrome _ => 1
  | .idleExtract p _  => p.eval env
  | _ => 0

/-- **★★★ THE CONTROL-PLANE WEIGHT: one gate occupies one control channel.**

⚠⚠ `Machine.maxParallelGates` bounds this and nothing else.  A device with ten thousand patches may
still drive only `k` gates in one instant — the waveform generators / AOD channels / control lines are
finite — and until this column existed a schedule firing 900 CNOTs at once passed every check.

⚠ MEASUREMENT AND RESET ARE NOT COUNTED, and that is a MODELLING CHOICE, not an oversight: they run
on the readout chain, which `bandwidth` already bounds.  Counting them here would bound one physical
resource twice and make the two columns disagree about the same instant. -/
def wGate (o : SysOp) : Nat :=
  match o.kind with
  | .gate1q _ => 1
  | .gate2q _ => 1
  | _ => 0

def wDecode (o : SysOp) : Nat := match o.kind with | .decodeSyndrome _ => 1 | _ => 0
def wMagic (o : SysOp) : Nat := match o.kind with | .requestMagic _ => 1 | _ => 0
def wRoute (o : SysOp) : Nat := match o.kind with | .route => 1 | _ => 0

/-- **THE SYNDROME RATE OF ONE DECODE**, in bits per µs — the bits it ingests, spread over the
window it holds.

⚠ CEILING, not truncation: a decode carrying 24 bits in a 3 µs window needs 8 bits/µs, and one
carrying 25 needs 9, not 8.  Rounding down is the direction that under-sizes the link.

⚠⚠ **THE UNIT RECONCILIATION IS STATED, NOT ASSUMED.**  `Machine.syndromeBandwidth` is documented as
*"stabilizer checks per cycle the readout link can carry"* — CHECKS per CYCLE.  This is BITS per µs.
The two coincide only because one check contributes one bit per round and this corpus runs at
1 cycle = 1 µs.  Both halves of that are true here and neither is true in general; a listing at a
different cycle duration must convert. -/
def opSyndromeRate (P : SysParams) (env : String → Nat) (o : SysOp) : Nat :=
  let bits := bandBits env o.reads
  -- ⚠⚠⚠ **BITS PER µs, AND THE DIVISOR IS IN ns.**  The key is `bandwidth_bits_us` and the
  --   supply it is compared against (`syndromeBandwidth`) is in bits/µs, but `opHoldNs` returns
  --   NANOSECONDS — so this divided bits by a thousand times too large a number and the column
  --   collapsed to 1 on every listing, roughly 1000× permissive.  It read 24 and 32 under the old
  --   cycle model and 1 after the ns migration, which is the shape of a unit defect, not of a
  --   quieter schedule.
  -- ★ CEILING, not truncation: a decode carrying 24 bits in a 3 µs window needs 8 bits/µs, and
  --   one carrying 25 needs 9.  Rounding down is the direction that under-sizes the link.
  let holdNs := opHoldNs P o.kind
  if holdNs == 0 then bits else (bits * 1000 + holdNs - 1) / holdNs

/-! ### ★★ PEAK LIVE QUBITS — the one column that is not a plain window weight.

⚠⚠ **"HOW MANY QUBITS DOES THIS TOUCH AT ONCE" AND "HOW BIG A MACHINE DOES IT NEED" ARE DIFFERENT
QUESTIONS, AND ONLY THE SECOND IS A SPEC.**  An instruction's `qubits` list is its instantaneous
WIDTH; a qubit's LIFETIME runs from the `alloc_ancilla` that resets it to the `consumes` that
retires it, and a listing may hold a hundred ancillas live while touching two.  Sizing a board by
the first under-counts by the whole idle population.

★ THE PROGRAM SAYS BOTH, which is why both are computable here: `allocAncilla` names what it opens
and `SysOp.consumes` names what it closes.  `SysOp.consumes`' own docstring is the argument for why
the second exists — *"WHICH OPERAND DIES IS A PROPERTY OF THE PROGRAM, NOT OF THE OPCODE"*. -/

/-- Peak simultaneously-live sites.  ⚠ A site is `(register, index)`: `a[0]` and `d[0]` are DIFFERENT
QUBITS, and collapsing them is the defect `Reg` exists to prevent. -/
def peakLive (env : String → Nat) (ws : List Window) : Nat :=
  let evs := sortBy (fun a b => decide (a.1 ≤ b.1)) ws
  (evs.foldl (fun (acc : List (Reg × Nat) × Nat) x =>
    let o := x.2.2
    let opened : List (Reg × Nat) :=
      match o.kind with
      | .allocAncilla | .requestAncilla => o.qubits.map (fun q => (q.reg, q.idx.eval env))
      | _ => []
    let closed : List (Reg × Nat) := o.consumes.map (fun q => (q.reg, q.idx.eval env))
    let live := (acc.1 ++ opened.filter (fun s => !acc.1.contains s)).filter
                  (fun s => !closed.contains s)
    (live, max acc.2 live.length)) ([], 0)).2

/-- Peak instantaneous WIDTH — sites named at once.  ★ Kept beside `peakLive` because the two answer
different questions and quoting one as the other is the mis-sizing above. -/
def peakWidth (ws : List Window) : Nat := peakOf (fun o => o.qubits.length) ws

/-! ### ★★ TOTAL RUNNING TIME, WITH ITS UNIT.

⚠ `makespan` is a bare `Nat` of cycles, and `SysProg.lean` §1b spends a page arguing that a bare
number is not a time — *"Two definitions of the GE2021 magic bank coexisted, one quoting 12000 and
the other 135, both bare `Nat`s.  They were not in disagreement by 89× — they were in DIFFERENT
UNITS."*  A SPEC that a machine is sized by must not repeat that. -/

/-- The makespan as a `Time`.  ⚠ `.us` because `opHold` counts surface-code cycles and this corpus
declares `# cycle = 1000 ns`; a listing at another cycle duration must convert at its own header. -/
def makespanTime (P : SysParams) (env : String → Nat) (p : SysProg) : Time :=
  -- ⚠⚠⚠ `.ns`, NOT `.us`.  `makespan` is a fold over `windows`, whose ends are `opHoldNs` —
  --   NANOSECONDS.  Stamping `.us` on it multiplied every downstream `Time.toNs` of this value by
  --   1000.  It was invisible while `windows` discarded units; wiring `Time.toNs` in made it live.
  ⟨.lit (makespan P env p), .ns⟩

/-! ### ★ THE SIX COLUMNS, over a program. -/

structure SysSpec where
  /-- Peak bits/µs into the decoder. -/
  bandwidth   : Nat
  /-- Makespan, in **NANOSECONDS**.
⚠⚠ IT WAS CALLED `runtimeUs` AND REPORTED UNDER THE KEY `runtime_us`, AND IT WAS NEVER µs —
`makespan` folds `opHoldNs`.  The name was the only thing saying otherwise, and a name is exactly
what a reader trusts instead of checking.  Renamed rather than divided: dividing would lose the
resolution the ns model exists to provide. -/
  runtimeNs   : Nat
  /-- Peak simultaneously-live qubits. -/
  peakQubits  : Nat
  /-- Peak instantaneous width — sites named at once. -/
  peakWidth   : Nat
  /-- Peak concurrent decoder lanes. -/
  peakDecode  : Nat
  /-- Peak concurrent factory draws. -/
  peakMagic   : Nat
  /-- Peak concurrent routing corridors. -/
  peakRoute   : Nat
  /-- ★ Peak concurrent GATES — the control-plane demand.  Bounded by `max_parallel_gates`. -/
  peakGates   : Nat
  /-- ⚠⚠ THE COMPANION.  `0` ⇒ the schedule is serial and every peak above is a maximum over ONE
  instruction; the columns are true and they are about nothing interesting. -/
  overlap     : Nat
  deriving DecidableEq, Repr

def specOf (P : SysParams) (env : String → Nat) (p : SysProg) : SysSpec :=
  let ws := windows P env p
  { bandwidth  := peakOf (opSyndromeRate P env) ws
    runtimeNs  := makespan P env p
    peakQubits := peakLive env ws
    peakWidth  := peakWidth ws
    peakDecode := peakOf (wDecodeAt env) ws
    peakMagic  := peakOf wMagic ws
    peakRoute  := peakOf wRoute ws
    peakGates  := peakOf wGate ws
    overlap    := overlapWitness ws }

/-! ### ★★★ **EVERY LIVE LOGICAL QUBIT MUST BE UNDER IDLE EXTRACTION — ENFORCED.**

⚠⚠⚠ A LOGICAL QUBIT IS NOT PROTECTED BY BEING ALLOCATED; IT IS PROTECTED BY BEING MEASURED.  A patch
holding data between operations is extracted and decoded every round, and a listing that names a
patch without covering it is describing a qubit that is decohering.  This is the check that says so.

★ IT IS A COVERAGE CONDITION, NOT A CONVENTION: the patch count an `idle_extract` declares must
reach every patch the program names.  `idle_extract` being merely PRESENT is not enough. -/

/-- Distinct logical patches the program names — `q[..]` sites only.
⚠ `d[..]`/`a[..]` are PHYSICAL and are not logical qubits; counting them here would inflate the
obligation and make it unsatisfiable. -/
def patchesNamed (env : String → Nat) (p : SysProg) : Nat :=
  (((opsOf p).flatMap (fun o => o.qubits.filterMap (fun q =>
      if q.reg == .patch then some (q.idx.eval env) else none))).eraseDups).length

/-- The widest idle-extraction coverage the listing declares. -/
def idleCover (env : String → Nat) (p : SysProg) : Nat :=
  (opsOf p).foldl (fun acc o =>
    match o.kind with
    | .idleExtract pc _ => max acc (pc.eval env)
    | _ => acc) 0

/-- **THE OBLIGATION.**  Every named patch is covered by an `idle_extract`.

⚠⚠ REFUSAL-SATISFIABLE WHEN THE PROGRAM NAMES NO PATCH — a purely physical listing has nothing to
protect and passes trivially.  `patchesNamed` is the companion and must be quoted beside it. -/
def idleExtractOK (env : String → Nat) (p : SysProg) : Bool :=
  patchesNamed env p ≤ idleCover env p

/-- ⚠⚠⚠ **THE NEGATIVE CONTROL'S INSTRUMENT.**  The same program with its idle extraction DELETED.

A gate that no listing can fail is not a gate.  `idleExtractOK` is checked on nine shipped listings
and passes on all nine — which is exactly the shape of a check that cannot fail.  `dropIdle` produces
the counterexample from the artifact ITSELF rather than from a hand-built term, so the control is
about the real corpus and not about a fiction.

★ IT IS NOT A REPAIR.  Nothing calls it outside the controls; a listing is fixed by WRITING the
instruction, never by relaxing the obligation. -/
def dropIdle : SysProg → SysProg
  | .skip => .skip
  | .op o => match o.kind with
             | .idleExtract _ _ => .skip
             | _ => .op o
  | .seq a b => .seq (dropIdle a) (dropIdle b)
  | .call n args t => .call n args t
  | .forRange v lo hi pd b => .forRange v lo hi pd (dropIdle b)

/-- ⚠ THE PATCHES LEFT UNPROTECTED — named, minus covered. -/
def uncoveredPatches (env : String → Nat) (p : SysProg) : Nat :=
  patchesNamed env p - idleCover env p

/-- ⚠ THE EXERCISE COUNTS.  Every invariant above is returned with the number of instructions that
could have falsified it; a `true` beside a `0` is a claim about nothing. -/
structure SysWitness where
  instructions : Nat
  magicDraws   : Nat
  adaptiveOps  : Nat
  bandDecls    : Nat
  loops        : Nat
  /-- ★ CALL SITES IN THE UNRESOLVED PROGRAM, and gadgets declared.  ⚠ These are the companions for
  the blindness `opsOf` has by construction: `instructions` is counted on the RESOLVED program, and
  these two say how much of it came from gadgets rather than from the program body. -/
  callSites    : Nat
  gadgets      : Nat
  deriving DecidableEq, Repr

def countAdaptive (p : SysProg) : Nat :=
  ((opsOf p).filter (fun o => o.adaptive)).length

/-- ⚠ Loops need their own walk: `opsOf` deliberately forgets that a body was a loop body. -/
def countLoops (p : SysProg) : Nat := Parser.countLoopsOf p

/-- ⚠ `p` IS THE RESOLVED PROGRAM and `raw` the listing as written — the two are different objects
and the witness quotes both.  `callSites` read off the resolved program would always be `0`. -/
def witnessOf (env : String → Nat) (G : List SysGadget) (raw p : SysProg) : SysWitness :=
  ⟨(costOf p).ops, (costOf p).magic, countAdaptive p, (volumeOf env p).declaring, countLoops p,
   Parser.countCallsOf raw, G.length⟩

/-! ## §5. The `resource` line, read off the same text. -/

private def noComment (s : String) : String := (s.splitOn "#").headD s

/-- `<kw> { k: v, … }` — ONE reader for all three declaration blocks.  Tolerant of a block spanning
lines.

★ GENERALISED FROM `parseResource` RATHER THAN COPIED.  `resource`, `spec` and `machine` have the
same shape and three readers for one shape is how three blocks come to disagree about what a
trailing brace means. -/
def parseBlockKV (kw : String) (src : String) : List (String × Nat) :=
  let ls : List String := (src.splitOn "\n").map (fun l => tr (noComment l))
  let bodies : List String := ls.filterMap (fun l =>
    if l.startsWith kw then
      let r := tr (drp kw.length l)
      let r := if r.startsWith "{" then tr (drp 1 r) else r
      let r := if r.endsWith "}" then tr (dpe 1 r) else r
      some r
    else none)
  (bodies.flatMap (fun b => b.splitOn ",")).filterMap (fun kv =>
    match kv.splitOn ":" with
    | [k, v] => ((tr v).toNat?).map (fun n => (tr k, n))
    | _      => none)

def parseResource (src : String) : List (String × Nat) := parseBlockKV "resource" src

/-- Look up a declared key. -/
def declared (rs : List (String × Nat)) (k : String) : Option Nat :=
  (rs.find? (fun p => p.1 == k)).map Prod.snd

/-! ## §5b. ★★★ THE THREE BLOCKS — three questions, one declaration mechanism.

    resource { ops: 2049, gate2q: 912, … }        HOW MUCH WORK?      counted, extensive
    spec     { peak_qubits: 44, runtime_us: … }   HOW BIG A MACHINE?  computed, PEAKS
    machine  { qubits: 2048, decoders: 4, … }     WHAT HAVE WE GOT?   given, the SUPPLY

⚠⚠ **`resource` AND `spec` ARE DIFFERENT KINDS AND MUST NOT SHARE A BLOCK.**  Both are derived from
the parse, so folding the peaks into `resource` would have been one fewer production — but the two
answer different questions and a reader who adds them, or compares one file's `ops` against
another's `peak_qubits`, is making a category error the syntax should not permit.  A total is
additive across composition; a peak is a MAXIMUM.

★ **AND `machine` IS THE ONLY BLOCK THAT IS NOT DERIVED.**  It is an INPUT — the assumption half,
exactly as `assumes`/`ensures` split at every layer above.  The obligation is then two-sided and
both sides are checked:

    spec = computed(listing)         ⇐ the listing does not misstate its own demand
    spec ≤ machine                   ⇐ the demand fits the supply

⚠ A listing with no `machine` block states no target and the second half passes VACUOUSLY.  That is
the same absent-declaration vacuity `resourceKeysPresent` exists for, and it is reported the same
way. -/

/-- The six spec columns as declarable keys.  ⚠ `d` and `env` are the listing's OWN — a peak
computed at a different distance or parameter point is a number about a different schedule. -/
def specKeys (P : SysParams) (env : String → Nat) (p : SysProg) : List (String × Nat) :=
  let s := specOf P env p
  [("bandwidth_bits_us", s.bandwidth), ("runtime_ns", s.runtimeNs),
   ("peak_qubits", s.peakQubits), ("peak_width", s.peakWidth),
   ("peak_decoders", s.peakDecode), ("peak_factories", s.peakMagic),
   ("peak_routes", s.peakRoute),
   ("peak_gates", s.peakGates),
   -- ★ THE COMPANION TRAVELS IN THE BLOCK, not in a comment.  `overlap: 0` beside
   --   `peak_decoders: 1` is what says the second is a claim about ONE instruction.
   ("overlap", s.overlap)]

def specKeyNames : List String :=
  ["bandwidth_bits_us", "runtime_ns", "peak_qubits", "peak_width", "peak_decoders",
   "peak_factories", "peak_routes", "peak_gates", "overlap"]

/-- **EVERY `spec` KEY THE LISTING WRITES MUST EQUAL WHAT THE WALKS COMPUTE.**

⚠ A key the listing does NOT write is not checked, so a listing writing NOTHING passes.  That is the
same absent-declaration vacuity `resourceKeysPresent` exists for, and `specKeysPresent` below is the
companion that makes it visible. -/
def specSpecOK (P : SysParams) (env : String → Nat) (p : SysProg) (ss : List (String × Nat)) : Bool :=
  (specKeys P env p).all (fun kv =>
    match declared ss kv.1 with
    | some dv => dv == kv.2
    | none    => true)

/-- **⚠ WHICH SPEC KEYS THE LISTING ACTUALLY WRITES — THE ANTI-VACUITY COMPANION FOR `specSpecOK`.**

⚠⚠ **IT WAS MISSING, AND IT IS THE ONE COMPANION THIS BLOCK DID NOT HAVE.**  The resource block has
`resourceKeysPresent`, the machine block has `machineKeysPresent`, and both are printed on every
build precisely so a green verdict cannot be read as "checked" when it means "compared nothing".
The `spec` block — the six quantities a machine is SIZED by — had no such companion, so
`specSpecOK … [] = true` and the build line still printed a confident `★★ SPEC:` row computed from
the walk.  An empty declaration and a fully-checked one were indistinguishable in the report.

★ `specOf` is not consulted here.  Presence is a property of the TEXT, and computing it from the
walk would make the companion agree with the thing it exists to audit. -/
def specKeysPresent (ss : List (String × Nat)) : List String :=
  specKeyNames.filter (fun k => (declared ss k).isSome)

/-- ★ The supply keys a `machine` block may name, each paired with the DEMAND it bounds.

⚠ THE PAIRING IS THE WHOLE CONTENT OF THIS TABLE and it is written once.  A per-key `if` scattered
through the checker is how `decoders` comes to be compared against the bandwidth. -/
def supplyPairs (P : SysParams) (env : String → Nat) (p : SysProg) : List (String × Nat) :=
  let s := specOf P env p
  [("qubits", s.peakQubits), ("decoders", s.peakDecode), ("factories", s.peakMagic),
   ("bandwidth", s.bandwidth), ("routes", s.peakRoute),
   -- ★ THE CONTROL LIMIT.  Demand is `peak_gates`; supply is what the hardware can drive at once.
   ("max_parallel_gates", s.peakGates)]

def machineKeyNames : List String :=
  ["qubits", "decoders", "factories", "bandwidth", "routes", "max_parallel_gates"]

/-- **THE DEMANDS THAT DO NOT FIT** — key, supplied, demanded.  `[]` is the passing verdict, and a
failure names the gap rather than reporting a bare `false`. -/
def overSupply (P : SysParams) (env : String → Nat) (p : SysProg) (ms : List (String × Nat)) :
    List (String × Nat × Nat) :=
  (supplyPairs P env p).filterMap (fun kv =>
    match declared ms kv.1 with
    | some have_ => if kv.2 ≤ have_ then none else some (kv.1, have_, kv.2)
    | none => none)

def machineFits (P : SysParams) (env : String → Nat) (p : SysProg) (ms : List (String × Nat)) : Bool :=
  (overSupply P env p ms).isEmpty

/-- Which supply keys the listing actually declares.  ★ The anti-vacuity companion for `machineFits`
— an empty list means the fit check compared nothing. -/
def machineKeysPresent (ms : List (String × Nat)) : List String :=
  machineKeyNames.filter (fun k => (declared ms k).isSome)

/-! ### ★★★ THE SUPPLY SIDE IS A `Machine`, NOT A SET OF NUMBERS IN A TEXT FILE.

⚠⚠ **THIS IS THE CONSOLIDATION.**  `System/Machine.lean` has declared `maxPatches`,
`decoderService`, `factoryCount`, `syndromeBandwidth` and `routingBandwidth` all along — and nothing
read a `.sysprog`, so the system layer grew 46 SUPERSEDED modules re-modelling those same quantities
with numbers that contradict each other (rival device totals 22 071 129 vs 19 248 768, rival factory
counts 1093 vs 28).  A `machine { … }` block whose numbers were invented HERE would be the
forty-seventh.

⇒ The block is the PROJECTION OF A `Machine` RECORD, and `Pins` holds the text and the record equal.
A listing that names a machine is naming one that exists in Lean. -/

/-- **★★★ THE TIMING PARAMETERS OF A `Machine`, TOTAL — NO `Option`, NO DEFAULT.**

⚠⚠ EVERY FIELD IS A PROJECTION, NOT A CHOICE.  `decoderLatencyNs` is the machine's own
`reactionNs`; `magicLatencyNs` is `factoryPeriodCycles` AT THE MACHINE'S OWN CYCLE, so a preset that
changes its clock changes its distillation latency and the two cannot drift; `frameUpdateNs` is one
single-qubit gate, since a Pauli frame update IS a classical bookkeeping step costed at that.

★ THIS IS THE BRIDGE `paramsOf` COULD NOT BE.  `paramsOf` reads a TEXT and must return `Option`
because a text can under-declare; a `Machine` record cannot, so this one is total. -/
def paramsOfMachine (M : FormalRV.System.Machine.Machine) : SysParams :=
  { gate1qNs := M.gate1qNs, gate2qNs := M.gate2qNs, measureNs := M.measureNs,
    resetNs := M.resetNs, routeLatencyNs := M.routeLatencyNs,
    decoderLatencyNs := M.reactionNs,
    magicLatencyNs := M.factoryPeriodCycles * M.cycleTimeNs,
    frameUpdateNs := M.gate1qNs }

/-- The supply a `Machine` offers, in the `machine { … }` block's own keys.

⚠ `runtime_us` IS NOT A MACHINE FIELD and is deliberately absent: a machine does not impose a
deadline, a MISSION does.  A listing wanting one declares it in its own block, and `overSupply`
checks whatever is declared. -/
def machineSupply (M : FormalRV.System.Machine.Machine) : List (String × Nat) :=
  [("qubits", M.maxPatches), ("decoders", M.decoderService),
   ("factories", M.factoryCount), ("bandwidth", M.syndromeBandwidth),
   ("routes", M.routingBandwidth), ("max_parallel_gates", M.maxParallelGates)]

/-- **THE MACHINE'S TUNABLES** — the knobs that are not supply BOUNDS but still parameterise every
check: the code distance, the reaction budget, the clock, and the factory latency.

⚠⚠ THEY WERE SCATTERED: `d`/`react`/`factories` in a `#` comment, the clock in a `#` comment nothing
parsed, and the distillation period as a Lean constant (`distillPeriod := 135`) no listing could
override.  A tunable that lives in the checker is not tunable.

★ `overSupply` looks up only the keys `supplyPairs` names, so these ride in the same block without
being read as ceilings — one block, one place a reader looks for "what machine is this", and no
second syntax for the half of a machine that is not a bound. -/
def machineTunables (M : FormalRV.System.Machine.Machine) : List (String × Nat) :=
  -- ⚠⚠ **`d` IS GONE FROM THIS BLOCK.**  A code distance is a QEC-layer parameter and the system
  --    layer knows hardware latencies and service capacities, not codes.  It was here only because
  --    `Compile.opHold` priced every duration in surface-code ROUNDS; `opHoldNs` replaced that with
  --    atomic nanoseconds and nothing below needs a distance any more.
  [-- ★ ATOMIC HARDWARE, IN NANOSECONDS — what a datasheet quotes.  The surface-code cycle is
   --   DERIVED from these (`Machine.derivedCycleNs`) and is deliberately NOT a key: a cycle is a
   --   CONSEQUENCE of the hardware, not a knob, and declaring it would let a listing assert a cycle
   --   its own gate times contradict.
   ("gate1q_ns", M.gate1qNs), ("gate2q_ns", M.gate2qNs),
   ("measure_ns", M.measureNs), ("reset_ns", M.resetNs),
   -- ★ TUNABLE CONSTANT LATENCIES, IN NANOSECONDS.
   -- ⚠ `route_latency_ns` IS CONSTANT IN THE OPERAND COUNT by design — see `Machine.routeLatencyNs`
   --   and the conflict it declares with `Compile.routeHold`'s affine `d + 3n`.
   ("route_latency_ns", M.routeLatencyNs),
   ("decoder_latency_ns", M.reactionNs),
   ("magic_state_latency_ns", M.factoryPeriodCycles * M.cycleTimeNs)]

/-- Render a `Machine` as the block a listing declares — so the text is generated from the record
and the two cannot drift.

⚠ `runtime_us` IS GONE.  A deadline is a property of a MISSION, not of a machine, and carrying it
here made `renderMachine` take an argument that had nothing to do with the record. -/
def renderMachine (M : FormalRV.System.Machine.Machine) : String :=
  "machine { " ++ String.intercalate ", "
    ((machineSupply M ++ machineTunables M).map
      (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

/-! ### ★★★ EVERY TUNABLE IS READ FROM THE FILE — the accessors, and the refusal.

⚠⚠⚠ **A TUNABLE THE LISTING DECLARES AND THE CHECKER IGNORES IS WORSE THAN ONE IT NEVER DECLARED.**
It reads as a knob and it is a decoration.  This layer shipped four of them:

| tunable | was | now |
|---|---|---|
| `d` | `f.header.d.getD 27` in `Spec`, `getD 3` in `Pins` — TWO defaults for one parameter | `dOf`, one accessor |
| cycle duration | written `# cycle = 1000 ns` in every listing, **parsed by nothing**; `.us` hard-coded | `cycleNsOf` |
| distillation period | `distillPeriod : Nat := 135`, a Lean constant | `distillOf`, from `machine { }` |
| `react`, `factories` | read from the header only | `reactOf` / `factoriesOf`, machine block first |

★ THE MACHINE BLOCK IS CONSULTED FIRST AND THE `#` HEADER IS THE FALLBACK, because the block is the
projection of a `Machine` record and the header is prose that predates it.  ⚠ Where BOTH are present
they must agree — `#sys_resource` refuses otherwise, which is the control that makes having two
places to write a number safe rather than merely convenient. -/

/-- ⚠ `none` MEANS THE LISTING DID NOT DECLARE IT.  Callers must refuse rather than default — a
default is how a listing gets priced at a distance it never named. -/
def tunable (f : SysFile) (ms : List (String × Nat)) (key : String) (fromHeader : Option Nat) :
    Option Nat :=
  match declared ms key with
  | some v => some v
  | none   => fromHeader

def dOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "d" f.header.d
def reactOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "decoder_latency_ns" f.header.react
def factoriesOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "factories" f.header.factories
def cycleNsOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  tunable f ms "gate2q_ns" none
/-- ⚠ NO HEADER FALLBACK — the distillation period was never in the `#` lines.  It was the Lean
constant `distillPeriod := 135`, quoted from `Compile.strideF`; a listing on a machine with a
different factory latency could not say so. -/
def distillOf (f : SysFile) (ms : List (String × Nat)) : Option Nat :=
  declared ms "magic_state_latency_ns"

/-- **THE TUNABLES A LISTING MUST DECLARE**, with what it declared.  ★ `none` names the omission, so
a refusal can say WHICH knob is missing rather than reporting a default that looked fine. -/
def missingTunables (f : SysFile) (ms : List (String × Nat)) : List String :=
  (([("decoder_latency_ns", reactOf f ms), ("factories", factoriesOf f ms),
     ("gate2q_ns", cycleNsOf f ms), ("magic_state_latency_ns", distillOf f ms)]).filter
      (fun kv => kv.2.isNone)).map Prod.fst

/-- ⚠ WHERE A TUNABLE IS WRITTEN TWICE, THE TWO MUST AGREE.  Returns the disagreements as
`(key, header, machine block)`. -/
def tunableConflicts (f : SysFile) (ms : List (String × Nat)) : List (String × Nat × Nat) :=
  -- ⚠⚠ `("d", …)` APPEARED HERE TWICE AND BOTH ROWS WERE DEAD: `d` left `machineTunables` when
  --   the system layer stopped caring about code distance, so `declared ms "d"` is always `none`
  --   and neither row could ever fire.  A duplicate dead row is two ways to read a check as
  --   covering something it does not.
  ([("decoder_latency_ns", f.header.react), ("factories", f.header.factories)]).filterMap (fun kv =>
    match kv.2, declared ms kv.1 with
    | some hv, some mv => if hv == mv then none else some (kv.1, hv, mv)
    | _, _ => none)

/-- **THE SPEC OF A FILE, AT ITS OWN DECLARED DISTANCE AND PARAMETER POINT.**

★★ THIS IS THE FUNCTION EVERY THEOREM MUST USE.  Writing `specOf 3 f.env (resolved f)` in a theorem
hard-codes a machine parameter into a statement about a listing — the number `3` is then part of the
CLAIM rather than read from the artifact, and the theorem stays true if the listing's `d` changes.
⚠ `dflt` is supplied by the CALLER, which is refusing on `missingTunables` before it gets here. -/
def specOfFile (f : SysFile) (ms : List (String × Nat)) (dflt : SysParams) : SysSpec :=
  specOf ((paramsOf ms).getD dflt) f.env (resolved f)

/-- **★★★ THE SPEC OF A FILE, READ ENTIRELY FROM ITS OWN PARSE.**

This is the form a THEOREM must use.  It mentions no machine constant at all: the distance comes
from the listing's `# schedule d=…`, the parameter point from its `witness`, and the program from
its text.  ⚠ A theorem written as `specOf 3 f.env (resolved f)` puts the number `3` into the CLAIM —
it stays true if the listing's declared distance changes, which makes it a statement about an
arithmetic expression rather than about the artifact.

⚠ THE `getD` IS UNREACHABLE ON ANY CHECKED LISTING.  `#sys_resource` refuses a file whose tunables
are not declared (`missingTunables`), so by the time a theorem is stated about a corpus member the
`Option` is `some`.  ★ Pin `f.header.d = some k` beside any use so a reader can see WHICH distance
the figure is at — the value is in the artifact, not in the theorem. -/
def specOfHeader (f : SysFile) (P : SysParams) : SysSpec :=
  specOf P f.env (resolved f)

/-- The same, for the demand/supply verdict — supply from the machine block, distance from the
header, both parsed. -/
def machineFitsFile (f : SysFile) (P : SysParams) (ms : List (String × Nat)) : Bool :=
  machineFits P f.env (resolved f) ms

/-- Render the computed `spec` line, so a listing's declaration is DERIVED from its own parse. -/
def renderSpec (P : SysParams) (env : String → Nat) (p : SysProg) : String :=
  "spec { " ++ String.intercalate ", "
    ((specKeys P env p).map (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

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

/-- ★★ **THE STRUCTURE KEYS — how much of this listing is GADGET.**

⚠⚠ These exist because every key above is taken on the RESOLVED program, and resolution is exactly
what erases the distinction between a listing that keeps its structure and one that was written out
flat.  `ops: 4104` says the same thing about both.  `gadgets`/`call_sites`/`nodes` are what tell them
apart — and `nodes` is the one that has to stay small: it is the number that made `sys_def` unable to
bind `60_GE2021` at all, and the property `SysProg.pretty` was built to guarantee.

★ `nodes` IS THE SIZE OF THE TEXT, `ops` THE SIZE OF THE COMPUTATION.  A listing whose two figures
are within a constant factor of each other is a listing that has been inlined. -/
def structureKeys (f : SysFile) : List (String × Nat) :=
  [("gadgets", f.gadgets.length),
   ("call_sites", Parser.countCallsOf f.body),
   ("nodes", f.body.nodes + (f.gadgets.map (fun g => g.body.nodes)).foldl (· + ·) 0)]

/-- Every countable key of a FILE: the resource of its resolved program, plus its structure. -/
def countedKeysOf (f : SysFile) : List (String × Nat) :=
  countedKeys (resolved f) ++ structureKeys f

/-- The key NAMES, independent of any program. -/
def keyNames : List String :=
  ["ops", "measures", "decodes", "magic", "gate1q", "gate2q", "transits", "ancillas", "allocs",
   "routes", "frame_updates", "syscalls", "decode_bits", "record_bits", "bands_declared",
   "logical_ops", "physical_ops", "gadgets", "call_sites", "nodes"]

/-- **EVERY KEY THE LISTING WRITES MUST EQUAL WHAT THE PROGRAM COUNTS.**

⚠ A key the listing does NOT write is not checked, so a listing writing nothing passes.  That is
why `resourceKeysPresent` exists and why no listing may be called checked without it. -/
def specSysCostOK (p : SysProg) (rs : List (String × Nat)) : Bool :=
  (countedKeys p).all (fun kv =>
    match declared rs kv.1 with
    | some dv => dv == kv.2
    | none    => true)

/-- **THE FILE-LEVEL OBLIGATION** — the resource of the RESOLVED program plus the structure keys.
⚠ Use this, not `specSysCostOK` on `f.body`: the latter prices a listing whose gadgets are empty. -/
def specSysFileOK (f : SysFile) (rs : List (String × Nat)) : Bool :=
  (countedKeysOf f).all (fun kv =>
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

/-- The counted resource line of a FILE — resolved resource AND structure. -/
def renderResourceOf (f : SysFile) : String :=
  "resource { " ++ String.intercalate ", "
    ((countedKeysOf f).map (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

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
  /-- ★ Every declared gadget span covers its body. -/
  spansOK   : Bool
  /-- ⚠⚠ **DID EVERY CALL RESOLVE?**  `false` means the numbers above are a report on a program with
  a hole in it.  The parser refuses an undeclared callee, so this should be unreachable — and it is
  reported anyway, because "unreachable" is what every silent zero in this repo was called first. -/
  fullyResolved : Bool
  /-- ★★ THE SIX SYSTEM PARAMETERS — bandwidth, runtime, peak qubits/width/decoders/factories. -/
  spec      : SysSpec
  deriving DecidableEq, Repr

/-- ⚠ `d`, `react` and `F` come from the listing's OWN header (`# schedule …`), not from a caller's
choice — a verdict computed at a different distance than the one the listing was compiled at is the
defect `system-layer` errata already found once (a d=27 schedule priced as d=51). -/
def verdictOf (f : SysFile) (P : SysParams) (env : String → Nat) : SysVerdict :=
  -- ⚠ NO `d` AND NO `react` ARGUMENT ANY MORE.  Both were code/round-flavoured; the durations come
  --   from `P`, which is the PARSED machine block, and the reaction budget is `P.decoderLatencyNs`.
  let F := f.header.factories.getD 1
  -- ★★ EVERY COLUMN BELOW IS TAKEN ON THE **RESOLVED** PROGRAM.  Taken on `f.body` they would
  --    report a listing whose gadgets are empty — all-zero cost, every invariant vacuously true.
  let p := resolved f
  { cost := costOf p, volume := volumeOf env p,
    witness := witnessOf env f.gadgets f.body p,
    span := makespan P env p,
    monotone := startsMonotone P env p,
    serial := serialFits P env p,
    exclusive := siteExclusive P env p,
    magicOK := magicSupplyOK P F env p,
    reaction := reactionOK P env p,
    spansOK := gadgetSpansOK P env f.gadgets,
    fullyResolved := !p.hasCall,
    spec := specOf P env p }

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
  -- ★ `div`/`mod`/`arr` arrived with the `.qec` lowering; spelled out rather than absorbed by a
  --   catch-all, because a missed arm here answers "no free index" and `litEnv` then sends a real
  --   parameter to `0` — the exact mispricing this predicate exists to prevent.
  | .div a b | .mod a b => idxHasVar a || idxHasVar b
  -- ⚠ A TABLE READ IS A FREE INDEX WHATEVER ITS SUBSCRIPT IS.  `tSynth[0]` has a literal subscript
  --   but its VALUE comes from a table no `.sysprog` carries, so a listing containing one cannot be
  --   priced at `litEnv` at all.
  | .arr _ _ => true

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
    -- ★ A CALL'S ARGUMENTS AND START TIME ARE INDEX EXPRESSIONS AND ARE CHECKED HERE.  ⚠ Its
    --   callee's BODY is not — that is `resolved`'s job, and this predicate is meant to be run on
    --   the resolved program for exactly that reason.
    | .call _ args t :: rest =>
        idxHasVar t.value || args.any idxHasVar || go rest
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

end FormalRV.QParamSpecSys
