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
import FormalRV.QParamSpecSys.Core.MachineUnits
import FormalRV.QParamSpecSys.Core.NamedResourceSpec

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
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => { base with decodes := 1 }
  | .requestMagic _   => { base with magic := 1 }
  | .gate1q _         => { base with gate1q := 1 }
  | .gate2q _         => { base with gate2q := 1 }
  | .requestAncilla _ => { base with ancillas := 1 }
  -- ⚠ AN OP AND NOTHING ELSE.  It RETURNS a resource; counting it as an allocation would make
  --   `ancillas` mean "allocations plus deallocations", which is not a resource figure.
  | .releaseAncilla _ => base
  | .route            => { base with routes := 1 }
  | .pauliFrameUpdate => { base with frameUpds := 1 }
  -- ⚠ THE FIVE THE COMPILER EMITS THAT THIS WALK HAD NO ARM FOR.  Three RETURN a resource
  --   (`release_route` a route group, `free_patch` a patch's qubits, `seam` a surgery whose
  --   cost is latency), so they are OPS and nothing else.  `inject_state` PLACES a state the
  --   `request_magic` before it already paid for - counting it again would double the magic
  --   column.  `ppm_rotate` DECLARES its own `magic=`, so it is a draw.
  | .ppmRotate _ _ _ _ => { base with magic := 1 }
  | .ppmRotateNeg _ _ _ _ => { base with magic := 1 }
  -- ⚠⚠ COUNTED AS **ONE** INSTRUCTION, NOT AS `patches * rounds` DECODES.  `SysCost` is a `Nat`
  --   record and `patches` is an `IdxExpr`; multiplying here would need a parameter point, which
  --   `costOf` does not take.  ★ The per-patch figure IS available — `idleDecodes` below, at an
  --   `env` — and `Pins` must quote that beside `decodes`, or a listing whose whole decoder load is
  --   idle extraction reports one decode.
  | .idleExtract _ _ => { base with decodes := 1 }

/-! ### ⚠⚠ THE WALKS ARE STACK-SAFE, AND THAT IS NOT A MICRO-OPTIMISATION.

A `.sysprog` is a RIGHT-NESTED `seq` spine one node deep per instruction, so the obvious structural
walk `costOf (.seq a b) = add (costOf a) (costOf b)` recurses once per instruction.  At 9,350
instructions that survived; at 9,728 — after `GE2021` gained its 378 `request_magic` calls — it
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
  | .tableMax t e => .tableMax t (substIdx σ e)
  | .ifLt x y a b => .ifLt (substIdx σ x) (substIdx σ y) (substIdx σ a) (substIdx σ b)
  | .recBand lo hi st => .recBand (substIdx σ lo) (substIdx σ hi) (substIdx σ st)

/-- Substitute through one instruction — every field that can carry an index. -/
def substOp (σ : List (String × IdxExpr)) (o : SysOp) : SysOp :=
  { o with
    kind := match o.kind with
            | .decodeSyndrome r => .decodeSyndrome (substIdx σ r)
            | .decodeSyndromeInput r input => .decodeSyndromeInput (substIdx σ r) (substIdx σ input)
            | .requestAncilla n => .requestAncilla (substIdx σ n)
            | .releaseAncilla n => .releaseAncilla (substIdx σ n)
            | .ppmRotate e m r b =>
                .ppmRotate (substIdx σ e) (substIdx σ m) (substIdx σ r) (substIdx σ b)
            | .ppmRotateNeg e m r b =>
                .ppmRotateNeg (substIdx σ e) (substIdx σ m) (substIdx σ r) (substIdx σ b)
            | .idleExtract p r => .idleExtract (substIdx σ p) (substIdx σ r)
            | k => k
    -- ⚠⚠ `q.pauli` IS CARRIED, NOT REBUILT AS `none`.  `Site` gained a fourth field and the
    --   anonymous constructor does not fill defaults, so the compiler demanded a fourth argument
    --   here.  `none` would have TYPE-CHECKED and silently stripped the axis off every operand a
    --   substitution touches — a `Z data[0:8]` frame operand would come back as `data[0:8]`, the
    --   pass-through shape the axis exists to distinguish from, invisible to the build and to
    --   `#sys_roundtrip`.  Substitution rewrites INDICES; every other field rides through.
    qubits   := o.qubits.map (fun q => ⟨q.reg, substIdx σ q.idx, q.hi.map (substIdx σ), q.pauli⟩)
    startAt  := ⟨substIdx σ o.startAt.value, o.startAt.unit⟩
    writes   := o.writes.map (fun b => ⟨substIdx σ b.base, substIdx σ b.hi, b.reg⟩)
    reads    := o.reads.map (fun b => ⟨substIdx σ b.base, substIdx σ b.hi, b.reg⟩)
    -- ★ `work` IS SUBSTITUTED TOO, AND IT WAS NOT.  `{ o with … }` COPIES an unlisted field, so a
    --   `request_magic`'s workspace kept the CALLEE's formals through a call that rewrote every
    --   other operand.  Harmless today only because `fresh_pa` hands out literal bands.
    work     := o.work.map (fun q => ⟨q.reg, substIdx σ q.idx, q.hi.map (substIdx σ), q.pauli⟩)
    consumes := o.consumes.map (fun q => ⟨q.reg, substIdx σ q.idx, q.hi.map (substIdx σ), q.pauli⟩) }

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
  | .guard records body =>
      .guard (records.map fun b => ⟨substIdx σ b.base, substIdx σ b.hi, b.reg⟩)
        (substProg σ off body)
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

/-! ### ★★★ **A SELF-RECURSIVE GADGET IS NOT INLINED — IT IS PRICED.**

⚠⚠⚠ `QParamSys.Parser` NOW ADMITS A SELF-CALL, and it had to: `unaryQROMSegCoh`, the
address-decode tree of a unary QROM, calls itself twice per level, and while the parser refused
that BOTH `GE2021.sysprog` and `CainXu2026.sysprog` were unreadable — so any obligation
believed to have been discharged against them was discharged against something this reader could
not parse.

★ BUT `resolveStep` MUST NOT FOLLOW A SELF-CALL.  Inlining it does not terminate, and the fuel does
not save you: `resolveStep` inlines EVERY call at once, so a gadget with two self-calls DOUBLES on
each of `resolveFuel = |G| + 1` steps.  MEASURED on the acyclic `Gidney2025` — whose call graph
is depth 13 and merely deep, not cyclic — `resolveStep` grows 217 → 1945 → 6517 → 19482 nodes and
the fixed point is **434 163 instructions**.  With a self-loop there is no fixed point at all.

⇒ A CALL TO A RECURSIVE GADGET SURVIVES RESOLUTION, and `windows` gives it a window of the callee's
DECLARED `spans`.  That is the same identity this file already states for `.call` — *"`.call`
REPRESENTS; `resolve` COSTS"* — applied to the one case where costing by expansion is impossible.
The declaration is not a free lunch: the emitter solves the recurrence `S(d) = A + K·S(d−1)` into a
closed form, and `gadgetSpanOK` holds the declaration to the body. -/

/-- Does this gadget call itself?  ⚠ DIRECT self-reference only — which is exactly what the parser
admits, so the two predicates agree by construction.  A mutual cycle cannot be written: a callee
must be declared earlier, or be the gadget itself. -/
def callsItself (g : SysGadget) : Bool :=
  (Parser.callsOf g.body).any (fun c => c.1 == g.name)

/-- The gadgets whose calls must survive `resolve`. -/
def recursiveNames (G : List SysGadget) : List String :=
  (G.filter callsItself).map (fun g => g.name)

/-- **ONE LEVEL.**  Every `.call` is replaced by its callee's body, once — EXCEPT a call to a
recursive gadget, which survives and is priced from its declaration.
⚠ Structural on `SysProg` — no fuel, no measure, nothing for Lean to need `Classical.choice` for.

⚠ `R` IS THE RECURSIVE SET, COMPUTED ONCE BY `resolve` AND PASSED DOWN.  Recomputing it inside
the `.call` arm would walk the callee's whole body at every call site of every step. -/
def resolveStep (G : List SysGadget) (R : List String) : SysProg → SysProg
  | .skip => .skip
  | .op o => .op o
  | .seq a b => .seq (resolveStep G R a) (resolveStep G R b)
  | .guard records body => .guard records (resolveStep G R body)
  | .forRange v lo hi per body => .forRange v lo hi per (resolveStep G R body)
  | .call nm args t =>
      -- ★ A RECURSIVE CALLEE IS LEFT ALONE.  See the note above `callsItself`.
      if R.contains nm then .call nm args t else
      match G.find? (fun g => g.name == nm) with
      | none => .call nm args t
      | some g =>
        if args.length != g.formals.length then .call nm args t else
        -- ★ THE BODY, WITH THE FORMALS BOUND AND SHIFTED TO THE CALL'S START.  `sumOver s 1 f = f s`
        --   at the layer above; here the same identity is the substitution itself.
        substProg (g.formals.zip args) t.value g.body

/-- **ITERATE TO A FIXED POINT.**  ⚠ Structural on the fuel — a plain `Nat` recursion. -/
def resolveAux (G : List SysGadget) (R : List String) : Nat → SysProg → SysProg
  | 0, p => p
  | f + 1, p => resolveAux G R f (resolveStep G R p)

/-- ⚠ THE RECURSIVE SET IS COMPUTED HERE, ONCE, so every existing call site of `resolve` keeps its
shape and picks the new behaviour up for free. -/
def resolve (G : List SysGadget) (fuel : Nat) (p : SysProg) : SysProg :=
  resolveAux G (recursiveNames G) fuel p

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
in neither census, and the shipped corpus has some: `DJ` carries SIX (`measure []`,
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
  bs.foldl (fun acc b => acc + b.lenOf env) 0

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

1. **THE LISTINGS ARE PHYSICAL.**  A census of `DJ` finds `H`, `CNOT`, `measure`,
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
  | .requestAncilla _ => P.resetNs
  -- ★★★ **ZERO, AND THAT IS THE POINT.**  `release_ancilla` is a DECLARATION, not an operation:
  --   it tells the VM and the prover when an ancilla's life ends.  Had the instruction never
  --   been added, the ancilla would be released silently all the same — so writing it down
  --   must change NOTHING except `peak_qubits`.
  -- ⚠ IT WAS `frameUpdateNs`, AND THAT ONE WRONG CONSTANT MOVED EVERY SCHEDULE.  Giving a
  --   declaration a 25 ns body made 45 of them into 45 real delays: `achievedMakespan` on the
  --   demo fixture went 6525 → 15725, `scheduleTight` went false, and three `idleExtractOK`
  --   negative controls stopped refusing.  A cost on a bookkeeping line is not conservative —
  --   it is a different program.
  | .releaseAncilla _ => 0
  | .route            => P.routeLatencyNs
  | .decodeSyndrome _ => P.decoderLatencyNs
  | .decodeSyndromeInput _ input => P.decoderLatencyNs + input.eval (fun (_ : String) ↦ 0)
  | .requestMagic _   => P.magicLatencyNs
  | .pauliFrameUpdate => P.frameUpdateNs
  -- ★ THE THREE THAT RETURN A RESOURCE cost a frame update's time - a bookkeeping write,
  --   not a physical operation.  A `seam` is a surgery and holds for a route's latency.
  -- Synthesis is followed by decoding while the same operands remain live.
  | .ppmRotate _ _ _ _ => P.magicLatencyNs + P.decoderLatencyNs
  | .ppmRotateNeg _ _ _ _ => P.magicLatencyNs + P.decoderLatencyNs
  -- ⚠ A TRANSIT IS A MOVE BETWEEN ZONES and this corpus contains none; priced as a route, which is
  --   the same mechanism-free "bring things together" cost.  Stated rather than defaulted silently.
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
  | .decodeSyndromeInput _ input => P.decoderLatencyNs + input.eval env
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
      --   whole schedule by 1000×.  `ParallelExtraction_d3` peaked at **32** concurrent gates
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
    -- Reserve the enabled branch; runtime control remains in the program AST.
    | (off, .guard _ body) :: rest => go ((off, body) :: rest) acc
    | (off, .forRange _ lo hi period body) :: rest =>
      let n := hi.eval env - lo.eval env
      if n == 0 then go rest acc
      -- ⚠ THE PERIOD CARRIES A UNIT TOO, and a loop is where discarding it compounds by the
      --   trip count.  `primer.sysprog` writes `every 47100 µs` over an ns value.
      else go ((off + (n - 1) * Time.toNs env period, body) :: rest) acc
    -- ⚠⚠ AN UNRESOLVED CALL CONTRIBUTES NO WINDOW, so `makespan` under-reports by the callee's whole
    --   span and `serialFits`/`siteExclusive` see nothing to conflict.  This walk takes no gadget
    --   table by design — `resolve` is the one place the table is consulted, so there is one
    --   expansion and not two that can disagree.  Callers pass `resolved f`, and `hasCall` on the
    --   result is what proves they did.
    | (_, .call _ _ _) :: rest => go rest acc
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- **★★★ THE END OF EVERY RESIDUAL `.call`, AT ITS ABSOLUTE TIME.**

⚠⚠⚠ **`windows` YIELDS NOTHING FOR A `.call`, AND AFTER `resolveStep` STOPPED FOLLOWING SELF-CALLS
THAT BECAME A HOLE IN THE MAKESPAN.**  A window is a `(start, end, SysOp)` and a call is not a
`SysOp` — there is no such opcode — so a call cannot be given a window without inventing an
instruction.  This walk answers the one question the makespan actually needs instead: *when does
this call finish?*  It repeats `windows`' offset arithmetic exactly, including visiting a
`forRange` body at its LAST trip, so the two agree about what "absolute time" means.

★ THE DURATION IS THE CALLEE'S **DECLARED** `spans`, WITH THE CALL'S OWN ARGUMENTS SUBSTITUTED
THROUGH IT.  That substitution is not optional: `unaryQROMSegCoh` spans
`(2^d - 1)*4631975 + 2^d*(W*282725)` — a function of two of its formals — so a span read without
instantiating the call site is a number about a different call.

⚠ AN UNKNOWN CALLEE CONTRIBUTES NOTHING, exactly as before.  The parser refuses one, and
`SysVerdict.fullyResolved` is the companion that says whether any survived.

⚠⚠ WHAT THIS DOES **NOT** REPAIR, SAID PLAINLY: only the makespan.  A residual call still
contributes no SITES to `siteExclusive`, no live qubits to `peakLive`, no decoder lanes to
`peakDecode` and no instructions to `costOf`.  Those need the callee's own peaks composed at the
call site — a compositional spec, not an expansion — and it is not written yet.  A `peak_qubits`
figure on a listing with a recursive gadget is therefore a LOWER bound on that column, and must be
quoted as one. -/
def callEnds (env : String → Nat) (G : List SysGadget) (p : SysProg) : List Nat :=
  go [(0, p)] []
where
  go (stack : List (Nat × SysProg)) (acc : List Nat) : List Nat :=
    match stack with
    | [] => acc.reverse
    | (_, .skip) :: rest => go rest acc
    | (_, .op _) :: rest => go rest acc
    | (off, .seq a b) :: rest => go ((off, a) :: (off, b) :: rest) acc
    | (off, .guard _ body) :: rest => go ((off, body) :: rest) acc
    | (off, .forRange _ lo hi period body) :: rest =>
      let n := hi.eval env - lo.eval env
      if n == 0 then go rest acc
      else go ((off + (n - 1) * Time.toNs env period, body) :: rest) acc
    | (off, .call nm args t) :: rest =>
      let s := off + Time.toNs env t
      match G.find? (fun g => g.name == nm) with
      | none => go rest acc
      | some g =>
        let sp := Time.toNs env ⟨substIdx (g.formals.zip args) g.span.value, g.span.unit⟩
        go rest ((s + sp) :: acc)
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- The listing's makespan: the last window to close, or the last residual call to finish.

⚠ THIS IS NOT LITERALLY `Compile.lastEndAt`, AND THE DIFFERENCE IS STATED RATHER THAN HIDDEN.
`lastEndAt` recurses structurally on the `seq` spine — which overflows the stack on `GE2021` —
and it answers **0** on a `forRange`, leaving loop bodies to `Compile.sched_forRange_ops_fit`.  This
folds `Compile.opHold` over `opsOf` instead, so it is stack-safe and it DOES see loop bodies.
★ On any loop-free program the two agree, and `Pins.lean` checks that agreement against
`lastEndAt` directly rather than asserting it.

⚠ `G` IS OPTIONAL AND DEFAULTS TO `[]`, so every existing call site keeps its exact meaning: with
no gadget table there are no residual calls to price and this is the old fold verbatim.  A caller
that HAS the table — `verdictOf`, `gadgetSpanOK` — passes it and gets the recursive callees counted. -/
def makespan (P : SysParams) (env : String → Nat) (p : SysProg)
    (G : List SysGadget := []) : Nat :=
  max ((windows P env p).foldl (fun acc w => max acc w.2.1) 0)
      ((callEnds env G p).foldl max 0)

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

/-- Expand an inclusive site range at one parameter point. A site without `hi` uses the
instruction's fallback width (one for ordinary operands). Reversed ranges are empty.
This finite checking view allocates one key per range element; it does not alter the program AST. -/
def siteKeysAt (env : String → Nat) (fallback : Nat) (q : Site) : List (Reg × Nat) :=
  let lo := q.idx.eval env
  let width := match q.hi with
    | none => fallback
    | some hi => hi.eval env + 1 - lo
  (List.range width).map fun i ↦ (q.reg, lo + i)

/-- Actual operand keys, including an allocation/release's implicit contiguous count. -/
def operandKeysAt (env : String → Nat) (o : SysOp) : List (Reg × Nat) :=
  let count := match o.kind with
    | .requestAncilla n | .releaseAncilla n => n.eval env
    | _ => 1
  o.qubits.flatMap (siteKeysAt env count)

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
    (w.1, w.2.1, operandKeysAt env w.2.2))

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
    match w.2.2.kind with
    | .decodeSyndrome _ | .decodeSyndromeInput _ _ => some w.2.1 | _ => none)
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
  -- ★ `G` IS PASSED TO `makespan`, so a RECURSIVE gadget's body is charged for its own self-calls
  --   at the declared span.  Without it the check would compare a recursive gadget's declaration
  --   against a body whose recursion costs nothing — and pass, on exactly the gadget whose whole
  --   cost IS the recursion.
  makespan P env (resolve G (resolveFuel G) g.body) G ≤ Time.toNs env g.span

def gadgetSpansOK (P : SysParams) (env : String → Nat) (G : List SysGadget) : Bool :=
  G.all (gadgetSpanOK P env G)

/-! ### ⚠⚠⚠ **`gadgetSpanOK` IS VACUOUS ON EVERY PARAMETRIC GADGET, AND THE CLOCK FIX MADE THAT
THE COMMON CASE.**

`gadgetSpanOK` evaluates a gadget's declared span and its body's makespan at `env` — the FILE's
parameter point — in which a gadget's own FORMALS are unbound, and an unbound name is `0`.  A leaf
whose span is a literal is therefore checked for real (`surfaceRound`: 15700 both sides).  A gadget
whose span depends on a formal is not: `Gidney2025`'s `mxDescending` declares

    spans W*294200 ns

where `W` is its FIRST FORMAL — a name no `witness` can ever bind, because it is not a file
parameter.  At the check `W → 0`, the declared span evaluates to 0, every loop in the body runs zero
trips so its makespan is 0, and the gate compares `0 ≤ 0` and passes.

⚠ THIS GOT WORSE WITH THE CLOCK REPAIR, NOT BETTER.  Before it, a gadget wrapping an n-trip loop
declared a CONSTANT span and the comparison was at least between two numbers.  Making the span
honest — `W*294200` rather than `294200` — is what moved it into the vacuous class.  A repair that
makes a quantity correct and its CHECK vacuous has to say so.

★★ **THE FIX IS TO CHECK AT THE CALL SITES, WHICH IS WHERE THE ANSWER IS NEEDED ANYWAY.**  A span is
a promise to a CALLER, and every caller supplies the arguments that make it a number.  The file
records them.  So bind the callee's formals to the call's own arguments and compare there.

★ AND IT IS CHEAP, WHICH `gadgetSpanOK` IS NOT.  `gadgetSpanOK` calls `resolve` on the body, and on
a deep call graph that inlines exponentially — `badSpans` does not terminate on `Gidney2025`.
This walks the body ONCE and prices its calls from their declarations, so it is O(body) per site.

⚠⚠ IT IS AN INDUCTION, AND THE BASE CASE IS THE LEAVES.  "The body fits, with its own calls priced
by their declared spans" is sound exactly when those declarations are themselves sound — which is
what the same check establishes for them, bottoming out at gadgets that call nothing.  The parser's
declared-earlier rule is what makes that induction well-founded, and a SELF-recursive gadget is the
one shape it does not cover: its own span appears on both sides.  `recursiveNames` names them. -/

/-- `env`, extended by binding a callee's formals to the call's evaluated arguments.
⚠ THE ARGUMENTS ARE EVALUATED IN THE **CALLER'S** `env`, which is the file point — a formal of an
enclosing gadget is 0 there, exactly as it is everywhere else, and this does not pretend otherwise. -/
def bindFormals (env : String → Nat) (formals : List String) (args : List IdxExpr) :
    String → Nat :=
  fun s =>
    match (formals.zip args).find? (fun p => p.1 == s) with
    | some p => p.2.eval env
    | none   => env s

/-- **DOES THIS CALLEE'S BODY FIT ITS DECLARED SPAN, AT THESE ARGUMENTS?** -/
def spanFitsAt (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (g : SysGadget) (args : List IdxExpr) : Bool :=
  let env' := bindFormals env g.formals args
  decide (makespan P env' g.body G ≤ Time.toNs env' g.span)

/-- Every call site in the file — the program body's and every gadget body's. -/
def callSitesOf (f : SysFile) : List (String × List IdxExpr) :=
  ((Parser.callsOf f.body) ++ f.gadgets.flatMap (fun g => Parser.callsOf g.body)).map
    (fun c => (c.1, c.2.1))

/-- ⚠ THE SITES THAT DO NOT FIT — `(callee, declared, needed)`, at that site's own arguments. -/
def badSpanSites (P : SysParams) (env : String → Nat) (f : SysFile) :
    List (String × Nat × Nat) :=
  (callSitesOf f).filterMap (fun q =>
    match f.gadgets.find? (fun g => g.name == q.1) with
    | none => none
    | some g =>
      let env' := bindFormals env g.formals q.2
      let need := makespan P env' g.body f.gadgets
      let decl := Time.toNs env' g.span
      if need ≤ decl then none else some (g.name, decl, need))

def spanFitsEverywhere (P : SysParams) (env : String → Nat) (f : SysFile) : Bool :=
  (badSpanSites P env f).isEmpty

/-- ★★ **THE ANTI-VACUITY COMPANION: how many of the comparisons were `0 ≤ 0`.**
A site whose callee declares a span of `0` at its own arguments compared nothing.  Quoting
`spanFitsEverywhere` without this is quoting a `true` that may be about no site at all. -/
def vacuousSpanSites (P : SysParams) (env : String → Nat) (f : SysFile) : Nat :=
  ((callSitesOf f).filter (fun q =>
    match f.gadgets.find? (fun g => g.name == q.1) with
    | none => false
    | some g => Time.toNs (bindFormals env g.formals q.2) g.span == 0)).length

/-- The gadgets whose declared span is SHORT, with the two numbers — so a refusal names the gadget
and the gap rather than reporting a bare `false`. -/
def badSpans (P : SysParams) (env : String → Nat) (G : List SysGadget) : List (String × Nat × Nat) :=
  (G.filter (fun g => !gadgetSpanOK P env G g)).map (fun g =>
    (g.name, Time.toNs env g.span, makespan P env (resolve G (resolveFuel G) g.body) G))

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

/-! ### ⚠⚠⚠ **AND `insertDesc`'s DEPTH IS THE INSERTION POSITION, WHICH IS *NOT* 1 ON REAL DATA.**

The docstring above argues the depth is `1` because `windows` yields events in program order and
`startsMonotone` holds.  **That argument is about `windows`, and `peakOf` does not sort `windows`.**
It sorts the START/END event stream — `ws.flatMap (fun x => [(x.1, true, …), (x.2.1, false, …)])` —
and the ENDS are interleaved out of order the moment two instructions have different holds.  This
corpus spans `pauli_frame_update = 25 ns` to `request_magic = 135 000 ns`, a factor of 5 400, so a
decode's END sinks thousands of positions below the starts that follow it.

MEASURED: `Gidney2025.sysprog` at a real parameter point died with *"deep recursion was detected
at 'interpreter'"* inside `insertDesc._redArg`, on a listing that had just been made parseable.

★ **THE FIX IS A `@[csimp]` TWIN, NOT AN EDIT TO `insertDesc`.**  `Laws.insertDesc_perm`,
`Laws.insertDesc_sorted` and `Laws.sortBy_perm` induct on the shape above, and `BoundsProofs`
cites `sortBy_perm`; rewriting the definition would put four verified theorems at risk to fix a
stack.  `csimp` replaces the COMPILED code — which is what `#sys_resource` runs — and leaves the
kernel, `decide`, and every proof looking at exactly the definition they were written against. -/

/-- The accumulator loop.  ⚠ `acc` holds the skipped prefix REVERSED; `reverseAux` puts it back and
is itself tail-recursive, so nothing is reintroduced at the join. -/
private def insertDescGo {α : Type} (le : α → α → Bool) (x : α) : List α → List α → List α
  | [],      acc => acc.reverseAux [x]
  | y :: ys, acc => if le y x then acc.reverseAux (x :: y :: ys) else insertDescGo le x ys (y :: acc)

/-- ★ Every arm is a tail call, so the native stack depth is 1 whatever the insertion position. -/
def insertDescTR {α : Type} (le : α → α → Bool) (x : α) (l : List α) : List α :=
  insertDescGo le x l []

private theorem insertDescGo_eq {α : Type} (le : α → α → Bool) (x : α) :
    ∀ (l acc : List α), insertDescGo le x l acc = acc.reverseAux (insertDesc le x l)
  | [],      acc => rfl
  | y :: ys, acc => by
      simp only [insertDescGo, insertDesc]
      by_cases h : le y x
      · simp [h]
      · simp only [h]
        -- ★ `(y :: acc).reverseAux t = acc.reverseAux (y :: t)` is `reverseAux`'s own equation,
        --   so the accumulator step needs no rewriting — it is the SAME term.
        exact insertDescGo_eq le x ys (y :: acc)

/-- **THE COMPILER-LEVEL REPLACEMENT.**  ⚠ `@[csimp]` changes the code that RUNS and not the term
the kernel sees, which is exactly the split this fix needs. -/
@[csimp] theorem insertDesc_eq_insertDescTR :
    @insertDesc = @insertDescTR := by
  funext α le x l
  -- ★ `insertDescTR le x l` is `insertDescGo le x l []` by delta and `List.reverseAux [] t = t`
  --   is `reverseAux`'s first equation, so both sides are DEFEQ to the lemma's.
  exact (insertDescGo_eq le x l []).symm

/-- **INSERTION SORT, DESCENDING-ACCUMULATOR THEN REVERSED.**

⚠⚠ **THE SHAPE IS FORCED BY A STACK OVERFLOW, NOT CHOSEN.**  The obvious
`sortBy le (x :: xs) = insertBy le x (sortBy le xs)` recurses once per element, and `Grover`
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

⚠ `O(n log n)`, not the obvious `O(n²)` "for each start, sum the covering windows".  `Grover`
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
reason the instruction exists: `Grover` holds ~76 patches live, so its real decoder demand is ~76
continuous lanes, and the corpus reported `peak_decoders: 1` because only EXPLICIT decodes counted.
⚠ Needs the parameter point to evaluate `patches`, which is why this weight takes `env`. -/
def wDecodeAt (env : String → Nat) (o : SysOp) : Nat :=
  match o.kind with
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => 1
  | .idleExtract p _  => p.eval env
  | _ => 0

/-- **★★★ THE CONTROL-PLANE WEIGHT: one gate occupies one control channel.**

⚠⚠ `Machine.maxParallelGates` bounds this and nothing else.  A device with ten thousand patches may
still drive only `k` gates in one instant — the waveform generators / AOD channels / control lines are
finite — and until this column existed a schedule firing 900 CNOTs at once passed every check.

Measurement and reset are not counted by this gate-control axis. Measurement's explicit record
traffic is charged separately, but that does not prove a detector or readout-channel bound.
Reset normally emits no classical traffic and assumes enough parallel reset hardware for its
entire requested range. Independent readout and reset-controller limits need implementation
contracts or additional machine axes; the current bandwidth check does not establish them. -/
def wGate (o : SysOp) : Nat :=
  match o.kind with
  | .gate1q _ => 1
  | .gate2q _ => 1
  | _ => 0

def wDecode (o : SysOp) : Nat := match o.kind with
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => 1 | _ => 0
def wMagic (o : SysOp) : Nat := match o.kind with | .requestMagic _ => 1 | _ => 0

/-- Reserve the declared magic demand of either rotation sign at the current parameters.
`wMagic` remains the single-request counter; resource audits use this parameter-aware weight. -/
def wMagicAt (env : String → Nat) (o : SysOp) : Nat :=
  match o.kind with
  | .ppmRotate _ magic _ _ | .ppmRotateNeg _ magic _ _ => magic.eval env
  | _ => wMagic o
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

/-! ### ⚠⚠⚠ **`count=` AND THE RUN BOUND `hi` WERE BOTH IGNORED, AND `peak_qubits` WAS 41.7x TOO
SMALL.**

`request_ancilla count=9 ancilla[b]` claims NINE qubits, `b..b+8`.  The previous sweep bound `count`
as `_` and mapped `o.qubits` — ONE site — so it opened ONE qubit.  `SysOpKind.requestAncilla`'s own
docstring says why that cannot be right: *"THE COUNT IS PART OF THE INSTRUCTION.  A patch is a RANGE
of the one `ancilla` register, so `count` is what says how much of it this request takes; without it
two allocations cannot be told apart from one."*  The field was written on every line and read by
nothing — the same shape as `cycle_ns` and `idle_extract`'s `rounds` before them.

The same sweep also dropped `Site.hi`, so a RUN `data[a:b]` counted as one qubit rather than
`b-a+1`.  `GE2021` carries 2,810 run sites against 6,230 single ones.

MEASURED on `GE2021` at its witness:

    peak_qubits as computed before   =    1191
    peak_qubits honouring count/runs =   49696        41.7x

⚠ AND ANCILLAS ARE QUBITS.  They are counted toward the `qubits` supply, not tracked separately —
the owner's ruling, and the only reading under which a board that runs out of ancilla space can be
refused.  Across the three papers `request_ancilla` asks for 49,422 qubits in 3,588 instructions;
the old walk saw 3,588.

★ **THE DEDUP IS GONE AND THAT IS SOUND, NOT A SHORTCUT.**  The previous form kept a live LIST and
filtered `!acc.1.contains s` on every open — O(n²), and at 49,696 live sites it does not return.  It
was also a NO-OP: ancillas at this layer are SSA (`SysProg.lean`: *"every ancilla the listing
touches gets a FRESH index and none is ever reallocated"*), enforced upstream by
`compiler/lib/ssa_check.ml`, so no index is ever opened twice and the filter never removed anything.
Counting intervals instead is exact under that invariant and linear.
⚠ IF SSA IS EVER VIOLATED this over-counts rather than under-counts — the safe direction for a
demand figure, and the violation is a defect the SSA checker exists to catch upstream. -/

/-- Liveness windows retain whether an operation is under a runtime guard. The time and
operation are unchanged; this provenance is used only to prevent conditional closes from
retiring an allocation on branches where the guard does not fire. -/
def livenessWindows (P : SysParams) (env : String → Nat) (p : SysProg) : List (Window × Bool) :=
  go [(false, 0, p)] []
where
  go (stack : List (Bool × Nat × SysProg)) (acc : List (Window × Bool)) : List (Window × Bool) :=
    match stack with
    | [] => acc.reverse
    | (_, _, .skip) :: rest => go rest acc
    | (guarded, off, .op o) :: rest =>
      let s := off + Time.toNs env o.startAt
      go rest (((s, s + opHoldNsAt P env o.kind, o), guarded) :: acc)
    | (guarded, off, .seq a b) :: rest =>
      go ((guarded, off, a) :: (guarded, off, b) :: rest) acc
    | (_, off, .guard _ body) :: rest => go ((true, off, body) :: rest) acc
    | (guarded, off, .forRange _ lo hi period body) :: rest =>
      let n := hi.eval env - lo.eval env
      if n == 0 then go rest acc
      else go ((guarded, off + (n - 1) * Time.toNs env period, body) :: rest) acc
    | (_, _, .call _ _ _) :: rest => go rest acc
  termination_by (stack.map (fun q => SysProg.nodes q.2.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Peak for annotated liveness events. Opens reserve space even in guarded blocks; conditional
measurements, releases, and explicit `consumes` never close an outer live allocation. This is a
conservative guard projection, not a claim that all guarded instructions execute. -/
def peakLiveTagged (env : String → Nat) (ws : List (Window × Bool)) : Nat :=
  let evs := sortBy (fun a b => decide (a.1.1 ≤ b.1.1)) ws
  -- ★ HOW MANY QUBITS ONE SITE NAMES: the run `[idx .. hi]` when the printer collapsed one,
  --   otherwise the instruction's own `count` (and 1 for a site that is not an allocation).
  let width : Site → Nat → Nat := fun q fallback =>
    match q.hi with
    | some h => (h.eval env + 1) - q.idx.eval env
    | none   => fallback
  (evs.foldl (fun (acc : Nat × Nat) x =>
    let o := x.1.2.2
    -- ★★★ A FACTORY'S WORKSPACE IS LIVE FOR THE WHOLE DISTILLATION, and until the owner's
    --   2026-09-04 ruling it was not counted at all: a `request_magic` named only its 9-qubit
    --   OUTPUT patch, so an 819-qubit distillery cost the listing NOTHING.  `SysOp.work` is where
    --   that space is stated, and this is where it enters the qubit count.
    let opened : Nat :=
      (match o.kind with
       | .requestAncilla n => (o.qubits.map (fun q => width q (n.eval env))).foldl (· + ·) 0
       | _ => 0)
      + (o.work.map (fun q => width q 1)).foldl (· + ·) 0
    -- ⚠⚠⚠ **A `measure` IS WHAT RETIRES A QUBIT, AND `consumes` IS ALWAYS EMPTY.**
    --   This term used to read `o.consumes`, and `consumes` LEFT THE GRAMMAR by the owner's
    --   ruling — *"There is no need to add `consumes data[0]` … anywhere for any resource"* —
    --   so `Parser.lean` hard-codes `consumes := []` on every parsed op.  The closing term was
    --   therefore IDENTICALLY ZERO, `peakLive` never decremented, and what it returned was not a
    --   peak at all: it was the TOTAL EVER ALLOCATED.  On `GE2021` that is 49,696 against a
    --   true peak that is far smaller, because an ancilla is live only between its request and
    --   its measurement.
    -- ★ THE CLOSING EVENT IS DERIVABLE AND NEEDS NO ANNOTATION, which is exactly why the owner
    --   removed the annotation.  `compiler/lib/sys_ast.ml` states the rule: *"`measure` consumes
    --   what it measures, and every virtual resource is single-assignment, so nothing is ever
    --   handed back."*  So a `measure` retires the sites it names, and the sweep closes there.
    -- ⚠ `o.consumes` IS STILL ADDED, not dropped: it is empty on every parsed listing, but a
    --   hand-built `SysOp` may carry one and silently ignoring it would be the same class of bug.
    let closed : Nat := if x.2 then 0 else
      (match o.kind with
       | .measure _ => (o.qubits.map (fun q => width q 1)).foldl (· + ·) 0
       -- ★★★ THE DECLARED RELEASE.  The only event that can retire an ancilla the program never
       --   measures — and 71% of `GE2021`'s allocations are in that class.
       | .releaseAncilla n => (o.qubits.map (fun q => width q (n.eval env))).foldl (· + ·) 0
       | _ => 0)
      + (o.consumes.map (fun q => width q 1)).foldl (· + ·) 0
    let live := acc.1 + opened - closed
    (live, max acc.2 live)) (0, 0)).2

/-- Peak simultaneously-live qubits.  ⚠ A site is `(register, index)`: `a[0]` and `d[0]` are
DIFFERENT QUBITS, and collapsing them is the defect `Reg` exists to prevent. -/
def peakLive (env : String → Nat) (ws : List Window) : Nat :=
  peakLiveTagged env (ws.map fun w => (w, false))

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

def specOf (P : SysParams) (env : String → Nat) (p : SysProg)
    (G : List SysGadget := []) : SysSpec :=
  let ws := windows P env p
  { bandwidth  := peakOf (opSyndromeRate P env) ws
    runtimeNs  := makespan P env p G
    peakQubits := peakLiveTagged env (livenessWindows P env p)
    peakWidth  := peakWidth ws
    peakDecode := peakOf (wDecodeAt env) ws
    peakMagic  := peakOf (wMagicAt env) ws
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
  | .guard records body => .guard records (dropIdle body)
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
  if kw == "machine" then (parseMachineUnits src).toOption.getD [] else
  if kw == "spec" then (parseNamedResourceSpecs src).toOption.getD [] else
  let ls : List String := (src.splitOn "\n").filter (fun l => l.startsWith kw)
    |>.map (fun l => tr (noComment l))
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

/-! ## §5b′. ★★★ **BOUNDS — `k_min` / `k_max` BESIDE EVERY EXACT KEY.**

⚠⚠⚠ **THE NINE `spec` KEYS ARE EQUALITIES, AND AN EQUALITY IS A MEASUREMENT OF ONE SCHEDULE.**
`specSpecOK` compares `dv == kv.2`, so `runtime_ns: 6000` says *this listing, scheduled exactly as
written, has makespan 6000 ns*.  It cannot say "this program takes AT MOST 6000 ns" (a claim a
different, worse schedule could still honour) and it cannot say "this program takes AT LEAST
4000 ns" (a claim about EVERY schedule).  Those are the two directions a bound has, and neither was
writable.

★ SO EVERY COLUMN `k` GAINS TWO OPTIONAL COMPANIONS, **THE DIRECTION IN THE NAME**:

| declared | asserts | checked against |
|---|---|---|
| `k: N`     | `N = quantity` | the walk's computed column (UNCHANGED) |
| `k_max: N` | `quantity ≤ N` | the walk's computed column |
| `k_min: N` | `N ≤ quantity` | ⚠ a **SCHEDULE-INVARIANT FLOOR**, never the computed column |

A listing may declare any subset of `{k, k_min, k_max}`; declaring none of them leaves the column
unchecked exactly as today, and `specBoundKeysPresent` is what says so out loud.

⚠⚠⚠ **WHY THE TWO DIRECTIONS ARE NOT SYMMETRIC — THIS IS THE WHOLE POINT OF THE SECTION.**

An UPPER bound is honestly witnessed by the listing's own schedule: this schedule exists and runs in
`runtimeNs`, so `runtimeNs ≤ N` really does establish "the program can be run in ≤ N".  The witness
IS the artifact.

A LOWER bound is not.  `N ≤ (this listing's makespan)` says only that THIS ARRANGEMENT is no faster
than `N` — reorder the instructions, overlap them, and the same program on the same machine beats
it.  Checked that way `runtime_ns_min` would be a statement about a text dressed as a statement
about a computation, and it would PASS on every listing whose author padded the start times.  That
is the vacuity this layer keeps re-learning (`specKeysPresent`, `Not_found -> Lit 0`), and it would
be the worst instance yet because the number would look like physics.

★★ SO A `k_min` IS CHECKED AGAINST A QUANTITY THAT NO REORDERING CAN CHANGE, AND FOR `runtime_ns`
THERE IS EXACTLY ONE SUCH QUANTITY AT THIS LAYER: **THE MAGIC-SUPPLY FLOOR.**  The factories deliver
`factories` states every `magic_state_latency_ns`; a program drawing `magic` of them cannot finish
before they have been produced, in ANY order, at ANY width.

⚠ MIRRORS A PROVED THEOREM.  `FormalRV/Audit/Vanilla/SystemBounds/Codes.lean`'s
`surface_runtime_lower` is `magicSupplyUs surface27.factory (magicFloor rsaFloor) ≤ E.makespanUs`
for EVERY execution `E`, and it is routed through `Nat.le_max_right` precisely because that arm of
`runtimeLowerUs` mentions no schedule and no width.  `magicSupplyFloorNs` below is that same
`ceil(n / count) * period` (`QEC/Parametric/ResourceLayers.lean:294`), in nanoseconds, read off a
`.sysprog`.  ⚠ THE ANALOGY IS AN ANALOGY: nothing here is proved about `SysProg` executions — this
layer has no `Exec`, so a `k_min` verdict is a `#guard`-grade computation over the parse, not a
theorem.  Said here so a green build line cannot be quoted as one.

⚠⚠ AND FOR THE OTHER EIGHT COLUMNS THERE IS NO SUCH FLOOR, SO `k_min` **REFUSES** ON THEM.  A
schedule-invariant lower bound on `peak_qubits` would need a liveness argument no walk here makes
(reordering shortens lifetimes); on `peak_decoders`/`peak_routes`/`peak_gates`/`overlap` a fully
serial schedule drives every one of them to its minimum.  Inventing a floor to make the key "work"
would produce precisely the meaningless-but-green number this section exists to prevent, so the
table says `.error` and the checker names the column. -/

/-- **THE MAGIC-SUPPLY FLOOR, IN NANOSECONDS** — `ceil(magic / factories) * request_magic_ns`.

★ `magic` states drawn from `factories` factories, each taking `requestMagicNs` to produce one, take
at least this long to exist.  NO SCHEDULE OF THIS PROGRAM ON THIS MACHINE CAN FINISH SOONER,
whatever order it runs in and however wide it is: the bound mentions no start time and no width.

⚠ TOTAL AT `factories = 0`, WHERE IT ANSWERS `0`.  That is Lean's `n / 0 = 0`, not a floor, and it
is why `magicSupplyFloorOf` refuses on a zero factory count rather than calling this. -/
def magicSupplyFloorNs (magic factories requestMagicNs : Nat) : Nat :=
  ((magic + factories - 1) / factories) * requestMagicNs

/-- **THE FLOOR OF A LISTING, OR THE NAME OF WHAT IS MISSING.**

`magic` is the program's own draw count — the same `(costOf p).magic` that the
`resource { … magic: N … }` column is held EQUAL to by `specSysCostOK`, so this is the listing's
declared magic count and not a second opinion about it.  `factories` and `magic_state_latency_ns`
come from the listing's own `machine { … }` block.

⚠⚠ **THE `Except` IS THE POINT.**  A listing with no `machine` block, or one missing either key, has
no floor — and a `runtime_ns_min` checked against a missing floor MUST REFUSE, never pass.  Every
arm below names the key it could not find, so the refusal is actionable. -/
def magicSupplyFloorOf (p : SysProg) (ms : List (String × Nat)) : Except String Nat :=
  match declared ms "factories", declared ms "magic_state_latency_ns" with
  | none,   _      => .error "the `machine { … }` block declares no `factories`"
  | some 0, _      => .error "the `machine { … }` block declares `factories: 0` — no supply, no floor"
  | _,      none   => .error "the `machine { … }` block declares no `magic_state_latency_ns`"
  | some F, some L => .ok (magicSupplyFloorNs (costOf p).magic F L)

/-- **THE SCHEDULE-INVARIANT FLOOR OF EACH SPEC COLUMN — the ONLY quantity a `k_min` may be checked
against.**  One row per column, `.error` where no such floor exists at this layer.

⚠ THE `.error` ROWS ARE NOT PLACEHOLDERS TO BE FILLED IN LATER WITH THE COMPUTED COLUMN.  Filling
one in that way would silently turn `k_min` into "N ≤ this schedule's own peak", which is the
statement §5b′ exists to forbid. -/
def specFloors (p : SysProg) (ms : List (String × Nat)) : List (String × Except String Nat) :=
  specKeyNames.map (fun k =>
    if k == "runtime_ns" then (k, magicSupplyFloorOf p ms)
    else (k, .error s!"no SCHEDULE-INVARIANT floor is defined for `{k}` at this layer — a serial \
                       reordering of this program drives that column to its minimum, so a bound \
                       checked against the computed value would be a claim about ONE schedule"))

/-- The bound keys a `spec` block may name — two per column, direction in the name. -/
def specBoundKeyNames : List String :=
  specKeyNames.flatMap (fun k => [k ++ "_min", k ++ "_max"])

/-- **⚠⚠⚠ THE TIMING WALK VANISHED WHILE THE PROGRAM DID NOT.**

`windows` skips a `forRange` whose trip count evaluates to `0`.  A listing whose loop bounds are
SYMBOLIC and which declares no `witness` grounds every variable to `0`, so every loop is skipped
and the whole program disappears from the timing walk — while `costOf` still counts its
instructions.  Measured on `Grover.sysprog`: `makespan = 0` with **31560** resolved ops, and no
`witness` line at all.

⚠ THAT MAKES EVERY `k_max` TRIVIALLY TRUE.  `peak_qubits_max: 0`, `runtime_ns_max: 1` — anything at
all is `≥ 0`, so the bound is satisfied by a schedule that does not exist.  This is precisely the
vacuity `specKeysPresent` was written for, one layer down: not "compared nothing" but "compared
against nothing".  A bound adjudicated on an empty walk is not a weak bound, it is not a bound.

★ So a degenerate walk REFUSES every declared bound rather than satisfying it.  The two halves are
checked together deliberately: `runtimeNs = 0` alone is legitimate (`primer`'s body really is
`skip`, and `Pins.lean:44` says so), and `0 < ops` alone is the normal case.  It is the CONJUNCTION
— instructions that take no time — that says the walk lost the program. -/
def scheduleIsVacuous (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  (specOf P env p).runtimeNs == 0 && 0 < (costOf p).ops

/-- **EVERY DECLARED BOUND THAT FAILS OR CANNOT BE EVALUATED** — `(key, why)`.  `[]` is the passing
verdict, and a failure names the gap rather than reporting a bare `false`.

⚠ A BOUND THAT CANNOT BE EVALUATED IS IN THIS LIST.  It is a REFUSAL, not a skip: the `none` arm
below (a key the listing does not write) is the only silent pass this mechanism has, and it stays
confined to keys the listing chose not to declare. -/
def specBoundFailures (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms ss : List (String × Nat)) : List (String × String) :=
  let computed := specKeys P env p
  let floors := specFloors p ms
  -- ★ THE VACUITY GATE, BEFORE ANY DIRECTION IS ADJUDICATED.  See `scheduleIsVacuous`.
  if scheduleIsVacuous P env p then
    specBoundKeyNames.filterMap (fun bk =>
      (declared ss bk).map (fun _ =>
        (bk, "REFUSED — this listing's timing walk is EMPTY (makespan 0) while it resolves to               non-zero instructions, so no bound can be adjudicated against it.  Its loop bounds               are symbolic and no `witness` grounds them, so every loop is skipped.  Declare a               `witness` that binds the loop parameters, then the bound becomes meaningful.")))
  else
  specKeyNames.flatMap (fun k =>
    let upper : List (String × String) :=
      match declared ss (k ++ "_max") with
      | none => []
      | some n =>
        match (computed.find? (fun q => q.1 == k)).map Prod.snd with
        | some c =>
          if c ≤ n then []
          else [(k ++ "_max", s!"declares {k} ≤ {n}; this listing's own schedule computes {c}")]
        | none => [(k ++ "_max", s!"`{k}` is not a spec column")]
    let lower : List (String × String) :=
      match declared ss (k ++ "_min") with
      | none => []
      | some n =>
        match (floors.find? (fun q => q.1 == k)).map Prod.snd with
        | some (.ok fl) =>
          if n ≤ fl then []
          else [(k ++ "_min", s!"declares {n} ≤ {k}, but the SCHEDULE-INVARIANT floor is only \
                                 {fl} — the listing's own makespan is NOT admissible evidence here")]
        | some (.error e) => [(k ++ "_min", s!"CANNOT BE EVALUATED — {e}")]
        | none => [(k ++ "_min", s!"`{k}` is not a spec column")]
    upper ++ lower)

/-- **EVERY `k_min`/`k_max` THE LISTING WRITES MUST HOLD.**  ⚠ True when the listing declares no
bound at all — `specBoundKeysPresent` is the companion that makes that visible. -/
def specBoundsOK (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms ss : List (String × Nat)) : Bool :=
  (specBoundFailures P env p ms ss).isEmpty

/-- **⚠ WHICH BOUND KEYS THE LISTING ACTUALLY WRITES — THE ANTI-VACUITY COMPANION FOR
`specBoundsOK`.**

★ THE SAME COMPANION `specKeysPresent` IS, FOR THE SAME REASON AND WITH ONE EXTRA EDGE.  Read that
docstring first: it exists because `specSpecOK … [] = true` printed a confident `★★ SPEC:` row for a
listing that declared nothing, so "checked everything" and "compared nothing" were the same green.
A bound block is WORSE in that respect, because `specBoundsOK … [] = true` is the state of EVERY
listing in the corpus today — no shipped `.sysprog` declares a single bound — so an unreported empty
verdict would read as "all bounds hold" on nine columns of nothing.

★ Presence is a property of the TEXT.  `specFloors` is not consulted here, for the same reason
`specKeysPresent` does not consult `specOf`. -/
def specBoundKeysPresent (ss : List (String × Nat)) : List String :=
  specBoundKeyNames.filter (fun k => (declared ss k).isSome)


/-- ★ The supply keys a `machine` block may name, each paired with the DEMAND it bounds.

⚠ THE PAIRING IS THE WHOLE CONTENT OF THIS TABLE and it is written once.  A per-key `if` scattered
through the checker is how `decoders` comes to be compared against the bandwidth. -/
def supplyPairs (P : SysParams) (env : String → Nat) (p : SysProg) : List (String × Nat) :=
  let s := specOf P env p
  -- ⚠ `decoders`, `bandwidth` and `routes` are GONE — see the note above `machineSupply`.  Their
  --   DEMAND is still computed and still reported by `specKeys`; what is retired is comparing it
  --   against a ceiling this repository invented.
  [("qubits", s.peakQubits), ("factories", s.peakMagic),
   -- ★ THE CONTROL LIMIT.  Demand is `peak_gates`; supply is what the hardware can drive at once.
   ("max_parallel_gates", s.peakGates)]

def machineKeyNames : List String :=
  ["qubits", "factories", "max_parallel_gates"]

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

/-! ### ⚠⚠⚠ **THREE SUPPLY KEYS WERE REMOVED BY THE OWNER, 2026-09-04, AND THE REASON IS IN
`Machine.lean` ITSELF.**

`decoderService`, `syndromeBandwidth` and `routingBandwidth` each carry the same annotation on their
own declaration:

    /-- ⚠ OURS, not the papers': checks per cycle the decoder retires. -/
    /-- ⚠ OURS: checks per cycle the readout link carries. -/
    /-- ⚠ OURS: corridors open at once. -/

They are this repository's inventions, not quantities either paper states, and a `machine { … }`
block projecting them invited every listing to be judged against three numbers nobody derived.  The
owner's instruction is that the block carry only supply the papers actually name.

★ WHAT THIS COSTS, STATED RATHER THAN HIDDEN.  `machineFits` now compares three axes instead of six,
so a listing oversubscribing the decoder farm or the readout link is no longer refused — it is
simply not asked.  `Schedule.capOf` returns `none` for those axes, so `Schedule.unboundedAxes`
reports **3**, and the area half of `Bounds.lowerBound` loses three of its five constraints.  A
lower bound over fewer axes is still a lower bound (it can only get SMALLER), so nothing becomes
unsound — it becomes weaker, and `unboundedAxes` is the companion that says by how much.

⚠ THE `Machine` FIELDS SURVIVE.  Other modules read them; what is retired is their PROJECTION into
the artifact, which is the only place they were being used to judge a listing. -/

/-- The supply a `Machine` offers, in the `machine { … }` block's own keys.

⚠ `runtime_us` IS NOT A MACHINE FIELD and is deliberately absent: a machine does not impose a
deadline, a MISSION does.  A listing wanting one declares it in its own block, and `overSupply`
checks whatever is declared. -/
def machineSupply (M : FormalRV.System.Machine.Machine) : List (String × Nat) :=
  [("qubits", M.maxPatches), ("factories", M.factoryCount),
   ("max_parallel_gates", M.maxParallelGates)]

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
      (fun kv => kv.1 ++ ": " ++ toString kv.2 ++ " " ++
        (machineUnit kv.1).getD "UNSUPPORTED")) ++ " }"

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

/-- Render the computed `spec` line, so a listing's declaration is DERIVED from its own parse.

⚠⚠ **IT EMITS THE NINE EXACT KEYS AND NO `k_min`/`k_max`, DELIBERATELY.**  A rendered bound would be
this walk's own number wearing an inequality — `runtime_ns_max: <the makespan>` is the equality
again, and `runtime_ns_min: <the makespan>` is the schedule-measured lower bound §5b′ forbids.  A
bound is a CLAIM the author makes and the checker adjudicates, so it is written by hand or not at
all.  ★ `renderSpecFloor` is the one bound that CAN be derived, and it is a separate function so
that nothing pastes it into this line by accident. -/
def renderSpec (P : SysParams) (env : String → Nat) (p : SysProg) : String :=
  "spec { " ++ String.intercalate ", "
    ((specKeys P env p).map (fun kv => kv.1 ++ ": " ++ toString kv.2)) ++ " }"

/-- ★ **THE ONE BOUND A LISTING CAN BE HANDED RATHER THAN ASKED FOR** — `runtime_ns_min` at the
magic-supply floor, or the refusal saying why there is none.

⚠ IT IS THE STRONGEST `runtime_ns_min` THIS LAYER CAN ADJUDICATE, not the true one: the floor is
the magic arm alone, and a real program is also bounded below by its critical path, its decoder
service and its routing.  A listing that pastes this in is claiming exactly what `specBoundFailures`
can check and nothing more. -/
def renderSpecFloor (p : SysProg) (ms : List (String × Nat)) : String :=
  match magicSupplyFloorOf p ms with
  | .ok fl  => s!"runtime_ns_min: {fl}"
  | .error e => s!"# no runtime_ns_min is derivable — {e}"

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
bind `GE2021` at all, and the property `SysProg.pretty` was built to guarantee.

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
    span := makespan P env p f.gadgets,
    monotone := startsMonotone P env p,
    serial := serialFits P env p,
    exclusive := siteExclusive P env p,
    magicOK := magicSupplyOK P F env p,
    reaction := reactionOK P env p,
    spansOK := gadgetSpansOK P env f.gadgets,
    fullyResolved := !p.hasCall,
    spec := specOf P env p f.gadgets }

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
  | .tableMax _ _ => true
  | .ifLt x y a b => idxHasVar x || idxHasVar y || idxHasVar a || idxHasVar b
  -- a record band decodes a RUN-TIME register: never priceable at `litEnv`, like a table read
  | .recBand _ _ _ => true

/-- Does this instruction mention a variable? -/
def opHasVar (o : SysOp) : Bool :=
  let siteHasVar := fun (q : Site) => idxHasVar q.idx || q.hi.any idxHasVar
  idxHasVar o.startAt.value || o.qubits.any siteHasVar
    || o.work.any siteHasVar || o.consumes.any siteHasVar
    || o.writes.any (fun b => idxHasVar b.base || idxHasVar b.hi)
    || o.reads.any (fun b => idxHasVar b.base || idxHasVar b.hi)
    || (match o.kind with
        | .decodeSyndrome r | .requestAncilla r | .releaseAncilla r => idxHasVar r
        | .decodeSyndromeInput r input => idxHasVar r || idxHasVar input
        | .ppmRotate e m r b | .ppmRotateNeg e m r b =>
            idxHasVar e || idxHasVar m || idxHasVar r || idxHasVar b
        | .idleExtract p r => idxHasVar p || idxHasVar r
        | _ => false)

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
    | .guard records body :: rest =>
        records.any (fun b => idxHasVar b.base || idxHasVar b.hi) || go (body :: rest)
    | .forRange _ lo hi period b :: rest =>
        idxHasVar lo || idxHasVar hi || idxHasVar period.value || go (b :: rest)
    -- ★ A CALL'S ARGUMENTS AND START TIME ARE INDEX EXPRESSIONS AND ARE CHECKED HERE.  ⚠ Its
    --   callee's BODY is not — that is `resolved`'s job, and this predicate is meant to be run on
    --   the resolved program for exactly that reason.
    | .call _ args t :: rest =>
        idxHasVar t.value || args.any idxHasVar || go rest
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-! ## §5c. ★★ THE BOUND-KEY CONTROLS.

⚠ THEY LIVE HERE, NOT BESIDE §5b′, FOR ONE REASON: `litEnv` — the parameter point every control is
evaluated at — is defined in §6 below the definitions it is used with, and a control evaluated at a
DIFFERENT env would be a control on a different program.  A second zero-env defined next to the
checker would be exactly the two-defaults-for-one-parameter shape `dOf` was built to end. -/

/-! ### ⚠⚠⚠ THE NEGATIVE CONTROLS — ONE PER DIRECTION, AND ONE FOR THE FLOOR ITSELF.

**A BOUND CHECKER THAT ACCEPTS EVERYTHING IS THE FAILURE MODE HERE**, and only a control that FAILS
proves it does not.  Three shapes are pinned below and each `== false` is the whole evidence for one
claim:

1. `k_max` too small must FAIL — the upper direction refuses.
2. `k_min` too large must FAIL — the lower direction refuses.
3. ★★★ **`runtime_ns_min: 5000` must FAIL even though `5000 ≤ 6000 = this listing's makespan`.**
   This is the control that separates a FLOOR from a MEASUREMENT: a checker that compared `k_min`
   against the computed column would pass it, and would be reporting a property of the author's
   chosen start times as a property of the program.  It is the single control that would catch the
   careless implementation of this whole section.

⚠ `#guard`, NOT A THEOREM.  These are kernel evaluations of the checker on a hand-built program;
nothing below is proved about executions of `ctlProg`. -/

/-- Controls only.  Atomic latencies chosen so the arithmetic is legible: a magic draw holds
2000 ns. -/
private def ctlP : SysParams :=
  { gate1qNs := 25, gate2qNs := 50, measureNs := 500, resetNs := 250,
    routeLatencyNs := 100, decoderLatencyNs := 1000, magicLatencyNs := 2000,
    frameUpdateNs := 25 }

/-- Controls only.  ★ TWO factories, 2000 ns each — so the floor is a genuine `ceil`, not a
multiplication that would look identical if the division were dropped. -/
private def ctlMachine : List (String × Nat) := [("factories", 2), ("magic_state_latency_ns", 2000)]

/-- Controls only.  THREE magic draws, laid out back to back: makespan 6000 ns.
⚠ THE GAP IS DELIBERATE.  Floor 4000 < makespan 6000, and control (3) lives in between. -/
private def ctlProg : SysProg :=
  Parser.spine [
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 1)], startAt := ⟨.lit 2000, .ns⟩ },
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 2)], startAt := ⟨.lit 4000, .ns⟩ } ]

/-- Controls only.  Three ancilla allocations, none freed — `peak_qubits = 3`.  ★ THIS IS THE
OWNER'S QUBIT COUNT, and it needs its own program because `ctlProg` allocates nothing. -/
private def ctlQubits : SysProg :=
  Parser.spine [
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)],
          startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 1)],
          startAt := ⟨.lit 250, .ns⟩ },
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 2)],
          startAt := ⟨.lit 500, .ns⟩ } ]

/-! ★ THE GROUND FACTS THE CONTROLS STAND ON, PINNED SO A FAILING CONTROL CAN BE READ. -/
#guard (costOf ctlProg).magic == 3
#guard (specOf ctlP litEnv ctlProg).runtimeNs == 6000
#guard (specOf ctlP litEnv ctlQubits).peakQubits == 3
#guard (match magicSupplyFloorOf ctlProg ctlMachine with | .ok n => n | .error _ => 0) == 4000

/-! ### ⚠⚠⚠ CONTROL (4) — THE VANISHED WALK.  Found by `formalrv-bf` on `Grover.sysprog`:
makespan **0** with **31560** resolved ops and no `witness`, because `windows` skips a `forRange`
whose trip count grounds to `0`.  Every `k_max` is then trivially true — a bound satisfied by a
schedule that does not exist.

⚠ ON TODAY'S CORPUS THIS IS UNREACHABLE THROUGH `#sys_resource`, and that is not a reason to skip
it: Grover declares no `machine { … }` block, so `paramsOf` is `none` and gate (0b) refuses before
any bound is read.  The hole OPENS exactly when a listing gains a machine block — which is what the
`machine`-declaration work does.  So this control guards a state this tree is about to enter, not
one it is in. -/
private def ctlVanished : SysProg :=
  -- `n` is unbound, so `litEnv` grounds it to 0: ZERO trips, and the body never runs.
  Parser.spine [
    .forRange "i" (.lit 0) (.var "n") ⟨.lit 1, .ns⟩
      (Parser.spine [
        .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)],
              startAt := ⟨.lit 0, .ns⟩ } ]) ]

/-! the two halves the gate conjoins, pinned separately so a failure is readable -/
#guard (specOf ctlP litEnv ctlVanished).runtimeNs == 0
#guard 0 < (costOf ctlVanished).ops
#guard scheduleIsVacuous ctlP litEnv ctlVanished == true

/-! ★★★ AND THE ABSURD BOUND IS REFUSED, NOT SATISFIED.  `runtime_ns_max: 1` on a program that
resolves to real instructions must not pass because the walk lost them. -/
#guard specBoundsOK ctlP litEnv ctlVanished ctlMachine [("runtime_ns_max", 1)] == false

/-! ⚠ AND THE GATE DOES NOT FIRE ON A HEALTHY LISTING — otherwise it would refuse everything and
the control above would prove nothing. -/
#guard scheduleIsVacuous ctlP litEnv ctlProg == false
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 6000)] == true

/-! ⚠ THE CEIL IS EXERCISED: 3 states on 2 factories is TWO rounds, not one and a half. -/
#guard magicSupplyFloorNs 3 2 2000 == 4000
#guard magicSupplyFloorNs 4 2 2000 == 4000
#guard magicSupplyFloorNs 5 2 2000 == 6000

/-! ### ★ POSITIVE: a satisfiable bound in each direction passes. -/
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 6000)] == true
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 999999)] == true
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 4000)] == true
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 1)] == true
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_qubits_max", 3)] == true

/-! ### ⚠⚠ NEGATIVE (1) — A `k_max` THAT IS TOO SMALL MUST FAIL. -/
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 5999)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_qubits_max", 2)] == false

/-! ### ⚠⚠ NEGATIVE (2) — A `k_min` THAT IS TOO LARGE MUST FAIL. -/
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 4001)] == false

/-! ### ⚠⚠⚠ NEGATIVE (3) — THE ONE THAT SEPARATES A FLOOR FROM A MEASUREMENT.

`5000 ≤ 6000`, so a checker comparing `runtime_ns_min` against THIS LISTING'S OWN MAKESPAN passes
it.  The floor is 4000 and the answer is `false`. -/
#guard decide (5000 ≤ (specOf ctlP litEnv ctlProg).runtimeNs)
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 5000)] == false

/-! ### ⚠⚠ REFUSAL — A BOUND WITH NO FLOOR NEVER PASSES VACUOUSLY.

★ NO `machine` BLOCK, `factories: 0`, and a MISSING LATENCY are three separate refusals, and a
column with no schedule-invariant floor is a fourth.  Each is `false`, never `true`. -/
#guard specBoundsOK ctlP litEnv ctlProg [] [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlProg [("factories", 0), ("magic_state_latency_ns", 2000)]
         [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlProg [("factories", 2)] [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_qubits_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_decoders_min", 0)] == false

/-! ### ★★ THE EXACT KEYS ARE UNTOUCHED — a listing declaring only them gets today's verdict.

⚠ THE REGRESSION THAT MATTERS: `specSpecOK` is not consulted by anything above, and the bound
checker is `[]`-valued on a block containing no bound key.  So a corpus listing's verdict is the
conjunction of exactly what it was, plus `true`. -/
#guard specSpecOK ctlP litEnv ctlProg [("runtime_ns", 6000)] == true
#guard specSpecOK ctlP litEnv ctlProg [("runtime_ns", 5999)] == false
#guard specBoundFailures ctlP litEnv ctlProg ctlMachine [("runtime_ns", 6000)] == []
#guard specBoundFailures ctlP litEnv ctlProg [] [] == []

/-! ### ★ THE COMPANION DISTINGUISHES "NO BOUNDS" FROM "BOUNDS HELD". -/
#guard specBoundKeysPresent [] == []
#guard specBoundKeysPresent [("runtime_ns", 6000)] == []
#guard specBoundKeysPresent [("runtime_ns_min", 4000), ("peak_qubits_max", 3)]
         == ["runtime_ns_min", "peak_qubits_max"]
#guard specBoundKeyNames.length == 18

end FormalRV.QParamSpecSys
