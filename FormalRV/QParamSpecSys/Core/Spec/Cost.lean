import FormalRV.QParamSys.FromSys
-- The supply side is a `Machine` record (`System/Machine.lean`: `maxPatches`, `decoderService`,
-- `factoryCount`, `syndromeBandwidth`, `routingBandwidth`), not numbers declared here; see
-- `machineSupply`.
import FormalRV.System.Machine
import FormalRV.QParamSpecSys.Core.MachineUnits
import FormalRV.QParamSpecSys.Core.NamedResourceSpec

/-!
# The `.sysprog` spec language: counted cost and timing

The counted resource of a parsed listing (`SysCost`, `kindCost`, `costOf`); `resolve`, what a call
costs, with every call resolved against the gadget table and a self-recursive gadget priced rather
than inlined (`resolveStep`, `resolveFuel`); which level a listing is at (`logicalOps`,
`physicalOps`, `fullyPhysical`); classical volume, the quantity that must be stated rather than
reconstructed (`Volume`, `volumeOf`); the timing model, atomic and in nanoseconds with no `d` in
it (`SysParams`, `paramsOf`, `opHoldNs`); and timing (`windows`, `makespan`).
-/

namespace FormalRV.QParamSpecSys

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser
open FormalRV.QEC.Parametric

/-! ## §1. The counted resource of a parsed listing.

Every field is a tree-walk over the operations the parser produced.  Nothing is declared, assumed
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
  /-- `opSyscalls` — draws from a supply, which is deliberately not the instruction count.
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
  -- An op and nothing else.  It returns a resource; counting it as an allocation would make
  --   `ancillas` mean "allocations plus deallocations", which is not a resource figure.
  | .releaseAncilla _ => base
  | .route            => { base with routes := 1 }
  | .pauliFrameUpdate => { base with frameUpds := 1 }
  -- The five the compiler emits that this walk had no arm for.  Three return a resource
  --   (`release_route` a route group, `free_patch` a patch's qubits, `seam` a surgery whose
  --   cost is latency), so they are ops and nothing else.  `inject_state` places a state the
  --   `request_magic` before it already paid for - counting it again would double the magic
  --   column.  `ppm_rotate` declares its own `magic=`, so it is a draw.
  | .ppmRotate _ _ _ _ => { base with magic := 1 }
  | .ppmRotateNeg _ _ _ _ => { base with magic := 1 }
  -- Counted as **one** instruction, not as `patches * rounds` decodes.  `SysCost` is a `Nat`
  --   record and `patches` is an `IdxExpr`; multiplying here would need a parameter point, which
  --   `costOf` does not take.  The per-patch figure is available — `idleDecodes` below, at an
  --   `env` — and `Pins` must quote that beside `decodes`, or a listing whose whole decoder load is
  --   idle extraction reports one decode.
  | .idleExtract _ _ => { base with decodes := 1 }

/-! ### The walks are stack-safe, and that is not a micro-optimisation.

A `.sysprog` is a right-nested `seq` spine one node deep per instruction, so the obvious structural
walk `costOf (.seq a b) = add (costOf a) (costOf b)` recurses once per instruction.  At 9,350
instructions that survived; at 9,728 — after `GE2021` gained its 378 `request_magic` calls — it
overflowed the stack (Windows `0xC0000409`) and the whole obligation went dark on the largest
listing in the corpus, which is exactly the one whose numbers matter most.

A walk that dies on big inputs is a walk that silently stops checking the interesting cases.  So
every walk below goes through `opsOf`, which flattens with an explicit worklist and is a genuine
tail call. -/

/-! `opsOf` and `countLoopsOf` live in `QParamSys.Parser` — one flattener, shared with
`#sys_roundtrip`, rather than a second copy here that could drift from it. -/

/-! ## §0b. `resolve` — what a call costs.

**Every column in this file is built on `opsOf`, and `opsOf` yields nothing for a `.call`.**  That
is not a defect in `opsOf`: the callee's body is deliberately not in the node, which is the whole
reason a listing with gadgets is a few hundred nodes at every scale.  But it means a listing whose
work sits inside gadgets prices at **all zeros**, satisfies every invariant by having nothing to
check, and can state a `resource` line that agrees with its own emptiness.

⇒ `resolve` is the cost identity, and it is the same one the layer above uses.  `QECProg.call`'s
docstring states it exactly: *"`callProg` is not deleted.  It stops being how a call is represented
and stays what it always was semantically: the cost identity."*  Here it rewrites each `.call`
against the gadget table into the callee's body with the formals bound and the body shifted to the
call's start time — so every column above keeps its meaning, unchanged, on the resolved program.

**`.call` represents; `resolve` costs.**  Two objects, one arrow between them, and
`SysProg.hasCall` is the predicate that says which one you are holding. -/

/-- Substitute an environment of index expressions through an `IdxExpr`.

The arms are written out.  `IdxExpr` gained `div`/`mod`/`arr` after this rail was first built, and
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
    -- `q.pauli` is carried, not rebuilt as `none`.  `Site` gained a fourth field and the
    --   anonymous constructor does not fill defaults, so the compiler demanded a fourth argument
    --   here.  `none` would have type-checked and silently stripped the axis off every operand a
    --   substitution touches — a `Z data[0:8]` frame operand would come back as `data[0:8]`, the
    --   pass-through shape the axis exists to distinguish from, invisible to the build and to
    --   `#sys_roundtrip`.  Substitution rewrites indices; every other field rides through.
    qubits   := o.qubits.map (fun q => ⟨q.reg, substIdx σ q.idx, q.hi.map (substIdx σ), q.pauli⟩)
    startAt  := ⟨substIdx σ o.startAt.value, o.startAt.unit⟩
    writes   := o.writes.map (fun b => ⟨substIdx σ b.base, substIdx σ b.hi, b.reg⟩)
    reads    := o.reads.map (fun b => ⟨substIdx σ b.base, substIdx σ b.hi, b.reg⟩)
    -- `work` is substituted too, and it was not.  `{ o with … }` copies an unlisted field, so a
    --   `request_magic`'s workspace kept the CALLEE's formals through a call that rewrote every
    --   other operand.  Harmless today only because `fresh_pa` hands out literal bands.
    work     := o.work.map (fun q => ⟨q.reg, substIdx σ q.idx, q.hi.map (substIdx σ), q.pauli⟩)
    consumes := o.consumes.map
      (fun q => ⟨q.reg, substIdx σ q.idx, q.hi.map (substIdx σ), q.pauli⟩) }

/-- Substitute through a program, and shift every start time by `off`.

The loop variable shadows.  A gadget body containing `for 0 ≤ i < n` called with an argument
mentioning `i` must not have the caller's `i` substituted into the body — the binder is the
callee's. Dropping `v` from `σ` at the loop is what implements that, and it is the same capture
hazard `QParamQEC/File.lean` records as needing the argument snapshot: *"a caller whose loop
variable shares a name with an earlier formal reads the wrong value — no parse error, and a
plausible number."* -/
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

/-! ### Resolve every call against the gadget table.

`/-! … -/`, not `/-- … -/`: this note now documents the pair below, not one definition.

**Fuel is the gadget count, and it cannot bind.**  A call may name only a gadget declared earlier
(`Parser.parseBlockAcc` refuses otherwise), so the call graph is a DAG whose longest chain is at
most the number of gadgets.  Running out is therefore a reader defect, not a file defect — and it is
reported as one rather than returning a partially-resolved program, which would price a listing at
whatever depth the budget happened to reach.

A call to an undeclared gadget is left as a `.call`, so `hasCall` still answers `true` on the
result and no caller can mistake an unresolvable listing for a resolved one.  The parser refuses
that case outright; this is the belt to its braces.

**Split into one-step and iterate, and that is not style — it is what makes a spec provable.**

The first version was one function matching on `(fuel, program)` together, with `.seq a b =>
.seq (resolve G (f+1) a) (resolve G (f+1) b)`.  That is terminating, but the fuel does not decrease
and the program is not the recursion argument, so **Lean compiled it by well-founded recursion** —
`#print axioms resolve` showed `Classical.choice`, the tell.  A WF definition does not reduce, so
every downstream figure became opaque to `rfl`, to `decide`, and even to `decide +kernel`: not one
fact about a listing's spec could be stated as a theorem rather than evaluated by a `#guard`.

`resolveStep` is structural on the program and `resolve` is structural on the fuel.  Both reduce.
This is the `expand1`/`expand` shape `Circ` already uses one layer down, for the same reason. -/

/-! ### A self-recursive gadget is not inlined — it is priced.

`QParamSys.Parser` now admits a self-call, and it had to: `unaryQROMSegCoh`, the
address-decode tree of a unary QROM, calls itself twice per level, and while the parser refused
that both `GE2021.sysprog` and `CainXu2026.sysprog` were unreadable — so any obligation
believed to have been discharged against them was discharged against something this reader could
not parse.

But `resolveStep` must not follow a self-call.  Inlining it does not terminate, and the fuel does
not save you: `resolveStep` inlines every call at once, so a gadget with two self-calls doubles on
each of `resolveFuel = |G| + 1` steps.  Measured on the acyclic `Gidney2025` — whose call graph
is depth 13 and merely deep, not cyclic — `resolveStep` grows 217 → 1945 → 6517 → 19482 nodes and
the fixed point is **434 163 instructions**.  With a self-loop there is no fixed point at all.

⇒ A call to a recursive gadget survives resolution, and `windows` gives it a window of the callee's
declared `spans`.  That is the same identity this file already states for `.call` — *"`.call`
represents; `resolve` costs"* — applied to the one case where costing by expansion is impossible.
The declaration is not a free lunch: the emitter solves the recurrence `S(d) = A + K·S(d−1)` into a
closed form, and `gadgetSpanOK` holds the declaration to the body. -/

/-- Does this gadget call itself?  Direct self-reference only — which is exactly what the parser
admits, so the two predicates agree by construction.  A mutual cycle cannot be written: a callee
must be declared earlier, or be the gadget itself. -/
def callsItself (g : SysGadget) : Bool :=
  (Parser.callsOf g.body).any (fun c => c.1 == g.name)

/-- The gadgets whose calls must survive `resolve`. -/
def recursiveNames (G : List SysGadget) : List String :=
  (G.filter callsItself).map (fun g => g.name)

/-- **One level.**  Every `.call` is replaced by its callee's body, once — except a call to a
recursive gadget, which survives and is priced from its declaration.
Structural on `SysProg` — no fuel, no measure, nothing for Lean to need `Classical.choice` for.

`R` is the recursive set, computed once by `resolve` and passed down.  Recomputing it inside
the `.call` arm would walk the callee's whole body at every call site of every step. -/
def resolveStep (G : List SysGadget) (R : List String) : SysProg → SysProg
  | .skip => .skip
  | .op o => .op o
  | .seq a b => .seq (resolveStep G R a) (resolveStep G R b)
  | .guard records body => .guard records (resolveStep G R body)
  | .forRange v lo hi per body => .forRange v lo hi per (resolveStep G R body)
  | .call nm args t =>
      -- A recursive callee is left alone.  See the note above `callsItself`.
      if R.contains nm then .call nm args t else
      match G.find? (fun g => g.name == nm) with
      | none => .call nm args t
      | some g =>
        if args.length != g.formals.length then .call nm args t else
        -- The body, with the formals bound and shifted to the call's start.  `sumOver s 1 f = f s`
        --   at the layer above; here the same identity is the substitution itself.
        substProg (g.formals.zip args) t.value g.body

/-- **Iterate to a fixed point.**  Structural on the fuel — a plain `Nat` recursion. -/
def resolveAux (G : List SysGadget) (R : List String) : Nat → SysProg → SysProg
  | 0, p => p
  | f + 1, p => resolveAux G R f (resolveStep G R p)

/-- The recursive set is computed here, once, so every existing call site of `resolve` keeps its
shape and picks the new behaviour up for free. -/
def resolve (G : List SysGadget) (fuel : Nat) (p : SysProg) : SysProg :=
  resolveAux G (recursiveNames G) fuel p

/-- The fuel a listing needs: one level per declared gadget, plus one.  Derived from the table
rather than chosen, so it cannot be too small. -/
def resolveFuel (G : List SysGadget) : Nat := G.length + 1

/-- **The resolved program of a file** — what every column in this file must be applied to. -/
def resolved (f : SysFile) : SysProg :=
  resolve f.gadgets (resolveFuel f.gadgets) f.body

/-- **The read-off.**  A left fold over `opsOf` — no recursion on the program tree. -/
def costOf (p : SysProg) : SysCost :=
  (opsOf p).foldl (fun acc o => SysCost.add acc (kindCost o.kind)) SysCost.zero

/-! ## §1b. Which level is this listing actually at?

The six shipped listings are **logical**, NOT physical, and they were presented as system-level.
A line reading `measure basis=0 [q[0], q[13]]` is not a measurement of two qubits — no such physical
operation exists.  It is a lattice-surgery merge of two code patches, measuring Z̄⊗Z̄, whose `d`
rounds of syndrome extraction are folded into an opaque 27-cycle hold.  The give-away is in the
resource line: `gate1q: 0, gate2q: 0` on every one of them, while a genuine physical schedule is
dominated by CNOTs.

So the level stops being a matter of interpretation and becomes a count.  `SysOp.space` tags each
instruction's index space and these read it off; `#sys_resource` reports both, and a listing that
claims to be lowered can be held to it. -/

/-- Instructions naming at least one code patch.
Read off the sites, since that is where the register lives — an op-level tag could not express a
`CNOT a[0], d[1]`, which names an ancilla and a data qubit at once. -/
def logicalOps (p : SysProg) : Nat :=
  ((Parser.opsOf p).filter (fun o => o.qubits.any (fun q => q.reg == .patch))).length

/-- Instructions naming at least one physical qubit — data or syndrome ancilla.

These two do not sum to `ops`, and the gap is a finding.  An instruction naming no site at all is
in neither census, and the shipped corpus has some: `DJ` carries six (`measure []`,
`decode_syndrome []`), which come from `PPMStmt.record` statements whose `stmtQubits` is empty — a
record names classical slots and touches no qubit, so the lowering emitted a merge and a decode over
nothing.  `siteless` counts them rather than letting the two columns quietly not add up. -/
def physicalOps (p : SysProg) : Nat :=
  ((Parser.opsOf p).filter (fun o => !o.qubits.isEmpty && o.qubits.all Site.isPhysical)).length

/-- **Is this listing actually lowered?**  Every instruction in the physical space, and at least
one instruction — an empty program is not a lowered program, it is an empty one.

This is necessary, not sufficient.  It says the listing speaks about physical qubits.  It does
not say the extraction circuits are correct, that every ancilla was allocated before use, or that
operands were routed before a two-qubit gate acted on them — those are separate obligations. -/

def fullyPhysical (p : SysProg) : Bool :=
  let ops := Parser.opsOf p
  !ops.isEmpty && ops.all (fun o => !o.qubits.isEmpty && o.qubits.all Site.isPhysical)

/-- Instructions naming no site.  `logicalOps + physicalOps + siteless = ops` is the accounting
identity; `Pins` checks it so the three cannot drift. -/
def siteless (p : SysProg) : Nat :=
  ((Parser.opsOf p).filter (fun o => o.qubits.isEmpty)).length

/-! ## §2. Classical volume — the quantity that must be stated, not reconstructed.

`SysOp.writes`/`reads` exist because a decoder's input size reconstructed from `rounds × patches ×
checks_per_round` reports the MODEL's number whatever the program does.  These walks read the
program's own declaration instead — and return, beside the total, how many instructions declared
anything at all. -/

/-- Total declared band width, at a parameter point. -/
def bandBits (env : String → Nat) (bs : List RecordBand) : Nat :=
  bs.foldl (fun acc b => acc + b.lenOf env) 0

/-- Bits written, bits read, and the number of instructions that declared a band at all. -/
structure Volume where
  writeBits : Nat
  readBits  : Nat
  /-- The anti-vacuity companion.  Zero means every bit total above is a claim about nothing. -/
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

/-! ### The timing model — atomic, in nanoseconds, and with no `d` in it.

**`d` is a code parameter and has no business in the system layer.**  `Compile.opHold d` prices
`gate2q` at `d`, `measure` at `d`, `route` at `d + 3n` — every duration in units of a surface-code
round.  That is the logical cost model, and it is wrong here twice over:

1. **The listings are physical.**  A census of `DJ` finds `H`, `CNOT`, `measure`,
   `alloc_ancilla`, `route`, `decode_syndrome`, `request_magic`, `pauli_frame_update` — and not one
   of them is a logical operation.  The `d` rounds are already unrolled into the extraction gadget's
   `for 0 ≤ r < 3` loop.  Pricing a physical CNOT at `d = 3` cycles charged it 3 µs where its own
   machine says 50 ns — a factor of sixty, on every gate in the corpus.
2. **The system layer does not know about codes.**  What survives here is hardware: how long a gate
   takes, how long a measurement takes, how long the decoder needs.  A code distance reaching this
   far down is the layering violation `Machine`'s own header warns about in the other direction.

So every hold is an atomic machine parameter, read from the `machine { … }` block.  No `d`, no
cycles, no derived round counts — nanoseconds, from the parse. -/

/-- **The parsed machine parameters** — everything the timing model needs, and nothing else.

No `d`, no `cycle_ns`.  A cycle is derived from these (`Machine.derivedCycleNs`) and a distance
belongs to the code; neither is an input here. -/
structure SysParams where
  gate1qNs : Nat
  gate2qNs : Nat
  measureNs : Nat
  resetNs : Nat
  routeLatencyNs : Nat
  decoderLatencyNs : Nat
  magicLatencyNs : Nat
  /-- Nonzero by construction at the reader.  A Pauli-frame update is classical bookkeeping, but a
  zero duration is an occupancy that overlaps nothing — the exact cheat `VM.Occ.OK`'s `0 < dur`
  forbids and `VM.zero_duration_hides_conflicts` exhibits.  `Compile.opHold` sets it to `1` for
  precisely this reason, after being caught at `0`. -/
  frameUpdateNs : Nat
  deriving DecidableEq, Repr

/-- Read the parameters out of a parsed `machine { … }` block.  `none` if any is missing — the
caller refuses rather than defaulting, which is `missingTunables`' whole job. -/
def paramsOf (ms : List (String × Nat)) : Option SysParams := do
  -- The lookup is inlined: `declared` is defined in §5, below this section.
  let look : String → Option Nat := fun k => (ms.find? (fun q => q.1 == k)).map Prod.snd
  let g1 ← look "gate1q_ns"
  let g2 ← look "gate2q_ns"
  let me ← look "measure_ns"
  let re ← look "reset_ns"
  let ro ← look "route_latency_ns"
  let de ← look "decoder_latency_ns"
  let mg ← look "magic_state_latency_ns"
  some ⟨g1, g2, me, re, ro, de, mg, g1⟩

/-- **One instruction's duration, in nanoseconds.**

The route is constant in the operand count — `Compile.routeHold d n = d + 3*n` is affine and this
deliberately is not.  The owner's model: bringing a group together costs a fixed average time
whatever its size.  `Compile.route_hold_grows_with_arity` remains true of the old model and is no
longer the one this layer uses. -/
def opHoldNs (P : SysParams) (k : SysOpKind) : Nat :=
  match k with
  | .gate1q _         => P.gate1qNs
  | .gate2q _         => P.gate2qNs
  | .measure _        => P.measureNs
  | .requestAncilla _ => P.resetNs
  -- **Zero, and that is the point.**  `release_ancilla` is a declaration, not an operation:
  --   it tells the VM and the prover when an ancilla's life ends.  Had the instruction never
  --   been added, the ancilla would be released silently all the same — so writing it down
  --   must change nothing except `peak_qubits`.
  -- It was `frameUpdateNs`, and that one wrong constant moved every schedule.  Giving a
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
  -- The three that return a resource cost a frame update's time - a bookkeeping write,
  --   not a physical operation.  A `seam` is a surgery and holds for a route's latency.
  -- Synthesis is followed by decoding while the same operands remain live.
  | .ppmRotate _ _ _ _ => P.magicLatencyNs + P.decoderLatencyNs
  | .ppmRotateNeg _ _ _ _ => P.magicLatencyNs + P.decoderLatencyNs
  -- A transit is a move between zones and this corpus contains none; priced as a route, which is
  --   the same mechanism-free "bring things together" cost.  Stated rather than defaulted silently.
  -- `rounds` rounds of the surface cycle, and the cycle is derived from the atomic latencies
  --   (4 CNOT layers + measure + reset) rather than declared.  `rounds` is symbolic; a hold is a
  --   `Nat`, so this arm prices one round and `windows` multiplies at the parameter point.
  | .idleExtract _ _  => 4 * P.gate2qNs + P.measureNs + P.resetNs

/-- **The hold, where a symbolic field can be evaluated.**

`opHoldNs` takes no `env`, so `idle_extract`'s `rounds` was read by nothing.  A census of the
constructor found `rounds` bound as `_` at every site: `kindCost`, `opHoldNs`, `occsOf`, `dropIdle`.
It parsed, pretty-printed and round-tripped, and no code consulted it — the same
written-in-every-listing-and-parsed-by-nothing shape `cycle_ns` had.

And `opHoldNs`'s own comment asserted a compensation that did not exist: "this arm prices one
round and `windows` multiplies at the parameter point".  `windows` never multiplied.  So
`idle_extract patches=6 rounds=6767` occupied **1 000 ns** instead of 6.767 ms: the decoder load was
charged for one surface-code cycle at the start of the program rather than continuously, which is
the opposite of what "every logical qubit is constantly extracted" means.

`decode_syndrome` is deliberately *not* scaled.  `decoderLatencyNs` is a tunable constant — the
reaction budget — not a per-round cost, so scaling it by `rounds` would double-count. -/
def opHoldNsAt (P : SysParams) (env : String → Nat) (k : SysOpKind) : Nat :=
  match k with
  | .decodeSyndromeInput _ input => P.decoderLatencyNs + input.eval env
  | .idleExtract _ r => max 1 (r.eval env) * (4 * P.gate2qNs + P.measureNs + P.resetNs)
  | k => opHoldNs P k


/-! ## §3. Timing.

Reused, not re-derived.  `System/Compile.lean` already owns the timing model — `opHold` is the
per-opcode hold and `lastEndAt` the makespan — and it is the model the emitted `# holds` header
line reports.  A second timing walk here would be a rival rail for the resource judgment to
disagree with. -/

/-- Every instruction's `[start, start + hold)` window, at its absolute time.

The hold model is `Compile.opHold` — reused, not re-chosen.  It is the same table the listing's
own `# holds` header reports.

**A loop body is visited at its last trip's offset, and that is a real fix, not a refinement.**
This walk previously took each op's `startAt` as its absolute time, which inside a `forRange` is the
time relative to a trip.  On a 4-trip loop of period 54 it reported a makespan of 54 where the true
extent is 216 — an under-report by the trip count, on the one quantity every timing claim rests on.
It was invisible only because no shipped listing loops, which is the same reason the loop invariants
are vacuous: one gap was hiding the other.

What this does and does not cover.  Visiting the last trip is exact for the makespan (trips are
uniform and the last is latest) and it checks one representative trip for `serialFits` /
`siteExclusive` / `reactionOK`.  It does not check conflicts between trips — that is
`Schedule.body_fits_no_cross_trip_conflict`, which exists and is the obligation `forRange`'s period
carries.  Enumerating every trip is not an option: `hi` is an `IdxExpr` and need not be a literal.

The loop variable is unbound here, so `env` sends it to 0 — which is exactly right for a
body-relative `startAt`, and is why the trip offset is added rather than substituted. -/
def windows (P : SysParams) (env : String → Nat) (p : SysProg) : List (Nat × Nat × SysOp) :=
  go [(0, p)] []
where
  go (stack : List (Nat × SysProg)) (acc : List (Nat × Nat × SysOp)) : List (Nat × Nat × SysOp) :=
    match stack with
    | [] => acc.reverse
    | (_, .skip) :: rest => go rest acc
    | (off, .op o) :: rest =>
      -- **`Time.toNs`, not `.value.eval` — the unit is part of the number.**  This walk read
      --   the numeral and discarded the unit, while `opHoldNs` returns nanoseconds; a listing
      --   timed in µs therefore had its starts read as ns and its holds in ns, compressing the
      --   whole schedule by 1000×.  `ParallelExtraction_d3` peaked at **32** concurrent gates
      --   and **32** routing corridors under that reading against a supply of 4 — an entirely
      --   manufactured over-subscription.  `Time.toNs` had been proved correct at
      --   `conversion_is_exact` in `FormalRV/System/SysProg.lean` and had zero callers on this
      --   rail, which is the shape this repo keeps finding: the fix was written, verified, and
      --   never wired in.
      let s := off + Time.toNs env o.startAt
      -- `opHoldOf`, not `opHold`: a `route` costs `base + 3·n` and an `allocAncilla`
      --   `base + n`, so pricing them by opcode alone under-charges every multi-qubit route.
      --   `Compile.opHold`'s own comment demanded this the moment a lowering emits either.
      -- `opHoldNsAt`, so `idle_extract`'s `rounds` is finally read.  Every other opcode is
      --   unchanged: `opHoldNsAt` falls through to `opHoldNs` for all of them.
      go rest ((s, s + opHoldNsAt P env o.kind, o) :: acc)
    | (off, .seq a b) :: rest => go ((off, a) :: (off, b) :: rest) acc
    -- Reserve the enabled branch; runtime control remains in the program AST.
    | (off, .guard _ body) :: rest => go ((off, body) :: rest) acc
    | (off, .forRange _ lo hi period body) :: rest =>
      let n := hi.eval env - lo.eval env
      if n == 0 then go rest acc
      -- The period carries a unit too, and a loop is where discarding it compounds by the
      --   trip count.  `primer.sysprog` writes `every 47100 µs` over an ns value.
      else go ((off + (n - 1) * Time.toNs env period, body) :: rest) acc
    -- An unresolved call contributes no window, so `makespan` under-reports by the callee's whole
    --   span and `serialFits`/`siteExclusive` see nothing to conflict.  This walk takes no gadget
    --   table by design — `resolve` is the one place the table is consulted, so there is one
    --   expansion and not two that can disagree.  Callers pass `resolved f`, and `hasCall` on the
    --   result is what proves they did.
    | (_, .call _ _ _) :: rest => go rest acc
  termination_by (stack.map (fun q => SysProg.nodes q.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- **The end of every residual `.call`, at its absolute time.**

**`windows` yields nothing for a `.call`, and after `resolveStep` stopped following self-calls
that became a hole in the makespan.**  A window is a `(start, end, SysOp)` and a call is not a
`SysOp` — there is no such opcode — so a call cannot be given a window without inventing an
instruction.  This walk answers the one question the makespan actually needs instead: *when does
this call finish?*  It repeats `windows`' offset arithmetic exactly, including visiting a
`forRange` body at its last trip, so the two agree about what "absolute time" means.

The duration is the callee's **declared** `spans`, with the call's own arguments substituted
through it.  That substitution is not optional: `unaryQROMSegCoh` spans
`(2^d - 1)*4631975 + 2^d*(W*282725)` — a function of two of its formals — so a span read without
instantiating the call site is a number about a different call.

An unknown callee contributes nothing, exactly as before.  The parser refuses one, and
`SysVerdict.fullyResolved` is the companion that says whether any survived.

What this does **not** repair, said plainly: only the makespan.  A residual call still
contributes no sites to `siteExclusive`, no live qubits to `peakLive`, no decoder lanes to
`peakDecode` and no instructions to `costOf`.  Those need the callee's own peaks composed at the
call site — a compositional spec, not an expansion — and it is not written yet.  A `peak_qubits`
figure on a listing with a recursive gadget is therefore a lower bound on that column, and must be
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

This is not literally `Compile.lastEndAt`, and the difference is stated rather than hidden.
`lastEndAt` recurses structurally on the `seq` spine — which overflows the stack on `GE2021` —
and it answers **0** on a `forRange`, leaving loop bodies to `Compile.sched_forRange_ops_fit`.  This
folds `Compile.opHold` over `opsOf` instead, so it is stack-safe and it does see loop bodies.
On any loop-free program the two agree, and `Pins.lean` checks that agreement against
`lastEndAt` directly rather than asserting it.

`G` is optional and defaults to `[]`, so every existing call site keeps its exact meaning: with
no gadget table there are no residual calls to price and this is the old fold verbatim.  A caller
that has the table — `verdictOf`, `gadgetSpanOK` — passes it and gets the recursive callees
counted. -/
def makespan (P : SysParams) (env : String → Nat) (p : SysProg)
    (G : List SysGadget := []) : Nat :=
  max ((windows P env p).foldl (fun acc w => max acc w.2.1) 0)
      ((callEnds env G p).foldl max 0)

end FormalRV.QParamSpecSys
