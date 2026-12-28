import FormalRV.QParamSpecSys.Core.Spec.ResourceLine

/-!
# The `.sysprog` spec language: the verdict and the bound-key controls

The whole obligation over a parsed file (`SysVerdict`, `verdictOf`, at the parameter point
`litEnv`, with `hasFreeIndex`), and the bound-key controls, evaluated at that same point: a
satisfiable bound in each direction passes, a `k_max` too small and a `k_min` too large fail, a
bound with no floor never passes vacuously, an empty timing walk is refused, and a block that
declares only the exact keys is unaffected by the bound checker. -/

namespace FormalRV.QParamSpecSys

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser
open FormalRV.QEC.Parametric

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
  /-- Every declared gadget span covers its body. -/
  spansOK   : Bool
  /-- Every call was resolved. If this is `false`, the numbers above leave out the bodies of the
  unresolved calls. The parser refuses an undeclared callee, so a parsed file should always give
  `true`. -/
  fullyResolved : Bool
  /-- The six system parameters — bandwidth, runtime, peak qubits/width/decoders/factories. -/
  spec      : SysSpec
  deriving DecidableEq, Repr

/-- The verdict for a parsed file, with durations from `P`. The factory count `F` comes from the
header of the listing (`# schedule …`), with default `1`. -/
def verdictOf (f : SysFile) (P : SysParams) (env : String → Nat) : SysVerdict :=
  -- The durations come from `P`, the parsed machine block, and the reaction budget is
  -- `P.decoderLatencyNs`.
  let F := f.header.factories.getD 1
  -- Every column below is taken on the **resolved** program.  Taken on `f.body` they would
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

/-- The parameter point that sends every name to `0`. It is right only for a listing without a free
variable, which `hasFreeIndex` decides. -/
def litEnv : String → Nat := fun _ => 0

/-- Does the program mention any variable?  The control for `litEnv`: if a listing did contain a
free index, every number computed at `litEnv` would silently be wrong. -/
def idxHasVar : IdxExpr → Bool
  | .lit _ => false
  | .var _ => true
  | .add a b | .sub a b | .mul a b | .pow a b => idxHasVar a || idxHasVar b
  -- Every constructor is written out, because a catch-all arm could answer "no free index" for an
  -- expression that has one.
  | .div a b | .mod a b => idxHasVar a || idxHasVar b
  -- A table read is a free index whatever its subscript is.  `tSynth[0]` has a literal subscript
  --   but its value comes from a table no `.sysprog` carries, so a listing containing one cannot be
  --   priced at `litEnv` at all.
  | .arr _ _ => true
  | .tableMax _ _ => true
  | .ifLt x y a b => idxHasVar x || idxHasVar y || idxHasVar a || idxHasVar b
  -- a record band decodes a run-time register: never priceable at `litEnv`, like a table read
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

/-- **Does any number in this listing depend on a parameter?**  The control for `litEnv`: every
figure computed at `litEnv` sends each variable to 0, which is sound only for a listing that has
none.

The walk includes loop bounds and periods, which `opsOf` discards. For `for r in 0 ..< R`, `litEnv`
would send `R` to 0 and the loop would add nothing to the makespan. -/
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
    -- A call's arguments and start time are index expressions and are checked here.  Its
    --   callee's body is not — that is `resolved`'s job, and this predicate is meant to be run on
    --   the resolved program for exactly that reason.
    | .call _ args t :: rest =>
        idxHasVar t.value || args.any idxHasVar || go rest
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp only [SysProg.nodes, List.map_cons, List.sum_cons]; omega)

/-! ## §5c. The bound-key controls.

They are evaluated at `litEnv`, the parameter point defined in §6. -/

/-! ### The negative controls: one per direction, and one for the floor.

1. A `k_max` that is too small must fail.
2. A `k_min` that is too large must fail.
3. `runtime_ns_min: 5000` must fail although `5000 ≤ 6000`, the makespan of this listing. The floor
   is a property of the program and the machine, while the makespan also depends on the start times
   the author chose.

These are `#guard` evaluations of the checker on a small program, not theorems about its
executions. -/

/-- Controls only.  Atomic latencies chosen so the arithmetic is legible: a magic draw holds
2000 ns. -/
private def ctlP : SysParams :=
  { gate1qNs := 25, gate2qNs := 50, measureNs := 500, resetNs := 250,
    routeLatencyNs := 100, decoderLatencyNs := 1000, magicLatencyNs := 2000,
    frameUpdateNs := 25 }

/-- Controls only.  Two factories, 2000 ns each — so the floor is a genuine `ceil`, not a
multiplication that would look identical if the division were dropped. -/
private def ctlMachine : List (String × Nat) := [("factories", 2), ("magic_state_latency_ns", 2000)]

/-- Controls only.  Three magic draws, laid out back to back: makespan 6000 ns.
The gap is deliberate.  Floor 4000 < makespan 6000, and control (3) lives in between. -/
private def ctlProg : SysProg :=
  Parser.spine [
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 1)], startAt := ⟨.lit 2000, .ns⟩ },
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 2)], startAt := ⟨.lit 4000, .ns⟩ } ]

/-- Controls only.  Three ancilla allocations, none freed — `peak_qubits = 3`.  It is a program of
its own because `ctlProg` allocates nothing. -/
private def ctlQubits : SysProg :=
  Parser.spine [
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)],
          startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 1)],
          startAt := ⟨.lit 250, .ns⟩ },
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 2)],
          startAt := ⟨.lit 500, .ns⟩ } ]

/-! The ground facts the controls stand on, pinned so a failing control can be read. -/
#guard (costOf ctlProg).magic == 3
#guard (specOf ctlP litEnv ctlProg).runtimeNs == 6000
#guard (specOf ctlP litEnv ctlQubits).peakQubits == 3
#guard (match magicSupplyFloorOf ctlProg ctlMachine with | .ok n => n | .error _ => 0) == 4000

/-! ### Control (4): an empty timing walk.

`windows` skips a `forRange` whose trip count evaluates to `0`. A listing with symbolic loop bounds
and no `witness` therefore has makespan `0` although it has instructions, and every `k_max` would
hold trivially. -/
private def ctlVanished : SysProg :=
  -- `n` is unbound, so `litEnv` grounds it to 0: zero trips, and the body never runs.
  Parser.spine [
    .forRange "i" (.lit 0) (.var "n") ⟨.lit 1, .ns⟩
      (Parser.spine [
        .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)],
              startAt := ⟨.lit 0, .ns⟩ } ]) ]

/-! the two halves the gate conjoins, pinned separately so a failure is readable -/
#guard (specOf ctlP litEnv ctlVanished).runtimeNs == 0
#guard 0 < (costOf ctlVanished).ops
#guard scheduleIsVacuous ctlP litEnv ctlVanished == true

/-! The bound `runtime_ns_max: 1` is refused on this program. -/
#guard specBoundsOK ctlP litEnv ctlVanished ctlMachine [("runtime_ns_max", 1)] == false

/-! The check does not refuse a listing whose timing walk is not empty. -/
#guard scheduleIsVacuous ctlP litEnv ctlProg == false
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 6000)] == true

/-! The ceil is exercised: 3 states on 2 factories is two rounds, not one and a half. -/
#guard magicSupplyFloorNs 3 2 2000 == 4000
#guard magicSupplyFloorNs 4 2 2000 == 4000
#guard magicSupplyFloorNs 5 2 2000 == 6000

/-! ### Positive: a satisfiable bound in each direction passes. -/
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 6000)] == true
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 999999)] == true
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 4000)] == true
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 1)] == true
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_qubits_max", 3)] == true

/-! ### Negative (1) — a `k_max` that is too small must fail. -/
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 5999)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_qubits_max", 2)] == false

/-! ### Negative (2) — a `k_min` that is too large must fail. -/
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 4001)] == false

/-! ### Negative (3) — the one that separates a floor from a measurement.

`5000 ≤ 6000`, so a checker comparing `runtime_ns_min` against this listing's own makespan passes
it.  The floor is 4000 and the answer is `false`. -/
#guard decide (5000 ≤ (specOf ctlP litEnv ctlProg).runtimeNs)
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 5000)] == false

/-! ### Refusal — a bound with no floor never passes vacuously.

No `machine` block, `factories: 0`, and a missing latency are three separate refusals, and a
column with no schedule-invariant floor is a fourth.  Each is `false`, never `true`. -/
#guard specBoundsOK ctlP litEnv ctlProg [] [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlProg [("factories", 0), ("magic_state_latency_ns", 2000)]
         [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlProg [("factories", 2)] [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_qubits_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_decoders_min", 0)] == false

/-! ### A block with only exact keys.

`specSpecOK` checks these keys. The bound checker returns `[]` on a block that contains no bound
key. -/
#guard specSpecOK ctlP litEnv ctlProg [("runtime_ns", 6000)] == true
#guard specSpecOK ctlP litEnv ctlProg [("runtime_ns", 5999)] == false
#guard specBoundFailures ctlP litEnv ctlProg ctlMachine [("runtime_ns", 6000)] == []
#guard specBoundFailures ctlP litEnv ctlProg [] [] == []

/-! ### The companion distinguishes "no bounds" from "bounds held". -/
#guard specBoundKeysPresent [] == []
#guard specBoundKeysPresent [("runtime_ns", 6000)] == []
#guard specBoundKeysPresent [("runtime_ns_min", 4000), ("peak_qubits_max", 3)]
         == ["runtime_ns_min", "peak_qubits_max"]
#guard specBoundKeyNames.length == 18

end FormalRV.QParamSpecSys
