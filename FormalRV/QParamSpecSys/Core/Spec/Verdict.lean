import FormalRV.QParamSpecSys.Core.Spec.ResourceLine

/-!
# The `.sysprog` spec language: the verdict and the bound-key controls

The whole obligation over a parsed file (`SysVerdict`, `verdictOf`, at the parameter point
`litEnv`, with `hasFreeIndex`), and the bound-key controls, evaluated at that same point: a
satisfiable bound in each direction passes, a `k_max` too small and a `k_min` too large fail, a
bound with no floor never passes vacuously, a vanished walk is caught, and a listing declaring
only the exact keys gets the same verdict as before.
-/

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
  /-- **DID EVERY CALL RESOLVE?**  `false` means the numbers above are a report on a program with
  a hole in it.  The parser refuses an undeclared callee, so this should be unreachable — and it is
  reported anyway, because "unreachable" is what every silent zero in this repo was called first. -/
  fullyResolved : Bool
  /-- THE SIX SYSTEM PARAMETERS — bandwidth, runtime, peak qubits/width/decoders/factories. -/
  spec      : SysSpec
  deriving DecidableEq, Repr

/-- `d`, `react` and `F` come from the listing's OWN header (`# schedule …`), not from a caller's
choice — a verdict computed at a different distance than the one the listing was compiled at is the
defect `system-layer` errata already found once (a d=27 schedule priced as d=51). -/
def verdictOf (f : SysFile) (P : SysParams) (env : String → Nat) : SysVerdict :=
  -- NO `d` AND NO `react` ARGUMENT ANY MORE.  Both were code/round-flavoured; the durations come
  --   from `P`, which is the PARSED machine block, and the reaction budget is `P.decoderLatencyNs`.
  let F := f.header.factories.getD 1
  -- EVERY COLUMN BELOW IS TAKEN ON THE **RESOLVED** PROGRAM.  Taken on `f.body` they would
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

/-- The parameter point the shipped corpus was emitted at.  Every symbolic name resolves to 0
here because the listings are fully instantiated — they contain no free variable.  `Pins.lean`
checks that claim rather than assuming it. -/
def litEnv : String → Nat := fun _ => 0

/-- Does the program mention any variable?  The control for `litEnv`: if a listing DID contain a
free index, every number computed at `litEnv` would silently be wrong. -/
def idxHasVar : IdxExpr → Bool
  | .lit _ => false
  | .var _ => true
  | .add a b | .sub a b | .mul a b | .pow a b => idxHasVar a || idxHasVar b
  -- `div`/`mod`/`arr` arrived with the `.qec` lowering; spelled out rather than absorbed by a
  --   catch-all, because a missed arm here answers "no free index" and `litEnv` then sends a real
  --   parameter to `0` — the exact mispricing this predicate exists to prevent.
  | .div a b | .mod a b => idxHasVar a || idxHasVar b
  -- A TABLE READ IS A FREE INDEX WHATEVER ITS SUBSCRIPT IS.  `tSynth[0]` has a literal subscript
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

**THIS WALKED `opsOf` AND SO COULD NOT SEE A LOOP BOUND.**  `opsOf` flattens to instructions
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
    -- A CALL'S ARGUMENTS AND START TIME ARE INDEX EXPRESSIONS AND ARE CHECKED HERE.  Its
    --   callee's BODY is not — that is `resolved`'s job, and this predicate is meant to be run on
    --   the resolved program for exactly that reason.
    | .call _ args t :: rest =>
        idxHasVar t.value || args.any idxHasVar || go rest
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-! ## §5c. The bound-key controls.

THEY LIVE HERE, NOT BESIDE §5b′, FOR ONE REASON: `litEnv` — the parameter point every control is
evaluated at — is defined in §6 below the definitions it is used with, and a control evaluated at a
DIFFERENT env would be a control on a different program.  A second zero-env defined next to the
checker would be exactly the two-defaults-for-one-parameter shape `dOf` was built to end. -/

/-! ### The negative controls — one per direction, and one for the floor itself.

**A BOUND CHECKER THAT ACCEPTS EVERYTHING IS THE FAILURE MODE HERE**, and only a control that FAILS
proves it does not.  Three shapes are pinned below and each `== false` is the whole evidence for one
claim:

1. `k_max` too small must FAIL — the upper direction refuses.
2. `k_min` too large must FAIL — the lower direction refuses.
3. **`runtime_ns_min: 5000` must FAIL even though `5000 ≤ 6000 = this listing's makespan`.**
   This is the control that separates a FLOOR from a MEASUREMENT: a checker that compared `k_min`
   against the computed column would pass it, and would be reporting a property of the author's
   chosen start times as a property of the program.  It is the single control that would catch the
   careless implementation of this whole section.

`#guard`, NOT A THEOREM.  These are kernel evaluations of the checker on a hand-built program;
nothing below is proved about executions of `ctlProg`. -/

/-- Controls only.  Atomic latencies chosen so the arithmetic is legible: a magic draw holds
2000 ns. -/
private def ctlP : SysParams :=
  { gate1qNs := 25, gate2qNs := 50, measureNs := 500, resetNs := 250,
    routeLatencyNs := 100, decoderLatencyNs := 1000, magicLatencyNs := 2000,
    frameUpdateNs := 25 }

/-- Controls only.  TWO factories, 2000 ns each — so the floor is a genuine `ceil`, not a
multiplication that would look identical if the division were dropped. -/
private def ctlMachine : List (String × Nat) := [("factories", 2), ("magic_state_latency_ns", 2000)]

/-- Controls only.  THREE magic draws, laid out back to back: makespan 6000 ns.
THE GAP IS DELIBERATE.  Floor 4000 < makespan 6000, and control (3) lives in between. -/
private def ctlProg : SysProg :=
  Parser.spine [
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 1)], startAt := ⟨.lit 2000, .ns⟩ },
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 2)], startAt := ⟨.lit 4000, .ns⟩ } ]

/-- Controls only.  Three ancilla allocations, none freed — `peak_qubits = 3`.  THIS IS THE
OWNER'S QUBIT COUNT, and it needs its own program because `ctlProg` allocates nothing. -/
private def ctlQubits : SysProg :=
  Parser.spine [
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)],
          startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 1)],
          startAt := ⟨.lit 250, .ns⟩ },
    .op { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 2)],
          startAt := ⟨.lit 500, .ns⟩ } ]

/-! THE GROUND FACTS THE CONTROLS STAND ON, PINNED SO A FAILING CONTROL CAN BE READ. -/
#guard (costOf ctlProg).magic == 3
#guard (specOf ctlP litEnv ctlProg).runtimeNs == 6000
#guard (specOf ctlP litEnv ctlQubits).peakQubits == 3
#guard (match magicSupplyFloorOf ctlProg ctlMachine with | .ok n => n | .error _ => 0) == 4000

/-! ### Control (4) — the vanished walk.  Found on `Grover.sysprog`:
makespan **0** with **31560** resolved ops and no `witness`, because `windows` skips a `forRange`
whose trip count grounds to `0`.  Every `k_max` is then trivially true — a bound satisfied by a
schedule that does not exist.

ON TODAY'S CORPUS THIS IS UNREACHABLE THROUGH `#sys_resource`, and that is not a reason to skip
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

/-! AND THE ABSURD BOUND IS REFUSED, NOT SATISFIED.  `runtime_ns_max: 1` on a program that
resolves to real instructions must not pass because the walk lost them. -/
#guard specBoundsOK ctlP litEnv ctlVanished ctlMachine [("runtime_ns_max", 1)] == false

/-! AND THE GATE DOES NOT FIRE ON A HEALTHY LISTING — otherwise it would refuse everything and
the control above would prove nothing. -/
#guard scheduleIsVacuous ctlP litEnv ctlProg == false
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_max", 6000)] == true

/-! THE CEIL IS EXERCISED: 3 states on 2 factories is TWO rounds, not one and a half. -/
#guard magicSupplyFloorNs 3 2 2000 == 4000
#guard magicSupplyFloorNs 4 2 2000 == 4000
#guard magicSupplyFloorNs 5 2 2000 == 6000

/-! ### POSITIVE: a satisfiable bound in each direction passes. -/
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

`5000 ≤ 6000`, so a checker comparing `runtime_ns_min` against THIS LISTING'S OWN MAKESPAN passes
it.  The floor is 4000 and the answer is `false`. -/
#guard decide (5000 ≤ (specOf ctlP litEnv ctlProg).runtimeNs)
#guard specBoundsOK ctlP litEnv ctlProg ctlMachine [("runtime_ns_min", 5000)] == false

/-! ### Refusal — a bound with no floor never passes vacuously.

NO `machine` BLOCK, `factories: 0`, and a MISSING LATENCY are three separate refusals, and a
column with no schedule-invariant floor is a fourth.  Each is `false`, never `true`. -/
#guard specBoundsOK ctlP litEnv ctlProg [] [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlProg [("factories", 0), ("magic_state_latency_ns", 2000)]
         [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlProg [("factories", 2)] [("runtime_ns_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_qubits_min", 1)] == false
#guard specBoundsOK ctlP litEnv ctlQubits ctlMachine [("peak_decoders_min", 0)] == false

/-! ### THE EXACT KEYS ARE UNTOUCHED — a listing declaring only them gets today's verdict.

THE REGRESSION THAT MATTERS: `specSpecOK` is not consulted by anything above, and the bound
checker is `[]`-valued on a block containing no bound key.  So a corpus listing's verdict is the
conjunction of exactly what it was, plus `true`. -/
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
