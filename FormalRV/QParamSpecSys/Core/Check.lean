/-
  FormalRV.QParamSpecSys.Check
  ────────────────────────────
  **`#sys_resource "…/f.sysprog"` — RUN THE SYSTEM-LEVEL OBLIGATION AT BUILD TIME.**

  Why a command rather than a `#guard` over a bound term: `sys_def` reflects a listing through
  `ToExpr`, and the two largest shipped listings (`GE2021`, 9,350 instructions;
  `Gidney2025`, 5,170) overflow the elaborator's stack as terms.  They are exactly the listings
  whose resource figures matter most.  This command streams instead — it parses, counts, checks and
  stores nothing — so the obligation runs on the whole corpus rather than on the part that fits.

  ⚠ IT REFUSES.  A declared key that disagrees with the count is an elaboration error, not a
  warning.  `Pins.lean` carries the negative control proving that.

  ⚠⚠ IT ALSO REPORTS THE WITNESSES.  A listing can satisfy every invariant by exercising none of
  them, and on the shipped corpus most of them do exactly that.  The log line prints
  `magic/adaptive/bands/loops` beside the verdict so a green build cannot be read as a strong claim
  when it is a vacuous one.
-/
import FormalRV.QParamSpecSys.Core.Spec
import FormalRV.QParamSpecSys.Core.Schedule
import Lean.Elab.Command

namespace FormalRV.QParamSpecSys

open Lean Lean.Elab FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

/-- `#sys_resource "…/f.sysprog"` — parse it, count it, and hold its `resource` line to the count.
Reports the counted line so a listing's declaration can be DERIVED from its own parse.

⚠ A PARAMETRIC LISTING CANNOT BE PRICED WITHOUT A PARAMETER POINT, and pretending otherwise is
how `for r in 0 ..< R` came to be scored at `span = 0`.  The optional `with R=3, …` clause supplies
one EXPLICITLY; without it every variable is 0 and `hasFreeIndex` refuses the file outright. -/
syntax (name := sysResource) "#sys_resource " str (" with " ident " = " num)? : command

open Lean.Elab.Command in
@[command_elab sysResource]
def elabSysResource : CommandElab := fun stx => do
  match stx with
  | `(#sys_resource $path:str $[with $v:ident = $n:num]?) => do
      let p := path.getString
      logInfo "Resource report only: legacy liveness and loop projections do not certify \
        allocation/release or syscall completeness. Use VerifiedResources.FileCertificate \
        for the strict supported-region resource and protocol certificate."
      -- ★ THE PARAMETER POINT, from the command itself — now an OVERRIDE, not the only source.
      let binds : List (String × Nat) :=
        match v, n with
        | some vi, some ni => [(vi.getId.toString, ni.getNat)]
        | _, _ => []
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseFile src with
      | .error e => throwError s!"#sys_resource: {p} REFUSED — {e}"
      | .ok f =>
        -- ★★ THE LISTING'S OWN `witness` LINE IS THE PARAMETER POINT, and the `with` clause
        --    overrides one name in it.  The clause binds exactly ONE variable and the `.qec` sources
        --    this corpus compiles carry up to five, so the command form could never state their
        --    point at all.  ⚠ The override is applied ON TOP of the witness so a command that
        --    re-prices at a different `n` still gets the file's other bindings.
        let env : String → Nat := fun s =>
          match binds.find? (fun q => q.1 == s) with
          | some q => q.2
          | none   => f.env s
        let hasPoint := !binds.isEmpty || !f.witness.isEmpty
        -- ★★ EVERY FIGURE IS TAKEN ON THE **RESOLVED** PROGRAM.  On `f.body` a gadget-structured
        --    listing prices at all zeros and satisfies every invariant by having nothing to check.
        let rp := resolved f
        -- ⚠ THE DISTANCE COMES FROM THE LISTING'S OWN HEADER, and it is bound ONCE.  A verdict
        --   computed at a different distance than the one the listing was compiled at is the
        --   mispricing `system-layer` errata already found (a d=27 schedule priced as d=51);
        --   re-reading it inline at each use is how two figures in one report come to differ.
        let ms ← match parseMachineUnits src with
          | .ok fields => pure fields
          | .error error => throwError "{error}"
        -- ★★★ THE TIMING PARAMETERS ARE THE PARSED ONES.  ⚠ `paramsOf` is `none` when the block
        --    omits an atomic latency, and that is a REFUSAL — the checker must not supply a
        --    duration the artifact did not declare.
        match paramsOf ms with
        | none =>
          throwError s!"#sys_resource: {p} does not declare its ATOMIC TIMING PARAMETERS —                         gate1q_ns, gate2q_ns, measure_ns, reset_ns, route_latency_ns,                         decoder_latency_ns and magic_state_latency_ns are all required"
        | some P =>
        let v := verdictOf f P env
        let rs := parseResource src
        -- ⚠ THE CONTROL FOR `litEnv`.  Every number below is computed with every variable at 0; if
        --   the listing carried a free index that would be silently wrong, so it is checked.
        -- ⚠⚠ CHECKED ON THE RESOLVED PROGRAM: a parameter that appears only inside a gadget body is
        --   invisible in `f.body`, and that is precisely the listing whose numbers would be wrong.
        if hasFreeIndex rp && !hasPoint then
          throwError s!"#sys_resource: {p} contains a FREE INDEX and states no `witness` — \
                        every variable would be sent to 0 and the figures would be silently wrong"
        -- (0) EVERY CALL MUST HAVE RESOLVED.  The parser refuses an undeclared callee, so this
        --     should be unreachable — which is exactly why it is checked rather than assumed.
        if !v.fullyResolved then
          throwError s!"#sys_resource: {p} has UNRESOLVED CALLS — every column below would be a \
                        report on a program with a hole in it"
        -- (0b) A DECLARED GADGET SPAN MUST COVER ITS BODY.  This is the one number a human supplies
        --      that nothing else derives; under-declaring it mis-prices every call site.
        if !v.spansOK then
          let bad := (badSpans P env f.gadgets).map (fun t =>
            s!"{t.1}: declares {t.2.1}, body needs {t.2.2}")
          throwError s!"#sys_resource: {p} UNDER-DECLARES a gadget span — \
                        {String.intercalate "; " bad}"
        -- (1) The declared keys must match the count.
        if !specSysFileOK f rs then
          let bad := (countedKeysOf f).filterMap (fun kv =>
            match declared rs kv.1 with
            | some dv => if dv == kv.2 then none else some s!"{kv.1}: declared {dv}, counted {kv.2}"
            | none => none)
          throwError s!"#sys_resource: {p} MISSTATES its resource — {String.intercalate "; " bad}"
        -- (1b) ★★ THE SIX SYSTEM PARAMETERS.  A declared peak that disagrees with the computed one
        --      is refused exactly as a declared count is — same mechanism, different KIND of number.
        let ss ← match parseNamedResourceSpecs src with
          | .ok fields => pure fields
          | .error error => throwError "{error}"
        if !specSpecOK P env rp ss then
          let bad := (specKeys P env rp).filterMap (fun kv =>
            match declared ss kv.1 with
            | some dv => if dv == kv.2 then none else some s!"{kv.1}: declared {dv}, computed {kv.2}"
            | none => none)
          throwError s!"#sys_resource: {p} MISSTATES its spec — {String.intercalate "; " bad}"
        -- (1b′) ★★★ **THE DECLARED BOUNDS — `k_min` / `k_max`, DIRECTION IN THE NAME.**
        --      ⚠⚠ (1b) ABOVE IS AN EQUALITY, AND AN EQUALITY IS A MEASUREMENT OF ONE SCHEDULE.
        --      `runtime_ns: 6000` says this arrangement of these instructions takes 6000 ns; it
        --      cannot say the program takes AT MOST that (a claim a worse schedule could still
        --      honour) or AT LEAST that (a claim about EVERY schedule).  `Spec.lean §5b′` adds both.
        --      ⚠⚠⚠ A `k_min` IS NOT CHECKED AGAINST THE COMPUTED COLUMN.  It is checked against a
        --      SCHEDULE-INVARIANT floor — for `runtime_ns`, the magic-supply floor
        --      `ceil(magic / factories) * magic_state_latency_ns`, which no reordering can beat.
        --      On the other eight columns no such floor exists at this layer and the key REFUSES.
        --      ★ A BOUND THAT CANNOT BE EVALUATED IS A REFUSAL, NEVER A SILENT PASS — a listing
        --      with no `machine` block that declares `runtime_ns_min` is an error here, not a tick.
        let bfail := specBoundFailures P env rp ms ss
        if !bfail.isEmpty then
          let bad := bfail.map (fun t => s!"{t.1}: {t.2}")
          throwError s!"#sys_resource: {p} FAILS a declared spec BOUND — {String.intercalate "; " bad}"
        -- (1c) ★★★ **DOES THE DEMAND FIT THE MACHINE?**  This is the only obligation on this rail
        --      whose right-hand side is an INPUT rather than a derivation — the assumption half.
        if !machineFits P env rp ms then
          let bad := (overSupply P env rp ms).map (fun t =>
            s!"{t.1}: machine supplies {t.2.1}, listing demands {t.2.2}")
          throwError s!"#sys_resource: {p} DOES NOT FIT its machine — {String.intercalate "; " bad}"
        -- (1d) ⚠⚠ **THE FACTORY COUNT IS DECLARED TWICE AND NOTHING HELD THE TWO EQUAL.**
        --      `# schedule … factories=F` drives `magicSupplyOK` (an aggregate rate check) and
        --      `machine { factories: N }` drives the peak fit — the SAME hardware quantity, on two
        --      rails, free to drift.  This repo has already paid for that shape once: `Timing`'s
        --      magic bank quoted `12000` and `FactoryModel`'s `135` for one quantity, and the two
        --      sat side by side until someone noticed they were in different units.
        --      ★ They agree at `1` on every shipped listing today, which is exactly when to pin it —
        --      a check added after a drift is a check that cannot prove the drift never happened.
        -- ★★★ GENERALISED: EVERY tunable written in both places must agree, not only `factories`.
        let conflicts := tunableConflicts f ms
        if !conflicts.isEmpty then
          let bad := conflicts.map (fun t =>
            s!"{t.1}: header says {t.2.1}, machine block says {t.2.2}")
          throwError s!"#sys_resource: {p} declares a tunable TWICE with two values — \
                        {String.intercalate "; " bad}"
        -- (1e) ★★★ **EVERY TUNABLE MUST BE DECLARED IN THE FILE.**
        --      ⚠⚠ THIS RULE WAS BEING BROKEN FOUR WAYS.  `d` had TWO different silent defaults
        --      (`getD 27` here, `getD 3` in `Pins`); the cycle duration was written in every
        --      listing and parsed by NOTHING while `makespanTime` hard-coded `.us`; and the
        --      distillation period was a Lean constant no listing could override.  A knob the
        --      CHECKER supplies is not a knob the ARTIFACT has, and a figure computed at a
        --      defaulted distance is a figure about a machine the listing never named.
        let missing := missingTunables f ms
        if !missing.isEmpty then
          throwError s!"#sys_resource: {p} does not DECLARE its system parameters — missing \
                        {String.intercalate ", " missing}.  Every tunable must be in the file; \
                        the checker must not supply one."
        -- (1f) ★★★ **EVERY LIVE LOGICAL QUBIT MUST BE UNDER IDLE EXTRACTION.**
        --      ⚠⚠ A patch is protected by being MEASURED, not by being allocated.  A listing that
        --      names a logical qubit and does not cover it with an `idle_extract` is describing a
        --      qubit that is decohering — and its decoder demand is under-reported by the live-patch
        --      count, which is how `Grover` came to claim `peak_decoders: 1` while holding ~76
        --      patches live.
        if !idleExtractOK env rp then
          throwError s!"#sys_resource: {p} leaves {uncoveredPatches env rp} LOGICAL QUBITS WITHOUT                         IDLE EXTRACTION — it names {patchesNamed env rp} patches and covers                         {idleCover env rp}.  Every live logical qubit is extracted and decoded                         every round; add `idle_extract patches=… rounds=…`."
        -- (2) The system invariants.
        --
        -- ⚠⚠⚠ **`monotone` AND `serial` ARE SHAPE CLAIMS, NOT SOUNDNESS REQUIREMENTS, AND THROWING
        --     ON THEM MADE A PARALLEL LISTING UNWRITABLE.**  `serialFits`' own docstring says so —
        --     *"a genuinely parallel listing SHOULD violate it, and the parallel-PPM work exists to
        --     produce exactly that"* — and yet both were hard errors, so the corpus could not
        --     contain the one listing that would make `peak_decoders` mean anything.  That is a
        --     checker enforcing the very vacuity it reports.
        --
        -- ★ SO THE LISTING DECLARES ITS OWN SHAPE, in the `spec` block it already carries:
        --     `overlap: 0`  ⇒ it claims to be SERIAL   ⇒ both are ENFORCED
        --     `overlap: N`  ⇒ it claims to be PARALLEL ⇒ both are REPORTED, not thrown
        --   and the claim is not free: `overlap` is computed, so a serial listing cannot escape the
        --   check by declaring a number, and a parallel one cannot claim serial.
        --
        -- ⚠ `siteExclusive` IS NOT GATED.  It is the SOUNDNESS property — two operations may not
        --   hold one qubit at once, at any schedule shape — and on a serial listing it was implied
        --   by `serial` and therefore never independently exercised.  On a parallel listing it is
        --   the only thing standing between a schedule and a physically impossible one.
        let claimsSerial := v.spec.overlap == 0
        if claimsSerial && !v.monotone then
          throwError s!"#sys_resource: {p} start times run BACKWARDS (and it declares overlap: 0)"
        if claimsSerial && !v.serial then
          throwError s!"#sys_resource: {p} has OVERLAPPING windows but declares overlap: 0"
        -- ⚠ ON A SERIAL LISTING THIS IS IMPLIED BY `serial` AND SO IS NOT INDEPENDENTLY EXERCISED:
        --   if no two consecutive windows overlap at all, no two can share a site.  It is checked
        --   anyway because it is the invariant that survives when the listing stops being serial,
        --   which is the whole point of the parallel-PPM work.
        if !v.exclusive then throwError s!"#sys_resource: {p} holds one SITE in two windows at once"
        if !v.magicOK then
          throwError s!"#sys_resource: {p} draws {v.cost.magic} magic states, supply allows fewer"
        if !v.reaction then throwError s!"#sys_resource: {p} violates the REACTION budget"
        -- [!] THE `schedule { … }` BLOCK IS GONE, BY THE OWNER'S DECISION.  It carried two
        --   opt-in claims, `feasible` and `tight`, which this gate adjudicated.  Removed here
        --   rather than left unreachable: a gate nobody can reach is indistinguishable from a
        --   gate that passes, and this file's own rule is that an absent obligation and a
        --   satisfied one must never look the same.
        -- [!!] WHAT THIS RETIRES, SAID PLAINLY: feasibility (does an instruction start before
        --   its release, or oversubscribe an axis?) and tightness (could it have started
        --   earlier?).  The MACHINERY survives in `QParamSpecSys.Laws` and is still exercised
        --   there against hand-built task lists; what is gone is the artifact-level DECLARATION
        --   by which a listing opted into being held to them.
        -- ⚠⚠⚠ **THE REPORT IS NOT IN AN `else`, AND THAT WAS A REAL DEFECT.**  Adding the gate above
        --   re-bound the `else` that used to belong to the `reaction` check, so the whole `✓` line —
        --   including `★★ SPEC:` — would have VANISHED for the first listing that declared a
        --   `schedule { … }` block.  The one listing opting in to the strongest obligation would have
        --   been the one that reported nothing.
        let keys := resourceKeysPresent rs
        let declaredNote :=
          if keys.isEmpty then "⚠ DECLARES NOTHING (vacuous)"
          else s!"{keys.length}/{keyNames.length} keys checked"
        -- ⚠⚠ THE CROSS-LAYER DIVERGENCE, SURFACED RATHER THAN ABSORBED.  The header records what
        --   the PPM program the listing was compiled from needed.  When the listing schedules
        --   fewer magic states than that, `magic: 0` is a true statement about an INCOMPLETE
        --   schedule, and `magicSupplyOK` is satisfied by having nothing to supply.
        let magicNote :=
          match f.header.claimedMagic with
          | some c =>
            if c == v.cost.magic then s!"magic: header {c} = scheduled {v.cost.magic} ✓"
            else s!"⚠⚠ MAGIC UNSCHEDULED: header claims {c}, listing schedules \
                   {v.cost.magic} — magicSupplyOK is VACUOUS here"
          | none => "⚠ header states no magic claim"
        -- ★★ THE LEVEL, REPORTED ON EVERY BUILD.  A listing under `System/` that is entirely
        --   logical is a LATTICE-SURGERY schedule, not a physical one, and saying so on the
        --   build line is the difference between a known gap and a mislabelled artifact.
        let levelNote :=
          if fullyPhysical rp then
            s!"★ LEVEL: physical ({physicalOps rp} ops)"
          else if physicalOps rp == 0 then
            s!"⚠⚠ LEVEL: LOGICAL — {logicalOps rp} ops name CODE PATCHES, not physical qubits.                  Lattice surgery and syndrome extraction are NOT lowered; `gate2q: {v.cost.gate2q}`"
          else
            s!"⚠ LEVEL: MIXED — {logicalOps rp} logical, {physicalOps rp} physical"
        -- ★★ THE STRUCTURE LINE.  `ops` is the size of the COMPUTATION and `nodes` the size of the
        --    TEXT; a listing whose two are within a constant factor has been inlined, which is the
        --    state the whole shipped corpus was in.  Printing the ratio makes that visible on
        --    every build rather than only when someone thinks to look.
        let nodeCount :=
          f.body.nodes + (f.gadgets.map (fun g => g.body.nodes)).foldl (· + ·) 0
        let structNote :=
          s!"★ STRUCTURE: {f.gadgets.length} gadgets, {v.witness.callSites} call sites, \
             {v.witness.loops} loops — {nodeCount} text nodes for {v.cost.ops} resolved ops"
        -- ★★★ THE SIX SYSTEM PARAMETERS, ON EVERY BUILD.
        -- ⚠⚠ `overlap` IS PRINTED BESIDE THEM AND NOT BELOW THEM.  Three of the six —
        --    decoders, factories, routes — are peaks over CONCURRENT windows, and on a schedule
        --    where no two windows overlap they are maxima over ONE instruction.  `peak_qubits` is
        --    the exception: a qubit stays live across serially-scheduled instructions, so it is a
        --    real figure even here.  Printing the companion inline is what stops the three being
        --    read as the fourth.
        let sp := v.spec
        let vacuityNote :=
          if sp.overlap == 0 then
            "⚠⚠ overlap=0 — SERIAL: decoders/factories/routes are maxima over ONE instruction"
          else s!"★ overlap={sp.overlap} windows"
        -- ⚠⚠ **THE SIX FIGURES BELOW ARE COMPUTED, NOT DECLARED, AND UNTIL NOW THE LINE DID NOT
        --    SAY WHICH.**  `specSpecOK` skips a key the listing omits (`none => true`), so a
        --    listing with NO `spec` block passed it and still printed this row — the walk's own
        --    numbers, reported in the position a reader takes for a checked declaration.  The
        --    resource and machine blocks have carried their presence companions all along; this
        --    is the third, and it is the one that was missing.
        let sKeys := specKeysPresent ss
        let specDeclNote :=
          if sKeys.isEmpty then
            "⚠⚠ NO EXACT `spec` KEYS — the figures above are COMPUTED and DECLARED BY NOTHING; \
             specSpecOK compared 0 keys"
          else if sKeys.length < specKeyNames.length then
            s!"⚠ spec declares {sKeys.length}/{specKeyNames.length} keys — the \
               {specKeyNames.length - sKeys.length} it omits were not checked"
          else s!"★ spec: {sKeys.length}/{specKeyNames.length} keys declared and checked"
        -- ★★★ THE BOUND COMPANION.  `specBoundsOK … [] = true` is the state of EVERY listing in
        --   the corpus today — not one declares a bound — so an unreported empty verdict would
        --   read as "all bounds hold" on nine columns of nothing.  The same failure
        --   `specKeysPresent` exists for, one key set out.
        let bKeys := specBoundKeysPresent ss
        let boundNote :=
          if bKeys.isEmpty then
            s!"⚠⚠ NO BOUND KEYS — every spec figure above is an EQUALITY about THIS schedule; 0/{specBoundKeyNames.length} `k_min`/`k_max` declared, so specBoundsOK compared nothing"
          else
            s!"★ bounds: {bKeys.length}/{specBoundKeyNames.length} declared and CHECKED — {String.intercalate ", " bKeys}"
        -- ★★ THE FLOOR ITSELF, PRINTED WHETHER OR NOT A BOUND IS DECLARED.  It is the only
        --   schedule-invariant runtime figure this layer has, and a reader comparing it with the
        --   `runtime=` above can see how much of the makespan the magic supply actually forces.
        let floorNote :=
          match magicSupplyFloorOf rp ms with
          | .ok fl =>
            s!"★ magic-supply floor = {fl} ns on {(costOf rp).magic} magic states — the ONLY schedule-invariant runtime lower bound here (⚠ a floor of 0 forces nothing)"
          | .error e => s!"⚠ runtime floor UNAVAILABLE — {e}; a `runtime_ns_min` here would REFUSE"
        let specNote :=
          -- ⚠⚠ **THE UNITS ON THIS LINE WERE `µs` AND THE FIGURES WERE `ns`.**  `makespan` folds
          --   `opHoldNs`, and `opSyndromeRate` divides bits by that same nanosecond hold — so
          --   the build report was quoting both a runtime and a bandwidth 1000× off, in the one
          --   place a reader actually looks.  ⚠ `bandwidth_bits_us` IS STILL THE DECLARED KEY'S
          --   NAME; that half is a `Spec.lean` repair, and printing the true unit here is what
          --   makes the disagreement visible instead of consistent-and-wrong.
          -- ★ `gates` JOINS THE ROW.  `peak_gates` is the sixth supply column and it was computed,
          --   declared and never printed.
          s!"★★ SPEC: bandwidth={sp.bandwidth} bits/ns  runtime={sp.runtimeNs} ns  \
             qubits={sp.peakQubits} (width {sp.peakWidth})  decoders={sp.peakDecode}  \
             factories={sp.peakMagic}  routes={sp.peakRoute}  gates={sp.peakGates}\n    \
             {vacuityNote}\n    {specDeclNote}\n    {boundNote}\n    {floorNote}"
        let mKeys := machineKeysPresent ms
        let fitNote :=
          if mKeys.isEmpty then
            "⚠ NO `machine` BLOCK — the demand/supply check compared NOTHING"
          else s!"★ FITS its machine on {mKeys.length}/{machineKeyNames.length} declared supplies"
        -- ⚠⚠ THE SCHEDULE COMPANION.  A listing with no `schedule` block is reported as
        --   UNCHECKED, never omitted — an absent obligation and a satisfied one must not look the
        --   same in the build log, which is the failure this whole layer keeps re-learning.
        -- THE SPAN COMPANION.  `spanFitsEverywhere` can be `true` because every comparison
        --   was `0 <= 0`: `gadgetSpanOK` evaluates a gadget span at the FILE parameter point,
        --   where that gadget own FORMALS are unbound and an unbound name is 0.  The clock
        --   repair made that the COMMON case, not the rare one - a gadget wrapping an n-trip
        --   loop used to declare a CONSTANT span (two numbers, a real comparison) and now
        --   declares `W*294200`, which at `W -> 0` compares nothing.  `vacuousSpanSites` counts
        --   exactly those, and it is printed on EVERY build for the reason `specKeysPresent` is:
        --   a green verdict must not read as "checked" when it means "compared nothing".
        let nSites := (callSitesOf f).length
        let nVac := vacuousSpanSites P env f
        let spanNote :=
          if nSites == 0 then "NO CALL SITES - the span check compared NOTHING"
          else if nVac == nSites then
            s!"spans: ALL {nSites} call sites are VACUOUS (0 <= 0) - the span check established nothing"
          else if nVac > 0 then
            s!"spans: {nSites - nVac}/{nSites} call sites really compared; {nVac} vacuous"
          else s!"spans: all {nSites} call sites really compared"
        let pointNote :=
          if f.witness.isEmpty then "⚠ states no `witness` — figures are at every variable = 0"
          else s!"point: {String.intercalate ", " (f.witness.map (fun b => s!"{b.1}={b.2}"))}"
        logInfo s!"✓ {p}\n    {renderResourceOf f}\n    span={v.span}ns  {declaredNote}\n    \
          witnesses: magic={v.witness.magicDraws} adaptive={v.witness.adaptiveOps} \
          bands={v.witness.bandDecls} loops={v.witness.loops}  \
          (⚠ a 0 here means the matching invariant checked nothing)\n    {magicNote}\n    \
          {levelNote}\n    {structNote}\n    {specNote}\n    {fitNote}\n    \
          {spanNote}\n    {pointNote}"
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecSys
