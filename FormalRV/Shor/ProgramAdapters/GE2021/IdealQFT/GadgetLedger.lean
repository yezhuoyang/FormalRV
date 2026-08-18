/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **ONE SPEC PER GADGET — the honest count, computed rather than asserted.**

  ## ⚠ Why this module exists

  An earlier statement of the roadmap said **two** obligations remained (`FrameReduces`,
  `CoreMatchesReference`).  That number was true of `Chain.roadmap_closes_to_factoring` and
  MEANINGLESS as a measure of work: those two `Prop`s are enormous — `FrameReduces` is essentially
  "the program computes what it should".  Closing a roadmap by making the residue huge is a shell
  game, and the owner was right to reject it.

  The real unit of work is a GADGET.  This module computes how many there are.

  ## The count

  `ge2021IdealQFTFullShor` calls 5 gadgets at top level; the transitive closure of the call graph in
  `idealEnv` reaches **33**.  Splitting them by whether their own body contains `H` / `measure` /
  `cif` — i.e. whether a `PhaseCert` can hold them at all:

  * **20 UNITARY** — basis-preserving, certificate-shaped;
  * **13 CHANNEL** — density-rail.

  ⚠★★★★★ **CORRECTED FROM 27/6.**  The first split used a SHALLOW test with no `.call` arm, so a
  gadget whose body is entirely calls was reported certificate-shaped without any callee being
  inspected.  Seven were mis-labelled — `cosetPrepFromZero`, `gModExpIdealLoaded`, `gIdealIQFT`,
  `gMultiplicationRwLoaded`, `gMultiplyAddRwLoaded`, `gLaRwAtLoaded`, `gLaRunwayAt` — all of which
  reach `H` or `measure` through their callees.

  ⚠ The error was detectable from inside this repo: `Chain.lean:40-42` ALREADY recorded that
  `cosetPrepFromZero` opens with `hadamards` and is not a permutation.  Two of my own modules
  disagreed, and the ledger was the wrong one.  A classification is only as good as the predicate
  computing it.

  ⇒ **33 gadget specs**, not two.  The two `Chain` obligations are the JOIN, and they are only
  dischargeable once the gadgets beneath them are.

  ⚠ `gIdealIQFTRead` is CHANNEL because of its per-bit closing `H`, consistent with
  `CertInstances.ladder_channel_measFree` (its channel is measurement-free but not `H`-free) and
  with `Chain`'s frame/core split.  The classification is not a new judgement; it is the same
  criterion applied uniformly.

  ⚠ The four measured gadgets — `unaryQROMSegCoh`, `ge2021Unlookup`, `powerProductRelease`,
  `gExpAllMeasure` — are GE2021's measured √-unlookup and QROM release.  They are the reason
  `ModExpStageSpec` was unsatisfiable as first written.
-/
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. THE CALL GRAPH, as computable data -/

/-- The gadget names a circuit calls directly. -/
def callsOf : Circ → List String
  | .call n _ _ => [n]
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => callsOf b
  | .ite _ a b | .seq a b => callsOf a ++ callsOf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => callsOf b
  | .forRangeDown _ _ b => callsOf b
  | _ => []

/-- ⚠ **SHALLOW** test: does a body contain `H`, `measure` or `cif` DIRECTLY?

⚠★★★★★ **THIS IS NOT A CLASSIFICATION AND MUST NOT BE USED AS ONE.**  It has no `.call` arm, so a
gadget whose body is entirely calls answers `false` without a single callee being inspected.  An
earlier version of this module used it to split the 33 and got **27/6**; the true split is
**20/13**.  Seven gadgets were called certificate-shaped when they reach `H` or `measure` through
their callees — among them `cosetPrepFromZero`, which `Chain.lean:40-42` ALREADY recorded as not a
permutation.  Two of my own modules disagreed with each other.

Kept only because `isChannelDeep` is defined in terms of it. -/
def isChannelBody : Circ → Bool
  | .H _ => true
  | .measure _ _ => true
  | .cif _ _ => true
  | .ctrl _ b | .embed _ b | .inv b => isChannelBody b
  | .ite _ a b | .seq a b => isChannelBody a || isChannelBody b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => isChannelBody b
  | .forRangeDown _ _ b => isChannelBody b
  | _ => false

/-- ★ **THE REAL TEST** — transitive: looks THROUGH `.call` into the environment.

Fuel-bounded because the call graph is not structurally decreasing; exhausting fuel reports
`true` (channel), which is the conservative direction — it can never mis-label a channel as
certificate-shaped. -/
def isChannelDeep (genv : GadgetEnv) : Nat → Circ → Bool
  | 0, _ => true
  | _+1, .H _ => true
  | _+1, .measure _ _ => true
  | _+1, .cif _ _ => true
  | fuel+1, .call n _ _ =>
      match genv.find n with | some d => isChannelDeep genv fuel d.body | none => true
  | fuel+1, .ctrl _ b => isChannelDeep genv (fuel+1) b
  | fuel+1, .embed _ b => isChannelDeep genv (fuel+1) b
  | fuel+1, .inv b => isChannelDeep genv (fuel+1) b
  | fuel+1, .ite _ a b => isChannelDeep genv (fuel+1) a || isChannelDeep genv (fuel+1) b
  | fuel+1, .seq a b => isChannelDeep genv (fuel+1) a || isChannelDeep genv (fuel+1) b
  | fuel+1, .forRange _ _ _ b => isChannelDeep genv (fuel+1) b
  | fuel+1, .forRangeH _ _ _ b => isChannelDeep genv (fuel+1) b
  | fuel+1, .forRangeDown _ _ b => isChannelDeep genv (fuel+1) b
  | _+1, _ => false

/-! ## §2. ★ THE LEDGER — every gadget the program reaches

Computed from the call graph (see the module header), then written down so the list itself is
checkable and citable.  Order is discovery order from the top-level call. -/

/-- The 27 gadgets a `PhaseCert` CAN hold: basis-preserving, no `H`, no measurement. -/
def unitaryGadgets : List String :=
  ["mulInPlaceConst", "addConstInto", "mulAccConst", "accYSwapG", "cPrepConst", "relocAdder",
   "ctrlAddConst", "cxCascade", "relocMajChain", "relocUmaChainRev", "cPrepMasked",
   "cuccaroMAJ", "cuccaroUMA", "copyWindowTo", "gRunwayAdd", "cuccaroAdder", "powerProduct",
   "maskedPhaseFlips", "cuccaroMajChain", "cuccaroUmaChainRev"]

/-- The 6 gadgets that are CHANNELS: they contain `H`, `measure` or `cif`, so no `PhaseCert` can
hold them and their specs live on the density rail. -/
def channelGadgets : List String :=
  ["hadamards", "gExpAllMeasure", "gIdealIQFTRead", "unaryQROMSegCoh", "ge2021Unlookup",
   "powerProductRelease",
   -- ★ the seven the SHALLOW test mis-labelled: each reaches H / measure through its callees
   "cosetPrepFromZero", "gModExpIdealLoaded", "gIdealIQFT", "gMultiplicationRwLoaded",
   "gMultiplyAddRwLoaded", "gLaRwAtLoaded", "gLaRunwayAt"]

/-- Every gadget the ideal-QFT program reaches. -/
def reachableGadgets : List String := unitaryGadgets ++ channelGadgets

/-! ## §3. THE COUNT, CHECKED -/

theorem unitary_count : unitaryGadgets.length = 20 := rfl

theorem channel_count : channelGadgets.length = 13 := rfl

/-- ★★★★★ **33 GADGETS.**  This is the number of specifications the program needs — one each. -/
theorem reachable_count : reachableGadgets.length = 33 := rfl

/-- ⚠ The two classes are DISJOINT — no gadget is counted twice. -/
theorem classes_disjoint :
    unitaryGadgets.all (fun n => !channelGadgets.contains n) = true := rfl

-- ★ The classification, checked: every gadget listed as a channel really does reach an `H`,
-- a `measure` or a `cif` — TRANSITIVELY, through its callees.
-- ⚠ `#guard`, NOT a theorem.  `isChannelDeep` recurses on FUEL through a 129-gadget environment;
-- the kernel cannot reduce that at `rfl` speed, so this is checked by the compiled evaluator.
-- `#guard` creates no declaration and is invisible to `#verify_clean` — it is a regression test,
-- and the classification it checks is EVIDENCE, not proof.  Stated so nobody quotes it as one.
#guard channelGadgets.all (fun n =>
  ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find n).map
    (fun d => isChannelDeep FormalRV.Shor.Program.GE2021IdealQFT.idealEnv 40 d.body))
    == some true)

-- ★ ...and every gadget listed as unitary really does NOT.
#guard unitaryGadgets.all (fun n =>
  ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find n).map
    (fun d => isChannelDeep FormalRV.Shor.Program.GE2021IdealQFT.idealEnv 40 d.body))
    == some false)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger.unitary_count
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger.channel_count
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger.reachable_count
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger.classes_disjoint


/-! ## §4. ⚠ WHAT IS AND IS NOT CLAIMED

This module counts and classifies.  It does NOT specify any gadget's behaviour, and it discharges
nothing.  Its purpose is to make the remaining work COUNTABLE and to prevent the roadmap from being
"closed" again by hiding the content in two oversized obligations.

Status of the 33, as of writing:

| gadget | spec | status |
|---|---|---|
| `gIdealIQFTRead` (ladder step) | `Spec.stepAngle` | ✅ step proved correct (`CertInstances.cRz_step_matches_spec`) |
| `gRunwayAdd` (carry-runway adder) | `Chain.AdderStageSpec` | ◑ satisfiable; action already proved by `Runway/Functional.gRunwayAdd_represents` |
| `cosetPrepFromZero` | `Chain.CosetPrepProducesState` | ⬜ |
| the other 30 | — | ⬜ **NOT YET SPECIFIED** |

⇒ 3 of 33 have a spec; 1 of 33 has a discharged one.  That is the honest state. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger
