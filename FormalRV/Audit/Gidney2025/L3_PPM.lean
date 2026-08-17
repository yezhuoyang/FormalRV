/-
  Audit · gidney-2025 · LAYER 3 — PAULI-PRODUCT MEASUREMENT
  ============================================================================
  This layer carries the Gidney-2025 program DOWN from `Circ` to a Pauli-product
  measurement program, then through the existing verified surgery / scheduling /
  listing chain.  Everything below is on REAL shipped G25 gadgets — the objects
  `DensityParametric` defines and `ShippedGadgetSuperposition` certifies — never
  on a hand-written stand-in.

  ★ WHAT IS ACTUALLY CLOSED HERE, AND WHAT IS NOT.

  The G25 program's measured column (the `mz` / `mx` / `mx_rz` release cells, the
  phase gates `Rz` / `ctrl (Rz)`, and the classical `cif`) is OUTSIDE the domain of
  the repo's `Circ → PPM` arrow.  That is not an oversight and not an assertion
  without evidence: it is proved, constructor by constructor, in
  `FormalRV.Descent.MeasuredPPMGap`.  So this layer does NOT lower the whole
  per-prime body `gOnePrimeOn`.

  What it DOES do is take the G25 gadgets that ARE in the arrow's domain — the two
  reversible leaves `cxCascadeOn` (the copy fan-out) and `ppBuildOn` (the
  power-product table build), both certified reversible at
  `ShippedGadgetSuperposition.lean:34-36` — and carry them the whole rest of the
  way: PPM program → checked parallel schedule → lattice-surgery phases with their
  resource laws → an `ftq_vm`-checkable listing.

  ⇒ The honest one-line summary: **the reversible column of Gidney-2025 is closed
  end-to-end to a machine-checkable listing; the measured column is open, and the
  boundary between them is itself a theorem.**

  ⚠ ANTI-VACUITY IS THE POINT OF §2.  `Circ.toPPM?` returns an `Option`, and every
  consumer in the tree unwraps it with `.getD []`.  On a refused program that
  silently yields the EMPTY PPM program, which is well-formed, schedules, and emits
  a perfectly valid listing containing no computation.  Worse, a loop whose bounds
  are unbound in the ambient environment contributes the empty rotation list
  whatever its body is (`MeasuredPPMGap.rots?_forRange_vacuous_at_zero_trips`).
  So every object here is pinned by BOTH an `isSome` theorem AND a positive-length
  theorem.  An `isSome` alone would certify nothing.
-/
import FormalRV.Descent.MeasuredPPMGap
import FormalRV.System.PPMListing
import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
-- The seam/length equalities are `rfl` over a 218-statement PPM program; the default
-- recursion depth is not enough to walk it.  (This is depth, not a heartbeat budget:
-- every proof below still reduces to `Eq.refl` in the kernel.)
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.L3PPM

open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (arrsD)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dRev)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric
open FormalRV.Descent
open FormalRV.QEC.Parametric
open FormalRV.System.PPMBridge
open FormalRV.System.PPMListing

/-! ## §1. THE TWO SHIPPED G25 GADGETS THIS LAYER CARRIES.

    Both are taken verbatim from the G25 density column at the same instantiation
    `ShippedGadgetSuperposition.lean:34-36` uses for its reversibility census, so
    these are the paper's objects and not re-parameterised look-alikes. -/

/-- The G25 copy fan-out (`cxCascade`), at the shipped census instantiation. -/
def cxCascadeCirc : Circ :=
  cxCascadeOn (GExpr.lit 4) (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 8) (GExpr.lit 1)

/-- The G25 power-product table build (`ppBuild`), at the shipped census instantiation. -/
def ppBuildCirc : Circ :=
  ppBuildOn (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 8)

/-- Both really are in the REVERSIBLE sub-fragment — which is why the existing arrow
takes them, and is the same fact the superposition census records. -/
theorem cxCascadeCirc_dRev : dRev cxCascadeCirc = true := rfl

theorem ppBuildCirc_dRev : dRev ppBuildCirc = true := rfl

/-! ## §2. THE PPM PROGRAMS, WITH THEIR ANTI-VACUITY PINS.

    `a := 40` is the ancilla base, `s := 0` the outcome-slot base — the same
    convention `Descent/Parametric.lean:98` uses for the shipped LP listings. -/

/-- The PPM program of the G25 copy fan-out. -/
def cxCascadePPM : PPMProg := (Circ.toPPM? [] arrsD 0 40 0 cxCascadeCirc).getD []

/-- The PPM program of the G25 power-product table build. -/
def ppBuildPPM : PPMProg := (Circ.toPPM? [] arrsD 0 40 0 ppBuildCirc).getD []

/-- ★ PIN 1 — the lowering SUCCEEDED; the `.getD []` above is not masking a `none`. -/
theorem cxCascade_toPPM_isSome :
    (Circ.toPPM? [] arrsD 0 40 0 cxCascadeCirc).isSome = true := rfl

theorem ppBuild_toPPM_isSome :
    (Circ.toPPM? [] arrsD 0 40 0 ppBuildCirc).isSome = true := rfl

/-- ★ PIN 2 — the emitted program is NON-EMPTY, so PIN 1 is not the zero-trip vacuity of
`MeasuredPPMGap.rots?_forRange_vacuous_at_zero_trips`.  The exact sizes are kernel-checked, not
`#eval`-reported. -/
theorem cxCascadePPM_length : cxCascadePPM.length = 44 := rfl

theorem ppBuildPPM_length : ppBuildPPM.length = 218 := rfl

theorem cxCascadePPM_nonempty : 0 < cxCascadePPM.length := by
  rw [cxCascadePPM_length]; norm_num

theorem ppBuildPPM_nonempty : 0 < ppBuildPPM.length := by
  rw [ppBuildPPM_length]; norm_num

/-! ## §3. THE SEAM COUNT — how much lattice surgery each gadget demands. -/

/-- The G25 copy fan-out opens 24 surgery seams. -/
theorem cxCascadePPM_seams : progMergesP cxCascadePPM = 24 := rfl

/-- The G25 power-product table build opens 150 surgery seams. -/
theorem ppBuildPPM_seams : progMergesP ppBuildPPM = 150 := rfl

/-! ## §4. THE CHECKED PARALLEL SCHEDULE.

    `serialise` and `greedySchedule` both carry `layeringOK ppmCompat` as a FIELD
    (`PPMBridge.lean:268`), so neither can be built without its commutation proof.  τ = 14 is
    `rounds_per_logical_op` on `cainxu-lp-d20` (`SYSTEM_MODEL_ASSUMPTIONS.md` A10) — the gadget's
    constant, NOT the code distance. -/

def cxCascadeSerial : LayeredPPM := serialise 14 (by norm_num) cxCascadePPM
def cxCascadeGreedy : LayeredPPM := greedySchedule 14 (by norm_num) cxCascadePPM
def ppBuildGreedy : LayeredPPM := greedySchedule 14 (by norm_num) ppBuildPPM

/-- ★ NOTHING IS DROPPED — the schedule's layers flatten back to exactly the program. -/
theorem cxCascadeGreedy_flattens : cxCascadeGreedy.layers.flatten = cxCascadePPM :=
  greedySchedule_prog 14 (by norm_num) cxCascadePPM

theorem ppBuildGreedy_flattens : ppBuildGreedy.layers.flatten = ppBuildPPM :=
  greedySchedule_prog 14 (by norm_num) ppBuildPPM

/-- The width-2 greedy schedule compresses the copy fan-out from 44 serial layers to 27. -/
theorem cxCascadeGreedy_layers : cxCascadeGreedy.layers.length = 27 := rfl

theorem cxCascadeSerial_layers : cxCascadeSerial.layers.length = 44 := rfl

/-- ⚠ The power-product build gets NO parallel compression: 218 statements still need 150 layers,
because its merges contend for patches.  Reported because a speedup claim that only quoted the
fan-out would be selective. -/
theorem ppBuildGreedy_layers : ppBuildGreedy.layers.length = 150 := rfl

/-- ★ THE ANTI-CHEAT — a schedule cannot claim more than 2×, so the compression above is a
measurement of the program and not an artefact of a scheduler that lost statements. -/
theorem cxCascadeGreedy_cannot_beat_halving : cxCascadePPM.length ≤ 2 * 27 := by
  rw [cxCascadePPM_length]; norm_num

/-! ## §5. LATTICE SURGERY, WITH ITS RESOURCE LAWS.

    `compileFlat` consumes ANY `PPMProg`, and its four laws are parametric in the routing spec,
    the distance and the magic base — so these are ∀-theorems, not one configuration. -/

/-- Lattice-surgery phases for the G25 copy fan-out. -/
def cxCascadeSurgery (S : RoutingSpec) (d magicBase : Nat) : List LSPhase :=
  compileFlat S d magicBase cxCascadePPM

/-- Lattice-surgery phases for the G25 power-product table build. -/
def ppBuildSurgery (S : RoutingSpec) (d magicBase : Nat) : List LSPhase :=
  compileFlat S d magicBase ppBuildPPM

/-- ★ ATTRIBUTION — the surgery opens exactly the seams the PPM program names, in order.  This is
what blocks a compiler that invents or drops merges. -/
theorem cxCascadeSurgery_attribution (S : RoutingSpec) (d magicBase : Nat) :
    emittedMerges (cxCascadeSurgery S d magicBase)
      = intendedMergesProg magicBase cxCascadePPM :=
  attribution_prog S d magicBase cxCascadePPM

theorem ppBuildSurgery_attribution (S : RoutingSpec) (d magicBase : Nat) :
    emittedMerges (ppBuildSurgery S d magicBase)
      = intendedMergesProg magicBase ppBuildPPM :=
  attribution_prog S d magicBase ppBuildPPM

/-- ★★ THE ROUND LAW, ∀ distance: syndrome extraction costs `d` rounds per seam, so the copy
fan-out costs `24 · d` rounds and the table build `150 · d`. -/
theorem cxCascadeSurgery_rounds (S : RoutingSpec) (d magicBase : Nat) :
    emittedRounds (cxCascadeSurgery S d magicBase) = d * 24 := by
  rw [cxCascadeSurgery, rounds_prog, cxCascadePPM_seams]

theorem ppBuildSurgery_rounds (S : RoutingSpec) (d magicBase : Nat) :
    emittedRounds (ppBuildSurgery S d magicBase) = d * 150 := by
  rw [ppBuildSurgery, rounds_prog, ppBuildPPM_seams]

/-- ★ EVERY SEAM OPENED IS CLOSED — no patch is left merged at the end. -/
theorem cxCascadeSurgery_balanced (S : RoutingSpec) (d magicBase : Nat) :
    emittedMergeCount (cxCascadeSurgery S d magicBase)
      = emittedSplitCount (cxCascadeSurgery S d magicBase) :=
  balanced_prog S d magicBase cxCascadePPM

theorem ppBuildSurgery_balanced (S : RoutingSpec) (d magicBase : Nat) :
    emittedMergeCount (ppBuildSurgery S d magicBase)
      = emittedSplitCount (ppBuildSurgery S d magicBase) :=
  balanced_prog S d magicBase ppBuildPPM

/-! ## §6. THE `ftq_vm`-CHECKABLE LISTING.

    `listing` prints the provenance header the VM's `check_provenance` compares for equality,
    then the scheduled program.  `d := 20` is `cainxu-lp-d20`'s distance. -/

/-- The emitted `.sysprog` text for the G25 copy fan-out, width-2 greedy schedule. -/
def cxCascadeListing : String := listing 20 cxCascadeGreedy

/-- The emitted `.sysprog` text for the G25 power-product table build. -/
def ppBuildListing : String := listing 20 ppBuildGreedy

/-! ## §7. ★★★★★ THE LAYER-3 DESCENT CERTIFICATE.

    One record, every field a real `Prop` about the SAME object.  There is no `True` field: a
    `True` conjunct is a vacuity, and this bundle exists precisely so that the claim "G25 descends
    to PPM" cannot be made without exhibiting all of it at once. -/

/-- **A COMPLETE LAYER-3 DESCENT** of one `Circ` gadget: it is reversible, the arrow accepts it,
the emitted program is non-empty, the schedule loses nothing, and the surgery's seam and round
counts are pinned ∀ routing spec and ∀ distance. -/
structure PPMDescent (c : Circ) (prog : PPMProg) (seams layers : Nat) : Prop where
  /-- The source gadget is in the reversible sub-fragment. -/
  reversible : dRev c = true
  /-- The existing arrow ACCEPTS it — no `.getD []` is masking a refusal. -/
  lowered : (Circ.toPPM? [] arrsD 0 40 0 c).isSome = true
  /-- …and `prog` really is what it produced. -/
  isThePPM : prog = (Circ.toPPM? [] arrsD 0 40 0 c).getD []
  /-- ⚠ ANTI-VACUITY: the program is non-empty, so `lowered` is not a zero-trip `some []`. -/
  nonempty : 0 < prog.length
  /-- The checked width-2 schedule flattens back to the program — nothing dropped or invented. -/
  scheduleFaithful : (greedySchedule 14 (by norm_num) prog).layers.flatten = prog
  /-- …and takes exactly `layers` layers. -/
  layerCount : (greedySchedule 14 (by norm_num) prog).layers.length = layers
  /-- The surgery seam count. -/
  seamCount : progMergesP prog = seams
  /-- ∀ routing spec, ∀ distance: syndrome-extraction rounds = distance × seams. -/
  roundLaw : ∀ (S : RoutingSpec) (d magicBase : Nat),
    emittedRounds (compileFlat S d magicBase prog) = d * seams
  /-- ∀ routing spec, ∀ distance: every seam opened is closed. -/
  balanced : ∀ (S : RoutingSpec) (d magicBase : Nat),
    emittedMergeCount (compileFlat S d magicBase prog)
      = emittedSplitCount (compileFlat S d magicBase prog)

/-- ★★★★★ **THE G25 COPY FAN-OUT DESCENDS TO LATTICE SURGERY, COMPLETELY.** -/
theorem cxCascade_descends : PPMDescent cxCascadeCirc cxCascadePPM 24 27 where
  reversible := cxCascadeCirc_dRev
  lowered := cxCascade_toPPM_isSome
  isThePPM := rfl
  nonempty := cxCascadePPM_nonempty
  scheduleFaithful := cxCascadeGreedy_flattens
  layerCount := cxCascadeGreedy_layers
  seamCount := cxCascadePPM_seams
  roundLaw := fun S d mb => cxCascadeSurgery_rounds S d mb
  balanced := fun S d mb => cxCascadeSurgery_balanced S d mb

/-- ★★★★★ **THE G25 POWER-PRODUCT TABLE BUILD DESCENDS TO LATTICE SURGERY, COMPLETELY.** -/
theorem ppBuild_descends : PPMDescent ppBuildCirc ppBuildPPM 150 150 where
  reversible := ppBuildCirc_dRev
  lowered := ppBuild_toPPM_isSome
  isThePPM := rfl
  nonempty := ppBuildPPM_nonempty
  scheduleFaithful := ppBuildGreedy_flattens
  layerCount := ppBuildGreedy_layers
  seamCount := ppBuildPPM_seams
  roundLaw := fun S d mb => ppBuildSurgery_rounds S d mb
  balanced := fun S d mb => ppBuildSurgery_balanced S d mb

/-! ## §8. ⬜ THE GAPS THIS LAYER DOES NOT CLOSE — stated, not hidden.

    Each item is a live limitation of the chain above.  None is repaired here.

    **G1 — the measured column is not lowered.**  `gOnePrimeOn`, the object
    `gidney25_succeeds` actually certifies, contains release cells and phase gates that
    `Circ.rots?` refuses.  Proved: `MeasuredPPMGap.rots?_none_of_isMz` / `_isMx` / `_isMxRz`,
    `rots?_refuses_Rz` / `_ctrl_Rz` / `_cif`.  ⇒ §7's certificates cover two reversible LEAVES of
    the G25 tree, not the per-prime body.

    **G2 — no Born / success-probability claim.**  `CircBornRail.outcomeProb` has no consumer in
    the repo, reads a single wire (the G25 success event is a two-register `(j,k)` event), and
    `c_eval`'s measurement is non-selective.  Nothing here claims a success probability, and
    Ekerå-2023 Thm 1 remains an assumption of the capstone, not of this layer.

    **G3 — the semantic tie is not carried to PPM here.**  `Circ.toPPM?` has a per-branch
    denotational theorem (`toPPM?_denote`) upstream, but this file states resource and structural
    facts only.  A `dSem`-level agreement for these two gadgets is not proved here.

    **G4 — the VM has no Pauli axis (A7a).**  `SysOpKind.measure` carries a `basis : Nat` that
    `System/Compile.lean:403,408` sets to the literal `0`, and `measure_occ_depends_only_on_qubits`
    (`PPMBridge.lean:292`) proves occupancy is a function of the wire list alone.  ⇒ a sound and an
    unsound PPM layer emit byte-identical listing text.  The obligation is discharged Lean-side by
    `LayeredPPM.hlayer`, and the VM does not re-check it.

    **G5 — the compiler emits no decode (A7b).**  Syndrome EXTRACTION is counted (§5's round law,
    and `d²−1` checks ∀d upstream), but no `decode_syndrome` operation is emitted, and the FTQ-VM's
    decode-obligation model is live-only by design.

    **G6 — `LaSCorrectFull` is not attempted.**  §5 uses the `compileFlat` resource column.  The
    certified-diagram entry (`foldPPMProg_LaSCorrectFull`) takes `chainOK` and `portsOK` as
    hypotheses and discharges neither; every `chainOK` instance in the tree is width ≤ 5 and chain
    ≤ 3, far below these programs.

    **G7 — known losses inside `compileStmtP`.**  `productAxis` drops the tail of a mixed product;
    the `.measureSel2` arm binds only two of its four selector branches; `.correct`/`.correctQ`
    discard their else-branch.  Neither gadget here emits those constructors — §2's programs are
    `measure`/`frame`-only — but the losses are real for any extension. -/

#verify_clean cxCascadeCirc_dRev
#verify_clean ppBuildCirc_dRev
#verify_clean cxCascade_toPPM_isSome
#verify_clean ppBuild_toPPM_isSome
#verify_clean cxCascadePPM_length
#verify_clean ppBuildPPM_length
#verify_clean cxCascadePPM_nonempty
#verify_clean ppBuildPPM_nonempty
#verify_clean cxCascadePPM_seams
#verify_clean ppBuildPPM_seams
#verify_clean cxCascadeGreedy_flattens
#verify_clean ppBuildGreedy_flattens
#verify_clean cxCascadeGreedy_layers
#verify_clean cxCascadeSerial_layers
#verify_clean ppBuildGreedy_layers
#verify_clean cxCascadeGreedy_cannot_beat_halving
#verify_clean cxCascadeSurgery_attribution
#verify_clean ppBuildSurgery_attribution
#verify_clean cxCascadeSurgery_rounds
#verify_clean ppBuildSurgery_rounds
#verify_clean cxCascadeSurgery_balanced
#verify_clean ppBuildSurgery_balanced
#verify_clean cxCascade_descends
#verify_clean ppBuild_descends

end FormalRV.Audit.Gidney2025.L3PPM
