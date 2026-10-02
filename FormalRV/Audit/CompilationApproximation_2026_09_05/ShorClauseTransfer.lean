import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpecPPM.SpecErrorEmission
import FormalRV.QParamSpecPPM.ProbabilityBudgetExpression
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpecPPM.InputZeroClean

/-! The saved `Shor.qppm` program spec, related to the parsed `Shor.prog` source spec.

Both sides are parses of files on disk. What is proved here is the `preserved-clauses` column of
the Shor target: every semantic clause of the target block is the source's clause, and the only
difference is the approximation annotation the compiler emits for its rotation synthesis.

⚠ This is a statement about the two spec texts. It is not an execution claim: neither the quantum
row nor the outcome row of the compiled program is established here, and no compiler-correctness
theorem is used. It is the first of the target's eight written obligations, not all eight.

⚠ Until 2026-09-12 this could not even be stated. The artifact's `ensures` spans two physical
lines and its `within ||.|| <= …` annotation had been appended to the first of them, so the
reader cut the assertion in half and tried to parse `… ⊗ |0⟩_q[…] }}` as the error expression.
The annotation now follows the closing `}}`.

⚠ The cause is a STALE ARTIFACT, not a live emitter bug. Measured: `SpecErrorSurface.annotate`
on a two-physical-line `ensures` emits one joined line with the budget after the closing braces,
the emitter script's `annotateQuantum` joins as well, and the OCaml `replace_logical_clause`
joins too. The saved file predates that. The `program` block of `CainXu2026.qppm` and
`Gidney2025.qppm` still carries the same staleness and is still unreadable. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorClauseTransfer

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec

-- the source program block of the vanilla Shor program, as parsed
qparmspec_def source from "FormalRV/Examples/Shor/Shor.prog" for "shor"
qparmspec_defs source_defs from "FormalRV/Examples/Shor/Shor.prog"

-- the saved compiled program block, with its own definitions and printed outcome budget
qppm_compilation_def target from "FormalRV/Examples/Shor/Shor.qppm" for "program"

/-- One controlled-phase rotation's synthesis allowance, indexed by its rung separation. -/
def rotationError : SExpr :=
  .idx "synthEps" (.add (.sub (.var "rv_i") (.var "rv_s")) (.lit 2))

/-- The program's printed synthesis budget: three rotations per inverse-QFT rung pair. -/
def synthesisBudget : SExpr :=
  .sum "rv_i" (.var "m") (.sum "rv_s" (.var "rv_i")
    (.add rotationError (.add rotationError rotationError)))

/-! ## Each clause, pinned against the two parses -/

theorem binders_preserved : source.binders = target.binders := rfl

theorem requires_preserved : source.requires = target.requires := rfl

theorem assumes_preserved : source.assumes = target.assumes := rfl

theorem postcondition_ket_preserved :
    source.ensures.map Assertion.ket = target.ensures.map Assertion.ket := rfl

theorem outcomes_preserved : source.outcomes = target.outcomes := rfl

/-- The source states an exact postcondition: it carries no approximation annotation. -/
theorem source_is_exact : source.ensures.bind Assertion.err = none := rfl

/-- The target's approximation annotation is exactly the printed synthesis budget. -/
theorem target_budget : target.ensures.bind Assertion.err = some synthesisBudget := rfl

/-- The target's outcome column carries the conservative probability budget derived from that
same synthesis expression, so the two annotations cannot drift apart. -/
theorem target_probability_budget :
    target_outcomeError = some (ProbabilityBudgetExpression.conservative synthesisBudget) := rfl

/-! ## The `preserved-clauses` column -/

/-- Every semantic clause of the saved Shor target is the source's clause. -/
theorem clauses_preserved : ApproximateSpec.SameClauses source target := by
  constructor <;> rfl

/-- ★ The saved target's postcondition **is** the ordinary error emitter applied to the source's
postcondition, carrying the compiler's synthesis budget and changing nothing else. Because the
source is exact, the continuity factor is never consumed, so this holds for *every* continuity
expression: the target's allowance cannot have been obtained by inflating a source allowance. -/
theorem target_ensures_is_emitted (continuity : SExpr) :
    target.ensures =
      source.ensures.map (SpecErrorEmission.assertion (some synthesisBudget) continuity) := rfl

/-- ⚠ The two blocks are not equal and must not be asserted to be: `SpecParse` keeps no operation
resource column on the target side, and the units are named differently. Only the semantic
clauses transport. -/
theorem blocks_are_not_equal : target.resource = [] ∧ source.unit ≠ target.unit := by
  refine ⟨rfl, ?_⟩
  decide

/-! ## The idle region, and the `clean-resources` column

Shor's precondition does not leave its fresh-resource region unmentioned; it spells it out as
`|0⟩_q[m+bits, dim)`. Cleanliness therefore has to come from a wire being *named at zero*, which
is what `InputZeroClean` supplies. -/

/-- The band the precondition pins to zero: everything above the two data registers. -/
def idleBand : Band := .range Space.q (.add (.var "m") (.var "bits")) (.var "dim")

/-- The parsed precondition, as a writer whose last factor is that zero band. -/
def inputWriter : Writer :=
  .tensor
    (.tensor (.ketConst false (.range Space.q (.lit 0) (.var "m")))
      (.ketE (.app "rev" [.var "bits", .lit 1])
        (.range Space.q (.var "m") (.add (.var "m") (.var "bits")))))
    (.ketConst false idleBand)

theorem assumes_pin : source.assumes = some { ket := .w inputWriter } := rfl

/-- ★ Every fresh-resource wire the precondition pins to zero is clean. This discharges the
spatial half of `clean-resources` for the whole Shor program, from plain inequalities rather
than by computing a wire list. -/
theorem idle_wires_clean (F dim : Nat) (c : Ctx) (W : List Nat)
    (hbound : ∀ w ∈ W, w < dim)
    (hlo : ∀ w ∈ W, toN (SExpr.evalF source_defs F c (.add (.var "m") (.var "bits"))) ≤ w)
    (hhi : ∀ w ∈ W, w < toN (SExpr.evalF source_defs F c (.var "dim"))) :
    Junk.CleanOn dim W
      (ApproximateSpec.inputDensity source_defs F c dim { ket := .w inputWriter }) :=
  InputZeroClean.clean_of_trailing_zero_band source_defs F c dim _ _ idleBand rfl rfl W hbound
    (fun w hw ↦ InputZeroClean.mem_range_band source_defs F c _ _ w (hlo w hw) (hhi w hw))

#verify_clean assumes_pin
#verify_clean idle_wires_clean
#verify_clean binders_preserved
#verify_clean requires_preserved
#verify_clean assumes_preserved
#verify_clean postcondition_ket_preserved
#verify_clean outcomes_preserved
#verify_clean source_is_exact
#verify_clean target_budget
#verify_clean target_probability_budget
#verify_clean clauses_preserved
#verify_clean target_ensures_is_emitted
#verify_clean blocks_are_not_equal

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorClauseTransfer
