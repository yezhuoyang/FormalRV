import FormalRV.QParamSpec.Hoare.Physical
import FormalRV.QParamSpec.OutcomesBornBound

/-!
# Born consequences of physical program states

The existing event semantics sums computational-basis projector reads. Positivity of a
program output discharges the nonnegativity premise of its finite good-event rule. The
arithmetic lower bound on the accepted mass remains a separate mathematical obligation.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open Matrix
open scoped ComplexOrder

/-- A distinct-wire computational-basis read has nonnegative Born weight. -/
theorem bandReadsProb_nonneg {dim : Nat} {ρ : DensityMat dim}
    (hρ : ρ.PosSemidef) (ws : List Nat) (hws : ws.Nodup) (v : Nat) :
    0 ≤ (bandReadsProb dim ws v ρ).re := by
  have hp := (hρ.mul_mul_conjTranspose_same
    (padBand dim ws (fun j => BaseUCom.bool_to_matrix (Nat.testBit v j)))).trace_nonneg
  rw [padBand_trace_sandwich dim ws hws _
    (fun _ => BaseUCom.bool_to_matrix_conjTranspose _)
    (fun _ => bool_to_matrix_idem _) ρ] at hp
  exact (Complex.nonneg_iff.mp hp).1

/-- Event reads use a contiguous, hence distinct, record band. -/
theorem eventReads_nonneg {dim : Nat} {ρ : DensityMat dim} (hρ : ρ.PosSemidef)
    (de : DefEnv) (F : Nat) (c : Ctx) (pr : SProp') (v : Nat) :
    0 ≤ eventReads de F c dim pr ρ v := by
  apply bandReadsProb_nonneg hρ
  exact List.nodup_range.map (fun a b h => Nat.add_left_cancel h)

/-- A parsed prepared input is positive; the existing command semantics preserves it. -/
theorem rowOutputState_posSemidef {dim : Nat} (de : DefEnv) (F : Nat) (c : Ctx)
    (C : BaseCom dim) (pre : Assertion) : (rowOutputState de F c C pre).PosSemidef :=
  c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)

theorem rowOutput_eventReads_nonneg {dim : Nat} (de : DefEnv) (F : Nat) (c : Ctx)
    (C : BaseCom dim) (pre : Assertion) (pr : SProp') (v : Nat) :
    0 ≤ eventReads de F c dim pr (rowOutputState de F c C pre) v :=
  eventReads_nonneg (rowOutputState_posSemidef de F c C pre) de F c pr v

/-- A physical output needs only the accepted-event mass bound, not a positivity oracle. -/
theorem outcomes_of_goodMass {dim : Nat} (b : SpecBlock) (de : DefEnv) (F : Nat)
    (c : Ctx) (pr : SProp') (bound : SExpr) (ρ : DensityMat dim) (S : Finset Nat)
    (hρ : ρ.PosSemidef) (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hSsub : S ⊆ Finset.range (2 ^ eventWidth de F c pr))
    (hgood : ∀ e ∈ S, SProp'.holds de F { c with regs := fun k => Nat.testBit e k } pr)
    (hmass : (SExpr.evalF de F c bound).re ≤ ∑ e ∈ S, eventReads de F c dim pr ρ e) :
    specOutcomes b de F c dim ρ :=
  specOutcomes_prPred_of_goodMass b de F c dim pr bound ρ S hout hSsub hgood
    (fun v _ => eventReads_nonneg hρ de F c pr v) hmass

/-- The prepared-row rule derives read positivity from the actual lowered command. -/
theorem preparedOutcomes_of_goodMass {dim : Nat} (b : SpecBlock) (de : DefEnv) (F : Nat)
    (c : Ctx) (C : BaseCom dim) (pre : Assertion) (pr : SProp') (bound : SExpr)
    (S : Finset Nat) (hbind : b.binders = []) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hSsub : S ⊆ Finset.range (2 ^ eventWidth de F c pr))
    (hgood : ∀ e ∈ S, SProp'.holds de F { c with regs := fun k => Nat.testBit e k } pr)
    (hmass : (SExpr.evalF de F c bound).re
      ≤ ∑ e ∈ S, eventReads de F c dim pr (rowOutputState de F c C pre) e) :
    specOutcomesOf b de F c dim C :=
  specOutcomesOf_nil_of_goodMass b de F c dim C pre pr bound S hbind hass hout hSsub
    hgood (fun v _ => rowOutput_eventReads_nonneg de F c C pre pr v) hmass

end FormalRV.QParamSpec.Hoare
