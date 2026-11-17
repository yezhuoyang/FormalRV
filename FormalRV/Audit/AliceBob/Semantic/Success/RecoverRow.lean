import FormalRV.Audit.AliceBob.Semantic.Success.TopClauses
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopRecoverRow

/-!
# `alicebob` judged by single-shot recovery: the outcome column as a bound on the mass

`abtrowRec A r₀ b` is the parsed row of `alicebob` with its `outcomes` column replaced by the
Ekerå–Håstad recoverable test `recPred A r₀` on the same two record words, as Gidney2025's `trowRec`
is for its row (`Composition/Success/TopRecoverRow`). The two rows have the same `outcomes` column
(`abtrowRec_outcomes`).

`ab_rec_top_outcomes_iff_of`: at Gidney2025's top command `topCmd u CA` around any approximate
modexp `CA` with the start invariant `StartInv T u CA`, from `|0⟩`, the recoverable outcome column
holds exactly when `bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u`. It follows
`TopRecoverRow.rec_top_outcomes_iff_of`; of the `requires` of `alicebob` it reads the layout
`TopNum u` and `2 ≤ mx - my` (clause 32). The bound on that mass is `Recover.ab_progMassOn_recEv_ge`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.Success

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-- **`alicebob` judged by single-shot recovery**: the parsed row with its `outcomes` column
`Pr[ recoverable ] ≥ b`. -/
def abtrowRec (A r₀ : Nat) (b : SExpr) : SpecBlock :=
  { abtrow with outcomes := .prPred (recPred A r₀) .ge b }

/-- the recoverable row of `alicebob` has the `outcomes` column of Gidney2025's -/
theorem abtrowRec_outcomes (A r₀ : Nat) (b : SExpr) :
    (abtrowRec A r₀ b).outcomes = (trowRec A r₀ b).outcomes := rfl

/-- The recoverable outcome column at `topCmd` of any approximate modexp with the start invariant,
from `|0⟩`, is the bound `b ≤ progMassOn (recoverable)`, under the `requires` of `alicebob`. -/
theorem ab_rec_top_outcomes_iff_of (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (CA : BaseCom (u "dim")) (I2 : StartInv T u CA)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (A r₀ : Nat) (b : SExpr) (bv : ℝ) (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) :
    specOutcomes (abtrowRec A r₀ b) gDefs (topFuel F u) c (u "dim")
        (c_eval (topCmd u CA) (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))) ↔
      bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u := by
  have N := ab_top_num _ c u hu hr
  obtain ⟨F3, hF3⟩ : ∃ F3, topFuel F u = F3 + 3 :=
    ⟨topFuel F u - 3, by have := topFuel_three F u; omega⟩
  rw [hF3] at hbv
  show specOutcomes (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim") _ ↔ _
  rw [top_output u N, hF3, progMassOn_eq_sum]
  exact rec_top_outcome_iff_of c T u hu N _ _ _ _ _ 0 (cM c u)
    (cM_values c u hu) (mz_block 0 c u hu) 0 (cP c u) (cP_vals c u hu)
    (GradientPrepFramed.block 0 (u "dim") (u "gradBase") (u "gradBits") (cP c u) (cP_vals c u hu))
    0 (cQ1 c u) (cQ1_row c u hu hrb) (q1_row 0 c u hu hrb)
    0 (cQ2 c u) (cQ2_row c u hu hrb) (q2_row 0 c u hu hrb) I2 F3 hrb
    (ab_analytic_top _ c u hu hr).1 A r₀ b bv hbv

#verify_clean abtrowRec_outcomes
#verify_clean ab_rec_top_outcomes_iff_of

end FormalRV.Audit.AliceBob.Semantic.Success
