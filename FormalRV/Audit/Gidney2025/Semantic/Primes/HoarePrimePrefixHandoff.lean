import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeCoherentInput
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues
import FormalRV.Audit.Gidney2025.Semantic.Bindings.HoareSourceFields

/-!
# Data handoffs between consecutive prime-step rows

This module connects the data labels of consecutive parsed prime-step rows. The finite coherent family and
its amplitude collection remain those of `HoarePrimeCoherentInput`. `output_accumulator_eq_next_input` shows
that the output accumulator is exactly the next row's input accumulator, both modulo `trunc`;
`output_dlog_eq_next_input` does the same for the dlog register; and `all_step_data_handoffs` handles both
handoffs of every executed prime at one common evaluator depth.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoarePrimePrefixHandoff
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.QParamSpec.CtxCongr
open ResourceProof (gDefs)
open HoarePrimeCoherentInput HoarePrimeStepAdmission HoareContributionValues
open HoareDlogTables (Tables)

def inputAccumulator : SExpr := match inputBody with
  | .w w => (HoareSourceFields.accumulatorLeaf w).getD (.lit 0)
  | _ => .lit 0

def outputAccumulator : SExpr := match outputBody with
  | .w w => (HoareSourceFields.accumulatorLeaf w).getD (.lit 0)
  | _ => .lit 0

/-- These labels are extracted from the actual accumulator bands of the parsed row. -/
theorem accumulator_labels : inputAccumulator = .var "a" ∧
    outputAccumulator = .mod (.add (.var "a")
      (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]])) (.var "trunc") :=
  ⟨rfl, rfl⟩

theorem prefixAmount_value (F i y : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hf : prefixFuel v i ≤ F + 1) :
    prefixAmount F c i y = residuePrefix T i (v "P") (v "D")
      (v "w1") (v "W1") (v "W4") (v "w4") (v "modN") (v "shT") y := by
  rw [prefixAmount, prefix_at_fuel (F + 1) i y c v hv T hT hf, toN_natCast]

theorem term_values (F i : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (α : Index → ℂ) (p : Index) (name : String) :
    (termCtx (collectedCtx F c v i α) (prefixKey F c v i p)).lookupVar name =
      if name = "a" then (((p.2.2 + prefixAmount F c i p.2.1) % v "trunc" : Nat) : ℂ)
      else if name = "y" then (p.2.1 : ℂ) else if name = "z" then (p.1 : ℂ)
      else (stepValues v i name : ℂ) := by
  have hc (nm : String) : (collectedCtx F c v i α).lookupVar nm =
      (stepValues v i nm : ℂ) := step_values c v i hv nm
  simp only [termCtx, prefixKey, lookupVar_withVar, hc, eq_comm]

/-- The actual output accumulator is exactly the next row's input accumulator, both words
modulo `trunc`, including the source-derived prefix and the arbitrary coherent amplitude
assignment. -/
theorem output_accumulator_eq_next_input (F i : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hf : prefixFuel v (i + 1) ≤ F + 1) (htr : 0 < v "trunc") (α : Index → ℂ) (p : Index) :
    SExpr.evalF gDefs (F + 1)
      (termCtx (collectedCtx F c v i α) (prefixKey F c v i p)) outputAccumulator =
    SExpr.evalF gDefs (F + 1)
      (termCtx (collectedCtx F c v (i + 1) α) (prefixKey F c v (i + 1) p)) inputAccumulator := by
  let cc := termCtx (collectedCtx F c v i α) (prefixKey F c v i p)
  have hv' (name : String) : cc.lookupVar name =
      if name = "a" then (((p.2.2 + prefixAmount F c i p.2.1) % v "trunc" : Nat) : ℂ)
      else if name = "y" then (p.2.1 : ℂ) else if name = "z" then (p.1 : ℂ)
      else (stepValues v i name : ℂ) := by
    exact term_values F i c v hv α p name
  have hfi : prefixFuel v i ≤ F + 1 := by unfold prefixFuel at *; omega
  have hcontrib := accResidue_app_value i (F + 1 - prefixFuel v i + 1) cc
    (.var "i") (.var "y") (v "P") (v "mx") (v "D") (v "w1") (v "W1")
    (v "W4") (v "w4") p.2.1 T hT (v "modN") (v "shT")
    (by simp [hv', stepValues]) (by simp [hv', stepValues])
    (by simp [hv', stepValues]) (by simp [hv', stepValues])
    (by simp [hv', stepValues]) (by simp [hv', stepValues])
    (by simp [hv', stepValues]) (by simp [hv', stepValues])
    (by simp [hv', stepValues])
    (fun f ↦ valN_var _ f _ _ _ (by simp [hv', stepValues]))
    (fun f ↦ valN_var _ f _ _ _ (by simp [hv']))
  rw [show F + 1 - prefixFuel v i + 1 + 2 * i + v "W1" + v "w1" + v "w4" + 20 =
    F + 1 by unfold prefixFuel at *; omega] at hcontrib
  have ha : cc.lookupVar "a" = (((p.2.2 + prefixAmount F c i p.2.1) % v "trunc" : Nat) : ℂ) := by
    simp [hv']
  have hsum := evalF_add_nat gDefs (F + 1) cc (.var "a")
    (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]]) _ _
    (valN_var _ _ _ _ _ ha) hcontrib
  have htv : cc.lookupVar "trunc" = (v "trunc" : ℂ) := by simp [hv', stepValues]
  rw [accumulator_labels.2, accumulator_labels.1]
  change SExpr.evalF gDefs (F + 1) cc _ = _
  rw [valN_mod _ _ _ _ _ _ _ hsum (valN_var _ _ _ _ _ htv) htr, evalF_var_any]
  simp only [termCtx, lookupVar_withVar, ↓reduceIte, prefixKey]
  rw [prefixAmount_value F i p.2.1 c v hv T hT hfi,
    prefixAmount_value F (i + 1) p.2.1 c v hv T hT hf, Nat.mod_add_mod]
  simp only [residuePrefix, Finset.sum_range_succ, Nat.add_assoc]

private def dlogLeaf : Writer → Option SExpr
  | .ketE e (.strided .q (.add (.var "dlogBase") (.lit 1))
      (.add (.add (.var "dlogBase") (.mul (.lit 3) (.add (.var "D") (.lit 2)))) (.lit 1))
      (.lit 3)) => some e
  | .tensor l r => (dlogLeaf l).orElse (fun _ ↦ dlogLeaf r)
  | _ => none

def inputDlog : SExpr := match inputBody with
  | .w w => (dlogLeaf w).getD (.lit 0)
  | _ => .lit 0

def outputDlog : SExpr := match outputBody with
  | .w w => (dlogLeaf w).getD (.lit 0)
  | _ => .lit 0

theorem dlog_labels : inputDlog = .app "dlogAfter" [.var "i", .var "y"] ∧
    outputDlog = .app "dlogAfter" [.add (.var "i") (.lit 1), .var "y"] := ⟨rfl, rfl⟩

private theorem term_dlog_value (F i k : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (α : Index → ℂ) (p : Index)
    (I : SExpr) (hf : prefixFuel v k ≤ F + 1)
    (hI : ∀ f, SExpr.evalF gDefs f
      (termCtx (collectedCtx F c v i α) (prefixKey F c v i p)) I = (k : ℂ)) :
    SExpr.evalF gDefs (F + 1)
      (termCtx (collectedCtx F c v i α) (prefixKey F c v i p))
      (.app "dlogAfter" [I, .var "y"]) =
      ((HoareDlogTelescoping.weightedWindows (v "W1") (v "w1") p.2.1
        (HoareDlogValues.dPrevN T (v "P") (v "W1") (v "w1") k) % 2 ^ v "D" : Nat) : ℂ) := by
  let cc := termCtx (collectedCtx F c v i α) (prefixKey F c v i p)
  have hv' := term_values F i c v hv α p
  have hval := HoareDlogAfter.dlogAfter_app_value k
    (F + 1 - prefixFuel v k + v "w4" + 11) cc I (.var "y")
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") p.2.1 T hT
    (by simp [cc, hv', stepValues]) (by simp [cc, hv', stepValues])
    (by simp [cc, hv', stepValues]) (by simp [cc, hv', stepValues])
    (by simp [cc, hv', stepValues]) (hI _)
    (valN_var _ _ _ _ _ (by simp [cc, hv']))
  rw [show F + 1 - prefixFuel v k + v "w4" + 11 + 2 * k + v "W1" + v "w1" + 10 =
    F + 1 by unfold prefixFuel at *; omega] at hval
  exact hval

/-- The other changing data register also agrees with the next parsed input. -/
theorem output_dlog_eq_next_input (F i : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hf : prefixFuel v (i + 1) ≤ F + 1) (α : Index → ℂ) (p : Index) :
    SExpr.evalF gDefs (F + 1)
      (termCtx (collectedCtx F c v i α) (prefixKey F c v i p)) outputDlog =
    SExpr.evalF gDefs (F + 1)
      (termCtx (collectedCtx F c v (i + 1) α) (prefixKey F c v (i + 1) p)) inputDlog := by
  rw [dlog_labels.2, dlog_labels.1]
  have hleft := term_dlog_value F i (i + 1) c v hv T hT α p (.add (.var "i") (.lit 1)) hf
    (fun f ↦ evalF_add_nat _ f _ _ _ i 1
      (valN_var _ _ _ _ _ (by simp [term_values F i c v hv α p, stepValues]))
      (evalF_lit_any _ _ _ _))
  have hright := term_dlog_value F (i + 1) (i + 1) c v hv T hT α p (.var "i") hf
    (fun f ↦ valN_var _ f _ _ _
      (by simp [term_values F (i + 1) c v hv α p, stepValues]))
  exact hleft.trans hright.symm

/-- One common evaluator depth handles every executed prime's two data-register handoffs.
The depth is chosen here; no extra source-side fuel assumption is required. -/
theorem all_step_data_handoffs (G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (htr : 0 < v "trunc") (α : Index → ℂ) :
    let F := G + prefixFuel v (v "P")
    ∀ i, i < v "P" → ∀ p : Index,
      let ci := termCtx (collectedCtx F c v i α) (prefixKey F c v i p)
      let cn := termCtx (collectedCtx F c v (i + 1) α) (prefixKey F c v (i + 1) p)
      SExpr.evalF gDefs (F + 1) ci outputAccumulator =
        SExpr.evalF gDefs (F + 1) cn inputAccumulator ∧
      SExpr.evalF gDefs (F + 1) ci outputDlog =
        SExpr.evalF gDefs (F + 1) cn inputDlog := by
  dsimp only
  intro i hi p
  have hf : prefixFuel v (i + 1) ≤ G + prefixFuel v (v "P") + 1 := by
    unfold prefixFuel
    omega
  exact ⟨output_accumulator_eq_next_input _ i c v hv T hT hf htr α p,
    output_dlog_eq_next_input _ i c v hv T hT hf α p⟩

#verify_clean accumulator_labels
#verify_clean term_values
#verify_clean prefixAmount_value
#verify_clean output_accumulator_eq_next_input
#verify_clean dlog_labels
#verify_clean output_dlog_eq_next_input
#verify_clean all_step_data_handoffs
end FormalRV.Audit.Gidney2025.HoarePrimePrefixHandoff
