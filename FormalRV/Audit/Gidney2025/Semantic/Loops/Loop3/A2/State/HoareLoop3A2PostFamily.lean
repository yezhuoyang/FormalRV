import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Family

/-!
# Conditional output envelope of the parsed A2 third-step candidate

This module defines the exact conditional output envelope of the parsed third-step candidate: the output
writer `output`, the sign `phase`, the half weight `scale` and the amplitude family `family`, combined in
`target`. `source_shape` pins the row's `ensures` to `target` by `rfl`, and `family_vector`, `target_vector`
and `prepared_output` give their vectors and prepared state. Both nested source scalars and the square-root
half weight remain explicit.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2PostFamily

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open HoareLoop3A2Family (row indices context ampIdx)

def output : Writer := match row.ensures with
  | some s => match s.ket with
    | .smul _ (.sum _ _ (.sum _ _ (.sum _ _ (.sum _ _ (.sum _ _
        (.smul _ (.smul _ (.w w)))))))) => w
    | _ => .ketConst false (.range .q (.lit 0) (.lit 1))
  | none => .ketConst false (.range .q (.lit 0) (.lit 1))

def phase : SExpr := .pow (.neg (.lit 1))
  (.mul (.var "m") (.app "bit" [HoareLoop3StepValue.sumExpr, .var "ell"]))

def scale : SExpr := .sqrt (.div (.lit 1) (.lit 2))

def family (coef phase : SExpr) (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "addr" (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))
      (.sum "x" (.pow (.lit 2) (.var "w3"))
        (.sum "y" (.pow (.lit 2) (.var "w3"))
          (.sum "b" (.pow (.lit 2) (.add (.var "ell") (.lit 1)))
            (.smul coef (.smul phase (.w w)))))))

def target : Ket := .smul scale (family (.amp "α" ampIdx) phase output)

theorem source_shape : row.ensures = some { ket := target } := rfl

theorem output_basis : isBasisWriter output = true := rfl

theorem family_vector (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef phase : SExpr)
    (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec defs F c (v "dim") (family coef phase w) =
      ∑ p ∈ indices v, (SExpr.evalF defs F (context c p) coef *
        SExpr.evalF defs F (context c p) phase) •
        f_to_vec (v "dim") (basisOf defs F (context c p) w (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hw0 : (c.withVar "z" (z : ℂ)).lookupVar "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w3"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (2 * v "w3") (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw0)))]
  apply Finset.sum_congr rfl
  intro ad _
  have hw1 : ((c.withVar "z" (z : ℂ)).withVar "addr" (ad : ℂ)).lookupVar "w3" =
      (v "w3" : ℂ) := by simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w3"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw1))]
  apply Finset.sum_congr rfl
  intro x _
  have hw2 : Ctx.lookupVar
      (((c.withVar "z" (z : ℂ)).withVar "addr" (ad : ℂ)).withVar "x" (x : ℂ))
      "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w3"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw2))]
  apply Finset.sum_congr rfl
  intro y _
  have he : Ctx.lookupVar (Ctx.withVar
      (((c.withVar "z" (z : ℂ)).withVar "addr" (ad : ℂ)).withVar "x" (x : ℂ))
      "y" (y : ℂ)) "ell" = (v "ell" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "ell"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ he) (evalF_lit_any _ _ _ _)))]
  apply Finset.sum_congr rfl
  intro b _
  rw [toVec_smul, toVec_smul, toVec_of_isBasis _ _ _ _ _ hw, smul_smul]
  rfl


theorem target_vector (defs : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) :
    Ket.toVec defs F c dim target = (Real.sqrt (1 / 2) : ℂ) •
      Ket.toVec defs F c dim (family (.amp "α" ampIdx) phase output) := by
  rw [target, toVec_smul]
  congr 1
  simp [scale, SExpr.evalF]

theorem prepared_output (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    PreparedState defs F c (v "dim") (row.ensures.getD { ket := target }) =
      (1 / 2 : ℂ) • superOf (v "dim") (indices v)
        (fun p ↦ SExpr.evalF defs F (context c p) (.amp "α" ampIdx) *
          SExpr.evalF defs F (context c p) phase)
        (fun p ↦ basisOf defs F (context c p) output (fun _ ↦ false)) := by
  rw [source_shape]
  change Ket.toVec defs F c (v "dim") target *
    (Ket.toVec defs F c (v "dim") target)ᴴ = _
  rw [target_vector, RecordPartition.density_sqrt_weight (1 / 2) (by norm_num)]
  rw [family_vector defs F c v hv _ _ output output_basis]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 1
  exact (superOf_eq_ket _ _ _ _).symm

#verify_clean source_shape
#verify_clean output_basis
#verify_clean family_vector
#verify_clean target_vector
#verify_clean prepared_output

end FormalRV.Audit.Gidney2025.HoareLoop3A2PostFamily
