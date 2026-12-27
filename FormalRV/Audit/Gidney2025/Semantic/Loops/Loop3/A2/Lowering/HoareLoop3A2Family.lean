import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4Family

/-!
# Five-index spectator family of the A2 step assertion

This module shows that the proposed third-step assertion is a five-index spectator family. The writer
`input` is extracted from the actual parsed candidate, and `source_shape` checks every binder and bound
(the family `family` over `Index` with amplitude index `ampIdx`) before the generic vector and density
lemmas apply (`family_vector`, `family_density`, `prepared_input`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Family

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)

qparmspec_def row from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gLoop3Step"

def input : Writer := match row.assumes with
  | some s => match s.ket with
    | .sum _ _ (.sum _ _ (.sum _ _ (.sum _ _ (.sum _ _ (.smul _ (.w w)))))) => w
    | _ => .ketConst false (.range .q (.lit 0) (.lit 1))
  | none => .ketConst false (.range .q (.lit 0) (.lit 1))

def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
  (.add (.var "addr") (.mul (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))
    (.add (.var "x") (.mul (.pow (.lit 2) (.var "w3"))
      (.add (.var "y") (.mul (.pow (.lit 2) (.var "w3")) (.var "b"))))))))

def family (coef : SExpr) (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "addr" (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))
      (.sum "x" (.pow (.lit 2) (.var "w3"))
        (.sum "y" (.pow (.lit 2) (.var "w3"))
          (.sum "b" (.pow (.lit 2) (.add (.var "ell") (.lit 1))) (.smul coef (.w w))))))

theorem source_shape : row.assumes = some { ket := family (.amp "α" ampIdx) input } := rfl

theorem input_basis : isBasisWriter input = true := rfl

abbrev Index := Nat × Nat × Nat × Nat × Nat

def indices (v : String → Nat) : Finset Index :=
  (Finset.range (2 ^ v "dim")).product
    ((Finset.range (2 ^ (2 * v "w3"))).product
      ((Finset.range (2 ^ v "w3")).product
        ((Finset.range (2 ^ v "w3")).product (Finset.range (2 ^ (v "ell" + 1))))))

def context (c : Ctx) (p : Index) : Ctx :=
  Ctx.withVar (Ctx.withVar (Ctx.withVar
    ((c.withVar "z" (p.1 : ℂ)).withVar "addr" (p.2.1 : ℂ))
    "x" (p.2.2.1 : ℂ)) "y" (p.2.2.2.1 : ℂ)) "b" (p.2.2.2.2 : ℂ)

theorem family_vector (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef : SExpr)
    (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec defs F c (v "dim") (family coef w) =
      ∑ p ∈ indices v, SExpr.evalF defs F (context c p) coef •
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
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  rfl

theorem family_density (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef : SExpr)
    (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState defs F c (v "dim") { ket := family coef w } =
      superOf (v "dim") (indices v) (fun p ↦ SExpr.evalF defs F (context c p) coef)
        (fun p ↦ basisOf defs F (context c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector defs F c v hv coef w hw]
  exact (superOf_eq_ket _ _ _ _).symm

theorem prepared_input (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    PreparedState defs F c (v "dim") (row.assumes.getD { ket := .w input }) =
      superOf (v "dim") (indices v)
        (fun p ↦ SExpr.evalF defs F (context c p) (.amp "α" ampIdx))
        (fun p ↦ basisOf defs F (context c p) input (fun _ ↦ false)) := by
  rw [source_shape]
  exact family_density defs F c v hv _ input input_basis

#verify_clean source_shape
#verify_clean input_basis
#verify_clean family_vector
#verify_clean family_density
#verify_clean prepared_input

end FormalRV.Audit.Gidney2025.HoareLoop3A2Family
