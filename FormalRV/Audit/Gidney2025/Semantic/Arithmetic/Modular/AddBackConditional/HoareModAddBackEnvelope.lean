import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackWriter

/-!
# Add-back finite coherent envelope

This module builds the finite coherent envelope of the proposed add-back row with the existing assertion
interpreter, including its nested scalar products: the context and values, the amplitude index, `phase` and
`scale`, the `family` and `target`, with `family_vector`, `family_density` and `target_vector`. No
normalization of the amplitude family is assumed or inferred.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackEnvelope

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareModAddBackFamily (Index indices encode label)
open HoareModAddBackWriter (writer widthE)
open HoareModAddBackChain (wrap result)
open ResourceProof (gDefs)

def context (c : Ctx) (i : Index) : Ctx :=
  (c.withVar "z" (i.1 : ℂ)).withVar "b" (i.2 : ℂ)

def values (v : String → Nat) (i : Index) : String → Nat
  | "z" => i.1
  | "b" => i.2
  | n => v n

def ampIndex : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.var "b"))
def phase : SExpr :=
  .pow (.neg (.lit 1)) (.mul (.var "m") (.app "bit" [.var "b", .var "bits"]))
def scale : SExpr := .sqrt (.div (.lit 1) (.lit 2))

def family (post : Bool) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "b" (.pow (.lit 2) widthE) (.smul (.amp "α" ampIndex)
      (if post then .smul phase (.w (writer true)) else .w (writer false))))

def target : Ket := .smul scale (family true)

noncomputable def amplitude (c : Ctx) (dim : Nat) (i : Index) : ℂ :=
  c.lookupAmp "α" (encode dim i)

noncomputable def coeff (post : Bool) (c : Ctx) (v : String → Nat) (i : Index) : ℂ :=
  amplitude c (v "dim") i * (if post then (-1 : ℂ) ^ (v "m" * wrap (v "bits") i.2) else 1)

theorem context_values (c : Ctx) (v : String → Nat) (i : Index)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (context c i).lookupVar n = (values v i n : ℂ) := by
  intro n
  by_cases hz : n = "z"
  · subst n; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases hb : n = "b"
  · subst n; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  simpa [context, values, Ctx.lookupVar, Ctx.withVar, hz, hb, Ne.symm hz, Ne.symm hb] using! hv n

theorem phase_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SExpr.evalF gDefs (F + 1) c phase = (-1 : ℂ) ^ (v "m" * wrap (v "bits") (v "b")) := by
  have hb := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c (.var "b") (.var "bits")
    (v "b") (v "bits") (valN_var _ _ _ _ _ (hv "b")) (valN_var _ _ _ _ _ (hv "bits"))
  have he : SExpr.evalF gDefs (F + 1) c
      (.mul (.var "m") (.app "bit" [.var "b", .var "bits"])) =
        ((v "m" * wrap (v "bits") (v "b") : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "m")) hb
  rw [phase, evalF_pow_any, he, toI_natCast, evalF_neg_any, evalF_lit_any]
  simp only [Nat.cast_one, zpow_natCast]

theorem family_vector (post : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    Ket.toVec gDefs (F + 1) c (v "dim") (family post) =
      ∑ i ∈ indices (v "dim") (v "bits"), coeff post c v i • f_to_vec (v "dim")
        (basisOf gDefs (F + 1) (context c i) (writer post) (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hw : (c.withVar "z" (z : ℂ)).lookupVar "bits" = (v "bits" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "bits"
  have hw' : SExpr.evalF gDefs (F + 1) (c.withVar "z" (z : ℂ)) widthE =
      ((v "bits" + 1 : Nat) : ℂ) := HoareModAddSub.width_value _ _ _ hw
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "bits" + 1)
    (evalF_lit_any _ _ _ _) hw')]
  apply Finset.sum_congr rfl
  intro b _
  have hc := context_values c v (z, b) hv
  have hi : SExpr.evalF gDefs (F + 1) (context c (z, b)) ampIndex =
      (encode (v "dim") (z, b) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc "z"))
      (evalF_mul_nat _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hc "dim")))
        (valN_var _ _ _ _ _ (hc "b")))
  have ha : SExpr.evalF gDefs (F + 1) (context c (z, b)) (.amp "α" ampIndex) =
      amplitude c (v "dim") (z, b) := by
    rw [SExpr.evalF, hi, toN_natCast]
    rfl
  have hs := phase_value F (context c (z, b)) (values v (z, b)) hc
  simp only [context] at ha hs
  cases post <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, toVec_smul, ha, hs,
      toVec_of_isBasis _ _ _ _ _ (HoareModAddBackWriter.is_basis _), coeff, mul_one,
      smul_smul] <;> rfl

theorem family_density (post : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : HoareModAddBackPlacement.Layout (v "dim") (v "base") (v "bits")
      (v "cb") (v "rOff")) :
    PreparedState gDefs (F + 1) c (v "dim") { ket := family post } =
      superOf (v "dim") (indices (v "dim") (v "bits")) (coeff post c v)
        (fun i ↦ label (v "base") (v "bits") (v "cb") (v "rOff") i.1
          (if post then result (v "bits") (v "p") i.2 else i.2)
          (if post then v "m" else 0)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector post F c v hv, ← superOf_eq_ket]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr
  intro i hi
  exact HoareModAddBackWriter.writer_basis post F (context c i) (values v i)
    (context_values c v i hv) h ((HoareModAddBackFamily.mem_indices _ _ i).mp hi).1

theorem target_vector (F : Nat) (c : Ctx) (dim : Nat) :
    Ket.toVec gDefs F c dim target =
      (Real.sqrt (1 / 2) : ℂ) • Ket.toVec gDefs F c dim (family true) := by
  rw [target, toVec_smul]
  congr 1
  simp [scale, SExpr.evalF]

#verify_clean context_values
#verify_clean phase_value
#verify_clean family_vector
#verify_clean family_density
#verify_clean target_vector

end FormalRV.Audit.Gidney2025.HoareModAddBackEnvelope
