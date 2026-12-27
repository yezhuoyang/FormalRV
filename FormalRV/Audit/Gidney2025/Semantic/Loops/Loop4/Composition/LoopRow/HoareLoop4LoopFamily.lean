import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopCells
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4LoopLabels

/-!
# Fourth-loop source family and its vector expansion

This module gives the actual fourth-loop source family and its finite vector expansion. `ampIdx` is the
amplitude index and `context` and `values` bind each member; `family_vector` and `family_density` give the
family's vector and density, and `family_mem` its named wires.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopFamily

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs gL4Req)
open HoareLoop4Window (withSpectator)
open HoareLoop4LoopCells (family input output)
open HoareLoop4Family (Index indices mem_indices encode amplitude)

def ampIdx : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "cb"))
  (.add (.var "res") (.mul (.pow (.lit 2) (.add (.var "ell") (.lit 1))) (.var "acc0"))))

theorem isBasis_withSpectator (w : Writer) :
    isBasisWriter (withSpectator w) = isBasisWriter w := by
  induction w with
  | tensor l r ih _ => simp only [withSpectator, isBasisWriter, ih]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

def context (c : Ctx) (p : Index) : Ctx :=
  ((c.withVar "z" (p.1 : ℂ)).withVar "res" (p.2.1 : ℂ)).withVar "acc0" (p.2.2 : ℂ)

def values (v : String → Nat) (p : Index) : String → Nat
  | "z" => p.1
  | "res" => p.2.1
  | "acc0" => p.2.2
  | s => v s

theorem context_values (c : Ctx) (v : String → Nat) (p : Index)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (context c p).lookupVar s = (values v p s : ℂ) := by
  intro s
  by_cases h0 : s = "z"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases h1 : s = "res"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases h2 : s = "acc0"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  simpa [context, values, Ctx.lookupVar, Ctx.withVar, h0, h1, h2,
    Ne.symm h0, Ne.symm h1, Ne.symm h2] using! hv s

theorem family_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c (v "dim") (family w) =
      ∑ p ∈ indices v, amplitude c v p •
        f_to_vec (v "dim") (basisOf gDefs F (context c p) (withSpectator w) (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "cb") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "cb")))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hel : (c.withVar "z" (z : ℂ)).lookupVar "ell" = (v "ell" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "ell"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hel) (evalF_lit_any _ _ _ _)))]
  apply Finset.sum_congr rfl
  intro r _
  have ht : ((c.withVar "z" (z : ℂ)).withVar "res" (r : ℂ)).lookupVar "trunc" =
      (v "trunc" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "trunc"
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ht)]
  apply Finset.sum_congr rfl
  intro a _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _
    (by rw [isBasis_withSpectator]; exact hw)]
  congr 1
  have hc := context_values c v (z, r, a) hv
  have hindex : SExpr.evalF gDefs F (context c (z, r, a)) ampIdx =
      (encode v (z, r, a) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (hc "z")
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 (v "cb") (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (hc "cb"))
      · apply evalF_add_nat
        · exact valN_var _ _ _ _ _ (hc "res")
        · apply evalF_mul_nat
          · exact valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
              (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc "ell")) (evalF_lit_any _ _ _ _))
          · exact valN_var _ _ _ _ _ (hc "acc0")
  change SExpr.evalF gDefs F (context c (z, r, a)) (.amp "α" ampIdx) = _
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c (v "dim") { ket := family w } =
      superOf (v "dim") (indices v) (amplitude c v)
        (fun p ↦ basisOf gDefs F (context c p) (withSpectator w) (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c v hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

theorem family_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family w) ↔
      ∃ p ∈ indices v, q ∈ Writer.wires gDefs F (context c p) (withSpectator w) := by
  have h0 := valN_pow gDefs F c (.lit 2) (.var "cb") 2 (v "cb")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "cb"))
  have h1 (z : Nat) : SExpr.evalF gDefs F (c.withVar "z" (z : ℂ))
      (.pow (.lit 2) (.add (.var "ell") (.lit 1))) = ((2 ^ (v "ell" + 1) : Nat) : ℂ) := by
    apply valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    apply evalF_add_nat _ _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
    exact valN_var _ _ _ _ _ (by simpa [Ctx.lookupVar, Ctx.withVar] using! hv "ell")
  have h2 (z r : Nat) : SExpr.evalF gDefs F
      ((c.withVar "z" (z : ℂ)).withVar "res" (r : ℂ)) (.var "trunc") = (v "trunc" : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [Ctx.lookupVar, Ctx.withVar] using! hv "trunc")
  have hcast (n : Nat) : (do let j ← List.range n; pure (j : ℂ) : List ℂ) =
      (List.range n).map (fun j : Nat ↦ (j : ℂ)) := List.flatMap_pure_eq_map _ _
  simp only [family, Ket.wires, hcast, List.flatMap_map,
    h0, h1, h2, toN_natCast, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, r, hr, a, ha, hq⟩
    exact ⟨(z, r, a), (mem_indices v _).mpr ⟨hz, hr, ha⟩, hq⟩
  · rintro ⟨⟨z, r, a⟩, hp, hq⟩
    obtain ⟨hz, hr, ha⟩ := (mem_indices v _).mp hp
    exact ⟨z, hz, r, hr, a, ha, hq⟩

#verify_clean isBasis_withSpectator
#verify_clean context_values
#verify_clean family_vector
#verify_clean family_density
#verify_clean family_mem

end FormalRV.Audit.Gidney2025.HoareLoop4LoopFamily
