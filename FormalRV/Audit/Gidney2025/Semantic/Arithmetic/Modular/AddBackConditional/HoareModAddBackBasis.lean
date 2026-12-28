import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackDelta

/-!
# Add-back fixed-cell contract from the conditional family

This module derives the old fixed-cell contract of the add-back from the conditional family through
both selected readings (`Rows`, `cells_of_rows`), and extends it with the Kraus support theorem to
arbitrary supported matrices and spectators (`target_support`). It consumes a conditional-row
hypothesis; installing the canonical parsed row is separate.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackBasis

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open HoareModAddBackFamily (Index indices label mem_indices)
open HoareModAddBackEnvelope (family target)
open HoareModAddBackDelta (reading values delta reading_values)
open HoareModAddBackCondition (condition)
open HoareModAddBackPlacement (Layout)
open HoareModAddBackChain (result)
open ResourceProof (gDefs)

noncomputable def Rows (F : Nat) (c : Ctx) (v : String → Nat)
    (C : BaseCom (v "dim")) : Prop :=
  ∀ (a : Nat → ℂ) (m : Fin (2 ^ 1)),
    Triple (StateAssertionHolds gDefs (F + 1) (reading c a m.val) (v "dim")
      (some { ket := family false })) C
        (ConditionalPost gDefs (F + 1) (reading c a m.val) (v "dim") condition
          (some { ket := target }))

theorem target_support (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (m : Nat) (k : Index) (hk : k ∈ indices (v "dim") (v "bits"))
    (M : List (Nat × Bool)) (hMd : ∀ p ∈ M, p.1 < v "dim")
    (hM : ∀ p ∈ M, label (v "base") (v "bits") (v "cb") (v "rOff") k.1
      (result (v "bits") (v "p") k.2) m p.1 = p.2) :
    satCells (v "dim") M
      (PreparedState gDefs (F + 1) (reading c (delta (v "dim") k) m) (v "dim")
        { ket := target }) := by
  have he := HoareModAddBackPrepared.target_density F
    (reading c (delta (v "dim") k) m) (values v m) (reading_values c v _ m hv) h
  change PreparedState gDefs (F + 1) (reading c (delta (v "dim") k) m) (v "dim")
    { ket := target } = (1 / 2 : ℂ) • superOf (v "dim") (indices (v "dim") (v "bits"))
      (HoareModAddBackEnvelope.coeff true (reading c (delta (v "dim") k) m) (values v m))
        (fun i ↦ label (v "base") (v "bits") (v "cb") (v "rOff") i.1
          (result (v "bits") (v "p") i.2) m) at he
  rw [he, superOf_eq_ket, HoareModAddBackDelta.sum_delta true c v m k hk]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  apply satCells_smul
  exact satCells_outerOf M hMd _ _ hM hM

theorem cells_of_rows (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2))
    (b : Nat) (hb : b < 2 ^ (v "bits" + 1))
    (L M : List (Nat × Bool)) (hLd : ∀ p ∈ L, p.1 < v "dim")
    (hL : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) → ∀ q, q < v "dim" →
      f q = label (v "base") (v "bits") (v "cb") (v "rOff")
        (bitWord f (v "dim")) b 0 q)
    (hMd : ∀ p ∈ M, p.1 < v "dim")
    (hMrec : ∀ p ∈ M, ¬ (v "cb" ≤ p.1 ∧ p.1 < v "cb" + v "bits"))
    (hM : ∀ z, z < 2 ^ (v "dim") → ∀ m : Fin (2 ^ 1), ∀ p ∈ M,
      label (v "base") (v "bits") (v "cb") (v "rOff") z
        (result (v "bits") (v "p") b) m.val p.1 = p.2)
    (C : BaseCom (v "dim")) (rows : Rows F c v C) :
    Triple (satCells (v "dim") L) C (satCells (v "dim") M) := by
  apply triple_of_basis_support C L M hLd
  intro f hf
  let k : Index := (bitWord f (v "dim"), b)
  have hk : k ∈ indices (v "dim") (v "bits") :=
    (mem_indices _ _ _).mpr ⟨bitWord_lt _ _, hb⟩
  have hin (m : Fin (2 ^ 1)) :
      StateAssertionHolds gDefs (F + 1) (reading c (delta (v "dim") k) m.val) (v "dim")
        (some { ket := family false }) (outerOf (v "dim") f f) := by
    have he := HoareModAddBackDelta.input_delta F c v hv h m.val k hk
    have hf' := (f_to_vec_congr (v "dim") _ _ (hL f hf)).symm
    change PreparedState _ _ _ _ _ = f_to_vec _ _ * (f_to_vec _ _)ᴴ at he
    rw [hf'] at he
    refine ⟨?_, by simp [cregHolds]⟩
    change forgetRest _ _ (outerOf (v "dim") f f) = forgetRest _ _
      (PreparedState gDefs (F + 1) (reading c (delta (v "dim") k) m.val) (v "dim")
        { ket := family false })
    rw [he]
    rfl
  have hout (m : Fin (2 ^ 1)) :=
    (HoareModAddBackCondition.conditionalPost_iff (F + 1)
      (reading c (delta (v "dim") k) m.val) (values v m.val)
      (reading_values c v _ m.val hv) h hr m rfl _ _).mp
        (rows (delta (v "dim") k) m _ (hin m))
  have hc := (hout 0).2.1
  change RecordPartition.ClassicalOn (v "dim") (v "cb" + v "rOff") 1
    (c_eval C (outerOf (v "dim") f f)) at hc
  rw [hc]
  apply satCells_sum
  intro m _
  have hs := (hout m).2.2.1
  change forgetRest (v "dim") (restWires (v "dim")
    (Ket.wires gDefs (F + 1) (reading c (delta (v "dim") k) m.val) target))
      (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
        (c_eval C (outerOf (v "dim") f f))) =
    forgetRest (v "dim") (restWires (v "dim")
      (Ket.wires gDefs (F + 1) (reading c (delta (v "dim") k) m.val) target))
        (PreparedState gDefs (F + 1) (reading c (delta (v "dim") k) m.val) (v "dim")
          { ket := target }) at hs
  have hdis : ∀ p ∈ M, ∀ q ∈ restWires (v "dim")
      (Ket.wires gDefs (F + 1) (reading c (delta (v "dim") k) m.val) target), p.1 ≠ q := by
    intro p hp q hq he
    have hq := (HoareModAddBackFootprint.output_rest (F + 1) _ (values v m.val)
      (reading_values c v _ m.val hv) h q).mp hq
    exact hMrec p hp (he ▸ hq)
  have hpsd := c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose
    (f_to_vec (v "dim") f))
  refine satCells_of_forgetRest M _ hMd (restWires_lt _ _) hdis _
    (hpsd.mul_mul_conjTranspose_same _) ?_
  rw [hs]
  apply satCells_forgetRest M _ hdis
  exact target_support F c v hv h m.val k hk M hMd
    (hM k.1 (bitWord_lt _ _) m)

#verify_clean target_support
#verify_clean cells_of_rows

end FormalRV.Audit.Gidney2025.HoareModAddBackBasis
