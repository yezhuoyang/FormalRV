import FormalRV.Compile.Code.CodeRankCertificate
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Sort

/-!
# Automatic finite rank witnesses for code declarations

This module produces rank witnesses for a code's stabilizer span by searching finite binary data
(`pick`, `select`, `search`). Coverage is stated using the dimension of the actual declared row span,
independently of any supplied witness: `search_complete` shows the search succeeds exactly at the true binary
rank, for every code declaration, even invalid quantum codes. Classical basis selection is used only in the
existence proof (`witness_exists`). Sign consistency and logical validity remain separate checks.
-/

namespace FormalRV.Compile.CodeRankSearch

open FormalRV.QParamQEC.Syntax CodeRankCertificate Module
open scoped BigOperators

private instance : Encodable (ZMod 2) := inferInstanceAs (Encodable (Fin 2))

private theorem dot_representation (f : BinaryVector n →ₗ[ZMod 2] ZMod 2)
    (v : BinaryVector n) : dot (fun j ↦ f (Pi.single j 1)) v = f v := by
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, dot, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Every declared binary row space has a witness in the checker's existing data format. -/
theorem witness_exists (code : CodeBlock) :
    ∃ w : Witness code, w.Valid ∧
      w.rank = Module.finrank (ZMod 2) (stabilizerSpan code) := by
  classical
  obtain ⟨v, hv, hs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq
    (ZMod 2) (Set.range (row code))
  choose indices he using hv
  let b := Basis.span hi
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hm (i : Fin code.stabs.length) : row code i ∈ W := by
    rw [show W = stabilizerSpan code from hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  let f (i) : BinaryVector code.n →ₗ[ZMod 2] ZMod 2 := Subspace.dualLift W (b.coord i)
  refine ⟨⟨_, indices, fun i j ↦ f i (Pi.single j 1),
    fun i j ↦ b.repr ⟨row code i, hm i⟩ j⟩, ⟨?_, ?_⟩, rfl⟩
  · intro i j
    change dot (fun a ↦ f i (Pi.single a 1)) (row code (indices j)) = _
    rw [he j, dot_representation]
    change Subspace.dualLift W (b.coord i) (v j) = _
    rw [Subspace.dualLift_of_mem (Submodule.subset_span (Set.mem_range_self j))]
    simp [b, Basis.coord_apply, Finsupp.single_apply, eq_comm]
  · intro i
    change ∑ j, b.repr ⟨row code i, hm i⟩ j • row code (indices j) = _
    simp_rw [he]
    have h := congrArg (fun x : W ↦ (x : BinaryVector code.n))
      (b.sum_repr ⟨row code i, hm i⟩)
    simpa [b] using! h

/-- Deterministic finite search; proofs in the returned subtype are erased at execution. -/
def pick {A : Type} [Fintype A] [Encodable A] (p : A → Prop) [DecidablePred p] :
    Option {a // p a} :=
  letI : LinearOrder A := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  match h : (Finset.univ.sort (· ≤ ·)).find? (fun a ↦ decide (p a)) with
  | none => none
  | some a => some ⟨a, of_decide_eq_true
      (List.find?_some (p := fun a ↦ decide (p a)) h)⟩

theorem pick_complete {A : Type} [Fintype A] [Encodable A] (p : A → Prop) [DecidablePred p]
    (h : ∃ a, p a) : (pick p).isSome = true := by
  unfold pick
  split
  · rename_i he
    obtain ⟨a, ha⟩ := h
    have hn := List.find?_eq_none.mp he a (by simp)
    simp [ha] at hn
  · rfl

def select {A : Type} [Fintype A] [Encodable A] (p : A → Prop) [DecidablePred p] (h : ∃ a, p a) :
    {a // p a} := (pick p).get (pick_complete p h)

def Admissible (code : CodeBlock) (r : Nat) (indices : Fin r → Fin code.stabs.length) :
    Prop :=
  (∀ i : Fin r, ∃ d : BinaryVector code.n,
    ∀ j, dot d (row code (indices j)) = if i = j then 1 else 0) ∧
  (∀ i : Fin code.stabs.length, ∃ a : Fin r → ZMod 2,
    ∑ j, a j • row code (indices j) = row code i)

variable {code : CodeBlock}

instance : Decidable (Admissible code r indices) := by unfold Admissible; infer_instance

/-- The dual vectors and reconstruction coefficients are searched independently for each row. -/
def search (code : CodeBlock) (r : Nat) : Option {w : Witness code // w.Valid ∧ w.rank = r} :=
  if h : ∃ indices, Admissible code r indices then
    let indices := select (Admissible code r) h
    let dual := fun i ↦ select
      (fun d : BinaryVector code.n ↦
        ∀ j, dot d (row code (indices.val j)) = if i = j then 1 else 0) (indices.property.1 i)
    let coeff := fun i ↦ select
      (fun a : Fin r → ZMod 2 ↦ ∑ j, a j • row code (indices.val j) = row code i)
      (indices.property.2 i)
    some ⟨⟨r, indices.val, fun i ↦ (dual i).val, fun i ↦ (coeff i).val⟩,
      ⟨fun i j ↦ (dual i).property j, fun i ↦ (coeff i).property⟩, rfl⟩
  else none

theorem admissible_of_witness (w : Witness code) (h : w.Valid) :
    Admissible code w.rank w.basisIndex :=
  ⟨fun i ↦ ⟨w.dual i, h.1 i⟩, fun i ↦ ⟨w.coefficients i, h.2 i⟩⟩

/-- Search succeeds exactly at the true binary rank, for every code declaration, even invalid
quantum codes. Sign consistency and logical validity remain separate checks. -/
theorem search_complete (code : CodeBlock) (r : Nat) :
    (search code r).isSome = true ↔
      Module.finrank (ZMod 2) (stabilizerSpan code) = r := by
  constructor
  · intro h
    let w := (search code r).get h
    exact (w.val.finrank w.property.1).trans w.property.2
  · intro hr
    obtain ⟨w, hw, he⟩ := witness_exists code
    have h : ∃ indices, Admissible code r indices := by
      have ha := admissible_of_witness w hw
      rw [← hr, ← he]
      exact ⟨w.basisIndex, ha⟩
    simp [search, h]

#verify_clean witness_exists
#verify_clean pick_complete
#verify_clean search
#verify_clean search_complete

end FormalRV.Compile.CodeRankSearch

