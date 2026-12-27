import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Basis.ForgetBasis

/-!
# Fixed-cell triples from coherent source rows

This module consumes a coherent source row at a single basis amplitude and then uses the Kraus support
rule to obtain a fixed-cell triple. `satisfiesKetStab_basis_of_agrees` reads the row at a basis state,
and `cellStep_of_coherent_blockAt` gives the cell step. This derives support, not relative phases.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisForget FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.BasisRail (pureOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open Matrix

/-- A basis specialization of a coherent assertion admits all spectator assignments. -/
theorem satisfiesKetStab_basis_of_agrees (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (k : Ket) (f g : Nat → Bool) (hv : Ket.toVec de fuel c dim k = f_to_vec dim g)
    (ha : ∀ q, q < dim → q ∈ Ket.wires de fuel c k → f q = g q) :
    satisfiesKetStab de fuel c dim k (outerOf dim f f) := by
  unfold satisfiesKetStab
  rw [hv]
  change forgetRest dim _ (pureOf dim f) = forgetRest dim _ (pureOf dim g)
  rw [forgetRest_pure dim _ (restWires_lt _ _) f,
    forgetRest_pure dim _ (restWires_lt _ _) g]
  have he : f_to_vec dim (clearOn (restWires dim (Ket.wires de fuel c k)) f) =
      f_to_vec dim (clearOn (restWires dim (Ket.wires de fuel c k)) g) := by
    apply f_to_vec_congr
    intro q hq
    by_cases hr : q ∈ restWires dim (Ket.wires de fuel c k)
    · simp [clearOn, hr]
    · simp only [clearOn, ite_eq_right hr]
      exact ha q hq (mem_of_not_mem_restWires _ _ _ hq hr)
  exact congrArg (fun v ↦ v * vᴴ) he

/-- A proved coherent row specialized to two basis vectors supplies a support triple.
The source row is consumed on every admitted basis input, and Kraus positivity supplies
the off-diagonal support needed for arbitrary matrices. -/
theorem cellStep_of_coherent_blockAt {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {pre post : Assertion}
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (f g : Nat → Bool)
    (hpre : Ket.toVec de fuel c dim pre.ket = f_to_vec dim f)
    (hpost : Ket.toVec de fuel c dim post.ket = f_to_vec dim g)
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hcover : ∀ q, q < dim → q ∈ Ket.wires de fuel c pre.ket → (q, f q) ∈ L)
    (hkeep : ∀ p ∈ M, p.1 ∈ Ket.wires de fuel c post.ket)
    (houtput : ∀ p ∈ M, g p.1 = p.2)
    (hrow : BlockAt b de fuel c dim C) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support C L M hL
  intro a ha
  have hin := satisfiesKetStab_basis_of_agrees de fuel dim c pre.ket a f hpre
    (fun q hq hw ↦ ha (q, f q) (hcover q hq hw))
  have hout := hrow (outerOf dim a a) (by
    simpa only [AssertionHolds, postHolds, hA, hpk] using! hin)
  have hout' : satisfiesKetStab de fuel c dim post.ket (c_eval C (outerOf dim a a)) := by
    simpa only [AssertionHolds, postHolds, hE, hqk] using! hout
  unfold satisfiesKetStab at hout'
  rw [hpost] at hout'
  have hdis : ∀ p ∈ M, ∀ q ∈ restWires dim (Ket.wires de fuel c post.ket), p.1 ≠ q := by
    intro p hp q hq he
    exact (mem_restWires _ _ _ hq).2 (he ▸ hkeep p hp)
  apply satCells_of_forgetRest M _ hM (restWires_lt _ _) hdis _
    (c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _))
  change satCells dim M (forgetRest dim (restWires dim (Ket.wires de fuel c post.ket))
    (c_eval C (outerOf dim a a)))
  rw [hout']
  exact satCells_forgetRest M _ hdis _ (satCells_outerOf M hM g g houtput houtput)

#verify_clean satisfiesKetStab_basis_of_agrees
#verify_clean cellStep_of_coherent_blockAt

end FormalRV.QParamSpec.Hoare
