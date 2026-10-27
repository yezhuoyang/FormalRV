import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Core.GateDecompositions

/-!
# `BandProjBasis` — A BAND PROJECTOR KEEPS A BASIS STATE, OR KILLS IT

`bandProj dim ws bitAt` (`QParamMeaning.lean:179`) folds one `BaseUCom.proj` per band wire.
Against `f_to_vec dim f` each factor either acts as the identity (its bit agrees with `f`) or
annihilates (it disagrees) — so the fold is the identity exactly when EVERY cell agrees, and `0`
otherwise.  There is no third case, and that is the whole of this file.

★ **WHY IT LIVES HERE AND NOT WHERE IT WAS WRITTEN.**  Both theorems below were `private`/local to
`Audit/TrivialCircuitFailsTheOutcomesColumn.lean`.  Nothing in them mentions a program, a lane or
an artifact: they are facts about `bandProj` and `f_to_vec`, i.e. about the layer that DEFINES
those.  Leaving them up there made them unreachable from any `Semantic/` module without importing
a file that sits ABOVE the lane aggregators — `TrivialCircuitFailsTheOutcomesColumn` →
`Audit.SemanticEnforcement` → `Audit.GidneyEkera2021.SemanticProof` — which is a BUILD CYCLE.
`GidneyEkera2021/Semantic/UnlookPhaseup.lean` hit exactly that.

⚠ The fix is EXTRACTION, not duplication: this is the ONE copy, and both
`Audit/TrivialCircuitFailsTheOutcomesColumn.lean` and
`Audit/GidneyEkera2021/Semantic/UnlookPhaseup.lean` now read it from here.  A second copy would be
a second proof path for the same fact, which the chaining discipline forbids.

(Recorded in memory as `the-general-rail-hides-behind-example-named-files`: the general rail
repeatedly ends up inside an example-named file, and the cost is exactly this kind of cycle.)
-/

namespace FormalRV.QParamSpec.BasisBandProj

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework

/-- The fold, generalised over the accumulator so the induction goes through. -/
theorem projFold_mul_f_to_vec (dim : Nat) (f : BasisFn) (bitAt : Nat → Bool) :
    ∀ (L : List (Nat × Nat)) (A : Square dim),
      (∀ p ∈ L, p.1 < dim) →
      (L.foldl (fun P p => P * BaseUCom.proj p.1 dim (bitAt p.2)) A) * f_to_vec dim f
        = if (∀ p ∈ L, f p.1 = bitAt p.2) then A * f_to_vec dim f else 0 := by
  intro L
  induction L with
  | nil => intro A _; simp
  | cons p L ih =>
      intro A hmem
      have hp : p.1 < dim := hmem p (List.mem_cons_self ..)
      have hmem' : ∀ q ∈ L, q.1 < dim := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      rw [List.foldl_cons, ih (A * BaseUCom.proj p.1 dim (bitAt p.2)) hmem']
      by_cases hpf : f p.1 = bitAt p.2
      · have hkeep : A * BaseUCom.proj p.1 dim (bitAt p.2) * f_to_vec dim f = A * f_to_vec dim f := by
          rw [Matrix.mul_assoc, f_to_vec_proj_eq dim p.1 hp (bitAt p.2) f hpf]
        rw [hkeep]
        by_cases hL : ∀ q ∈ L, f q.1 = bitAt q.2
        · have hcons : ∀ q ∈ (p :: L), f q.1 = bitAt q.2 := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hpf
            · exact hL q hq'
          rw [if_pos hL, if_pos hcons]
        · have hnc : ¬ (∀ q ∈ (p :: L), f q.1 = bitAt q.2) :=
            fun h => hL (fun q hq => h q (List.mem_cons_of_mem _ hq))
          rw [if_neg hL, if_neg hnc]
      · have hkill : A * BaseUCom.proj p.1 dim (bitAt p.2) * f_to_vec dim f = 0 := by
          rw [Matrix.mul_assoc, f_to_vec_proj_neq dim p.1 hp (bitAt p.2) f hpf, Matrix.mul_zero]
        have hnc : ¬ (∀ q ∈ (p :: L), f q.1 = bitAt q.2) :=
          fun h => hpf (h p (List.mem_cons_self ..))
        rw [hkill, if_neg hnc]
        split <;> rfl

/-- **A band projector keeps a basis state, or kills it.**  The `Pr = 0` companion of
`bandReadsProb_of_support`, which the tree had only on the `Pr = 1` side. -/
theorem bandProj_mul_f_to_vec (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) (f : BasisFn)
    (hw : ∀ w ∈ ws, w < dim) :
    bandProj dim ws bitAt * f_to_vec dim f
      = if (∀ p ∈ ws.zipIdx, f p.1 = bitAt p.2) then f_to_vec dim f else 0 := by
  have hmem : ∀ p ∈ ws.zipIdx, p.1 < dim := by
    intro p hp
    obtain ⟨_, _, hget⟩ := List.mem_zipIdx (x := p.1) (i := p.2) (by simpa using hp)
    exact hget ▸ hw _ (List.getElem_mem _)
  rw [show bandProj dim ws bitAt
        = ws.zipIdx.foldl (fun P p => P * BaseUCom.proj p.1 dim (bitAt p.2)) 1 from rfl,
      projFold_mul_f_to_vec dim f bitAt ws.zipIdx 1 hmem]
  split <;> simp

end FormalRV.QParamSpec.BasisBandProj
