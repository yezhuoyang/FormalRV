import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
import FormalRV.Examples.Lookup.SegCohStridedLeaf
import FormalRV.QParamSpec.Basis.BasisAct

/-! Source binding for the compact lookup's descending strided table fanout.
The existing segmented leaf proves the entire partial-loop action; this file only
connects the actual shared source to that implementation and transports a coherent family.
It does not establish the compact traversal's live-stack invariant.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Arithmetic.PowerProductLookup

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.CorpusArithResourceSmall
open FormalRV.QParamSpec.BasisTransport
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohAssemble
open FormalRV.Examples.Lookup.StridedLeaf
open Matrix

/-- A call to the actual source unfolds to the existing source-derived loop cell. -/
theorem pplWF_call_unroll (ct wb ws W tv mv F : Nat) (env : VarEnv) (aenv : ArrEnv) :
    elabAt pplG aenv (F + 4) env
        (.call "pplWordFanout" [.lit ct, .lit wb, .lit ws, .lit W, .lit tv, .lit mv] .idM) =
      unrollAsc (fun k ↦ elabAt pplG aenv (F + 2) (("j", 0 + k) :: env)
        (wfCell ct wb ws W tv mv)) W := by
  obtain ⟨d, hfind, _, hbody⟩ := pplWF_defines
  rw [elab_call_idM pplG aenv (F + 3) env hfind _ rfl,
    hbody ct wb ws W tv mv env aenv, elab_forRange]
  rfl

/-- The cell uses the same reverse bit order as the existing segmented leaf.
Choosing a segment length `W+1` makes every selected target a plain strided target. -/
theorem pplWF_cell_leaf (ct wb ws W tv mv F k : Nat) (env : VarEnv) (aenv : ArrEnv) :
    elabAt pplG aenv (F + 2) (("j", 0 + k) :: env) (wfCell ct wb ws W tv mv) =
      if Nat.testBit (arrAt aenv "T" (tv + mv)) (W - 1 - k) then
        Circ.CX (.lit ct) (.lit (leafTgt wb ws (W + 1) 0 (W - 1 - k)))
      else Circ.skip := by
  have hp :
      (GPred.testBit (.idx "T" (.add (.lit tv) (.lit mv)))
        (.sub (.sub (.lit W) (.lit 1)) (.var "j"))).eval (("j", 0 + k) :: env) aenv =
      Nat.testBit (arrAt aenv "T" (tv + mv)) (W - 1 - k) := by
    change Nat.testBit (arrAt aenv "T" (tv + mv)) (W - 1 - (0 + k)) = _
    rw [Nat.zero_add]
  have ht : leafTgt wb ws (W + 1) 0 (W - 1 - k) = wb + ws * (W - 1 - k) := by
    simp only [leafTgt, Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt (show W - 1 - k < W + 1 by omega)]
  by_cases hb : Nat.testBit (arrAt aenv "T" (tv + mv)) (W - 1 - k) = true
  · rw [wfCell, elab_ite_true _ _ _ _ (by rw [hp]; exact hb), ite_eq_left hb, elab_CX, ht]
    congr 1
    change GExpr.lit (wb + ws * (W - 1 - (0 + k))) = _
    rw [Nat.zero_add]
  · rw [wfCell, elab_ite_false _ _ _ _ (by rw [hp]; exact Bool.eq_false_iff.mpr hb),
      ite_eq_right hb, elab_skip]

/-- Every prefix of the source-derived loop lowers to the existing leaf channel. -/
theorem pplWF_prefix_lower (dim ct wb ws W tv mv F n : Nat)
    (env venv : VarEnv) (aenv : ArrEnv) :
    (unrollAsc (fun k ↦ elabAt pplG aenv (F + 2) (("j", 0 + k) :: env)
      (wfCell ct wb ws W tv mv)) n).toBaseCom aenv dim venv 0 =
      some (leafComG dim W wb ws (W + 1) 0 ct (arrAt aenv "T" (tv + mv)) n) := by
  have he := unrollAsc_congr n (fun k _ ↦
    pplWF_cell_leaf ct wb ws W tv mv F k env aenv)
  rw [he]
  exact leafComG_toBaseCom dim W wb ws (W + 1) 0 ct mv tv venv aenv n

/-- The first `n` trips of the actual reverse-order fanout update precisely the
suffix `[W-n,W)`. Arbitrary amplitudes, spectators and previous record labels remain
coherent because the conclusion uses the complete basis label, without discarding wires. -/
theorem pplWF_prefix_family {ι : Type} (dim ct wb ws W tv mv F n : Nat)
    (env venv : VarEnv) (aenv : ArrEnv)
    (hn : n ≤ W) (hc : ct < dim) (hs : 0 < ws)
    (hfit : ∀ j, j < W → wb + ws * j < dim)
    (hoff : ∀ j, j < W → ct ≠ wb + ws * j)
    (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) :
    ∃ C : BaseCom dim,
      (unrollAsc (fun k ↦ elabAt pplG aenv (F + 2) (("j", 0 + k) :: env)
        (wfCell ct wb ws W tv mv)) n).toBaseCom aenv dim venv 0 = some C ∧
      c_eval C (superOf dim S α lab) =
        superOf dim S α (fun x q ↦ xor (lab x q)
          (hitFromS wb ws W (W - n) (arrAt aenv "T" (tv + mv)) q && lab x ct)) := by
  refine ⟨leafComG dim W wb ws (W + 1) 0 ct (arrAt aenv "T" (tv + mv)) n,
    pplWF_prefix_lower dim ct wb ws W tv mv F n env venv aenv, ?_⟩
  have ht : ∀ j, j < W → leafTgt wb ws (W + 1) 0 j = wb + ws * j := by
    intro j hj
    simp only [leafTgt, Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt (show j < W + 1 by omega)]
  have hv : leafMatG dim W wb ws (W + 1) 0 ct (arrAt aenv "T" (tv + mv)) n *
      (∑ x ∈ S, α x • f_to_vec dim (lab x)) =
      ∑ x ∈ S, α x • f_to_vec dim (fun q ↦ xor (lab x q)
        (hitFromS wb ws W (W - n) (arrAt aenv "T" (tv + mv)) q && lab x ct)) := by
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.mul_smul,
      leafMatG_basis_stride dim W wb ws (W + 1) 0 ct (arrAt aenv "T" (tv + mv))
        hc hs hfit hoff ht n hn (lab x)]
  simp only [superOf_eq_ket]
  rw [leafComG_pure, hv]

/-- Completing that same prefix proves the coherent action of the actual shared
fanout call, using the existing strided support representation. -/
theorem pplWF_call_family {ι : Type} (dim ct wb ws W tv mv F : Nat)
    (env venv : VarEnv) (aenv : ArrEnv)
    (hc : ct < dim) (hs : 0 < ws)
    (hfit : ∀ j, j < W → wb + ws * j < dim)
    (hoff : ∀ j, j < W → ct ≠ wb + ws * j)
    (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt pplG aenv (F + 4) env
        (.call "pplWordFanout" [.lit ct, .lit wb, .lit ws, .lit W, .lit tv, .lit mv] .idM)
        ).toBaseCom aenv dim venv 0 = some C ∧
      c_eval C (superOf dim S α lab) =
        superOf dim S α (fun x q ↦ xor (lab x q)
          (hitS wb ws W (arrAt aenv "T" (tv + mv)) q && lab x ct)) := by
  rw [pplWF_call_unroll]
  simpa only [Nat.sub_self, hitS] using!
    pplWF_prefix_family dim ct wb ws W tv mv F W env venv aenv le_rfl hc hs hfit hoff S α lab

#verify_clean pplWF_call_unroll
#verify_clean pplWF_cell_leaf
#verify_clean pplWF_prefix_lower
#verify_clean pplWF_prefix_family
#verify_clean pplWF_call_family

end FormalRV.Arithmetic.PowerProductLookup
