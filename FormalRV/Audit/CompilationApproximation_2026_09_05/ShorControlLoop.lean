import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlStep

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLoop
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.BQAlgo
open FormalRV.QParamSpec.CorpusShorRow.Modexp
open FormalRV.QParamSpec.CorpusShorRow.WireA
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.QParamSpec.CorpusShorRow.WorkBand
open ShorControlStep
open Matrix

theorem clean_step (m bits N a ainv k : Nat) (hb : 1 ≤ bits)
    (f : Nat → Bool) (hf : Clean m bits f) :
    Clean m bits (ctrlRelabel k (Gate.applyNat (mcpTripG m bits N a ainv k)) f) := by
  have wt := source_wellTyped bits N (mcpCst m N a k) (mcpCst m N ainv k) m hb
  rw [source_shift, mcpTripG_gateShift] at wt
  have bound := ShorControlMCP.width_of_wellTyped _ _ wt
  have fresh (i : Nat) (hi : m + (4 * bits + 3) ≤ i) :
      Gate.applyNat (mcpTripG m bits N a ainv k) f i = f i :=
    FormalRV.Descent.applyNat_above _ _ _ (Nat.le_trans bound hi)
  simp only [ctrlRelabel]
  split
  · exact ⟨(fresh _ (by omega)).trans hf.1,
      (fresh _ (by omega)).trans hf.2.1,
      (fresh _ (by omega)).trans hf.2.2.1,
      (fresh _ (by omega)).trans hf.2.2.2⟩
  · exact hf

theorem clean_loop (m bits N a ainv n : Nat) (hb : 1 ≤ bits)
    (f : Nat → Bool) (hf : Clean m bits f) :
    Clean m bits (modexpLoop m bits N a ainv n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact clean_step m bits N a ainv n hb _ ih

theorem quantum (dim m bits N a ainv n : Nat) (hb : 1 ≤ bits)
    (hfit : m + (4 * bits + 6) < dim) (hn : n ≤ m) (T : Nat → BaseCom dim)
    (cell : ∀ k < n, ∀ f f' : Nat → Bool, Clean m bits f → Clean m bits f' →
      c_eval (T k) (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
        c_eval (shCell dim m bits N a ainv k) (f_to_vec dim f * (f_to_vec dim f')ᴴ)) :
    ∀ f f' : Nat → Bool, Clean m bits f → Clean m bits f' →
      c_eval (loopCom T n) (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
        c_eval (loopCom (shCell dim m bits N a ainv) n)
          (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro f f' hf hf'
    simp only [loopCom, c_eval_useq]
    rw [ih (by omega) (fun k hk ↦ cell k (by omega)) f f' hf hf']
    have rel := outerRelabel_modexpLoop m bits N a ainv
      (shCell dim m bits N a ainv) n
      (fun k hk ↦ cell_outerRelabel dim m bits N a ainv k (by omega) hb (by omega))
    rw [rel f f']
    exact cell n (by omega) _ _ (clean_loop m bits N a ainv n hb f hf)
      (clean_loop m bits N a ainv n hb f' hf')

theorem superposition {ι : Type*} (dim m bits N a ainv n : Nat) (hb : 1 ≤ bits)
    (hfit : m + (4 * bits + 6) < dim) (hn : n ≤ m) (T : Nat → BaseCom dim)
    (cell : ∀ k < n, ∀ f f' : Nat → Bool, Clean m bits f → Clean m bits f' →
      c_eval (T k) (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
        c_eval (shCell dim m bits N a ainv k) (f_to_vec dim f * (f_to_vec dim f')ᴴ))
    (s : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) (clean : ∀ i ∈ s, Clean m bits (F i)) :
    c_eval (loopCom T n) ((∑ i ∈ s, α i • f_to_vec dim (F i)) *
      (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ) =
    c_eval (loopCom (shCell dim m bits N a ainv) n)
      ((∑ i ∈ s, α i • f_to_vec dim (F i)) *
        (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ) := by
  rw [FormalRV.Shor.CEvalSupportLift.outer_sum_expand]
  simp only [c_eval_finset_sum, c_eval_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact quantum dim m bits N a ainv n hb hfit hn T cell (F i) (F j)
    (clean i hi) (clean j hj)

#verify_clean clean_step
#verify_clean clean_loop
#verify_clean quantum
#verify_clean superposition
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLoop
