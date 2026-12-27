import FormalRV.Examples.CompilerExport.CorpusBoundFixtures

/-!
# The compiler's loop bounds on the corpus

Each of the 409 bound queries recorded from the QPPM-to-QEC compiler (`obligations`) is checked by
the symbolic bound walk without fixing parameters (`all_checked`), so each recorded upper bound
holds in every environment (`emitted_bound`).
-/

namespace FormalRV.CompilerExportTests.CorpusBoundWalk

open FormalRV.Compile FormalRV.QEC.Parametric

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def compareBound (q : String × String × IdxExpr × IdxExpr × IdxExpr × IdxExpr) : Bool :=
  match SymbolicBoundWalk.boundOver q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 with
  | none => false
  | some result =>
      IndexScope.absent q.2.1 q.2.2.2.2.2 &&
        IndexNormalization.normalize result == IndexNormalization.normalize q.2.2.2.2.2

theorem compare_sound (label v : String) (lo hi demand upper : IdxExpr)
    (accepted : compareBound (label, v, lo, hi, demand, upper) = true) :
    IndexScope.absent v upper = true ∧ ∀ env arrays i,
      lo.eval env arrays ≤ i → i < hi.eval env arrays →
      demand.eval (Symbolic.Env.update env v i) arrays ≤ upper.eval env arrays := by
  unfold compareBound at accepted
  cases result : SymbolicBoundWalk.boundOver v lo hi demand with
  | none => simp [result] at accepted
  | some bound =>
    simp only [result, Bool.and_eq_true, beq_iff_eq] at accepted
    refine ⟨accepted.1, ?_⟩
    intro env arrays i hl hh
    have equality := congrArg (fun e ↦ e.eval env arrays) accepted.2
    simp only [IndexNormalization.normalize_correct] at equality
    rw [← equality]
    exact (SymbolicBoundWalk.sound v lo hi demand bound result).2 env arrays i hl hh

/-- Every captured actual R1 bound query is checked symbolically, without fixing parameters. -/
theorem all_checked : obligations.all compareBound = true := by decide +kernel

theorem corpus_size : obligations.length = 409 := by decide +kernel

theorem emitted_bound (label v : String) (lo hi demand upper : IdxExpr)
    (member : (label, v, lo, hi, demand, upper) ∈ obligations) :
    IndexScope.absent v upper = true ∧ ∀ env arrays i,
      lo.eval env arrays ≤ i → i < hi.eval env arrays →
      demand.eval (Symbolic.Env.update env v i) arrays ≤ upper.eval env arrays :=
  compare_sound label v lo hi demand upper (List.all_eq_true.mp all_checked _ member)

#verify_clean compare_sound
#verify_clean all_checked
#verify_clean corpus_size
#verify_clean emitted_bound

end FormalRV.CompilerExportTests.CorpusBoundWalk
