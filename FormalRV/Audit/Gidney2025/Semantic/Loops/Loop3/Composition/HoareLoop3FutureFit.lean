import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3InnerState

/-!
# Bounds for the still-fresh third-loop parent records

This module bounds the still-fresh parent records independently of a step implementation: `future_fit` shows
that every cell of `future v j k` lies below `dim`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3InnerHandoff

open HoareLoop3Layout (Layout)
open HoareLoop3InnerState (future)
open HoareLoop3InitFrame (mem_zeros)

theorem future_fit (v : String → Nat) (h : Layout v) (j k : Nat) :
    ∀ p ∈ future v j k, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ((mem_zeros _ _ _).mp hp).2.1.trans_le (h.local_fit.trans h.records_fit)
  · exact ((mem_zeros _ _ _).mp hp).2.1.trans_le (h.persistent_fit.trans h.records_fit)

#verify_clean future_fit

end FormalRV.Audit.Gidney2025.HoareLoop3InnerHandoff
