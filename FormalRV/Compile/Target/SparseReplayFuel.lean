import FormalRV.Compile.Target.SparseReplayCoverage
import FormalRV.Compile.Source.SourceFuel

/-!
# Accepted sparse replay excludes exhausted source calls

This module proves that accepted replay excludes exhausted source calls even underneath runtime
guards, for one matched atom (`atom`) and for a whole sparse replay derivation (`replay`). Nonempty
input cursors are essential: an empty pointwise leaf relation proves nothing.
-/

namespace FormalRV.Compile.SparseReplayFuel

open FormalRV.QParamPPM

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atom (matched : PreparationMatch.Atom code decls before source target after) :
    SourceFuel.ready source = true := by
  cases matched with
  | ordinary matched => cases matched <;> rfl
  | preparation => rfl

theorem replay (d : SparseReplay.Derivation code decls before source target after)
    (nonempty : before ≠ []) : SourceFuel.ready source = true := by
  induction d with
  | skip => rfl
  | leaf matched =>
      rename_i source target after inputs
      cases inputs with
      | nil => contradiction
      | cons first rest =>
          cases matched with
          | cons head tail => exact atom head
  | seq first second ihFirst ihSecond =>
      simp only [SourceFuel.ready, ihFirst nonempty,
        ihSecond (first.nonempty nonempty), Bool.and_self]
  | guard inside selected ih => exact ih nonempty

#verify_clean atom
#verify_clean replay

end FormalRV.Compile.SparseReplayFuel
