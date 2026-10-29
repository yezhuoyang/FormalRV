import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4LoopLabels
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepComposition
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopLowering

/-!
# Discarded-record bounds and per-iteration layout of the fourth loop

This module gives the discarded-record bounds and the per-iteration layout: `discard` is the discarded record
set with `discard_bounds`, and `step_layout` the step's layout. `trunc_pos` takes `0 < trunc` from the caller,
since the arithmetic guard allows `trunc = 0`. It contains no proof that uses callee-body locality, and none
of the claims that depended on such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopCoherent

open HoareDlogTables (Tables)

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gL4Req gL4StepReq)
open HoareLoop4Admission (stepValues stepCtx step_values stepSize LoopGuard step_guard_of_loop)
open HoareLoop4StepCells (fuel Layout)
open HoareLoop4Family (Index indices mem_indices)
open HoareLoop4LoopLabels (accumulator label canon canon_mem inputLabel_canon outputLabel_canon)
open HoareLoop4StepRecordConsume (records records_mem row_on_records)
open HoareLoop4LoopLowering (command stepCmd)
open HoareLoop4LoopAdmission (guard_of_requires step_requires_at_amplitude)

def discard (v : String → Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => records (stepValues v j 0) ++ discard v j

/-- `0 < trunc` is not part of the arithmetic guard (`Mtrunc(modN, shT) ≤ trunc` allows `0`); the
caller supplies it from the comparison clause (`HoareLoop4LoopAdmission.trunc_pos_of_requires`). -/
theorem trunc_pos (v : String → Nat) (_h : LoopGuard v) (hp : 0 < v "trunc") : 0 < v "trunc" :=
  hp

theorem step_layout (v : String → Nat) (h : LoopGuard v) (hp : 0 < v "trunc") (j : Nat)
    (hj : j < v "W4") : Layout (stepValues v j 0) :=
  HoareLoop4StepCells.layout _ (step_guard_of_loop v j 0 h hj hp)

theorem discard_bounds (v : String → Nat) (h : LoopGuard v) (hp : 0 < v "trunc") :
    ∀ j, j ≤ v "W4" → ∀ q ∈ discard v j,
      v "cb" ≤ q ∧ q < v "cb" + j * stepSize v ∧ q < v "dim"
  | 0, _, q, hq => by simp [discard] at hq
  | j + 1, hj, q, hq => by
    rw [discard, List.mem_append] at hq
    rcases hq with hn | ho
    · have hl := step_layout v h hp j (by omega)
      obtain ⟨hlo, hhi⟩ := (records_mem _ hl q).mp hn
      have hfit := hl.band_dim
      change v "cb" + j * stepSize v ≤ q at hlo
      change q < v "cb" + j * stepSize v + stepSize v at hhi
      change v "cb" + j * stepSize v + stepSize v ≤ v "dim" at hfit
      rw [Nat.succ_mul]
      omega
    · obtain ⟨hlo, hhi, hfit⟩ := discard_bounds v h hp j (by omega) q ho
      rw [Nat.succ_mul]
      omega


#verify_clean discard_bounds

end FormalRV.Audit.Gidney2025.HoareLoop4LoopCoherent
