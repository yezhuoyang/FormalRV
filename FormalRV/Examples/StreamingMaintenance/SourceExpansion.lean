import FormalRV.Examples.StreamingMaintenance.SourceTiming
import FormalRV.QParamSpecSys.Materialize.MaterializeLoopComposition

/-! Exact expansion of the complete parsed nested maintenance source for every round count.
The trace retains closed arithmetic in opcode payloads and addresses, as the materializer does.
This is a source expansion theorem, independent of physical admission. -/
namespace FormalRV.Examples.StreamingMaintenance.SourceExpansion
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open SourceTiming Materialize
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def roundBody (v : Variant) : SysProg := match (output v).body with
  | .forRange _ _ _ _ (.seq (.forRange _ _ _ _ body) (.op _)) => body
  | _ => .skip

def roundOps (v : Variant) (n j r : Nat) : List SysOp :=
  ((leaves v).take 17).map (instantiateOp
    [((SourceTiming.inner v).1, r), ((outer v).1, j), (parameter v, n)]
    (j * (capacity v * 7700 + latency v) + r * 7700))

def batchOps (v : Variant) (n j : Nat) : List SysOp :=
  (List.range (DecodeBatching.size n (capacity v) j)).flatMap (roundOps v n j) ++
    [instantiateOp [((outer v).1, j), (parameter v, n)]
      (j * (capacity v * 7700 + latency v)) (decoder v)]

def trace (v : Variant) (n : Nat) : List SysOp :=
  (List.range (DecodeBatching.jobs n (capacity v))).flatMap (batchOps v n)

theorem shape (v : Variant) :
    (output v).body = .forRange (outer v).1 (outer v).2.1 (outer v).2.2.1 (outer v).2.2.2
      (.seq (.forRange (SourceTiming.inner v).1 (SourceTiming.inner v).2.1
        (SourceTiming.inner v).2.2.1 (SourceTiming.inner v).2.2.2
        (roundBody v)) (.op (decoder v))) := by
  cases v <;> decide +kernel

theorem round_expansion (v : Variant) (n j r : Nat) :
    expand [] [(parameter v, n)] 253 [((SourceTiming.inner v).1, r), ((outer v).1, j)] []
      (j * (capacity v * 7700 + latency v) + r * 7700) (roundBody v) =
        some (roundOps v n j r) := by
  cases v <;> dsimp only [roundBody, roundOps, leaves, SourceTiming.inner, outer, output] <;>
    delta one.program two.program three.program <;>
    simp [FormalRV.Compile.SystemWrapperScope.leaves, loops, expand, opClosed,
      opExprs, kindExprs, siteExprs, recordExprs, exprClosed, bound, parameter]

theorem inner_clocks (v : Variant) (n j : Nat) :
    (SourceTiming.inner v).2.1.eval (envOf [((outer v).1, j), (parameter v, n)]) = 0 ∧
      (SourceTiming.inner v).2.2.1.eval (envOf [((outer v).1, j), (parameter v, n)]) =
        DecodeBatching.size n (capacity v) j ∧
      (SourceTiming.inner v).2.2.2.toNs (envOf [((outer v).1, j), (parameter v, n)]) = 7700 := by
  cases v <;> dsimp only [SourceTiming.inner, outer, output] <;>
    delta one.program two.program three.program <;>
    simp [loops, parameter, capacity, envOf, nexpr_eval, Time.toNs,
      DecodeBatching.size] <;> omega

theorem inner_closed (v : Variant) (n j : Nat) :
    (exprClosed [((outer v).1, j), (parameter v, n)] (SourceTiming.inner v).2.1 &&
      exprClosed [((outer v).1, j), (parameter v, n)] (SourceTiming.inner v).2.2.1 &&
      exprClosed [((outer v).1, j), (parameter v, n)] (SourceTiming.inner v).2.2.2.value) = true ∧
    opClosed [((outer v).1, j), (parameter v, n)] (decoder v) = true := by
  cases v <;> dsimp only [SourceTiming.inner, outer, decoder, leaves, output] <;>
    delta one.program two.program three.program <;>
    simp [FormalRV.Compile.SystemWrapperScope.leaves, loops, opClosed, opExprs,
      kindExprs, siteExprs, recordExprs, exprClosed, bound, parameter]

theorem batch_expansion (v : Variant) (n j : Nat) :
    expand [] [(parameter v, n)] 255 [((outer v).1, j)] []
      (j * (capacity v * 7700 + latency v))
      (.seq (.forRange (SourceTiming.inner v).1 (SourceTiming.inner v).2.1
        (SourceTiming.inner v).2.2.1 (SourceTiming.inner v).2.2.2
        (roundBody v)) (.op (decoder v))) = some (batchOps v n j) := by
  have clocks := inner_clocks v n j
  have closed := inner_closed v n j
  have rounds := expand_loop_of_trips [] [(parameter v, n)] [((outer v).1, j)] []
    (j * (capacity v * 7700 + latency v)) 253 (SourceTiming.inner v).1 (SourceTiming.inner v).2.1
    (SourceTiming.inner v).2.2.1 (SourceTiming.inner v).2.2.2
    (roundBody v) (roundOps v n j) closed.1
    (fun r _ ↦ by simpa only [List.cons_append, List.nil_append, clocks.1,
      clocks.2.2, Nat.zero_add] using round_expansion v n j r)
  simp only [List.cons_append, List.nil_append, clocks.1, clocks.2.1,
    Nat.sub_zero] at rounds
  rw [expand, rounds]
  rw [expand]
  simp only [List.cons_append, List.nil_append, closed.2, ↓reduceIte,
    Option.bind_some, batchOps]
  rfl

theorem outer_clocks (v : Variant) (n : Nat) :
    (outer v).2.1.eval (envOf [(parameter v, n)]) = 0 ∧
      (outer v).2.2.1.eval (envOf [(parameter v, n)]) =
        DecodeBatching.jobs n (capacity v) ∧
      (outer v).2.2.2.toNs (envOf [(parameter v, n)]) = capacity v * 7700 + latency v ∧
      (exprClosed [(parameter v, n)] (outer v).2.1 &&
        exprClosed [(parameter v, n)] (outer v).2.2.1 &&
        exprClosed [(parameter v, n)] (outer v).2.2.2.value) = true := by
  cases v <;> dsimp only [outer, output] <;>
    delta one.program two.program three.program <;>
    simp [loops, parameter, capacity, latency, envOf, nexpr_eval, Time.toNs,
      exprClosed, bound, DecodeBatching.jobs] <;> split <;> omega

theorem every_count (v : Variant) (n : Nat) :
    materialize 256 [(parameter v, n)] [] (output v).body = some (trace v n) := by
  have clocks := outer_clocks v n
  have batches := expand_loop_of_trips [] [(parameter v, n)] [] [] 0 255
    (outer v).1 (outer v).2.1 (outer v).2.2.1 (outer v).2.2.2
    (.seq (.forRange (SourceTiming.inner v).1 (SourceTiming.inner v).2.1
      (SourceTiming.inner v).2.2.1 (SourceTiming.inner v).2.2.2
      (roundBody v)) (.op (decoder v))) (batchOps v n) clocks.2.2.2
    (fun j _ ↦ by simpa only [List.nil_append, clocks.1, clocks.2.2.1, Nat.zero_add]
      using batch_expansion v n j)
  simp only [List.nil_append, clocks.1, clocks.2.1, Nat.sub_zero] at batches
  have declarations : declarationsOK [(parameter v, n)] [] = true := by
    cases v <;> rfl
  rw [materialize, declarations, if_pos rfl, shape]
  exact batches

#verify_clean shape
#verify_clean round_expansion
#verify_clean inner_clocks
#verify_clean inner_closed
#verify_clean batch_expansion
#verify_clean outer_clocks
#verify_clean every_count
end FormalRV.Examples.StreamingMaintenance.SourceExpansion
