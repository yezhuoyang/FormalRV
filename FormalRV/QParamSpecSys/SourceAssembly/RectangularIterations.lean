import FormalRV.QParamSpecSys.SourceAssembly.SourceLoopAssembly

/-! Reindex rectangular loops without enumerating their parameter values. The exact list
identity preserves order and multiplicity, including empty dimensions. It applies equally
to physical operations, ownership regions and whole-call reservation or memory actions.
-/
namespace FormalRV.QParamSpecSys.RectangularIterations
set_option autoImplicit false

theorem flatMap {α : Type} (n m : Nat) (f : Nat → List α) :
    (List.range n).flatMap (fun i ↦ (List.range m).flatMap (fun j ↦ f (i * m + j))) =
      (List.range (n * m)).flatMap f := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ih, Nat.succ_mul, List.range_add,
        List.flatMap_map]

theorem clock (i j m period : Nat) :
    i * (m * period) + j * period = (i * m + j) * period := by
  simp only [Nat.add_mul, Nat.mul_assoc]

theorem flatMap_clock {α : Type} (n m period : Nat) (f : Nat → List α) :
    (List.range n).flatMap (fun i ↦ (List.range m).flatMap
      (fun j ↦ f (i * (m * period) + j * period))) =
      (List.range (n * m)).flatMap (fun k ↦ f (k * period)) := by
  simp only [clock]
  exact flatMap n m (fun k ↦ f (k * period))

#verify_clean flatMap
#verify_clean clock
#verify_clean flatMap_clock
end FormalRV.QParamSpecSys.RectangularIterations
