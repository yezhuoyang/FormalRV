import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedComposition

/-!
# The source modular-exponentiation loop as a data fold

This module states the source modular-exponentiation loop with alternating arithmetic registers: the
source alternates the roles of its two registers (`activeBase`, `activeBase_cases`), and each
multiplication's exact data action is defined only by the two proved source-pass folds
(`multiplicationAction`). It proves that the multiplication and the whole arithmetic fold preserve the
wires outside the two data words (`multiplicationAction_off`, `modexp_fold_off`).
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedModExp

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf bandOf_append)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open HoareLoadedArithmetic HoareLoadedLoop HoareLoadedPass HoareLoadedComposition
open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (gModExpIdealLoaded_defines gMultiplicationRwLoaded_defines meBody maStride)

/-- The source alternates the roles of its two arithmetic registers. -/
def activeBase (pb wb m : Nat) : Nat := pb + (m % 2) * (wb - pb)

theorem activeBase_cases (pb wb m : Nat) (h : pb ≤ wb) :
    (activeBase pb wb m = pb ∧ activeBase pb wb (m + 1) = wb) ∨
    (activeBase pb wb m = wb ∧ activeBase pb wb (m + 1) = pb) := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm with hm | hm
  · left
    have hn : (m + 1) % 2 = 1 := by omega
    simp only [activeBase, hm, hn, Nat.zero_mul, Nat.one_mul, Nat.add_zero,
      Nat.add_sub_of_le h, and_self]
  · right
    have hn : (m + 1) % 2 = 0 := by omega
    simp only [activeBase, hm, hn, Nat.zero_mul, Nat.one_mul, Nat.add_zero,
      Nat.add_sub_of_le h, and_self]

/-- Exact data action, defined only by the two proved source-pass folds. -/
def multiplicationAction (we wm n pb wb eb m count ts : Nat) (T : Nat → Nat)
    (f : Nat → Bool) : Nat → Bool :=
  (List.range count).foldl
    (fun g k => loadedAddAction we wm n (eb + m * we)
      (activeBase pb wb (m + 1) + k * wm) (activeBase pb wb m)
      (((2 * m + 1) * count + k) * ts) T g)
    ((List.range count).foldl
      (fun g k => loadedAddAction we wm n (eb + m * we)
        (activeBase pb wb m + k * wm) (activeBase pb wb (m + 1))
        (((2 * m + 0) * count + k) * ts) T g) f)

theorem multiplicationAction_off (we wm n pb wb eb m count ts q : Nat)
    (T : Nat → Nat) (horder : pb ≤ wb)
    (hp : ¬ (pb ≤ q ∧ q < pb + n)) (hw : ¬ (wb ≤ q ∧ q < wb + n))
    (f : Nat → Bool) : multiplicationAction we wm n pb wb eb m count ts T f q = f q := by
  unfold multiplicationAction
  have hb := activeBase_cases pb wb m horder
  rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht]
  · rw [pass_fold_off we wm n _ wb pb _ T _ q hp count,
      pass_fold_off we wm n _ pb wb _ T _ q hw count]
  · rw [pass_fold_off we wm n _ pb wb _ T _ q hw count,
      pass_fold_off we wm n _ wb pb _ T _ q hp count]

/-- The entire arithmetic fold preserves wires outside the two data words. This
is the cleanup/frame fact needed when composing preparation and readout. -/
theorem modexp_fold_off (we wm n pb wb eb count ts q mults : Nat)
    (T : Nat → Nat) (horder : pb ≤ wb)
    (hp : ¬ (pb ≤ q ∧ q < pb + n)) (hw : ¬ (wb ≤ q ∧ q < wb + n))
    (f : Nat → Bool) :
    ((List.range mults).foldl
      (fun g m => multiplicationAction we wm n pb wb eb m count ts T g) f) q = f q := by
  induction mults with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [multiplicationAction_off we wm n pb wb eb m count ts q T horder hp hw]
    exact ih

#verify_clean activeBase_cases
#verify_clean multiplicationAction_off
#verify_clean modexp_fold_off

end FormalRV.Audit.GidneyEkera2021.HoareLoadedModExp
