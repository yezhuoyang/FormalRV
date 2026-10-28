import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedPass

/-!
# Folds of the loaded-cell action outside the target

The source multiplication passes are folds of the loaded-cell action `loadedAddAction`. This module
proves `pass_fold_off`: such a fold leaves every wire outside the target register unchanged.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf bandOf_append)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open HoareLoadedArithmetic HoareLoadedLoop HoareLoadedPass
open FormalRV.Audit.GidneyEkera2021.ResourceProof (gMultiplicationRwLoaded_defines mrwBody maStride)

/-- A pass preserves every bit outside its accumulator, independently of its table. -/
theorem pass_fold_off (we wm n es src rb : Nat) (off : Nat → Nat) (T : Nat → Nat)
    (f : Nat → Bool) (q : Nat) (hq : ¬ (rb ≤ q ∧ q < rb + n)) (count : Nat) :
    ((List.range count).foldl
      (fun g k => loadedAddAction we wm n es (src + k * wm) rb (off k) T g) f) q = f q := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [show ∀ g, loadedAddAction we wm n es (src + count * wm) rb (off count) T g q = g q
        from fun _ => if_neg hq]
      exact ih

#verify_clean pass_fold_off

end FormalRV.Audit.GidneyEkera2021.HoareLoadedComposition
