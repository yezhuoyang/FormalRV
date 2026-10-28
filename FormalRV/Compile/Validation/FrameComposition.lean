import FormalRV.Compile.Validation.CallFrame

/-!
# Composition of nested gadget call frames

This module proves that nested gadget frames compose independently in each virtual resource namespace.
`combine` composes two frames and is `associative`, and `classical`, `physical`, `records`, `factor` and
`target` show that applying the combined frame equals applying both. Data factors retain their explicit
data-base argument; only the logical-ancilla family is shifted.
-/

namespace FormalRV.Compile.FrameComposition

open ValidationTraversal TranslationValidation
open FormalRV.QParamQEC.Syntax

def combine (outer inner : CallFrame) : CallFrame :=
  ⟨outer.physical + inner.physical, outer.logical + inner.logical,
    outer.syndrome + inner.syndrome, outer.record + inner.record⟩

theorem associative (a b c : CallFrame) : combine a (combine b c) = combine (combine a b) c := by
  cases a; cases b; cases c
  simp [combine, Nat.add_assoc]

theorem classical (outer inner : CallFrame) (reg : CReg) :
    (combine outer inner).classical reg = outer.classical reg + inner.classical reg := by
  cases reg <;> rfl

theorem physical (outer inner : CallFrame) (band : Band) (env : Environment) :
    (offsetBand outer.physical (offsetBand inner.physical band)).at env =
      (offsetBand (combine outer inner).physical band).at env :=
  offsetBand_compose_at _ _ _ _

theorem records (outer inner : CallFrame) (reg : CReg) (band : Band) (env : Environment) :
    (offsetBand (outer.classical reg) (offsetBand (inner.classical reg) band)).at env =
      (offsetBand ((combine outer inner).classical reg) band).at env := by
  rw [classical]
  exact offsetBand_compose_at _ _ _ _

theorem factor (outer inner : CallFrame) (family : String) (f : LFactor) (env : Environment) :
    groundFactor env (outer.factor family (inner.factor family f)) =
      groundFactor env ((combine outer inner).factor family f) := by
  by_cases h : f.lfam = family
  · simp [CallFrame.factor, h, groundFactor, Environment.eval,
      nexpr_eval, combine, Nat.add_assoc]
  · simp [CallFrame.factor, h]

theorem target (outer inner : CallFrame) (family : String) (fs : LTarget) (env : Environment) :
    groundTarget env (outer.target family (inner.target family fs)) =
      groundTarget env ((combine outer inner).target family fs) := by
  simp only [groundTarget, CallFrame.target, List.map_map, Function.comp_def]
  exact List.map_congr_left (fun f _ ↦ factor outer inner family f env)

#verify_clean associative
#verify_clean classical
#verify_clean physical
#verify_clean records
#verify_clean factor
#verify_clean target

end FormalRV.Compile.FrameComposition
