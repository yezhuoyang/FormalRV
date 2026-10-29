import FormalRV.QParamQEC.TableMax

/-!
# Lexical binder independence of QEC indices

This module defines `absent`, an executable check that a binder does not occur in a QEC index expression,
including inside table maxima. `independent` and `invariant` prove that an index free of a binder evaluates to
the same value whatever that binder is bound to (`bind`), so a loop pitch free of its own binder discharges
the semantic invariance premise. `maximum_free` and `generated_table_bound_free` cover table maxima, and
`nested_capture_refused` shows a table bound that captures the binder is rejected.
-/

namespace FormalRV.Compile.IndexScope

open FormalRV.QEC.Parametric (IdxExpr)

def absent (binder : String) : IdxExpr → Bool
  | .lit _ => true
  | .var name => name != binder
  | .add a b | .sub a b | .mul a b | .pow a b | .div a b | .mod a b =>
      absent binder a && absent binder b
  | .arr _ index | .tableMax _ index => absent binder index
  | .ifLt x y a b => absent binder x && absent binder y && absent binder a && absent binder b
  | .recBand lo hi st => absent binder lo && absent binder hi && absent binder st

def bind (env : String → Nat) (binder : String) (value : Nat) : String → Nat :=
  fun name ↦ if name = binder then value else env name

theorem independent (binder : String) (e : IdxExpr) (free : absent binder e = true)
    (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) (value : Nat) :
    e.eval (bind env binder value) arrays = e.eval env arrays := by
  induction e <;> simp_all [absent, nexpr_eval, bind]

theorem invariant (binder : String) (e : IdxExpr) (free : absent binder e = true)
    (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) (first second : Nat) :
    e.eval (bind env binder first) arrays = e.eval (bind env binder second) arrays := by
  rw [independent binder e free, independent binder e free]

theorem maximum_free (binder table : String) (bound : IdxExpr) :
    absent binder (.tableMax table bound) = absent binder bound := rfl

theorem generated_table_bound_free (binder table : String) (upper : IdxExpr)
    (free : absent binder upper = true) :
    absent binder (.tableMax table (.add upper (.lit 1))) = true := by
  simpa [absent] using free

theorem nested_capture_refused :
    absent "i" (.tableMax "anc" (.add (.var "i") (.lit 1))) = false := by decide +kernel

#verify_clean independent
#verify_clean invariant
#verify_clean maximum_free
#verify_clean generated_table_bound_free
#verify_clean nested_capture_refused

end FormalRV.Compile.IndexScope
