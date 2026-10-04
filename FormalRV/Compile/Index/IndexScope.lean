import FormalRV.QParamQEC.TableMax

/-! Lexical invariance of QEC indices, including table maxima. A loop pitch must be free of
its own binder; this executable syntax predicate discharges the semantic invariance premise. -/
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
    (env : String → Nat) (arrays : IdxExpr.IdxArrEnv) (value : Nat) :
    e.eval (bind env binder value) arrays = e.eval env arrays := by
  induction e <;> simp_all [absent, nexpr_eval, bind]

theorem invariant (binder : String) (e : IdxExpr) (free : absent binder e = true)
    (env : String → Nat) (arrays : IdxExpr.IdxArrEnv) (first second : Nat) :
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
