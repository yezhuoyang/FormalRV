import FormalRV.Compile.Artifact.ArtifactSurface

/-!
# Simultaneous call-argument substitution in exported indices

This module defines simultaneous call-argument substitution in exported indices (`raw`, `index`) and the
caller environment extended with the evaluated arguments (`bind`). Arguments, including table bounds, are
evaluated in the caller before the callee formals are installed (`variable_eval`, `raw_eval`, `index_eval`).
Normalization by `ArtifactSurface.foldIndex` is justified by its proved index theorem; this is not a parser or
OCaml refinement claim.
-/

namespace FormalRV.Compile.CallSubstitution

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def raw (args : List (String × IdxExpr)) : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var name => (args.lookup name).getD (.var name)
  | .add a b => .add (raw args a) (raw args b)
  | .sub a b => .sub (raw args a) (raw args b)
  | .mul a b => .mul (raw args a) (raw args b)
  | .pow a b => .pow (raw args a) (raw args b)
  | .div a b => .div (raw args a) (raw args b)
  | .mod a b => .mod (raw args a) (raw args b)
  | .arr name i => .arr name (raw args i)
  | .tableMax name bound => .tableMax name (raw args bound)
  | .ifLt x y a b => .ifLt (raw args x) (raw args y) (raw args a) (raw args b)
  | .recBand lo hi st => .recBand (raw args lo) (raw args hi) (raw args st)

def index (args : List (String × IdxExpr)) (e : IdxExpr) : IdxExpr :=
  ArtifactSurface.foldIndex (raw args e)

def bind (env : Environment) (args : List (String × IdxExpr)) : Environment :=
  { env with vars := args.map (fun (name, e) ↦ (name, env.eval e)) ++ env.vars }

theorem variable_eval (env : Environment) (args : List (String × IdxExpr)) (name : String) :
    (bind env args).eval (.var name) = env.eval ((args.lookup name).getD (.var name)) := by
  induction args with
  | nil => rfl
  | cons item rest ih =>
      obtain ⟨key, e⟩ := item
      by_cases same : key = name
      · subst key
        simp [bind, Environment.eval, nexpr_eval, List.lookup]
      · have different : (name == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
        simpa [bind, Environment.eval, nexpr_eval, List.lookup, different] using! ih

theorem raw_eval (env : Environment) (args : List (String × IdxExpr)) (e : IdxExpr) :
    env.eval (raw args e) = (bind env args).eval e := by
  induction e with
  | var name => exact (variable_eval env args name).symm
  | _ => simp_all [raw, Environment.eval, nexpr_eval, bind]

theorem index_eval (env : Environment) (args : List (String × IdxExpr)) (e : IdxExpr) :
    env.eval (index args e) = (bind env args).eval e := by
  rw [index, Environment.eval, ArtifactSurface.foldIndex_correct]
  exact raw_eval env args e

#verify_clean variable_eval
#verify_clean raw_eval
#verify_clean index_eval

end FormalRV.Compile.CallSubstitution
