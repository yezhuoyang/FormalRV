import FormalRV.Compile.Lowering.Resources.AffinePlacement

/-!
# Natural-number source index translation

This module defines the natural-number index translation used by R1: `lower` translates a source
`GExpr` into an `IdxExpr`, and `choose` is its arithmetic encoding of conditional indices
(`choose_eval`). `sound` proves that a successful translation evaluates to the source value. Runtime
record values are refused as static resource indices.
-/

namespace FormalRV.Compile.SourceIndex

open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QEC.Parametric (IdxExpr)

def choose (x y a b : IdxExpr) : IdxExpr :=
  let guard := IdxExpr.sub (.lit 1) (.sub (.lit 1) (.sub y x))
  .add (.mul guard a) (.mul (.sub (.lit 1) guard) b)

def lower : GExpr → Option IdxExpr
  | .var name => some (.var name)
  | .lit n => some (.lit n)
  | .add a b => do return .add (← lower a) (← lower b)
  | .sub a b => do return .sub (← lower a) (← lower b)
  | .mul a b => do return .mul (← lower a) (← lower b)
  | .div a b => do return .div (← lower a) (← lower b)
  | .pow a b => do return .pow (← lower a) (← lower b)
  | .mod a b => do return .mod (← lower a) (← lower b)
  | .idx name i => do return .arr name (← lower i)
  | .tableMax name i => do return .tableMax name (← lower i)
  | .ifLt x y a b => do return choose (← lower x) (← lower y) (← lower a) (← lower b)
  | .recBand _ _ _ => none

theorem choose_eval (vars : String → Nat) (arrays : ArrEnv) (x y a b : IdxExpr) :
    (choose x y a b).eval vars arrays =
      if x.eval vars arrays < y.eval vars arrays then a.eval vars arrays
      else b.eval vars arrays := by
  simp only [choose, nexpr_eval]
  split <;> rename_i h
  · have g : 1 - (1 - (y.eval vars arrays - x.eval vars arrays)) = 1 := by omega
    rw [g]
    simp
  · have g : 1 - (1 - (y.eval vars arrays - x.eval vars arrays)) = 0 := by omega
    rw [g]
    simp

theorem sound (source : GExpr) (target : IdxExpr) (vars : VarEnv) (arrays : ArrEnv)
    (accepted : lower source = some target) :
    source.eval vars arrays = target.eval
      (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0) arrays := by
  induction source generalizing target with
  | lit n | var n => cases Option.some.inj accepted; rfl
  | recBand lo hi stride => cases accepted
  | idx name index ih =>
      cases he : lower index with
      | none => simp [lower, he] at accepted
      | some result =>
          simp [lower, he] at accepted
          subst target
          simp only [nexpr_eval, ih result he]
          cases arrays.find? (fun pair ↦ pair.1 == name) <;> simp
  | tableMax name index ih =>
      cases he : lower index with
      | none => simp [lower, he] at accepted
      | some result =>
          simp [lower, he] at accepted
          subst target
          simp only [nexpr_eval, ih result he]
          -- the program layer spells the table as `tableOf` (a `match` on the lookup), the `.qec`
          -- layer as the lookup's `getD`: split the lookup and both reduce to the same table
          cases h : arrays.find? (fun pair ↦ pair.1 == name) <;> simp [FormalRV.Symbolic.tableOf, h]
  | add a b ia ib | sub a b ia ib | mul a b ia ib
  | pow a b ia ib | div a b ia ib | mod a b ia ib =>
      cases ha : lower a with
      | none => simp [lower, ha] at accepted
      | some left =>
          cases hb : lower b with
          | none => simp [lower, ha, hb] at accepted
          | some right =>
              simp [lower, ha, hb] at accepted
              subst target
              simp only [nexpr_eval, ia left ha, ib right hb]
  | ifLt x y a b ix iy ia ib =>
      cases hx : lower x <;> cases hy : lower y <;>
        cases ha : lower a <;> cases hb : lower b <;>
        simp [lower, hx, hy, ha, hb] at accepted
      case some.some.some.some tx ty ta tb =>
        subst target
        simp only [choose_eval, nexpr_eval, ix tx hx, iy ty hy, ia ta ha, ib tb hb]

#verify_clean choose_eval
#verify_clean sound

end FormalRV.Compile.SourceIndex
