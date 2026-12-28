import FormalRV.Compile.Lowering.Resources.BoundInterval

/-!
# Certified symbolic bound walk

This module gives executable certified interval analysis for all cases of the R1 symbolic bound walk
(`walk`, `generate`, `boundOver`). Each recursive result carries lexical freedom and the interval
law for every valuation (`sound`, `independent_bound`, `reservation`), and unsupported exponent
combinations and captured endpoints are explicit refusals.
-/

namespace FormalRV.Compile.SymbolicBoundWalk

open FormalRV.Core
open FormalRV.QEC.Parametric (IdxExpr)
open IndexScope BoundInterval

def walk (v : String) (lo hi : IdxExpr)
    (hl : absent v lo = true) (hh : absent v hi = true) :
    (x : IdxExpr) → Option (Certificate v lo hi x)
  | .lit n => some (unchanged (.lit n) rfl)
  | .var name =>
    if equal : name = v then by subst name; exact some (boundVariable hl hh)
    else some (unchanged (.var name) (by simp [absent, equal]))
  | .add a b => do
    let c ← walk v lo hi hl hh a
    let d ← walk v lo hi hl hh b
    return add c d
  | .mul a b => do
    let c ← walk v lo hi hl hh a
    let d ← walk v lo hi hl hh b
    return mul c d
  | .sub a b => do
    let c ← walk v lo hi hl hh a
    let d ← walk v lo hi hl hh b
    return sub c d
  | .div a b => do
    let c ← walk v lo hi hl hh a
    let d ← walk v lo hi hl hh b
    match literal : ArtifactSurface.foldIndex d.lower with
    | .lit k =>
      if positive : 0 < k then return divPositive c d k literal positive
      else return divLoose c b
    | _ => return divLoose c b
  | .pow a b =>
    if free : absent v (.pow a b) = true then some (unchanged _ free)
    else if free : absent v b = true then
      (walk v lo hi hl hh a).map (fun c ↦ powBase c b free)
    else match a with
      | .lit k => if positive : 0 < k then
          (walk v lo hi hl hh b).map (powExponent k positive)
        else none
      | _ => none
  | .mod a b =>
    if free : absent v (.mod a b) = true then some (unchanged _ free)
    else
      let dividend := walk v lo hi hl hh a
      if free : absent v b = true then
        match literal : ArtifactSurface.foldIndex b with
        | .lit k => if positive : 0 < k then some (modPositive a b free k literal positive)
          else dividend.map (fun c ↦ modSymbolic c b free)
        | _ => dividend.map (fun c ↦ modSymbolic c b free)
      else dividend.map (fun c ↦ modDividend c b)
  | .arr name a =>
    if free : absent v a = true then some (unchanged _ free)
    else (walk v lo hi hl hh a).map (array name)
  | .tableMax name a =>
    if free : absent v a = true then some (unchanged _ free)
    else (walk v lo hi hl hh a).map (maximum name)
  | .ifLt x y a b =>
    if free : absent v (.ifLt x y a b) = true then some (unchanged _ free) else none
  | .recBand lo' hi' st =>
    if free : absent v (.recBand lo' hi' st) = true then some (unchanged _ free) else none

def foldUpper (c : Certificate v lo hi x) : Certificate v lo hi x where
  lower := c.lower
  upper := ArtifactSurface.foldIndex c.upper
  lower_free := c.lower_free
  upper_free := BoundNormalization.fold_free v c.upper c.upper_free
  bounds := by
    intro env arrays i hl hh
    simpa only [ArtifactSurface.foldIndex_correct] using c.bounds env arrays i hl hh

def generate (v : String) (lo hi x : IdxExpr) : Option (Certificate v lo hi x) :=
  if free : absent v x = true then some (unchanged x free)
  else if hl : absent v lo = true then
    if hh : absent v hi = true then (walk v lo hi hl hh x).map foldUpper else none
  else none

def boundOver (v : String) (lo hi x : IdxExpr) : Option IdxExpr :=
  (generate v lo hi x).map Certificate.upper

/-- Acceptance of the complete walk implies both binder freedom and a bound at every trip.
The premise is one computable result, not a supplied semantic envelope. -/
theorem sound (v : String) (lo hi x upper : IdxExpr)
    (accepted : boundOver v lo hi x = some upper) :
    absent v upper = true ∧ ∀ env arrays i,
      lo.eval env arrays ≤ i → i < hi.eval env arrays →
      x.eval (Symbolic.Env.update env v i) arrays ≤ upper.eval env arrays := by
  obtain ⟨c, _, equal⟩ := Option.map_eq_some_iff.mp accepted
  subst upper
  exact ⟨c.upper_free, fun env arrays i hl hh ↦ (c.bounds env arrays i hl hh).2⟩

theorem independent_bound (accepted : boundOver v lo hi x = some upper)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i j : Nat) :
    upper.eval (Symbolic.Env.update env v i) arrays = upper.eval (Symbolic.Env.update env v j)
    arrays :=
  IndexScope.invariant v upper (sound v lo hi x upper accepted).1 env arrays i j

/-- All emitted per-trip reservations fit the slot computed by a successful symbolic walk. -/
theorem reservation (accepted : boundOver v lo hi x = some upper)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i : Nat)
    (inside : i < hi.eval env arrays - lo.eval env arrays) (base : Nat) :
    (ResourcePitch.band base (upper.eval env arrays) i
      (0, x.eval (Symbolic.Env.update env v (lo.eval env arrays + i)) arrays)).2 ≤
        base + (hi.eval env arrays - lo.eval env arrays) * upper.eval env arrays :=
  ResourcePitch.bounded inside ((sound v lo hi x upper accepted).2 env arrays _
    (by omega) (by omega))

#verify_clean walk
#verify_clean generate
#verify_clean sound
#verify_clean independent_bound
#verify_clean reservation

end FormalRV.Compile.SymbolicBoundWalk
