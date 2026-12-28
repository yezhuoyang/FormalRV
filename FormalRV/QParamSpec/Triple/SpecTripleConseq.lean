import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# Rule of consequence for spec triples

This module proves the rule of consequence on the postcondition side of `specTriple`, which lets two
gadget specs chain when the first's postcondition implies the second's precondition rather than
equalling it. `postHolds` and `runPost` name the postcondition side, `specTriple_eq_runPost`
restates `specTriple` through them, and `SpecTriple.weakenPost` is the rule.

Hoare logic sequences `{P} A {Q}` and `{P'} B {R}` into `{P} A ⨾ B {R}` given `Q ⟹ P'`; the middle
premise is an implication, not textual equality. The sequence rules `SpecTriple.seqBlind` and
`SpecTriple.seqFull` (`QParamCompose.lean`) instead demand `hmid : B1.ensures = B2.assumes`, so two
blocks that say the same thing in different words do not chain by them alone.

## Use

To chain gadget `A` into gadget `B`: prove A's row (`specTriple`), weaken it with `weakenPost` along
`PostA ⟹ PreB` to a row whose `ensures` is `B.assumes`, then apply `seqBlind` with B's row, where
`hmid` is now `rfl`. A loop is the same rule with an invariant: prove the cell row parametrically in
the trip index and weaken it to the invariant.

## Scope

The frame side condition is not removed: `seqBlind` still asks `hblind`, that the second command
cannot see what the middle assertion forgets. That is the cost of composing at a partial assertion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1  The postcondition side of `specTriple`, named. -/

/-- **What it means for a state to satisfy A block's `ensures`.**

Exactly `specTriple`'s inner `match`, lifted out so an implication between two postconditions can be
stated.  Both arms are kept — a bare writer stabilises the state on its band, a general ket
stabilises it after forgetting the wires it does not name.  Collapsing them would silently
strengthen every phase/Σ row in the corpus.

Two scrutinees, mirroring `specTriple`.  The `ensures` branch's state depends on the `assumes`,
so the shapes must match syntactically or nothing applies without a manual iota step. -/
noncomputable def postHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a e : Option Assertion) (ρ : DensityMat dim) : Prop :=
  match a, e with
  | some _, some post =>
      match Assertion.asWriter post with
      | some w => satisfiesWriter de fuel c dim w ρ
      | none   => satisfiesKetStab de fuel c dim post.ket ρ
  | _, _ => False

/-- **The same thing, with the run state computed inside.**

This is what makes the rule provable.  `specTriple`'s body is not of the form `P c'` for any `P`
one can write down outside it: the state the postcondition is checked on is built from the
`assumes` inside the match.  So `underBinders_mp1`'s `P`/`R` cannot be left to unification — Lean
then has to unfold `specTriple` to find them, and that is the 200 000-heartbeat `whnf`.  Naming the
whole body lets both be supplied explicitly, and the proof becomes a one-liner. -/
noncomputable def runPost (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a e : Option Assertion) (C : BaseCom dim) : Prop :=
  match a, e with
  | some pre, some post =>
      let ρin := Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ
      match Assertion.asWriter post with
      | some w => satisfiesWriter de fuel c dim w (c_eval C ρin)
      | none   => satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)
  | _, _ => False

/-- `specTriple` is `underBinders` of `runPost` — definitionally.  The rule below rests on this,
    and it is `rfl`, so the two are the same proposition and not merely analogous. -/
theorem specTriple_eq_runPost (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) :
    specTriple b de fuel c dim C
      = underBinders de fuel b.binders c (fun c' => runPost de fuel c' dim b.assumes b.ensures C) :=
  rfl

/-! ## §2  The rule. -/

/-- **Weaken the postcondition — the missing inference rule.**

`{P} C {Q}` and `Q ⟹ Q'` give `{P} C {Q'}`.

The block is `{ B with ensures := e }`, not an arbitrary `B'` plus equations.  Spelling it this
way makes `binders` and `assumes` agree by construction, so the proof needs no rewriting and no
unfolding of `specTriple` — which is what made the equation-hypothesis version churn past 200 000
heartbeats.  Same rule, disciplined spelling.

The implication is quantified over the context as well as the state: the conclusion lives under
the block's `∀` prefix and is evaluated in an extended `Ctx`.  An implication fixed at the outer `c`
would be a statement about a different context — the trap `seqWriter`'s `hpres` also documents. -/
theorem SpecTriple.weakenPost {B : SpecBlock} {e : Option Assertion} {de : DefEnv} {fuel : Nat}
    {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (himp : ∀ (c' : Ctx),
      runPost de fuel c' dim B.assumes B.ensures C →
      runPost de fuel c' dim B.assumes e C)
    (h : specTriple B de fuel c dim C) :
    specTriple { B with ensures := e } de fuel c dim C :=
  -- `P` and `R` supplied explicitly; leaving them to unification is what forced the unfold.
  underBinders_mp1 de fuel B.binders c
    (fun c' => runPost de fuel c' dim B.assumes B.ensures C)
    (fun c' => runPost de fuel c' dim B.assumes e C)
    himp h

end FormalRV.QParamSpec.QParamSpec.Meaning
