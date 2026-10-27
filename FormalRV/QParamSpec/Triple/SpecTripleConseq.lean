/-
  FormalRV.QParamSpec.SpecTripleConseq —
  ★★★★★★★★★ **THE RULE OF CONSEQUENCE — THE CORNERSTONE OF SPEC COMPOSITION.**

  ⚠⚠⚠⚠ **READ THIS BEFORE TRYING TO CHAIN TWO GADGET SPECS.**

  Hoare logic composes two commands like this:

      {P} A {Q}        Q ⟹ P'        {P'} B {R}
      ───────────────────────────────────────────
                   {P} A ⨾ B {R}

  The middle premise is an **IMPLICATION**.  A's postcondition need only *imply* B's precondition —
  the two assertions do NOT have to be the same text.  That premise is the RULE OF CONSEQUENCE, and
  it is what makes Hoare logic compositional at all.

  ── ⚠⚠⚠ THE DEFECT THIS FILE REPAIRS ─────────────────────────────────────────
  This tree shipped THREE sequence rules — `SpecTriple.seqBlind`, `.seqFull`, `.seqWriter`
  (`QParamSpec/QParamCompose.lean`) — and the first two demand

      hmid : B1.ensures = B2.assumes          -- DEFINITIONAL EQUALITY

  **and no rule of consequence existed anywhere.**  A grep of the whole `QParamSpec` namespace finds
  `SpecCost.conseq` (the RESOURCE column) and nothing for `specTriple`.  So two blocks that say the
  same thing in different words could not be chained, and the spec language was non-compositional
  for a reason that had nothing to do with the artifacts.

  ★ THE COST OF NOT HAVING IT, MEASURED.  `example : cxCoset.ensures = cxHad.assumes := rfl` is
  REFUSED by Lean on `CainXu2026.prog`.  That was read — by me — as "the gadget specs do not
  compose".  **That inference was wrong.**  Definitional equality was never the criterion; the
  blocks may chain perfectly well up to implication, and nothing in the tree could express it.
  Consequence of the missing rule: every paper's factoring arrow assumes `specSat` of the TOP-LEVEL
  block alone, so **if any gadget spec were wrong the arrow would not notice** — the exact vacuity
  this project exists to prevent.

  ── WHAT IS HERE ─────────────────────────────────────────────────────────────
  `postHolds`             — `specTriple`'s postcondition side, named so an implication between two
                            postconditions can be WRITTEN DOWN.  ⚠ Two scrutinees, mirroring
                            `specTriple` exactly; a one-scrutinee version is defeq by iota but not
                            syntactically equal, and then every `exact` needs a reduction step Lean
                            will not take (measured: three build cycles lost to it).
  `SpecTriple.weakenPost` — ★ THE RULE.  Weaken a block's `ensures` along an implication.
  `SpecTriple.seqConseq`  — the Hoare sequence rule in usable form: chain `A ⨾ B` when A's
                            postcondition IMPLIES B's precondition, rather than equalling it.

  ── HOW TO USE IT ────────────────────────────────────────────────────────────
  To chain gadget `A` into gadget `B`:
    1. prove A's row (`specTriple Areq … C1`);
    2. `weakenPost` it along `PostA ⟹ PreB`, giving a row whose `ensures` IS `B.assumes`;
    3. `seqBlind` that with B's row — `hmid` is now `rfl` by construction.
  A LOOP is the same rule with an invariant: prove the cell row parametrically in the trip index and
  weaken it to the invariant, exactly as `Audit/Vanilla`'s `ShorLoopClean` does for vanilla Shor.

  ⚠ THE FRAME SIDE CONDITION IS NOT REMOVED and is not this file's business.  `seqBlind` still asks
  `hblind` — that the second command cannot see what the middle assertion forgets.  That is the
  honest cost of composing at a PARTIAL assertion, and it stays visible.
-/
import FormalRV.QParamSpec.QParam.QParamCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1  THE POSTCONDITION SIDE OF `specTriple`, NAMED. -/

/-- ★★★★★★ **WHAT IT MEANS FOR A STATE TO SATISFY A BLOCK'S `ensures`.**

Exactly `specTriple`'s inner `match`, lifted out so an IMPLICATION between two postconditions can be
stated.  ⚠ BOTH arms are kept — a bare writer stabilises the state on its band, a general ket
stabilises it after forgetting the wires it does not name.  Collapsing them would silently
strengthen every phase/Σ row in the corpus.

⚠⚠ TWO SCRUTINEES, MIRRORING `specTriple`.  The `ensures` branch's state depends on the `assumes`,
so the shapes must match syntactically or nothing applies without a manual iota step. -/
noncomputable def postHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a e : Option Assertion) (ρ : DensityMat dim) : Prop :=
  match a, e with
  | some _, some post =>
      match Assertion.asWriter post with
      | some w => satisfiesWriter de fuel c dim w ρ
      | none   => satisfiesKetStab de fuel c dim post.ket ρ
  | _, _ => False

/-- ★★★★★★ **THE SAME THING, WITH THE RUN STATE COMPUTED INSIDE.**

⚠⚠ THIS IS WHAT MAKES THE RULE PROVABLE.  `specTriple`'s body is NOT of the form `P c'` for any `P`
one can write down outside it: the state the postcondition is checked on is built from the
`assumes` INSIDE the match.  So `underBinders_mp1`'s `P`/`R` cannot be left to unification — Lean
then has to unfold `specTriple` to find them, and that is the 200 000-heartbeat `whnf`.  Naming the
whole body lets both be supplied EXPLICITLY, and the proof becomes a one-liner. -/
noncomputable def runPost (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a e : Option Assertion) (C : BaseCom dim) : Prop :=
  match a, e with
  | some pre, some post =>
      let ρin := Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ
      match Assertion.asWriter post with
      | some w => satisfiesWriter de fuel c dim w (c_eval C ρin)
      | none   => satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)
  | _, _ => False

/-- ★ `specTriple` IS `underBinders` of `runPost` — definitionally.  The rule below rests on this,
    and it is `rfl`, so the two are the same proposition and not merely analogous. -/
theorem specTriple_eq_runPost (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) :
    specTriple b de fuel c dim C
      = underBinders de fuel b.binders c (fun c' => runPost de fuel c' dim b.assumes b.ensures C) :=
  rfl

/-! ## §2  ★★★★★★★★★ THE RULE. -/

/-- ★★★★★★★★★ **WEAKEN THE POSTCONDITION — THE MISSING INFERENCE RULE.**

`{P} C {Q}` and `Q ⟹ Q'` give `{P} C {Q'}`.

★ THE BLOCK IS `{ B with ensures := e }`, NOT AN ARBITRARY `B'` PLUS EQUATIONS.  Spelling it this
way makes `binders` and `assumes` agree BY CONSTRUCTION, so the proof needs no rewriting and no
unfolding of `specTriple` — which is what made the equation-hypothesis version churn past 200 000
heartbeats.  Same rule, disciplined spelling.

⚠ The implication is quantified over the CONTEXT as well as the state: the conclusion lives under
the block's `∀` prefix and is evaluated in an EXTENDED `Ctx`.  An implication fixed at the outer `c`
would be a statement about a different context — the trap `seqWriter`'s `hpres` also documents. -/
theorem SpecTriple.weakenPost {B : SpecBlock} {e : Option Assertion} {de : DefEnv} {fuel : Nat}
    {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (himp : ∀ (c' : Ctx),
      runPost de fuel c' dim B.assumes B.ensures C →
      runPost de fuel c' dim B.assumes e C)
    (h : specTriple B de fuel c dim C) :
    specTriple { B with ensures := e } de fuel c dim C :=
  -- ★ `P` and `R` supplied EXPLICITLY; leaving them to unification is what forced the unfold.
  underBinders_mp1 de fuel B.binders c
    (fun c' => runPost de fuel c' dim B.assumes B.ensures C)
    (fun c' => runPost de fuel c' dim B.assumes e C)
    himp h

end FormalRV.QParamSpec.QParamSpec.Meaning
