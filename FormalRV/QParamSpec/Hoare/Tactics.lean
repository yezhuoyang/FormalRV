import FormalRV.QParamSpec.Hoare

/-!
# Tactics and decorated programs for Hoare triples

The tactics apply the rules of `Triple`:

* `hoare_seq M` splits a sequence at the assertion `M`;
* `hoare_gate` applies the gate rule, and `hoare_meas P₁, Q₁, P₀, Q₀` the measurement rule with the
  assertions of the two branches;
* `hoare_pre P`, `hoare_post Q` and `hoare_conseq P, Q` replace an assertion by one it follows
  from or implies;
* `hoare_loop I` proves a bounded loop from the invariant `I`;
* `hoare_frame`, `hoare_state` and `hoare_skip` apply `Triple.frame`, `Triple.exactState` and
  `Triple.skip`.

`decorated` writes the proof of a sequence as the program itself, with an assertion before, between
and after its commands, as in the chapter *Hoare Logic, Part II* of *Software Foundations*. It
expands to `Triple.seq` and `Triple.conseq` and defines no judgment.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open Lean

/-! ## Tactics -/

/-- `hoare_seq M` splits `{{ P }} C₁ ;; C₂ {{ Q }}` at the assertion `M` that holds between the two
commands. `hoare_seq` leaves `M` to the proof of the first command. -/
syntax (name := hoareSeq) "hoare_seq" (ppSpace colGt term)? : tactic

macro_rules
  | `(tactic| hoare_seq $M) => `(tactic| refine Triple.seq (Q := $M) ?_ ?_)
  | `(tactic| hoare_seq) => `(tactic| apply Triple.seq)

/-- `hoare_pre P` replaces the precondition by `P`. The first goal is that the given precondition
implies `P`. -/
macro "hoare_pre " P:term : tactic =>
  `(tactic| refine Triple.conseq (P := $P) (?pre : Entails _ $P) (Entails.refl _) ?_)

/-- `hoare_post Q` replaces the postcondition by `Q`. The first goal is that `Q` implies the given
postcondition. -/
macro "hoare_post " Q:term : tactic =>
  `(tactic| refine Triple.conseq (Q := $Q) (Entails.refl _) (?post : Entails $Q _) ?_)

/-- `hoare_conseq P, Q` replaces both assertions. The goals are `pre`, `post` and the triple
`{{ P }} C {{ Q }}`. -/
macro "hoare_conseq " P:term ", " Q:term : tactic =>
  `(tactic| refine Triple.conseq (P := $P) (Q := $Q)
      (?pre : Entails _ $P) (?post : Entails $Q _) ?_)

/-- `hoare_loop I` proves a triple about `for k < n do C` from the invariant `I`. The goals are
`init`, `step` and `exit`. -/
macro "hoare_loop " I:term : tactic =>
  `(tactic| refine Triple.loop _ $I _ ?init ?step ?exit)

/-- `hoare_frame` carries a predicate that the command preserves alongside the triple. -/
macro "hoare_frame" : tactic => `(tactic| refine Triple.frame ?_ ?_)

/-- `hoare_state` turns a triple between two exact states into the equation of the command's
action. -/
macro "hoare_state" : tactic => `(tactic| refine Triple.exactState ?_)

/-- `hoare_skip` closes `{{ P }} skip {{ P }}`. -/
macro "hoare_skip" : tactic => `(tactic| exact Triple.skip _)

/-- `hoare_gate` proves `{{ P }} u {{ Q }}` for a gate `u` by the gate rule. It closes the goal when
`P` is `Q` of the state the gate produces, and otherwise leaves the goal `pre`: `P` implies that. -/
macro "hoare_gate" : tactic =>
  `(tactic| (refine Triple.conseq (?pre : Entails _ _) (Entails.refl _) (Triple.gate _ _)
             try (with_reducible exact Entails.refl _)))

/-- `hoare_meas P₁, Q₁, P₀, Q₀` proves a triple about `if measure q then C₁ else C₀ end` from the
triples `{{ P₁ }} C₁ {{ Q₁ }}` and `{{ P₀ }} C₀ {{ Q₀ }}` of its branches. The goals are `one` and
`zero`, the two triples, `pre`, that the two projected states satisfy `P₁` and `P₀`, and `post`,
that the sum of a state satisfying `Q₁` and one satisfying `Q₀` satisfies the postcondition. -/
macro "hoare_meas " P₁:term ", " Q₁:term ", " P₀:term ", " Q₀:term : tactic =>
  `(tactic| refine Triple.meas (P₁ := $P₁) (Q₁ := $Q₁) (P₀ := $P₀) (Q₀ := $Q₀) _
      ?one ?zero ?pre ?post)

/-! ## Decorated programs -/

/-- An assertion of a decorated program. -/
syntax hoareAssertion := "{" "{ " term " }" "}"

/-- A step of a decorated program. -/
declare_syntax_cat hoareStep

/-- A command, with the proof of its triple between the assertions around it. -/
syntax hoareCom " by " Parser.Tactic.tacticSeq : hoareStep

/-- An implication between the assertions around it. -/
syntax "->> " "by " Parser.Tactic.tacticSeq : hoareStep

/-- A decorated program: the commands of a sequence in order, an assertion before, between and
after them, and a proof for every command. `->>` between two assertions is an implication.

```
decorated
  {{ P }}
  C₁ by tac₁
  {{ M }}
  C₂ by tac₂
  {{ Q' }}
  ->> by tac₃
  {{ Q }}
```
proves `{{ P }} C₁ ;; C₂ {{ Q }}`. Every assertion and step is indented past the line that starts
the proof, and the next assertion is indented less than the tactic block before it. -/
scoped syntax (name := decorated) "decorated" (colGt hoareAssertion)
  ((colGt hoareStep) (colGt hoareAssertion))* : term

scoped macro_rules
  | `(decorated $a₀:hoareAssertion $[$steps:hoareStep $as:hoareAssertion]*) => do
    let assertion (a : TSyntax ``hoareAssertion) : MacroM Term :=
      match a with
      | `(hoareAssertion| {{ $A }}) => pure A
      | _ => Macro.throwUnsupported
    let mut cur ← assertion a₀
    -- the triple proved so far and, before the first command, the implication proved so far
    let mut acc : Option Term := none
    let mut pre : Option Term := none
    for step in steps, a in as do
      let next ← assertion a
      match step with
      | `(hoareStep| $c:hoareCom by $tac) =>
          let h ← `((by $tac : Triple $cur com{ $c } $next))
          let g ← match acc, pre with
            | some g, _ => `(Triple.seq $g $h)
            | none, some i => `(Triple.conseq $i (Entails.refl _) $h)
            | none, none => pure h
          acc := some g
          pre := none
      | `(hoareStep| ->> by $tac) =>
          let i ← `((by $tac : Entails $cur $next))
          match acc, pre with
          | some g, _ => acc := some (← `(Triple.conseq (Entails.refl _) $i $g))
          | none, some j => pre := some (← `(Entails.trans $j $i))
          | none, none => pre := some i
      | _ => Macro.throwUnsupported
      cur := next
    match acc with
    | some g => pure g
    | none => Macro.throwError "a decorated program needs a command"

end FormalRV.QParamSpec.Hoare
