import FormalRV.QParamSpec.QParam.QParamMeaning

/-!
# Spec-triple congruence across unread block fields

This module proves that `specTriple` depends only on the fields of a spec block it reads: two blocks
with the same `ensures`, `assumes` and binders state the same obligation even if other columns
differ (`specTriple_fields_congr`, `specTriple_of_fields`). This is the case of `unaryQROMSegCoh` as
declared by `Lookup.prog` and `GE2021.prog`. The controls `fields_congr_needs_hE`,
`fields_congr_needs_hA` and `fields_congr_needs_hbnd` show that each of the three field hypotheses
is needed.

## Relation to the other congruences

| the blocks differ in | theorem                   | file                                  |
|----------------------|---------------------------|---------------------------------------|
| the context          | `specTriple_congr`        | `QParamSpec/QParam/QParamCtxCongr.lean` |
| the `DefEnv`         | `specTriple_defEnv_congr` | `QParamSpec/Congr/DefEnvCongr.lean`   |
| a parameter name     | `specTriple_rename`       | `QParamSpec/Congr/RenameCongr.lean`   |
| an unread column     | `specTriple_fields_congr` | this file                             |

The first three transport a whole block, so they cannot be composed across two blocks that differ
in a column `specTriple` does not read. That is the case met first in practice: the two
declarations of `unaryQROMSegCoh` have `assumes`, `ensures` and binders identical modulo one
parameter name, but different `requires` (GE2021 lists separation conjuncts over `posWire`, Lookup
names `posSeg`/`posAt`) and different `resource` lines.

## Scope

`specTriple` (`QParamMeaning.lean`) reads exactly `binders`, `assumes` and `ensures`. `requires` is
the separate obligation `SpecBlock.pre`, and `resource`, `outcomes` and `unit` are separate columns.
The converse is not claimed: two blocks agreeing on the three fields impose the same state
obligation and nothing else. `SpecBlock.pre` does not transport, and neither does `SpecCost`, so a
proof that cites this theorem has discharged the state column only. Since agreement on the three
fields is all a state-column transport needs, there is no reason to weaken a `requires` to make two
blocks equal.
-/

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework

/-! ## §1 The congruence -/

/-- **A block's state column depends on three fields only.**

Read: if two parsed blocks open with the same binder prefix and carry the same `assumes` and
`ensures`, they impose the same obligation on the same circuit — whatever their `requires`,
`resource`, `outcomes` or `unit` say.

Stated as an `Iff` to match the other three congruences, so the four compose in either
direction. -/
theorem specTriple_fields_congr (b1 b2 : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim)
    (hbnd : b1.binders = b2.binders)
    (hA : b1.assumes = b2.assumes)
    (hE : b1.ensures = b2.ensures) :
    specTriple b1 de fuel c dim C ↔ specTriple b2 de fuel c dim C := by
  unfold specTriple
  rw [hbnd, hA, hE]

/-- the `mp` direction, for a proof that only ever transports one way. -/
theorem specTriple_of_fields (b1 b2 : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim)
    (hbnd : b1.binders = b2.binders)
    (hA : b1.assumes = b2.assumes)
    (hE : b1.ensures = b2.ensures)
    (h : specTriple b1 de fuel c dim C) :
    specTriple b2 de fuel c dim C :=
  (specTriple_fields_congr b1 b2 de fuel c dim C hbnd hA hE).mp h

/-! ## §V Each of the three hypotheses is needed

Each control below drops one hypothesis and gives two blocks whose obligations differ.

The witnesses use two facts of `specTriple`: an omitted `ensures` or `assumes` reads as `False`, and
a block whose `assumes` and `ensures` are the same assertion is satisfied by `cskip`. A binder with
bound zero makes even a `False` body vacuously true, which separates `binders`. -/

/-- a block with the three state fields set and every other column blank. -/
private def fcBlk (bs : List (String × Option SExpr)) (A E : Option Assertion) : SpecBlock :=
  { unit := "x", binders := bs, requires := SProp'.tt, assumes := A, ensures := E
  , outcomes := .none, resource := [] }

/-- a non-writer ket on purpose, so the block lands in `specTriple`'s `| none =>` arm, where
    `assumes = ensures` closes by `rfl` with no projector fact. -/
private def fcKet : Assertion := { ket := .smul (.lit 1) (.w (.ketConst false (.one .q (.lit 0)))) }

/-- the true side of every control: a block that promises what it assumes is met by `cskip`. -/
private theorem fc_self (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    specTriple (fcBlk [] (some fcKet) (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim) := rfl

/-- **Drop `hE` and the congruence is false.**  Same binders, same `assumes`, different
    `ensures`: the second block declares none, so its obligation is `False`. -/
theorem fields_congr_needs_hE (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ¬ (specTriple (fcBlk [] (some fcKet) (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim)
        ↔ specTriple (fcBlk [] (some fcKet) none) de fuel c dim (Com.cskip : BaseCom dim)) :=
  fun h => h.mp (fc_self de fuel c dim)

/-- **Drop `hA` and the congruence is false.**  Same binders, same `ensures`, different
    `assumes`: with none declared the block reads as `False`. -/
theorem fields_congr_needs_hA (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ¬ (specTriple (fcBlk [] (some fcKet) (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim)
        ↔ specTriple (fcBlk [] none (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim)) :=
  fun h => h.mp (fc_self de fuel c dim)

/-- Without `hbnd` the congruence is false. Both blocks below have the same `assumes` and no
`ensures`, so both bodies are `False`, and they differ only in their binders. A binder with bound
`0` ranges over nothing, so `underBinders` makes the first block vacuously true, while the second is
`False`. -/
theorem fields_congr_needs_hbnd (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ¬ (specTriple (fcBlk [("j", some (.lit 0))] (some fcKet) none) de fuel c dim
          (Com.cskip : BaseCom dim)
        ↔ specTriple (fcBlk [] (some fcKet) none) de fuel c dim (Com.cskip : BaseCom dim)) := by
  intro h
  refine h.mp ?_
  intro j hj
  simp [SExpr.evalF, toN, toI] at hj

end FormalRV.QParamSpec.QParamSpec.Meaning
