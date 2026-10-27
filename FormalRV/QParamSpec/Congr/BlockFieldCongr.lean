/-
  FormalRV.QParamSpec.BlockFieldCongr — **THE FOURTH WAY TWO ARTIFACTS STATE ONE OBLIGATION.**

  Three congruences already exist for the case "two papers ship the same gadget":

  | they differ in     | theorem                    | file                         |
  |--------------------|----------------------------|------------------------------|
  | the **context**    | `specTriple_congr`         | `QParamSpec/QParamCtxCongr.lean` |
  | the **`DefEnv`**   | `specTriple_defEnv_congr`  | `QParamSpec/DefEnvCongr.lean` §7 |
  | a **parameter name** | `specTriple_rename`      | `QParamSpec/RenameCongr.lean` §6 |

  ★ THIS FILE ADDS THE FOURTH, AND IT IS THE ONE A REAL TRANSPORT HITS FIRST: the two blocks differ
  in a COLUMN `specTriple` DOES NOT READ.

  ⚠⚠ **THIS IS NOT A TECHNICALITY, AND THE MEASURED CASE IS `unaryQROMSegCoh`.**
  `Lookup.prog` and `GE2021.prog` declare that gadget with `assumes`, `ensures` and `binders`
  byte-identical modulo one parameter name — but with DIFFERENT `requires` (GE2021 lists fifteen
  separation conjuncts and names `posWire`; Lookup names `posSeg`/`posAt`) and a DIFFERENT
  `resource` line.  So the two `SpecBlock`s are NOT equal and the three congruences above, each of
  which transports a WHOLE block, cannot be composed across them.

  ★ `specTriple` reads exactly `binders`, `assumes`, `ensures` (`QParamMeaning.lean`).  `requires`
  is `SpecBlock.pre`, a SEPARATE obligation, and `resource`/`outcomes`/`unit` are separate columns
  again.  So agreement on those three fields is all a state-column transport needs, and saying so
  once is what keeps the next lane from either re-proving a row or — worse — quietly weakening a
  `requires` to make two blocks equal.

  ⚠ THE CONVERSE IS **NOT** CLAIMED AND MUST NOT BE READ IN.  Two blocks agreeing on these three
  fields impose the same STATE obligation and nothing else: their `requires` columns may differ, so
  `SpecBlock.pre` does NOT transport, and their `resource` columns may differ, so `SpecCost` does
  not either.  A lane that cites this has discharged the `S` column ONLY.

  ⚠ Registered in `FormalRV/QParamSpec.lean` — the lakefile has no glob, so an unimported module is
  NEVER COMPILED by a full build (`unreachable-lean-files-are-never-compiled`).
-/
import FormalRV.QParamSpec.QParam.QParamMeaning

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework

/-! ## §1 THE CONGRUENCE -/

/-- ★★★★★★ **A BLOCK'S STATE COLUMN DEPENDS ON THREE FIELDS ONLY.**

Read: if two parsed blocks open with the same binder prefix and carry the same `assumes` and
`ensures`, they impose the SAME obligation on the SAME circuit — whatever their `requires`,
`resource`, `outcomes` or `unit` say.

★ Stated as an `Iff` to match the other three congruences, so the four compose in either
direction. -/
theorem specTriple_fields_congr (b1 b2 : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim)
    (hbnd : b1.binders = b2.binders)
    (hA : b1.assumes = b2.assumes)
    (hE : b1.ensures = b2.ensures) :
    specTriple b1 de fuel c dim C ↔ specTriple b2 de fuel c dim C := by
  unfold specTriple
  rw [hbnd, hA, hE]

/-- ★ the `mp` direction, for a lane that only ever transports one way. -/
theorem specTriple_of_fields (b1 b2 : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim)
    (hbnd : b1.binders = b2.binders)
    (hA : b1.assumes = b2.assumes)
    (hE : b1.ensures = b2.ensures)
    (h : specTriple b1 de fuel c dim C) :
    specTriple b2 de fuel c dim C :=
  (specTriple_fields_congr b1 b2 de fuel c dim C hbnd hA hE).mp h

/-! ## §V ANTI-VACUITY — each of the three fields is LOAD-BEARING

⚠ A congruence that held of any two blocks would be a licence to transport a proved row onto a
block that says something else — the `a-proved-spec-can-assert-nothing-about-the-computation`
failure mode, at the transport layer.  Each control below drops ONE hypothesis and exhibits two
blocks whose obligations then DISAGREE, so none of the three can be weakened away.

★ The witnesses need no matrix computation.  Two facts of `specTriple` do all the work: an omitted
`ensures` (or `assumes`) reads as **`False`** — `QParamMeaning`'s deliberately inverted default —
and a block whose `assumes` and `ensures` are the SAME assertion is satisfied by `cskip`, by `rfl`.
A ZERO-bound binder then makes even a `False` body vacuously true, which separates `binders`. -/

/-- a block with the three state fields set and every other column blank. -/
private def fcBlk (bs : List (String × Option SExpr)) (A E : Option Assertion) : SpecBlock :=
  { unit := "x", binders := bs, requires := SProp'.tt, assumes := A, ensures := E
  , outcomes := .none, resource := [] }

/-- ⚠ a NON-writer ket on purpose, so the block lands in `specTriple`'s `| none =>` arm, where
    `assumes = ensures` closes by `rfl` with no projector fact. -/
private def fcKet : Assertion := { ket := .smul (.lit 1) (.w (.ketConst false (.one .q (.lit 0)))) }

/-- ★ the TRUE side of every control: a block that promises what it assumes is met by `cskip`. -/
private theorem fc_self (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    specTriple (fcBlk [] (some fcKet) (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim) := rfl

/-- ⚠⚠ **DROP `hE` AND THE CONGRUENCE IS FALSE.**  Same binders, same `assumes`, different
    `ensures`: the second block declares none, so its obligation is `False`. -/
theorem fields_congr_needs_hE (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ¬ (specTriple (fcBlk [] (some fcKet) (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim)
        ↔ specTriple (fcBlk [] (some fcKet) none) de fuel c dim (Com.cskip : BaseCom dim)) :=
  fun h => h.mp (fc_self de fuel c dim)

/-- ⚠⚠ **DROP `hA` AND THE CONGRUENCE IS FALSE.**  Same binders, same `ensures`, different
    `assumes`: with none declared the block reads as `False`. -/
theorem fields_congr_needs_hA (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ¬ (specTriple (fcBlk [] (some fcKet) (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim)
        ↔ specTriple (fcBlk [] none (some fcKet)) de fuel c dim (Com.cskip : BaseCom dim)) :=
  fun h => h.mp (fc_self de fuel c dim)

/-- ⚠⚠ **DROP `hbnd` AND THE CONGRUENCE IS FALSE — and this is the one a reader will doubt.**
    Both blocks below carry the SAME `assumes` and the SAME (absent) `ensures`, so both bodies are
    `False`; they differ only in the binder prefix.  A binder with bound `0` quantifies over an
    EMPTY range, so `underBinders` makes the first block vacuously TRUE while the second is `False`.

    ★ That is not an artefact of the witness — it is why `specTriple` applies `underBinders` at all,
    and why a rule may not silently re-bind one block's prefix to another's. -/
theorem fields_congr_needs_hbnd (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ¬ (specTriple (fcBlk [("j", some (.lit 0))] (some fcKet) none) de fuel c dim
          (Com.cskip : BaseCom dim)
        ↔ specTriple (fcBlk [] (some fcKet) none) de fuel c dim (Com.cskip : BaseCom dim)) := by
  intro h
  refine h.mp ?_
  intro j hj
  simp [SExpr.evalF, toN, toI] at hj

end FormalRV.QParamSpec.QParamSpec.Meaning

-- reparse-2026-08-29
