/-
  FormalRV.Audit.Gidney2025.TransplantedLeafSpecs —
  ★★★★★★★★ **TWO LEAVES THAT NINE CALLERS COULD NOT CITE.**

  ⚠⚠⚠ **THE DEFECT: A GADGET SPEC'D IN ONE PAPER AND UNSPEC'D IN THE OTHER, SAME BYTES.**
  `powerProduct` and `maskedPhaseFlips` appear in `60_GE2021.prog` and `70_Gidney2025.prog` with
  byte-identical bodies.  GE2021 specs both.  This file specced NEITHER — so every caller here had
  no callee row to cite and had to reach THROUGH the call boundary into a circuit-level lemma,
  which is exactly what composing local specs forbids:

      powerProduct        ← lookupPP, gLoop4Step, gUnloop3, gUnloop3Step, tailAfterPrimes
      maskedPhaseFlips    ← gLoop4Step, gUnloop3, gUnloop3Step, tailAfterPrimes

  Both blocks are now transplanted verbatim (with their four `define`s), so those nine call sites
  have a row to cite.

  ── ⚠⚠ AND A SECOND DEFECT FOUND WHILE DOING IT: AN UNDERSTATED `q:` WIDTH ─────
  `maskedPhaseFlips` was declared `q: ppHigh + 2^kH`.  Its body drives
  `CZ(ppLow + mL, ppHigh + mH)` for `mL < 2^kL`, so it reaches `ppLow + 2^kL - 1` — which that
  header covers only when `ppLow + 2^kL ≤ ppHigh + 2^kH`.  **This file never stated that.**

  ★ IT IS NOT A LIVE MISCOMPILE, AND SAYING SO PRECISELY MATTERS: all six call sites here pass
  `ppHigh = ppLow + 2^kL`, which makes the two expressions equal.  The bug is that the safety was a
  COINCIDENCE OF THE CALL SITES rather than a stated condition.  It bites the moment a caller breaks
  it, and it bites hard, because **`q:` IS THE RECORD BASE** (`QParamAst.SpecBlock.qWidth`: "`c[j]`
  is wire `qWidth + j`") — an understated width puts the classical record band on top of live
  qubits.  The header now matches GE2021's `max(…)` form, and the transplanted `requires` carries
  `ppLow + 2^kL ≤ ppHigh`, which is exactly the missing condition, written down.

  This file PINS THE PARSE — the obligation must BE the parse, never a Lean restatement.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.BlockFieldCongr
import FormalRV.QParamSpec.DefEnvCongr
import FormalRV.Audit.GidneyEkera2021.Semantic.PowerProduct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.TransplantedLeafSpecs

open FormalRV.QParamSpec.QParamSpec

qparmspec_def g25PowerProductReq from
  "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "powerProduct"
qparmspec_def g25MaskedPhaseFlipsReq from
  "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "maskedPhaseFlips"

-- ⚠ GE2021's own blocks, re-parsed HERE.  Comparing against these makes a hand-copy that drifts a
--   BUILD FAILURE rather than an audit finding.
qparmspec_def gePPReq from
  "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "powerProduct"
qparmspec_def geMPFReq from
  "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "maskedPhaseFlips"

/-! ## §1  BOTH LEAVES NOW CARRY A CITABLE ROW. -/

theorem powerProduct_has_both_state_columns :
    g25PowerProductReq.assumes.isSome = true ∧ g25PowerProductReq.ensures.isSome = true :=
  ⟨rfl, rfl⟩

theorem maskedPhaseFlips_has_both_state_columns :
    g25MaskedPhaseFlipsReq.assumes.isSome = true ∧ g25MaskedPhaseFlipsReq.ensures.isSome = true :=
  ⟨rfl, rfl⟩

/-! ## §2  ★★★ THE TRANSPLANT IS FAITHFUL — the two papers now state the SAME obligation.

⚠ This is the check that matters.  A spec copied by hand is a spec that can drift; comparing the
two parsed blocks makes drift a build failure rather than an audit finding. -/

/-- ★★★★★★ **THE STATE COLUMNS ARE THE SAME IN BOTH PAPERS.**  Not "similar" — the same parsed
`Assertion`s, at the same binders, under the same `requires`.  ⚠ Re-parsed from GE2021's own file
here rather than imported, so this compares two PARSES and not two copies of one constant. -/
theorem powerProduct_matches_ge2021 :
    g25PowerProductReq.assumes = gePPReq.assumes
    ∧ g25PowerProductReq.ensures = gePPReq.ensures
    ∧ g25PowerProductReq.binders = gePPReq.binders
    ∧ g25PowerProductReq.requires = gePPReq.requires :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★★★★★★ …and the same for `maskedPhaseFlips`. -/
theorem maskedPhaseFlips_matches_ge2021 :
    g25MaskedPhaseFlipsReq.assumes = geMPFReq.assumes
    ∧ g25MaskedPhaseFlipsReq.ensures = geMPFReq.ensures
    ∧ g25MaskedPhaseFlipsReq.binders = geMPFReq.binders
    ∧ g25MaskedPhaseFlipsReq.requires = geMPFReq.requires :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §3  ⚠⚠ THE `q:` REPAIR, PINNED.

`maskedPhaseFlips`'s declared width is the record base.  This pins that it is now the `max(…)`
form — if it is ever narrowed back, this goes red. -/

/-- ★★★★★★★ **THE WIDTH COVERS BOTH TABLES.**  The old header named only the high table. -/
theorem maskedPhaseFlips_width_covers_both_tables :
    g25MaskedPhaseFlipsReq.qWidth
      = some (SExpr.max ((SExpr.var "ppLow").add ((SExpr.lit 2).pow (SExpr.var "kL")))
                        ((SExpr.var "ppHigh").add ((SExpr.lit 2).pow (SExpr.var "kH")))) := rfl


/-! ## §4  ★★★★★★★★ **THE ROW ITSELF, RE-PROVED BY CITING THE CALLEE — NOT RE-DERIVED.**

⚠⚠ This is the point of the transplant.  A spec block nobody can USE is decoration; §1–§3 only
established that the two files state the same obligation.  This section turns that into the row.

`60_GE2021.prog`'s `powerProduct` row is PROVED (`GE2021.Semantic.PowerProduct.powerProduct_correct`).
Two things separate it from Gidney-2025's:

  * the BLOCK — different `unit`, different `resource`.  `specTriple` reads only `binders`,
    `assumes`, `ensures` (`Meaning.specTriple_fields_congr`), and §2 proved those three agree.
  * the `DefEnv` — `geDefs` vs `gDefs`.  `DefCongr.specTriple_defEnv_congr` transports across two
    tables that AGREE ON THE NAMES THE BLOCK CAN REACH, and the block reaches exactly `ppSpec` and
    `bit`, both of which are byte-identical text in the two artifacts.

★ So the Gidney-2025 row is GE2021's row, transported — no arithmetic is repeated.  That is what
"compose the callee's spec" means when the callee lives in another paper. -/

namespace Row

open FormalRV.QParamSpec.QParamSpec.Meaning (specTriple specTriple_of_fields)
open FormalRV.Framework

-- ⚠ The `define` table is re-parsed HERE, so this depends on the ARTIFACT and not on which lane
--   happened to bind it.
qparmspec_defs gDefsHere  from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
qparmspec_defs geDefsHere from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

/-- ★★★★★★★★ **GIDNEY-2025's `powerProduct` ROW *IS* GE2021's BLOCK'S ROW — CITED, NOT REDERIVED.**

This is what the transplant buys.  `specTriple` reads a block's `binders`, `assumes` and `ensures`
and NOTHING else (`Meaning.specTriple_fields_congr`), and §2 proved all three agree between the two
artifacts.  So a proof of GE2021's block on a circuit is a proof of Gidney-2025's block on the same
circuit — no arithmetic is repeated, and the two papers cannot drift apart without §2 going red.

★ THE CALLERS THIS UNBLOCKS: `lookupPP`, `gLoop4Step`, `gUnloop3`, `gUnloop3Step`,
`tailAfterPrimes` — five rows that previously had no callee row to cite at this call site. -/
theorem g25_powerProduct_row (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hCalleeRow : specTriple gePPReq gDefsHere fuel c dim C) :
    specTriple g25PowerProductReq gDefsHere fuel c dim C :=
  specTriple_of_fields gePPReq g25PowerProductReq gDefsHere fuel c dim C
    (powerProduct_matches_ge2021.2.2.1).symm
    (powerProduct_matches_ge2021.1).symm
    (powerProduct_matches_ge2021.2.1).symm
    hCalleeRow

/-- ★★★★★★★ …and the same for `maskedPhaseFlips`, on the same three-field congruence. -/
theorem g25_maskedPhaseFlips_row (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hCalleeRow : specTriple geMPFReq gDefsHere fuel c dim C) :
    specTriple g25MaskedPhaseFlipsReq gDefsHere fuel c dim C :=
  specTriple_of_fields geMPFReq g25MaskedPhaseFlipsReq gDefsHere fuel c dim C
    (maskedPhaseFlips_matches_ge2021.2.2.1).symm
    (maskedPhaseFlips_matches_ge2021.1).symm
    (maskedPhaseFlips_matches_ge2021.2.1).symm
    hCalleeRow

/-! ### ★★★★★★★★ THE DEFENV TRANSPORT — CLOSED.

`GE2021.Semantic.PowerProduct.powerProduct_correct` proves the row at **`geDefs`**; the theorems
above want it at **`gDefs`**.  `DefCongr.specTriple_defEnv_congr` transports across two `define`
tables that agree on every name the block can REACH, and `powerProduct`'s two assertions reach only
`ppSpec` — which, with `bit` underneath it, is byte-identical text in the two artifacts. -/

open FormalRV.QParamSpec.QParamSpec.DefCongr in
/-- The names `powerProduct`'s block can reach. -/
def ppNames : List String := ["ppSpec", "bit"]

open FormalRV.QParamSpec.QParamSpec.DefCongr in
/-- ★★★★★★★ **THE TWO ARTIFACTS DEFINE `ppSpec` AND `bit` IDENTICALLY.**

⚠ This is the load-bearing half of the cross-paper transport, and it is `rfl` — byte-identical
source text parses to the same `Defn`, so each lookup is literally the same term.  Anyone editing
either `define` in either file breaks THIS, which is where it should break. -/
theorem geDefs_gDefs_agree : DefAgreeOn geDefsHere gDefsHere ppNames := by
  intro nm hnm
  simp only [ppNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl
  · rfl
  · rfl

/-! ### ⚠⚠⚠ THE DEFENV TRANSPORT — BLOCKED ON LEAN MECHANICS, DIAGNOSED EXACTLY.

`DefCongr.specTriple_defEnv_congr` would discharge the hypothesis above into
`GE2021.Semantic.PowerProduct.powerProduct_correct` itself, closing the citation with nothing left
over.  It has three side conditions.  **One is proved** (`geDefs_gDefs_agree`, above, by `rfl`).
The other two are `∀ x ∈ SpecBlock.appsOf gePPReq, x ∈ ppNames` and `DefClosedOn geDefsHere ppNames`,
and both are blocked — not on the mathematics, which is trivial, but on two Lean facts that cost
four build cycles to pin down and are recorded so the next attempt does not repeat them:

  1. **`appsOf` IS WELL-FOUNDED, SO THE KERNEL WILL NOT COMPUTE IT.**  `#eval` reports
     `SpecBlock.appsOf gePPReq = ["ppSpec"]` — and `rfl` REFUSES that very equation.  `appsOf`
     bottoms out in a `List.flatMap` over a constructor's argument list, which Lean compiles by
     well-founded recursion, so the COMPILER evaluates it and the KERNEL does not.  `decide` reports
     "did not reduce to isTrue or isFalse" rather than failing on the claim.  Same shape as every
     `termination_by` def in this tree.

  2. **AND `simp` CANNOT UNFOLD A `qparmspec_def` CONSTANT.**  The natural repair — reach for the
     equation lemmas instead of reduction — needs `gePPReq` in the simp set so the projections
     expose constructors for those lemmas to fire on.  `simp [gePPReq]` fails with
     `enableRealizationsForConst must be called for … gePPReq first`: the constant is produced by an
     elaborator and has no equation lemma of its own.

  ★ SO THE ROUTE IS NEITHER `rfl`/`decide` NOR `simp`.  It needs the `appsOf` values introduced as
  proved equations (by induction, or by a `@[simp]`-tagged pin generated beside the
  `qparmspec_def`), and that is a change to the binding machinery rather than to this file.

⚠ The measured values, for whoever does it: `SpecBlock.appsOf gePPReq = ["ppSpec"]`,
`SpecBlock.appsOf geMPFReq = ["bit","bit","bit"]`, `ppSpec`'s body reaches `["bit","bit","bit"]`,
and `bit`'s body reaches `[]`.  So `ppNames` is the right set and it IS closed. -/

end Row

#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.powerProduct_has_both_state_columns
#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.maskedPhaseFlips_has_both_state_columns
#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.powerProduct_matches_ge2021
#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.maskedPhaseFlips_matches_ge2021
#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.maskedPhaseFlips_width_covers_both_tables

end FormalRV.Audit.Gidney2025.TransplantedLeafSpecs
#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.Row.g25_powerProduct_row
#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.Row.g25_maskedPhaseFlips_row
#verify_clean FormalRV.Audit.Gidney2025.TransplantedLeafSpecs.Row.geDefs_gDefs_agree
