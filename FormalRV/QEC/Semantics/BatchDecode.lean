/-
  FormalRV.QEC.Semantics.BatchDecode
  ──────────────────────────────────
  **★★★ THE OUTCOME-DECODING OBLIGATION.**

  `SympGadget.verify` establishes that the merged code MEASURES the declared logicals.  It says
  nothing about how to READ the answer.  In surgery the logical outcome is not a measurement anyone
  performs — it is inferred as a PRODUCT of merged-check outcomes:

  > "the qubits can be Z-merged by measuring all but one of them in the X basis, and applying a
  > corrective Z gate to the remaining qubit if an odd number of the measurements returned True"
  > — `Library/2505.15917/source/main.tex:1315`, the surface-code shadow of the general rule.

  `measuresOK` already says each target lies in the row span of `mergedS`.  The DECODING RECIPE is
  the witness of that membership: the selection of merged checks whose product is the target.  Its
  outcome is then the XOR of those checks' outcomes.

  ## WHY THE RECIPE IS SUPPLIED AND CHECKED, NOT SOLVED

  `inRowspace` decides membership without producing a witness, and extracting one needs pivot
  tracking the repository does not have.  So the implementer supplies the selection and this module
  CHECKS it — the same discipline as the rest of the verifier, and it keeps the trusted surface at
  zero: a wrong recipe is rejected however it is annotated.

  ## ⚠ WHAT IS PROVED AND WHAT IS NOT

  Proved: the recipe's selection of merged checks multiplies to exactly the declared target, so
  XOR-ing those outcomes reads that operator and no other.  §4 exhibits a recipe that decodes to a
  DIFFERENT logical and is rejected.

  **Not proved**: that the outcome DISTRIBUTION is Born-correct.  That needs measurement semantics
  the PPM layer does not carry — `PPMStmt` has outcome slots but the stabilizer layer's
  `apply_PPM_pos`/`apply_PPM_neg` are branch selectors, not a probability model.  §5 states that
  limit rather than letting `recipeOK = true` imply it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.LPGadgetSuite
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BD

open FormalRV.QEC
open FormalRV.Framework.LDPC
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Semantics.Symp.SympGadget
open FormalRV.QEC.Semantics.LPSuite (lpX0 lpX0_verifies lpBatch2 lpBatch2_verifies)

/-! ## §1. ★★ THE RECIPE. -/

/-- One selection of merged checks per declared target: `sel[i]` picks the checks whose product is
target `i`. -/
abbrev DecodeRecipe := List BoolVec

/-- **★★★ THE RECIPE IS CORRECT** when, for every target, the selected merged checks multiply to
exactly that target (lifted over the ancilla).  This is the WITNESS of `measuresOK`'s membership
claim, and it is what makes the outcome readable. -/
def recipeOK (g : SympGadget) (rec : DecodeRecipe) : Bool :=
  decide (rec.length = g.targets.length)
    && (List.range g.targets.length).all (fun i =>
         decide (row_combination (rec.getD i []) g.mergedS
                   = g.lift (g.targets.getD i [])))

/-- **THE DECODED OUTCOME**: the XOR of the outcomes of the selected merged checks. -/
def outcomeOf (sel : BoolVec) (outs : List Bool) : Bool :=
  ((sel.zip outs).filter (fun p => p.1)).foldl (fun acc p => xor acc p.2) false

/-- The logical outcome of target `i` under a recipe. -/
def logicalOutcome (rec : DecodeRecipe) (outs : List Bool) (i : Nat) : Bool :=
  outcomeOf (rec.getD i []) outs

/-! ## §2. ★★ WHAT A CORRECT RECIPE ENTAILS. -/

/-- **★★★ EVERY TARGET IS THE PRODUCT OF ITS SELECTED CHECKS.**  So `logicalOutcome i` is the
outcome of exactly target `i` — the operator the program declared, not some other element of the
merged group. -/
theorem recipe_reconstructs_each_target (g : SympGadget) (rec : DecodeRecipe)
    (h : recipeOK g rec = true) (i : Nat) (hi : i < g.targets.length) :
    row_combination (rec.getD i []) g.mergedS = g.lift (g.targets.getD i []) := by
  have h2 : (List.range g.targets.length).all (fun i =>
      decide (row_combination (rec.getD i []) g.mergedS
                = g.lift (g.targets.getD i []))) = true :=
    ((Bool.and_eq_true _ _).mp h).2
  have hmem : i ∈ List.range g.targets.length := List.mem_range.mpr hi
  exact of_decide_eq_true (List.all_eq_true.mp h2 i hmem)

/-- A correct recipe supplies one selection per target — no target is left undecodable. -/
theorem recipe_covers_every_target (g : SympGadget) (rec : DecodeRecipe)
    (h : recipeOK g rec = true) : rec.length = g.targets.length :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

/-! ## §3. ★★ THE `lp15` RECIPE. -/

/-- `lpX0`'s merged X-checks `X₂Xₐ` (row 6) and `X₃Xₐ` (row 7) multiply to `X₂X₃` — the ancilla
cancels.  That product IS the target, so the logical outcome is the XOR of those two checks. -/
def lpX0Recipe : DecodeRecipe :=
  [ [false, false, false, false, false, false, true, true,
     false, false, false, false, false, false] ]

/-- **★★★ THE RECIPE VERIFIES ON THE REAL CODE.** -/
theorem lpX0Recipe_ok : recipeOK lpX0 lpX0Recipe = true := by decide

/-- **★★ AND THE GADGET IT DECODES IS ITSELF VERIFIED** — the two obligations compose: the merge
measures `X̄₀`, and this is how its outcome is read. -/
theorem lpX0_verified_and_decodable :
    lpX0.verify = true ∧ recipeOK lpX0 lpX0Recipe = true :=
  ⟨lpX0_verifies, lpX0Recipe_ok⟩

/-- The `t = 2` gadget's recipe: rows 6,7 give `X̄₀`; rows 8,9 give `X̄₁`.  Each target gets its own
selection, so the two outcomes are read independently from one merge. -/
def lpBatch2Recipe : DecodeRecipe :=
  [ [false, false, false, false, false, false, true, true, false, false,
     false, false, false, false, false, false]
  , [false, false, false, false, false, false, false, false, true, true,
     false, false, false, false, false, false] ]

/-- **★★★ A `t = 2` BATCH IS DECODABLE — TWO OUTCOMES FROM ONE MERGE.**  This is what high-rate
surgery has to deliver, and it is now checked rather than assumed. -/
theorem lpBatch2Recipe_ok : recipeOK lpBatch2 lpBatch2Recipe = true := by decide

theorem lpBatch2_verified_and_decodable :
    lpBatch2.verify = true ∧ recipeOK lpBatch2 lpBatch2Recipe = true :=
  ⟨lpBatch2_verifies, lpBatch2Recipe_ok⟩

/-! ## §4. ★★★ WRONG RECIPES ARE REJECTED. -/

/-- **⚠★★★ A RECIPE THAT DECODES TO A DIFFERENT OPERATOR IS REJECTED.**  Selecting merged X-checks
`{0,7,12}` and `{1,8,13}` yields `X₀X₁X₇X₈X₁₂X₁₃` — a genuine element of the merged group, and NOT
the declared target.  A verifier that checked only "the selection is some valid combination" would
accept it; this one compares against the target. -/
theorem wrong_operator_recipe_rejected :
    recipeOK lpX0 [ [true, true, false, false, false, false, false, false,
                     false, false, false, false, false, false] ] = false := by decide

/-- **⚠★★ AN EMPTY SELECTION IS REJECTED** — it decodes to the identity, which reads nothing. -/
theorem empty_recipe_rejected :
    recipeOK lpX0 [ List.replicate 14 false ] = false := by decide

/-- **⚠★★ A RECIPE MISSING A TARGET IS REJECTED** — a `t = 2` merge with one selection leaves an
outcome unreadable, so the batch does not deliver two answers. -/
theorem short_recipe_rejected :
    recipeOK lpBatch2 [ lpBatch2Recipe.getD 0 [] ] = false := by decide

/-- **★★ AND SWAPPING THE TWO SELECTIONS IS REJECTED** — the recipe must say WHICH outcome belongs
to which target, not merely that both are decodable. -/
theorem swapped_recipe_rejected :
    recipeOK lpBatch2 [ lpBatch2Recipe.getD 1 [], lpBatch2Recipe.getD 0 [] ] = false := by decide

/-! ## §5. ⚠ THE LIMIT, AS A THEOREM. -/

/-- **⚠★★ THE RECIPE IS COMBINATORIAL, NOT PROBABILISTIC.**  `recipeOK` fixes WHICH checks to XOR;
it says nothing about the outcome DISTRIBUTION.  Exhibited: the same verified recipe returns
different logical outcomes on different syndrome traces — as it must, since the outcome is random —
so `recipeOK = true` is a statement about the decoder, never about the state.

Closing this needs measurement semantics the PPM layer does not carry: `PPMStmt` has outcome slots,
but `apply_PPM_pos`/`apply_PPM_neg` are branch SELECTORS, not a probability model. -/
theorem recipe_is_not_a_distribution :
    logicalOutcome lpX0Recipe (List.replicate 14 false) 0 = false
    ∧ logicalOutcome lpX0Recipe
        [false, false, false, false, false, false, true, false,
         false, false, false, false, false, false] 0 = true := by
  refine ⟨by decide, by decide⟩

/-- **★ AND THE DECODE IS LINEAR IN THE SYNDROME** — flipping one selected check's outcome flips the
logical outcome, which is the sense in which the recipe is a parity check on the syndrome. -/
theorem decode_flips_with_a_selected_check :
    logicalOutcome lpX0Recipe
        [false, false, false, false, false, false, true, false,
         false, false, false, false, false, false] 0
      ≠ logicalOutcome lpX0Recipe
        [false, false, false, false, false, false, true, true,
         false, false, false, false, false, false] 0 := by decide

/-- ...and an UNSELECTED check's outcome does not affect it — the recipe reads only its own
checks. -/
theorem decode_ignores_unselected_checks :
    logicalOutcome lpX0Recipe
        [true, false, false, false, false, false, false, false,
         false, false, false, false, false, false] 0
      = logicalOutcome lpX0Recipe (List.replicate 14 false) 0 := by decide

/-! ## §6. THE GATE. -/

#verify_clean recipe_reconstructs_each_target
#verify_clean recipe_covers_every_target
#verify_clean lpX0Recipe_ok
#verify_clean lpX0_verified_and_decodable
#verify_clean lpBatch2Recipe_ok
#verify_clean lpBatch2_verified_and_decodable
#verify_clean wrong_operator_recipe_rejected
#verify_clean empty_recipe_rejected
#verify_clean short_recipe_rejected
#verify_clean swapped_recipe_rejected
#verify_clean recipe_is_not_a_distribution
#verify_clean decode_flips_with_a_selected_check
#verify_clean decode_ignores_unselected_checks

end FormalRV.QEC.Semantics.BD
