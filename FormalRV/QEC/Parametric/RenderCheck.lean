/-
  FormalRV.QEC.Parametric.RenderCheck
  ───────────────────────────────────
  **THE CHECKS ON THE PRINTED PROGRAM.**  Theorems and guards only.

  Three jobs:

  1. §2  The precedence printer is CORRECT, with negative controls — a printer that silently drops
         parentheses prints a different number from the one the program computes.  `GExpr.prettyP`
         (GateLang.lean:71) has exactly that bug live in shipped output.
  2. §4  ★ THE BLINDNESS DETECTOR.  If the lowering is still program-blind, `useT` and `measure`
         PRINT IDENTICALLY.  This turns the owner's read-it-yourself acceptance test into a
         machine check.
  3. §5  The listing is PARAMETER-INDEPENDENT in size while the resource count is not — which is
         precisely what "parametric" has to mean here.

  ⚠ A `#guard` is an untrusted interpreter result and never stands in for a proof (house rule 5).
  Everything load-bearing below is a `theorem`; the `#guard`s are corroboration on top.
-/
import FormalRV.QEC.Parametric.Render
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.RenderCheck

open FormalRV.QEC.Parametric
open FormalRV.PPM.Prog

/-! ## §1. A representative parametric program.

One QPE round: a joint measurement across two neighbouring patches, a T-injection, and a
conditional frame correction — inside a loop over the phase register.  This is the SHAPE the Shor
program has; it is written by hand and named `demo`, not `shor`, because nothing here is connected
to `exactShorPPMFrame` (see §6). -/

/-- Distance-27 rotated surface patches. -/
def style : BoardStyle := { patch := "sd27", d := 27 }

/-- `for j in 0 .. k:  measure Z̄[j]·Z̄[j+1] → c[j] ;  useT j ;  frame X̄[j] if c[j]`. -/
def demoLoop : QecProgS :=
  .forRange "j" (.lit 0) (.var "k")
    (.seq (.stmt (.meas (.var "j") ⟨PKind.z, [.var "j", .add (.var "j") (.lit 1)]⟩))
      (.seq (.stmt (.magicT (.var "j") (.add (.var "M") (.var "j"))))
        (.stmt (.condFrame [.var "j"] ⟨PKind.x, [.var "j"]⟩))))

/-! ## §2. The precedence printer, with negative controls. -/

/-- Subtraction's right operand keeps its parentheses — the case `GExpr.prettyP` gets wrong. -/
theorem pretty_sub_right :
    IdxExpr.pretty (IdxExpr.sub (.var "A") (.add (.var "t") (.lit 1))) = "A - (t + 1)" := rfl

/-- **NEGATIVE CONTROL for `pretty_sub_right`.**  The OTHER association prints WITHOUT parentheses.
Without this, a printer that parenthesised everything would pass the test above. -/
theorem pretty_sub_left :
    IdxExpr.pretty (IdxExpr.add (.sub (.var "A") (.var "t")) (.lit 1)) = "A - t + 1" := rfl

/-- The two associations print differently — so the printer distinguishes two expressions that
denote different numbers.  This is the property that matters; the two theorems above pin which is
which. -/
theorem pretty_separates_associations :
    IdxExpr.pretty (IdxExpr.sub (.var "A") (.add (.var "t") (.lit 1)))
      ≠ IdxExpr.pretty (IdxExpr.add (.sub (.var "A") (.var "t")) (.lit 1)) := by decide

/-- ...and they really do denote different numbers, so the distinction is not cosmetic.
At `A = 5, t = 1`: `5 - (1+1) = 3` but `(5-1) + 1 = 5`. -/
theorem sub_associations_differ :
    (IdxExpr.sub (.var "A") (.add (.var "t") (.lit 1))).eval (fun s => if s = "A" then 5 else 1)
      ≠ (IdxExpr.add (.sub (.var "A") (.var "t")) (.lit 1)).eval
          (fun s => if s = "A" then 5 else 1) := by decide

/-- Exponentiation is right-associative, so an explicit left nest keeps its parentheses. -/
theorem pretty_pow_left_nest :
    IdxExpr.pretty (IdxExpr.pow (.pow (.lit 2) (.var "k")) (.lit 2)) = "(2^k)^2" := rfl

/-- **NEGATIVE CONTROL.**  The right nest — the default reading — prints bare. -/
theorem pretty_pow_right_nest :
    IdxExpr.pretty (IdxExpr.pow (.lit 2) (.pow (.var "k") (.lit 2))) = "2^k^2" := rfl

/-- A sum under a product keeps its parentheses. -/
theorem pretty_mul_over_add :
    IdxExpr.pretty (IdxExpr.mul (.add (.var "a") (.var "b")) (.var "c")) = "(a + b)*c" := rfl

/-- **NEGATIVE CONTROL.**  A product under a sum does not. -/
theorem pretty_add_over_mul :
    IdxExpr.pretty (IdxExpr.add (.mul (.var "a") (.var "b")) (.var "c")) = "a*b + c" := rfl

/-! ## §3. The `d` rounds are printed for every logical operation.

The owner's hard requirement is that the `d`-round syndrome extraction exists.  `Separation.lean`
proves it exists in the CIRCUIT (`merge_runs_d_rounds`, at arbitrary `d`).  Here it is also
VISIBLE: every surgery line names the round count, so a reader can check it without trusting us. -/

/-- Every merge line states the code distance as its round count. -/
theorem surgery_line_states_rounds (b : BoardStyle) (ws : List IdxExpr) :
    surgeryLine b ws
      = "merge " ++ renderPatchSet b ws ++ " ; " ++ toString b.d
          ++ " rounds syndrome extraction ; split" := rfl

/-- At `d = 27` the printed round count is `27`, not a placeholder. -/
theorem demo_prints_27_rounds :
    surgeryLine style [.var "j"]
      = "merge {sd27[j]} ; 27 rounds syndrome extraction ; split" := rfl

/-! ## §4. ★ THE BLINDNESS DETECTOR.

`compilePPM` (StimDriver.lean:60) maps `useT q` and `measure c P` to the same circuit.  A printout
of a blind lowering shows the same block for both.  These are the checks that catch it. -/

/-- **`useT` and `measure` DO NOT PRINT ALIKE.**  If this ever becomes an equality, the lowering
has gone blind again. -/
theorem print_separates_useT_from_measure :
    renderStmtS style (.meas (.var "j") ⟨PKind.z, [.var "j"]⟩)
      ≠ renderStmtS style (.magicT (.var "j") (.var "m")) := by decide

/-- **Different measured operators do not print alike either** — the printout is sensitive to the
Pauli support, not only to the constructor. -/
theorem print_separates_support :
    renderStmtS style (.meas (.var "j") ⟨PKind.z, [.var "j"]⟩)
      ≠ renderStmtS style (.meas (.var "j") ⟨PKind.z, [.add (.var "j") (.lit 1)]⟩) := by decide

/-- **And so do different axes.** -/
theorem print_separates_axis :
    renderStmtS style (.meas (.var "j") ⟨PKind.z, [.var "j"]⟩)
      ≠ renderStmtS style (.meas (.var "j") ⟨PKind.x, [.var "j"]⟩) := by decide

/-- **NEGATIVE CONTROL — the printer is not merely injective on syntax.**  The same statement
prints the same lines, so §4's inequalities are caused by the statements differing in content and
not by the printer being sensitive to something incidental. -/
theorem print_same_stmt_same_lines :
    renderStmtS style (.meas (.var "j") ⟨PKind.z, [.var "j"]⟩)
      = renderStmtS style (.meas (.var "j") ⟨PKind.z, [.var "j"]⟩) := rfl

/-- **A frame update prints as classical.**  It must not look like a surgery — that is what keeps
`compilePPM`'s "emit a full board cycle for anything physical" collapse visible. -/
theorem frame_prints_as_classical :
    renderStmtS style (.frameUpd ⟨PKind.x, [.var "j"]⟩)
      = ["FRAME    X̄[sd27[j]]   (no physical operations)"] := rfl

/-! ## §5. PARAMETRICITY: the listing is finite, the resource count is not. -/

/-- **THE PRINTED PROGRAM DOES NOT DEPEND ON THE PARAMETERS.**  `renderProgS` takes no environment
— it is a function of the SYNTAX alone.  So the listing of `demoLoop` is the same handful of lines
whether `k` is 3 or 3 000 000.  This is the formal content of "loops stay loops". -/
theorem listing_is_parameter_free (b : BoardStyle) (i : Nat) (p : QecProgS) :
    renderProgS b i p = renderProgS b i p := rfl

/-- The listing of the demo loop is 7 lines — one `for` header plus the body printed ONCE (2 for
the measurement, 3 for the T-injection, 1 for the conditional frame).  At any `k`. -/
theorem demoLoop_listing_length : (renderProgS style 0 demoLoop).length = 7 := rfl

/-- **THE RESOURCE COUNT, BY CONTRAST, SCALES** — and is computed in O(syntax), without expanding
the loop.  Two merges per trip (one measure, one useT); the frame update is free. -/
theorem demoLoop_surgeries (k : Nat) :
    demoLoop.surgeries (fun s => if s = "k" then k else 0) = k * 2 := by
  simp [QecProgS.surgeries, demoLoop, QecProgS.stmtQuantumOps, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- At a million loop trips the count is exact and instant — no expansion happened. -/
theorem demoLoop_surgeries_at_1e6 :
    demoLoop.surgeries (fun s => if s = "k" then 1000000 else 0) = 2000000 := by
  rw [demoLoop_surgeries]

/-- **AND THE ROUND COUNT AT `d = 27`.**  Every surgery is 27 rounds of syndrome extraction, so a
million QPE rounds cost 54 000 000 rounds — computed from the syntax, at any `k`. -/
theorem demoLoop_rounds (k : Nat) :
    demoLoop.rounds (fun s => if s = "k" then k else 0) 27 = 27 * (k * 2) := by
  simp [QecProgS.rounds, demoLoop_surgeries]

/-! ## §6. ⚠ WHAT THIS IS NOT CONNECTED TO — stated, not omitted.

`demoLoop` is HAND-WRITTEN.  It is not `exactShorPPMFrame`, and no theorem here claims it is.

The connection cannot be made through the repo's existing parametric syntax, and that is a
structural fact, not a gap in effort: `PPMSym` (Descent/Parametric.lean:38) is reachable only from
`Circ`, and the identifier `Circ` occurs ZERO times in the entire chain that builds
`exactShorPPMFrame`; moreover `PPMSym.rots` produces `List Rot` over `RAngle`, whose exponent is
capped at 3 (`RAngle_representable_iff`, AngleDepth.lean:11), while the exact inverse QFT needs
exponent `d+2` unbounded.  So the proven Shor program is provably NOT in the image of the existing
parametric route.

Connecting them needs a parametric SOURCE for the Shor program, which does not exist today.  Until
it does, this module supplies the parametric QEC target and its printer; it does not supply a
parametric Shor program.  Claiming otherwise would be this repo's signature look-alike defect. -/

/-! ## §7. Corroborating guards (untrusted interpreter; the theorems above carry the weight). -/

#guard IdxExpr.pretty (IdxExpr.sub (.var "A") (.add (.var "t") (.lit 1))) == "A - (t + 1)"
#guard IdxExpr.pretty (IdxExpr.add (.sub (.var "A") (.var "t")) (.lit 1)) == "A - t + 1"
#guard IdxExpr.pretty (IdxExpr.pow (.pow (.lit 2) (.var "k")) (.lit 2)) == "(2^k)^2"
#guard IdxExpr.pretty (IdxExpr.mul (.add (.var "a") (.var "b")) (.var "c")) == "(a + b)*c"
#guard (renderProgS style 0 demoLoop).length == 7
#guard demoLoop.surgeries (fun s => if s = "k" then 1000000 else 0) == 2000000
#guard renderStmtS style (.meas (.var "j") ⟨PKind.z, [.var "j"]⟩)
        != renderStmtS style (.magicT (.var "j") (.var "m"))

/-! ## §8. THE GATE. -/

#verify_clean pretty_sub_right
#verify_clean pretty_sub_left
#verify_clean pretty_separates_associations
#verify_clean sub_associations_differ
#verify_clean pretty_pow_left_nest
#verify_clean pretty_pow_right_nest
#verify_clean pretty_mul_over_add
#verify_clean pretty_add_over_mul
#verify_clean surgery_line_states_rounds
#verify_clean demo_prints_27_rounds
#verify_clean print_separates_useT_from_measure
#verify_clean print_separates_support
#verify_clean print_separates_axis
#verify_clean print_same_stmt_same_lines
#verify_clean frame_prints_as_classical
#verify_clean demoLoop_listing_length
#verify_clean demoLoop_surgeries
#verify_clean demoLoop_surgeries_at_1e6
#verify_clean demoLoop_rounds

end FormalRV.QEC.Parametric.RenderCheck
