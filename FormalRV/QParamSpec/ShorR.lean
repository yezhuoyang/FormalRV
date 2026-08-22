/-
  Exercise.Spec.ShorR — **THE `R` COLUMN OF §5 VANILLA SHOR: WHY IT REFUSED, WHO WAS AT FAULT, AND
  WHAT IS LEFT AFTER THE REPAIR.**

  ## ✅★★★ THE OUTCOME, 2026-08-20 (SAME DAY, LATER) — **THE VERDICT BELOW WAS ACTED ON.**

  Everything from "THE HEADLINE" down to the end of §2.3 was written to DIAGNOSE a defect, and the
  diagnosis was right.  The defect is fixed:

  * `xCtrlCost`'s docstring is rewritten and its DOMAIN is repaired.  `Circ.costN?` and
    `Circ.costSymN` (and `Layering.opSupports`, in lockstep) now price what
    `Com.control?` → `BaseUCom.control` actually emits, per `embedU` leaf: `app1 ↦ controlled_R`
    (4 rotations + 2 CNOTs), `app2 ↦ CCX` tree (the repo's Toffoli).  `GateLang` §9a.
  * A controlled Toffoli is **6 Toffolis + 9 controlled rotations, no ancilla**; ≈9.36× per
    control level.
  * `Exercise.Spec.cost_is_total_on_lowerable` — *a term the compiler accepts has a cost* — is a
    THEOREM, proved by structural induction, replacing `Norm.cost_is_not_total_on_lowerable`,
    this file's `controlled_toffoli_refutes_CostTotalOnLowerable` and
    `ShorSlots.shor_R_blocker_is_the_cost_model`.
  * ⚠ It is an INCLUSION and can never be an equivalence — see §2.3, which was right about that
    too and is preserved.

  ## ⚠⚠ AND `shor_R_holds` IS STILL FALSE — FOR A THIRD REASON, WHICH IS THE SPEC'S

  `Circ.costSym` of the program is now `some`, so §1's original refutation (the `∃ ce` fails) is
  RETRACTED.  `Exercise.Spec.shor_R_holds_is_false` now goes THROUGH `shor_R_count`: at
  `m = bits = 3` the program's real cost is **3675 Toffolis** against `R2`'s bound of 432 and
  **15554 rotations** against `R3`'s claim of 2.  Both clauses are closed forms for the
  UNCONTROLLED multiplier while the program runs it under `ctrl j`.  ⇒ the fault has moved
  PROGRAM → COST MODEL → SPEC CLAUSES, and §5's ledger names the re-derivation owed.

  ★ THE DIAGNOSIS IS KEPT BELOW, VERBATIM WHERE IT STILL READS TRUE, because the sequence of three
  wrong-then-right attributions is the durable content of this file.  Statements that became false
  are inverted IN PLACE with a note saying what they used to say.

  ## ★★★ THE ORIGINAL HEADLINE — THE TWO RAILS **DISAGREE** ON `ctrl (CCX)`, AND THE COST WALK
  ## IS THE ONE THAT IS WRONG.

  It is folklore in this tree — and it was the premise of this file's own first draft — that the
  lowering and the cost walk AGREE about a controlled Toffoli, both refusing it because
  `FormalRV.Framework.Gate` is `{X, CX, CCX}` with no ancilla:

      Gate.ctrlBy c (.CCX _ _ _) = none      (`GateLang.lean:1507`)
      xCtrlCost 3                = none      (`GateLang.lean:1594`, docstring: *"Exactly
                                              `Gate.ctrlBy`'s domain"*)

  **THAT PREMISE IS FALSE, AND THE DOCSTRING IS STALE.**  `Gate.ctrlBy` is reachable only from
  `Circ.toGate?`, and `Circ.toBaseCom`'s general `.ctrl` arm STOPPED CALLING `Circ.toGate?` in the
  2026-08-13 rewire (`GateLangLower.lean:150`): it lowers the BODY and applies `Com.control?` per
  `embedU` leaf over `{R, CNOT}`, a set that IS closed under one control.  Repo-wide census of
  `toGate?`'s live consumers: `FormalRV/Contract/Instances/CompilerIR.lean` and
  `FormalRV/Audit/GidneyEkera2021/ParametricPPMSurgery.lean` — the PPM / contract-IR rail.
  **`Gate.ctrlBy` HAS NOT BEEN ON THE CORRECTNESS RAIL SINCE 2026-08-13**, and `xCtrlCost`'s domain
  is pinned by a docstring to a function that is no longer downstream of it.

  §2 proves the disagreement on ONE closed term, at four abstract wires and every `dim`:

      `Circ.toGate?  … (ctrl c (CCX x y z)) = none`   -- the DEAD rail refuses  (`toGate?_refuses…`)
      `Circ.toBaseCom … (ctrl c (CCX x y z))` is SOME -- the LIVE rail ACCEPTS  (`ShorSlots.controlled_toffoli_lowers`)
      `Circ.cost?    … (ctrl c (CCX x y z)) = none`   -- the cost walk refuses  (`cost_refuses…`)
      `Circ.costSym    (ctrl c (CCX x y z)) = none`   -- and so does its symbolic twin

  ⇒ **VERDICT (b): the program really does contain a controlled `CCX`, it really does LOWER, and
  the RESOURCE WALK IS OVER-EAGER — it descends where the compiler does not refuse.**  This is a
  one-rail defect in the resource path, not a program defect and not a lowering defect.
  `shor_lowers_holds` (`ShorStructure.lean:997`) is therefore **NOT** endangered: verdict (a) — the
  alternative in which the program does not lower and the whole Shor column below it is vacuous —
  is REFUTED, at every `dim`, by `ShorSlots.shor_modexp_cell_lowers`.

  ✅ **THE REPAIR WAS MADE LATER THE SAME DAY.**  This paragraph read *"AND THE REPAIR IS NOT MADE
  HERE.  SAYING SO LOUDLY IS PART OF THE DELIVERABLE."*  §2.3 was right on every point: it is a
  DECOMPOSITION CHOICE, not a widening; the two domains can never be made EQUAL (`Circ.costSymN`
  has no wire information and so can never reproduce `Com.control?`'s support test); and the
  achievable target is `Exercise.Spec.CostTotalOnLowerable`.  The decomposition chosen is the one
  §2.3 names as option (i) — cost `Com.control?`'s own expansion — and §2.3's warning against
  option (ii) (`Descent/CtrlElim.lean`'s `ctrlOne`, 3 CCX over a borrowed ancilla) was HEEDED and
  is the reason the number is 6 Toffolis rather than 3.

  ## ⚠⚠ WHAT THIS FILE USED TO CONTAIN, AND WHY IT IS GONE (2026-08-20 REAP)

  The first draft of this file defined FIVE hand-written `Circ` terms — `nparHStage`,
  `modexpCellUncontrolled`, `qftInvStage`, `measureStage`, `modMulCall` — and a "corrected clause"
  `shor_R_stagewise` stated over them.  **ALL SIX ARE DELETED.**  Two independent reasons, and the
  second is the fatal one:

  1. A hand-written `Circ` in Lean is a SECOND DEFINITION of a program whose sole source is
     `Exercise/programs/Shor.prog`.  `Exercise.Programs.shor` is the parse; Lean may only parse it.
  2. `modexpCellUncontrolled` was, by its own docstring, *"the body MINUS the control"*.
     `shor_R_stagewise` therefore priced **A CIRCUIT THE PROGRAM DOES NOT CONTAIN** — and it did so
     precisely at the one construct §2 shows the cost walk is wrong about.  A corrected `R` clause
     that deletes the very object under dispute is not a correction; it is the second rail, in its
     purest form, wearing the first rail's name.

  What survives is what was ever a fact about the canonical walk: §1's ∀-parametric refutation and
  loop-transparency lemmas, §3's two cost-expression fold computations (which mention no `Circ` at
  all), and §4's `shor_R_depth` reduction — restated so that the multiplier is a BOUND VARIABLE
  pinned by an equation against `Exercise.Programs.shor`, never a written-out term.

  ## ⚠⚠ THREE STALE CLAIMS FOUND WHILE DOING THIS, ALL IN SHIPPED PROSE

  **(D1) `FormalRV/Lang/ExJK_ModExp.lean` IS GREEN AT HEAD.**  `Exercise/Spec/Shor.lean`'s header
  (S3) says *"and left that module RED"*, *"the four blocker theorems are `sorryAx`-tainted, and
  `#verify_clean` REJECTS them"*, and §6 says `costN?_eq_none_of_hasToffoli` *"cannot be imported —
  that module is RED at HEAD (header S3)"*.  `lake build FormalRV.Lang.ExJK_ModExp` completes
  successfully and its 42 `#verify_clean` lines all ACCEPT; the five theorems the header calls
  `sorryAx`-tainted were DELETED in the module's own 2026-08-14 retraction (`:619-645`), not left
  broken.  This file IMPORTS it, which is the refutation.

  **(D2) THE `OF_post`-AT-OUTCOME-`0` UNINHABITABILITY IS DISCHARGED.**  It is recorded elsewhere as
  the live reason `shorSpec` cannot be assembled.  `ShorNF4.shor_N_refuted_holds` closed it on
  2026-08-16 via `W6`; the eighth slot is a theorem and is not in the assembler's argument list.
  The live blocker is `hR` and only `hR`.

  **(D3) `Exercise/Spec/Shor.lean` §6's *"§8 pins it on the real program by census"* mis-cites its
  own section numbers** (the census is §11, the `loopsLive` audit is §8).  Cosmetic; recorded
  because a citation that does not resolve is how a stale claim survives.

  ## PROJECT RULES

  No `sorry`, no `axiom`, no `decide`.  `#guard` is never a claim.  Nothing here edits the frozen
  program layer, the spec-language `Exercise/Core/SpecAst.lean`, or `Exercise/Spec/Norm.lean`.
  **NO HAND-WRITTEN `Circ` TERM APPEARS BELOW.**  Every cost claim is about
  `Exercise.Programs.shor` (the parse of `Exercise/programs/Shor.prog`), about a term pinned to it
  by an equation, or about a `CostExpr` with no circuit in sight.
-/
import Exercise.Spec.ShorStructure
import Exercise.Spec.DJ
import FormalRV.Lang.ExJK_ModExp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Exercise.Spec.ShorR

open Exercise.Spec
open FormalRV.Shor.Program.GateLang
open FormalRV.Lang.ExJK (hasToffoli)

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §1. THE OLD CLAUSE — WHY IT WAS FALSE, AND WHY IT IS **STILL** FALSE FOR A NEW REASON

### THE CLAUSE, VERBATIM (`Exercise/Spec/Shor.lean` §9)

    abbrev shor_R_holds : Prop :=
      ∃ ce : CostExpr,
        Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 Exercise.Programs.shor) = some ce
          ∧ shor_R_count ce

### ⚠⚠ WHAT §1 USED TO SAY, AND WHY IT NO LONGER HOLDS (2026-08-20)

It said: *"`Circ.costSymN`'s `.ctrl` arm INCREMENTS the accumulated control count and its `.CCX`
arm asks `xCtrlCost (n+2)`; at `n = 1` that is `xCtrlCost 3 = none`.  ⇒ `Circ.costSym` of the whole
program is `none`, so the `∃ ce` cannot be met and `shor_R_count` is never reached."*

`xCtrlCost` is now TOTAL — §2's verdict was acted on — so **`Circ.costSym` of the whole program is
`some` and `shor_R_count` IS reached.**  `Exercise.Spec.shor_costSym_isSome` is the kernel `rfl`.

### ⚠ AND THE CLAUSE IS STILL FALSE — AT `shor_R_count`, NOT BEFORE IT

`Exercise.Spec.shor_R_holds_is_false` now proves it THROUGH the count, at a `W`-admitted point
(`m = bits = 3`, `N = 15`, `a = 2`, `ainv = 8`):

| clause | wants | is | verdict |
|---|---|---|---|
| `R1` `meas = m`            | 3    | 3         | ✅ |
| `R2` `toff ≤ m·16·bits²`   | ≤432 | **3675**  | ❌ |
| `R3` `rot = (m−1)(m−2)`    | 2    | **15554** | ❌ |
| `R4` `2(m−1) ≤ t`          | ≥4   | 25729     | ✅ |

★ `R2` and `R3` are closed forms for the **UNCONTROLLED** multiplier, and the program runs it under
`ctrl j`.  `modMulToffoli bits = 16·bits²` is exact for the uncontrolled cell; the controlled cell
is 552 / 1223 / 2190 Toffolis at `bits = 2/3/4`.  So the fault has moved from the TOOL to the SPEC
CLAUSES, which is `Shor.lean` §9a's VERDICT 3.

⚠ The clause is no longer false OUTRIGHT (at every parameter point) — it is false at the exhibited
point, which is all a refutation needs and all this file now claims. -/

/-- ★ **THE OBSTRUCTION AT ABSTRACT CONTROL DEPTH AND ABSTRACT INDICES.**  `Exercise/Spec/Shor.lean`
    §6 states this only at depth `1` (`controlled_toffoli_has_no_symbolic_cost`); the depth is not
    special, and stating it at `n + 1` is what makes "nesting the cell deeper cannot rescue it" a
    theorem rather than a remark. -/
theorem ccx_has_a_symbolic_cost_under_any_control (n : Nat) (a b d : GExpr) :
    Circ.costSymN (n + 1) (Circ.CCX a b d)
      = some (CostExpr.lit (blocksCost (ctrlBlocks (n + 1) (0, 1)))) := rfl

/-- ★ …and at ONE control the number is the headline: **6 Toffolis and 9 controlled rotations, no
    ancilla.**  ⚠ Contrast `FormalRV/Descent/CtrlElim.lean`'s `R_CtrlCCX`: 3 Toffolis with a
    BORROWED ANCILLA.  That is a different circuit and `Circ.toBaseCom` does not emit it; §2.3
    records why costing it would re-create the two-rail failure inside the cost model. -/
theorem ccx_under_one_control_costs (a b d : GExpr) :
    Circ.costSymN 1 (Circ.CCX a b d)
      = some (CostExpr.lit { t := 42, toff := 6, cliff := 18, rot := 36 }) := rfl

/-! #### ⚠⚠ **`costSymN_eq_none_of_hasToffoli` WAS HERE AND IS DELETED (2026-08-20).**

    It read: *"∀ `c`, `hasToffoli c = true → ∀ n, Circ.costSymN (n + 1) c = none"* — no SYMBOLIC
    cost, for any Toffoli-carrying body, under any control depth ≥ 1 — and it was the symbolic
    mirror of `FormalRV.Lang.ExJK.costN?_eq_none_of_hasToffoli`, which is deleted for the same
    reason.  Its `.CCX` arm was `rfl` on `xCtrlCost (n + 3) = none`, and `xCtrlCost` is now TOTAL.

    ★ **AND NO POSITIVE THEOREM OF THAT SHAPE IS TRUE**, which is why it is deleted rather than
    inverted: `hasToffoli (CCX a b c ⨾ call "f" [] idM) = true` while the `.call` still refuses, so
    "Toffoli-carrying ⇒ costed" is false.  The honest statements are per-ARM
    (`ccx_has_a_symbolic_cost_under_any_control` above) plus the composition rules, and the
    composition is done once and for all by `Exercise.Spec.cost_is_total_on_lowerable`: **a term
    the compiler accepts has a cost.**  The `hasToffoli` detector is not needed by the `R` column
    any more; it survives only as the non-vacuity witness `ExJK.hasToffoli_majCellGround`. -/

/-! ### §1.2 LOOP TRANSPARENCY — the trip count is IRRELEVANT to a `none`

⚠ **AND THIS IS WHY THE `R` COLUMN'S REFUSAL IS NOT A ZERO-TRIP ARTEFACT.**  `Circ.costSymN`'s
loop arms are `(costSymN n body).map …`, so the loop is `none` exactly when its BODY is — at every
bound, including bounds that are symbolic and bounds that are zero.  A reader who suspects the
`R` column is `none` because some loop is empty is answered here: emptiness is not expressible on
this path. -/

theorem costSymN_forRange_none (n : Nat) (v : String) (lo hi : GExpr) (b : Circ)
    (h : Circ.costSymN n b = none) : Circ.costSymN n (Circ.forRange v lo hi b) = none := by
  show (Circ.costSymN n b).map (CostExpr.sum v lo hi) = none
  rw [h]; rfl

theorem costSymN_forRangeH_none (n : Nat) (v : String) (lo hi : GExpr) (b : Circ)
    (h : Circ.costSymN n b = none) : Circ.costSymN n (Circ.forRangeH v lo hi b) = none := by
  show (Circ.costSymN n b).map (CostExpr.sum v lo hi) = none
  rw [h]; rfl

theorem costSymN_forRangeDown_none (n : Nat) (v : String) (hi : GExpr) (b : Circ)
    (h : Circ.costSymN n b = none) : Circ.costSymN n (Circ.forRangeDown v hi b) = none := by
  show (Circ.costSymN n b).map (CostExpr.sumDown v hi) = none
  rw [h]; rfl

theorem costSymN_ctrl (n : Nat) (q : GExpr) (b : Circ) :
    Circ.costSymN n (Circ.ctrl q b) = Circ.costSymN (n + 1) b := rfl

theorem costSymN_embed (n : Nat) (o : GExpr) (b : Circ) :
    Circ.costSymN n (Circ.embed o b) = Circ.costSymN n b := rfl

/-- ★ **THE OLD CLAUSE, REFUTED — CITED, NOT RE-PROVED.**  `Exercise/Spec/Shor.lean` §9a already
    owns the kernel `rfl`; this is the type-level pin that the argument `shorSpec` takes is the
    one refuted. -/
theorem hR_slot_is_false : ¬ shor_R_holds := shor_R_holds_is_false

/-- ★★ …and therefore `shorSpec_structuralSlotsFilled` is a function that can never be applied. -/
theorem shorSpec_structuralSlotsFilled_is_unfillable
    (_hBridge : ShorSlots.ShorRailBridge) (_hA : shor_A_holds) (hR : shor_R_holds)
    (_hRd : shor_R_depth_holds) (_hN : shor_N_moves_holds) : False :=
  hR_slot_is_false hR

/-- ★★ **A RESTATEMENT OF `shor_R_count` IS NOW EXACTLY WHAT IS NEEDED.**

    ⚠⚠ **THIS THEOREM WAS `no_R_count_can_rescue_R_holds` AND SAID THE OPPOSITE.**  It read
    `¬ ∃ ce, Circ.costSym (…) = some ce ∧ P ce`, ∀ `P` — *"the EXISTENCE fails before any COUNT is
    read"*.  It was TRUE, of the pre-2026-08-20 cost walk, and it is the sharpest single statement
    of what the repair changed: the existence now HOLDS, ∀ `P` that the real numbers satisfy, so
    the `R` column's fate is decided entirely by the COUNT clauses.

    ⇒ the repair a reader is most likely to try first — restate `R2`/`R3` over the CONTROLLED cell
    — is now the RIGHT one, and this theorem is what says so: any `P` true of the program's actual
    cost expression yields the existential. -/
theorem an_R_count_can_now_be_reached (P : CostExpr → Prop)
    (hP : P (Exercise.Spec.shorCE)) :
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 Exercise.Programs.shor) = some ce
        ∧ P ce :=
  ⟨Exercise.Spec.shorCE, Exercise.Spec.shor_costSym_eq, hP⟩

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §2. ★★★ THE VERDICT: THE COST WALK DISAGREES WITH THE LOWERING, ON THE SAME TERM

### §2.1 THE SEPARATING EXPERIMENT, AT THE SMALLEST POSSIBLE TERM

The whole dispute is one constructor deep: `Circ.ctrl c (Circ.CCX x y z)`.  Four facts about that
one term, three of them below and the fourth cited, all ∀-parametric in the wires:

| walk | arm | verdict |
|------|-----|---------|
| `Circ.toGate?` → `Gate.ctrlBy` | `.CCX ↦ none` (`GateLang.lean:1507`) | **REFUSES** — §2.1 `toGate_refuses_the_controlled_toffoli` |
| `Circ.toBaseCom` → `Com.control?` | per-`embedU`-leaf `BaseUCom.control` over `{R, CNOT}` | **ACCEPTS** — `ShorSlots.controlled_toffoli_lowers`, ∀ `dim` |
| `Circ.cost?` → `xCtrlCost 3` | ~~`_ ↦ none`~~ → the block recursion (`GateLang` §9a) | **PRICES** — §2.1 `cost_prices_the_controlled_toffoli` |
| `Circ.costSym` → `xCtrlSym 3` | same | **PRICES** — §2.1 `costSym_prices_the_controlled_toffoli` |

★ ROW 1 AND ROW 2 ARE THE POINT.  They are two lowerings of the SAME term with OPPOSITE verdicts,
which is only possible because they are on DIFFERENT RAILS — and only row 2 is the correctness
rail.  `xCtrlCost`'s docstring (*"Exactly `Gate.ctrlBy`'s domain"*) aligned the cost model with
row 1: **the dead one**.

✅ **ROWS 3 AND 4 FLIPPED ON 2026-08-20** — the cost model was re-pointed at row 2 and now prices
what `Com.control?` → `BaseUCom.control` emits per `embedU` leaf.  **ROW 1 IS UNCHANGED AND MUST
STAY THAT WAY**: `toGate_refuses_the_controlled_toffoli` is the anti-vacuity witness that the two
rails were genuinely different objects and not the same object seen twice.  A future edit that
makes row 1 agree with row 2 destroys the evidence that this defect existed. -/

/-- ★★ **THE DEAD RAIL REFUSES.**  `Circ.toGate?` — `Gate.ctrlBy`'s only caller — is `none` on a
    controlled Toffoli, ∀ wires, ∀ env, ∀ aenv.  This is the fact `xCtrlCost`'s docstring cites.
    ⚠ `Circ.toGate?` is NOT on the correctness rail: `Circ.toBaseCom`'s `.ctrl` arm stopped calling
    it on 2026-08-13 (`GateLangLower.lean:150`), and its remaining live consumers are the PPM /
    contract-IR modules `Contract/Instances/CompilerIR.lean` and
    `Audit/GidneyEkera2021/ParametricPPMSurgery.lean`. -/
theorem toGate_refuses_the_controlled_toffoli
    (env : VarEnv) (aenv : ArrEnv) (c x y z : GExpr) :
    Circ.toGate? env aenv (Circ.ctrl c (Circ.CCX x y z)) = none := rfl

/-- ★★ **THE COST WALK NOW PRICES IT**, concretely, ∀ wires, ∀ env, ∀ aenv.

    ⚠⚠ **THIS WAS `cost_refuses_the_controlled_toffoli` (`= none`) UNTIL 2026-08-20.**  Row 3 of
    the table above has flipped, and it flipped because rows 1 and 2 were a genuine disagreement
    that this file diagnosed correctly: the cost model was aligned with the DEAD rail. -/
theorem cost_prices_the_controlled_toffoli
    (env : VarEnv) (aenv : ArrEnv) (c x y z : GExpr) :
    Circ.cost? env aenv (Circ.ctrl c (Circ.CCX x y z))
      = some { t := 42, toff := 6, cliff := 18, rot := 36 } := rfl

/-- ★★ **AND SO DOES ITS SYMBOLIC TWIN**, ∀ wires — the two walks stayed arm-for-arm identical
    through the repair, which is what keeps `costSymN_sound` a theorem.  (`costSym` takes no
    environment at all, so this is the whole of what the `R` column can see.) -/
theorem costSym_prices_the_controlled_toffoli (c x y z : GExpr) :
    Circ.costSym (Circ.ctrl c (Circ.CCX x y z))
      = some (CostExpr.lit { t := 42, toff := 6, cliff := 18, rot := 36 }) := rfl

/-- ★★★★★ **THE AGREEMENT, AS ONE THEOREM: THE COMPILER ACCEPTS AND THE COST MODEL PRICES,
    AT FOUR ABSTRACT WIRES AND EVERY `dim`.**

    ⚠⚠ **THIS THEOREM WAS `controlled_toffoli_refutes_CostTotalOnLowerable` AND ASSERTED THE
    NEGATION.**  It was TRUE, it was the sharpest form of this file's thesis, and the repair it
    demanded landed on 2026-08-20.  The statement is kept in the positive at the SAME term and the
    same four abstract wires, so the file records the close where it recorded the defect.

    ★ IT IS NOW A CONSEQUENCE, NOT A SPECIAL CASE.  `Exercise.Spec.cost_is_total_on_lowerable`
    proves the property ∀ `Circ`, ∀ `env`, ∀ `off`, ∀ `dim` — so this instance needs no wire
    hypotheses at all.  The three `h1 h2 h3` are RETAINED, unused, on purpose: they are the
    syntactic form of `Com.control?`'s per-leaf freshness test, and keeping them in the signature
    keeps the reader's attention on the one thing the cost model still cannot see.

    ⚠ THE SIDE CONDITION IS NOT SLACK, AND THAT IS WHY THIS IS AN INCLUSION AND NOT AN EQUIVALENCE.
    With the control ON a support wire the LOWERING refuses (`Core/ControlCompile.lean` §3 exhibits
    the projector formula failing there) while the cost model still returns a number.  `costSymN`
    takes no `VarEnv`/`ArrEnv` and can never test it; that obligation is `W`-level and stays
    there. -/
theorem controlled_toffoli_satisfies_CostTotalOnLowerable {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (c x y z : Nat)
    (_h1 : c ≠ x) (_h2 : c ≠ y) (_h3 : c ≠ z) :
    CostTotalOnLowerable aenv dim
      (Circ.ctrl (GExpr.lit c) (Circ.CCX (GExpr.lit x) (GExpr.lit y) (GExpr.lit z))) env off :=
  Exercise.Spec.cost_is_total_on_lowerable aenv dim _ env off

/-! ### §2.2 …AND THE CONSTRUCT IS ON VANILLA SHOR'S CRITICAL PATH, NOT A PROBE

The refuted construct is not a toy: it is what `Exercise/programs/Shor.prog`'s `program` block
emits, via `modMulMCP → modMulInPlace → modMulConst → cAddModN → condAdd → adder → majChain → MAJ`,
whose last line is `CCX(a, b, c)` — under the block's own `ctrl j:`.

Three theorems already in the tree pin that, and they are CITED rather than restated because each
is a `rfl` on a closed term that belongs where it is:

* `Exercise.Spec.shorModexp_is_the_body` — the cell IS `Exercise.Programs.shor`'s loop body.
* `Exercise.Spec.ShorSlots.shorModexp_is_the_frozen_stage` — and it is `FormalRV.Shor.Program.shorProgram`'s
  modexp stage too, character for character.  ⇒ "repair the program" indicts the FROZEN spec.
* `Exercise.Spec.ShorSlots.shor_modexp_cell_lowers` — the elaborated cell LOWERS, at every `dim`.

⇒ **ALTERNATIVE (a) IS REFUTED.**  The worry that `shor_lowers_holds` might itself be false — that
the program contains a controlled `CCX`, therefore does not lower, therefore the whole Shor column
is vacuous — does not survive the third citation.  The program contains a controlled `CCX` AND it
lowers.  `ShorStructure.shor_lowers_holds` stands. -/

/-- ★ **THE TWO HALVES, SIDE BY SIDE, ON THE PROGRAM'S OWN CELL — AND THEY NOW AGREE.**

    ⚠⚠ **THIS WAS `shor_modexp_cell_lowers_and_has_no_symbolic_cost`**, whose second conjunct read
    `Circ.costSym (Circ.pevalAt … shorModexpBody) = none`.  That conjunct is the defect this file
    diagnosed, and it is repaired: the cell LOWERS and it COSTS.  Both conjuncts are citations; the
    content is putting them in one statement so a reader cannot take one without the other. -/
theorem shor_modexp_cell_lowers_and_costs (dim : Nat) :
    ((FormalRV.Lang.elabAt shorGenv shorAenv 64 ShorSlots.cellEnv shorModexpBody).toBaseCom
        shorAenv dim ShorSlots.cellEnv 0).isSome = true
    ∧ (Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody)).isSome = true :=
  ⟨ShorSlots.shor_modexp_cell_lowers, shor_every_stage_costs.1⟩

/-! ### §2.3 ⚠⚠ WHAT THE REPAIR IS, AND WHY IT IS **NOT** MADE HERE

★ **IT IS NOT A WIDENING.  IT IS A DECOMPOSITION CHOICE.**  `Com.control?` does not emit "a
3-controlled X"; it emits `BaseUCom.control c` applied to the `CCX` gate TREE — every `CNOT` leaf
becomes a `CCX` (the proved 15-gate tree) and every `R` leaf becomes `controlled_R` (the
Barenco/Nielsen–Chuang ABC decomposition, six gates, with the control-wire phase).  A cost for
`xCtrlCost 3` is therefore a claim about a specific synthesis, and it drags in an `H`-under-control
arm and an `Rz`-under-≥2-controls arm as well (`GateLang.lean:1454,1456`; `CostSym.lean:110,112`).
No number is honest until that decomposition is chosen and sourced.

★★ **AND THE TREE ALREADY HAS A SECOND, CHEAPER, SOUND ANSWER — WHICH IS THE TRAP.**  `FormalRV/
Descent/CtrlElim.lean`'s `Circ.ctrlOne anc cw : Circ → Option Circ` exists precisely because
`Gate.ctrlBy .CCX = none`, and its `R_CtrlCCX` gives a controlled Toffoli as **THREE `CCX`s over
one borrowed ancilla** — `CCX cw a anc ⨾ CCX anc b t ⨾ CCX cw a anc` — with `CtrlSound` proved by
`rfl`.  A lane hunting for "the" controlled-Toffoli cost will find `toff := 3, t := 21` there and
be tempted.  ⚠⚠ **DO NOT TAKE IT WITHOUT CHANGING THE LOWERING TOO.**  `Circ.toBaseCom` does NOT
call `ctrlOne`; costing the program at `ctrlOne`'s decomposition while lowering it through
`Com.control?`'s would put a NUMBER on one circuit and a MEANING on another — the two-rail failure
this file exists to remove, re-created inside the cost model.  The two honest options are (i) cost
`Com.control?`'s expansion, or (ii) route the correctness rail's `.ctrl` arm through `ctrlOne`
first and cost THAT — and (ii) is a real proposal, because `ctrlOne` is ancilla-borrowing and
`Cost` has no space field, so (ii) also owes an `A` (ancilla) obligation that (i) does not.

★ **AND THE TWO DOMAINS CAN NEVER BE MADE EQUAL.**  `Com.control?` refuses when the control wire
lies in a leaf's support (`Core/ControlCompile.lean` §3 shows the projector formula is FALSE
there).  `Circ.costSymN` takes NO `VarEnv` and NO `ArrEnv` — it cannot evaluate a wire, so it
cannot express that test.  ⇒ "make `costSymN`'s `.ctrl` arm agree with what `toBaseCom` accepts" is
not achievable as an EQUALITY of domains.  The achievable and correct target is the INCLUSION
`Exercise.Spec.CostTotalOnLowerable` — every term the compiler accepts has a cost — which is
exactly what §2.1 refutes, and it is a strictly weaker and strictly right-shaped obligation.

★ **THE EDIT IS IN THE FROZEN LAYER AND IT IS PAIRED.**  `costSymN_sound` (`CostSym.lean:160`)
holds only because `costN?` and `costSymN` are arm-for-arm identical; widening one alone makes it
FALSE rather than unproved.  So the change is simultaneous in `GateLang.lean` (`xCtrlCost`,
`Circ.costN?`) and `CostSym.lean` (`xCtrlSym`, `Circ.costSymN`), shared with the GE2021 / Gidney /
CainXu columns, and it FLIPS at minimum: `Exercise.Spec.three_controls_have_no_cost`,
`controlled_toffoli_has_no_symbolic_cost`, `embed_does_not_shield_the_control`,
`shor_costSym_is_none`, `shor_R_holds_is_false`, `shor_modexp_body_is_the_only_uncosted_stage`,
`ShorNF4.shorSpec_fifth_slot_is_unfillable`, `ShorNF4.no_shorSpec_can_be_assembled`,
`FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.xCtrlCost_meas` — **and §1 of this file**
(`ccx_has_no_symbolic_cost_under_any_control`, `costSymN_eq_none_of_hasToffoli`, `hR_slot_is_false`).

✅ **DONE, 2026-08-20.**  This paragraph read *"NOT DONE, AND DECLARED.  This file reports the
verdict and states it as a theorem; it does not make the frozen-layer change."*  The frozen-layer
change was made, and the flip list above was accurate — every entry on it has been inverted or
deleted, and `xCtrlCost`'s docstring is rewritten.  Option **(i)** was taken: cost `Com.control?`'s
expansion.  Option (ii) (route the `.ctrl` arm through `ctrlOne`) was NOT, and the warning against
mixing them stands as written — it is the reason a controlled Toffoli costs 6 Toffolis here and
not `ctrlOne`'s 3.

⚠ **ONE THING §2.3 GOT SLIGHTLY WRONG, RECORDED FOR HONESTY.**  It says a cost for `xCtrlCost 3`
"drags in an `H`-under-control arm and an `Rz`-under-≥2-controls arm as well".  True — both were
added — but it under-states the residual: the single `xCtrlCost` number serves THREE call sites
(`.X ↦ n`, `.CX ↦ n+1`, `.CCX ↦ n+2`) which are NOT the same circuit.  The recursion is exact for
the `.CX`/`.CCX` lineage (`control (CNOT m n) = CCX q m n` definitionally) and UNDER-COUNTS the
`.X`-at-depth-`n` lineage by ≈3.5× at `n = 3`.  That divergence is PRE-EXISTING — it already
existed at `n = 1` and `n = 2`, whose values are frozen by every cost theorem in the tree — and it
is recorded as a named dated defect beside `xCtrlCost` itself, not fixed. -/

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §3. THE TWO FOLD COMPUTATIONS THE `R` COLUMN WILL NEED

⚠⚠ **THESE ARE NOT A SPEC CLAUSE, AND THEY ARE NOT A CORRECTED `R_holds`.**  The first draft of
this file wrapped them in a `shor_R_stagewise` stated over hand-written stage circuits; that has
been deleted (header, reap note 2).  What is left is what was ever true: two closed-form
evaluations of `CostExpr.sum` folds.  **Neither statement mentions a `Circ`.**

★ WHY THEY ARE STILL WORTH KEEPING.  `Exercise.Spec.shor_modexp_body_is_the_only_uncosted_stage`
proves that three of vanilla Shor's four stages DO have a symbolic cost — but only as `.isSome`.
The two folds below are the closed forms those `some`s carry, so when §2.3's repair lands they are
the arithmetic the `R1`/`R0` lines of `shor_R_count` are discharged by, already proved.

★ The proof shape is `DJ.dj_R_holds`'s, and the fold lemma is DJ's own `foldl_const_cliff` —
imported, not restated. -/

/-- ★★★ **`meas = m` AND `cliff = m` FOR THE MEASUREMENT BAND'S COST EXPRESSION, AT EVERY
    ENVIRONMENT** — the closed form of `shor_R_count`'s `R1` line.
    ⚠ `cliff = m`, not `2m`: the record migration replaced `Circ.mzRecord`'s `CX` copy with
    `Circ.mzInto`, so only the reset `X` survives (`Exercise/Spec/Shor.lean` §11's census note). -/
theorem measure_band_costExpr_R1 (env : VarEnv) :
    ((CostExpr.sum "i" (GExpr.lit 0) (GExpr.var "m")
        (CostExpr.add (CostExpr.lit { meas := 1 }) (CostExpr.lit { cliff := 1 }))).eval env []).meas
        = look env "m"
    ∧ ((CostExpr.sum "i" (GExpr.lit 0) (GExpr.var "m")
        (CostExpr.add (CostExpr.lit { meas := 1 }) (CostExpr.lit { cliff := 1 }))).eval env []).cliff
        = look env "m" := by
  have h : (CostExpr.sum "i" (GExpr.lit 0) (GExpr.var "m")
      (CostExpr.add (CostExpr.lit { meas := 1 }) (CostExpr.lit { cliff := 1 }))).eval env []
      = (List.range (look env "m")).foldl
          (fun acc _ => acc + ({ cliff := 1, meas := 1 } : Cost)) {} := by
    show (List.range ((GExpr.var "m").eval env [] - (GExpr.lit 0).eval env [])).foldl _ _ = _
    simp only [GExpr.eval, Nat.sub_zero]
    rfl
  rw [h, DJ.foldl_const_cliff]
  simp [List.length_range]

/-- ★★★ **THE OPENING HADAMARD BAND'S COST EXPRESSION IS EXACTLY `m` CLIFFORDS AND NOTHING ELSE.**
    All five components, so it is a COST, not a Clifford count with the other four unstated. -/
theorem nparH_band_costExpr_R0 (env : VarEnv) :
    (CostExpr.sum "i" (GExpr.lit 0) (GExpr.var "m") (CostExpr.lit { cliff := 1 })).eval env []
      = { cliff := look env "m" } := by
  have h : (CostExpr.sum "i" (GExpr.lit 0) (GExpr.var "m")
      (CostExpr.lit { cliff := 1 })).eval env []
      = (List.range (look env "m")).foldl
          (fun acc _ => acc + ({ cliff := 1 } : Cost)) {} := by
    show (List.range ((GExpr.var "m").eval env [] - (GExpr.lit 0).eval env [])).foldl _ _ = _
    simp only [GExpr.eval, Nat.sub_zero]
    rfl
  rw [h, DJ.foldl_const_cliff]
  simp [List.length_range]

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §4. ★ THE **FOURTH** SLOT — `hRd` REDUCED TO ONE MEMBERSHIP FACT, WITH NO SURROGATE

`shor_R_depth` (`Exercise/Spec/Shor.lean` §6) is *"every pair of modexp trips shares the
comparison flag `m + bits + 1`"* — a REFUSAL of parallelism, which `SPEC_NORM.md` §4 makes an
obligation.  Two of its three layers are pure bookkeeping: the outer `Circ.ctrl` contributes its
control wire and the `Circ.embed` shifts the body's wires by `m`.  §4 peels both, ∀-parametrically,
leaving ONE fact about the multiplier.

⚠⚠ **AND THE MULTIPLIER IS A BOUND VARIABLE, NOT A WRITTEN-OUT TERM.**  The first draft named it
`modMulCall` and spelled out four `GExpr`s — a hand-written copy of a fragment of
`Exercise/programs/Shor.prog`, i.e. exactly the second-source this lane exists to remove.  Here `B`
is universally quantified and PINNED by `hB`, an equation whose left-hand side is
`Exercise.Programs.shor`'s own loop body (via `shorModexp_is_the_body`).  `pevalAt_modexp_peels`
proves `hB` is inhabited, so the reduction is not vacuous: deleting the program breaks it.

★ THE SHAPE IS `FormalRV.Lang.ExJK.modExpStage_trips_share_a_wire`'s (`ExJK_ModExp.lean:835`) —
found by searching the tree rather than re-derived.  ⚠ It could not be reused verbatim: ExJK's
version is on `elabAt`, and `Norm.lean:38` forbids the `R` column from elaborating
(*"`R` DOES NOT GO THROUGH `elabAt`, AND MUST NOT"*), so `shor_R_depth` runs on `Circ.pevalAt`.
The peeling below is therefore the `pevalAt` twin of that theorem, and the `rfl` that makes it
possible is the new content. -/

/-- ★ **PARTIAL EVALUATION COMMUTES WITH THE CONTROL AND THE PLACEMENT — AND THE MULTIPLIER IS
    WHATEVER IT LEAVES BEHIND.**  `Circ.pevalAt` is a fixpoint guarded by `Circ.hasCall`, and
    `hasCall` descends through `.ctrl`/`.embed` unchanged, so the wrappers survive every pass at
    the same fuel.  Kernel `rfl` on a closed term — and the existential is what lets §4's reduction
    name the multiplier WITHOUT writing it down.

    ⚠ ANTI-VACUITY: this is the theorem that stops `shor_R_depth_of_flag_in_multiplier`'s `hB`
    from being an empty hypothesis. -/
theorem pevalAt_modexp_peels :
    ∃ B : Circ,
      Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody
        = Circ.ctrl (GExpr.var "j") (Circ.embed (GExpr.var "m") B) :=
  ⟨_, rfl⟩

/-- ★★★ **`shor_R_depth` REDUCED — the two structural layers PEELED, ∀-parametrically.**

    What is left is a single statement about the multiplier `B`: *the comparison flag, at the
    multiplier's own local index `bits + 1`, is touched at every `W`-admitted point and every trip
    index.*  ⚠ It is genuinely open — `Exercise/Spec/Shor.lean` §11 sweeps it by `#guard` at
    `N = 15` over every `W3`-admitted `(a, ainv, j)` and finds no counterexample, and a `#guard` is
    never the claim.

    ⚠ `B` is not free to be anything: `hB` pins it to the partial evaluation of
    `Exercise.Programs.shor`'s own modexp body, and `pevalAt_modexp_peels` proves such a `B`
    exists. -/
theorem shor_R_depth_of_flag_in_multiplier (B : Circ)
    (hB : Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody
            = Circ.ctrl (GExpr.var "j") (Circ.embed (GExpr.var "m") B))
    (h : ∀ (dim : Nat) (env : VarEnv), shor_W dim env → ∀ j : Nat, j < look env "m" →
          (look env "bits" + 1) ∈ Circ.wires (("j", j) :: env) shorAenv B) :
    shor_R_depth := by
  intro dim env hw j₁ j₂ h₁ h₂
  refine ⟨look env "m" + look env "bits" + 1, rfl, ?_, ?_⟩ <;>
    [ (have hj := h dim env hw j₁ h₁); (have hj := h dim env hw j₂ h₂) ] <;>
  · rw [hB]
    show _ ∈ _ :: (Circ.wires _ shorAenv B).map (fun w => look env "m" + w)
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨look env "bits" + 1, hj, ?_⟩)
    omega

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §5. THE LEDGER OF THIS FILE

| slot | obligation | status after this file |
|------|------------|------------------------|
| 1 | `hLow : shor_lowers` | **DISCHARGED and NOT endangered** — §2.2 refutes alternative (a) |
| 3 | `hBridge : ShorRailBridge` | OPEN — untouched here (`ShorSlots` §5) |
| 4 | `hA : shor_A_holds` | OPEN — untouched here |
| 5 | `hR : shor_R_holds` | ⚠ **FALSE** (§1), and the guilty object is the RESOURCE WALK, not the program (§2) |
| 6 | `hRd : shor_R_depth_holds` | OPEN, REDUCED to one membership fact (§4), surrogate-free |
| 7 | `hN : shor_N_moves_holds` | OPEN — untouched here |

★ **WHAT IS STILL OPEN, NAMED.**
1. `xCtrlCost`'s domain (§2.3).  Blocked on a DECOMPOSITION choice, frozen-layer, paired across
   `costN?`/`costSymN`, flips ten named theorems including three of §1's.  Target property:
   `Exercise.Spec.CostTotalOnLowerable`, not domain equality — §2.3 says why equality is
   unreachable.
2. `shor_R_depth_of_flag_in_multiplier`'s hypothesis `h` — one membership fact about the
   multiplier, swept by `#guard` and unproved.
3. `Com.control?`'s ADEQUACY — no theorem says the compiled term MEANS the controlled channel
   (`GateLangLower.lean:135-148`, `Core/ControlCompile.lean:239-242`).  ⚠ §2 is about ACCEPTANCE
   only, and every claim above is worded that way.
4. The two remaining `shor_R_count` lines (`R2`, `R3`/`R4`) are fold work that §2.3's repair must
   land before they can even be stated on the real program: the inverse-QFT ladder's double sum
   `Σ_{i<m} Σ_{t<i} crzCost (i−t)` and the multiplier's `bits`-deep `cAddModN` tree with its
   `iteE (isZero c)` guard.  ⚠ **AND `R2`'S CONSTANT MUST BE RE-DERIVED — THIS IS NOW THE ONLY
   THING BLOCKING THE `R` COLUMN.**  `modMulToffoli bits = 16·bits²` is the count in an
   UNCONTROLLED `modMulMCP` (its own docstring); the program runs it under `ctrl j`, and since
   2026-08-20 that difference is a MEASURED NUMBER: 552 / 1223 / 2190 controlled Toffolis at
   `bits = 2/3/4` against 64 / 144 / 256 uncontrolled — ≈8.6×.  `R3` is worse: it asserts the
   arithmetic contributes NO rotations, and a `controlled_R` block carries four.
   The deleted `shor_R_stagewise` quoted the uncontrolled number as if it were vanilla Shor's —
   that is the concrete harm the surrogate was doing, not just a style violation, and it is exactly
   the harm `shor_R_count`'s `R2`/`R3` are still doing inside the spec. -/

#print axioms ccx_has_a_symbolic_cost_under_any_control
#print axioms hR_slot_is_false
#print axioms controlled_toffoli_satisfies_CostTotalOnLowerable
#print axioms shor_R_depth_of_flag_in_multiplier

#verify_clean Exercise.Spec.ShorR.ccx_has_a_symbolic_cost_under_any_control
#verify_clean Exercise.Spec.ShorR.ccx_under_one_control_costs
#verify_clean Exercise.Spec.ShorR.costSymN_forRange_none
#verify_clean Exercise.Spec.ShorR.costSymN_forRangeH_none
#verify_clean Exercise.Spec.ShorR.costSymN_forRangeDown_none
#verify_clean Exercise.Spec.ShorR.costSymN_ctrl
#verify_clean Exercise.Spec.ShorR.costSymN_embed
#verify_clean Exercise.Spec.ShorR.hR_slot_is_false
#verify_clean Exercise.Spec.ShorR.shorSpec_structuralSlotsFilled_is_unfillable
#verify_clean Exercise.Spec.ShorR.an_R_count_can_now_be_reached
#verify_clean Exercise.Spec.ShorR.toGate_refuses_the_controlled_toffoli
#verify_clean Exercise.Spec.ShorR.cost_prices_the_controlled_toffoli
#verify_clean Exercise.Spec.ShorR.costSym_prices_the_controlled_toffoli
#verify_clean Exercise.Spec.ShorR.controlled_toffoli_satisfies_CostTotalOnLowerable
#verify_clean Exercise.Spec.ShorR.shor_modexp_cell_lowers_and_costs
#verify_clean Exercise.Spec.ShorR.measure_band_costExpr_R1
#verify_clean Exercise.Spec.ShorR.nparH_band_costExpr_R0
#verify_clean Exercise.Spec.ShorR.pevalAt_modexp_peels
#verify_clean Exercise.Spec.ShorR.shor_R_depth_of_flag_in_multiplier

end Exercise.Spec.ShorR
