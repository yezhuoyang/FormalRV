/-
  Exercise.Spec.ShorR — **THE `R` COLUMN OF §5 VANILLA SHOR: WHY IT REFUSES, AND WHO IS AT FAULT.**

  ## ★★★ THE HEADLINE, 2026-08-20 — THE TWO RAILS **DISAGREE** ON `ctrl (CCX)`, AND THE COST WALK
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

  ⚠⚠ **AND THE REPAIR IS NOT MADE HERE.  SAYING SO LOUDLY IS PART OF THE DELIVERABLE.**  §2.3
  states precisely why it is not a widening but a DECOMPOSITION CHOICE, why the two domains can
  never be made EQUAL (`Circ.costSymN` has no wire information and so can never reproduce
  `Com.control?`'s support test), and what the achievable target is instead
  (`Exercise.Spec.CostTotalOnLowerable` — *a term the compiler accepts must have a cost*).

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
## §1. THE OLD CLAUSE, AND WHY IT IS FALSE — ∀-PARAMETRICALLY

### THE OLD CLAUSE, VERBATIM (`Exercise/Spec/Shor.lean` §9)

    abbrev shor_R_holds : Prop :=
      ∃ ce : CostExpr,
        Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 Exercise.Programs.shor) = some ce
          ∧ shor_R_count ce

### WHY IT IS FALSE — the concrete point

`Exercise.Programs.shor`'s modular-exponentiation stage is
`for j in [0,m). ctrl j (embed m (modMulMCP …))` (`Exercise/programs/Shor.prog`, `program` block),
and `modMulMCP` bottoms out in Cuccaro `MAJ`/`UMA` cells, i.e. `CCX`.  `Circ.costSymN`'s `.ctrl`
arm INCREMENTS the accumulated control count and its `.CCX` arm asks `xCtrlCost (n+2)`; at `n = 1`
that is `xCtrlCost 3 = none`.  ⇒ `Circ.costSym` of the whole program is `none`, so the `∃ ce`
cannot be met and `shor_R_count` is never reached.

⚠ **THERE IS NO "CONCRETE PARAMETER POINT" TO NAME, AND THAT IS THE STRONGEST FORM OF THE
REFUTATION.**  `shor_R_holds`'s `costSym` call takes NO environment: `Circ.pevalAt` runs at
`rknown = []` and `Circ.costSymN` walks the AST.  The clause is therefore false OUTRIGHT — at
every `m`, every `bits`, every `N`, every `a` — rather than false at some settings.  What §1
names instead is the SYNTACTIC point: one `Circ.CCX` beneath one `Circ.ctrl`.

⚠ §1 says the clause is FALSE.  §2 says WHO IS AT FAULT, and the answer is not the program. -/

/-- ★ **THE OBSTRUCTION AT ABSTRACT CONTROL DEPTH AND ABSTRACT INDICES.**  `Exercise/Spec/Shor.lean`
    §6 states this only at depth `1` (`controlled_toffoli_has_no_symbolic_cost`); the depth is not
    special, and stating it at `n + 1` is what makes "nesting the cell deeper cannot rescue it" a
    theorem rather than a remark. -/
theorem ccx_has_no_symbolic_cost_under_any_control (n : Nat) (a b d : GExpr) :
    Circ.costSymN (n + 1) (Circ.CCX a b d) = none := rfl

/-- ★★★ **THE SYMBOLIC MIRROR OF `FormalRV.Lang.ExJK.costN?_eq_none_of_hasToffoli`.**

    *No SYMBOLIC cost, for any Toffoli-carrying body, under any control depth ≥ 1.*

    ⚠ This is a companion, not a duplicate: `costN?` and `costSymN` are two walks that the repo
    keeps deliberately arm-for-arm paired (`CostSym.lean:110-115` — *"widening one side alone makes
    `costSymN_sound` FALSE"*), and only the CONCRETE half was proved.  The `R` column runs on the
    SYMBOLIC half, so the ∀-parametric statement the `R` column needs did not exist until here.

    ⚠ `hasToffoli` is CONSERVATIVE on the loop and `ite` arms (it answers `false` there, to avoid
    the zero-trip vacuity `ExJK_ModExp.lean:463-467` names).  So this theorem is a sound but not
    complete detector, and §1.2 supplies the loop-transparency lemmas the partially-evaluated Shor
    program actually needs. -/
theorem costSymN_eq_none_of_hasToffoli :
    ∀ c : Circ, hasToffoli c = true → ∀ n : Nat, Circ.costSymN (n + 1) c = none := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ _ =>
      intro h; exact absurd h (by simp [hasToffoli])
  | ite _ a b _ _ => intro h; exact absurd h (by simp [hasToffoli])
  | forRange _ _ _ b _ => intro h; exact absurd h (by simp [hasToffoli])
  | forRangeH _ _ _ b _ => intro h; exact absurd h (by simp [hasToffoli])
  | forRangeDown _ _ b _ => intro h; exact absurd h (by simp [hasToffoli])
  | CCX _ _ _ => intro _ n; rfl
  | cif _ b _ => intro _ n; rfl
  | ctrl _ b ih =>
      intro h n
      have h' : hasToffoli b = true := h
      show Circ.costSymN ((n + 1) + 1) b = none
      exact ih h' (n + 1)
  | embed _ b ih =>
      intro h n
      have h' : hasToffoli b = true := h
      exact ih h' n
  | seq a b iha ihb =>
      intro h n
      have h' : (hasToffoli a || hasToffoli b) = true := h
      show (match Circ.costSymN (n + 1) a, Circ.costSymN (n + 1) b with
            | some x, some y => some (CostExpr.add x y)
            | _, _ => none) = none
      rcases Bool.or_eq_true_iff.mp h' with h'' | h''
      · rw [iha h'' n]
      · rw [ihb h'' n]
        cases Circ.costSymN (n + 1) a <;> rfl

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

/-- ★ **THE `some ce` CONJUNCT IS UPSTREAM OF THE COUNT** — so no restatement of `shor_R_count`
    can rescue `R_holds`.  Stated as a theorem because it is the repair a reader is most likely to
    try first, and it cannot work: the EXISTENCE fails before any COUNT is read. -/
theorem no_R_count_can_rescue_R_holds (P : CostExpr → Prop) :
    ¬ ∃ ce : CostExpr,
        Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 Exercise.Programs.shor) = some ce
          ∧ P ce := by
  rintro ⟨ce, hce, -⟩
  rw [shor_costSym_is_none] at hce
  simp at hce

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §2. ★★★ THE VERDICT: THE COST WALK DISAGREES WITH THE LOWERING, ON THE SAME TERM

### §2.1 THE SEPARATING EXPERIMENT, AT THE SMALLEST POSSIBLE TERM

The whole dispute is one constructor deep: `Circ.ctrl c (Circ.CCX x y z)`.  Four facts about that
one term, three of them below and the fourth cited, all ∀-parametric in the wires:

| walk | arm | verdict |
|------|-----|---------|
| `Circ.toGate?` → `Gate.ctrlBy` | `.CCX ↦ none` (`GateLang.lean:1507`) | **REFUSES** — §2.1 `toGate_refuses_the_controlled_toffoli` |
| `Circ.toBaseCom` → `Com.control?` | per-`embedU`-leaf `BaseUCom.control` over `{R, CNOT}` | **ACCEPTS** — `ShorSlots.controlled_toffoli_lowers`, ∀ `dim` |
| `Circ.cost?` → `xCtrlCost 3` | `_ ↦ none` (`GateLang.lean:1594`) | **REFUSES** — §2.1 `cost_refuses_the_controlled_toffoli` |
| `Circ.costSym` → `xCtrlSym 3` | same | **REFUSES** — §2.1 `costSym_refuses_the_controlled_toffoli` |

★ ROW 1 AND ROW 2 ARE THE POINT.  They are two lowerings of the SAME term with OPPOSITE verdicts,
which is only possible because they are on DIFFERENT RAILS — and only row 2 is the correctness
rail.  `xCtrlCost`'s docstring (*"Exactly `Gate.ctrlBy`'s domain"*) aligns the cost model with
row 1: **the dead one**. -/

/-- ★★ **THE DEAD RAIL REFUSES.**  `Circ.toGate?` — `Gate.ctrlBy`'s only caller — is `none` on a
    controlled Toffoli, ∀ wires, ∀ env, ∀ aenv.  This is the fact `xCtrlCost`'s docstring cites.
    ⚠ `Circ.toGate?` is NOT on the correctness rail: `Circ.toBaseCom`'s `.ctrl` arm stopped calling
    it on 2026-08-13 (`GateLangLower.lean:150`), and its remaining live consumers are the PPM /
    contract-IR modules `Contract/Instances/CompilerIR.lean` and
    `Audit/GidneyEkera2021/ParametricPPMSurgery.lean`. -/
theorem toGate_refuses_the_controlled_toffoli
    (env : VarEnv) (aenv : ArrEnv) (c x y z : GExpr) :
    Circ.toGate? env aenv (Circ.ctrl c (Circ.CCX x y z)) = none := rfl

/-- ★★ **THE COST WALK REFUSES**, concretely, ∀ wires, ∀ env, ∀ aenv. -/
theorem cost_refuses_the_controlled_toffoli
    (env : VarEnv) (aenv : ArrEnv) (c x y z : GExpr) :
    Circ.cost? env aenv (Circ.ctrl c (Circ.CCX x y z)) = none := rfl

/-- ★★ **AND SO DOES ITS SYMBOLIC TWIN**, ∀ wires.  (`costSym` takes no environment at all, so
    this is the whole of what the `R` column can see.) -/
theorem costSym_refuses_the_controlled_toffoli (c x y z : GExpr) :
    Circ.costSym (Circ.ctrl c (Circ.CCX x y z)) = none := rfl

/-- ★★★★★ **THE DISAGREEMENT, AS ONE THEOREM: THE COMPILER ACCEPTS AND THE COST MODEL REFUSES,
    AT FOUR ABSTRACT WIRES AND EVERY `dim`.**

    This is `Exercise/Spec/Norm.lean` §1b.3's `CostTotalOnLowerable` — *a term the compiler accepts
    must have a cost* — refuted at the controlled Toffoli.

    ★ WHAT IS NEW HERE versus what the tree already had.  `Norm.cost_is_not_total_on_lowerable`
    refutes the property at `ctrl 0 (H 1)`, a term no shipped program contains;
    `ShorSlots.shor_R_blocker_is_the_cost_model` refutes it at Shor's modexp cell but only at ONE
    pinned environment (`ShorSlots.cellEnv`) and one fuel.  This is the ∀-parametric statement at
    the exact construct the `R` column dies on — every wire, every `dim`, every `aenv`, every
    `env`, every offset — with the ONLY side condition being `Com.control?`'s own per-leaf
    freshness test, made syntactic on the source.

    ⚠ THE SIDE CONDITION IS NOT SLACK.  With the control ON a support wire the lowering refuses
    too, and then the two walks agree; `Core/ControlCompile.lean` §3 exhibits the projector
    formula FAILING there.  So the counterexample is stated exactly where the compiler succeeds. -/
theorem controlled_toffoli_refutes_CostTotalOnLowerable {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) (c x y z : Nat)
    (h1 : c ≠ x) (h2 : c ≠ y) (h3 : c ≠ z) :
    ¬ CostTotalOnLowerable aenv dim
        (Circ.ctrl (GExpr.lit c) (Circ.CCX (GExpr.lit x) (GExpr.lit y) (GExpr.lit z))) env off := by
  intro h
  have hc := h (ShorSlots.controlled_toffoli_lowers (dim := dim) aenv env off c x y z h1 h2 h3)
  rw [cost_refuses_the_controlled_toffoli env aenv
        (GExpr.lit c) (GExpr.lit x) (GExpr.lit y) (GExpr.lit z)] at hc
  exact absurd hc (by simp)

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

/-- ★ **THE TWO HALVES, SIDE BY SIDE, ON THE PROGRAM'S OWN CELL.**  The lowering succeeds and the
    symbolic cost is `none` — at `ShorSlots.cellEnv` for the first (its Boolean elaboration guards
    are `rfl` only on a closed elaborate) and unconditionally for the second (`costSym` reads no
    environment).  Both conjuncts are citations; the content is putting them in one statement so a
    reader cannot take one without the other. -/
theorem shor_modexp_cell_lowers_and_has_no_symbolic_cost (dim : Nat) :
    ((FormalRV.Lang.elabAt shorGenv shorAenv 64 ShorSlots.cellEnv shorModexpBody).toBaseCom
        shorAenv dim ShorSlots.cellEnv 0).isSome = true
    ∧ Circ.costSym (Circ.pevalAt shorGenv shorAenv [] 24 shorModexpBody) = none :=
  ⟨ShorSlots.shor_modexp_cell_lowers, shor_modexp_body_is_the_only_uncosted_stage.1⟩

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

⇒ **NOT DONE, AND DECLARED.**  This file reports the verdict and states it as a theorem; it does
not make the frozen-layer change.  ★ THE ONE-LINE FOLLOW-UP THAT COSTS NOTHING AND SHOULD BE TAKEN
FIRST: `xCtrlCost`'s docstring at `GateLang.lean:1592` still reads *"Exactly `Gate.ctrlBy`'s
domain"*.  That sentence has been false since 2026-08-13 and it is what made this lane — and
`Shor.lean` §9a's original *"VERDICT: PROGRAM (emittability)"* — indict the program. -/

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
   `iteE (isZero c)` guard.  ⚠ **AND `R2`'S CONSTANT MUST BE RE-DERIVED WHEN IT DOES.**
   `modMulToffoli bits = 16·bits²` is the count in an UNCONTROLLED `modMulMCP` (its own docstring);
   the program runs it under `ctrl j`, so the true count is STRICTLY LARGER.  The deleted
   `shor_R_stagewise` quoted the uncontrolled number as if it were vanilla Shor's — that is the
   concrete harm the surrogate was doing, not just a style violation. -/

#print axioms costSymN_eq_none_of_hasToffoli
#print axioms hR_slot_is_false
#print axioms controlled_toffoli_refutes_CostTotalOnLowerable
#print axioms shor_R_depth_of_flag_in_multiplier

#verify_clean Exercise.Spec.ShorR.ccx_has_no_symbolic_cost_under_any_control
#verify_clean Exercise.Spec.ShorR.costSymN_eq_none_of_hasToffoli
#verify_clean Exercise.Spec.ShorR.costSymN_forRange_none
#verify_clean Exercise.Spec.ShorR.costSymN_forRangeH_none
#verify_clean Exercise.Spec.ShorR.costSymN_forRangeDown_none
#verify_clean Exercise.Spec.ShorR.costSymN_ctrl
#verify_clean Exercise.Spec.ShorR.costSymN_embed
#verify_clean Exercise.Spec.ShorR.hR_slot_is_false
#verify_clean Exercise.Spec.ShorR.shorSpec_structuralSlotsFilled_is_unfillable
#verify_clean Exercise.Spec.ShorR.no_R_count_can_rescue_R_holds
#verify_clean Exercise.Spec.ShorR.toGate_refuses_the_controlled_toffoli
#verify_clean Exercise.Spec.ShorR.cost_refuses_the_controlled_toffoli
#verify_clean Exercise.Spec.ShorR.costSym_refuses_the_controlled_toffoli
#verify_clean Exercise.Spec.ShorR.controlled_toffoli_refutes_CostTotalOnLowerable
#verify_clean Exercise.Spec.ShorR.shor_modexp_cell_lowers_and_has_no_symbolic_cost
#verify_clean Exercise.Spec.ShorR.measure_band_costExpr_R1
#verify_clean Exercise.Spec.ShorR.nparH_band_costExpr_R0
#verify_clean Exercise.Spec.ShorR.pevalAt_modexp_peels
#verify_clean Exercise.Spec.ShorR.shor_R_depth_of_flag_in_multiplier

end Exercise.Spec.ShorR
