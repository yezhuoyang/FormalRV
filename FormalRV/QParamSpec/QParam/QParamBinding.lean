/-
  FormalRV.QParamSpec.QParamBinding — **THE PROOF THAT THE BINDING WORKS: DJ, GROVER, VANILLA SHOR.**

  Layers 1–5 build a spec language and read the corpus.  None of that is worth anything unless a
  LANE CAN PROVE SOMETHING against the parsed obligation.  This file is that demonstration, for
  the three lanes the owner named, and it is deliberately small: three preconditions, taken from
  the `.prog` files, each PROVED INHABITED at a witness.

  ⚠⚠ **WHY INHABITANCE IS THE RIGHT DEMONSTRATION AND NOT A TOY.**  A precondition that no
  environment satisfies makes every `W`-guarded obligation VACUOUSLY true — this tree has been bitten
  by exactly that (`measAdder_A1_holds` and two siblings would have been vacuously true with a green
  build, no `sorry`, and no error anywhere).  So "the parsed `W` has an inhabitant" is the first
  thing any consumer needs and the last thing a broken parse would give you.

  ★ WHAT EACH `example` ACTUALLY EXERCISES, end to end:
    `.prog` file → `Parser.parseSpecFile` → `SpecBlock` (a Lean constant, via `qparmspec_def`)
                 → `SpecBlock.pre` → `SProp'.holds` → a `Prop` → a PROOF.
  If any link were broken the file would not compile.

  ✅ **ALL FIVE LANES ARE NOW READ FROM THE SHIPPED `Exercise/programs/*.prog`.**  Shor and
  MeasAdder were the two that wrote modulus as ` mod ` and multiplication as `·` where
  `GRAMMAR.md` §1 spells them `%` and `*`; their `requires` lines are converted (ONE line each,
  spec section only — the program sections are untouched and `ProgramsQ` still pins every gadget).
  ⚠ The legacy reader was taught BOTH spellings first, so the conversion and the legacy parse
  could land on the same commit without taking the build red; that concession dies with the legacy
  reader (`HANDOFF_QPARMSPEC.md` §-1c step 3).
-/
import FormalRV.QParamSpec.QParam.QParamFromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Binding

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.FromProg

/-! ## §0 THE PARSED OBLIGATIONS — three `.prog` files, three Lean constants -/

-- ⚠⚠ EDITING A `.prog` FILE CHANGES NOTHING LAKE TRACKS.  `qparmspec_def` reads the file at
-- ELABORATION time, but the module trace has no input-file list, so `lake build` happily replays a
-- stale `.olean` and reports 0 errors against the OLD parse — green OR red, both meaningless.
-- Touching this comment is what forces the re-read; it was last bumped on 2026-08-21, when
-- `FormalRV/Examples/Grover/GroverLegacy.prog` gained `assumes`, `ensures` and `resource`.
qparmspec_def djReq     from "FormalRV/Examples/DJ/DJLegacy.spec"     for "program"
qparmspec_def groverReq from "FormalRV/Examples/Grover/GroverLegacy.spec" for "program"
qparmspec_def shorReq   from "FormalRV/Examples/Shor/ShorLegacy.spec"   for "program"
qparmspec_def measReq   from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "program"
qparmspec_def lookupReq from "FormalRV/Examples/Lookup/LookupLegacy.prog" for "program"

/-! ## §0b ★★★★★ THE `define` TABLES — **THE HALF THAT USED TO BE THROWN AWAY**

⚠⚠ Until 2026-08-21 these did not exist and could not have: `parseSpecFile` computed each file's
value-level `DefEnv` and DISCARDED it on the spot, and `qparmspec_def` reflected the `SpecBlock`
alone.  Every consumer therefore passed `de := []` to `SExpr.evalF`, whose `.app` arm is
`| none => 0` — and `parseAtom` emits `.app f ps` for ANY name without checking it is declared.  So
a `.prog` line written in the file's own functions parsed cleanly and MEANT `0`.  Grover's
`outcomes Pr[ c[0,n) = s ] = groverProb(n,k)` would have read `Pr[…] = 0`: a FALSE claim wearing
the corpus's words, with no error and no warning.

★ ONE FILE, ONE PAIR.  `<lane>Req` and `<lane>Defs` are two reads of the SAME path; a consumer that
crosses them (`specOutcomes groverReq lookupDefs …`) is reading one file's line against another
file's functions, and no type stops it.  §0c pins each table to a distinguishing member of its own
file, so a crossed pair goes red instead of going unnoticed. -/

qparmspec_defs djDefs     from "FormalRV/Examples/DJ/DJLegacy.spec"
qparmspec_defs groverDefs from "FormalRV/Examples/Grover/GroverLegacy.spec"
qparmspec_defs shorDefs   from "FormalRV/Examples/Shor/ShorLegacy.spec"
qparmspec_defs measDefs   from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec"
qparmspec_defs lookupDefs from "FormalRV/Examples/Lookup/LookupLegacy.prog"

/-! ## §0c THE TABLES ARE THE PARSE — and Grover's is the one that is NOT empty -/

/-- ★★★ **GROVER'S FIVE SPEC FUNCTIONS, IN FILE ORDER.**  ⚠ This is the control that the `define`
    column reaches Lean at all: before the fix this list was `[]` for every lane, and every call
    to any of these names evaluated to `0`. -/
theorem grover_defs_are_the_parse :
    groverDefs.map (fun p => (p.1, p.2.params)) =
      [ ("binom", ["m", "j"]), ("grvSin", ["n"]), ("grvCos", ["n"])
      , ("grvAmp", ["n", "k"]), ("groverProb", ["n", "k"]) ] := rfl

/-- ⚠ …and it is NOT empty, which is the state every lane was in. -/
theorem grover_defs_are_not_empty : groverDefs ≠ [] := by
  intro h
  have hp := grover_defs_are_the_parse
  rw [h] at hp
  simp at hp

/-- ⚠ **THE OTHER FOUR LANES STILL DECLARE NO `define`, AND THAT IS RECORDED, NOT ASSUMED.**
    `FormalRV/QParamSpec/ParserCheck.lean` §15's header used to SAY this in prose; prose goes stale silently.
    When a lane gains its spec functions this theorem goes red and must be updated — which is the
    point. -/
theorem the_other_three_lanes_declare_no_defines :
    djDefs = [] ∧ shorDefs = [] ∧ measDefs = [] :=
  ⟨rfl, rfl, rfl⟩

/-- ★ **AND LOOKUP IS NO LONGER ONE OF THEM** (2026-08-21).  `FormalRV/Examples/Lookup/LookupLegacy.prog` now
    carries the corpus's nine spec functions, two of them RECURSIVE pairs, so the theorem above
    went red exactly as it was written to. -/
theorem lookup_defs_are_not_empty : lookupDefs ≠ [] := by
  intro h
  have hw : (lookupDefs.find? (fun p => p.1 == "wordPop")).isSome = true := by rfl
  rw [h] at hw
  simp at hw

/-! ## §0d ⚠⚠★★★ **EVERY LANE'S `qWidth` PARSES — AND ONE OF THEM DID NOT**

`Ctx.rbase` is `match b.qWidth with | some w => … | none => 0`.  So a declaration line the SPEC
reader cannot parse does not fail: it yields `qWidth = none`, `rbase = 0`, and `c[j]` silently names
wire `j` — the DATA band.  That is the DJ record-base bug (`§VI` below) arriving by a completely
different route: not a guess this time, but a SILENT PARSE FAILURE with a `0` default.

⚠ **AND IT WAS LIVE.**  `FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog` declared `program[q: 3·n, c: n]` with
U+00B7.  `FormalRV/QParamSpec/Parser.lean` accepts BOTH `·` and `*`; `GRAMMAR.md` §1 spells multiplication
`*` and `QParamParser` reads only that — so `measReq.qWidth` was `none` and MeasAdder's record base
was `0` instead of `3n`.  Nothing was wrong YET, because no MeasAdder spec line mentions `c[…]`;
the first `outcomes` line written would have been silently wrong by `3n` wires.  Fixed at source
(the declaration now reads `3*n`, which both readers accept).

★ THIS THEOREM IS THE GATE.  A lane whose declaration line drifts back out of the spec grammar
takes it RED instead of quietly defaulting to `0`. -/
theorem every_lane_qWidth_parses :
    djReq.qWidth.isSome = true ∧ groverReq.qWidth.isSome = true
      ∧ shorReq.qWidth.isSome = true ∧ measReq.qWidth.isSome = true
      ∧ lookupReq.qWidth.isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ★ …and MeasAdder's is the fixed one, `3*n`, spelled out so the fix cannot silently revert. -/
theorem meas_qWidth_is_three_n :
    measReq.qWidth = some (SExpr.mul (.lit 3) (.var "n")) := rfl

/-- A ℕ-valued environment, cast into the spec language's ℂ-valued one.
    ⚠ `Nat.cast`, deliberately — `toI_natCast` is stated at `((n : ℕ) : ℂ)` and an `OfNat` literal
    would not match it, leaving every clause opaque to `omega`. -/
def natEnv (e : List (String × Nat)) : List (String × ℂ) :=
  e.map (fun p => (p.1, ((p.2 : ℕ) : ℂ)))

/-- ★★★ **THE CONTEXT A BLOCK IS READ IN — RECORD BASE INCLUDED, FROM THE FILE.**
    `c[j]` is wire `qWidth + j`, and `qWidth` is the `q:` expression of the unit's own declaration
    line.  A lane never supplies it. -/
noncomputable def ctxOf (b : SpecBlock) (dim : Nat) (e : List (String × Nat)) : Ctx :=
  let base : Ctx := { vars := ("dim", ((dim : ℕ) : ℂ)) :: natEnv e }
  { base with rbase := match b.qWidth with
      | some w => toN (SExpr.evalF [] 64 base w)
      | none   => 0 }

/-- The precondition of a parsed block, at a ℕ environment. -/
noncomputable def preAt (b : SpecBlock) (dim : Nat) (e : List (String × Nat)) : Prop :=
  b.pre [] 64 { vars := ("dim", ((dim : ℕ) : ℂ)) :: natEnv e }

/-! The four-lemma unfolding set every consumer needs.  ⚠ It exists because the new route goes
    ℕ → ℂ → ℤ while the legacy `GExpr.eval (.lit n)` WAS the ℕ literal; that is the whole cost of
    the migration, and naming it once is what keeps it from being rediscovered per lane. -/
attribute [local simp] SProp'.holds CmpOp.rel SExpr.evalF Ctx.lookupVar

/-! ## §1 DEUTSCH–JOZSA

`requires 0 < n ∧ n + 1 ≤ dim ∧ rec + n + n ≤ dim ∧ n < rec ∧ a < 2^n` -/

/-- ★★★ **THE PARSED DJ PRECONDITION IS INHABITED.**  `n = 3`, `rec = 4`, `a = 5`, `dim = 11`. -/
theorem dj_W_inhabited' : preAt djReq 11 [("n", 3), ("rec", 4), ("a", 5)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [preAt, natEnv, SpecBlock.pre, underBinders, toI, toN, Ctx.lookupVar] <;> norm_num

/-! ## §2 GROVER

`requires 2 ≤ n ∧ s < 2^n ∧ n ≤ anc ∧ anc + (n - 2) ≤ rec ∧ rec + n + n ≤ dim` -/

/-- ★★★ **THE PARSED GROVER PRECONDITION IS INHABITED.**  `n = 4`, `s = 3`, `anc = 4`, `rec = 6`,
    `dim = 14`.  ⚠ `anc + (n - 2)` uses the tower's EXACT subtraction, not ℕ-monus; at `n = 4` the
    two agree, which is why this witness does not distinguish them — `sub_is_exact` does. -/
theorem grover_W_inhabited' :
    preAt groverReq 14 [("n", 4), ("s", 3), ("anc", 4), ("rec", 6)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [preAt, natEnv, SpecBlock.pre, underBinders, toI] <;> norm_num

/-! ## §3 VANILLA SHOR — the logical level

⚠ **THE SHIPPED BLOCK HAS NO PREFIX BINDER, AND `FormalRV/QParamSpec/QParam/Shor.prog`'s DOES.**  The shipped
`requires` carries its order existentially — `(∃ r < 2^m . …)` — INSIDE the conjunction, where the
design corpus hoists it to a `∀ r < N .` prefix.  Both are grammatical; they are different
statements, and a lane that assumed the prefix would introduce `r` where it must PROVIDE one.
Recorded because it is exactly the kind of divergence the two-corpora split hides. -/

/-- ★★★★ **THE PARSED VANILLA-SHOR PRECONDITION IS INHABITED, FROM THE SHIPPED FILE.**
    `m = 8`, `bits = 5`, `N = 15`, `a = 2`, `ainv = 8`, `rec = 31`, `dim = 47` — the lane's own
    witness (`FormalRV/QParamSpec/Shor.lean`'s `shorWitnessEnv`), and the order is `r = 4`
    (`2⁴ = 16 ≡ 1 mod 15`, and no smaller positive power is). -/
theorem shor_W_inhabited' :
    preAt shorReq 47 [("m", 8), ("bits", 5), ("N", 15), ("a", 2), ("ainv", 8), ("rec", 31)] := by
  refine ⟨?_, ?_, ⟨4, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [preAt, natEnv, SpecBlock.pre, underBinders, toI, toN, Ctx.lookupVar,
          Ctx.withVar, SProp'.holds, CmpOp.rel, SExpr.evalF] <;>
    norm_num <;>
    -- ⚠ the order-MINIMALITY clause `∀ s < r . 0 < s → a^s % N ≠ 1` cannot go by `decide`: the
    -- exponent sits under `⌊(·).re⌋` and ℂ is noncomputable, so the instance gets stuck rather
    -- than deciding.  It is a four-case check, done by hand.
    first
      | decide
      | (intro k hk hkp
         have h3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
         rcases h3 with rfl | rfl | rfl <;> norm_num)

/-! ## §V ANTI-VACUITY — these are the PARSE, not a lookalike -/

theorem dj_is_the_parse     : djReq.unit = "program" := rfl
theorem grover_is_the_parse : groverReq.unit = "program" := rfl
theorem shor_is_the_parse   : shorReq.unit = "program" := rfl
theorem meas_is_the_parse   : measReq.unit = "program" := rfl
theorem lookup_is_the_parse : lookupReq.unit = "program" := rfl

/-- ⚠ …and each carries a REAL precondition, not `tt`.  A parser that silently produced `SProp'.tt`
    would make every `inhabited` theorem above trivially true. -/
theorem dj_requires_is_not_trivial     : djReq.requires ≠ SProp'.tt :=
  fun h => SProp'.noConfusion h
theorem grover_requires_is_not_trivial : groverReq.requires ≠ SProp'.tt :=
  fun h => SProp'.noConfusion h
theorem shor_requires_is_not_trivial   : shorReq.requires ≠ SProp'.tt :=
  fun h => SProp'.noConfusion h
theorem meas_requires_is_not_trivial   : measReq.requires ≠ SProp'.tt :=
  fun h => SProp'.noConfusion h
theorem lookup_requires_is_not_trivial : lookupReq.requires ≠ SProp'.tt :=
  fun h => SProp'.noConfusion h

/-! ## §VI THE RECORD OFFSET IS REAL — `c[0,n)` IS NOT `q[0,n)`

⚠⚠ THE CONTROL THAT WOULD HAVE CAUGHT THE BUG.  `Band.wires` used to match `Space` with `_`, so
`c[0,n)` and `q[0,n)` returned THE SAME wires and DJ's `outcomes Pr[c[0,n) = a]` measured the three
DATA qubits instead of the record.  Well-typed, green, silently wrong.  These two pin the fix. -/

/-- DJ's environment: `rec = 4`, `n = 3`, and the record base READ FROM `DJLegacy.prog`'s
    `program[q: rec + n, c: n]` — so `rbase = 7`. -/
noncomputable def djCtx : Ctx := ctxOf djReq 11 [("n",3),("rec",4),("a",5)]

/-- ⚠ The declaration line IS parsed — `program[q: rec + n, c: n]`.  A `rfl` pin, because
    `qparmspec_def` constants carry no equation lemmas and `simp` cannot unfold them. -/
theorem dj_qWidth_is_the_declaration :
    djReq.qWidth = some (SExpr.add (.var "rec") (.var "n")) := rfl

/-- ★★★ **THE RECORD BASE IS THE DECLARED QUBIT WIDTH, `rec + n = 7`** — not `rec`. -/
theorem dj_rbase_is_the_declared_width : djCtx.rbase = 7 := by
  simp only [djCtx, ctxOf, dj_qWidth_is_the_declaration]
  simp [natEnv, toN, toI, Ctx.lookupVar, SExpr.evalF]

/-- ★★★ **`c[0,n)` IS WIRES `[rec+n, rec+2n)`.**  At DJ's witness: `[7, 8, 9]`.

⚠⚠ THIS THEOREM PREVIOUSLY ASSERTED `[4, 5, 6]` AND WAS WRONG.  `Ctx.recBase` used to be
`toN (lookupVar "rec")` — a GUESS that the record base is whatever variable is called `rec`.
`FormalRV/Examples/DJ/DJLegacy.prog` declares `program[q: rec + n, c: n]`, so DJ's records start at
`rec + n = 7`; `[4,5,6]` is the PADDING band.  `FormalRV/QParamSpec/DJ.lean:170` had said so all along
("use `djRecBase`, never `djRec`, wherever a WIRE is meant").  The base is now PARSED from the
declaration line rather than guessed. -/
theorem dj_c_band_is_offset :
    (Band.range .c (.lit 0) (.var "n")).wires [] 64 djCtx = [7, 8, 9] := by
  have hb : djCtx.recBase = 7 := dj_rbase_is_the_declared_width
  have hn : toN (SExpr.evalF [] 64 djCtx (SExpr.var "n")) = 3 := by
    simp only [djCtx, ctxOf, dj_qWidth_is_the_declaration]
    simp [natEnv, toN, toI, Ctx.lookupVar, SExpr.evalF]
  have hlo : toN (SExpr.evalF [] 64 djCtx (SExpr.lit 0)) = 0 := by
    simp [toN, toI, SExpr.evalF]
  simp only [Band.wires, hb, hn, hlo]
  decide

/-- ★ …and `q[0,n)` is NOT offset — the two bands are genuinely different wire lists. -/
theorem dj_q_band_is_not_offset :
    (Band.range .q (.lit 0) (.var "n")).wires [] 64 djCtx = [0, 1, 2] := by
  have hb : djCtx.recBase = 7 := dj_rbase_is_the_declared_width
  have hn : toN (SExpr.evalF [] 64 djCtx (SExpr.var "n")) = 3 := by
    simp only [djCtx, ctxOf, dj_qWidth_is_the_declaration]
    simp [natEnv, toN, toI, Ctx.lookupVar, SExpr.evalF]
  have hlo : toN (SExpr.evalF [] 64 djCtx (SExpr.lit 0)) = 0 := by
    simp [toN, toI, SExpr.evalF]
  simp only [Band.wires, hb, hn, hlo]
  decide

theorem c_band_ne_q_band :
    (Band.range .c (.lit 0) (.var "n")).wires [] 64 djCtx
      ≠ (Band.range .q (.lit 0) (.var "n")).wires [] 64 djCtx := by
  rw [dj_c_band_is_offset, dj_q_band_is_not_offset]; decide

/-! ## §VII THE STRIDED-SPAN CLAUSE IS LIVE — the control for a SILENT-ZERO parse

⚠⚠ `FormalRV/Examples/Lookup/LookupLegacy.prog`'s clause `posBase + posStride*W ≤ ctrl` was, until 2026-08-20,
written with U+00B7 (`posStride·W`).  `isIdent` admitted non-ASCII characters so `α` could be a
variable, so the whole thing lexed as ONE identifier; `Ctx.lookupVar` returns `0` for an unknown
name without failing; and the clause silently read `posBase + 0 ≤ ctrl`.  Green build, no error.

★ THIS WITNESS DISCRIMINATES.  At `posBase = 2`, `posStride = 3`, `W = 4`, `ctrl = 3`:
  • the BUGGY reading is `2 + 0 ≤ 3` — TRUE, so the precondition would be inhabited here;
  • the CORRECT reading is `2 + 12 ≤ 3` — FALSE.
So this theorem is exactly the statement that the multiplication is being read. -/
theorem lookup_strided_span_clause_is_live :
    ¬ preAt lookupReq 100
        [("d", 1), ("W", 4), ("posStride", 3), ("addrBase", 0), ("ancBase", 1),
         ("posBase", 2), ("ctrl", 3)] := by
  intro h
  -- ⚠ `qparmspec_def` constants carry no equation lemmas, so `simp` cannot unfold `lookupReq`;
  -- `obtain` reaches the clause through `whnf`, which is how the `_inhabited'` theorems above
  -- get at their conjuncts too.
  obtain ⟨-, -, -, -, -, h6, -⟩ := h
  simp [natEnv, toI, Ctx.lookupVar, CmpOp.rel, SExpr.evalF] at h6
  -- `h6 : 2 + ⌊3 * 4⌋ ≤ 3` — the MULTIPLICATION is read; `12` is what the buggy parse read as `0`.
  norm_num at h6

end FormalRV.QParamSpec.QParamSpec.Binding

#print axioms FormalRV.QParamSpec.QParamSpec.Binding.dj_W_inhabited'
#print axioms FormalRV.QParamSpec.QParamSpec.Binding.grover_W_inhabited'
#print axioms FormalRV.QParamSpec.QParamSpec.Binding.shor_W_inhabited'
