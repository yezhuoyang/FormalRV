import FormalRV.QParamSpec.QParam.QParamFromProg

/-!
# Parsed spec obligations of DJ, Grover and vanilla Shor, inhabited

This module shows how a proof is stated against a parsed obligation: it binds the spec
blocks and `define` tables parsed from the `.prog` files of Deutsch-Jozsa, Grover and vanilla Shor
and proves each `requires` inhabited at a witness (`dj_W_inhabited'`, `grover_W_inhabited'`,
`shor_W_inhabited'`). Further checks show that the constants are the parse (`dj_is_the_parse`), that
the `define` tables are read (`grover_defs_are_the_parse`), that every example's `qWidth` parses
(`every_lane_qWidth_parses`), that the record band is offset from the quantum band
(`dj_c_band_is_offset`), and that the strided-span clause is live
(`lookup_strided_span_clause_is_live`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Binding

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.FromProg

/-! ## §0 The parsed obligations — three `.prog` files, three Lean constants -/

-- Editing a `.prog` file changes nothing Lake tracks.  `qparmspec_def` reads the file at
-- elaboration time, but the module trace has no input-file list, so `lake build` replays a stale
-- `.olean` and reports the old parse.  Touching this comment forces the re-read.
qparmspec_def djReq     from "FormalRV/Examples/DJ/DJLegacy.spec"     for "program"
qparmspec_def groverReq from "FormalRV/Examples/Grover/GroverLegacy.spec" for "program"
qparmspec_def shorReq   from "FormalRV/Examples/Shor/ShorLegacy.spec"   for "program"
qparmspec_def measReq   from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "program"
qparmspec_def lookupReq from "FormalRV/Examples/Lookup/LookupLegacy.prog" for "program"

/-! ## §0b The `define` tables

`qparmspec_defs` reflects each file's value-level `DefEnv`, so a consumer evaluates a line against
the file's own functions.  Against `de := []`, `SExpr.evalF`'s `.app` arm is `| none => 0`, and
`parseAtom` emits `.app f ps` for any name without checking it is declared, so a line written in
the file's own functions would mean `0`: Grover's `outcomes Pr[ c[0,n) = s ] = groverProb(n,k)`
would read `Pr[…] = 0`, with no error and no warning.

One file, one pair.  `<name>Req` and `<name>Defs` are two reads of the same path; a consumer that
crosses them (`specOutcomes groverReq lookupDefs …`) is reading one file's line against another
file's functions, and no type stops it.  §0c pins each table to a distinguishing member of its own
file, so a crossed pair goes red instead of going unnoticed. -/

qparmspec_defs djDefs     from "FormalRV/Examples/DJ/DJLegacy.spec"
qparmspec_defs groverDefs from "FormalRV/Examples/Grover/GroverLegacy.spec"
qparmspec_defs shorDefs   from "FormalRV/Examples/Shor/ShorLegacy.spec"
qparmspec_defs measDefs   from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec"
qparmspec_defs lookupDefs from "FormalRV/Examples/Lookup/LookupLegacy.prog"

/-! ## §0c The tables are the parse of the files -/

/-- Grover's five spec functions, in file order. With an empty table every call to one of these
names would evaluate to `0`. -/
theorem grover_defs_are_the_parse :
    groverDefs.map (fun p => (p.1, p.2.params)) =
      [ ("binom", ["m", "j"]), ("grvSin", ["n"]), ("grvCos", ["n"])
      , ("grvAmp", ["n", "k"]), ("groverProb", ["n", "k"]) ] := rfl

/-- …and it is not empty. -/
theorem grover_defs_are_not_empty : groverDefs ≠ [] := by
  intro h
  have hp := grover_defs_are_the_parse
  rw [h] at hp
  simp at hp

/-- The spec files of Deutsch-Jozsa, Shor and the measured adder declare no `define`. -/
theorem the_other_three_lanes_declare_no_defines :
    djDefs = [] ∧ shorDefs = [] ∧ measDefs = [] :=
  ⟨rfl, rfl, rfl⟩

/-- Lookup's table is not empty. `FormalRV/Examples/Lookup/LookupLegacy.prog` has nine `define`
lines, among them two recursive pairs. -/
theorem lookup_defs_are_not_empty : lookupDefs ≠ [] := by
  intro h
  have hw : (lookupDefs.find? (fun p => p.1 == "wordPop")).isSome = true := by rfl
  rw [h] at hw
  simp at hw

/-! ## §0d The `qWidth` of every example parses

`Ctx.rbase` is the value of `b.qWidth`, or `0` when that is `none`. A declaration line that the spec
reader cannot parse therefore gives `rbase = 0` without an error, and `c[j]` names wire `j` of the
data band. The theorem below checks that the five declaration lines parse. Multiplication is written
`*` in them: `FormalRV/QParamSpec/Parser.lean` accepts `·` too, and `QParamParser` does not. -/
theorem every_lane_qWidth_parses :
    djReq.qWidth.isSome = true ∧ groverReq.qWidth.isSome = true
      ∧ shorReq.qWidth.isSome = true ∧ measReq.qWidth.isSome = true
      ∧ lookupReq.qWidth.isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The measured adder's declared width is `3*n`. -/
theorem meas_qWidth_is_three_n :
    measReq.qWidth = some (SExpr.mul (.lit 3) (.var "n")) := rfl

/-- A ℕ-valued environment, cast into the spec language's ℂ-valued one.
    `Nat.cast`, deliberately — `toI_natCast` is stated at `((n : ℕ) : ℂ)` and an `OfNat` literal
    would not match it, leaving every clause opaque to `omega`. -/
def natEnv (e : List (String × Nat)) : List (String × ℂ) :=
  e.map (fun p => (p.1, ((p.2 : ℕ) : ℂ)))

/-- **The context a block is read in — record base included, from the file.**
    `c[j]` is wire `qWidth + j`, and `qWidth` is the `q:` expression of the unit's own declaration
    line.  A proof never supplies it. -/
noncomputable def ctxOf (b : SpecBlock) (dim : Nat) (e : List (String × Nat)) : Ctx :=
  let base : Ctx := { vars := ("dim", ((dim : ℕ) : ℂ)) :: natEnv e }
  { base with rbase := match b.qWidth with
      | some w => toN (SExpr.evalF [] 64 base w)
      | none   => 0 }

/-- The precondition of a parsed block, at a ℕ environment. -/
noncomputable def preAt (b : SpecBlock) (dim : Nat) (e : List (String × Nat)) : Prop :=
  b.pre [] 64 { vars := ("dim", ((dim : ℕ) : ℂ)) :: natEnv e }

/-! The four unfolding lemmas for literals: `SExpr` evaluates in ℂ and is read back in ℤ, while
`GExpr.eval (.lit n)` is the ℕ literal. -/
attribute [local simp] SProp'.holds CmpOp.rel SExpr.evalF Ctx.lookupVar

/-! ## §1 Deutsch–Jozsa

`requires 0 < n ∧ n + 1 ≤ dim ∧ rec + n + n ≤ dim ∧ n < rec ∧ a < 2^n` -/

/-- **The parsed DJ precondition is inhabited.**  `n = 3`, `rec = 4`, `a = 5`, `dim = 11`. -/
theorem dj_W_inhabited' : preAt djReq 11 [("n", 3), ("rec", 4), ("a", 5)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [natEnv, toI, Ctx.lookupVar]; norm_num

/-! ## §2 Grover

`requires 2 ≤ n ∧ s < 2^n ∧ n ≤ anc ∧ anc + (n - 2) ≤ rec ∧ rec + n + n ≤ dim` -/

/-- **The parsed Grover precondition is inhabited.**  `n = 4`, `s = 3`, `anc = 4`, `rec = 6`,
    `dim = 14`.  `anc + (n - 2)` uses the tower's exact subtraction, not ℕ-monus; at `n = 4` the
    two agree, which is why this witness does not distinguish them — `sub_is_exact` does. -/
theorem grover_W_inhabited' :
    preAt groverReq 14 [("n", 4), ("s", 3), ("anc", 4), ("rec", 6)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [natEnv, toI]; norm_num

/-! ## §3 Vanilla Shor — the logical level

The block has no prefix binder. Its `requires` carries the order as `(∃ r < 2^m . …)` inside the
conjunction, not as a prefix `∀ r < N .`, so a proof provides `r` and does not introduce it. -/

/-- The parsed precondition of vanilla Shor is inhabited, at `m = 8`, `bits = 5`, `N = 15`, `a = 2`,
`ainv = 8`, `rec = 31`, `dim = 47`, which is `shorWitnessEnv` of
`FormalRV/Examples/Shor/GadgetSpec.lean`. The order is `r = 4`: `2⁴ = 16 ≡ 1 mod 15`, and no smaller
positive power is `1`. -/
theorem shor_W_inhabited' :
    preAt shorReq 47 [("m", 8), ("bits", 5), ("N", 15), ("a", 2), ("ainv", 8), ("rec", 31)] := by
  refine ⟨?_, ?_, ⟨4, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [natEnv, toI, toN, Ctx.lookupVar,
          Ctx.withVar, SProp'.holds, CmpOp.rel, SExpr.evalF] <;>
    norm_num
  -- the minimality clause `∀ s < r . 0 < s → a^s % N ≠ 1` cannot go by `decide`: the
  -- exponent sits under `⌊(·).re⌋` and ℂ is noncomputable, so the instance gets stuck.
  -- Its three cases are checked one by one.
  intro k hk hkp
  have h3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h3 with rfl | rfl | rfl <;> norm_num

/-! ## §V The constants are the parse -/

theorem dj_is_the_parse     : djReq.unit = "program" := rfl
theorem grover_is_the_parse : groverReq.unit = "program" := rfl
theorem shor_is_the_parse   : shorReq.unit = "program" := rfl
theorem meas_is_the_parse   : measReq.unit = "program" := rfl
theorem lookup_is_the_parse : lookupReq.unit = "program" := rfl

/-- Each block carries a precondition other than `tt`. A parser that produced `SProp'.tt` would make
every `inhabited` theorem above trivially true. -/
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

/-! ## §VI The record offset is real — `c[0,n)` is not `q[0,n)`

`Band.wires` distinguishes the `Space`: matching it with `_` would make `c[0,n)` and `q[0,n)`
return the same wires, and DJ's `outcomes Pr[c[0,n) = a]` would measure the three data qubits
instead of the record, without a type error. The theorems below show that the two bands differ. -/

/-- DJ's environment: `rec = 4`, `n = 3`, and the record base read from `DJLegacy.prog`'s
    `program[q: rec + n, c: n]` — so `rbase = 7`. -/
noncomputable def djCtx : Ctx := ctxOf djReq 11 [("n",3),("rec",4),("a",5)]

/-- The declaration line is parsed — `program[q: rec + n, c: n]`.  A `rfl` pin, because
    `qparmspec_def` constants carry no equation lemmas and `simp` cannot unfold them. -/
theorem dj_qWidth_is_the_declaration :
    djReq.qWidth = some (SExpr.add (.var "rec") (.var "n")) := rfl

/-- **The record base is the declared qubit width, `rec + n = 7`** — not `rec`. -/
theorem dj_rbase_is_the_declared_width : djCtx.rbase = 7 := by
  simp only [djCtx, ctxOf, dj_qWidth_is_the_declaration]
  simp [natEnv, toN, toI, Ctx.lookupVar, SExpr.evalF]

/-- **`c[0,n)` is wires `[rec+n, rec+2n)`.**  At DJ's witness: `[7, 8, 9]`.

`Ctx.recBase` is parsed from the declaration line, not guessed from whatever variable is called
`rec`.  `FormalRV/Examples/DJ/DJLegacy.prog` declares `program[q: rec + n, c: n]`, so DJ's records
start at `rec + n = 7`; `[4,5,6]` is the padding band (`djRecBase` in
`FormalRV/Examples/DJ/GadgetSpec/SpecFields.lean`: "use `djRecBase`, never `djRec`, wherever a wire
is meant"). -/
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

/-- …and `q[0,n)` is not offset — the two bands are genuinely different wire lists. -/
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

/-! ## §VII The strided-span clause is read

`FormalRV/Examples/Lookup/LookupLegacy.prog`'s clause `posBase + posStride*W ≤ ctrl` must be
written with `*`.  Written with U+00B7 (`posStride·W`), it would lex as one identifier (`isIdent`
admits non-ASCII characters so `α` can be a variable), `Ctx.lookupVar` would return `0` for the
unknown name without failing, and the clause would read `posBase + 0 ≤ ctrl`.

The witness separates the two readings. At `posBase = 2`, `posStride = 3`, `W = 4`, `ctrl = 3`:
  • that reading is `2 + 0 ≤ 3` — true, so the precondition would be inhabited here;
  • the correct reading is `2 + 12 ≤ 3` — false.
So the theorem shows that the multiplication is read. -/
theorem lookup_strided_span_clause_is_live :
    ¬ preAt lookupReq 100
        [("d", 1), ("W", 4), ("posStride", 3), ("addrBase", 0), ("ancBase", 1),
         ("posBase", 2), ("ctrl", 3)] := by
  intro h
  -- `qparmspec_def` constants carry no equation lemmas, so `simp` cannot unfold `lookupReq`;
  -- `obtain` reaches the clause through `whnf`, which is how the `_inhabited'` theorems above
  -- get at their conjuncts too.
  obtain ⟨-, -, -, -, -, h6, -⟩ := h
  simp [natEnv, toI, Ctx.lookupVar, CmpOp.rel, SExpr.evalF] at h6
  -- `h6 : 2 + ⌊3 * 4⌋ ≤ 3` — the multiplication is read.
  norm_num at h6

end FormalRV.QParamSpec.QParamSpec.Binding
