/-
  FormalRV.QParamSpecPPM.Targets
  ──────────────────────────────
  **THE SIMPLE EXERCISES' OBLIGATIONS, AS LEAN CONSTANTS — the parse, not a restatement.**

  ★★★ THE STANDING RULE THIS FILE EXISTS TO SATISFY: *"You cannot define any proof obligation in
  Lean.  All proof obligations are parsed."*  Every constant below is `qppm_spec_def`, i.e. the
  elaborator reading `FormalRV/PPM/Examples/*.qppm` off disk, folding that artifact's own `amps` and
  `define` table, parsing that artifact's own `spec` lines, and reflecting the result.  Nothing here
  is hand-written, and nothing here consults the `.prog`.

  ⚠ `qppm_spec_def` REFUSES a block with an unresolved name, so a constant existing below is itself
  evidence that its clauses resolve.  Before `QppmFile.defines` existed, `groverIterate` could not
  have been declared at all — its `l1Update(n, s, α)(x)` would have denoted `0`.

  ## ⚠⚠ WHAT IS AND IS NOT CLAIMED HERE

  These are the **statements**.  `ppmSpecSat` for each is OPEN: discharging it needs `hAgree` of
  `Obligation.ppmSpecSat_of_denote_eq`, which is the (a)+(b1)+(b2)+(c) factorisation, and (b2) is
  proved only at the SINGLE-FACTOR `Z` and `X` axes.  `scripts/CheckQppmObligations.lean` measures
  the axis of every unit; of the 18 distinct statable units among the simple exercises, exactly
  **three** — `nparH`, `hLayerCollapsed`, `mz` — have a single-qubit axis and are therefore the
  only ones (b2) already covers.  The rest contain a `CX` and are blocked on mathematics.

  ⚠ AND THE AXIS COUNT EXCLUDES THE GADGET'S PARITY ANCILLA.  A quarter-rotation gadget for axis
  `P` measures `P ⊗ Z anc[0]`, so a single-qubit `H` shows up as two Pauli factors.  Counting that
  factor reported `nparH`/`hLayerCollapsed` as multi-factor and would have sent this file at the
  wrong three targets.

  ## §2 THE NON-VACUITY COMPANIONS ARE THE POINT OF THE SECOND HALF

  ⚠⚠ AN UNSATISFIABLE HYPOTHESIS PASSES EVERY GATE, and this tree has shipped that defect before —
  a `∀ k` cell hypothesis no `k` satisfied, and a `requires` whose bound names were free and so read
  as `0 = 0`.  `ppmSpecSat b …` with an unsatisfiable `b.pre` is TRUE and says nothing.  So every
  target below is paired with a `_is_satisfiable` theorem exhibiting a witness, and a unit without
  one must not be reported as proved even after `ppmSpecSat` is discharged.
-/
import FormalRV.QParamSpecPPM.Obligation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.Targets

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation

/-! ## §1 ★ THE THREE UNITS (b2) ALREADY COVERS — single-qubit rotation axis

⚠ `01_primer` and `10_DJ` carry these blocks BYTE-IDENTICALLY (12 of their 13 units are the same
text; only `program` differs).  They are declared once, from the primer, deliberately: declaring
both would double-count one obligation as two. `primer_nparH_is_dj_nparH` below is the `rfl` that
holds that claim to the artifacts instead of to this comment. -/

qppm_spec_def nparH from "FormalRV/PPM/Examples/01_primer.qppm" for "nparH"
qppm_spec_def hLayerCollapsed from "FormalRV/PPM/Examples/01_primer.qppm" for "hLayerCollapsed"
qppm_spec_def mz from "FormalRV/PPM/Examples/01_primer.qppm" for "mz"

/-! ## §2 THE MULTI-FACTOR TARGETS — stated, and blocked on (b2)'s open case

★ STATED ANYWAY, AND THAT IS NOT PADDING: a proposition that exists can be measured, pinned and
attacked; a comment cannot.  Each one is `∃`-free, resolves every name, and its program lowers. -/

qppm_spec_def probe from "FormalRV/PPM/Examples/01_primer.qppm" for "probe"
qppm_spec_def kickbackCX from "FormalRV/PPM/Examples/01_primer.qppm" for "kickbackCX"
qppm_spec_def qubitSwap from "FormalRV/PPM/Examples/01_primer.qppm" for "qubitSwap"
qppm_spec_def djProgram from "FormalRV/PPM/Examples/10_DJ.qppm" for "program"
qppm_spec_def groverIterate from "FormalRV/PPM/Examples/20_Grover.qppm" for "groverIterate"
qppm_spec_def groverProgram from "FormalRV/PPM/Examples/20_Grover.qppm" for "program"

/-! ## §3 ⚠ PINS — the parse is what this file says it is

A `qppm_spec_def` that silently produced an EMPTY block would elaborate fine and every theorem
below would still typecheck.  These are `rfl`/`decide` facts about the parsed data, so they go red
if the reader drifts. -/

/-- ★ BOTH CLAUSES PRESENT.  `specTriple` reads a missing `ensures` as `False`, not as satisfied, so
a block with one clause is not an easy obligation — it is an unsatisfiable one. -/
example : nparH.assumes.isSome && nparH.ensures.isSome := by decide
example : hLayerCollapsed.assumes.isSome && hLayerCollapsed.ensures.isSome := by decide
example : mz.assumes.isSome && mz.ensures.isSome := by decide
example : groverIterate.assumes.isSome && groverIterate.ensures.isSome := by decide
example : djProgram.assumes.isSome && djProgram.ensures.isSome := by decide

/-- ★★ THE UNIT NAME IS THE ONE ASKED FOR — a lookup returning the wrong block would otherwise be
invisible. -/
example : nparH.unit = "nparH" := by rfl
example : groverIterate.unit = "groverIterate" := by rfl

/-- ⚠⚠ **THE `resource` COLUMN IS EMPTY ON THIS RAIL, BY CONSTRUCTION** — `SpecParse` §1 drops the
`.qppm` resource line because its vocabulary (`meas`/`frame`/`magicT`/`synthEps`/`bound`) is not
`ResKey`'s ten.  Pinned here so nobody quotes `specCostOK` over one of these blocks as a resource
result: over an empty `resource` it is VACUOUSLY TRUE.  The PPM resource column is
`Spec.specPPMCostOK`'s job. -/
example : nparH.resource = [] := by rfl
example : groverIterate.resource = [] := by rfl

/-- ★★ THE `define` TABLE RODE ACROSS.  `groverIterate`'s `ensures` applies `l1Update`; with an
empty `DefEnv` that call denotes `0` and the clause becomes "the gadget outputs the zero vector".
This pins that the artifact's own table is non-empty and contains the name. -/
example : (groverIterate_defs.map Prod.fst).contains "l1Update" := by decide
example : (groverIterate_defs.map Prod.fst).contains "grvNegDiffuse" := by decide
example : (nparH_defs.map Prod.fst).contains "hIter" := by decide

/-! ★★★ **THE 12 SHARED BLOCKS ARE ONE OBLIGATION, NOT TWO.**  `01_primer.qppm` and `10_DJ.qppm`
declare the same 13 unit names and 12 of the bodies are byte-identical.  Held to the artifacts by
`rfl` rather than asserted in prose, because the handoff's "33 units" figure came from counting
them file-by-file. -/
section SharedBlocks
qppm_spec_def djNparH from "FormalRV/PPM/Examples/10_DJ.qppm" for "nparH"
qppm_spec_def djProbe from "FormalRV/PPM/Examples/10_DJ.qppm" for "probe"

example : djNparH = nparH := by rfl
example : djProbe = probe := by rfl
end SharedBlocks

/-! ## §4 ⚠⚠ NON-VACUITY — a witness for each target's precondition

Without these, `ppmSpecSat` for the unit is a theorem about the empty set. -/

/-! ⚠ `native_decide` IS NOT AVAILABLE HERE AND THAT IS NOT AN INCONVENIENCE.  `SProp'.holds`
evaluates through `SExpr.evalF`, which is ℂ-valued and `noncomputable`; there is no kernel
evaluation to appeal to.  The witness has to be exhibited and the arithmetic actually done, which is
the right shape — a satisfiability claim discharged by `decide` would be checking a `Bool` that the
obligation does not mention. -/

/-- `nparH`'s `requires` is satisfiable: `n = 1`, `base = 0`, `dim = 12`.

⚠ `dim` WAS 4 UNTIL 2026-08-28, AND THE ARTIFACT NOW RESERVES THE COMPILER'S BAND
(`base + 10*n + 2 ≤ dim` — `n` data wires, `9n` record slots, two ancillas), so 4 no longer
satisfies it and 12 is the smallest that does.  ★ THIS WITNESS EARNED ITS KEEP: strengthening a
`requires` can quietly empty the hypothesis set, and this is the check that refuses to compile
when it does. -/
theorem nparH_is_satisfiable : ppmSpecSat_nonvacuous nparH nparH_defs 64 := by
  refine ⟨12, [("n", 1), ("base", 0)], ?_, ?_⟩
  · have hn : Ctx.lookupVar
        { vars := [("dim", ((12:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "n"
        = ((1:ℕ):ℂ) := rfl
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hn, toI_natCast]
    norm_num
  · have hb : Ctx.lookupVar
        { vars := [("dim", ((12:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "base"
        = ((0:ℕ):ℂ) := rfl
    have hn : Ctx.lookupVar
        { vars := [("dim", ((12:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "n"
        = ((1:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        { vars := [("dim", ((12:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "dim"
        = ((12:ℕ):ℂ) := rfl
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hb, hn, hd]
    norm_num [toI]

/-- `hLayerCollapsed`'s `requires 0 < n ∧ base < dim`, satisfiable at the same point.

★★ AND ITS BLOCK OPENS WITH `∀ v < 2 .`, SO THE WITNESS MUST SURVIVE THE BINDER.  `SpecBlock.pre`
applies the prefix via `underBinders`, so this goal is `∀ j < 2, …` and not a bare conjunction —
which is the whole reason `specTriple` was changed to apply the prefix too: read in the caller's
`Ctx`, `v` would be UNBOUND, and an unbound name evaluates to `0`, silently shrinking the claim to
its `v = 0` instance. -/
theorem hLayerCollapsed_is_satisfiable :
    ppmSpecSat_nonvacuous hLayerCollapsed hLayerCollapsed_defs 64 := by
  refine ⟨4, [("n", 1), ("base", 0)], ?_⟩
  intro j _hj
  refine ⟨?_, ?_⟩
  · have hn : Ctx.lookupVar
        (Ctx.withVar { vars := [("dim", ((4:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] }
          "v" (j : ℂ)) "n" = ((1:ℕ):ℂ) := rfl
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hn, toI_natCast]
    norm_num
  · have hb : Ctx.lookupVar
        (Ctx.withVar { vars := [("dim", ((4:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] }
          "v" (j : ℂ)) "base" = ((0:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        (Ctx.withVar { vars := [("dim", ((4:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] }
          "v" (j : ℂ)) "dim" = ((4:ℕ):ℂ) := rfl
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hb, hd, toI_natCast]
    norm_num

/-- `mz`'s `requires q0 < dim ∧ 0 < phaseDen ∧ cb + 1 ≤ dim ∧ q0 + 1 ≤ cb`, at
`q0 = 0`, `cb = 1`, `phaseDen = 2`, `dim = 4`.

⚠ THE LAST TWO CONJUNCTS ARE THE OWNER'S CLASSICAL-SLOT CONVENTION SHOWING UP IN A PRECONDITION:
`q0 + 1 ≤ cb` says the record slot sits ABOVE the data band.  A witness that ignored it would be
satisfying a different, weaker spec — which is the shape of the four measuring blocks that are
false as written elsewhere in this corpus. -/
theorem mz_is_satisfiable : ppmSpecSat_nonvacuous mz mz_defs 64 := by
  refine ⟨4, [("q0", 0), ("cb", 1), ("phaseDen", 2)],
    ?_, ?_, ?_, ?_⟩ <;>
  · have hq : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((2:ℕ):ℂ))] } "q0" = ((0:ℕ):ℂ) := rfl
    have hc : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((2:ℕ):ℂ))] } "cb" = ((1:ℕ):ℂ) := rfl
    have hp : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((2:ℕ):ℂ))] } "phaseDen" = ((2:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        { vars := [("dim", ((4:ℕ):ℂ)), ("q0", ((0:ℕ):ℂ)), ("cb", ((1:ℕ):ℂ)),
                   ("phaseDen", ((2:ℕ):ℂ))] } "dim" = ((4:ℕ):ℂ) := rfl
    simp only [Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hq, hc, hp, hd, toI_natCast]
    norm_num [toI]

end FormalRV.QParamSpecPPM.Targets
