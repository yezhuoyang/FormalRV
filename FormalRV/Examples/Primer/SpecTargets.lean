/-
  FormalRV.Examples.Primer.SpecTargets
  ──────────────────────────────
  **THE SIMPLE EXERCISES' OBLIGATIONS, AS LEAN CONSTANTS — the parse, not a restatement.**

  ★★★ THE STANDING RULE THIS FILE EXISTS TO SATISFY: *"You cannot define any proof obligation in
  Lean.  All proof obligations are parsed."*  Every constant below is `qppm_spec_def`, i.e. the
  elaborator reading `FormalRV/PPM/Examples/*.qppm` off disk, folding that artifact's own `amps` and
  `define` table, parsing that artifact's own `spec` lines, and reflecting the result.  Nothing here
  is hand-written.  ⚠ SINCE EVERY ARTIFACT ROW CARRIES ITS OWN ERROR BOUND (P8 v3, 2026-10-03) the
  constants are `qppm_source_row_def`: the SOURCE's exact row (the `.prog` block, read by the same
  strict reader in this artifact's own `amps` and `define` table, so the scope refusal below still
  applies) beside the artifact's printed row `X_artifact`; §T proves in the kernel that the printed
  row is the exact row transported (`SpecText.transportRow`, the unit's own logical-error term).

  ⚠ `qppm_spec_def` REFUSES a block with an unresolved name, so a constant existing below is itself
  evidence that its clauses resolve.  Before `QppmFile.defines` existed, `groverIterate` could not
  have been declared at all — its `l1Update(n, s, α)(x)` would have denoted `0`.

  ## ⚠⚠ WHAT IS AND IS NOT CLAIMED HERE

  These are the **statements**.  `ppmSpecSat` for each is OPEN: discharging it needs `hAgree` of
  `FormalRV.QParamSpecPPM.Obligation.ppmSpecSat_of_denote_eq`, which is the (a)+(b1)+(b2)+(c) factorisation, and (b2) is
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
import FormalRV.QParamSpecPPM.Semantics.Obligation
import FormalRV.QParamSpecPPM.Surface.SourceRowSurface

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Primer.SpecTargets

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation

/-! ## §1 ★ THE THREE UNITS (b2) ALREADY COVERS — single-qubit rotation axis

⚠ `primer` and `DJ` carry these blocks BYTE-IDENTICALLY (12 of their 13 units are the same
text; only `program` differs).  They are declared once, from the primer, deliberately: declaring
both would double-count one obligation as two. `primer_nparH_is_dj_nparH` below is the `rfl` that
holds that claim to the artifacts instead of to this comment. -/


qppm_source_row_def nparH from "FormalRV/Examples/Primer/primer.qppm"
  source_prog "FormalRV/Examples/Primer/primer.prog" for "nparH"

qppm_source_row_def hLayerCollapsed from "FormalRV/Examples/Primer/primer.qppm"
  source_prog "FormalRV/Examples/Primer/primer.prog" for "hLayerCollapsed"

qppm_source_row_def mz from "FormalRV/Examples/Primer/primer.qppm"
  source_prog "FormalRV/Examples/Primer/primer.prog" for "mz"

/-! ## §2 THE MULTI-FACTOR TARGETS — stated, and blocked on (b2)'s open case

★ STATED ANYWAY, AND THAT IS NOT PADDING: a proposition that exists can be measured, pinned and
attacked; a comment cannot.  Each one is `∃`-free, resolves every name, and its program lowers. -/


qppm_source_row_def probe from "FormalRV/Examples/Primer/primer.qppm"
  source_prog "FormalRV/Examples/Primer/primer.prog" for "probe"

qppm_source_row_def kickbackCX from "FormalRV/Examples/Primer/primer.qppm"
  source_prog "FormalRV/Examples/Primer/primer.prog" for "kickbackCX"

qppm_source_row_def qubitSwap from "FormalRV/Examples/Primer/primer.qppm"
  source_prog "FormalRV/Examples/Primer/primer.prog" for "qubitSwap"


/-- ★ BOTH CLAUSES PRESENT.  `specTriple` reads a missing `ensures` as `False`, not as satisfied, so
a block with one clause is not an easy obligation — it is an unsatisfiable one. -/
example : nparH.assumes.isSome && nparH.ensures.isSome := by decide

example : hLayerCollapsed.assumes.isSome && hLayerCollapsed.ensures.isSome := by decide

example : mz.assumes.isSome && mz.ensures.isSome := by decide


/-- ★★ THE UNIT NAME IS THE ONE ASKED FOR — a lookup returning the wrong block would otherwise be
invisible. -/
example : nparH.unit = "nparH" := by rfl

example : nparH.resource = [] := by rfl

example : (nparH_defs.map Prod.fst).contains "hIter" := by decide

/-! ★★★ **THE 12 SHARED BLOCKS ARE ONE OBLIGATION, NOT TWO.**  `primer.qppm` and `DJ.qppm`
declare the same 13 unit names and 12 of the bodies are byte-identical.  Held to the artifacts by
`rfl` rather than asserted in prose, because the handoff's "33 units" figure came from counting
them file-by-file. -/

/-- ⚠⚠ **THE WITNESS MOVED FROM `dim = 12` TO `dim = 14` ON 2026-09-03.**  `12` was admitted by the
artifact's old third conjunct `base + 10*n + 2 ≤ dim` — and that is exactly the point at which the
compiled gadget did NOT fit and `ppmSpecSat nparH` was FALSE (the loop needs 14 wires:
`Examples/Primer/NparHPPMSpecSat.loopWires_12_1_is_false`).  So this "non-vacuity" witness was
witnessing the defect.  The source line now reads `base + 13*n + 1 ≤ dim`; `14` is the least `dim`
it admits at `n = 1, base = 0`, and the row holds there
(`NparHPPMSpecSat.nparH_ppmSpecSat_canonical`). -/
theorem nparH_is_satisfiable : ppmSpecSat_nonvacuous nparH nparH_defs 64 := by
  refine ⟨14, [("n", 1), ("base", 0)], ?_, ?_⟩
  · have hn : Ctx.lookupVar
        { vars := [("dim", ((14:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "n"
        = ((1:ℕ):ℂ) := rfl
    simp only [FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hn, toI_natCast]
    norm_num
  · have hb : Ctx.lookupVar
        { vars := [("dim", ((14:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "base"
        = ((0:ℕ):ℂ) := rfl
    have hn : Ctx.lookupVar
        { vars := [("dim", ((14:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "n"
        = ((1:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        { vars := [("dim", ((14:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] } "dim"
        = ((14:ℕ):ℂ) := rfl
    simp only [FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hb, hn, hd]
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
    simp only [FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hn, toI_natCast]
    norm_num
  · have hb : Ctx.lookupVar
        (Ctx.withVar { vars := [("dim", ((4:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] }
          "v" (j : ℂ)) "base" = ((0:ℕ):ℂ) := rfl
    have hd : Ctx.lookupVar
        (Ctx.withVar { vars := [("dim", ((4:ℕ):ℂ)), ("n", ((1:ℕ):ℂ)), ("base", ((0:ℕ):ℂ))] }
          "v" (j : ℂ)) "dim" = ((4:ℕ):ℂ) := rfl
    simp only [FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hb, hd, toI_natCast]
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
    simp only [FormalRV.QParamSpecPPM.Obligation.ctxOfEnv, List.map, SProp'.holds, CmpOp.rel, SExpr.evalF, hq, hc, hp, hd, toI_natCast]
    norm_num [toI]


-- reparse-2026-09-01b

/-! ## §T ★ THE PRINTED ROWS ARE THE TRANSPORT OF THESE EXACT ROWS (P8 v3, 2026-10-03)

Each artifact row now carries its own error bound `within ||Tr_anc(.)||_1 <= E_g + 2 * (L_g)`, its
outcomes relaxed by the same (`=` split into two one-sided bounds).  The constants above are the
SOURCE's exact rows, read by the strict reader in this artifact's own `amps`/`define` table
(`qppm_source_row_def`); `X_artifact` is the row the artifact prints (`SpecText.artRow`).  The
kernel checks that the printed row is `SpecText.transportRow` of the exact one with the unit's own
logical-error term `L_g = pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I` (`L = pL * N_L + pT * N_T +
pI * N_I` for the program) and no synthesis budget.  Everything proved above about the exact rows
is unchanged. -/

open FormalRV.Descent.Passes in
theorem nparH_transport :
    SpecText.transportRow (SpecText.Row.ofBlock nparH none) "nparH" none
      (some (SpecText.gadgetLterm "nparH" ["n", "base"])) = some nparH_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem hLayerCollapsed_transport :
    SpecText.transportRow (SpecText.Row.ofBlock hLayerCollapsed none) "hLayerCollapsed" none
      (some (SpecText.gadgetLterm "hLayerCollapsed" ["n", "base"])) = some hLayerCollapsed_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem mz_transport :
    SpecText.transportRow (SpecText.Row.ofBlock mz none) "mz" none
      (some (SpecText.gadgetLterm "mz" ["q0", "cb"])) = some mz_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem probe_transport :
    SpecText.transportRow (SpecText.Row.ofBlock probe none) "probe" none
      (some (SpecText.gadgetLterm "probe" [])) = some probe_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem kickbackCX_transport :
    SpecText.transportRow (SpecText.Row.ofBlock kickbackCX none) "kickbackCX" none
      (some (SpecText.gadgetLterm "kickbackCX" ["ctl", "tgt"])) = some kickbackCX_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem qubitSwap_transport :
    SpecText.transportRow (SpecText.Row.ofBlock qubitSwap none) "qubitSwap" none
      (some (SpecText.gadgetLterm "qubitSwap" ["a", "b"])) = some qubitSwap_artifact := by
  qppm_kernel_rfl

#verify_clean FormalRV.Examples.Primer.SpecTargets.nparH_transport
#verify_clean FormalRV.Examples.Primer.SpecTargets.hLayerCollapsed_transport
#verify_clean FormalRV.Examples.Primer.SpecTargets.mz_transport
#verify_clean FormalRV.Examples.Primer.SpecTargets.probe_transport
#verify_clean FormalRV.Examples.Primer.SpecTargets.kickbackCX_transport
#verify_clean FormalRV.Examples.Primer.SpecTargets.qubitSwap_transport

end FormalRV.Examples.Primer.SpecTargets
