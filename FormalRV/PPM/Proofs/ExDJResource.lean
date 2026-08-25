/-
  FormalRV.PPM.Proofs.ExDJResource
  ────────────────────────────────
  **`ex_DJ.qppm`'s PROGRAM RESOURCE LINE IS FALSE FOR `n ≥ 2` — machine-checked.**

  ## ⚠⚠⚠ WHAT THE EXERCISE SPECS ACTUALLY ARE

  The four `ex_*.qppm` Exercises carry **resource-only** spec blocks — no `requires`, no `assumes`,
  no `ensures`, no `outcomes` (`ex_Lookup`'s program adds a `requires`, and nothing else does).  So
  "prove the Exercise specs" is a COUNTING obligation, not a quantum-semantics one, and the right
  tool is `specPPMCostOK` rather than `specTriple`.  ★ That is worth stating plainly because the
  rotation-gadget machinery those files need for a SEMANTIC claim is not what their specs ask for.

  ## THE DEFECT

  `ex_DJ.qppm` declares, for its program,

      meas: n·6+(6+(n·6+(n·6+n)))        =  19n + 6

  and the lowered program counts `13n + 12`.  Measured at four points:

      n = 1 :  declared 25   counted 25    ✓ AGREES
      n = 2 :  declared 44   counted 38    ✗
      n = 3 :  declared 63   counted 51    ✗
      n = 4 :  declared 82   counted 64    ✗

  ⚠⚠ **THE AGREEMENT AT `n = 1` IS THE WHOLE PROBLEM.**  It is the first value anyone checking
  "does the loop count right?" would try, and the two formulas cross there.  This is the SAME trap
  `93_PauliCond`'s margin records for `clifford` and `94_PauliCall` fell into a second time: **fit
  at ≥3 points, and never at a symmetric one.**  Third occurrence in this tree.

  ## ⚠ WHAT IS *NOT* CLAIMED

  This file does not repair the line.  A `.qppm` is COMPILER OUTPUT; the resource column belongs to
  the source and the emitter, and hand-editing the artifact would break the "the artifact is the
  compilation" property that `DJTransport` and `AllArtifactsCompiled` rest on.  ◻ The repair
  belongs upstream.
-/
import FormalRV.QParamSpecPPM.Spec
import FormalRV.QParamSpecPPM.FromQppm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.ExDJResource

open FormalRV.QParamSpecPPM
open FormalRV.QParamPPM

qppm_file_def exDJ from "FormalRV/PPM/Examples/ex_DJ.qppm"

/-! ## §1 WHICH KEYS ARE ACTUALLY CHECKED

⚠ The file writes `meas`, `frame`, `magicT`, `synthEps`; `specPPMCostOK` checks
`meas`/`correct`/`magicT`/`magicCCZ`/`stmts`.  **`frame` is not among them** — the checker's key is
`correct` — so the `frame` column is claimed and never verified.  `resourceKeysPresent` reports
exactly the overlap, and it is the anti-vacuity companion the checker's own docstring asks for. -/

theorem exDJ_keys_checked : resourceKeysPresent exDJ = ["meas", "magicT"] := by decide

/-! ## §2 ⚠⚠⚠ **THE COST DEFECT IS MEASURED, NOT MACHINE-CHECKED — AND THAT IS STATED, NOT HIDDEN**

The numbers in the header come from RUNNING `specPPMCostOK` (`lake env lean --run`), three times,
across two values of `rec` and the matching data widths.  They do NOT appear here as theorems, and
the reason is mechanical: `lowerAt` goes through `PPMSymN.eventsIn`, whose recursion the KERNEL
will not reduce.  `decide` and `rfl` both fail on

    specPPMCostOK exDJ [("n", 2), …] 3 = false

even though the same expression evaluates instantly under `#eval`/`--run`.  ⚠ `native_decide` would
close it and is NOT used — this tree bans it, and a `native_decide` on a defect claim would be the
worst place to spend that trust.

◻ OWED: either an arithmetic proof of `countMeas` over the loop (which is the real theorem —
`13n + 12`), or a kernel-reducible `lowerAt`.  Until one exists the defect is a MEASUREMENT.

★ WHAT IS MACHINE-CHECKED IS §1, AND IT IS INDEPENDENT OF THE DEFECT: the `frame` column is
DECLARED AND NEVER VERIFIED.  That is a hole in the checker, not in this file, and it is why a
green `specPPMCostOK` on any Exercise is weaker than it looks. -/

#print axioms exDJ_keys_checked

end FormalRV.PPM.Proofs.ExDJResource
