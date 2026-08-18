/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Cost
  ───────────────────────────────────────────────
  THE **COST** RELATION for GE2021's carry-runway adder: the exact parametric Toffoli / Clifford
  count.  Nothing else.

  ## Which obligation this discharges

  NONE — and that is the design.  `REFACTOR_PLAN_SPEC_DRIVEN.md` Part B2: "cost stays a separate
  cost-model-parameterized relation — never a contract field".  This module therefore imports NO
  `FormalRV.Contract` module at all, which makes that principle checkable by `grep` instead of by
  reading prose.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Contract.*` — see above.  A resource count is not an obligation.
  * `GE2021/Runway/Anchor.lean`, `Functional.lean`, `Layout.lean` — no `toGate`, no `Represents`,
    no `confinedTo`; a gate count does not depend on what the gates do or where they sit.
  * `FormalRV.Shor.ProgramAdapters.Equiv` / `CircGateBridge` / `AdderContract`.

  Verified in isolation: `Runway/Base.lean` + `CircCostLoops.lean` + `ProofGate` compiles all six.

  Moved verbatim from `GE2021RunwayCertificate` §5 (its generic loop algebra moved to
  `ProgramAdapters/CircCostLoops.lean`, which has no GE2021 content).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircCostLoops

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## THE RESOURCE COLUMN — the exact count, at all parameters

Measured first (8/8 tuples): `toff = 2·pieceLen·pieceCount`, `cliff = 4·pieceLen·pieceCount`.
Proved here by three applications of one loop rule for costs, so the count does not go through
`decide` and therefore does not stop scaling at the toy parameters. -/

/-- One MAJ (or one UMA) step: two CX and one Toffoli. -/
def cMajCost : Cost := { t := 7, toff := 1, cliff := 2 }

theorem cMajBodyB_cost (env : VarEnv) (aenv : ArrEnv) (qE : GExpr) :
    (cMajBodyB qE).costN? 0 env aenv = some cMajCost := rfl

theorem cUmaBodyB_cost (env : VarEnv) (aenv : ArrEnv) (qE : GExpr) :
    (cUmaBodyB qE).costN? 0 env aenv = some cMajCost := rfl

/-- The cost of one carry-runway piece. -/
def rwPieceCost (pieceLen : Nat) : Cost :=
  costScale pieceLen cMajCost + costScale pieceLen cMajCost

theorem cAdderB_cost (env : VarEnv) (aenv : ArrEnv) (nE qE : GExpr) :
    (cAdderB nE qE).costN? 0 env aenv = some (rwPieceCost (nE.eval env aenv)) :=
  cost_seq env aenv _ _ _ _
    (cost_forRangeH_const env aenv "k" (.lit 0) nE (cMajBodyB qE) cMajCost (fun _ => rfl))
    (cost_forRangeDown_const env aenv "k" nE (cUmaBodyB qE) cMajCost (fun _ => rfl))

/-! ## §2. THE RELOCATED LEAF — same count, on a branching body

⚠ The three lemmas above are still TRUE and are still used by `cuccaroAdder` (live via
`gLaAt` / `babbushLookupAdd`), but after the contiguous repair they no longer feed the runway.
The runway's leaf is `cRelocAdderB`, whose MAJ/UMA bodies are `Circ.ite`s.

★ WHY THE COUNT IS UNCHANGED, and it is a fact rather than a coincidence: BOTH branches of each
`.ite` are `CX ; CX ; CCX`, and `Circ.costN?` on `.ite` (`GateLang.lean:1114`) picks a branch — so
the per-trip cost is `cMajCost` in EVERY environment.  The trip counts also match: the interleaved
pair was `forRangeH n` + `forRangeDown n`, the relocated pair is `forRange n` + `forRange n`, both
`2n`.  Hence `rwPieceCost` survives verbatim and so do `gRunwayAdd_toff` / `gRunwayAdd_cliff`,
statements AND proofs. -/

theorem cRelocMajBodyB_cost (env : VarEnv) (aenv : ArrEnv) (nE accE addE : GExpr) :
    (cRelocMajBodyB nE accE addE).costN? 0 env aenv = some cMajCost := by
  show (if (GPred.nonzero (.var "k")).eval env aenv then _ else _) = _
  cases (GPred.nonzero (GExpr.var "k")).eval env aenv <;> rfl

theorem cRelocUmaBodyB_cost (env : VarEnv) (aenv : ArrEnv) (nE accE addE : GExpr) :
    (cRelocUmaBodyB nE accE addE).costN? 0 env aenv = some cMajCost := by
  show (if (GPred.nonzero (.sub (.sub nE (.lit 1)) (.var "k"))).eval env aenv then _ else _) = _
  cases (GPred.nonzero (GExpr.sub (GExpr.sub nE (.lit 1)) (.var "k"))).eval env aenv <;> rfl

theorem cRelocAdderB_cost (env : VarEnv) (aenv : ArrEnv) (nE accE addE : GExpr) :
    (cRelocAdderB nE accE addE).costN? 0 env aenv = some (rwPieceCost (nE.eval env aenv)) :=
  cost_seq env aenv _ _ _ _
    (cost_forRange_const env aenv "k" (.lit 0) nE (cRelocMajBodyB nE accE addE) cMajCost
      (fun k => cRelocMajBodyB_cost _ aenv nE accE addE))
    (cost_forRange_const env aenv "k" (.lit 0) nE (cRelocUmaBodyB nE accE addE) cMajCost
      (fun k => cRelocUmaBodyB_cost _ aenv nE accE addE))

/-- **★ THE EXACT COST, AT EVERY PARAMETER.**  Statement UNCHANGED by the contiguous repair —
only the leaf the proof descends into moved. -/
theorem gRunwayAdd_cost (bits gSep pieceLen q : Nat) (aenv : ArrEnv) :
    rwAdder.cost? (rwEnvOf bits gSep pieceLen q) aenv
      = some (costScale (pieceCount bits gSep) (rwPieceCost pieceLen)) := by
  show rwAdder.costN? 0 _ _ = _
  rw [rwAdder_eq]
  have hb : ∀ k, (cRelocAdderB (.var "pieceLen") rwAccBaseE rwAddBaseE).costN? 0
      (("p", (GExpr.lit 0).eval (rwEnvOf bits gSep pieceLen q) aenv + k)
        :: rwEnvOf bits gSep pieceLen q) aenv = some (rwPieceCost pieceLen) := by
    intro k
    rw [cRelocAdderB_cost]
    rfl
  rw [cost_forRange_const _ aenv "p" (.lit 0) rwHiE _ (rwPieceCost pieceLen) hb]
  rfl

/-- **The Toffoli count is `2·pieceLen·pieceCount`** — parametric, no `decide`.  With `pieceLen`
and `pieceCount` both positive this is positive, so the circuit is not silently empty. -/
theorem gRunwayAdd_toff (bits gSep pieceLen q : Nat) (aenv : ArrEnv) :
    (Circ.cost (rwEnvOf bits gSep pieceLen q) aenv rwAdder).toff
      = 2 * pieceLen * pieceCount bits gSep := by
  show ((rwAdder.cost? (rwEnvOf bits gSep pieceLen q) aenv).getD {}).toff = _
  rw [gRunwayAdd_cost]
  show (costScale (pieceCount bits gSep) (rwPieceCost pieceLen)).toff = _
  simp only [costScale, rwPieceCost, Cost_add_def, cMajCost]
  ring

/-- The same for the Clifford count: `4·pieceLen·pieceCount`. -/
theorem gRunwayAdd_cliff (bits gSep pieceLen q : Nat) (aenv : ArrEnv) :
    (Circ.cost (rwEnvOf bits gSep pieceLen q) aenv rwAdder).cliff
      = 4 * pieceLen * pieceCount bits gSep := by
  show ((rwAdder.cost? (rwEnvOf bits gSep pieceLen q) aenv).getD {}).cliff = _
  rw [gRunwayAdd_cost]
  show (costScale (pieceCount bits gSep) (rwPieceCost pieceLen)).cliff = _
  simp only [costScale, rwPieceCost, Cost_add_def, cMajCost]
  ring

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cMajBodyB_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cUmaBodyB_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cAdderB_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cRelocMajBodyB_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cRelocUmaBodyB_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cRelocAdderB_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_cliff
