/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Anchor
  ──────────────────────────────────────────────────
  SHARED SUPPORT: the ANTI-LOOKALIKE LINK for the carry-runway leaf, and its lowering to the
  repo's verified `cuccaro_n_bit_adder_full`.

  ## Which obligation this discharges

  NONE.  It binds `Runway/Base.lean`'s `cAdderB` to the SHIPPED library gadget
  (`gidneyGadgets "cuccaroAdder"`, by `rfl`) and lowers it through `Circ.toGate`.  Only the
  FUNCTIONAL column consumes it; the LAYOUT and COST columns deliberately do not.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Contract.*` — a term-level lowering is not an obligation.
  * `GE2021/Runway/Layout.lean` and `GE2021/Runway/Cost.lean` — neither needs this file, and this
    file must not become a hub they route through.

  Moved verbatim from `GE2021RunwayCertificate` §1 (`cAdderB_lit`, `cAdderB_expands`,
  `adder_toGateB`) and §2 (`noVar_k_rwBaseE`, which needs `Equiv.noVar` and so cannot sit in
  `Runway/Base.lean`).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets arrs)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.CircGateBridge

set_option autoImplicit false
set_option maxRecDepth 40000

/-- At literal arguments `cAdderB` IS `Equiv.cAdder` — substitution is syntactic. -/
theorem cAdderB_lit (n q : Nat) : cAdderB (.lit n) (.lit q) = cAdder n q := rfl

/-- **THE ANTI-LOOKALIKE LINK.**  The library's own `"cuccaroAdder"` gadget, expanded, IS
`cAdderB` at literal arguments.  Editing the gadget breaks this by `rfl` failure, which is the
binding check: everything below is about the program, not about a copy of it. -/
theorem cAdderB_expands (n q : Nat) :
    Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit n, .lit q])
      = cAdderB (.lit n) (.lit q) := rfl

/-- **THE BASE-SYMBOLIC LOWERING.**  `cAdderB` lowers to the repo's verified
`cuccaro_n_bit_adder_full` at the EVALUATED width and base, in any environment.

The one side condition is honest and syntactic: the base expression must not mention the adder's
OWN inner binder `"k"` (otherwise the base would move from iteration to iteration and the term
would not be an adder at all).  It is discharged by `Equiv.eval_cons_of_noVar`.

No side condition is needed on `nE`: `Circ.toGate` evaluates a loop BOUND in the OUTER
environment, so the width never sees the inner binder. -/
theorem adder_toGateB (env : VarEnv) (nE qE : GExpr) (hq : noVar "k" qE = true) :
    Circ.toGate env (cAdderB nE qE)
      = cuccaro_n_bit_adder_full (nE.eval env) (qE.eval env) := by
  rw [cAdderB, toGate_seq]
  have hH : Circ.toGate env (.forRangeH "k" (.lit 0) nE (cMajBodyB qE))
      = cuccaro_maj_chain (nE.eval env) (qE.eval env) := by
    have h := toGate_forRangeH_fixed env "k" (.lit 0) nE (cMajBodyB qE)
      cuccaro_maj_chain (fun s => cuccaro_MAJ s (s + 1) (s + 2)) (qE.eval env)
      (fun _ => rfl) (fun _ _ => rfl)
      (by
        intro k
        have hv : qE.eval (("k", k) :: env) = qE.eval env := eval_cons_of_noVar hq k env
        simp [cMajBodyB, Circ.toGate, GExpr.eval, hv, cuccaro_MAJ, Nat.mul_comm])
    simpa using h
  have hD : Circ.toGate env (.forRangeDown "k" nE (cUmaBodyB qE))
      = cuccaro_uma_chain_reverse (nE.eval env) (qE.eval env) := by
    rw [toGate_forRangeDown_hi]
    exact toGate_forRangeDown env "k" (cUmaBodyB qE) cuccaro_uma_chain_reverse
      (fun s => cuccaro_UMA s (s + 1) (s + 2)) (qE.eval env)
      (fun _ => rfl) (fun _ _ => rfl)
      (by
        intro k
        have hv : qE.eval (("k", k) :: env) = qE.eval env := eval_cons_of_noVar hq k env
        simp [cUmaBodyB, Circ.toGate, GExpr.eval, hv, cuccaro_UMA, Nat.mul_comm])
      (nE.eval env)
  rw [hH, hD]
  rfl

/-- The inner binder `"k"` does not occur in the piece base — the side condition of
`adder_toGateB`, checked syntactically. -/
theorem noVar_k_rwBaseE : noVar "k" rwBaseE = true := rfl

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cAdderB_lit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cAdderB_expands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.adder_toGateB
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.noVar_k_rwBaseE
