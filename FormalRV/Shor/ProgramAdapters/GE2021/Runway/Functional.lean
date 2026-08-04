/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
  ─────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **FUNCTIONAL** identification of GE2021's carry-runway adder with the
  repo's `RunwayLayout.runwayAddKAt` — as a `Gate` term (`gRunwayAdd_toGate`, and the
  side-condition-free fold form) and as an ACTION (`gRunwayAdd_represents`).  Nothing else.

  ## What this module DELIBERATELY does not import

  * `GE2021/Runway/Cost.lean` — the value column must not be able to lean on a resource count.
  * `GE2021/Runway/Layout.lean` — nor on a footprint claim.
  * `FormalRV.Contract.Instances.CircIR` — `Represents` is `CircGateBridge` vocabulary, not
    obligation vocabulary; no `Contract` obligation is stated here.

  Moved verbatim from `GE2021RunwayCertificate` §2–§3.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Anchor
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.RunwayWindowed.RunwayLayout
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.CircGateBridge
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
  (segStride segBase segReg_segAdd_exact_base)
open FormalRV.Shor.RunwayWindowed.RunwayLayout (segAddAt runwayAddKAt)

set_option autoImplicit false
set_option maxRecDepth 40000

/-- **★★ THE CARRY-RUNWAY ADDER IS THE REPO'S `runwayAddKAt`, AT EVERY PARAMETER.**

As a `Gate` TERM, association included, under the single hypothesis `0 < pieceLen`, and at the
re-parameterisation `gSep_KSegment := pieceLen - 1` (see the header: the repo's own docstring names
the wrong one).  This is the equation the `#guard` weld at `GE2021Paper.lean:503-510` asserts with
the untrusted evaluator through the `partial def flatC`; here it is kernel-checked, quantified over
all four parameters, and it mentions no `partial def`. -/
theorem gRunwayAdd_toGate (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) :
    Circ.toGate (rwEnvOf bits gSep pieceLen q) rwAdder
      = runwayAddKAt (pieceLen - 1) q (pieceCount bits gSep) := by
  have hw : (pieceLen - 1) + 1 = pieceLen := by omega
  have hstride : segStride (pieceLen - 1) = 2 * pieceLen + 1 := by unfold segStride; omega
  rw [rwAdder_eq]
  have h := toGate_forRange_fixed (rwEnvOf bits gSep pieceLen q) "p" (.lit 0) rwHiE
    (cAdderB (.var "pieceLen") rwBaseE)
    (runwayAddKAt (pieceLen - 1) q)
    (fun p => cuccaro_n_bit_adder_full pieceLen (q + p * (2 * pieceLen + 1)))
    rfl
    (by
      intro n
      show Gate.seq _ (segAddAt (pieceLen - 1) q n) = _
      unfold segAddAt segBase
      rw [hstride, hw])
    (by
      intro k
      rw [adder_toGateB _ _ _ noVar_k_rwBaseE]
      norm_num [rwBaseE, GExpr.eval, rwEnvOf]
      rfl)
  simpa [rwHiE_eval] using h

/-- **The side-condition-FREE form.**  The same lowering as an explicit LEFT fold of the repo's
Cuccaro adders — no `0 < pieceLen` needed, so this covers the degenerate `pieceLen = 0` corner too
(where the `pieceLen - 1` re-parameterisation genuinely fails: truncated subtraction turns width 0
/ stride 1 into width 1 / stride 3).  Strictly more general than `gRunwayAdd_toGate`, and strictly
less useful — the folded right-hand side is not a repo object and carries no value theory. -/
theorem gRunwayAdd_toGate_fold (bits gSep pieceLen q : Nat) :
    Circ.toGate (rwEnvOf bits gSep pieceLen q) rwAdder
      = (List.range (pieceCount bits gSep)).foldl
          (fun acc p => Gate.seq acc (cuccaro_n_bit_adder_full pieceLen (q + p * (2*pieceLen+1))))
          Gate.I := by
  rw [rwAdder_eq]
  have h := toGate_forRange_fixed (rwEnvOf bits gSep pieceLen q) "p" (.lit 0) rwHiE
    (cAdderB (.var "pieceLen") rwBaseE)
    (fun n => (List.range n).foldl
      (fun acc p => Gate.seq acc (cuccaro_n_bit_adder_full pieceLen (q + p * (2*pieceLen+1))))
      Gate.I)
    (fun p => cuccaro_n_bit_adder_full pieceLen (q + p * (2 * pieceLen + 1)))
    rfl
    (by intro n; simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil])
    (by
      intro k
      rw [adder_toGateB _ _ _ noVar_k_rwBaseE]
      norm_num [rwBaseE, GExpr.eval, rwEnvOf]
      rfl)
  simpa [rwHiE_eval] using h

/-- **★ THE ACTION AGREEMENT, AT ALL PARAMETERS.**  The program's carry-runway adder acts exactly
as the repo's base-shifted k-segment oblivious-carry-runway adder, on every basis state.

The three side conditions of `CircGateBridge.applyNat_eq_of_toGate_eq` are `rfl` and parameter-
independent, because the parameters occur only inside index expressions. -/
theorem gRunwayAdd_represents (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) :
    Represents (rwEnvOf bits gSep pieceLen q) rwAdder
      (runwayAddKAt (pieceLen - 1) q (pieceCount bits gSep)) :=
  applyNat_eq_of_toGate_eq rwAdder_basisDefined rwAdder_classicalFree rwAdder_ctrlFree
    (gRunwayAdd_toGate bits gSep pieceLen q hL)

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_toGate_fold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_represents
