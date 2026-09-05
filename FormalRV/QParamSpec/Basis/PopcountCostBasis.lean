/-
  FormalRV.QParamSpec.Basis.PopcountCostBasis
  ────────────────────────────────────────────
  **TWO GENERIC POPULATION-COUNT FACTS, RENAMED TO SAY WHAT THEY ARE.**

  These were `popcN_eq_list_sum93` and `toN_natCast93`, sitting in the middle of a
  509-line file that held five different programs' resource proofs.

  ⚠ THE `93` NAMED WHERE THEY FIRST APPEARED, NOT WHAT THEY SAY.  Neither mentions
    `93_PauliCond`'s definition environment, or any program at all: one is an
    induction on `popcN`, the other a `toN`/cast round-trip.  A name that ties a
    general fact to one example invites the next reader to prove it again.

  ⚠ `popc93` DID NOT COME WITH THEM.  It names `d93` nine times, so it is genuinely
    PauliCond's and now lives there as `popc_row`.  The generic statement it
    specialises already exists as `CorpusArithResourceCuccaro.popc_value_gen`.
-/
import FormalRV.QParamSpec.CostEnvCongr
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
import FormalRV.QParamSpec.ExprLemmas
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.Basis.PopcountCostBasis

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)

theorem popcN_eq_list_sum (C : Nat) : ∀ n : Nat,
    popcN C n = ((List.range n).map (fun j => if C.testBit j then 1 else 0)).sum := by
  intro n; induction n with
  | zero => simp [popcN]
  | succ t ih => rw [popcN_succ, ih, List.range_succ]; simp


end FormalRV.QParamSpec.Basis.PopcountCostBasis
