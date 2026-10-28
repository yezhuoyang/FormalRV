import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaLocality
-- `cxInitGReq` lives here, and `QclaCarry` does NOT reach it: the two leaf lanes are siblings.
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCcx

/-!
# Plan of the chained `qclaComputeInv` row

This module records how `qclaComputeInv` is to be proved from its three callees' parsed rows
(`qclaCarryInv`, `qclaInitP`, `qclaInitG`) with `CellStep.seq` and `CellStep.ofRow`, so that a wrong callee
`ensures` breaks the caller's proof. It proves only the bit lemma `testBit_clear_low_zero`; the pinned
writers, cells, links and the row itself are not proved in this module.

## The shape

With `p := cmpP n u v = xorN(n, u − u%2, v)` and `g := cmpG u v = u &&& v`, the caller's `assumes` and
`ensures` sit at the two ends of

  A=u  P=p  Z=carryWord(n,u,v)  X=0
    qclaCarryInv(n,lg,qb,st,qz,qx)    →  A=u  P=p  Z=2·g  X=0
    qclaInitP(n−1, qa+st, qb+st, st)  →  A=u  P=v  Z=2·g  X=0
    qclaInitG(n, qa, qb, st, qz)      →  A=u  P=v  Z=0    X=0

and three arithmetic facts join the rows: (1) `cWordPG(n, p, g) = carryWord(n, u, v)`, which makes the
caller's `assumes` an instance of `qclaCarryInv`'s; (2) bit `k` of `xorN(n−1, u/2, p/2)` is `v_{k+1}`, so
the `qclaInitP` stage cancels `u` out of the `qb` band (wire `qb` itself is not a target and holds
`p₀ = v₀`, because `u − u%2` is even); (3) `xorN(n, andN(n,u,v), andN(n,u,v)) = 0`, so the `qclaInitG` stage
clears the `qz` band (wire `qz+0` is outside that band and holds `0`, because `2·g` is even).

## Locality and loop shapes

`qclaCarryInv`'s row never mentions the `qa` band, so that band must ride across it; this is the locality of
the carry tree (`QclaLocality`). `qclaInitP` and `qclaInitG` state their circuits as `Com` folds while
`qclaComputeInv_lower` produces a `Gate` tree; `gateCom_cxLevel_eq_foldl` and `gateCom_ccxLevel_eq_foldl`
(`GateLocality`) identify the two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Arithmetic
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ## §4  BIT ARITHMETIC — the three facts that join the rows

Each is one line, and each is the reason a stage's `ensures` is the next stage's `assumes`.
(2) and (3) are also where the OFF-BY-ONE lives: `qclaInitP` starts at index 1 and `qclaInitG`
writes `q[qz+1, …)`, so wire `qb` and wire `qz` are NOT touched and must already hold the right
bit.  Both do, and for the same reason — `u − u%2` and `2·g` are EVEN. -/

theorem testBit_clear_low_zero (u : Nat) : Nat.testBit (u - u % 2) 0 = false := by
  rw [Nat.testBit_zero]
  simp only [decide_eq_false_iff_not]
  omega

end FormalRV.Audit.CainXu2026.SemanticProof
