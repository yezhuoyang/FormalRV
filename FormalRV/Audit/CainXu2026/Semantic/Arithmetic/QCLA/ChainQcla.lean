import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaLocality
-- `cxInitGReq` lives here, and `QclaCarry` does NOT reach it: the two leaf lanes are siblings.
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCcx

/-!
# Plan of the chained `qclaComputeInv` row

This module records how `qclaComputeInv` is to be proved from its three callees' parsed rows
(`qclaCarryInv`, `qclaInitP`, `qclaInitG`) with `CellStep.seq` and `CellStep.ofRow`, so that a wrong callee
`ensures` breaks the caller's proof. It proves only the bit lemma `testBit_clear_low_zero`; the pinned
writers, cells, links and the row itself (§0-§3, §5-§7) are not proved in this module, and the section notes
describe each step.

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

/-! ## §0  THE TWO LEAF BLOCKS' WRITERS, PINNED TO THE PARSE

`QclaCarry` §1/§29 already NAMES `qcPre`/`qcPost`/`cmpPre`/`cmpPost`.  `qclaInitP` and `qclaInitG`
were proved by `specTriple_of_basis_relabel`, which never names its writers — so the chain, which
must read them AS CELLS, names them here.  Each pin is `rfl` against the parsed block: a change to
the `.prog` text breaks the pin, not the proof below it. -/

/-! ## §1  THE BAND WIRES, ONCE

Every band in this file is one of five, and each reads through `wires_strided_q` / `wires_range_q`
with the same three context lookups.  `Band.wires` computes the strided cell count as
`(hi − lo + st − 1)/st`; `stride_cells` is what turns that into `n`, and it needs `0 < st`. -/

/-! ## §2  THE CALLER'S CELLS

One list, four bands, three of them fixed and the fourth (`qz`) carried as a BIT FAMILY — the three
stages differ only in `pv` and `zb`, so every membership/consistency fact is proved once. -/

/-! ## §3  DECODERS — the parsed writers, as `ciCells`

THE FUEL IS DIFFERENT IN EVERY ROW, and that is fine: each decoder runs at ITS OWN row's fuel and
produces the SAME fuel-free cell list.  What must NOT differ is the list. -/

/-! ### §3b  `qclaCarryInv`'s own two writers, as cells (three bands: `qb`, `qz`, `qx`) -/

/-! ### §3c  `qclaInitP`'s two writers (two bands) and `qclaInitG`'s (three) -/

/-! ## §4  BIT ARITHMETIC — the three facts that join the rows

Each is one line, and each is the reason a stage's `ensures` is the next stage's `assumes`.
(2) and (3) are also where the OFF-BY-ONE lives: `qclaInitP` starts at index 1 and `qclaInitG`
writes `q[qz+1, …)`, so wire `qb` and wire `qz` are NOT touched and must already hold the right
bit.  Both do, and for the same reason — `u − u%2` and `2·g` are EVEN. -/

theorem testBit_clear_low_zero (u : Nat) : Nat.testBit (u - u % 2) 0 = false := by
  rw [Nat.testBit_zero]
  simp only [decide_eq_false_iff_not]
  omega

/-! ## §5  THE WIRE SETS OF THE THREE CALLEES' `assumes`

`CellStep.ofRow` fixes the window to "the wires of `Lpre`".  These three lemmas are what turn that
back into a band predicate — the form `gIn` proves locality at. -/

/-! ### §5b  the three callees' cell lists are in range and consistent -/

/-! ## §6  THE THREE LINKS — one per callee row

Each is `CellStep.ofRow` at that callee's `assumes`-cells, and each has the SAME five obligations:
the pre-list sits inside the caller's (`hpre`), the callee's own post is what its row says
(`hMc`, from `specTriple_meets`), and the caller's post splits by whether a wire is in the callee's
window (`hM` / `hpostF`).  The `exfalso` branches are not padding: they are exactly the
disjointness the artifact's `requires` states, and dropping any one of them makes the link false. -/

/-! ### §6b  the index shift `qa + st·i = (qa+st) + st·(i−1)`

`qclaInitP` is called at base `qa+st` and width `n−1`, so its index `k` is the caller's `k+1`.
Every appearance of that is one of these two lines; `omega` cannot do it (`st·i` is a product of
two variables) and `ring` needs the successor form. -/

/-! ## §7  THE ROW — `qclaComputeInv` FROM ITS THREE CALLEES

`specTriple_of_cellStep` takes the parsed `assumes` to the parsed `ensures`; the three links do the
work; `CellStep.seq` twice is the whole composition.  `gateCom dim (Gate.seq g h)` IS
`Com.useq (gateCom dim g) (gateCom dim h)` — definitionally — so the `show` below is free and no
lowering lemma is needed to split the circuit. -/

end FormalRV.Audit.CainXu2026.SemanticProof
