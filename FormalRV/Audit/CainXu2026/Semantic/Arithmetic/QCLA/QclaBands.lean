import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Adders.Cuccaro

/-!
# Cain–Xu band loops: parsed `qclaNotB`, `qclaInitP`, `qclaSumOut` and `qclaSumIn`

This module binds the parsed band-loop blocks of `CainXu2026.prog` as `cxNotBReq`, `cxInitPReq`,
`cxSumOutReq` and `cxSumInReq`, and proves the lookup pin `cx_bit_lookup` for the `bit` define. The rows
themselves are not proved in this module; its section notes describe them: §4 the first loop row `qclaNotB`
(a `for` at a symbolic trip count whose `m` trips flip the low `m` bits, read through `xorN`), and §5 the
two-band loop lemma serving `qclaInitP`, `qclaSumOut` and `qclaSumIn`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxNotBReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaNotB"
qparmspec_def cxInitPReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInitP"
qparmspec_def cxSumOutReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaSumOut"
qparmspec_def cxSumInReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaSumIn"

/-! ## §4 The first loop row — `qclaNotB`

    gadget qclaNotB[q: qb + st*n](n, qb, st):
      for 0 ≤ k < n:
        X(qb + st*k)

    spec qclaNotB:
      ∀ v < 2^n .
        requires  0 < n  ∧  0 < st  ∧  qb + st*n ≤ dim
        assumes   {{ |v⟩_q[qb, qb + st*n : st) }}
        ensures   {{ |xorN(n, v, 2^n - 1)⟩_q[qb, qb + st*n : st) }}

THIS IS THE ROW THAT UNLOCKS THE OTHERS.  `qclaInitP` / `qclaSumOut` / `qclaSumIn` /
`qclaInitG` are the SAME three parts with a different cell: a `for` at
a SYMBOLIC trip count (Rail §10), a STRIDED band (Rail §9e), and an `xorN` `ensures` (Rail §8a′).

THE STRIDED BAND IS WHY §9d's `specTriple_of_range_row` DOES NOT APPLY — that driver is scoped
to `q[0, E)`, a CONTIGUOUS band at base ZERO.  Every QCLA band is `q[qb, qb + st*n : st)`.  So
these rows go through §4's `specTriple_of_basis_relabel` directly, with §9e reading the band. -/

/-! ### §4a Two facts about the strided band -/

-- Both are in `BasisRail` §9e, shared with the other papers' band rows: the band-write
--   congruence `writeBits_stride_congr` and the strided cell count `stride_cells`.

/-! ### §4c THE LOOP'S BASIS FOLD — `m` trips flip the low `m` bits

Stated at a GENERAL `m ≤ n`, exactly as `FormalRV.Examples.MeasAdder.vCas_fold_eq` is: the induction cannot
run at `m = n` alone, and `m ≤ n` is load-bearing — trip `k` writes wire `qb + st*k`, which is a
cell of the band only while `k < n`.  Past that the cell would write OUTSIDE the band and the two
sides would differ on a wire the band pins to `false`. -/
-- `nat_xor_eq` / `nat_land_eq`, the `Nat`-vs-notation spelling bridges used by every band row,
--   are in `BasisRail` §9e.

/-! ### §4d Reading `xorN` — Rail §8a′, instantiated, not copied

`xorN_value_gen` is stated over an ARBITRARY `DefEnv` precisely so a second `.prog` over the
same `define` is nearly free.  These two `rfl` pins are the whole cost of using it here, and they
also PROVE the claim that would otherwise be a comment: **Cain–Xu's `xorN`/`bit` lines are the
same terms `Shor.prog` and `Grover.prog` declare.**  If either ever drifts, this breaks. -/

theorem cx_bit_lookup : cxDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-! ## §5 THE **TWO-BAND** LOOP — one lemma for `qclaInitP`, `qclaSumOut` and `qclaSumIn`

WRITTEN ONCE, ON PURPOSE.  All three blocks are `for 0 ≤ k < n: CX(<src cell k>, <tgt cell k>)`
over two strided bands; they differ only in which band carries which stride:

    qclaInitP   CX(qa + st*k, qb + st*k)     src stride st, tgt stride st
    qclaSumOut  CX(qb + st*k, qz + k)        src stride st, tgt stride 1
    qclaSumIn   CX(qz + k,    qb + st*k)     src stride 1,  tgt stride st

THE DISJOINTNESS `requires` IS LOAD-BEARING, NOT HYGIENE.  It is what keeps the SOURCE band
readable after the target band has been written over it — without it the `k`-th trip could read a
wire the `(k-1)`-th trip had already flipped, and the `ensures` would be false, not merely
unprovable.  Each of the three blocks ships it as `∀ i < n . ∀ j < n . <src i> ≠ <tgt j>`.

THE ACCUMULATED VALUE IS `tv ^^^ (su % 2^m)` — the target xored with the source's LOW `m` BITS.
`% 2^m` is what makes the induction step local: one more trip adds exactly bit `m`. -/

end FormalRV.Audit.CainXu2026.SemanticProof
