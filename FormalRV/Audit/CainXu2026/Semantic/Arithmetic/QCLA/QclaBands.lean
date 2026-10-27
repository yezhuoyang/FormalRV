import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Adders.Cuccaro

/-!
# Cain–Xu band loops: parsed `qclaNotB`, `qclaInitP`, `qclaSumOut` and `qclaSumIn`

This module binds the parsed band-loop blocks of `CainXu2026.prog` as `cxNotBReq`, `cxInitPReq`,
`cxSumOutReq` and `cxSumInReq`, and proves the lookup pin `cx_bit_lookup` for the `bit` define. The rows
themselves are not proved in this module; its section notes describe them: §4 the first loop row `qclaNotB`
(a `for` at a symbolic trip count whose `m` trips flip the low `m` bits, read through `xorN`), and §5 the
two-band loop lemma serving `qclaInitP`, `qclaSumOut` and `qclaSumIn`, with the CCX two-control fold for
`qclaInitG`.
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

/-! ## §4 THE FIRST **LOOP** ROW — `qclaNotB`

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

/-! ### §4a TWO BAND FACTS §9e did not have — both about the STRIDED band, both one `funext` -/

-- `writeBits_stride_congr` MOVED TO `BasisRail` §9e (2026-08-26): both papers'
--   `mulInPlaceConst` reaches it through the shared `Corpus.ConstPrepBasis`, and a
--   band-write congruence is a RAIL fact, not a Cain-Xu one.  Every use below now
--   resolves to Rail's, through this file's `open ... BasisRail`.

-- `stride_cells` MOVED TO `BasisRail` §9e (2026-08-25): `Gidney2025.prog`'s
--   `mzDescending` needs the same cell count, and a second copy would be a second rail.
--   Every use below now resolves to Rail's, through this file's `open … BasisRail`.

/-! ### §4b THE CIRCUIT — a `for` at a SYMBOLIC trip count

FUEL `F+3`: `.call` (1) + `elab_forRange` (1) + the leaf (1).  The `for` itself does NOT unroll
at a numeral — `elab_forRange` is a `rfl` producing `unrollAsc`, and §10's `toBaseCom_unrollAsc`
lowers that fold whole.  Nothing here is instantiated at a concrete `n`. -/

/-! ### §4c THE LOOP'S BASIS FOLD — `m` trips flip the low `m` bits

Stated at a GENERAL `m ≤ n`, exactly as `FormalRV.Examples.MeasAdder.vCas_fold_eq` is: the induction cannot
run at `m = n` alone, and `m ≤ n` is load-bearing — trip `k` writes wire `qb + st*k`, which is a
cell of the band only while `k < n`.  Past that the cell would write OUTSIDE the band and the two
sides would differ on a wire the band pins to `false`. -/
-- `nat_xor_eq` / `nat_land_eq` MOVED TO `BasisRail` §9e (2026-08-26), for the same
--   reason: they are `Nat`-vs-notation spelling bridges, used by every band row in
--   the tree.  The docstring above still explains WHY they exist.

/-! ### §4d READING `xorN` — Rail §8a′, INSTANTIATED, NOT COPIED

`xorN_value_gen` is stated over an ARBITRARY `DefEnv` precisely so a second `.prog` over the
same `define` is nearly free.  These two `rfl` pins are the whole cost of using it here, and they
also PROVE the claim that would otherwise be a comment: **Cain–Xu's `xorN`/`bit` lines are the
same terms `Shor.prog` and `Grover.prog` declare.**  If either ever drifts, this breaks. -/

theorem cx_bit_lookup : cxDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-! ### §4e THE ROW -/

/-! ### §4f THE WELD -/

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
/-! ### §5a′ THE **CCX** TWO-CONTROL BAND FOLD — `qclaInitG`

    gadget qclaInitG[…](n, qa, qb, st, qz):  for 0 ≤ k < n: CCX(qa + st*k, qb + st*k, qz + k + 1)

Same shape, six band parameters: two CONTROL bands and one TARGET band, each with its own base
and stride.  `qclaInitG`'s controls are both strided and its target contiguous at `qz+1`.

THREE disjointness hypotheses, not two, and the third is easy to miss: the first control is read
THROUGH both later writes, so it must be off the TARGET band **and** off the second control's band.
The block ships exactly these three as `requires`.

THE ACCUMULATED VALUE IS `tv ^^^ ((pv &&& qv) % 2^m)` — the target xored with the low `m` bits of
the controls' AND, which is precisely what `andN` denotes (Rail §8a″).

NOTE ON HOME: this and `cxBand_fold_eq` are `DefEnv`-free facts about `writeBits`, so they could
live on the rail — they are here because Cain–Xu is the only lane with band-CCX rows today.  **If a
second `.prog` grows one, move them to `Corpus/Rail.lean` rather than copying**; that is the rule
§8a′ states for the `xorN` chain and the reason `andN_value_gen` went to the rail and not here. -/
/-! ### §5a `qclaInitP` — THE FIRST **TENSOR** LOOP ROW

    gadget qclaInitP[q: max(qa + st*n, qb + st*n)](n, qa, qb, st):
      for 0 ≤ k < n:
        CX(qa + st*k, qb + st*k)

    spec qclaInitP:
      ∀ u < 2^n . ∀ v < 2^n .
        requires  0 < n ∧ 0 < st
                  ∧ (∀ i < n . ∀ j < n . qa + st*i ≠ qb + st*j)
                  ∧ qa + st*n ≤ dim ∧ qb + st*n ≤ dim
        assumes   {{ |u⟩_q[qa, qa + st*n : st) ⊗ |v⟩_q[qb, qb + st*n : st) }}
        ensures   {{ |u⟩_q[qa, qa + st*n : st) ⊗ |xorN(n, u, v)⟩_q[qb, qb + st*n : st) }}

Two binders, two strided bands, a PRESERVED band and a WRITTEN one.  The preserved band is the
part `qclaNotB` did not exercise, and it is discharged entirely by the disjointness `requires`. -/

/-! ### §5b `qclaSumOut` and `qclaSumIn` — THE SAME FOLD, WITH THE STRIDES SWAPPED

    gadget qclaSumOut[…](n, qb, st, qz):  for 0 ≤ k < n: CX(qb + st*k, qz + k)
    gadget qclaSumIn […](n, qb, st, qz):  for 0 ≤ k < n: CX(qz + k,    qb + st*k)

NOT A COPY OF §5a — the SAME `cxBand_fold_eq`, instantiated at `(ss, ts) = (st, 1)` and at
`(1, st)`.  That is what the four-parameter statement was for.

THE SECOND BAND IS A `range`, NOT A `strided`: the `.prog` writes `q[qz, qz + n)`.  Rail §9e's
`strideWires` covers both — the contiguous band is the `st = 1` case (`strideWires_zero_one`) —
so the two shapes meet in ONE notion and no second rail is needed.  Its wires come from
`wires_range_q`, not `wires_strided_q`.

NEITHER ROW NEEDS `Bool.xor_comm`, and `qclaInitP` DID.  The `.prog` writes the operands of
`xorN` in the order the circuit xors them here (`xorN(n, z, v)` with `v` the source), and in the
opposite order there.  That asymmetry is real and is in the artifact, not in the proof. -/

/-! ### §5c THE WELDS AND THE WITNESSES -/

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
