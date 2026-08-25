/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceGrayWalk — ★★★★★★
  **`ulGrayWalk` — THE Σ-LEAF SELF-RECURSION, PRICED.  TWELVE ROWS SIT BEHIND THIS ONE.**

  ★ `phPhaseWalkSkeleton` (`CorpusArithResourcePhaseup`) showed the fuel-indexed rule works when the
  recursion bottoms out in `skip`.  **That is the easy case and it is the only one.**  `ulGrayWalk`
  bottoms out in a TABLE READ — a bitmask loop over `T[tOff + vPrefix]` — so its leaf depends on the
  SITE, and `unarylookup.prog` declares the total as
  `Σ k < 2^d . popc(W, T[tOff + vPrefix + k·2^i])` in exactly those characters.

  ## ★★ WHAT MAKES THIS THE KEYSTONE

  Measured, not assumed: `ulGrayRead` wraps `ulGrayWalk`; `Windowed`'s three Gray rows reach
  `ulGrayRead`; `phOneHotRead` IS a call to `ulGrayWalk` and `phPhaseupSkeleton` wraps it; and
  `msuMeasBitUncompute → phPhaseupSkeleton` puts all three `MeasuredSqrtUnlookup` rows behind it
  too.  ⚠ I had recorded the `msu*` rows as constant-leaf and reachable without this — **that was
  wrong**, and reading the call chain is what corrected it.

  ## ⚠⚠ THE THREE THINGS THAT ARE DIFFERENT FROM THE `skip`-LEAF CASE

  1. **THE TWO CHILDREN ARE AT DIFFERENT SITES.**  `unarylookup.prog:146,148` pass `vPrefix` and
     `vPrefix + 2^i` — this is a GRAY WALK, and the whole point is that the two subtrees read
     different halves of the table.  (`phPhaseWalkSkeleton` passed the same site twice, which is
     why `kidL = kidR` there.)
  2. **THE LEAF IS ITSELF A LOOP.**  `h0` is not `rfl`: it is `cost_unrollAsc_sum` +
     `Finset.sum_range_reflect` + `Grover.sum_bitmask`, i.e. the whole `ulWordCnots` column again,
     at the leaf of a recursion.
  3. **`hS` IS WHERE THE `Σ` LIVES.**  `CostSelfRec` §2c deliberately keeps `Finset` reasoning out
     of the rule, so the lane owns the index split: a subtree's `2^(d+1)` leaves are its children's
     `2^d` each, enumerated EVEN/ODD in the low bit (`k = 2m` under `kidL`, `k = 2m+1` under
     `kidR`), which is `CostSelfRec.sum_range_two_mul_split` plus `2m·2^i = m·2^(i+1)`.

  ⚠ THE FUEL DECOMPOSITION IS THE SAME TRAP AS BEFORE, one notch bigger: `h0` needs the `else`
  branch AND its loop AND the loop's cell, so `f = g + 5`; `hs` needs both children peelable by
  `elab_call_idM`, so `f = g + 9`.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS.  `ops`/`qubits` dispatch to `True`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.CostSelfRec
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceGrayWalk

open FormalRV.QParamSpec.CorpusArithResourceUnaryLookup (ulG ulD)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter
  (v_mi_gen ul_popc_lookup ul_bit_lookup list_range_map_sum)
open FormalRV.QParamSpec.CostSelfRec
  (scale cost_selfrec_binary_leafsum_fueled sum_range_two_mul_split)
open FormalRV.QParamSpec.Grover (popcN sum_bitmask cost_seq cost_add_eq cost_unrollAsc_sum)

/-! ## §1 THE FAMILY — depth, FUEL, and a THREE-part site

★ `σ = Nat × Nat × Nat` is `(i, parent, vPrefix)`.  `W`, `posBase`, `posStride`, `tOff` are fixed
across the whole recursion, so they are parameters of the lane rather than of the site. -/

variable (WD PB PS TO : Nat) (TVa : Nat → Nat) (aenv : ArrEnv) (env : VarEnv)

abbrev gwC (d f : Nat) (x : Nat × Nat × Nat) : Circ :=
  elabAt ulG aenv f env
    (Circ.call "ulGrayWalk"
      [GExpr.lit d, GExpr.lit x.1, GExpr.lit x.2.1, GExpr.lit x.2.2,
       GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM)

/-- the LEFT child keeps the prefix; the RIGHT child adds `2^i`.  ⚠ THIS is the Gray walk. -/
abbrev gwKidL (_d : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.1 + 1, 2 * x.1 + 2, x.2.2)

abbrev gwKidR (_d : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.1 + 1, 2 * x.1 + 2, x.2.2 + 2 ^ x.1)

/-- the per-node price: two `CCX` and three Clifford. -/
abbrev gwP : Cost := { t := 14, toff := 2, cliff := 3, rot := 0, meas := 0 }

/-- ★ the LEAF TOTAL under a site — the `.prog`'s own `Σ k < 2^d . popc(W, T[tOff+vPrefix+k·2^i])`.
    ⚠ `toffoli`/`t` are ZERO at every leaf: the bottom of a Gray walk is CX-only. -/
abbrev gwS (d : Nat) (x : Nat × Nat × Nat) : Cost :=
  { t := 0, toff := 0,
    cliff := ∑ k ∈ Finset.range (2^d), popcN (TVa (TO + x.2.2 + k * 2 ^ x.1)) WD,
    rot := 0, meas := 0 }

abbrev gwThr (d : Nat) : Nat := 8 * d + 5

/-! ## §2 ★★★★★ `hS` — THE INDEX SPLIT, AND IT IS THE ONLY `Finset` REASONING HERE -/

theorem gw_hS : ∀ d x, gwS WD TO TVa (d+1) x
    = gwS WD TO TVa d (gwKidL d x) + gwS WD TO TVa d (gwKidR d x) := by
  intro d x
  obtain ⟨i, pa, v⟩ := x
  have hpow : (2:Nat)^(d+1) = 2 * 2^d := by rw [pow_succ]; omega
  have hsplit := sum_range_two_mul_split (2^d)
    (fun k => popcN (TVa (TO + v + k * 2^i)) WD)
  have hL : ∀ m : Nat, TO + v + (2*m) * 2^i = TO + v + m * 2^(i+1) := by
    intro m; rw [pow_succ]; ring
  have hR : ∀ m : Nat, TO + v + (2*m+1) * 2^i = TO + (v + 2^i) + m * 2^(i+1) := by
    intro m; rw [pow_succ]; ring
  simp only [gwS, gwKidL, gwKidR, cost_add_eq, Cost.mk.injEq]
  -- ⚠ the four zero keys collapse to `True`, which `rfl` does not inhabit.
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  rw [hpow, hsplit]
  congr 1
  · exact Finset.sum_congr rfl (fun m _ => by rw [hL m])
  · exact Finset.sum_congr rfl (fun m _ => by rw [hR m])

/-! ## §3 ⚠⚠⚠ WHAT THIS FILE DOES **NOT** YET PROVE — NAMED AS STATEMENTS, NOT AS PROSE

★ §2 is the piece that was genuinely missing and it is DONE: `gw_hS` discharges
`CostSelfRec.cost_selfrec_binary_leafsum_fueled`'s `hS` for a Gray walk, which is the only
`Finset` obligation the rule leaves to a lane.  What remains are the TWO CIRCUIT obligations, and
both are shapes this tree already proves elsewhere — neither is a missing rule.

**OWED 1 — `gw_h0`, the leaf.**

    ∀ f x, gwThr 0 ≤ f → (gwC … 0 f x).costN? 0 env aenv = some (gwS … 0 x)

`unarylookup.prog:150-153` is the `else` arm: a bitmask loop over `T[tOff + vPrefix]` with a
REVERSED index.  That is `ulWordCnots`'s column verbatim
(`CorpusArithResourceUnaryLookupIter` §4) — `cost_unrollAsc_sum`, `Finset.sum_range_reflect`,
`Grover.sum_bitmask` — evaluated at the leaf instead of at a gadget boundary.  ⚠ The mask is an
ARRAY READ, so it must stay a `GExpr` and its value arrives as a hypothesis quantified over the
`VarEnv`; `GExpr.idx` is not defeq to `GExpr.lit`.
⚠ FUEL: `f = g + 5` (call, `ite`, `forRange`, then the cell's own `ite`).

**OWED 2 — `gw_hs`, one unfolding.**

    ∀ d f x a b, gwThr (d+1) ≤ f → … → (gwC … (d+1) f x).costN? 0 env aenv = some (gwP + (a + b))

The node is the SAME seven-statement right-nested chain as `phPhaseWalkSkeleton`'s
(`CorpusArithResourcePhaseup` §3.2), with two differences: the two children carry EIGHT arguments
instead of three, and `kidR`'s fourth argument is `vPrefix + 2^i` rather than `vPrefix`.
⚠ FUEL: `f = g + 9`, not `g + 8` — at `g + 8` the second child lands at `g`, where `elabAt` is
stuck and the substituted `d + 1 − 1` can no longer be normalised to `d`.  That trap is written
out in full at `CorpusArithResourcePhaseup`'s §3.2 and it cost a build to find.

★ WITH THOSE TWO, `ulGrayWalk` CLOSES AND SO DO ELEVEN MORE: `ulGrayRead` wraps it,
`Windowed`'s three Gray rows reach `ulGrayRead`, `phOneHotRead` IS a call to it,
`phPhaseupSkeleton` wraps that, and all three `MeasuredSqrtUnlookup` rows sit behind
`phPhaseupSkeleton`.  `bqTree`/`bqTreeRev` and their three wrappers take the same rule at their
own node shape.

⚠ DO NOT re-derive §2.  The index split is the part that is not obvious — a subtree's `2^(d+1)`
leaves are its children's `2^d` each ENUMERATED EVEN/ODD IN THE LOW BIT, because the walk adds
`2^i` at level `i`.  Getting that backwards type-checks and is wrong. -/

end FormalRV.QParamSpec.CorpusArithResourceGrayWalk
