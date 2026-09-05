/-
  FormalRV.Audit.CainXu2026.Semantic.ChainRunway —
  ★★★★★★★ **CX-4: `qclaRunwayAddC` FROM THE CHAINED `qclaPieceAddC` ROW.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  `qclaRunwayAddC_correct` (`QclaRunway` §…) proves the block by the WHOLE-LOOP shortcut: every
  trip other than `p` runs on an all-zero block, where the adder is the identity
  (`inPlaceGate_id_on_zero`), so `ascGate_only_trip` collapses the loop to its `p`-th trip and the
  answer is read off the circuit.  `#deps_of` on it reports

      ✗ avoids cxPieceAddCReq   ✗ avoids cxInPlaceReq   ✗ avoids qclaPieceAddC_correct

  — the legacy row rests on NO callee spec block at all.  Rewrite `qclaPieceAddC`'s `ensures` in
  the artifact and it still goes through.

  This file proves the SAME `(block, circuit)` obligation from the `qclaPieceAddC` ROW — and from
  CX-3's CHAINED twin `qclaPieceAddC_correct_via_chain`, never the legacy `qclaPieceAddC_correct`.
  The body is a loop over pieces —

      gadget qclaRunwayAddC[…](bits, gSep, pieceLen, lg, runBase, ancBase):
        for 0 ≤ p < (bits + gSep - 1)//gSep:
          qclaPieceAddC(pieceLen, lg,
                        runBase + p*pieceLen,
                        runBase + ((bits + gSep - 1)//gSep)*pieceLen + p*(pieceLen + 1),
                        ancBase + p*(2*pieceLen + 1)) @ id()

  — so the rule is `CellStep.range` over an invariant cell family, with `CellStep.ofRow` at the one
  trip the spec's binder names and `CellStep.ofFrame` at every other trip.

  ── THE RULE, AND WHY IT IS THE ONE IT IS ────────────────────────────────────
  The caller's `assumes` names ONE piece's three bands.  So along the loop:

    * trip `k = p` WRITES those cells          → `CellStep.ofRow`, citing CX-3's chained row;
    * trip `k ≠ p` must be the IDENTITY on them → `CellStep.ofFrame`.

  ⚠ `CellStep.ofCall` / `.ofRow` CANNOT express the off-trips: their `hW` asks the callee's window
  to sit INSIDE the wires of `Lpre`, the exact opposite of what holds here.  `CellStep.ofFrame`
  uses only the FRAME half of `WindowLocal`, so a call that MISSES the cells is the identity on
  them.  `inPlaceGate_local` already IS a `WindowLocal`, so `ofFrame` is applied directly and no
  `gIn` derivation is needed — `ofFrameGate` is NOT what this link wants.

  ── THE ONE GENUINELY NEW FACT ───────────────────────────────────────────────
  §4's `rwc_win_disjoint`: **two pieces' windows do not overlap.**  Sixteen cases (4 bands × 4
  bands), each closed by `omega` after ONE injected nonlinear fact — `block_disjoint` at width
  `L` / `L+1` / `rwW L` for same-region pairs, and the `block_fits` region bounds plus
  `hsplit : cnt * rwW L = cnt * L + cnt * (L+1)` for cross-region pairs.  ★ It is stated on WIRES,
  not on cells: on cells it forces `p.1` projections through `Prod.mk.injEq` and `omega` stops
  seeing the equations.

  ⚠ CX-4 needs NO arithmetic join and NO off-by-one lemma.  `bitWord_cPG_cmp` / `initP_cancels` /
  `initG_clears` / `cmpP_bit_zero` / `testBit_two_mul_zero` are CX-1's joins (the `qz`/`qb`
  off-by-ones of the `qclaInitP` / `qclaInitG` calls inside `qclaComputeInv`); CX-4's only callee
  is `qclaPieceAddC`, whose chained row already carries every adder fact, and its `hpostF` is
  CX-3's coverage contradiction, not a frame argument.

  ── THREE THINGS THAT ARE NOT TRIVIAL ────────────────────────────────────────
  1. ⚠ **THE INVARIANT IS ONE `pcCells` FAMILY** with the accumulator value as an `if`-parameter
     (§3, `rwcLk`).  Two separate cell `def`s — a "before" list and an "after" list — will not
     unify at `CellStep.range`'s implicit middle.  It is a top-level `def`, not a `let`, so that
     `rwcLk_zero` / `_top` / `_stable` are available as `rw` targets: `rwcLk … cnt` does not
     reduce for a variable `cnt`.
  2. ⚠ **THE SHAPE BRIDGE.**  `CellStep.range`'s conclusion circuit is a `Com` FOLD; the caller's
     is the `Gate` TREE `runwayCGate = ascGate (runwayCCell …) (rwCount bits gSep)`.
     `gateCom_ascGate_eq_foldl` is the bridge, after a free `show` (`runwayCGate` is a plain def).
     ⚠ `dim` is on the LHS only — pass it explicitly.
  3. ⚠ **`rwc_wires_add` IS FUEL-PINNED AT `F + 2`** while the other two band lemmas are
     fuel-polymorphic, because the addend band's lower endpoint carries a `pieceCount(bits, gSep)`
     APPLICATION and `cx_pieceCount_value` only fires at `F + 2` with its arguments at `F + 1`.
     That is exactly the caller row's fuel, so nothing has to be reconciled.

  ── STEP 3 OF `CHAIN_METHOD` §2 IS DEGENERATE HERE ───────────────────────────
  There is no `elabAt … toBaseCom` lemma to write and no `elab_*` lemma is used anywhere in the
  link: the CainXu rows are stated on `Gate` trees, not on elaboration results.
  `qclaRunwayAddC_lower` (`QclaRunway` §…) already exists and is what
  `qclaRunwayAddC_spec_is_about_the_parsed_call` consumes; the chain does not need it, because
  `_from_chain` and `_correct_via_chain` are stated on the SAME circuit term as the legacy row, so
  the twin's body is a bare application and not `rw [..._circuit_is_chain]; exact …`.

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainRunway`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.ChainPiece
import FormalRV.Audit.CainXu2026.Semantic.QclaRunway

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame
open FormalRV.Framework.BaseCom

/-! ## §1  THE CALLER'S THREE BANDS, DECODED TO WIRES

Each lemma is the same three moves — `show` the band's PARSED `SExpr` tree, `rw` with
`wires_range_q` under a `valN_*` derivation that TRANSCRIBES that tree, then close the width. -/

/-- the accumulator band `q[runBase + p*pieceLen, runBase + (p+1)*pieceLen)`.  Fuel-polymorphic.
⚠ the upper endpoint is `runBase + (p+1)*pieceLen`, so the width is `Nat.succ_mul` then `omega` —
`omega` ALONE cannot do it (a product of two variables). -/
theorem rwc_wires_acc (F : Nat) (cc : Ctx) (runBase L jp : Nat)
    (hrb : cc.lookupVar "runBase" = ((runBase : ℕ) : ℂ))
    (hL : cc.lookupVar "pieceLen" = ((L : ℕ) : ℂ))
    (hp : cc.lookupVar "p" = ((jp : ℕ) : ℂ)) :
    Band.wires cxDefs F cc rwcAccBand = strideWires (runBase + jp * L) 1 L := by
  show Band.wires cxDefs F cc
    (.range .q ((SExpr.var "runBase").add ((SExpr.var "p").mul (.var "pieceLen")))
      ((SExpr.var "runBase").add (((SExpr.var "p").add (.lit 1)).mul (.var "pieceLen")))) = _
  rw [wires_range_q cxDefs F cc _ _ (runBase + jp * L) (runBase + (jp + 1) * L)
      (valN_add _ _ _ _ _ runBase (jp * L) (valN_var _ _ _ _ _ hrb)
        (valN_mul _ _ _ _ _ jp L (valN_var _ _ _ _ _ hp) (valN_var _ _ _ _ _ hL)))
      (valN_add _ _ _ _ _ runBase ((jp + 1) * L) (valN_var _ _ _ _ _ hrb)
        (valN_mul _ _ _ _ _ (jp + 1) L
          (valN_add _ _ _ _ _ jp 1 (valN_var _ _ _ _ _ hp) (valN_lit _ _ _ _))
          (valN_var _ _ _ _ _ hL)))]
  congr 1
  rw [Nat.succ_mul]
  omega

/-- the addend band `q[runBase + pieceCount(bits,gSep)*pieceLen + p*(pieceLen+1), … + pieceLen)`.
⚠ FUEL-PINNED AT `F + 2` — the lower endpoint carries a `pieceCount` APPLICATION, discharged by
`cx_pieceCount_value`, which fires at `F + 2` with its arguments at `F + 1`. -/
theorem rwc_wires_add (F : Nat) (cc : Ctx) (runBase L jp bits gSep : Nat)
    (hbs : 1 ≤ bits + gSep)
    (hrb : cc.lookupVar "runBase" = ((runBase : ℕ) : ℂ))
    (hL : cc.lookupVar "pieceLen" = ((L : ℕ) : ℂ))
    (hp : cc.lookupVar "p" = ((jp : ℕ) : ℂ))
    (hb : cc.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (hg : cc.lookupVar "gSep" = ((gSep : ℕ) : ℂ)) :
    Band.wires cxDefs (F + 2) cc rwcAddBand
      = strideWires (runBase + rwCount bits gSep * L + jp * (L + 1)) 1 L := by
  have hcv : SExpr.evalF cxDefs (F + 2) cc
      (SExpr.app "pieceCount" [.var "bits", .var "gSep"])
      = ((rwCount bits gSep : Nat) : ℂ) :=
    cx_pieceCount_value F cc _ _ bits gSep (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hg) hbs
  have hbase : SExpr.evalF cxDefs (F + 2) cc rwcAdd
      = ((runBase + rwCount bits gSep * L + jp * (L + 1) : Nat) : ℂ) :=
    valN_add _ _ _ _ _ (runBase + rwCount bits gSep * L) (jp * (L + 1))
      (valN_add _ _ _ _ _ runBase (rwCount bits gSep * L) (valN_var _ _ _ _ _ hrb)
        (valN_mul _ _ _ _ _ (rwCount bits gSep) L hcv (valN_var _ _ _ _ _ hL)))
      (valN_mul _ _ _ _ _ jp (L + 1) (valN_var _ _ _ _ _ hp)
        (valN_add _ _ _ _ _ L 1 (valN_var _ _ _ _ _ hL) (valN_lit _ _ _ _)))
  show Band.wires cxDefs (F + 2) cc (.range .q rwcAdd (rwcAdd.add (.var "pieceLen"))) = _
  rw [wires_range_q cxDefs (F + 2) cc _ _ (runBase + rwCount bits gSep * L + jp * (L + 1))
      (runBase + rwCount bits gSep * L + jp * (L + 1) + L) hbase
      (valN_add _ _ _ _ _ (runBase + rwCount bits gSep * L + jp * (L + 1)) L hbase
        (valN_var _ _ _ _ _ hL))]
  congr 1
  omega

/-- the ancilla band `q[ancBase + p*(2*pieceLen+1), … + 2*pieceLen + 1)`.  Fuel-polymorphic.
⚠ `rwW L` is an `abbrev` for `2*L+1` used as a MULTIPLICAND (`jp * rwW L`), so keep
`hWval : rwW L = 2*L+1 := rfl` in scope wherever `omega` has to mix it with literal widths. -/
theorem rwc_wires_anc (F : Nat) (cc : Ctx) (ancBase L jp : Nat)
    (hab : cc.lookupVar "ancBase" = ((ancBase : ℕ) : ℂ))
    (hL : cc.lookupVar "pieceLen" = ((L : ℕ) : ℂ))
    (hp : cc.lookupVar "p" = ((jp : ℕ) : ℂ)) :
    Band.wires cxDefs F cc rwcAncBand
      = strideWires (ancBase + jp * rwW L) 1 (2 * L + 1) := by
  have hW : SExpr.evalF cxDefs F cc (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))
      = ((rwW L : Nat) : ℂ) :=
    valN_add _ _ _ _ _ (2 * L) 1
      (valN_mul _ _ _ _ _ 2 L (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hL)) (valN_lit _ _ _ _)
  have hbase : SExpr.evalF cxDefs F cc rwAB = ((ancBase + jp * rwW L : Nat) : ℂ) :=
    valN_add _ _ _ _ _ ancBase (jp * rwW L) (valN_var _ _ _ _ _ hab)
      (valN_mul _ _ _ _ _ jp (rwW L) (valN_var _ _ _ _ _ hp) hW)
  show Band.wires cxDefs F cc
    (.range .q rwAB ((rwAB.add ((SExpr.lit 2).mul (.var "pieceLen"))).add (.lit 1))) = _
  rw [wires_range_q cxDefs F cc _ _ (ancBase + jp * rwW L)
      (ancBase + jp * rwW L + 2 * L + 1) hbase
      (valN_add _ _ _ _ _ (ancBase + jp * rwW L + 2 * L) 1
        (valN_add _ _ _ _ _ (ancBase + jp * rwW L) (2 * L) hbase
          (valN_mul _ _ _ _ _ 2 L (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hL)))
        (valN_lit _ _ _ _))]
  congr 1
  omega

/-! ## §2  THE CALLER'S PARSED WRITERS *ARE* CX-3's CELL LIST

★ Every list in this link is ONE family — `pcCells`, from CX-3 — reused for the caller AND the
callee, because at piece `p` the caller's three bands ARE the callee's three bands.  No new cell
`def` on the callee side, and no `pc_ci_sub`-style bridge is needed: that bridge lives one level
down, inside CX-3. -/

theorem rwcPre_cells (F : Nat) (cc : Ctx) (bits gSep L runBase ancBase jp jx jy : Nat)
    (hbs : 1 ≤ bits + gSep)
    (hb : cc.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (hg : cc.lookupVar "gSep" = ((gSep : ℕ) : ℂ))
    (hL : cc.lookupVar "pieceLen" = ((L : ℕ) : ℂ))
    (hrb : cc.lookupVar "runBase" = ((runBase : ℕ) : ℂ))
    (hab : cc.lookupVar "ancBase" = ((ancBase : ℕ) : ℂ))
    (hp : cc.lookupVar "p" = ((jp : ℕ) : ℂ))
    (hx : cc.lookupVar "x" = ((jx : ℕ) : ℂ))
    (hy : cc.lookupVar "y" = ((jy : ℕ) : ℂ)) :
    writerCells cxDefs (F + 2) cc rwcPre
      = pcCells L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
          (ancBase + jp * rwW L) jx jy := by
  show writerCells cxDefs (F + 2) cc
    (.tensor (.tensor (.ketE (.var "x") rwcAccBand) (.ketE (.var "y") rwcAddBand))
      (.ketConst false rwcAncBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ (runBase + jp * L) 1 L jx
        (rwc_wires_acc _ cc runBase L jp hrb hL hp) (valN_toN (valN_var _ _ _ _ _ hx)),
    cellsEq_ketE_stride cxDefs _ cc _ _ (runBase + rwCount bits gSep * L + jp * (L + 1)) 1 L jy
        (rwc_wires_add F cc runBase L jp bits gSep hbs hrb hL hp hb hg)
        (valN_toN (valN_var _ _ _ _ _ hy)),
    cellsEq_ketConst_stride cxDefs _ cc false _ (ancBase + jp * rwW L) 1 (2 * L + 1)
        (rwc_wires_anc _ cc ancBase L jp hab hL hp)]
  rfl

/-- ⚠ NO `Nat.add_comm` HERE, unlike CX-3: the caller's `x` maps to the callee's `x` (the
accumulator) and the caller's `y` to the callee's `y` (the addend).  There is no role swap at this
level; the swap happens one level down, inside `qclaPieceAddC`'s own call to `qclaInPlace`. -/
theorem rwcPost_cells (F : Nat) (cc : Ctx) (bits gSep L runBase ancBase jp jx jy : Nat)
    (hbs : 1 ≤ bits + gSep)
    (hb : cc.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (hg : cc.lookupVar "gSep" = ((gSep : ℕ) : ℂ))
    (hL : cc.lookupVar "pieceLen" = ((L : ℕ) : ℂ))
    (hrb : cc.lookupVar "runBase" = ((runBase : ℕ) : ℂ))
    (hab : cc.lookupVar "ancBase" = ((ancBase : ℕ) : ℂ))
    (hp : cc.lookupVar "p" = ((jp : ℕ) : ℂ))
    (hx : cc.lookupVar "x" = ((jx : ℕ) : ℂ))
    (hy : cc.lookupVar "y" = ((jy : ℕ) : ℂ)) :
    writerCells cxDefs (F + 2) cc rwcPost
      = pcCells L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
          (ancBase + jp * rwW L) ((jx + jy) % 2 ^ L) jy := by
  have hsum : toN (SExpr.evalF cxDefs (F + 2) cc
      (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "pieceLen"))))
      = (jx + jy) % 2 ^ L :=
    valN_toN (valN_mod _ _ _ _ _ (jx + jy) (2 ^ L)
      (valN_add _ _ _ _ _ jx jy (valN_var _ _ _ _ _ hx) (valN_var _ _ _ _ _ hy))
      (valN_pow _ _ _ _ _ 2 L (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hL))
      (Nat.two_pow_pos L))
  show writerCells cxDefs (F + 2) cc
    (.tensor (.tensor
        (.ketE (SExpr.mod ((SExpr.var "x").add (.var "y"))
          ((SExpr.lit 2).pow (.var "pieceLen"))) rwcAccBand)
        (.ketE (.var "y") rwcAddBand))
      (.ketConst false rwcAncBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ (runBase + jp * L) 1 L _
        (rwc_wires_acc _ cc runBase L jp hrb hL hp) hsum,
    cellsEq_ketE_stride cxDefs _ cc _ _ (runBase + rwCount bits gSep * L + jp * (L + 1)) 1 L jy
        (rwc_wires_add F cc runBase L jp bits gSep hbs hrb hL hp hb hg)
        (valN_toN (valN_var _ _ _ _ _ hy)),
    cellsEq_ketConst_stride cxDefs _ cc false _ (ancBase + jp * rwW L) 1 (2 * L + 1)
        (rwc_wires_anc _ cc ancBase L jp hab hL hp)]
  rfl

/-! ## §3  THE LOOP INVARIANT — one `pcCells` family, the accumulator value as an `if`

★ The WIRES never depend on the trip index `k`: only the accumulator VALUE moves, and it moves
exactly once, at `k = jp + 1`.  So the invariant is one `pcCells` term whose `av` argument is
`if jp < k then (jx + jy) % 2^L else jx`, and the three lemmas below are what the loop's `rw`s
consume.

⚠ This must be a TOP-LEVEL `def`, not a `let` or a lambda: `rwcLk … cnt` does not reduce for a
variable `cnt`, so `rwcLk_top` has to exist as a `rw` target.  And it must be ONE family — two
separate cell `def`s (a "before" list and an "after" list) will not unify at `CellStep.range`'s
implicit middle. -/

def rwcLk (bits gSep L runBase ancBase jp jx jy : Nat) (k : Nat) : List (Nat × Bool) :=
  pcCells L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
    (ancBase + jp * rwW L) (if jp < k then (jx + jy) % 2 ^ L else jx) jy

/-- at `k = 0` the invariant IS the caller's parsed `assumes`. -/
theorem rwcLk_zero (bits gSep L runBase ancBase jp jx jy : Nat) :
    rwcLk bits gSep L runBase ancBase jp jx jy 0
      = pcCells L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
          (ancBase + jp * rwW L) jx jy := by
  rw [rwcLk, if_neg (by omega)]

/-- …and at `k = cnt` it IS the caller's parsed `ensures` — this is the ONLY place the binder
bound `jp < cnt` is consumed. -/
theorem rwcLk_top (bits gSep L runBase ancBase jp jx jy cnt : Nat) (h : jp < cnt) :
    rwcLk bits gSep L runBase ancBase jp jx jy cnt
      = pcCells L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
          (ancBase + jp * rwW L) ((jx + jy) % 2 ^ L) jy := by
  rw [rwcLk, if_pos h]

/-- every trip but `jp` leaves the invariant where it was. -/
theorem rwcLk_stable (bits gSep L runBase ancBase jp jx jy k : Nat) (hk : k ≠ jp) :
    rwcLk bits gSep L runBase ancBase jp jx jy (k + 1)
      = rwcLk bits gSep L runBase ancBase jp jx jy k := by
  rw [rwcLk, rwcLk]
  by_cases h : jp < k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-! ## §4  ★ THE ONE GENUINELY NEW FACT OF CX-4 — TWO PIECES' WINDOWS ARE DISJOINT

This is what makes every off-trip the identity, and it is the whole mathematical content the
legacy row got for free by running on an all-zero block instead.

⚠ STATED ON WIRES (`w : Nat`, two `cmpWin`s), NOT ON CELLS.  Stated as `p ∈ pcCells …` it forces
`p.1` projections through `Prod.mk.injEq` and `omega` stops seeing the equations; on wires it
composes directly with `pc_wire .mp` at the call site.

Sixteen cases — 4 bands of piece `jp` against 4 bands of piece `q` — each closed by `omega` after
ONE injected nonlinear fact:
  * SAME region  → `block_disjoint` at width `L` (acc), `L + 1` (add), or `rwW L` (anc);
  * CROSS region → the `block_fits` bounds `accLow` / `addRange`, which put the accumulators below
    `runBase + cnt*L`, the addends in `[runBase + cnt*L, ancBase)`, and the ancillas at or above
    `ancBase`.  ★ `hsplit` is what makes the second of those hold: `cnt * rwW L` IS
    `cnt*L + cnt*(L+1)`, the two data regions back to back.
⚠ `hsplit` must be proved by `show … ; ring` — `omega` refuses (two variables multiplied) and
`ring` alone will not unfold the `rwW` abbrev inside the goal without the `show`. -/

theorem rwc_win_disjoint (bits gSep L runBase ancBase jp q : Nat)
    (h2L : 2 < L)
    (hreg : runBase + rwCount bits gSep * rwW L ≤ ancBase)
    (hjp : jp < rwCount bits gSep) (hq : q < rwCount bits gSep) (hne : q ≠ jp)
    (w : Nat)
    (hA : cmpWin L (runBase + rwCount bits gSep * L + jp * (L + 1)) (runBase + jp * L) 1
            (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) w)
    (hB : cmpWin L (runBase + rwCount bits gSep * L + q * (L + 1)) (runBase + q * L) 1
            (ancBase + q * rwW L) (ancBase + q * rwW L + L + 1) w) : False := by
  have hWval : rwW L = 2 * L + 1 := rfl
  have hjpq : jp ≠ q := fun h => hne h.symm
  have hsplit : rwCount bits gSep * rwW L
      = rwCount bits gSep * L + rwCount bits gSep * (L + 1) := by
    show rwCount bits gSep * (2 * L + 1) = _
    ring
  have accLow : ∀ r, r < rwCount bits gSep → ∀ a, a < L →
      runBase + r * L + 1 * a < runBase + rwCount bits gSep * L := by
    intro r hr a ha; have := block_fits L r a _ hr ha; omega
  have addRange : ∀ r, r < rwCount bits gSep → ∀ a, a ≤ L →
      runBase + rwCount bits gSep * L ≤ runBase + rwCount bits gSep * L + r * (L + 1) + a
        ∧ runBase + rwCount bits gSep * L + r * (L + 1) + a < ancBase := by
    intro r hr a ha
    have := block_fits (L + 1) r a _ hr (by omega); omega
  rcases hA with ⟨i, hi, e1⟩ | ⟨i, hi, e1⟩ | ⟨j, hj, e1⟩ | ⟨v, hv, e1⟩ <;>
  rcases hB with ⟨i', hi', e2⟩ | ⟨i', hi', e2⟩ | ⟨j', hj', e2⟩ | ⟨v', hv', e2⟩
  · have := block_disjoint (L + 1) jp q (1 * i) (1 * i') (by omega) (by omega) hjpq; omega
  · have h1 := (addRange jp hjp (1 * i) (by omega)).1
    have h2 := accLow q hq i' hi'; omega
  · have h1 := (addRange jp hjp (1 * i) (by omega)).2; omega
  · have h1 := (addRange jp hjp (1 * i) (by omega)).2; omega
  · have h1 := (addRange q hq (1 * i') (by omega)).1
    have h2 := accLow jp hjp i hi; omega
  · have := block_disjoint L jp q (1 * i) (1 * i') (by omega) (by omega) hjpq; omega
  · have h2 := accLow jp hjp i hi; omega
  · have h2 := accLow jp hjp i hi; omega
  · have h1 := (addRange q hq (1 * i') (by omega)).2; omega
  · have h2 := accLow q hq i' hi'; omega
  · have := block_disjoint (rwW L) jp q j j' (by omega) (by omega) hjpq; omega
  · have := block_disjoint (rwW L) jp q j (L + 1 + v') (by omega) (by omega) hjpq; omega
  · have h1 := (addRange q hq (1 * i') (by omega)).2; omega
  · have h2 := accLow q hq i' hi'; omega
  · have := block_disjoint (rwW L) jp q (L + 1 + v) j' (by omega) (by omega) hjpq; omega
  · have := block_disjoint (rwW L) jp q (L + 1 + v) (L + 1 + v') (by omega) (by omega) hjpq
    omega

/-! ## §5  THE LINK — `CellStep.range`, with `ofRow` at trip `p` and `ofFrame` everywhere else

The order is the one `CHAIN_METHOD` §2.4 prescribes:

  a. the width facts `hWval` / `hsplit` that `omega` cannot reach;
  b. the three CX-3 side conditions AT EVERY PIECE (`hP1`/`hP2`/`hP3`) and the per-trip
     well-typedness `hcellwt`;
  c. `specTriple_of_cellStep` against the PARSED block, then `rw [rwc_binders, rw_binders]` so
     `underBinders` reduces and the three binders can be `intro`d;
  d. the binder BOUNDS decoded — ⚠ `hjp`'s bound is `pieceCount(bits, gSep)` and is evaluated at
     the OUTER `c` (it is the FIRST binder), while `hjx`/`hjy` are evaluated in contexts already
     extended, hence the `(by rw [← hn]; rfl)` idiom;
  e. the binder context `cc` and its eight `lookupVar` lemmas;
  f. the `underBinders` defeq trap — `show` the reduced goal, then the two decoders;
  g. the shape bridge `gateCom_ascGate_eq_foldl`, the invariant rewrites, `CellStep.range`;
  h. `by_cases k = jp` — CX-3's row on one side, `rwc_win_disjoint` on the other.

⚠ Trip `k` cites CX-3 at the SAME `F` as the caller's row, so the fuels are literally `F + 2` on
both sides with NO arithmetic.  Do not "fix" that by threading `F ± 1`. -/

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **CX-4, FROM THE CHAIN.**  `qclaRunwayAddC`'s parsed row, proved from CX-3's chained
`qclaPieceAddC` row by `CellStep.range` over the piece loop. -/
theorem qclaRunwayAddC_from_chain (F : Nat) (c : Ctx)
    (dim bits gSep L lg runBase ancBase : Nat)
    (hbits : 0 < bits) (hsep : 0 < gSep) (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hreg : runBase + rwCount bits gSep * rwW L ≤ ancBase)
    (hdim : ancBase + rwCount bits gSep * rwW L ≤ dim)
    (hn : c.lookupVar "pieceLen" = ((L : Nat) : ℂ))
    (hb : c.lookupVar "bits" = ((bits : Nat) : ℂ))
    (hg : c.lookupVar "gSep" = ((gSep : Nat) : ℂ))
    (hrb : c.lookupVar "runBase" = ((runBase : Nat) : ℂ))
    (hab : c.lookupVar "ancBase" = ((ancBase : Nat) : ℂ)) :
    specTriple cxRunwayAddCReq cxDefs (F + 2) c dim
      (gateCom dim (runwayCGate bits gSep L lg runBase ancBase)) := by
  -- (a) the two width facts `omega` cannot reach on its own
  have hWval : rwW L = 2 * L + 1 := rfl
  have hsplit : rwCount bits gSep * rwW L
      = rwCount bits gSep * L + rwCount bits gSep * (L + 1) := by
    show rwCount bits gSep * (2 * L + 1) = _
    ring
  -- (b) the three CX-3 side conditions, AT EVERY PIECE
  have hP1 : ∀ r, r < rwCount bits gSep →
      runBase + r * L + L ≤ runBase + rwCount bits gSep * L + r * (L + 1) := by
    intro r hr; have := block_fits L r (L - 1) _ hr (by omega); omega
  have hP2 : ∀ r, r < rwCount bits gSep →
      runBase + rwCount bits gSep * L + r * (L + 1) + L + 1 ≤ ancBase + r * rwW L := by
    intro r hr; have := block_fits (L + 1) r L _ hr (by omega); omega
  have hP3 : ∀ r, r < rwCount bits gSep →
      ancBase + r * rwW L + 2 * L + 1 ≤ dim := by
    intro r hr; have := block_fits (rwW L) r (rwW L - 1) _ hr (by omega); omega
  -- …and the per-trip well-typedness.  ⚠ FIVE distinctness bullets, no `hax`.
  have hcellwt : ∀ r, r < rwCount bits gSep →
      Gate.WellTyped dim (runwayCCell bits gSep L lg runBase ancBase r) := by
    intro r hr
    have a1 := hP1 r hr
    have a2 := hP2 r hr
    have a3 := hP3 r hr
    exact inPlaceGate_wellTyped dim L lg (runBase + rwCount bits gSep * L + r * (L + 1))
      (runBase + r * L) 1 (ancBase + r * rwW L) (ancBase + r * rwW L + L + 1)
      (by omega) h2L hlo hhi (by omega) (by omega) (by omega) (by omega)
      (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
      (by intro i _ j _; omega) (by intro i _ j _; omega)
  -- (c) the caller's PARSED block, opened
  refine specTriple_of_cellStep (wpre := rwcPre) (wpost := rwcPost)
    rwc_assumes rfl rfl rwc_ensures rfl rfl ?_
  rw [rwc_binders, rw_binders]
  intro jp hjp jx hjx jy hjy
  -- (d) the three binder bounds, decoded
  have hp : jp < rwCount bits gSep := by
    rw [valN_toN (cx_pieceCount_value F c _ _ bits gSep
      (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hg) (by omega))] at hjp
    exact hjp
  have hx2 : jx < 2 ^ L := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 L (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjx
    exact hjx
  have hy2 : jy < 2 ^ L := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 L (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjy
    exact hjy
  -- (e) the binder context
  set cc : Ctx :=
    ((c.withVar "p" ((jp : Nat) : ℂ)).withVar "x" ((jx : Nat) : ℂ)).withVar "y"
      ((jy : Nat) : ℂ) with hcc
  have hbc : cc.lookupVar "bits" = ((bits : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hb
  have hgc : cc.lookupVar "gSep" = ((gSep : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hg
  have hLc : cc.lookupVar "pieceLen" = ((L : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hrbc : cc.lookupVar "runBase" = ((runBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hrb
  have habc : cc.lookupVar "ancBase" = ((ancBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hab
  have hpc : cc.lookupVar "p" = ((jp : Nat) : ℂ) := by
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hxc : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hyc : cc.lookupVar "y" = ((jy : Nat) : ℂ) := by rw [hcc]; rfl
  -- (f) ⚠ the `underBinders` defeq trap: name the reduced goal before rewriting
  show (∀ p ∈ writerCells cxDefs (F + 2) cc rwcPre, p.1 < dim) ∧
    Consistent (writerCells cxDefs (F + 2) cc rwcPre) ∧
    CellStep dim (gateCom dim (runwayCGate bits gSep L lg runBase ancBase))
      (writerCells cxDefs (F + 2) cc rwcPre) (writerCells cxDefs (F + 2) cc rwcPost)
  rw [rwcPre_cells F cc bits gSep L runBase ancBase jp jx jy (by omega) hbc hgc hLc hrbc habc
      hpc hxc hyc,
    rwcPost_cells F cc bits gSep L runBase ancBase jp jx jy (by omega) hbc hgc hLc hrbc habc
      hpc hxc hyc]
  have hh1 := hP1 jp hp
  have hh2 := hP2 jp hp
  have hh3 := hP3 jp hp
  refine ⟨pcCells_dim L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
      (ancBase + jp * rwW L) jx jy dim hh1 hh2 hh3,
    pcCells_consistent L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
      (ancBase + jp * rwW L) jx jy hh1 hh2, ?_⟩
  -- (g) ⚠ THE SHAPE BRIDGE: `CellStep.range`'s circuit is the `Com` FOLD, the caller's is the
  -- `Gate` TREE.  `runwayCGate` is a plain def, so the `show` is free; `dim` is on the LHS of
  -- `gateCom_ascGate_eq_foldl` only, so it must be passed.
  show CellStep dim (gateCom dim (ascGate (runwayCCell bits gSep L lg runBase ancBase)
      (rwCount bits gSep))) _ _
  rw [gateCom_ascGate_eq_foldl dim (runwayCCell bits gSep L lg runBase ancBase)
      (rwCount bits gSep),
    ← rwcLk_zero bits gSep L runBase ancBase jp jx jy,
    ← rwcLk_top bits gSep L runBase ancBase jp jx jy (rwCount bits gSep) hp]
  refine CellStep.range (fun k => gateCom dim (runwayCCell bits gSep L lg runBase ancBase k))
    (rwcLk bits gSep L runBase ancBase jp jx jy) (rwCount bits gSep) (fun k hk => ?_)
  by_cases hkp : k = jp
  · -- ── (h1) THE TRIP THAT WRITES — cite CX-3's CHAINED row, never the legacy one ──
    subst hkp
    rw [show rwcLk bits gSep L runBase ancBase k jx jy k
        = pcCells L (runBase + k * L) (runBase + rwCount bits gSep * L + k * (L + 1))
            (ancBase + k * rwW L) jx jy from by rw [rwcLk, if_neg (by omega)],
      show rwcLk bits gSep L runBase ancBase k jx jy (k + 1)
        = pcCells L (runBase + k * L) (runBase + rwCount bits gSep * L + k * (L + 1))
            (ancBase + k * rwW L) ((jx + jy) % 2 ^ L) jy from by
              rw [rwcLk, if_pos (by omega)]]
    have hpairJ : IsPairChannel dim
        (gateCom dim (runwayCCell bits gSep L lg runBase ancBase k))
        (Gate.applyNat (runwayCCell bits gSep L lg runBase ancBase k)) :=
      IsPairChannel.gateCom dim _ (hcellwt k hk)
    -- ⚠ ONLY FOUR names are added: `lg` is not looked up by the callee's row, and `x`/`y` ride
    -- from `cc`.  ★ NO ROLE SWAP at this level — the caller's `x` IS the callee's `x`.
    set cd : Ctx := ((((cc.withVar "n" ((L : Nat) : ℂ)).withVar "accBase"
      (((runBase + k * L : Nat)) : ℂ)).withVar "addBase"
      (((runBase + rwCount bits gSep * L + k * (L + 1) : Nat)) : ℂ)).withVar "qanc"
      (((ancBase + k * rwW L : Nat)) : ℂ)) with hcd
    have hnd : cd.lookupVar "n" = ((L : Nat) : ℂ) := by
      rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar]
    have haccd : cd.lookupVar "accBase" = (((runBase + k * L : Nat)) : ℂ) := by
      rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar]
    have haddd : cd.lookupVar "addBase"
        = (((runBase + rwCount bits gSep * L + k * (L + 1) : Nat)) : ℂ) := by
      rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar]
    have hqancd : cd.lookupVar "qanc" = (((ancBase + k * rwW L : Nat)) : ℂ) := by
      rw [hcd]; rfl
    -- ★ `qanc + n + 1 = ancBase + k*rwW L + L + 1` is EXACTLY `runwayCCell … k`, definitionally.
    have hrow := qclaPieceAddC_correct_via_chain F cd dim L lg (runBase + k * L)
      (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L)
      h2L hlo hhi hh1 hh2 hh3 hnd haccd haddd hqancd
    have hm := specTriple_meets (wpre := pcCPre) (wpost := pcCPost)
      pcC_assumes rfl rfl pcC_ensures rfl rfl hpairJ hrow
    rw [pcC_binders, pc_binders] at hm
    have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = ((L : Nat) : ℂ) → ∀ z : Nat, z < 2 ^ L →
        z < toN (SExpr.evalF cxDefs (F + 2) c' ((SExpr.lit 2).pow (.var "n"))) := by
      intro c' hc' z hz
      rw [valN_toN (valN_pow _ _ _ _ _ 2 L (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
      exact hz
    have hnX : (cd.withVar "x" ((jx : Nat) : ℂ)).lookupVar "n" = ((L : Nat) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hnd
    -- ⚠ `x` then `y`, IN ORDER — no swap.
    have hm2 := hm jx (hbnd cd hnd jx hx2) jy (hbnd _ hnX jy hy2)
    set ce : Ctx := (cd.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hce
    have hne : ce.lookupVar "n" = ((L : Nat) : ℂ) := by
      rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hnd
    have hacce : ce.lookupVar "accBase" = (((runBase + k * L : Nat)) : ℂ) := by
      rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using haccd
    have hadde : ce.lookupVar "addBase"
        = (((runBase + rwCount bits gSep * L + k * (L + 1) : Nat)) : ℂ) := by
      rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using haddd
    have hqance : ce.lookupVar "qanc" = (((ancBase + k * rwW L : Nat)) : ℂ) := by
      rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hqancd
    have hxe : ce.lookupVar "x" = ((jx : Nat) : ℂ) := by
      rw [hce]; simp [Ctx.withVar, Ctx.lookupVar]
    have hye : ce.lookupVar "y" = ((jy : Nat) : ℂ) := by rw [hce]; rfl
    -- ★ the CALLEE's decoders are CX-3's, applied unchanged: at piece `k` the caller's three
    -- bands ARE the callee's three bands, so `Lpre = L` and `Mc = M`.
    have hA := pcCPre_cells (F + 2) ce L (runBase + k * L)
      (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L) jx jy
      hne hacce hadde hqance hxe hye
    have hE := pcCPost_cells (F + 2) ce L (runBase + k * L)
      (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L) jx jy
      hne hacce hadde hqance hxe hye
    -- ⚠ `rw` cannot see through `underBinders`: name the reduced statement (defeq) first.
    have hm3 : (∀ p ∈ writerCells cxDefs (F + 2) ce pcCPost, p.1 < dim) →
        ∀ p ∈ writerCells cxDefs (F + 2) ce pcCPost,
          Gate.applyNat (inPlaceGate L lg (runBase + rwCount bits gSep * L + k * (L + 1))
            (runBase + k * L) 1 (ancBase + k * rwW L) (ancBase + k * rwW L + L + 1))
            (basisOf cxDefs (F + 2) ce pcCPre (fun _ => false)) p.1 = p.2 := hm2
    rw [hE] at hm3
    have hMc := hm3 (pcCells_dim L (runBase + k * L)
      (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L)
      ((jx + jy) % 2 ^ L) jy dim hh1 hh2 hh3)
    have hg0 : ∀ p ∈ pcCells L (runBase + k * L)
        (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L) jx jy,
        basisOf cxDefs (F + 2) ce pcCPre (fun _ => false) p.1 = p.2 := by
      rw [← hA]
      exact basisOf_meets cxDefs (F + 2) ce pcCPre rfl
        (by rw [hA]
            exact pcCells_consistent L (runBase + k * L)
              (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L) jx jy
              hh1 hh2) _
    -- ★ `Lpre = L` and `Mc = M`, so `hpre` and `hM` are the identity and `hpostF` is CX-3's
    -- coverage contradiction: `pc_wire` at the POST valuation `.mp`, then at the PRE `.mpr`.
    refine CellStep.ofRow (gateCom dim (runwayCCell bits gSep L lg runBase ancBase k)) _
      hpairJ _ _
      (pcCells L (runBase + k * L) (runBase + rwCount bits gSep * L + k * (L + 1))
        (ancBase + k * rwW L) jx jy)
      (pcCells L (runBase + k * L) (runBase + rwCount bits gSep * L + k * (L + 1))
        (ancBase + k * rwW L) ((jx + jy) % 2 ^ L) jy)
      (basisOf cxDefs (F + 2) ce pcCPre (fun _ => false))
      (WindowLocal.mono (inPlaceGate_local L lg
          (runBase + rwCount bits gSep * L + k * (L + 1)) (runBase + k * L) 1
          (ancBase + k * rwW L) (ancBase + k * rwW L + L + 1))
        (fun w hw => (pc_wire L (runBase + k * L)
          (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L) jx jy w).mpr hw))
      (pcCells_dim L _ _ _ jx jy dim hh1 hh2 hh3)
      (pcCells_dim L _ _ _ ((jx + jy) % 2 ^ L) jy dim hh1 hh2 hh3)
      (fun p hp2 => hp2) hg0 hMc (fun p hp2 _ => hp2) ?_
    intro p hp2 hnw
    have hw := (pc_wire L (runBase + k * L)
      (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L)
      ((jx + jy) % 2 ^ L) jy p.1).mp ⟨p, hp2, rfl⟩
    exact absurd ((pc_wire L (runBase + k * L)
      (runBase + rwCount bits gSep * L + k * (L + 1)) (ancBase + k * rwW L) jx jy p.1).mpr hw)
      hnw
  · -- ── (h2) EVERY OTHER TRIP IS THE IDENTITY ON PIECE `jp`'s CELLS ──
    -- ⚠ `CellStep.ofFrame`, NOT `ofFrameGate`: `inPlaceGate_local` already IS a `WindowLocal`,
    -- so no `gIn` derivation is needed at all.
    rw [rwcLk_stable bits gSep L runBase ancBase jp jx jy k hkp]
    rw [rwcLk]
    refine CellStep.ofFrame _ _ (IsPairChannel.gateCom dim _ (hcellwt k hk)) _
      (inPlaceGate_local L lg (runBase + rwCount bits gSep * L + k * (L + 1))
        (runBase + k * L) 1 (ancBase + k * rwW L) (ancBase + k * rwW L + L + 1))
      _ (pcCells_dim L _ _ _ _ jy dim hh1 hh2 hh3) (fun p hp2 hw => ?_)
    exact rwc_win_disjoint bits gSep L runBase ancBase jp k h2L hreg hp hk hkp p.1
      ((pc_wire L (runBase + jp * L) (runBase + rwCount bits gSep * L + jp * (L + 1))
        (ancBase + jp * rwW L) _ jy p.1).mp ⟨p, hp2, rfl⟩) hw

/-! ## §6  THE TWIN

Signature copied BYTE FOR BYTE from `qclaRunwayAddC_correct` (`QclaRunway` §…), body the bare
application of `qclaRunwayAddC_from_chain`.

⚠ **NO EXTRA HYPOTHESIS.**  Contrast vanilla link 5, where the callers' parsed `requires` did not
entail `modMulConst`'s `0 < (a·2^w) mod N` and `∀ j, N ≠ 2^j` had to be added to the twin and
carried upward.  Here the caller's `requires` entails every CX-3 side condition outright, through
`block_fits` — see `hP1`/`hP2`/`hP3` in §5.

⚠ Neither `hbits` nor `hsep` may be dropped even though they look inert: they are consumed as
`hbs : 1 ≤ bits + gSep` inside the two `rwc*_cells` calls and inside the `hjp` decode — and they
are in the legacy signature, so keeping them is required for statement-identity anyway.

★ Signature discipline is not cosmetic: it is what lets a caller switch from the legacy row to the
chained one by changing ONE argument, and it is what makes the gate's negative list meaningful —
`qclaRunwayAddC_correct` stays in scope, still provable, and still uncited. -/

/-- ★★★★★★ **THE TWIN.**  Statement-identical to `qclaRunwayAddC_correct`, proved from the
`qclaPieceAddC` row instead of from the whole-loop `ascGate_only_trip` shortcut. -/
theorem qclaRunwayAddC_correct_via_chain (F : Nat) (c : Ctx)
    (dim bits gSep L lg runBase ancBase : Nat)
    (hbits : 0 < bits) (hsep : 0 < gSep) (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hreg : runBase + rwCount bits gSep * rwW L ≤ ancBase)
    (hdim : ancBase + rwCount bits gSep * rwW L ≤ dim)
    (hn : c.lookupVar "pieceLen" = ((L : Nat) : ℂ))
    (hb : c.lookupVar "bits" = ((bits : Nat) : ℂ))
    (hg : c.lookupVar "gSep" = ((gSep : Nat) : ℂ))
    (hrb : c.lookupVar "runBase" = ((runBase : Nat) : ℂ))
    (hab : c.lookupVar "ancBase" = ((ancBase : Nat) : ℂ)) :
    specTriple cxRunwayAddCReq cxDefs (F + 2) c dim
      (gateCom dim (runwayCGate bits gSep L lg runBase ancBase)) :=
  qclaRunwayAddC_from_chain F c dim bits gSep L lg runBase ancBase hbits hsep h2L hlo hhi
    hreg hdim hn hb hg hrb hab

/-- ⚠ ANTI-DRIFT, MECHANICAL.  `@f = @g` only ELABORATES when `f` and `g` have the SAME type, so
this line is a build-checked assertion that the twin is statement-identical to the legacy row.
Rename a binder, weaken a hypothesis, or add one, and this breaks. -/
theorem qclaRunwayAddC_via_chain_matches_legacy :
    (@qclaRunwayAddC_correct_via_chain = @qclaRunwayAddC_correct) → True :=
  fun _ => trivial

/-! ## §7  THE AXIOM GATE — every theorem of the file, per `CHAIN_METHOD` §2.6

The dependency question (`#chain_gate`) is asked once, in `ChainRunwayGate.lean`, because the
closure of `qclaRunwayAddC_from_chain` contains every lemma above. -/

#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwc_wires_acc
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwc_wires_add
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwc_wires_anc
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwcPre_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwcPost_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwcLk_zero
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwcLk_top
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwcLk_stable
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.rwc_win_disjoint
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_from_chain
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_correct_via_chain
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_via_chain_matches_legacy

end FormalRV.Audit.CainXu2026.SemanticProof
