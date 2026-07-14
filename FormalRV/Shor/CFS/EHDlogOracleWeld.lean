/-
  FormalRV.Shor.CFS.EHDlogOracleWeld — GAP-2 dlog literal full-oracle weld (Gidney 2025, 2505.15917).

  ## What this file assembles (composition only — NO new value/semantic content)

  The discrete-log (Ekera-Hastad) GAP-2 method's full coherent oracle gate was, until now, described in
  PROSE only (`EHCoherentDlogModexpOracle.lean` Section 10): there was no `def ehCoherentDlogModexpOracle`
  and no `= selectTruncEHModexpOf` seed bridge.  This file DEFINES the parked gate and ASSEMBLES the
  bridge from the ALREADY-PROVEN pieces (it re-derives no value content):

    * `ehDlogResidueStageGate` / `ehCoherentDlogModexpOracle` (DELIVERABLE 1) — the literal gate
        `combineExp ; eRoute ; shiftedStage ; relayout ; (reverse eRoute) ; uncombineExp ; loop4Routed`
      with `eRoute := dlogEReRoute` (SELF-INVERSE, so `reverse eRoute = dlogEReRoute` again,
      `dlogEReRoute_involution`) and `M := numWin_dlog*w1`.  The `loop4Routed` tail is byte-identical to
      the one inside `gidney25ApproxModexp` after the M1 collapse, so the bridge `congr 1` peels it off.

    * `ehCoherentDlogModexpOracle_full_oracle_residue` (DELIVERABLE 2) — the residue value
      `modexpProd g N (numWin_dlog*w1) (combinedExp nx d e) % Pv j` lands at the BRIDGE positions
      `resBitIdx j i` through the FULL residue-stage INCLUDING the two uncompute legs.  This CONSUMES the
      proven value weld `ehCoherentDlogModexpOracle_full_seed_residue_unconditional` (which stops at
      `relayout`) and PROVES the uncompute legs `reverse eRoute` (`dlogEReRoute_outside`) and
      `uncombineExp` (`uncombineExp_preserves_below`) leave the persistent residue positions untouched
      (they act at wires `>= gidney25Dim`, disjoint from `resBitIdx < gidney25Dim` via
      `resBitIdx_lt_gidney25Dim`).  So the residue TRANSPORTS through the whole oracle prefix — the
      scratch-enumeration gate for the PERSISTENT output, PROVEN not assumed.

    * `ehCoherentDlogModexpOracle_seed_bridge_of_stage` (DELIVERABLE 3, THE BRIDGE REDUCTION) — GIVEN the
      full-state stage equality `hstageDlog` (the dlog analogue of the bridge's `hstage''`), the full
      oracle acts as `selectTruncEHModexpOf` on the seed, so the dlog method inherits the bridge-proven
      Ekera-Hastad / deviation / Born semantics LITERALLY.  The reduction MIRRORS
      `ehCoherentModexpOracle2_seed_bridge` exactly: M1 collapse (`selectTruncEHModexpOf_seed_eq_gidney25`)
      + unfold + `applyNat_seq` x2 + `congr 1` + `exact hstageDlog`.  It adds no value content — it is the
      pure loop4/collapse plumbing around the ONE stage-equality obligation.

  ## THE PRECISE RESIDUAL (honestly scoped)

  The bridge is EXACTLY one named obligation away: `hstageDlog`, the FULL-STATE equality

      Gate.applyNat ehDlogResidueStageGate seed
        = Gate.applyNat (shiftGate (accSpan accBits) (residueFold P (ainvssOf (combinedExp nx d e)) …)) seed

  as functions `Nat -> Bool` at EVERY wire.  Its residue-VALUE region is DELIVERABLE 2 (proven,
  `decodeReg` level); what remains for `hstageDlog` is (i) the BIT-LEVEL block-canonical
  (`= mulInputOf … (residue)` at every block wire, not just `decodeReg`), the dlog analogue of
  `coherentResidueVec_block_canonical` / `residueFold_block_canonical`, and (ii) the TOTAL scratch
  enumeration through the 7-gate stage (the dlog analogue of `s5_eq_seed_above`: every wire
  `>= gidney25Dim` restored to seed, and every wire `< accSpan` preserved), assembled from
  `dlogEReRoute_involution` + `ehDlogResidueStage_scratch_clean`/`_E_preserved`/`_copies_clean` +
  `uncombineExp_clean`.  The value welds give `decodeReg` values only, so `hstageDlog` is genuine
  full-state proof content (the same magnitude as `hstage''` itself, for a harder 7-gate stage) — NOT
  discharged here; it is isolated as the reduction's hypothesis.  Once proven, the bridge closes with
  ZERO further work via DELIVERABLE 3.

  Kernel-clean (`#verify_clean`); no `sorry`/`native_decide`.
-/
import FormalRV.Shor.CFS.EHCoherentDlogModexpOracle
import FormalRV.Shor.CFS.EHEfficientModexpOracle

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate applyNat_shiftGate_at shiftGate_frame)

/-! ## DELIVERABLE 1 — the literal parked gate. -/

/-- **The dlog residue STAGE gate** (the 6-gate residue engine, before the accumulator loop):
    `combineExp ; eRoute ; shiftedStage ; relayout ; (reverse eRoute) ; uncombineExp`, with
    `eRoute := dlogEReRoute` used AGAIN as its own inverse for the uncompute
    (`dlogEReRoute_involution`), and `M := numWin_dlog*w1`.  `combineExp`/`uncombineExp` are the bridge's
    combined-exponent gadget at `eBase := gidney25Dim`; the dlog engine lives at the HIGH base `SHIFT`. -/
def ehDlogResidueStageGate (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) : Gate :=
  Gate.seq (combineExp (numWin_dlog * w1) rBase nx ny d (gidney25Dim accBits w bits numWin numP))
    (Gate.seq (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
      (Gate.seq (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (Gate.seq (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
          (Gate.seq (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
            (uncombineExp (numWin_dlog * w1) rBase nx ny d (gidney25Dim accBits w bits numWin numP))))))

/-- **THE PARKED FULL DLOG ORACLE** — the residue stage followed by the accumulator loop `loop4Routed`.
    The `loop4Routed` tail is byte-identical to the one inside `gidney25ApproxModexp` (same `accBits`,
    `Q = N / 2^t`, and truncated step list `(truncSteps P numP N bits t).filter …`), so after the M1
    collapse the bridge's `congr 1` strips it and leaves exactly the stage equality. -/
noncomputable def ehCoherentDlogModexpOracle (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d t N : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) : Gate :=
  Gate.seq (ehDlogResidueStageGate SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d P D gp Pv)
    (loop4Routed accBits (N / 2 ^ t)
      (((truncSteps Pv numP N bits t).filter (fun s => s.2.2 != 0)).map
        (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2))))

/-! ## DELIVERABLE 2 — the residue value transports through the FULL residue stage (uncompute legs
    preserve the persistent residue positions). -/

/-- **★ DELIVERABLE 2 — residue TRANSPORTS through the FULL residue stage (uncompute legs included) ★.**
    Running from the REAL bridge seed `selectTruncSeedInput`, the whole 6-gate dlog residue stage
    (`combineExp ; eRoute ; shiftedStage ; relayout ; reverse eRoute ; uncombineExp`) lands the
    residueFold value `modexpProd g N (numWin_dlog*w1) (combinedExp nx d e) % (Pv j)` at the BRIDGE
    positions `resBitIdx j i`.  CONSUMES the proven value weld
    `ehCoherentDlogModexpOracle_full_seed_residue_unconditional` (which stops at `relayout`) and PROVES
    the two uncompute legs preserve those positions: `reverse eRoute` (= `dlogEReRoute`) fixes every wire
    outside its `[rBase,..) / [SHIFT,..)` swap endpoints (`dlogEReRoute_outside`), and `uncombineExp`
    fixes every wire `< gidney25Dim` (`uncombineExp_preserves_below`); both are `> resBitIdx` by
    `resBitIdx_lt_gidney25Dim`.  So the persistent residue output survives the uncompute — the
    scratch-enumeration gate for the residues, PROVEN. -/
theorem ehCoherentDlogModexpOracle_full_oracle_residue
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e s : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT)
    (hsep : rBase + 2 * (numWin_dlog * w1) <= SHIFT)
    (hnumWin_dlog : 1 <= numWin_dlog)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) <= rBase)
    (he : e < 2 ^ (nx + ny)) (hwrap : combinedExp nx d e < 2 ^ (numWin_dlog * w1))
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => resBitIdx accBits w bits numWin j i) bits
        (Gate.applyNat
          (ehDlogResidueStageGate SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d
            P D gp Pv)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j := by
  have hlt : forall i, i < bits →
      resBitIdx accBits w bits numWin j i < gidney25Dim accBits w bits numWin numP :=
    fun i hi => resBitIdx_lt_gidney25Dim accBits w bits numWin numP j i hbits hj hi
  -- Per-position: the two uncompute legs preserve the bridge residue wires, reducing to the value weld.
  have hpos : forall i, i < bits →
      Gate.applyNat
          (ehDlogResidueStageGate SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d
            P D gp Pv)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
          (resBitIdx accBits w bits numWin j i)
        = Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
            (Gate.applyNat
              (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
              (Gate.applyNat
                (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
                (Gate.applyNat
                  (combineExp (numWin_dlog * w1) rBase nx ny d (gidney25Dim accBits w bits numWin numP))
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s))))
            (resBitIdx accBits w bits numWin j i) := by
    intro i hi
    unfold ehDlogResidueStageGate
    rw [Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq]
    rw [uncombineExp_preserves_below (numWin_dlog * w1) rBase nx ny d
        (gidney25Dim accBits w bits numWin numP) hlayout _ _ (hlt i hi)]
    rw [dlogEReRoute_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1) hsep _
        (resBitIdx accBits w bits numWin j i)
        (fun k _ => ⟨by have := hlt i hi; omega, by have := hlt i hi; omega⟩)]
  rw [decodeReg_congr (fun i => resBitIdx accBits w bits numWin j i)
      (fun i => resBitIdx accBits w bits numWin j i) bits
      (Gate.applyNat
        (ehDlogResidueStageGate SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d
          P D gp Pv)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s))
      (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
        (Gate.applyNat
          (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (Gate.applyNat
            (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
            (Gate.applyNat
              (combineExp (numWin_dlog * w1) rBase nx ny d (gidney25Dim accBits w bits numWin numP))
              (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)))))
      hpos]
  exact ehCoherentDlogModexpOracle_full_seed_residue_unconditional SHIFT accBits w1 Md numWin_dlog
    w bits numWin eBase numP rBase nx ny d P D gp Pv g N e s hw hbits hw1 hnumP heBase hSHIFT hsep
    hnumWin_dlog hlayout he hwrap hside j hj

#verify_clean ehCoherentDlogModexpOracle_full_oracle_residue

/-! ## DELIVERABLE 3 — the bridge reduction (mirrors `ehCoherentModexpOracle2_seed_bridge`). -/

/-- **★ DELIVERABLE 3 — THE DLOG SEED BRIDGE, reduced to the one stage-equality obligation ★.**  GIVEN
    the full-state stage equality `hstageDlog` (the dlog analogue of the bridge's `hstage''`: the 6-gate
    dlog residue stage equals the `accSpan`-shifted `residueFold` at the combined exponent, wire-for-wire
    on the seed), the FULL parked oracle acts as `selectTruncEHModexpOf` on the seed — so the GAP-2 dlog
    method inherits the bridge-proven Ekera-Hastad / deviation / Born semantics LITERALLY (not
    argued-from-ingredients).  The reduction adds NO value content: it is the exact loop4/M1-collapse
    plumbing of `ehCoherentModexpOracle2_seed_bridge`, mirrored around the dlog stage.  `hstageDlog` is
    the ONE precise residual (see the file header): its residue-VALUE region is
    `ehCoherentDlogModexpOracle_full_oracle_residue`; its remaining content is the bit-level
    block-canonical + total scratch enumeration. -/
theorem ehCoherentDlogModexpOracle_seed_bridge_of_stage
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d t g N e s : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat)
    (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (he : e < 2 ^ (nx + ny))
    (hstageDlog :
      Gate.applyNat
          (ehDlogResidueStageGate SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d
            P D gp Pv)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
        = Gate.applyNat
            (shiftGate (accSpan accBits)
              (residueFold Pv (ainvssOf (combinedExp nx d e)) numP w bits numWin g N
                (combinedExp nx d e) (numWin_dlog * w1)))
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)) :
    Gate.applyNat
        (ehCoherentDlogModexpOracle SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase
          nx ny d t N P D gp Pv)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      = Gate.applyNat
          (selectTruncEHModexpOf Pv ainvssOf numP w bits numWin g N nx ny d (numWin_dlog * w1) accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) := by
  rw [selectTruncEHModexpOf_seed_eq_gidney25 Pv ainvssOf numP w bits numWin g N nx ny d
      (numWin_dlog * w1) accBits t hnumP hw hbits haccBits h2t e s he]
  unfold ehCoherentDlogModexpOracle gidney25ApproxModexp
  rw [Gate.applyNat_seq, Gate.applyNat_seq, hstageDlog]

#verify_clean ehCoherentDlogModexpOracle_seed_bridge_of_stage

/-! ## Committed non-vacuity (self-contained numP = 2 witness, re-declared; DELIVERABLE 2 on the
    literal gate, checked by `decide`).  Mirrors the M5b witness (`Pv = [7,11]`, `SHIFT = 100`,
    `rBase = 66`), running from the REAL seed through the FULL residue stage. -/

/-- The committed per-prime inverse table `P = [[5,4],[6,3]]` (M5b witness, re-declared self-contained). -/
private def PWit2 : Nat -> (Nat -> Nat) := fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0
/-- The committed per-prime dlog table `D = [[2,0],[1,0]]`. -/
private def DWit2 : Nat -> (Nat -> Nat) := fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0
/-- The committed per-prime generator table `gp = [3, 2]` (prim. roots mod 7 / 11). -/
private def gpWit2 : Nat -> (Nat -> Nat) := fun j _ => [3, 2].getD j 0
/-- The committed DISTINCT prime table `Pv = [7, 11]`. -/
private def PvWit2 : Nat -> Nat := fun j => [7, 11].getD j 0

/-- The block-value side-condition holds for both primes at `E = combinedExp 1 1 1 = 1`, by `decide`. -/
private theorem hside2 :
    forall j, j < 2 ->
      DlogResidueBlockValueSide 2 3 2 2 1 5 5 1 28 (combinedExp 1 1 1) PWit2 DWit2 gpWit2 PvWit2 j := by
  intro j hj
  have hE : combinedExp 1 1 1 = 1 := by decide
  rw [hE]
  unfold DlogResidueBlockValueSide PWit2 DWit2 gpWit2 PvWit2
  interval_cases j <;>
    refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro (fun k hk => by interval_cases k <;> exact And.intro (by decide) (by decide))
        (And.intro (fun k hk => by interval_cases k <;> decide) (by decide)))))

/-- **COMMITTED NON-VACUITY (DELIVERABLE 2): the residue lands at the BRIDGE position through the FULL
    stage.**  On the numP = 2 witness, the whole 6-gate dlog residue stage (from the REAL seed) decodes at
    `resBitIdx 0 5 5 1 0 i` to `modexpProd 2 3 (1*2) 1 % 7 = 2`, via
    `ehCoherentDlogModexpOracle_full_oracle_residue` (uncompute legs PROVEN to preserve the residue). -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 0 i) 5
        (Gate.applyNat
          (ehDlogResidueStageGate 100 0 2 2 1 5 5 1 28 2 66 1 1 1 PWit2 DWit2 gpWit2 PvWit2)
          (selectTruncSeedInput 0 5 5 1 2 (1 + 1) 1 1))
      = 2 := by
  rw [ehCoherentDlogModexpOracle_full_oracle_residue 100 0 2 2 1 5 5 1 28 2 66 1 1 1
    PWit2 DWit2 gpWit2 PvWit2 2 3 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hside2 0 (by decide)]
  simp only [PvWit2]; decide

/-- **COMMITTED NON-VACUITY (DELIVERABLE 2): block 1 also lands through the FULL stage.** -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 1 i) 5
        (Gate.applyNat
          (ehDlogResidueStageGate 100 0 2 2 1 5 5 1 28 2 66 1 1 1 PWit2 DWit2 gpWit2 PvWit2)
          (selectTruncSeedInput 0 5 5 1 2 (1 + 1) 1 1))
      = 2 := by
  rw [ehCoherentDlogModexpOracle_full_oracle_residue 100 0 2 2 1 5 5 1 28 2 66 1 1 1
    PWit2 DWit2 gpWit2 PvWit2 2 3 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hside2 1 (by decide)]
  simp only [PvWit2]; decide

end FormalRV.CFS
