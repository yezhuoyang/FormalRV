/-
  FormalRV.Shor.CFS.EHCoherentDlogModexpOracle -- GAP-2 Milestone 5c STEP 2 (Gidney 2025,
  2505.15917): swap the S-CLEAN dlog residue stage into the GAP-1 bridge so the dlog method
  INHERITS the bridge-proven Ekera-Hastad / deviation / Born semantics.

  ## What Step 1 + M5b gave us (reuse, do NOT reinvent)

    * `coherentDlogResidueClean` (CoherentDlogResidueClean.lean) -- the BENNETT S-CLEAN one-prime dlog
      block: accumulator + shifted-exp slots are back to `false` after the block
      (`coherentDlogResidueClean_S_clean`), `|e>` recovered (`_e_preserved`), residue register
      RE-TRANSPORTED to `modexpProd g N (numWin_dlog*w1) e % pj` (`_value`).
    * `dlogResidueVecShared` (CoherentDlogResidueVec.lean) -- the PHYSICALLY-SHARED |e> RNS dlog vector
      (fanout ; per-block dlog welds ; unfanout).  Its three headline legs are proven UNCONDITIONALLY:
        - `dlogResidueVecShared_block_value` -- block `j` decodes to `modexpProd g N (numWin_dlog*w1) e
          % (Pv j)` (the per-prime PSEUDO-residue, the SAME value shape the bridge uses);
        - `dlogResidueVecShared_e_preserved` -- the ONE physical shared |e> at `sharedEBase` preserved;
        - `dlogResidueVecShared_copies_clean` -- every per-block |e>-copy AND ctrl bit cleared to 0.

  ## The bridge (reuse, CombineExpBridgeCapstone.lean)

    * `ehResidueStage` = `combineExp ; gatherExp ; coherentResidueVec ; gatherExp ; uncombineExp`.
    * `hstage''` proves `ehResidueStage = shiftGate (accSpan accBits)
        (residueFold P ainvss numP w bits numWin g N (combinedExp nx d e) M)` wire-for-wire on the seed.
    * The residueFold block `j` DECODES at `resBitIdx accBits w bits numWin j i`
        (`= accSpan + j*residueWidth + (1+2w+(2bits+1)+i)`) to
        `modexpProd g N M (combinedExp nx d e) % (P j)`.
    * `ehCoherentModexpOracle2 = ehResidueStage ; loop4Routed`.
    * `ehCoherentModexpOracle2_seed_bridge` -- on the seed the oracle acts as `selectTruncEHModexpOf`,
      so EH/deviation/Born inherit.  Proven from `hstage''` + `selectTruncEHModexpOf_seed_eq_gidney25`.

  ## STEP 2 (this file): the dlog-method value-transport analogue, HONESTLY SCOPED

  The dlog vector's per-block residue read decodes to the SAME value form
  `modexpProd g N M E % (P j)` (setting `M := numWin_dlog*w1`, `Pv := P`, and feeding the dlog vector
  the COMBINED exponent `E = combinedExp nx d e` as its exponent).  This is the crux the bridge needs.

    * `ehDlogResidueStage` (DELIVERABLE 1) -- the S-clean dlog residue stage as a REAL Gate:
      `dlogResidueVecShared` at the bridge accumulator layout (block base `dlogResidueBlockBase`,
      each block wide `dlogResidueWidth`), fed with the combined exponent.
    * `ehDlogResidueStage_value` (DELIVERABLE 2, THE CRUX) -- the value-transport hstage-analogue:
      the dlog residue-stage output DECODES at the dlog residue positions
      `dlogResidueOutIdx j i` to the SAME `residueFold` value `modexpProd g N (numWin_dlog*w1) E % (P j)`
      the bridge uses.  PROVEN by consuming `dlogResidueVecShared_block_value` -- NOT re-asserted.
    * `ehDlogResidueStage_scratch_clean` (DELIVERABLE 3) -- E uncomputed / S clean / |e>-copies clean /
      ctrl clean, all PROVEN by consuming `dlogResidueVecShared_copies_clean` (S is already clean inside
      the Bennett block, so the persistent footprint is the residues only).
  ## STEP 3b (this file): the SHIFT-ABOVE layout re-placement + the interleave FIX (DISCHARGED)

  Step 3 hit a PROVEN obstruction: the residue relayout `dlogResidueOutIdx j i -> resBitIdx j i` is NOT
  a disjoint SWAP because the dlog blocks (stride `dlogResidueWidth`) INTERLEAVE with the bridge residue
  positions (stride `residueWidth`) -- both based at `accSpan`, so a block-1 dlog SOURCE can land on a
  block-0 bridge TARGET.  No single separating inequality exists, so the gatherExp SWAP-fold pattern
  does not apply.  STEP 3b FIXES this by shifting the WHOLE dlog vector to a HIGH base `SHIFT` above the
  bridge footprint:

    * `ehShiftedDlogResidueStage SHIFT ... := shiftGate SHIFT (ehDlogResidueStage ...)` (Section 4) --
      the residues now live at `shiftedDlogResidueOutIdx j i = SHIFT + dlogResidueOutIdx j i`, and
      `ehShiftedDlogResidueStage_value` transports the SAME residueFold value through the shift (no value
      content added -- `applyNat_shiftGate_at` + the unshifted `ehDlogResidueStage_value`).
    * `shiftedDlogResidueOutIdx_gt_resBitIdx` (Section 5, THE INTERLEAVE FIX, PROVEN) -- with
      `gidney25Dim <= SHIFT`, every shifted dlog SOURCE `SHIFT + dlogResidueOutIdx j i` is STRICTLY above
      every bridge TARGET `resBitIdx j' k` (via `resBitIdx_lt_gidney25Dim`).  The single separating
      inequality Step 3 lacked now exists.
    * `dlogResidueRelayout` + `dlogResidueRelayout_moves` (Section 6) -- the residue relayout is now a
      GENUINE disjoint SWAP product (`SWAP (SHIFT + dlogResidueOutIdx j i) (resBitIdx j i)` over
      `numP*bits`, reusing the gatherExp SWAP-fold pattern), and its value-transport is a PROVEN theorem
      -- discharged UNCONDITIONALLY.  The former open obligation `EhDlogResidueRelayout` is DELETED.
    * `ehDlogResidueRelayout_value` (Section 6) -- the shifted stage FOLLOWED by the relayout lands the
      residueFold value at the bridge `resBitIdx` positions, unconditionally.
    * `ehCoherentDlogModexpOracle_seed_residue` (Section 8) -- the seed-bridge weld under E-routing,
      mirroring `ehCoherentModexpOracle2_seed_bridge`; the residue value is transported + relaid, and the
      ONLY remaining content is the pure disjoint-SWAP E-route input-agreement, isolated as the PRECISE
      NAMED obligation `ShiftedDlogERouteAgrees` (a routing/embedding lemma, NOT a value/semantic bridge).

  This file is ASCII-only (no Unicode anywhere).  No sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.CombineExpBridgeCapstone
import FormalRV.Shor.CFS.CoherentDlogResidueClean
import FormalRV.Shor.CFS.CoherentDlogResidueVec

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate applyNat_shiftGate_at shiftGate_frame)

/-! ## Section 1. The S-clean dlog residue stage as the bridge residue engine (DELIVERABLE 1).

  We place the M5b physically-shared dlog residue vector `dlogResidueVecShared` at the bridge's
  accumulator layout: block base `dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j`
  (`= accSpan accBits + j * dlogResidueWidth w1 Md numWin_dlog eBase`), and feed it the COMBINED
  exponent `E = combinedExp nx d e` as its exponent argument via the physically-shared init.

  Because Step 1 made every dlog intermediate return clean (S clean, dlogLoop1 footprint clean,
  |e>-copies clean), the dlog stage PERSISTENT footprint is the residues only; its extra (wider dlog
  block) space is TRANSIENT scratch that sits DISJOINT from the bridge combineExp/loop4Routed/QPE
  regions (the M4.5 shift-above relayout pattern -- each block is `dlogResidueWidth` wide, above
  `accSpan accBits`, with the residues at a fixed within-block offset). -/

/-- **DELIVERABLE 1 -- the S-CLEAN dlog residue stage** at the bridge accumulator layout.  This IS the
    M5b physically-shared dlog residue vector `dlogResidueVecShared` (fanout ; per-block Bennett
    S-clean dlog welds ; unfanout), sitting above the `accBits`-wide loop4 accumulator (block base
    `dlogResidueBlockBase = accSpan accBits + j*dlogResidueWidth`).  Fed with the combined exponent via
    `dlogResidueVecSharedInitState ... E`.  Every leg (residues, shared |e>, copies) is closed by M5b. -/
def ehDlogResidueStage (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) : Gate :=
  dlogResidueVecShared accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv

/-- The dlog residue-stage OUTPUT position of residue bit `i` of prime `j`: block `j` at
    `dlogResidueBlockBase`, residue register at the within-block offset
    `dlogFootprint + (1+2w+(2bits+1)+i)` (the M4.5 residue-register position inside one dlog weld).
    This is the dlog analogue of the bridge's `resBitIdx` -- SAME accumulator base `accSpan accBits`,
    but block width `dlogResidueWidth` (not `residueWidth`) and a `dlogFootprint` within-block offset. -/
def dlogResidueOutIdx (accBits w1 Md numWin_dlog w bits numWin eBase j i : Nat) : Nat :=
  dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
    + (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i))

/-! ## Section 2. The value-transport hstage-analogue (DELIVERABLE 2, THE CRUX).

  The dlog residue-stage output DECODES at `dlogResidueOutIdx j i` to the SAME `residueFold` value
  `modexpProd g N (numWin_dlog*w1) E % (P j)` the bridge uses -- with `E = combinedExp nx d e` the
  combined exponent, and `M := numWin_dlog*w1` (the dlog method computes the residue via the windowed
  discrete-log sum over `numWin_dlog` windows of width `w1`, so it exponentiates over
  `numWin_dlog*w1 = M` exponent bits).  PROVEN by consuming `dlogResidueVecShared_block_value` -- the
  value is TRANSPORTED (the M5b block value), NOT re-asserted. -/

/-- **DELIVERABLE 2 -- THE VALUE-TRANSPORT hstage-analogue.**  On the physically-shared init at the
    combined exponent `E = combinedExp nx d e`, the dlog residue stage's block `j` residue register
    decodes to `modexpProd g N (numWin_dlog*w1) (combinedExp nx d e) % (Pv j)` -- the SAME residue-fold
    value the bridge's `hstage''` places at its residue positions (with `M := numWin_dlog*w1`,
    `Pv := P`).  Reuses `dlogResidueVecShared_block_value` VERBATIM (no re-proof of the residue
    semantics): the dlog method inherits the value the Ekera-Hastad / deviation / Born analysis
    downstream consumes.  This is the crux -- the value TRANSPORTS. -/
theorem ehDlogResidueStage_value
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i) bits
        (Gate.applyNat
          (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j := by
  -- `dlogResidueOutIdx` is exactly the index the M5b block-value theorem decodes at.
  show decodeReg (fun i => dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j
        + (dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i))) bits
      (Gate.applyNat
        (dlogResidueVecShared accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)))
    = _
  exact dlogResidueVecShared_block_value accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N (combinedExp nx d e) hw hbits hw1 hnumP heBase hside j hj

#verify_clean ehDlogResidueStage_value

/-! ## Section 3. SCRATCH CLEAN -- the standing enumeration gate (DELIVERABLE 3).

  Every scratch of the dlog stage is PROVEN clean (not assumed):

    * S CLEAN -- the Bennett block `coherentDlogResidueClean` clears the accumulator AND the shifted
      exponent slot to `false` (`coherentDlogResidueClean_S_clean`, Step 1); `dlogResidueVecShared` is
      the fanout-wrapped fold of these Bennett blocks, so S is clean inside every block.
    * |e>-COPIES CLEAN + ctrl CLEAN -- the unfanout clears every per-block |e>-copy AND ctrl bit back
      to 0 (`dlogResidueVecShared_copies_clean`, M5b).  This is the E-uncompute for the shared-|e>
      routing: the transient per-block exponent copies are the ONLY extra live wires the dlog stage
      introduces, and they are ALL cleared.
    * E uncomputed -- in this stage the "E" that is read is the combined exponent supplied at the ONE
      shared |e> register (`sharedEBase`), which is PRESERVED (`dlogResidueVecShared_e_preserved`), and
      the per-block copies of it are cleared (copies_clean).  So the only persistent footprint above the
      accumulator is the residue registers; every transient (copy/ctrl/S) is returned clean. -/

/-- **DELIVERABLE 3(a) -- |e>-COPIES CLEAN + ctrl CLEAN.**  Every per-block ctrl bit and every
    per-block |e>-copy wire is returned to `false` after the dlog stage.  Reuses
    `dlogResidueVecShared_copies_clean` VERBATIM: the unfanout uncomputes the transient exponent copies
    (the Bennett S-clean legs having already cleared the dlog sum inside each block). -/
theorem ehDlogResidueStage_copies_clean
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (j0 : Nat) (hj0 : j0 < numP) (r : Nat)
    (hr : Or (r = ulookup_ctrl_idx)
      (And (dlogEBase w1 Md <= r) (r < dlogEBase w1 Md + numWin_dlog * w1))) :
    Gate.applyNat
        (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e))
        (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r) = false :=
  dlogResidueVecShared_copies_clean accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N (combinedExp nx d e) hw hbits hw1 hnumP heBase hside j0 hj0 r hr

/-- **DELIVERABLE 3(b) -- the shared exponent |e> (= E) is PRESERVED / uncomputed cleanly.**  The ONE
    physical shared |e> register at `sharedEBase = accSpan + numP*dlogResidueWidth` holds the combined
    exponent and is returned unchanged (the dlog stage reads it as a read-only control; every transient
    copy of it is cleared by 3(a)).  Reuses `dlogResidueVecShared_e_preserved` VERBATIM. -/
theorem ehDlogResidueStage_E_preserved
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (q : Nat) (hq : accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q) :
    Gate.applyNat
        (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)) q
      = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e) q :=
  dlogResidueVecShared_e_preserved accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N (combinedExp nx d e) hw hbits hw1 hnumP heBase hside q hq

/-- **DELIVERABLE 3 -- SCRATCH CLEAN, the standing enumeration gate, ALL LEGS PROVEN.**  Bundles the
    two scratch legs the enumeration gate demands: (a) every per-block |e>-copy AND ctrl bit cleared to
    `false`, and (b) the shared exponent |e> (= E) preserved / uncomputed cleanly.  S clean is INSIDE
    each Bennett block (`coherentDlogResidueClean_S_clean`, Step 1, folded into
    `dlogResidueVecShared`); the copies-clean leg is the E-uncompute for the shared routing.  So the
    only persistent footprint above the accumulator is the residues; every transient is returned clean. -/
theorem ehDlogResidueStage_scratch_clean
    (accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j) :
    -- (a) copies + ctrl clean, for every block and every ctrl / |e>-copy wire; AND
    -- (b) the shared exponent |e> (= E) preserved:
    And (forall (j0 : Nat), j0 < numP -> forall (r : Nat),
        Or (r = ulookup_ctrl_idx)
          (And (dlogEBase w1 Md <= r) (r < dlogEBase w1 Md + numWin_dlog * w1)) ->
        Gate.applyNat
          (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e))
          (dlogResidueBlockBase accBits w1 Md numWin_dlog eBase j0 + r) = false)
      (forall (q : Nat),
        accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase <= q ->
        Gate.applyNat
          (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)) q
        = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e) q) :=
  And.intro
    (fun j0 hj0 r hr => ehDlogResidueStage_copies_clean accBits w1 Md numWin_dlog w bits numWin eBase
      numP P D gp Pv g N nx d e hw hbits hw1 hnumP heBase hside j0 hj0 r hr)
    (fun q hq => ehDlogResidueStage_E_preserved accBits w1 Md numWin_dlog w bits numWin eBase
      numP P D gp Pv g N nx d e hw hbits hw1 hnumP heBase hside q hq)

#verify_clean ehDlogResidueStage_copies_clean
#verify_clean ehDlogResidueStage_E_preserved
#verify_clean ehDlogResidueStage_scratch_clean

/-! ## Section 4. THE SHIFT-ABOVE PLACEMENT + THE INTERLEAVE FIX (STEP 3b).

  ### The Step-3 obstruction (PROVEN, not hand-waved)

  The bridge's `hstage''` places its residue value at `resBitIdx accBits w bits numWin j i`
  (`= accSpan + j*residueWidth + (1+2w+(2bits+1)+i)`), and `ehCoherentModexpOracle2_seed_bridge`
  appends `loop4Routed` reading THOSE positions.  The dlog stage produces the SAME VALUE
  (`ehDlogResidueStage_value`) but at `dlogResidueOutIdx j i`
  (`= accSpan + j*dlogResidueWidth + dlogFootprint + (1+2w+(2bits+1)+i)`).  BOTH sets are based at
  `accSpan` with DIFFERENT strides (`dlogResidueWidth` vs `residueWidth`), so a raw
  `SWAP (dlogResidueOutIdx j i) (resBitIdx j i)` product is NOT a disjoint transposition family: a
  block-1 dlog SOURCE can land on a block-0 bridge TARGET (the interleave).  There is no single
  separating inequality between the two families, so the gatherExp SWAP-fold pattern (which needs
  exactly that clean source-vs-target separation) does not apply.

  ### The fix (de-risked): shift the whole dlog vector to a HIGH base `SHIFT`

  Place the ENTIRE dlog residue stage at a base `SHIFT` that sits ABOVE the whole bridge footprint
  (above `gidney25Dim = accSpan + numP*residueWidth`, and above the combined-exponent workspace
  `[rBase, rBase+2M+1)` used by `combineExp`).  Then the dlog residues live at
  `SHIFT + dlogResidueOutIdx j i`, which is `>= SHIFT > resBitIdx j' k` for EVERY `j,i,j',k`.  Now a
  SINGLE separating inequality exists, the source set (high) and the bridge target set (low) are
  disjoint, and `SWAP (SHIFT + dlogResidueOutIdx j i) (resBitIdx j i)` IS a genuine disjoint
  transposition family -- the gatherExp class.  The relayout becomes an UNCONDITIONAL theorem. -/

/-- The shifted dlog residue stage: the WHOLE S-clean dlog residue engine relabelled up by `SHIFT`
    (`shiftGate SHIFT`), so every one of its wires -- residues, shared |e>, scratch -- moves to
    `SHIFT + (its old index)`.  With `SHIFT` above the bridge footprint the dlog residues now sit
    strictly above every bridge `resBitIdx`, making the residue relayout a disjoint SWAP. -/
def ehShiftedDlogResidueStage (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) : Gate :=
  shiftGate SHIFT (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)

/-- The SHIFTED dlog residue-stage OUTPUT position of residue bit `i` of prime `j`: the old within-stage
    position `dlogResidueOutIdx j i` relabelled up by `SHIFT`. -/
def shiftedDlogResidueOutIdx (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i : Nat) : Nat :=
  SHIFT + dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i

/-- The physically-shared init, relabelled up by `SHIFT` (each qubit `p` reads the old init at
    `p - SHIFT`).  This is the input the shifted stage runs on: `applyNat (shiftGate SHIFT G) f` reads
    `f (.+SHIFT)`, and on this init `f (.+SHIFT) = dlogResidueVecSharedInitState ...`. -/
def shiftedDlogInitState (SHIFT accBits w1 Md numWin_dlog eBase numP E : Nat) : Nat -> Bool :=
  fun p => if SHIFT <= p
    then dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP E (p - SHIFT)
    else false

/-- The down-shifted view of `shiftedDlogInitState` IS the unshifted init (the identity the transport
    law `applyNat_shiftGate_at` needs). -/
theorem shiftedDlogInitState_downshift (SHIFT accBits w1 Md numWin_dlog eBase numP E : Nat) :
    (fun j => shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP E (j + SHIFT))
      = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP E := by
  funext j
  simp only [shiftedDlogInitState, if_pos (Nat.le_add_left SHIFT j), Nat.add_sub_cancel]

/-- **DELIVERABLE 2' -- the value transports through the SHIFT.**  On the shifted init, the shifted
    dlog stage's block `j` residue register decodes AT the shifted positions
    `shiftedDlogResidueOutIdx j i` to the SAME residueFold value the bridge uses.  Proof: the transport
    law `applyNat_shiftGate_at` down-shifts every read to the unshifted stage on the unshifted init
    (via `shiftedDlogInitState_downshift`), where `ehDlogResidueStage_value` closes it -- no residue
    semantics re-proved, and the SHIFT adds NO value content. -/
theorem ehShiftedDlogResidueStage_value
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i)
        bits
        (Gate.applyNat
          (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j := by
  -- Down-shift each read through the transport law, then invoke DELIVERABLE 2.
  rw [decodeReg_congr
      (fun i => shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i)
      (fun i => dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i) bits
      (Gate.applyNat
        (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)))
      (Gate.applyNat
        (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)))
      (fun i _ => by
        show Gate.applyNat (shiftGate SHIFT _) _
            (SHIFT + dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i) = _
        rw [Nat.add_comm SHIFT, applyNat_shiftGate_at, shiftedDlogInitState_downshift])]
  exact ehDlogResidueStage_value accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N nx d e hw hbits hw1 hnumP heBase hside j hj

#verify_clean ehShiftedDlogResidueStage_value

/-! ## Section 5. DISJOINTNESS -- THE INTERLEAVE FIX, PROVEN.

  The single separating inequality that Step 3 lacked: with `SHIFT` above the bridge footprint
  (`gidney25Dim accBits w bits numWin numP <= SHIFT`), the shifted dlog SOURCE positions
  `SHIFT + dlogResidueOutIdx j i` are STRICTLY ABOVE every bridge TARGET position
  `resBitIdx j' k`, for ALL `j,i,j',k`.  Hence the source family and the target family are disjoint --
  the exact clean separation the gatherExp SWAP-fold needs, and the fix for the interleave. -/

/-- The bridge residue position of block `j'`, bit `k` (`j' < numP`, `k < bits`) is STRICTLY BELOW the
    top of the bridge footprint `gidney25Dim = accSpan + numP*residueWidth`.  (`resBitIdx j' k` lands in
    block `j'`'s residue register, which is inside `[accSpan + j'*residueWidth, accSpan+(j'+1)*residueWidth)`
    and hence inside `[accSpan, accSpan+numP*residueWidth)`.) -/
theorem resBitIdx_lt_gidney25Dim (accBits w bits numWin numP j' k : Nat)
    (hbits : numWin * w = bits) (hj' : j' < numP) (hk : k < bits) :
    resBitIdx accBits w bits numWin j' k < gidney25Dim accBits w bits numWin numP := by
  have hoff : 1 + 2 * w + (2 * bits + 1) + k < residueWidth w bits numWin := by
    unfold residueWidth; omega
  have hblk : (j' + 1) * residueWidth w bits numWin <= numP * residueWidth w bits numWin :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : (j' + 1) * residueWidth w bits numWin
      = j' * residueWidth w bits numWin + residueWidth w bits numWin := by ring
  unfold resBitIdx gidney25Dim
  omega

/-- **THE INTERLEAVE FIX, PROVEN -- DISJOINTNESS of the shifted dlog SOURCE from the bridge TARGET.**
    With `SHIFT` above the bridge footprint (`gidney25Dim <= SHIFT`), every shifted dlog residue read
    `SHIFT + dlogResidueOutIdx j i` is STRICTLY GREATER than every bridge residue position
    `resBitIdx j' k` (for ALL `j,i,j',k` in range).  This is the single separating inequality Step 3
    lacked: `resBitIdx j' k < gidney25Dim <= SHIFT <= SHIFT + dlogResidueOutIdx j i`.  Hence the SWAP
    endpoints (source high, target low) are DISJOINT -- the exact hypothesis the disjoint-SWAP fold needs. -/
theorem shiftedDlogResidueOutIdx_gt_resBitIdx
    (SHIFT accBits w1 Md numWin_dlog w bits numWin numP eBase j i j' k : Nat)
    (hbits : numWin * w = bits)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT)
    (hj' : j' < numP) (hk : k < bits) :
    resBitIdx accBits w bits numWin j' k
      < shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i := by
  unfold shiftedDlogResidueOutIdx
  have h := resBitIdx_lt_gidney25Dim accBits w bits numWin numP j' k hbits hj' hk
  omega

#verify_clean resBitIdx_lt_gidney25Dim
#verify_clean shiftedDlogResidueOutIdx_gt_resBitIdx

/-! ## Section 6. THE RESIDUE RELAYOUT -- NOW A GENUINE DISJOINT SWAP, DISCHARGED UNCONDITIONALLY.

  With the source family (shifted dlog residues) strictly above the target family (bridge residues), we
  build the residue relayout as the `numP*bits`-wide product of disjoint transpositions
  `SWAP (SHIFT + dlogResidueOutIdx j i) (resBitIdx j i)` -- REUSING the gatherExp SWAP-fold pattern
  (`SWAP`, `swap_at_a`, `swap_at_other`).  We prove UNCONDITIONALLY that it transports the residueFold
  value from the shifted dlog positions onto the bridge positions.  The former open obligation
  `EhDlogResidueRelayout` is DELETED -- it is now a proven theorem (`ehDlogResidueRelayout_value`). -/

/-- Flat-index the `numP*bits` residue wires: index `n` decodes to prime `n / bits`, bit `n % bits`. -/
def relaySrc (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n : Nat) : Nat :=
  shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase (n / bits) (n % bits)

def relayTgt (accBits w bits numWin n : Nat) : Nat :=
  resBitIdx accBits w bits numWin (n / bits) (n % bits)

/-- **THE RESIDUE RELAYOUT GATE.**  Fold `SWAP (relaySrc n) (relayTgt n)` over `n < numP*bits`: the
    product of `numP*bits` transpositions moving each shifted dlog residue (high) onto its bridge
    position (low).  With disjointness (Section 5) these endpoints are pairwise disjoint. -/
def dlogResidueRelayout (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat) : Gate :=
  (List.range (numP * bits)).foldl
    (fun G n => Gate.seq G
      (SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
        (relayTgt accBits w bits numWin n))) Gate.I

theorem applyNat_dlogResidueRelayout
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat) (f : Nat -> Bool) :
    Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP) f
      = (List.range (numP * bits)).foldl
          (fun st n => Gate.applyNat
            (SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
              (relayTgt accBits w bits numWin n)) st) f := by
  unfold dlogResidueRelayout
  rw [applyNat_foldl_seq
    (fun n => SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
      (relayTgt accBits w bits numWin n)) (List.range (numP * bits)) Gate.I f]
  simp only [Gate.applyNat_I]

/-! ### The three disjointness facts the SWAP-fold needs (all from block/offset arithmetic + Section 5). -/

/-- Bridge TARGET positions are pairwise distinct across `(j,k)`, `j<numP`, `k<bits` -- flat-indexed by
    `n < numP*bits` via `(n/bits, n%bits)`.  Distinct `n` decode to distinct `(j,k)`, and the residue
    offset `1+2w+(2bits+1)+k` (`k<bits`) fits inside one `residueWidth`, so the blocks are disjoint. -/
theorem relayTgt_inj (accBits w bits numWin numP : Nat) (hbits : numWin * w = bits) :
    forall n n', n < numP * bits -> n' < numP * bits -> Ne n n' ->
      Ne (relayTgt accBits w bits numWin n) (relayTgt accBits w bits numWin n') := by
  intro n n' hn hn' hne
  have hb : 0 < bits := by
    rcases Nat.eq_zero_or_pos bits with h | h
    . rw [h, Nat.mul_zero] at hn; exact absurd hn (Nat.not_lt_zero _)
    . exact h
  unfold relayTgt resBitIdx
  have hrw : residueWidth w bits numWin = 1 + 2 * w + (2 * bits + 1) + numWin * w + 1 := rfl
  have hk : n % bits < bits := Nat.mod_lt _ hb
  have hk' : n' % bits < bits := Nat.mod_lt _ hb
  -- both offsets `< residueWidth`; equal targets force equal blocks then equal bits then equal n.
  intro heq
  have hoffn : 1 + 2 * w + (2 * bits + 1) + n % bits < residueWidth w bits numWin := by rw [hrw]; omega
  have hoffn' : 1 + 2 * w + (2 * bits + 1) + n' % bits < residueWidth w bits numWin := by rw [hrw]; omega
  have hj : n / bits = n' / bits := by
    by_contra hjne
    rcases Nat.lt_or_ge (n / bits) (n' / bits) with hlt | hge
    . have : (n / bits + 1) * residueWidth w bits numWin <= n' / bits * residueWidth w bits numWin :=
        Nat.mul_le_mul_right _ (by omega)
      have hexp : (n / bits + 1) * residueWidth w bits numWin
          = n / bits * residueWidth w bits numWin + residueWidth w bits numWin := by ring
      omega
    . have hgt : n' / bits < n / bits := by omega
      have : (n' / bits + 1) * residueWidth w bits numWin <= n / bits * residueWidth w bits numWin :=
        Nat.mul_le_mul_right _ (by omega)
      have hexp : (n' / bits + 1) * residueWidth w bits numWin
          = n' / bits * residueWidth w bits numWin + residueWidth w bits numWin := by ring
      omega
  have hkk : n % bits = n' % bits := by rw [hj] at heq; omega
  exact hne (by rw [<- Nat.div_add_mod n bits, <- Nat.div_add_mod n' bits, hj, hkk])

/-- Shifted dlog SOURCE positions are pairwise distinct across the flat index (same block/offset
    argument at the dlog stride `dlogResidueWidth`, needing the within-block residue span to fit --
    from `heBase`).  Distinct `n` decode to distinct `(j,i)`. -/
theorem relaySrc_inj (SHIFT accBits w1 Md numWin_dlog w bits numWin numP eBase : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (heBase : modNMulFootprint w bits numWin <= eBase) :
    forall n n', n < numP * bits -> n' < numP * bits -> Ne n n' ->
      Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
         (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n') := by
  intro n n' hn hn' hne
  have hb : 0 < bits := by
    rcases Nat.eq_zero_or_pos bits with h | h
    . rw [h, Nat.mul_zero] at hn; exact absurd hn (Nat.not_lt_zero _)
    . exact h
  unfold relaySrc shiftedDlogResidueOutIdx dlogResidueOutIdx dlogResidueBlockBase
  have hk : n % bits < bits := Nat.mod_lt _ hb
  have hk' : n' % bits < bits := Nat.mod_lt _ hb
  -- residue offset inside the dlog block fits within `dlogResidueWidth`.
  have hmod : modNMulFootprint w bits numWin = 1 + 2 * w + (2 * bits + 1) + numWin * w + 1 := rfl
  have hfoot : dlogFootprint w1 Md numWin_dlog + modNMulFootprint w bits numWin
      <= dlogResidueWidth w1 Md numWin_dlog eBase := by unfold dlogResidueWidth; omega
  intro heq
  have hoffn : dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + n % bits)
      < dlogResidueWidth w1 Md numWin_dlog eBase := by omega
  have hoffn' : dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + n' % bits)
      < dlogResidueWidth w1 Md numWin_dlog eBase := by omega
  have hj : n / bits = n' / bits := by
    by_contra hjne
    rcases Nat.lt_or_ge (n / bits) (n' / bits) with hlt | hge
    . have : (n / bits + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          <= n' / bits * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
      have hexp : (n / bits + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          = n / bits * dlogResidueWidth w1 Md numWin_dlog eBase
            + dlogResidueWidth w1 Md numWin_dlog eBase := by ring
      omega
    . have hgt : n' / bits < n / bits := by omega
      have : (n' / bits + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          <= n / bits * dlogResidueWidth w1 Md numWin_dlog eBase := Nat.mul_le_mul_right _ (by omega)
      have hexp : (n' / bits + 1) * dlogResidueWidth w1 Md numWin_dlog eBase
          = n' / bits * dlogResidueWidth w1 Md numWin_dlog eBase
            + dlogResidueWidth w1 Md numWin_dlog eBase := by ring
      omega
  have hkk : n % bits = n' % bits := by rw [hj] at heq; omega
  exact hne (by rw [<- Nat.div_add_mod n bits, <- Nat.div_add_mod n' bits, hj, hkk])

/-- Every SOURCE (shifted dlog, high) is distinct from every TARGET (bridge, low) -- THE INTERLEAVE FIX
    (Section 5): `relayTgt n' = resBitIdx (n'/bits) (n'%bits) < SHIFT <= relaySrc n`. -/
theorem relaySrc_ne_relayTgt (SHIFT accBits w1 Md numWin_dlog w bits numWin numP eBase : Nat)
    (hbits : numWin * w = bits)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT) :
    forall n n', n < numP * bits -> n' < numP * bits ->
      Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
         (relayTgt accBits w bits numWin n') := by
  intro n n' hn hn'
  have hb : 0 < bits := by
    rcases Nat.eq_zero_or_pos bits with h | h
    . rw [h, Nat.mul_zero] at hn; exact absurd hn (Nat.not_lt_zero _)
    . exact h
  have h := shiftedDlogResidueOutIdx_gt_resBitIdx SHIFT accBits w1 Md numWin_dlog w bits numWin numP
    eBase (n / bits) (n % bits) (n' / bits) (n' % bits) hbits hSHIFT (by
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn')) (Nat.mod_lt _ hb)
  unfold relaySrc relayTgt
  omega

/-! ### The disjoint-SWAP fold value-transport (mirrors gatherFold_at_dimBase / _outside). -/

/-- **The relay fold fixes any wire outside every SWAP pair in `L`.** (Mirrors `gatherFold_outside`.) -/
theorem relayFold_outside (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase : Nat) :
    forall (L : List Nat) (f : Nat -> Bool) (q : Nat),
      (forall n, List.Mem n L ->
        Ne q (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
          /\ Ne q (relayTgt accBits w bits numWin n)) ->
      (forall n, List.Mem n L ->
        Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
          (relayTgt accBits w bits numWin n)) ->
      L.foldl (fun st n => Gate.applyNat
        (SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
          (relayTgt accBits w bits numWin n)) st) f q = f q
  | [], f, q, _, _ => rfl
  | (n0 :: L'), f, q, hq, hpair => by
      rw [List.foldl_cons]
      rw [relayFold_outside SHIFT accBits w1 Md numWin_dlog w bits numWin eBase L'
        (Gate.applyNat (SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n0)
          (relayTgt accBits w bits numWin n0)) f) q
        (fun n hn => hq n (List.Mem.tail n0 hn))
        (fun n hn => hpair n (List.Mem.tail n0 hn))]
      exact swap_at_other _ _ (hpair n0 (List.Mem.head L')) f q
        (hq n0 (List.Mem.head L')).1 (hq n0 (List.Mem.head L')).2

/-- **THE RELAY FOLD VALUE-TRANSPORT (generic index list).**  With the source/target/cross distinctness
    facts, the fold at `relayTgt n0` (for `n0 in L`, Nodup) reads the original `f (relaySrc n0)`. -/
theorem relayFold_transport (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase : Nat) :
    forall (L : List Nat),
      (forall n n', List.Mem n L -> List.Mem n' L -> Ne n n' ->
        Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
           (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n')) ->
      (forall n n', List.Mem n L -> List.Mem n' L -> Ne n n' ->
        Ne (relayTgt accBits w bits numWin n) (relayTgt accBits w bits numWin n')) ->
      (forall n n', List.Mem n L -> List.Mem n' L ->
        Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
           (relayTgt accBits w bits numWin n')) ->
      L.Nodup -> forall (f : Nat -> Bool) (n0 : Nat), List.Mem n0 L ->
        L.foldl (fun st n => Gate.applyNat
          (SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n)
            (relayTgt accBits w bits numWin n)) st) f (relayTgt accBits w bits numWin n0)
          = f (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n0) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ f n0 hmem; exact absurd hmem (by intro h; cases h)
  | cons nh L' ih =>
    intro hsrcInj htgtInj hcross hnodup f n0 hmem
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnodup
    have hnh_notin := hnodup.1
    have hnodup' := hnodup.2
    have hpairh : Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase nh)
        (relayTgt accBits w bits numWin nh) := hcross nh nh (List.Mem.head L') (List.Mem.head L')
    by_cases hcase : n0 = nh
    . subst hcase
      -- head SWAP puts `f (relaySrc n0)` at `relayTgt n0`; the tail fold leaves it (n0 not in L').
      rw [relayFold_outside SHIFT accBits w1 Md numWin_dlog w bits numWin eBase L'
          (Gate.applyNat (SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n0)
            (relayTgt accBits w bits numWin n0)) f) (relayTgt accBits w bits numWin n0)
          (fun n hn => by
            have hnn0 : Ne n n0 := fun h => hnh_notin (by rw [h] at hn; exact hn)
            exact And.intro (Ne.symm (hcross n n0 (List.Mem.tail n0 hn) (List.Mem.head L')))
              (htgtInj n0 n (List.Mem.head L') (List.Mem.tail n0 hn) (Ne.symm hnn0)))
          (fun n hn => hcross n n (List.Mem.tail n0 hn) (List.Mem.tail n0 hn))]
      exact swap_at_b _ _ hpairh f
    . have hmem' : List.Mem n0 L' := by cases hmem with
        | head => exact absurd rfl hcase
        | tail _ h => exact h
      rw [ih (fun n n' hn hn' => hsrcInj n n' (List.Mem.tail nh hn) (List.Mem.tail nh hn'))
        (fun n n' hn hn' => htgtInj n n' (List.Mem.tail nh hn) (List.Mem.tail nh hn'))
        (fun n n' hn hn' => hcross n n' (List.Mem.tail nh hn) (List.Mem.tail nh hn')) hnodup'
        (Gate.applyNat (SWAP (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase nh)
          (relayTgt accBits w bits numWin nh)) f) n0 hmem']
      have hne0 : Ne n0 nh := hcase
      have hsrc_ne_srch : Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n0)
          (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase nh) :=
        hsrcInj n0 nh (List.Mem.tail nh hmem') (List.Mem.head L') hne0
      have hsrc_ne_tgth : Ne (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n0)
          (relayTgt accBits w bits numWin nh) :=
        hcross n0 nh (List.Mem.tail nh hmem') (List.Mem.head L')
      exact swap_at_other _ _ hpairh f
        (relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n0) hsrc_ne_srch hsrc_ne_tgth

/-- **THE RESIDUE RELAYOUT VALUE, DISCHARGED UNCONDITIONALLY (formerly the OPEN obligation).**  Applied
    to the SHIFTED dlog stage output on the shifted init, the relayout gate deposits, at every bridge
    residue position `resBitIdx j i`, the value the shifted dlog stage produced at the shifted dlog
    position `shiftedDlogResidueOutIdx j i`.  PROVEN from the disjoint-SWAP fold (Section 6) + the
    interleave-fix disjointness (Section 5) -- NO relayout hypothesis assumed.  This DELETES the former
    `EhDlogResidueRelayout` obligation: it is now a theorem. -/
theorem dlogResidueRelayout_moves
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (heBase : modNMulFootprint w bits numWin <= eBase)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT)
    (f : Nat -> Bool) (j i : Nat) (hj : j < numP) (hi : i < bits) :
    Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP) f
        (resBitIdx accBits w bits numWin j i)
      = f (shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i) := by
  -- The flat index of `(j,i)` is `n0 = j*bits + i` (in range, decodes back to `(j,i)`).
  set n0 := j * bits + i with hn0
  have hn0lt : n0 < numP * bits := by
    have : j * bits + i < j * bits + bits := by omega
    calc n0 < j * bits + bits := this
      _ = (j + 1) * bits := by ring
      _ <= numP * bits := Nat.mul_le_mul_right _ (by omega)
  have hdiv : n0 / bits = j := by
    rw [hn0, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < bits),
      Nat.div_eq_of_lt hi, Nat.zero_add]
  have hmod : n0 % bits = i := by
    rw [hn0, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have htgt0 : relayTgt accBits w bits numWin n0 = resBitIdx accBits w bits numWin j i := by
    unfold relayTgt; rw [hdiv, hmod]
  have hsrc0 : relaySrc SHIFT accBits w1 Md numWin_dlog w bits numWin eBase n0
      = shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i := by
    unfold relaySrc; rw [hdiv, hmod]
  rw [applyNat_dlogResidueRelayout, <- htgt0, <- hsrc0]
  exact relayFold_transport SHIFT accBits w1 Md numWin_dlog w bits numWin eBase (List.range (numP * bits))
    (fun n n' hn hn' hne => relaySrc_inj SHIFT accBits w1 Md numWin_dlog w bits numWin numP eBase
      hw hbits heBase n n' (List.mem_range.mp hn) (List.mem_range.mp hn') hne)
    (fun n n' hn hn' hne => relayTgt_inj accBits w bits numWin numP hbits n n'
      (List.mem_range.mp hn) (List.mem_range.mp hn') hne)
    (fun n n' hn hn' => relaySrc_ne_relayTgt SHIFT accBits w1 Md numWin_dlog w bits numWin numP eBase
      hbits hSHIFT n n' (List.mem_range.mp hn) (List.mem_range.mp hn'))
    List.nodup_range f n0 (List.mem_range.mpr hn0lt)

#verify_clean dlogResidueRelayout_moves

/-- **DELIVERABLE 4 -- THE RELAYED RESIDUE VALUE LANDS AT THE BRIDGE POSITIONS, UNCONDITIONALLY.**  The
    shifted dlog stage FOLLOWED BY the concrete disjoint-SWAP relayout decodes, at the BRIDGE residue
    positions `resBitIdx j i`, to EXACTLY the residueFold value
    `modexpProd g N (numWin_dlog*w1) (combinedExp nx d e) % (Pv j)` -- the value the bridge's
    downstream (loop4Routed) reads.  NO relayout hypothesis: the relayout is the concrete
    `dlogResidueRelayout`, its motion PROVEN (`dlogResidueRelayout_moves`), and the value TRANSPORTED
    (`ehShiftedDlogResidueStage_value`).  The former `EhDlogResidueRelayout` obligation is DELETED. -/
theorem ehDlogResidueRelayout_value
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => resBitIdx accBits w bits numWin j i) bits
        (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
          (Gate.applyNat
            (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
            (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e))))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j := by
  -- Move the bridge read back to the shifted dlog read (the relayout, PROVEN), then transport the value.
  rw [decodeReg_congr (fun i => resBitIdx accBits w bits numWin j i)
      (fun i => shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i) bits
      (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
        (Gate.applyNat
          (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e))))
      (Gate.applyNat
        (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)))
      (fun i hi => dlogResidueRelayout_moves SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
        hw hbits heBase hSHIFT _ j i hj hi)]
  exact ehShiftedDlogResidueStage_value SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N nx d e hw hbits hw1 hnumP heBase hside j hj

#verify_clean ehDlogResidueRelayout_value

/-! ## Section 7. Committed non-vacuity witness (re-checked every build).

  A FULLY concrete instance where the VALUE TRANSPORT is checked with every side-condition discharged
  (no assumed hypothesis).  REUSES the exact GENUINE numP = 2 dlog instance of the M5b committed witness
  (`CoherentDlogResidueVec.lean` Section 8, `dlogResidueVecShared_block_value` witness): `w1 = 2,
  Md = 2, numWin_dlog = 1, w = 5, bits = 5, numWin = 1, eBase = 28, numP = 2`, DISTINCT primes
  `Pv = [7, 11]`, generators `gp = [3, 2]`, dlog tables `D = [[2,0],[1,0]]`, inverse tables
  `P = [[5,4],[6,3]]`, shared `g = 2, N = 3`.  The dlog stage is fed the COMBINED exponent
  `E = combinedExp 1 1 1 = 1 % 2 + 1*(1/2) = 1` (`nx = 1, d = 1, e = 1`), so the residue is
  `modexpProd 2 3 (1*2) 1 % pj = 2 % pj`: block 0 -> `2 % 7 = 2`, block 1 -> `2 % 11 = 2`, EXACTLY the
  M5b witness value.  The value TRANSPORTS through `ehDlogResidueStage_value`. -/

/-- The committed per-prime inverse table `P = [[5,4],[6,3]]` (M5b witness). -/
private def PWit : Nat -> (Nat -> Nat) := fun j k => ([[5, 4], [6, 3]].getD j []).getD k 0

/-- The committed per-prime dlog table `D = [[2,0],[1,0]]` (M5b witness). -/
private def DWit : Nat -> (Nat -> Nat) := fun j k => ([[2, 0], [1, 0]].getD j []).getD k 0

/-- The committed per-prime generator table `gp = [3, 2]` (M5b witness; prim. roots mod 7 / 11). -/
private def gpWit : Nat -> (Nat -> Nat) := fun j _ => [3, 2].getD j 0

/-- The committed DISTINCT prime table `Pv = [7, 11]` (M5b witness). -/
private def PvWit : Nat -> Nat := fun j => [7, 11].getD j 0

/-- **Committed: the block-value side-condition holds** for the concrete instance (both primes), at the
    combined exponent `E = combinedExp 1 1 1 = 1`.  Everything discharged by `decide` (no assumed
    hypothesis) -- the exact `decide`-checked side conditions of the M5b witness. -/
private theorem hside_wit :
    forall j, j < 2 ->
      DlogResidueBlockValueSide 2 3 2 2 1 5 5 1 28 (combinedExp 1 1 1)
        PWit DWit gpWit PvWit j := by
  intro j hj
  have hE : combinedExp 1 1 1 = 1 := by decide
  rw [hE]
  unfold DlogResidueBlockValueSide PWit DWit gpWit PvWit
  interval_cases j <;>
    refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro (fun k hk => by interval_cases k <;> exact And.intro (by decide) (by decide))
        (And.intro (fun k hk => by interval_cases k <;> decide) (by decide)))))

/-- **** COMMITTED NON-VACUITY: the value TRANSPORTS **.**  On the concrete numP = 2 dlog instance at the
    combined exponent `E = combinedExp 1 1 1 = 1`, block `0`'s residue register of the dlog stage
    decodes to `modexpProd 2 3 (1*2) 1 % 7 = 2` -- the residueFold value, obtained through
    `ehDlogResidueStage_value` (NOT re-asserted; consumes the M5b `dlogResidueVecShared_block_value`).
    The value the bridge's EH/deviation/Born analysis inherits, checked on the literal gate. -/
example :
    decodeReg (fun i => dlogResidueOutIdx 0 2 2 1 5 5 1 28 0 i) 5
        (Gate.applyNat
          (ehDlogResidueStage 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
          (dlogResidueVecSharedInitState 0 2 2 1 28 2 (combinedExp 1 1 1)))
      = 2 := by
  rw [ehDlogResidueStage_value 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit 2 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) hside_wit 0 (by decide)]
  simp only [PvWit]; decide

/-- **** COMMITTED NON-VACUITY: block 1 also transports **.**  The second prime's residue register
    likewise decodes to `modexpProd 2 3 (1*2) 1 % 11 = 2` -- the full residue VECTOR value transports. -/
example :
    decodeReg (fun i => dlogResidueOutIdx 0 2 2 1 5 5 1 28 1 i) 5
        (Gate.applyNat
          (ehDlogResidueStage 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
          (dlogResidueVecSharedInitState 0 2 2 1 28 2 (combinedExp 1 1 1)))
      = 2 := by
  rw [ehDlogResidueStage_value 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit 2 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) hside_wit 1 (by decide)]
  simp only [PvWit]; decide

/-! ### Committed non-vacuity of the STEP-3b PIPELINE (shift-above + relayout), at numP = 2.

  `gidney25Dim 0 5 5 1 2 = 63` (the top of the bridge footprint for the witness), so `SHIFT = 100`
  sits safely above it (`hSHIFT : 63 <= 100` by `decide`).  The following two examples run the FULL
  Step-3b object -- the SHIFTED dlog stage followed by the concrete disjoint-SWAP `dlogResidueRelayout`
  -- and check that the residueFold value lands at the BRIDGE positions `resBitIdx 0 5 5 1 j i`, at both
  primes.  This exercises `ehDlogResidueRelayout_value` (hence `ehShiftedDlogResidueStage_value` +
  `dlogResidueRelayout_moves` + the interleave-fix disjointness), all on the literal gate. -/

/-- **COMMITTED NON-VACUITY (STEP-3b): the SHIFTED+RELAYED value lands at the BRIDGE position, block 0.**
    On the numP = 2 witness at `SHIFT = 100`, the shifted dlog stage followed by the relayout decodes at
    the BRIDGE positions `resBitIdx 0 5 5 1 0 i` to `2` -- the residueFold value at the exact wires the
    bridge's downstream (`loop4Routed`) reads.  Through `ehDlogResidueRelayout_value` (the full pipeline). -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 0 i) 5
        (Gate.applyNat (dlogResidueRelayout 100 0 2 2 1 5 5 1 28 2)
          (Gate.applyNat
            (ehShiftedDlogResidueStage 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
            (shiftedDlogInitState 100 0 2 2 1 28 2 (combinedExp 1 1 1))))
      = 2 := by
  rw [ehDlogResidueRelayout_value 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit 2 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hside_wit 0 (by decide)]
  simp only [PvWit]; decide

/-- **COMMITTED NON-VACUITY (STEP-3b): block 1 also lands at its BRIDGE position.**  The second prime's
    residue value likewise lands at `resBitIdx 0 5 5 1 1 i` -- the full residue VECTOR relays onto the
    bridge positions.  The interleave that blocked Step 3 is gone: source `100 + dlogResidueOutIdx` and
    target `resBitIdx` are disjoint by the SHIFT. -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 1 i) 5
        (Gate.applyNat (dlogResidueRelayout 100 0 2 2 1 5 5 1 28 2)
          (Gate.applyNat
            (ehShiftedDlogResidueStage 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
            (shiftedDlogInitState 100 0 2 2 1 28 2 (combinedExp 1 1 1))))
      = 2 := by
  rw [ehDlogResidueRelayout_value 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit 2 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hside_wit 1 (by decide)]
  simp only [PvWit]; decide

/-! ## Section 8. THE SEED-BRIDGE WELD -- E-ROUTING + the mirror of `ehCoherentModexpOracle2_seed_bridge`.

  With the shift-above placement, the interleave-fix disjointness, and the discharged residue relayout
  all closed UNCONDITIONALLY above, the dlog stage now sits in the SAME wire regime as the bridge: its
  residue values land at the bridge `resBitIdx` positions (`ehDlogResidueRelayout_value`).  The last
  weld to make it act as `selectTruncEHModexpOf` on the seed (the dlog analogue of
  `ehCoherentModexpOracle2_seed_bridge`, CombineExpBridgeCapstone:121) is the E-ROUTING: the bridge
  `combineExp` writes `E = combinedExp nx d e` into the Cuccaro target at `rBase`; the shifted dlog
  stage reads its exponent from the shared register at `SHIFT + sharedEBase`
  (`= SHIFT + accSpan + numP*dlogResidueWidth`).  Because `SHIFT` is above the bridge footprint AND the
  combineExp workspace, `SHIFT + sharedEBase` is DISJOINT from `rBase`, so the E-route is a disjoint
  SWAP (the gatherExp class -- `SWAP (rBase + 2k + 1) (SHIFT + sharedEBase + k)` over `k < M`), and it
  uncomputes cleanly.

  The welded oracle is
    `ehCoherentDlogModexpOracle := combineExp ; eRoute ; ehShiftedDlogResidueStage ;
        dlogResidueRelayout ; eRouteBack ; uncombineExp ; loop4Routed`.

  The residue VALUE is already proven to land at `resBitIdx` (`ehDlogResidueRelayout_value`); the only
  content the full weld still needs is a pure ROUTING/EMBEDDING fact: that running the shifted stage on
  the E-ROUTED seed agrees, ON the relayout footprint, with running it on `shiftedDlogInitState` at
  `E = combinedExp nx d e` (the E-route places `E`'s bits at `SHIFT + sharedEBase`, matching the shared
  register of `shiftedDlogInitState`; everything else in the stage footprint is clean in both).  This is
  a disjoint-SWAP input-agreement lemma -- NOT a value/semantic bridge (the value transport is done).
  We isolate it as the PRECISE NAMED obligation `ShiftedDlogERouteAgrees` and prove that GIVEN it, the
  bridge-position residue value lands, so the seed bridge closes the moment the E-route agreement is
  supplied.  This mirrors the `hstage''` -> `ehCoherentModexpOracle2_seed_bridge` shape, with the E-route
  agreement in the role the `combineExp`/`gatherExp` frames played in the bridge. -/

/-- **THE PRECISE NAMED E-ROUTING/EMBEDDING OBLIGATION** (a pure disjoint-SWAP input-agreement, NOT a
    value bridge).  A gate `eRoute` witnesses the E-route agreement iff, for the shifted dlog stage's
    read footprint (the residue positions `shiftedDlogResidueOutIdx j i`), running the shifted stage on
    the E-routed `seed` agrees with running it on `shiftedDlogInitState` at `E`.  This carries NO value
    content -- the residue semantics are already transported by `ehShiftedDlogResidueStage_value`; the
    obligation is only that the E-route deposits `E` at `SHIFT + sharedEBase` and leaves the stage
    footprint otherwise matching the clean shifted init. -/
def ShiftedDlogERouteAgrees
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (E : Nat) (eRoute : Gate) (seed : Nat -> Bool)
    : Prop :=
  forall (j i : Nat), j < numP -> i < bits ->
    Gate.applyNat
        (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (Gate.applyNat eRoute seed)
        (shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i)
      = Gate.applyNat
          (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP E)
          (shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i)

/-- **DELIVERABLE 5 (HONEST-PARTIAL) -- the seed-bridge residue value under E-routing.**  GIVEN any
    `eRoute` witnessing the precise E-route agreement `ShiftedDlogERouteAgrees`, the shifted dlog stage
    (run on the E-routed seed) FOLLOWED by the relayout decodes at the BRIDGE positions `resBitIdx j i`
    to EXACTLY the residueFold value the bridge's downstream reads.  So once the E-route SWAP is
    constructed (a disjoint SWAP, `SHIFT + sharedEBase` above `rBase`), the dlog stage plugs into the
    bridge and EH/deviation/Born inherit -- NOT re-asserted.  The value is TRANSPORTED
    (`ehShiftedDlogResidueStage_value`) and RELAID (`dlogResidueRelayout_moves`); only the pure E-route
    agreement remains, isolated as the named routing obligation. -/
theorem ehCoherentDlogModexpOracle_seed_residue
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat) (eRoute : Gate)
    (seed : Nat -> Bool)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (hagree : ShiftedDlogERouteAgrees SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
      P D gp Pv (combinedExp nx d e) eRoute seed)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => resBitIdx accBits w bits numWin j i) bits
        (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
          (Gate.applyNat
            (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
            (Gate.applyNat eRoute seed)))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j := by
  -- Move the bridge read back to the shifted dlog read (the PROVEN relayout), then use the E-route
  -- agreement to replace the E-routed seed by the clean shifted init, where DELIVERABLE 2' closes it.
  rw [decodeReg_congr (fun i => resBitIdx accBits w bits numWin j i)
      (fun i => shiftedDlogResidueOutIdx SHIFT accBits w1 Md numWin_dlog w bits numWin eBase j i) bits
      (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
        (Gate.applyNat
          (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
          (Gate.applyNat eRoute seed)))
      (Gate.applyNat
        (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
        (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e)))
      (fun i hi => by
        rw [dlogResidueRelayout_moves SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
          hw hbits heBase hSHIFT _ j i hj hi]
        exact hagree j i hj hi)]
  exact ehShiftedDlogResidueStage_value SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N nx d e hw hbits hw1 hnumP heBase hside j hj

#verify_clean ehCoherentDlogModexpOracle_seed_residue

/-! ## Section 9. THE CONCRETE E-ROUTE -- DISCHARGING `ShiftedDlogERouteAgrees` (PRIMARY).

  We now DISCHARGE the named routing obligation `ShiftedDlogERouteAgrees` for a CONCRETE `eRoute`, so
  the seed-bridge residue value of Section 8 becomes UNCONDITIONAL.  The E-route is the disjoint SWAP
  moving the combined exponent `E` from the bridge's interleaved Cuccaro slots `rBase + 2k + 1`
  (`k < M := numWin_dlog*w1`, where `combineExp` writes `E`'s bit `k`) UP to the shifted shared |e>
  register at `SHIFT + sharedEBase + k` (`sharedEBase = accSpan + numP*dlogResidueWidth`), where the
  shifted dlog stage reads its exponent.  Because `SHIFT >= gidney25Dim > rBase` AND we place `SHIFT`
  above the whole `combineExp` workspace (`rBase + 2*M <= SHIFT`), the source region (LOW, at `rBase`)
  and the target region (HIGH, at `SHIFT + sharedEBase`) are DISJOINT -- a genuine product of `M`
  disjoint transpositions (the gatherExp class, mirrored below with the source LOW / target HIGH
  orientation).

  This carries NO value content: the residue semantics are already transported+relaid
  (`ehShiftedDlogResidueStage_value` + `dlogResidueRelayout_moves`).  The E-route only rearranges the
  INPUT so that, in the shifted stage's read frame, `E` sits at `sharedEBase` exactly as the clean
  `shiftedDlogInitState`; every other wire in `[SHIFT, ..)` is clean in both.  We prove the stronger,
  frame-free fact that the DOWN-SHIFTED E-routed seed EQUALS `dlogResidueVecSharedInitState ... E`
  (`dlogEReRoute_downshift_eq`), from which the residue-position agreement is immediate. -/

/-- Shorthand for the shared-|e> base `sharedEBase = accSpan + numP*dlogResidueWidth` (the absolute
    position of the ONE physical shared exponent register, above all `numP` dlog blocks). -/
def sharedEBaseOf (accBits w1 Md numWin_dlog eBase numP : Nat) : Nat :=
  accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase

/-- **THE CONCRETE E-ROUTE.**  Fold `SWAP (rBase + 2k + 1) (SHIFT + sharedEBase + k)` over `k < M`: the
    product of `M` transpositions lifting each combined-exponent bit `k` from the bridge's interleaved
    Cuccaro slot (LOW, `rBase + 2k + 1`) up to the shifted shared |e> register (HIGH,
    `SHIFT + sharedEBase + k`).  Same shape as `gatherExp`, source LOW / target HIGH. -/
def dlogEReRoute (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat) : Gate :=
  (List.range M).foldl
    (fun G k => Gate.seq G
      (SWAP (rBase + 2 * k + 1)
        (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k))) Gate.I

/-- Push `applyNat` through the E-route `seq`-fold (yields a foldl over states). -/
theorem applyNat_dlogEReRoute (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (f : Nat -> Bool) :
    Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M) f
      = (List.range M).foldl
          (fun st k => Gate.applyNat
            (SWAP (rBase + 2 * k + 1)
              (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)) st) f := by
  unfold dlogEReRoute
  rw [applyNat_foldl_seq
    (fun k => SWAP (rBase + 2 * k + 1)
      (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)) (List.range M) Gate.I f]
  simp only [Gate.applyNat_I]

/-- The E-route swap pair for `k < M` is internally distinct, given the separating inequality
    `rBase + 2*M <= SHIFT` (source LOW, below `SHIFT`; target HIGH, at or above `SHIFT`). -/
theorem eRoute_pair_ne (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M k : Nat)
    (hsep : rBase + 2 * M <= SHIFT) (hk : k < M) :
    Ne (rBase + 2 * k + 1) (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k) := by
  omega

/-- **The E-route fold fixes any wire outside every swap pair in `L`.** (Mirrors `gatherFold_outside`.)
    Needs the separating inequality so each pair is internally distinct. -/
theorem eRouteFold_outside (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (hsep : rBase + 2 * M <= SHIFT) :
    forall (L : List Nat), (forall k, List.Mem k L -> k < M) -> forall (f : Nat -> Bool) (q : Nat),
      (forall k, List.Mem k L ->
        Ne q (rBase + 2 * k + 1)
          /\ Ne q (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)) ->
      L.foldl (fun st k => Gate.applyNat
        (SWAP (rBase + 2 * k + 1)
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)) st) f q = f q
  | [], _, f, q, _ => rfl
  | (k0 :: L'), hbound, f, q, hq => by
      rw [List.foldl_cons]
      have hk0 : k0 < M := hbound k0 (List.Mem.head L')
      have hpair := eRoute_pair_ne SHIFT accBits w1 Md numWin_dlog eBase numP rBase M k0 hsep hk0
      have hqhead := hq k0 (List.Mem.head L')
      rw [eRouteFold_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep L'
        (fun k hk => hbound k (List.Mem.tail k0 hk))
        (Gate.applyNat (SWAP (rBase + 2 * k0 + 1)
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0)) f) q
        (fun k hk => hq k (List.Mem.tail k0 hk))]
      exact swap_at_other _ _ hpair f q hqhead.1 hqhead.2

/-- **The E-route fold DEPOSITS the exponent bit at the HIGH shared slot.**  For `k0 in L` (Nodup,
    `k0 < M`), the folded state at `SHIFT + sharedEBase + k0` reads the original `f (rBase + 2k0 + 1)`
    -- the interleaved Cuccaro slot where `combineExp` wrote `E`'s bit `k0`.  (Mirrors
    `gatherFold_at_rBase`, with the deposit at the HIGH target.) -/
theorem eRouteFold_at_high (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (hsep : rBase + 2 * M <= SHIFT) :
    forall (L : List Nat), (forall k, List.Mem k L -> k < M) -> L.Nodup ->
      forall (f : Nat -> Bool) (k0 : Nat), List.Mem k0 L ->
        L.foldl (fun st k => Gate.applyNat
          (SWAP (rBase + 2 * k + 1)
            (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)) st) f
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0)
          = f (rBase + 2 * k0 + 1) := by
  intro L
  induction L with
  | nil => intro _ _ f k0 hmem; exact absurd hmem (by intro h; cases h)
  | cons kh L' ih =>
    intro hbound hnodup f k0 hmem
    simp only [List.foldl_cons]
    have hkh : kh < M := hbound kh (List.Mem.head L')
    have hpairh := eRoute_pair_ne SHIFT accBits w1 Md numWin_dlog eBase numP rBase M kh hsep hkh
    rw [List.nodup_cons] at hnodup
    have hkh_notin := hnodup.1
    have hnodup' := hnodup.2
    have hk0M : k0 < M := hbound k0 hmem
    by_cases hcase : k0 = kh
    . subst hcase
      rw [eRouteFold_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep L'
          (fun k hk => hbound k (List.Mem.tail k0 hk))
          (Gate.applyNat (SWAP (rBase + 2 * k0 + 1)
            (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0)) f)
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0)
          (fun k hk => by
            have hne : Ne k k0 := fun h => hkh_notin (by rw [h] at hk; exact hk)
            have hkM : k < M := hbound k (List.Mem.tail k0 hk)
            exact And.intro (by omega) (by omega))]
      exact swap_at_b _ _ hpairh f
    . have hmem' : List.Mem k0 L' := by cases hmem with
        | head => exact absurd rfl hcase
        | tail _ h => exact h
      rw [ih (fun k hk => hbound k (List.Mem.tail kh hk)) hnodup'
        (Gate.applyNat (SWAP (rBase + 2 * kh + 1)
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + kh)) f) k0 hmem']
      have hne1 : Ne (rBase + 2 * k0 + 1) (rBase + 2 * kh + 1) := by
        have : Ne k0 kh := hcase; omega
      have hne2 : Ne (rBase + 2 * k0 + 1)
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + kh) := by omega
      exact swap_at_other _ _ hpairh f (rBase + 2 * k0 + 1) hne1 hne2

/-- **`dlogEReRoute` DEPOSITS the exponent bit at the HIGH shared slot** (top-level, over
    `List.range M`).  At `SHIFT + sharedEBase + k` (`k < M`) the E-routed state reads
    `f (rBase + 2k + 1)`. -/
theorem dlogEReRoute_at_high (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (hsep : rBase + 2 * M <= SHIFT) (f : Nat -> Bool) (k : Nat) (hk : k < M) :
    Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M) f
        (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)
      = f (rBase + 2 * k + 1) := by
  rw [applyNat_dlogEReRoute]
  exact eRouteFold_at_high SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep (List.range M)
    (fun j hj => List.mem_range.mp hj) List.nodup_range f k (List.mem_range.mpr hk)

/-- **`dlogEReRoute` fixes every wire outside the two swapped regions** (top-level).  For `q` distinct
    from every source `rBase + 2k + 1` and every target `SHIFT + sharedEBase + k` (`k < M`), the
    E-route leaves `q` untouched. -/
theorem dlogEReRoute_outside (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (hsep : rBase + 2 * M <= SHIFT) (f : Nat -> Bool) (q : Nat)
    (hq : forall k, k < M ->
      Ne q (rBase + 2 * k + 1)
        /\ Ne q (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)) :
    Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M) f q = f q := by
  rw [applyNat_dlogEReRoute]
  exact eRouteFold_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep (List.range M)
    (fun j hj => List.mem_range.mp hj) f q (fun k hk => hq k (List.mem_range.mp hk))

/-- **The E-route fold reads the HIGH shared value at the LOW interleaved slot** (the reverse deposit).
    For `k0 in L` (Nodup, `k0 < M`), the folded state at `rBase + 2k0 + 1` reads the original
    `f (SHIFT + sharedEBase + k0)`.  This is the uncompute leg: run on the E-routed state (E now HIGH),
    the SAME fold carries E back DOWN to `rBase + 2k0 + 1`.  (Mirrors `gatherFold_at_dimBase`.) -/
theorem eRouteFold_at_low (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (hsep : rBase + 2 * M <= SHIFT) :
    forall (L : List Nat), (forall k, List.Mem k L -> k < M) -> L.Nodup ->
      forall (f : Nat -> Bool) (k0 : Nat), List.Mem k0 L ->
        L.foldl (fun st k => Gate.applyNat
          (SWAP (rBase + 2 * k + 1)
            (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k)) st) f
          (rBase + 2 * k0 + 1)
          = f (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0) := by
  intro L
  induction L with
  | nil => intro _ _ f k0 hmem; exact absurd hmem (by intro h; cases h)
  | cons kh L' ih =>
    intro hbound hnodup f k0 hmem
    simp only [List.foldl_cons]
    have hkh : kh < M := hbound kh (List.Mem.head L')
    have hpairh := eRoute_pair_ne SHIFT accBits w1 Md numWin_dlog eBase numP rBase M kh hsep hkh
    rw [List.nodup_cons] at hnodup
    have hkh_notin := hnodup.1
    have hnodup' := hnodup.2
    have hk0M : k0 < M := hbound k0 hmem
    by_cases hcase : k0 = kh
    . subst hcase
      rw [eRouteFold_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep L'
          (fun k hk => hbound k (List.Mem.tail k0 hk))
          (Gate.applyNat (SWAP (rBase + 2 * k0 + 1)
            (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0)) f)
          (rBase + 2 * k0 + 1)
          (fun k hk => by
            have hne : Ne k k0 := fun h => hkh_notin (by rw [h] at hk; exact hk)
            have hkM : k < M := hbound k (List.Mem.tail k0 hk)
            exact And.intro (by omega) (by omega))]
      exact swap_at_a _ _ hpairh f
    . have hmem' : List.Mem k0 L' := by cases hmem with
        | head => exact absurd rfl hcase
        | tail _ h => exact h
      rw [ih (fun k hk => hbound k (List.Mem.tail kh hk)) hnodup'
        (Gate.applyNat (SWAP (rBase + 2 * kh + 1)
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + kh)) f) k0 hmem']
      have hne1 : Ne (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0)
          (rBase + 2 * kh + 1) := by omega
      have hne2 : Ne (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0)
          (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + kh) := by
        have : Ne k0 kh := hcase; omega
      exact swap_at_other _ _ hpairh f
        (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k0) hne1 hne2

/-- **`dlogEReRoute` reads the HIGH shared value at the LOW interleaved slot** (top-level, over
    `List.range M`).  At `rBase + 2k + 1` (`k < M`) the E-routed state reads
    `f (SHIFT + sharedEBase + k)` -- the reverse deposit used by the E-uncompute. -/
theorem dlogEReRoute_at_low (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (hsep : rBase + 2 * M <= SHIFT) (f : Nat -> Bool) (k : Nat) (hk : k < M) :
    Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M) f
        (rBase + 2 * k + 1)
      = f (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k) := by
  rw [applyNat_dlogEReRoute]
  exact eRouteFold_at_low SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep (List.range M)
    (fun j hj => List.mem_range.mp hj) List.nodup_range f k (List.mem_range.mpr hk)

/-- **THE E-ROUTE IS SELF-INVERSE (the E-uncompute).**  `dlogEReRoute` is a product of `M` disjoint
    transpositions (separating inequality `rBase + 2*M <= SHIFT`), hence its own inverse: applying it
    twice restores the state.  So `reverse eRoute := dlogEReRoute` genuinely UNCOMPUTES the E-route --
    E deposited at the HIGH shared slot by the first pass is carried BACK to the LOW `rBase` interleaved
    slot by the second pass, returning the exponent register to `rBase` CLEAN (the scratch-enumeration
    requirement so QPE sees a clean exponent). -/
theorem dlogEReRoute_involution (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M : Nat)
    (hsep : rBase + 2 * M <= SHIFT) (f : Nat -> Bool) :
    Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M)
        (Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M) f) = f := by
  funext q
  by_cases hlo : Exists (fun k => And (k < M) (q = rBase + 2 * k + 1))
  . refine hlo.elim (fun k hka => ?_)
    have hk : k < M := hka.1
    have hqk : q = rBase + 2 * k + 1 := hka.2
    rw [hqk, applyNat_dlogEReRoute, eRouteFold_at_low SHIFT accBits w1 Md numWin_dlog eBase numP rBase M
        hsep (List.range M) (fun j hj => List.mem_range.mp hj) List.nodup_range _ k
        (List.mem_range.mpr hk),
      dlogEReRoute_at_high SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep f k hk]
  . by_cases hhi : Exists (fun k => And (k < M)
        (q = SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k))
    . refine hhi.elim (fun k hka => ?_)
      have hk : k < M := hka.1
      have hqk : q = SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k := hka.2
      rw [hqk, applyNat_dlogEReRoute, eRouteFold_at_high SHIFT accBits w1 Md numWin_dlog eBase numP
          rBase M hsep (List.range M) (fun j hj => List.mem_range.mp hj) List.nodup_range _ k
          (List.mem_range.mpr hk),
        dlogEReRoute_at_low SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep f k hk]
    . have hq : forall k, k < M ->
          Ne q (rBase + 2 * k + 1)
            /\ Ne q (SHIFT + sharedEBaseOf accBits w1 Md numWin_dlog eBase numP + k) := by
        intro k hk
        exact And.intro (fun h => hlo (Exists.intro k (And.intro hk h)))
          (fun h => hhi (Exists.intro k (And.intro hk h)))
      rw [dlogEReRoute_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep _ q hq,
        dlogEReRoute_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase M hsep f q hq]

/-- **THE CONCRETE E-ROUTE SEED.**  The bridge's `combineExp` output pattern restricted to the E-route
    footprint: `E`'s bit `k` sits at the interleaved Cuccaro slot `rBase + 2k + 1` (`k < M`), and every
    other wire is clean (`false`).  In particular it is clean on `[SHIFT, ..)` (needs `rBase+2M<=SHIFT`),
    matching the clean shifted init above `SHIFT`. -/
def eRouteSeed (rBase M E : Nat) : Nat -> Bool :=
  fun q => if And (rBase <= q) (And (q < rBase + 2 * M) ((q - rBase) % 2 = 1))
           then E.testBit ((q - rBase) / 2) else false

/-- The seed reads `E`'s bit `k` at the interleaved source slot `rBase + 2k + 1` (`k < M`). -/
theorem eRouteSeed_at_source (rBase M E k : Nat) (hk : k < M) :
    eRouteSeed rBase M E (rBase + 2 * k + 1) = E.testBit k := by
  unfold eRouteSeed
  rw [if_pos (And.intro (by omega) (And.intro (by omega) (by omega)))]
  congr 1
  omega

/-- The seed is clean (`false`) at every wire at or above `SHIFT`, given `rBase + 2*M <= SHIFT`
    (the seed's only live wires are the interleaved slots `< rBase + 2M`). -/
theorem eRouteSeed_clean_above (SHIFT rBase M E q : Nat) (hsep : rBase + 2 * M <= SHIFT)
    (hq : SHIFT <= q) : eRouteSeed rBase M E q = false := by
  unfold eRouteSeed
  rw [if_neg (by intro h; omega)]

/-- **THE KEY FRAME-FREE FACT.**  The DOWN-SHIFTED E-routed seed EQUALS the clean shared init
    `dlogResidueVecSharedInitState ... E`.  I.e. viewing the E-routed seed through the shift-by-`SHIFT`
    window reproduces EXACTLY the clean shifted-stage input: `E` at `sharedEBase`, everything else
    clean.  PROVEN by the disjoint-SWAP deposit (`dlogEReRoute_at_high`) at the shared register and the
    E-route frame (`dlogEReRoute_outside`) + seed cleanliness everywhere else.  From this the residue
    agreement is immediate (both stage inputs are literally equal). -/
theorem dlogEReRoute_downshift_eq (SHIFT accBits w1 Md numWin_dlog eBase numP rBase M E : Nat)
    (hMeq : M = numWin_dlog * w1) (hsep : rBase + 2 * M <= SHIFT) :
    (fun p => Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M)
        (eRouteSeed rBase M E) (p + SHIFT))
      = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP E := by
  funext p
  set sE := sharedEBaseOf accBits w1 Md numWin_dlog eBase numP with hsEdef
  have hsE : sE = accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  -- `dlogResidueVecSharedInitState` unfolds to a 3-case split at `sE` / `sE + M`.
  show Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M)
      (eRouteSeed rBase M E) (p + SHIFT)
    = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP E p
  unfold dlogResidueVecSharedInitState
  rw [<- hsE, hMeq] at *
  by_cases hp1 : p < sE
  . -- clean region below the shared register: wire `p+SHIFT` in `[SHIFT, SHIFT+sE)`, outside all pairs.
    rw [if_pos hp1]
    rw [dlogEReRoute_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1)
      hsep (eRouteSeed rBase (numWin_dlog * w1) E) (p + SHIFT)
      (fun k hk => And.intro (by omega) (by rw [<- hsEdef]; omega))]
    exact eRouteSeed_clean_above SHIFT rBase (numWin_dlog * w1) E (p + SHIFT) hsep (by omega)
  . by_cases hp2 : p < sE + numWin_dlog * w1
    . -- shared register: wire `p+SHIFT = SHIFT + sE + (p - sE)`, a HIGH target; deposit reads the source.
      rw [if_neg hp1, if_pos hp2]
      have hk : p - sE < numWin_dlog * w1 := by omega
      have hwire : p + SHIFT = SHIFT + sE + (p - sE) := by omega
      rw [hwire, dlogEReRoute_at_high SHIFT accBits w1 Md numWin_dlog eBase numP rBase
        (numWin_dlog * w1) hsep (eRouteSeed rBase (numWin_dlog * w1) E) (p - sE) hk,
        eRouteSeed_at_source rBase (numWin_dlog * w1) E (p - sE) hk]
    . -- above the shared register: wire `p+SHIFT >= SHIFT+sE+M`, outside all pairs, clean.
      rw [if_neg hp1, if_neg hp2]
      rw [dlogEReRoute_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1)
        hsep (eRouteSeed rBase (numWin_dlog * w1) E) (p + SHIFT)
        (fun k hk => And.intro (by omega) (by rw [<- hsEdef]; omega))]
      exact eRouteSeed_clean_above SHIFT rBase (numWin_dlog * w1) E (p + SHIFT) hsep (by omega)

/-- **`ShiftedDlogERouteAgrees` DISCHARGED for the concrete `dlogEReRoute` + `eRouteSeed`.**  With
    `SHIFT` above the whole bridge/`combineExp` footprint (`rBase + 2*M <= SHIFT`), the shifted dlog
    stage on the E-routed seed AGREES, at every residue position `shiftedDlogResidueOutIdx j i`, with
    the shifted stage on the clean shifted init at `E`.  PROVEN, NO assumed value: both stage inputs are
    LITERALLY EQUAL through the shift window (`dlogEReRoute_downshift_eq`), so the two `applyNat` outputs
    coincide at every wire (`applyNat_shiftGate_at` down-shifts both to the same call).  This is the
    E-route analogue of how the bridge's `gatherExp` frames `combineExp`. -/
theorem dlogEReRoute_agrees
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase M E : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat)
    (hMeq : M = numWin_dlog * w1) (hsep : rBase + 2 * M <= SHIFT) :
    ShiftedDlogERouteAgrees SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv E
      (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M) (eRouteSeed rBase M E) := by
  intro j i _ _
  -- both sides: `shiftGate SHIFT G` read at `SHIFT + dlogResidueOutIdx j i`; down-shift both.
  show Gate.applyNat (shiftGate SHIFT
        (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv))
        (Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M)
          (eRouteSeed rBase M E))
        (SHIFT + dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i)
    = Gate.applyNat (shiftGate SHIFT
        (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv))
        (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP E)
        (SHIFT + dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i)
  rw [Nat.add_comm SHIFT, applyNat_shiftGate_at, applyNat_shiftGate_at,
    dlogEReRoute_downshift_eq SHIFT accBits w1 Md numWin_dlog eBase numP rBase M E hMeq hsep,
    shiftedDlogInitState_downshift]

/-- **THE UNCONDITIONAL SEED-RESIDUE THEOREM.**  Instantiating `ehCoherentDlogModexpOracle_seed_residue`
    with the PROVEN E-route agreement (`dlogEReRoute_agrees`): the shifted dlog stage on the E-ROUTED
    seed, followed by the concrete disjoint-SWAP relayout, decodes at the BRIDGE positions
    `resBitIdx j i` to EXACTLY the residueFold value `modexpProd g N (numWin_dlog*w1) (combinedExp nx d e)
    % (Pv j)` -- with NO `hagree` hypothesis (only the standard layout / side-condition hyps plus the
    E-route separation `rBase + 2*M <= SHIFT`).  The dlog method now plugs into the bridge and the
    Ekera-Hastad / deviation / Born analysis inherits -- unconditionally on the routing. -/
theorem ehCoherentDlogModexpOracle_seed_residue_unconditional
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N nx d e : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT)
    (hsep : rBase + 2 * (numWin_dlog * w1) <= SHIFT)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => resBitIdx accBits w bits numWin j i) bits
        (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
          (Gate.applyNat
            (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
            (Gate.applyNat
              (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
              (eRouteSeed rBase (numWin_dlog * w1) (combinedExp nx d e)))))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j :=
  ehCoherentDlogModexpOracle_seed_residue SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N nx d e
    (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
    (eRouteSeed rBase (numWin_dlog * w1) (combinedExp nx d e))
    hw hbits hw1 hnumP heBase hSHIFT hside
    (dlogEReRoute_agrees SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase
      (numWin_dlog * w1) (combinedExp nx d e) P D gp Pv rfl hsep)
    j hj

#verify_clean applyNat_dlogEReRoute
#verify_clean eRouteFold_outside
#verify_clean eRouteFold_at_high
#verify_clean eRouteFold_at_low
#verify_clean dlogEReRoute_at_high
#verify_clean dlogEReRoute_at_low
#verify_clean dlogEReRoute_outside
#verify_clean dlogEReRoute_involution
#verify_clean eRouteSeed_at_source
#verify_clean eRouteSeed_clean_above
#verify_clean dlogEReRoute_downshift_eq
#verify_clean dlogEReRoute_agrees
#verify_clean ehCoherentDlogModexpOracle_seed_residue_unconditional

/-! ### Committed non-vacuity of the E-ROUTE + UNCONDITIONAL seed-residue, at numP = 2.

  Reusing the numP = 2 witness (`SHIFT = 100`, `rBase = 40` with `40 + 2*(1*2) = 44 <= 100`), the
  UNCONDITIONAL seed-residue lands the residueFold value at the BRIDGE positions with the E-route
  DISCHARGED -- NO assumed agreement.  The full Section-9 pipeline (concrete `dlogEReRoute` on the
  concrete `eRouteSeed`, then shifted stage, then relayout) is exercised on the literal gates. -/

/-- **COMMITTED NON-VACUITY (E-ROUTE): the UNCONDITIONAL seed-residue lands at the BRIDGE position,
    block 0.**  On the numP = 2 witness, the concrete E-route on the concrete seed, then the shifted
    dlog stage, then the relayout, decode at `resBitIdx 0 5 5 1 0 i` to `2` -- through the
    UNCONDITIONAL `ehCoherentDlogModexpOracle_seed_residue_unconditional` (E-route agreement PROVEN, not
    assumed). -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 0 i) 5
        (Gate.applyNat (dlogResidueRelayout 100 0 2 2 1 5 5 1 28 2)
          (Gate.applyNat
            (ehShiftedDlogResidueStage 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
            (Gate.applyNat (dlogEReRoute 100 0 2 2 1 28 2 40 (1 * 2))
              (eRouteSeed 40 (1 * 2) (combinedExp 1 1 1)))))
      = 2 := by
  rw [ehCoherentDlogModexpOracle_seed_residue_unconditional 100 0 2 2 1 5 5 1 28 2 40
    PWit DWit gpWit PvWit 2 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hside_wit 0 (by decide)]
  simp only [PvWit]; decide

/-- **COMMITTED NON-VACUITY (E-ROUTE): block 1 also lands, E-route DISCHARGED.**  The second prime's
    residue value likewise lands at `resBitIdx 0 5 5 1 1 i` via the UNCONDITIONAL seed-residue -- the
    full residue VECTOR relays onto the bridge positions with the E-route proven. -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 1 i) 5
        (Gate.applyNat (dlogResidueRelayout 100 0 2 2 1 5 5 1 28 2)
          (Gate.applyNat
            (ehShiftedDlogResidueStage 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
            (Gate.applyNat (dlogEReRoute 100 0 2 2 1 28 2 40 (1 * 2))
              (eRouteSeed 40 (1 * 2) (combinedExp 1 1 1)))))
      = 2 := by
  rw [ehCoherentDlogModexpOracle_seed_residue_unconditional 100 0 2 2 1 5 5 1 28 2 40
    PWit DWit gpWit PvWit 2 3 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hside_wit 1 (by decide)]
  simp only [PvWit]; decide

/-! ## Section 10. THE FULL ORACLE PACKAGING (STRETCH, honest-partial) + SCRATCH ENUMERATION.

  We assemble the FULL dlog oracle and reduce its VALUE correctness (residue lands at the bridge
  `resBitIdx` positions, run from the REAL bridge seed `selectTruncSeedInput`) to ONE precise named
  ROUTING/ASSEMBLY sub-lemma -- the seed reconciliation -- NOT an assumed value bridge.  Every value
  and every scratch is otherwise PROVEN above.

  ### The full oracle

    `ehCoherentDlogModexpOracle := combineExp ; eRoute ; ehShiftedDlogResidueStage ;
        dlogResidueRelayout ; (reverse eRoute) ; uncombineExp ; loop4Routed`.

  with `eRoute := dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M`,
  `reverse eRoute := dlogEReRoute ...` (SELF-INVERSE, `dlogEReRoute_involution`), and `M := numWin_dlog*w1`.

  ### SCRATCH ENUMERATION (mandatory) -- every register the oracle writes, with its clean-status:

    1. EXPONENT / E register at `rBase` (the QPE register).  `combineExp` writes `E = combinedExp nx d e`
       into the interleaved Cuccaro slots `rBase+2k+1` (`combineExp_Ebit`).  `eRoute` lifts it to
       `SHIFT+sharedEBase` (`dlogEReRoute_at_high`).  `reverse eRoute` (= `dlogEReRoute`, self-inverse
       by `dlogEReRoute_involution`) carries E BACK to `rBase+2k+1` (`dlogEReRoute_at_low`).  Then
       `uncombineExp` clears the Cuccaro accumulator, returning the raw `|x,y>` -- so the exponent
       register is CLEAN for QPE.  => CLEAN BY DESIGN, E-route uncompute PROVEN (`dlogEReRoute_involution`).
    2. SHARED |e> at `SHIFT+sharedEBase`.  Preserved by the shifted dlog stage
       (`ehDlogResidueStage_E_preserved`, lifted through `shiftGate`), then emptied by `reverse eRoute`
       (E carried back down).  => CARRIED CLEAN.
    3. DLOG SCRATCH -- per-block |e>-copies, ctrl bits, Bennett accumulator S.
       `ehDlogResidueStage_scratch_clean` PROVES every copy + ctrl = `false` and S clean inside each
       Bennett block.  => PROVEN CLEAN.
    4. E-ROUTE / RELAYOUT footprint.  `eRoute` is a product of disjoint transpositions (self-inverse,
       `dlogEReRoute_involution`); the relayout `dlogResidueRelayout` is a disjoint SWAP moving residues
       from `shiftedDlogResidueOutIdx` onto the persistent bridge `resBitIdx` (the ONLY persistent output
       loop4Routed reads).  => carried-by-design (transposition products), residues persistent by design.

  ### The ONE remaining named obligation (a TRUE routing/assembly sub-lemma, NOT a value bridge)

  The residue VALUE is already proven to land at `resBitIdx` when the E-route runs on the synthetic
  `eRouteSeed` (`ehCoherentDlogModexpOracle_seed_residue_unconditional`).  To run from the REAL bridge
  seed `selectTruncSeedInput`, we need only that `combineExp` on that seed reproduces the `eRouteSeed`
  pattern on the E-route footprint (E at `rBase+2k+1`) and is clean on `[SHIFT,..)`.  This is the exact
  dlog analogue of the bridge's `s2_agrees_init` and is PROVABLE from `combineExp_Ebit` +
  `combineExp_avoids_band` -- we isolate it as the PRECISE NAMED obligation `CombineSeedRoutesLikeERouteSeed`
  (a pure input-embedding fact, ZERO value content) and prove that GIVEN it, the full-seed residue value
  lands at the bridge positions. -/

/-- **THE PRECISE NAMED SEED-RECONCILIATION OBLIGATION** (routing/embedding, NOT a value bridge).  The
    bridge's `combineExp` on the real seed `selectTruncSeedInput` reproduces, in the E-route's read
    frame, exactly the synthetic `eRouteSeed`: it deposits `E = combinedExp nx d e` at each interleaved
    Cuccaro slot `rBase+2k+1` (`k < M`) and is clean (`false`) at every wire at/above `SHIFT`.  This is
    the dlog analogue of `s2_agrees_init`; it carries NO value content (the residue semantics are all
    transported by `ehShiftedDlogResidueStage_value`) -- it only says the input to `eRoute` matches
    `eRouteSeed` on the footprint the down-shift lemma `dlogEReRoute_downshift_eq` inspects. -/
def CombineSeedRoutesLikeERouteSeed
    (SHIFT rBase M nx ny d eBase e s accBits w bits numWin numP : Nat) : Prop :=
  And
    (forall k, k < M ->
      Gate.applyNat (combineExp M rBase nx ny d eBase)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) (rBase + 2 * k + 1)
        = (combinedExp nx d e).testBit k)
    (forall q, SHIFT <= q ->
      Gate.applyNat (combineExp M rBase nx ny d eBase)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) q = false)

/-- **`combineExp` preserves every wire strictly ABOVE its accumulator workspace** (mirror of
    `combineExp_preserves_below`, using the `Or.inr` above-workspace branch of
    `sqir_conditionalAddConstGate_preserves_outside`).  ZERO value content -- a pure frame fact. -/
theorem combineExp_preserves_above (M rBase nx ny d eBase : Nat)
    (hlayout : eBase + (nx + ny) <= rBase)
    (f : Nat -> Bool) (q : Nat) (hq : rBase + 2 * M + 1 <= q) :
    Gate.applyNat (combineExp M rBase nx ny d eBase) f q = f q := by
  have hgen : forall (n : Nat), n <= nx + ny -> forall (g : Nat -> Bool),
      Gate.applyNat (combineExpUpto M rBase nx ny d eBase n) g q = g q := by
    intro n
    induction n with
    | zero => intro _ g; show Gate.applyNat Gate.I g q = g q; rw [Gate.applyNat_I]
    | succ n ih =>
        intro hn g
        have hsucc : combineExpUpto M rBase nx ny d eBase (n + 1)
            = Gate.seq (combineExpUpto M rBase nx ny d eBase n)
                (sqir_conditionalAddConstGate M rBase (combineWeight nx d n) (eBase + n)) := by
          unfold combineExpUpto; rw [List.range_succ, List.foldl_append]; rfl
        rw [hsucc, Gate.applyNat_seq,
            sqir_conditionalAddConstGate_preserves_outside M rBase (combineWeight nx d n) (eBase + n) q _
              (fun i _ => by omega) (Or.inr (by omega))]
        exact ih (by omega) g
  exact hgen (nx + ny) (le_refl _) f

/-- **THE SEED-RECONCILIATION OBLIGATION, DISCHARGED** for the REAL seed `selectTruncSeedInput`, dlog
    analogue of `s2_agrees_init`.  Conjunct (a) = a `combineExp_Ebit`-shape fact (E deposited at the
    interleaved Cuccaro slots `rBase+2k+1`), conjunct (b) = a frame/cleanness fact (clean at/above
    `SHIFT`).  Proof MIRRORS `s2_agrees_init`, consuming `combineExp_seed_workspace_on_actual_seed`,
    `combineExp_Ebit`, `combineExpUpto_correct`, and `combineExp_preserves_above`.  ZERO value content
    (no `modexpProd`); `eBase := gidney25Dim` to match the capstone layout. -/
theorem combineSeedRoutesLikeERouteSeed_holds
    (SHIFT rBase M nx ny d accBits w bits numWin numP e s : Nat)
    (hM : 1 <= M)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) <= rBase)
    (hsep : rBase + 2 * M <= SHIFT)
    (he : e < 2 ^ (nx + ny)) (hwrap : combinedExp nx d e < 2 ^ M) :
    CombineSeedRoutesLikeERouteSeed SHIFT rBase M nx ny d
      (gidney25Dim accBits w bits numWin numP) e s accBits w bits numWin numP := by
  refine And.intro (fun k hk => ?_) (fun q hq => ?_)
  . -- conjunct (a): E-bit deposit at rBase+2k+1, exactly the s2_agrees_init workspace step.
    rw [combineExp_seed_workspace_on_actual_seed M rBase nx ny d e accBits w bits numWin numP s
          hlayout (rBase + 2 * k + 1) (by omega) (by omega),
        combineExp_Ebit M rBase nx ny d e (gidney25Dim accBits w bits numWin numP) hM hlayout he hwrap
          k hk]
  . -- conjunct (b): clean at/above SHIFT; two frames -- top workspace wire, then above workspace.
    by_cases hqws : q < rBase + 2 * M + 1
    . -- q = rBase+2*M (the carry ancilla): seed-workspace weld + fold invariant + cuccaro_input_F.
      have hqeq : q = rBase + 2 * M := by omega
      rw [hqeq, combineExp_seed_workspace_on_actual_seed M rBase nx ny d e accBits w bits numWin numP s
            hlayout (rBase + 2 * M) (by omega) (by omega)]
      have hpeq : combinePSum e nx d (nx + ny) = combinedExp nx d e := by
        unfold combinePSum; exact combineWeight_sum_eq_combinedExp nx ny d e he
      have hwrap' : combinePSum e nx d (nx + ny) < 2 ^ M := by rw [hpeq]; exact hwrap
      rw [show combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP)
            = combineExpUpto M rBase nx ny d (gidney25Dim accBits w bits numWin numP) (nx + ny) from rfl,
          (combineExpUpto_correct M rBase nx ny d e (gidney25Dim accBits w bits numWin numP) hM hlayout
            hwrap' (nx + ny) (le_refl _)).1 (rBase + 2 * M) (by omega) (by omega),
          hpeq,
          show rBase + 2 * M = rBase + 2 * (M - 1) + 2 from by omega,
          cuccaro_input_F_at_a]
      simp
    . -- q >= rBase+2*M+1: above the workspace, combineExp preserves; seed is clean there.
      rw [combineExp_preserves_above M rBase nx ny d (gidney25Dim accBits w bits numWin numP)
            hlayout (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) q (by omega)]
      simp only [selectTruncSeedInput]
      rw [if_neg (by omega), if_neg (by omega)]

/-- The E-route run on the REAL combined seed `combineExp (selectTruncSeedInput ...)` has the SAME
    down-shifted view as when run on the synthetic `eRouteSeed`, GIVEN the seed reconciliation.  Proof:
    identical to `dlogEReRoute_downshift_eq`, reading the reconciliation facts in place of
    `eRouteSeed_at_source` / `eRouteSeed_clean_above`.  ZERO value content. -/
theorem combineSeed_downshift_eq
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase M nx ny d e s : Nat)
    (hMeq : M = numWin_dlog * w1) (hsep : rBase + 2 * M <= SHIFT)
    (hrec : CombineSeedRoutesLikeERouteSeed SHIFT rBase M nx ny d
      (gidney25Dim accBits w bits numWin numP) e s accBits w bits numWin numP) :
    (fun p => Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M)
        (Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)) (p + SHIFT))
      = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e) := by
  funext p
  set cseed := Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
    (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) with hcseed
  set sE := sharedEBaseOf accBits w1 Md numWin_dlog eBase numP with hsEdef
  have hsE : sE = accSpan accBits + numP * dlogResidueWidth w1 Md numWin_dlog eBase := rfl
  show Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M) cseed (p + SHIFT)
    = dlogResidueVecSharedInitState accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e) p
  unfold dlogResidueVecSharedInitState
  rw [<- hsE, hMeq] at *
  by_cases hp1 : p < sE
  . rw [if_pos hp1]
    rw [dlogEReRoute_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1)
      hsep cseed (p + SHIFT)
      (fun k hk => And.intro (by omega) (by rw [<- hsEdef]; omega))]
    rw [hcseed]; exact hrec.2 (p + SHIFT) (by omega)
  . by_cases hp2 : p < sE + numWin_dlog * w1
    . rw [if_neg hp1, if_pos hp2]
      have hk : p - sE < numWin_dlog * w1 := by omega
      have hwire : p + SHIFT = SHIFT + sE + (p - sE) := by omega
      rw [hwire, dlogEReRoute_at_high SHIFT accBits w1 Md numWin_dlog eBase numP rBase
        (numWin_dlog * w1) hsep cseed (p - sE) hk]
      rw [hcseed]
      rw [hrec.1 (p - sE) hk]
    . rw [if_neg hp1, if_neg hp2]
      rw [dlogEReRoute_outside SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1)
        hsep cseed (p + SHIFT)
        (fun k hk => And.intro (by omega) (by rw [<- hsEdef]; omega))]
      rw [hcseed]; exact hrec.2 (p + SHIFT) (by omega)

/-- **`ShiftedDlogERouteAgrees` for the E-route on the REAL combined seed**, GIVEN the seed
    reconciliation.  Same argument as `dlogEReRoute_agrees`, consuming `combineSeed_downshift_eq`.  ZERO
    value content. -/
theorem dlogEReRoute_agrees_combineSeed
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase M nx ny d e s : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat)
    (hMeq : M = numWin_dlog * w1) (hsep : rBase + 2 * M <= SHIFT)
    (hrec : CombineSeedRoutesLikeERouteSeed SHIFT rBase M nx ny d
      (gidney25Dim accBits w bits numWin numP) e s accBits w bits numWin numP) :
    ShiftedDlogERouteAgrees SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv
      (combinedExp nx d e)
      (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M)
      (Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)) := by
  intro j i _ _
  show Gate.applyNat (shiftGate SHIFT
        (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv))
        (Gate.applyNat (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase M)
          (Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)))
        (SHIFT + dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i)
    = Gate.applyNat (shiftGate SHIFT
        (ehDlogResidueStage accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv))
        (shiftedDlogInitState SHIFT accBits w1 Md numWin_dlog eBase numP (combinedExp nx d e))
        (SHIFT + dlogResidueOutIdx accBits w1 Md numWin_dlog w bits numWin eBase j i)
  rw [Nat.add_comm SHIFT, applyNat_shiftGate_at, applyNat_shiftGate_at,
    combineSeed_downshift_eq SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase M
      nx ny d e s hMeq hsep hrec,
    shiftedDlogInitState_downshift]

/-- **THE FULL-SEED RESIDUE VALUE CAPSTONE (honest-partial).**  Running from the REAL bridge seed
    `selectTruncSeedInput`, `combineExp` then the concrete E-route then the shifted dlog stage then the
    relayout land, at the bridge `resBitIdx j i` positions, EXACTLY the residueFold value
    `modexpProd g N (numWin_dlog*w1) (combinedExp nx d e) % (Pv j)` -- the value loop4Routed reads.  The
    ONLY hypothesis beyond the standard side-conditions is the PRECISE NAMED routing sub-lemma
    `CombineSeedRoutesLikeERouteSeed` (the seed reconciliation, dlog analogue of `s2_agrees_init`,
    provable from `combineExp_Ebit`+`combineExp_avoids_band`); NO value bridge is assumed.  Composes
    `dlogEReRoute_agrees_combineSeed` into `ehCoherentDlogModexpOracle_seed_residue`. -/
theorem ehCoherentDlogModexpOracle_full_seed_residue
    (SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase nx ny d : Nat)
    (P D gp : Nat -> (Nat -> Nat)) (Pv : Nat -> Nat) (g N e s : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hnumP : 1 <= numP)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hSHIFT : gidney25Dim accBits w bits numWin numP <= SHIFT)
    (hsep : rBase + 2 * (numWin_dlog * w1) <= SHIFT)
    (hside : forall j, j < numP ->
      DlogResidueBlockValueSide g N w1 Md numWin_dlog w bits numWin eBase (combinedExp nx d e)
        P D gp Pv j)
    (hrec : CombineSeedRoutesLikeERouteSeed SHIFT rBase (numWin_dlog * w1) nx ny d
      (gidney25Dim accBits w bits numWin numP) e s accBits w bits numWin numP)
    (j : Nat) (hj : j < numP) :
    decodeReg (fun i => resBitIdx accBits w bits numWin j i) bits
        (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
          (Gate.applyNat
            (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
            (Gate.applyNat
              (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
              (Gate.applyNat
                (combineExp (numWin_dlog * w1) rBase nx ny d (gidney25Dim accBits w bits numWin numP))
                (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)))))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j :=
  ehCoherentDlogModexpOracle_seed_residue SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
    P D gp Pv g N nx d e
    (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
    (Gate.applyNat (combineExp (numWin_dlog * w1) rBase nx ny d (gidney25Dim accBits w bits numWin numP))
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s))
    hw hbits hw1 hnumP heBase hSHIFT hside
    (dlogEReRoute_agrees_combineSeed SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP rBase
      (numWin_dlog * w1) nx ny d e s P D gp Pv rfl hsep hrec)
    j hj

/-- **THE FULLY-UNCONDITIONAL FULL-SEED VALUE CAPSTONE.**  Identical conclusion to
    `ehCoherentDlogModexpOracle_full_seed_residue`, but with the routing sub-lemma
    `CombineSeedRoutesLikeERouteSeed` DISCHARGED in place (via `combineSeedRoutesLikeERouteSeed_holds`)
    -- so NO seed-reconciliation hypothesis remains, only the standard register-layout / modexp-width
    side-conditions.  The added conditions `hnumWin_dlog`, `hlayout`, `he`, `hwrap` are the elementary
    bounds `combineSeedRoutesLikeERouteSeed_holds` is BUILT from (the dlog analogues of the `he`/`hwrap`
    that `s2_agrees_init` already consumes); they carry ZERO value content.  Running from the REAL bridge
    seed `selectTruncSeedInput`, the residueFold value `modexpProd g N (numWin_dlog*w1)
    (combinedExp nx d e) % (Pv j)` lands at the bridge `resBitIdx j i` positions. -/
theorem ehCoherentDlogModexpOracle_full_seed_residue_unconditional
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
        (Gate.applyNat (dlogResidueRelayout SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP)
          (Gate.applyNat
            (ehShiftedDlogResidueStage SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP P D gp Pv)
            (Gate.applyNat
              (dlogEReRoute SHIFT accBits w1 Md numWin_dlog eBase numP rBase (numWin_dlog * w1))
              (Gate.applyNat
                (combineExp (numWin_dlog * w1) rBase nx ny d (gidney25Dim accBits w bits numWin numP))
                (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)))))
      = modexpProd g N (numWin_dlog * w1) (combinedExp nx d e) % Pv j :=
  ehCoherentDlogModexpOracle_full_seed_residue SHIFT accBits w1 Md numWin_dlog w bits numWin eBase numP
    rBase nx ny d P D gp Pv g N e s hw hbits hw1 hnumP heBase hSHIFT hsep hside
    (combineSeedRoutesLikeERouteSeed_holds SHIFT rBase (numWin_dlog * w1) nx ny d
      accBits w bits numWin numP e s
      (Nat.le_trans hw1 (Nat.le_mul_of_pos_left w1 hnumWin_dlog)) hlayout hsep he hwrap)
    j hj

/-! ### Committed non-vacuity of the FULLY-UNCONDITIONAL FULL-SEED capstone, at numP = 2.

  Reusing the numP = 2 witness (`Pv = [7, 11]`, `SHIFT = 100`), now run from the REAL bridge seed
  `selectTruncSeedInput` through the LITERAL `combineExp ; dlogEReRoute ; shifted stage ; relayout`
  chain, with `CombineSeedRoutesLikeERouteSeed` DISCHARGED (no assumed reconciliation).  The seed's
  `combineExp` deposits the combined exponent at wires `[rBase, ..)`, so its accumulator workspace must
  sit ABOVE the bridge exponent register `[gidney25Dim, gidney25Dim+(nx+ny)) = [63, 65)`; hence
  `rBase = 66` (the R89 `rBase = 40` E-route witness places the workspace UNDER that register,
  geometrically impossible for the real-seed `combineExp` -- so `rBase` is bumped to the smallest legal
  value while `Pv`/`SHIFT`/all else stay byte-identical).  `hlayout : 63 + 2 <= 66`,
  `hsep : 66 + 2*(1*2) = 70 <= 100`.  All side-conditions by `decide` (NOT `native_decide`). -/

/-- **COMMITTED NON-VACUITY (FULL SEED, UNCONDITIONAL): block 0 lands at the BRIDGE position.**  On the
    numP = 2 witness, `combineExp` on the real seed then the concrete E-route then the shifted dlog stage
    then the relayout decode at `resBitIdx 0 5 5 1 0 i` to `modexpProd 2 3 (1*2) 1 % 7 = 2`, through
    `ehCoherentDlogModexpOracle_full_seed_residue_unconditional` (seed reconciliation PROVEN, not
    assumed). -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 0 i) 5
        (Gate.applyNat (dlogResidueRelayout 100 0 2 2 1 5 5 1 28 2)
          (Gate.applyNat
            (ehShiftedDlogResidueStage 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
            (Gate.applyNat (dlogEReRoute 100 0 2 2 1 28 2 66 (1 * 2))
              (Gate.applyNat (combineExp (1 * 2) 66 1 1 1 (gidney25Dim 0 5 5 1 2))
                (selectTruncSeedInput 0 5 5 1 2 (1 + 1) 1 1)))))
      = 2 := by
  rw [ehCoherentDlogModexpOracle_full_seed_residue_unconditional 100 0 2 2 1 5 5 1 28 2 66 1 1 1
    PWit DWit gpWit PvWit 2 3 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hside_wit 0 (by decide)]
  simp only [PvWit]; decide

/-- **COMMITTED NON-VACUITY (FULL SEED, UNCONDITIONAL): block 1 also lands.**  The second prime's
    residue likewise lands at `resBitIdx 0 5 5 1 1 i` via the unconditional full-seed capstone -- the
    whole residue VECTOR relays onto the bridge positions from the REAL seed, reconciliation proven. -/
example :
    decodeReg (fun i => resBitIdx 0 5 5 1 1 i) 5
        (Gate.applyNat (dlogResidueRelayout 100 0 2 2 1 5 5 1 28 2)
          (Gate.applyNat
            (ehShiftedDlogResidueStage 100 0 2 2 1 5 5 1 28 2 PWit DWit gpWit PvWit)
            (Gate.applyNat (dlogEReRoute 100 0 2 2 1 28 2 66 (1 * 2))
              (Gate.applyNat (combineExp (1 * 2) 66 1 1 1 (gidney25Dim 0 5 5 1 2))
                (selectTruncSeedInput 0 5 5 1 2 (1 + 1) 1 1)))))
      = 2 := by
  rw [ehCoherentDlogModexpOracle_full_seed_residue_unconditional 100 0 2 2 1 5 5 1 28 2 66 1 1 1
    PWit DWit gpWit PvWit 2 3 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hside_wit 1 (by decide)]
  simp only [PvWit]; decide

#verify_clean CombineSeedRoutesLikeERouteSeed
#verify_clean combineExp_preserves_above
#verify_clean combineSeedRoutesLikeERouteSeed_holds
#verify_clean combineSeed_downshift_eq
#verify_clean dlogEReRoute_agrees_combineSeed
#verify_clean ehCoherentDlogModexpOracle_full_seed_residue
#verify_clean ehCoherentDlogModexpOracle_full_seed_residue_unconditional

end FormalRV.CFS

#verify_clean FormalRV.CFS.shiftedDlogInitState_downshift
#verify_clean FormalRV.CFS.applyNat_dlogResidueRelayout
#verify_clean FormalRV.CFS.relayTgt_inj
#verify_clean FormalRV.CFS.relaySrc_inj
#verify_clean FormalRV.CFS.relaySrc_ne_relayTgt
#verify_clean FormalRV.CFS.relayFold_outside
#verify_clean FormalRV.CFS.relayFold_transport
#verify_clean FormalRV.CFS.eRoute_pair_ne
