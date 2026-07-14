/-
  FormalRV.Shor.CFS.CombineExpBridgeCapstone — Milestone 7b: the hstage'' capstone + GAP-1 bridge.

  `hstage''` — the full-wire equality of the reconciled residue stage
  `combineExp ; gatherExp ; coherentResidueVec ; gatherExp ; uncombineExp` with the `accSpan`-shifted
  residue fold, on the PHYSICAL seed.  funext, three regions: below `accSpan` (all gates frame), the
  residue blocks (`s2_agrees_init` → generalized F3 → the full-wire residue equality → `residueFold` on
  matching blocks), and `≥ gidney25Dim` (`s5_eq_seed_above`: the gatherExp involution + reverse-cancel
  restore the seed).  Then `ehCoherentModexpOracle2` and the unconditional bridge (append `loop4Routed`,
  apply the M1 collapse).  No `sorry`/`admit`/`native_decide`.
-/
import FormalRV.Shor.CFS.CombineExpBridgeFrames
import FormalRV.Shor.CFS.CoherentResidueFullwire
import FormalRV.Shor.CFS.EHEfficientModexpOracle
import FormalRV.Shor.CFS.Gidney25Modexp

namespace FormalRV.CFS
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Arithmetic (shiftGate shiftGate_frame applyNat_shiftGate_at)

/-- **★ THE hstage'' FULL-WIRE EQUALITY ★.**  The reconciled residue stage equals the `accSpan`-shifted
    residue fold, wire-for-wire, on the physical seed. -/
theorem hstage'' (M rBase accBits w bits numWin numP nx ny d e s g N : Nat)
    (P : Nat → Nat) (ainvOf ainvss : Nat → Nat → Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) ≤ rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : nx + ny ≤ M) (hM : 1 ≤ M) (he : e < 2 ^ (nx + ny)) (hwrap : combinedExp nx d e < 2 ^ M)
    (hw : 0 < w) (hbits : numWin * w = bits) (hnumP : 1 ≤ numP)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPf : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvss j k < P j ∧ residueConst g N (P j) (combinedExp nx d e) k * ainvss j k % (P j) = 1) :
    Gate.applyNat (Gate.seq (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
      (Gate.seq (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
        (Gate.seq (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
          (Gate.seq (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
            (uncombineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))))))
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      = Gate.applyNat (shiftGate (accSpan accBits)
          (residueFold P ainvss numP w bits numWin g N (combinedExp nx d e) M))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) := by
  have hG25 : gidney25Dim accBits w bits numWin numP
      = accSpan accBits + numP * residueWidth w bits numWin := rfl
  funext q
  set seed := selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s with hseed
  set G25 := gidney25Dim accBits w bits numWin numP with hG25d
  simp only [Gate.applyNat_seq]
  set s1 := Gate.applyNat (combineExp M rBase nx ny d G25) seed with hs1
  set s2 := Gate.applyNat (gatherExp M rBase G25) s1 with hs2
  by_cases hqG : G25 ≤ q
  · -- regions (c)/(d): LHS = seed q; RHS = seed q (residueFold fixes ≥ gidney25Dim)
    rw [s5_eq_seed_above M rBase accBits w bits numWin numP nx ny d e s g N P ainvOf hlayout hdisj hMle
          hM he hwrap hw hbits hnumP hP q hqG]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + accSpan accBits := ⟨q - accSpan accBits, by omega⟩
    rw [applyNat_shiftGate_at (accSpan accBits) _ seed r,
        residueFold_fixes_above P ainvss w bits numWin g N (combinedExp nx d e) M hw hbits numP
          (fun i => seed (i + accSpan accBits)) r (by omega)]
  · push_neg at hqG
    rw [uncombineExp_preserves_below M rBase nx ny d G25 hlayout _ q (by omega),
        gatherExp_preserves_below_dimBase M rBase accBits w bits numWin numP hdisj _ q hqG]
    by_cases hqA : q < accSpan accBits
    · -- region (a): all gates frame below accSpan
      rw [show Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) s2 q
            = Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf numP) s2 q
            from rfl,
          coherentResidueVecUpto_fixes_below accBits w bits numWin g N M numP P ainvOf numP s2 q hqA,
          hs2, gatherExp_preserves_below_dimBase M rBase accBits w bits numWin numP hdisj _ q (by omega),
          hs1, combineExp_preserves_below M rBase nx ny d G25 hlayout seed q (by omega),
          shiftGate_frame _ _ _ q hqA]
    · -- region (b): residue blocks
      push_neg at hqA
      rw [coherentResidueVec_congr_read' accBits w bits numWin g N M numP P ainvOf s2
            (residueVecInitState accBits w bits numWin M numP (combinedExp nx d e)) hw hbits
            (fun p' hlo hhi => by
              rw [hs2, hs1]
              exact s2_agrees_init M rBase accBits w bits numWin numP nx ny d e s hlayout hdisj hMle hM
                he hwrap p' hlo hhi) q hqA (by omega),
          congrFun (coherentResidueVec_eq_shiftResidueFold_seed accBits w bits numWin g N M numP P ainvOf
            ainvss (combinedExp nx d e) hw hbits hnumP hP hPf) q]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + accSpan accBits := ⟨q - accSpan accBits, by omega⟩
      rw [applyNat_shiftGate_at (accSpan accBits) _
            (residueVecInitState accBits w bits numWin M numP (combinedExp nx d e)) r,
          applyNat_shiftGate_at (accSpan accBits) _ seed r,
          Gate.applyNat_congr (residueFold_wellTyped_local P ainvss numP w bits numWin g N
              (combinedExp nx d e) M hnumP hw hbits)
            (fun i => residueVecInitState accBits w bits numWin M numP (combinedExp nx d e) (i + accSpan accBits))
            (fun i => seed (i + accSpan accBits))
            (fun i hi => by
              rw [hseed]
              exact (selectTruncSeedInput_eq_residueVecInitState_on_blocks accBits w bits numWin numP
                (nx + ny) e s M (combinedExp nx d e) (i + accSpan accBits) (by omega) (by omega)).symm)
            r (by omega)]

#verify_clean hstage''

/-! ## The reconciled coherent oracle and the unconditional GAP-1 bridge. -/

/-- The reconciled residue stage: compute `E` (`combineExp`), route it to the residue-read register
    (`gatherExp`), run the coherent residue vector, un-route, and uncompute `E`. -/
def ehResidueStage (M rBase accBits w bits numWin g N numP nx ny d : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) : Gate :=
  Gate.seq (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
    (Gate.seq (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
      (Gate.seq (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
        (Gate.seq (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
          (uncombineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP)))))

/-- **The layout-reconciled coherent modular-exponentiation oracle** (polynomial; reads the COMBINED
    exponent `E = x + d·y`, not the raw `e`). -/
def ehCoherentModexpOracle2 (M rBase accBits w bits numWin g N numP nx ny d Q : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (steps : List (Nat × Nat × Nat)) : Gate :=
  Gate.seq (ehResidueStage M rBase accBits w bits numWin g N numP nx ny d P ainvOf)
    (loop4Routed accBits Q (steps.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2))))

/-- **★ GAP 1 CLOSED — the UNCONDITIONAL bridge ★.**  On the physical seed, the layout-reconciled
    coherent oracle equals the exponential Ekerå–Håstad SELECT `selectTruncEHModexpOf`, with NO `hstage`
    hypothesis: the coherent oracle now reads the combined exponent `E = combinedExp nx d e` (via
    `combineExp`+`gatherExp`), so the residue stage matches `residueFold` at `E` wire-for-wire
    (`hstage''`), and appending `loop4Routed` + the M1 collapse (`selectTruncEHModexpOf_seed_eq_gidney25`)
    finishes it.  The only preconditions are the genuine EH/residue side-conditions and the layout fit. -/
theorem ehCoherentModexpOracle2_seed_bridge
    (M rBase accBits w bits numWin g N numP nx ny d t e s : Nat)
    (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat) (ainvOf : Nat → Nat → Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) ≤ rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : nx + ny ≤ M) (hM : 1 ≤ M) (hwrap : combinedExp nx d e < 2 ^ M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (he : e < 2 ^ (nx + ny))
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPf : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (combinedExp nx d e) j k < P j ∧
        residueConst g N (P j) (combinedExp nx d e) k * ainvssOf (combinedExp nx d e) j k % (P j) = 1) :
    Gate.applyNat (ehCoherentModexpOracle2 M rBase accBits w bits numWin g N numP nx ny d (N / 2 ^ t) P
        ainvOf ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) := by
  rw [selectTruncEHModexpOf_seed_eq_gidney25 P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t e s he]
  unfold ehCoherentModexpOracle2 gidney25ApproxModexp
  rw [Gate.applyNat_seq, Gate.applyNat_seq]
  congr 1
  unfold ehResidueStage
  exact hstage'' M rBase accBits w bits numWin numP nx ny d e s g N P ainvOf
    (ainvssOf (combinedExp nx d e)) hlayout hdisj hMle hM he hwrap hw hbits hnumP hP hPf

#verify_clean ehCoherentModexpOracle2_seed_bridge

end FormalRV.CFS
