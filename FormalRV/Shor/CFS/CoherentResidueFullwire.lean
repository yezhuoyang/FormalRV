/-
  FormalRV.Shor.CFS.CoherentResidueFullwire — Milestone 7b: the FULL-WIRE residue-stage equality.

  Strengthens the per-block `residueStage_blocks_agree` (M5c) to a wire-for-wire equality of the
  coherent residue vector and the `accSpan`-shifted residue fold, on the E-encoded input
  `residueVecInitState E`.  Three funext regions: below `accSpan` (both frame), the residue blocks
  (`coherentResidueVec_block_canonical` = `residueFold_block_canonical`, bridged across the
  `globalInput` vs shifted-init input mismatch by `Gate.applyNat_congr`), and above (both clean).

  (Reconciliation piece verified via a multi-agent workflow; no `sorry`/`admit`/`native_decide`.)
-/
import FormalRV.Shor.CFS.CoherentResidueClose

namespace FormalRV.CFS
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Arithmetic (shiftGate shiftGate_wellTyped applyNat_shiftGate_at shiftGate_frame)
open FormalRV.BQAlgo.WindowedModNShor (wellTyped_foldl_seq_range)
open FormalRV.Shor.WindowedCircuit (windowedModNMulInPlaceSeq)

/-- `residueFold` is well-typed at `numP * residueWidth` (reproved inline from reachable pieces). -/
theorem residueFold_wellTyped_local (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m : Nat) (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) :
    Gate.WellTyped (numP * residueWidth w bits numWin)
      (residueFold P ainvss numP w bits numWin g N e m) := by
  have hwid : 0 < residueWidth w bits numWin := by unfold residueWidth; omega
  refine wellTyped_foldl_seq_range _ numP (numP * residueWidth w bits numWin)
    (Nat.mul_pos hnumP hwid) (fun j hj => ?_)
  have hshift : Gate.WellTyped (j * residueWidth w bits numWin + residueWidth w bits numWin)
      (shiftGate (j * residueWidth w bits numWin)
        (windowedModNMulInPlaceSeq w bits (P j) numWin (residueConst g N (P j) e) (ainvss j) m)) :=
    shiftGate_wellTyped (j * residueWidth w bits numWin) (residueWidth w bits numWin) _
      (windowedModNMulInPlaceSeq_wellTyped w bits (P j) numWin (residueConst g N (P j) e) (ainvss j) m
        (residueWidth w bits numWin) hw hbits (by unfold residueWidth; exact le_refl _))
  show Gate.WellTyped (numP * residueWidth w bits numWin)
      (residueGateAt (j * residueWidth w bits numWin) w bits numWin (P j)
        (residueConst g N (P j) e) (ainvss j) m)
  rw [residueGateAt]
  refine Gate.WellTyped.mono hshift ?_
  have : (j + 1) * residueWidth w bits numWin ≤ numP * residueWidth w bits numWin :=
    Nat.mul_le_mul_right _ (by omega)
  calc j * residueWidth w bits numWin + residueWidth w bits numWin
      = (j + 1) * residueWidth w bits numWin := by ring
    _ ≤ numP * residueWidth w bits numWin := this

/-- **Region (i) helper.**  `coherentResidueVecUpto` fixes every wire below `accSpan accBits`. -/
theorem coherentResidueVecUpto_fixes_below (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) :
    ∀ (n : Nat) (f : Nat → Bool) (q : Nat), q < accSpan accBits →
      Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n) f q = f q := by
  intro n
  induction n with
  | zero => intro f q _; show Gate.applyNat Gate.I f q = f q; rw [Gate.applyNat_I]
  | succ k ih =>
      intro f q hq
      have hsplit : coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf (k + 1)
          = Gate.seq (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf k)
              (shiftGate (residueBlockBase accBits w bits numWin k)
                (coherentResidueSeq w bits (P k) numWin g N M
                  ((numP - k) * residueWidth w bits numWin)
                  ((numP - k) * residueWidth w bits numWin + M) (ainvOf k))) := by
        unfold coherentResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit, Gate.applyNat_seq]
      have hbb : residueBlockBase accBits w bits numWin k
          = accSpan accBits + k * residueWidth w bits numWin := rfl
      rw [shiftGate_frame _ _ _ q (by rw [hbb]; omega), ih f q hq]

/-- **★ FULL-WIRE RESIDUE-STAGE EQUALITY on `residueVecInitState E` ★.** -/
theorem coherentResidueVec_eq_shiftResidueFold_seed
    (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf ainvss : Nat → Nat → Nat) (E : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hnumP : 1 ≤ numP)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPf : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvss j k < P j ∧ residueConst g N (P j) E k * ainvss j k % (P j) = 1) :
    Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
        (residueVecInitState accBits w bits numWin M numP E)
      = Gate.applyNat (shiftGate (accSpan accBits)
          (residueFold P ainvss numP w bits numWin g N E M))
        (residueVecInitState accBits w bits numWin M numP E) := by
  have hrw : 0 < residueWidth w bits numWin := by unfold residueWidth; omega
  set init := residueVecInitState accBits w bits numWin M numP E with hinit
  funext q
  have hviewagree : ∀ i, i < numP * residueWidth w bits numWin →
      init (i + accSpan accBits) = globalInput w bits numWin i := by
    intro i hi
    rw [hinit]
    show residueVecInitState accBits w bits numWin M numP E (i + accSpan accBits)
        = globalInput w bits numWin i
    simp only [residueVecInitState, globalInput]
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1
    have : i + accSpan accBits - accSpan accBits = i := by omega
    rw [this]
  by_cases hlow : q < accSpan accBits
  · show Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf numP) init q
        = Gate.applyNat (shiftGate (accSpan accBits)
            (residueFold P ainvss numP w bits numWin g N E M)) init q
    rw [coherentResidueVecUpto_fixes_below accBits w bits numWin g N M numP P ainvOf numP init q hlow,
        shiftGate_frame _ _ _ q hlow]
  · by_cases hblk : q < accSpan accBits + numP * residueWidth w bits numWin
    · set r := q - accSpan accBits with hrdef
      have hqr : q = accSpan accBits + r := by omega
      have hrlt : r < numP * residueWidth w bits numWin := by omega
      set j := r / residueWidth w bits numWin with hjdef
      set p := r % residueWidth w bits numWin with hpdef
      have hjp : r = j * residueWidth w bits numWin + p := by
        rw [hjdef, hpdef]; exact (Nat.div_add_mod' r _).symm
      have hjlt : j < numP := by
        rw [hjdef]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrlt)
      have hplt : p < residueWidth w bits numWin := Nat.mod_lt _ hrw
      have hqbb : q = residueBlockBase accBits w bits numWin j + p := by
        rw [hqr, hjp]; show accSpan accBits + (j * residueWidth w bits numWin + p)
          = residueBlockBase accBits w bits numWin j + p
        rw [residueBlockBase]; ring
      rw [hqbb]
      rw [coherentResidueVec_block_canonical accBits w bits numWin g N M numP P ainvOf E hw hbits hP
            j hjlt p hplt]
      rw [show residueBlockBase accBits w bits numWin j + p
            = (j * residueWidth w bits numWin + p) + accSpan accBits by rw [residueBlockBase]; ring,
          applyNat_shiftGate_at (accSpan accBits) _ init (j * residueWidth w bits numWin + p)]
      have hwtRF : Gate.WellTyped (numP * residueWidth w bits numWin)
          (residueFold P ainvss numP w bits numWin g N E M) :=
        residueFold_wellTyped_local P ainvss numP w bits numWin g N E M hnumP hw hbits
      rw [Gate.applyNat_congr hwtRF (fun i => init (i + accSpan accBits))
            (globalInput w bits numWin) hviewagree
            (j * residueWidth w bits numWin + p) (by omega)]
      rw [residueFold_block_canonical P ainvss w bits numWin g N E M hw hbits numP hPf j hjlt p hplt]
    · have hqge : accSpan accBits + numP * residueWidth w bits numWin ≤ q := by omega
      rw [(coherentResidueVec_correct accBits w bits numWin g N M numP P ainvOf E hw hbits hnumP hP).2
            q hqge]
      obtain ⟨sq, rfl⟩ : ∃ sq, q = sq + accSpan accBits := ⟨q - accSpan accBits, by omega⟩
      rw [applyNat_shiftGate_at (accSpan accBits) _ init sq,
          residueFold_fixes_above P ainvss w bits numWin g N E M hw hbits numP
            (fun i => init (i + accSpan accBits)) sq (by omega)]

#verify_clean coherentResidueVec_eq_shiftResidueFold_seed

end FormalRV.CFS

#verify_clean FormalRV.CFS.residueFold_wellTyped_local
#verify_clean FormalRV.CFS.coherentResidueVecUpto_fixes_below
