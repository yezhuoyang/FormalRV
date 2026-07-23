/-
  FormalRV.Audit.Gidney2025.Capstone.CleanWiring
  ==============================================================================
  DISCHARGE of `hid` = `OurPhiUnitMarginalIdentity` (the LAST non-paper hypothesis of the
  Gidney2025 factoring correctness capstone `ourEH_end_to_end_clean_final`).

  ## The result (from the reuse audit)

  `hid` (circuit two-register QFT marginal = ideal EH distribution `ehCircuitMeasProbPlus`)
  is a MECHANICAL 1:1 MIRROR of the EH-side wiring proof `EHWiringPeakLaw.lean` (L1-L6),
  which is ALREADY PROVEN kernel-clean.

  ## What this file LANDS (kernel-clean, no sorry / no native_decide / no new axiom)

    L0  layout facts `ourDim_grouped`/`ourDim_split` (omega).
    L1  `ourPhiPost_basis_state_sum` -- OUR mirror of `ehPhiPost_basis_state_sum`
        (EHWiringPeakLaw.lean:222), re-based to `eBase`/`dim`.  Its per-window
        `funbool_to_nat = bitReverseVal` read-back is DERIVED from OUR combined
        exponent decode `hpsiExp` (`ourClean_exp_decode_preserved` at the concrete
        pin) via the SAME `decodeExp_low_eq_mod` / `matchesExpB` machinery EH uses.
        Reuses the generic engines `ehTwoRegIQFT_expand`, `ehKron_regroup`,
        `ucShift_matReindex`, `ehBitReverse_two_block_action`, `fToVec_split4`
        VERBATIM.
    L2  `ourPhiBranchIdx` + `ourPhiPostState_branchSum` -- copy of :291 on OUR objects.
    L3  `ourPhiPost_rawTwoReg_marginal` -- mirror of :334, reusing
        `decoderMarginalProb_basis_sum` verbatim.
    L5  `ourWiring_of_partC` -- copy of `ehWiring_of_partC` (EHPhysIdealTauState.lean:3120);
        its `hscale` step is generic in the scaled state (`ehUnifScalar . ourPhiPostState`).
    L6  `ourPhiUnit_marginalIdentity_of_wiring_of_noWrap` -- copy of :3153;
        `rw [wiring]; exact groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap ...`.
        Produces `OurPhiUnitMarginalIdentity` from the CARRIED OUR wiring
        `OurWiringMarginalIdentity` + EHNoWrap + order facts.

  ## L4 (the char-sum) -- HONEST STATUS

  L4 (`OurWiringMarginalIdentity` = OUR raw fibre marginal = `groupFibreSumPlus`) is the
  genuine circuit->abstract Gauss/character sum on OUR object.  It CANNOT be discharged by
  reusing the EH keystone `ehWiringPhiCharSum_holds`: that keystone is proven ONLY for EH's
  `selectTruncEHModexpOf` oracle, whose residues live in an INTERLEAVED target register with
  `residueConst`-shaped residue ancillas.  OUR clean oracle
  (`ourSelectEHModexpFullRevFoldOf`) is a STRUCTURALLY DIFFERENT circuit: a CONTIGUOUS
  accumulator with the coset-sum readout `ourReadout` (which is NOT `truncCleanReadout`,
  numerically false for `w4 > 1`), and NO proven bridge exists from its residue/readout
  output to EH's `residueConst` residues.  So the branch-collision structure that the
  fibre sum coarsens over is genuinely different, and no mechanical fibre congruence to
  EH's `ehPhiBranchIdx` exists.  We therefore CARRY `OurWiringMarginalIdentity` as a named
  honest-stop `Prop` (the EXACT OUR analogue of the EH-carried `EHWiringMarginalIdentity`,
  which was itself carried on the EH side until discharged by a ~600-line char-sum) and do
  NOT posit it as `rfl` nor substitute an abstract stand-in for the ACTUAL marginal.  L1-L3
  reduce it to a fully-explicit fibre-sum equation on OUR concrete branch objects.

  No `sorry`, no `native_decide`, no new `axiom`.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.CFS.EHWiringPeakLaw
import FormalRV.Shor.CFS.EHPhysIdealTauState
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
-- NOTE: `EHWiringPhiCharSumClose` (the EH char-sum keystone `ehWiringPhiCharSum_holds`) is
-- DELIBERATELY NOT imported: it is proven ONLY for EH's `selectTruncEHModexpOf` oracle and CANNOT be
-- reused for OUR structurally-different clean oracle (see the header + `OurWiringMarginalIdentity`).
import FormalRV.Shor.CFS.EHTwoRegIQFT
import FormalRV.Shor.CFS.EHTwoRegBornMarginal
import FormalRV.Shor.CFS.EHPeriodFinding
import FormalRV.Shor.CFS.EHCfsTarget
import FormalRV.Audit.Gidney2025.Capstone.CleanPeakLaw
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanHovReconcile
import FormalRV.Audit.Gidney2025.Capstone.Overlap.PeriodFinding
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanExpAgree

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanWiring

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (kron_vec basis_vector f_to_vec funbool_to_nat funbool_to_nat_lt
  nat_to_funbool bitReverseVal)
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps IQFT_matrix)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT)
open FormalRV.CFS
open FormalRV.CFS.EHDirectPlusNoWrapReindex (groupFibreSumPlus
  groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.Audit.Gidney2025.CleanHovReconcile (ourPhiPostState ourQFTSuffix
  ourPhiPostState_eq_suffix_mul ourPhiState)
open FormalRV.Audit.Gidney2025.CleanPeakLaw (ourPhiUnitState OurPhiUnitMarginalIdentity)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourPhiBodyOut ourPhiBodyOut_agrees_off_qresult)
open FormalRV.Audit.Gidney2025.PeriodFinding (ourExpBitReverseX ourExpBitReverseY ourTwoRegIQFTmid)
open scoped BigOperators

/-============================================================================
  L0 -- layout facts (mirror `ehSelectModexpDim_grouped`/`_split`).
============================================================================-/

/-- **L0 (grouped)** -- OUR mirror of `ehSelectModexpDim_grouped`. -/
theorem ourDim_grouped (eBase scratch dim nx ny : Nat)
    (hscr : scratch = eBase + (nx + ny)) (hdimv : dim = scratch + (nx + ny)) :
    dim = eBase + ((nx + ny) + (nx + ny)) := by omega

/-- **L0 (split)** -- OUR mirror of `ehSelectModexpDim_split`. -/
theorem ourDim_split (eBase scratch dim nx ny : Nat)
    (hscr : scratch = eBase + (nx + ny)) (hdimv : dim = scratch + (nx + ny)) :
    dim = eBase + (nx + (ny + (nx + ny))) := by omega

/-============================================================================
  L1a -- OUR per-window `funbool_to_nat = bitReverseVal`, from the combined decode.
============================================================================-/

/-- **OUR `x`-window read-back = `bitReverseVal nx x`.**  The `x`-window wires `eBase + j` (`j < nx`)
    lie OFF the Q_result band `[accBase, accBase+(n+1))` (needs `accBase+(n+1) <= eBase`), so
    `ourPhiBodyOut` agrees with `psiOut` there (`ourPhiBodyOut_agrees_off_qresult`); the combined
    exponent decode `hpsiExp` (`decodeExp eBase (nx+ny) (psiOut x y s) = x + 2^nx*y`) restricted to the
    low `nx` bits (`decodeExp_low_eq_mod`) reads `x`, and the `matchesExpB` machinery converts to
    MSB-first `bitReverseVal nx x`.  Mirror of `ehPhiBodyOut_xWindow_eq_bitReverse`. -/
theorem ourPhiBodyOut_xWindow_eq_bitReverse (eBase accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat)
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny →
      decodeExp eBase (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    funbool_to_nat nx (fun j =>
        ourPhiBodyOut accBase n g h N d psiOut x y s (eBase + j))
      = bitReverseVal nx x := by
  -- (1) phi agrees with psiOut on the exponent window (off the Q_result band).
  have hagree : ∀ j, j < nx →
      ourPhiBodyOut accBase n g h N d psiOut x y s (eBase + j) = psiOut x y s (eBase + j) := by
    intro j hj
    exact ourPhiBodyOut_agrees_off_qresult accBase n g h N d psiOut x y s (eBase + j) (by omega)
  rw [funbool_to_nat_congr nx
        (fun j => ourPhiBodyOut accBase n g h N d psiOut x y s (eBase + j))
        (fun j => psiOut x y s (eBase + j))
        (fun j hj => hagree j hj)]
  -- (2) the x-window decode of psiOut is x (from the combined decode restricted low).
  have hdec : decodeExp eBase nx (psiOut x y s) = x := by
    rw [decodeExp_low_eq_mod eBase nx ny (psiOut x y s), hpsiExp x y s hx hy,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  -- (3) matchesExpB -> bit-by-bit -> MSB-first bitReverseVal.
  have hmatch : matchesExpB eBase x (psiOut x y s) nx = true :=
    (matchesExpB_iff_decode eBase (psiOut x y s) nx x).mpr (by rw [hdec, Nat.mod_eq_of_lt hx])
  have hbit := matchesExpB_bit eBase x (psiOut x y s) nx hmatch
  unfold bitReverseVal
  apply funbool_to_nat_congr
  intro j hj
  rw [hbit j hj, expBit_eq_testBit]

/-- **OUR `y`-window read-back = `bitReverseVal ny y`.**  Mirror of the `x`-window read-back at base
    `eBase + nx`, restricting the combined decode to the HIGH `ny` bits (`decodeExp_high_eq_div`). -/
theorem ourPhiBodyOut_yWindow_eq_bitReverse (eBase accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat)
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny →
      decodeExp eBase (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    funbool_to_nat ny (fun j =>
        ourPhiBodyOut accBase n g h N d psiOut x y s ((eBase + nx) + j))
      = bitReverseVal ny y := by
  have hagree : ∀ j, j < ny →
      ourPhiBodyOut accBase n g h N d psiOut x y s ((eBase + nx) + j)
        = psiOut x y s ((eBase + nx) + j) := by
    intro j hj
    exact ourPhiBodyOut_agrees_off_qresult accBase n g h N d psiOut x y s ((eBase + nx) + j)
      (by omega)
  rw [funbool_to_nat_congr ny
        (fun j => ourPhiBodyOut accBase n g h N d psiOut x y s ((eBase + nx) + j))
        (fun j => psiOut x y s ((eBase + nx) + j))
        (fun j hj => hagree j hj)]
  have hdec : decodeExp (eBase + nx) ny (psiOut x y s) = y := by
    rw [decodeExp_high_eq_div eBase nx ny (psiOut x y s), hpsiExp x y s hx hy,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt hx, Nat.zero_add]
  have hmatch : matchesExpB (eBase + nx) y (psiOut x y s) ny = true :=
    (matchesExpB_iff_decode (eBase + nx) (psiOut x y s) ny y).mpr (by rw [hdec, Nat.mod_eq_of_lt hy])
  have hbit := matchesExpB_bit (eBase + nx) y (psiOut x y s) ny hmatch
  unfold bitReverseVal
  apply funbool_to_nat_congr
  intro j hj
  rw [hbit j hj, expBit_eq_testBit]

/-============================================================================
  L1b -- OUR phi split (mirror `ehPhiBodyOut_split`), at the split-4 dimension.
============================================================================-/

/-- **OUR phi split.**  `f_to_vec (ourPhiBodyOut ...)` at the `data(eBase) ; x(nx) ; y(ny) ;
    scratch(nx+ny)` layout splits as `|data_phi> (x) |bitReverseVal x> (x) |bitReverseVal y> (x)
    |scratch>`.  Consumes `fToVec_split4` + the two window read-backs.  Mirror of `ehPhiBodyOut_split`. -/
theorem ourPhiBodyOut_split (eBase accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat)
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny →
      decodeExp eBase (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    f_to_vec (eBase + (nx + (ny + (nx + ny))))
        (ourPhiBodyOut accBase n g h N d psiOut x y s)
      = kron_vec
          (f_to_vec eBase (ourPhiBodyOut accBase n g h N d psiOut x y s))
          (kron_vec (basis_vector (2 ^ nx) (bitReverseVal nx x))
            (kron_vec (basis_vector (2 ^ ny) (bitReverseVal ny y))
              (f_to_vec (nx + ny) (fun j =>
                ourPhiBodyOut accBase n g h N d psiOut x y s (eBase + (nx + (ny + j))))))) := by
  set out := ourPhiBodyOut accBase n g h N d psiOut x y s with hout
  rw [fToVec_split4 eBase nx ny (nx + ny) out]
  have hxb : f_to_vec nx (fun j => out (eBase + j))
      = basis_vector (2 ^ nx) (bitReverseVal nx x) := by
    show basis_vector (2 ^ nx) (funbool_to_nat nx (fun j => out (eBase + j))) = _
    rw [hout, ourPhiBodyOut_xWindow_eq_bitReverse eBase accBase n psiOut g h N d nx ny
          hband hpsiExp x y s hx hy]
  have hyb : f_to_vec ny (fun j => out (eBase + (nx + j)))
      = basis_vector (2 ^ ny) (bitReverseVal ny y) := by
    show basis_vector (2 ^ ny) (funbool_to_nat ny (fun j => out (eBase + (nx + j)))) = _
    rw [show (fun j => out (eBase + (nx + j))) = (fun j => out ((eBase + nx) + j)) from by
          funext j; rw [Nat.add_assoc],
        hout, ourPhiBodyOut_yWindow_eq_bitReverse eBase accBase n psiOut g h N d nx ny
          hband hpsiExp x y s hx hy]
  rw [hxb, hyb]

/-============================================================================
  L1c -- OUR post-bit-reversal phi state (mirror `ehPhiPostBitReverse_state`).
============================================================================-/

/-- **OUR post-bit-reversal phi state.**  Applying `x`- then `y`-reversal (the unfolded
    `ourExpBitReverseX`/`ourExpBitReverseY` at the split dimension) to `f_to_vec (ourPhiBodyOut ...)`
    rewrites the two exponent windows from `|bitReverseVal x> (x) |bitReverseVal y>` to RAW `|x> (x) |y>`.
    Composes `ourPhiBodyOut_split` + `ehBitReverse_two_block_action` (GENERIC). -/
theorem ourPhiPostBitReverse_state (eBase accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat)
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny →
      decodeExp eBase (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (hnx : 0 < nx) (hny : 0 < ny) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    uc_eval (map_qubits (fun q => (eBase + nx) + q) (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom (eBase + (nx + (ny + (nx + ny)))))
        * (uc_eval (map_qubits (fun q => eBase + q) (bit_reversal_swaps nx)
              : FormalRV.Framework.BaseUCom (eBase + (nx + (ny + (nx + ny)))))
            * f_to_vec (eBase + (nx + (ny + (nx + ny))))
                (ourPhiBodyOut accBase n g h N d psiOut x y s))
      = kron_vec
          (f_to_vec eBase (ourPhiBodyOut accBase n g h N d psiOut x y s))
          (kron_vec (basis_vector (2 ^ nx) x)
            (kron_vec (basis_vector (2 ^ ny) y)
              (f_to_vec (nx + ny) (fun j =>
                ourPhiBodyOut accBase n g h N d psiOut x y s (eBase + (nx + (ny + j))))))) := by
  rw [ourPhiBodyOut_split eBase accBase n psiOut g h N d nx ny hband hpsiExp x y s hx hy]
  exact ehBitReverse_two_block_action eBase nx ny (nx + ny) x y hnx hny hx hy _ _

/-============================================================================
  L1 -- OUR phi post-IQFT per-basis state-sum (mirror `ehPhiPost_basis_state_sum`).
============================================================================-/

/-- ***** L1 CRUX -- THE PHI POST-IQFT PER-BASIS STATE-SUM (OUR objects).**  `uc_eval` of the QFT SUFFIX
    `ourExpBitReverseX ; ourExpBitReverseY ; ourTwoRegIQFTmid` applied to `f_to_vec (ourPhiBodyOut ...)`
    is the double Fourier superposition with the PRODUCT kernel `IQFT nx j<x> * IQFT ny k<y>` over
    outcomes `(j,k)`, on the phi data with the two exponent windows overwritten to `j,k`.  Mirror of
    `ehPhiPost_basis_state_sum`, re-based to `eBase`/`dim`, reusing the generic engines
    `ehTwoRegIQFT_expand`, `ehKron_regroup`, `ucShift_matReindex`, `fToVec_matReindex` VERBATIM.
    The grouped/split dimension equations `hgrp`/`hspl` are carried (discharged at the pin by
    `ourDim_grouped`/`ourDim_split`). -/
theorem ourPhiPost_basis_state_sum (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat)
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny →
      decodeExp eBase (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (hnx : 0 < nx) (hny : 0 < ny)
    (hgrp : dim = eBase + ((nx + ny) + (nx + ny)))
    (hspl : dim = eBase + (nx + (ny + (nx + ny))))
    (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    uc_eval (UCom.seq (UCom.seq (ourExpBitReverseX eBase nx ny dim)
          (ourExpBitReverseY eBase nx ny dim))
          (ourTwoRegIQFTmid eBase nx ny dim))
        * f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x y s)
      = Finset.sum Finset.univ (fun j : Fin (2 ^ nx) => Finset.sum Finset.univ (fun k : Fin (2 ^ ny) =>
          HSMul.hSMul (IQFT_matrix nx j (Fin.mk x hx) * IQFT_matrix ny k (Fin.mk y hy))
            (matReindex (show (2:Nat) ^ (eBase + ((nx + ny) + (nx + ny))) = 2 ^ dim by rw [hgrp])
              (kron_vec (f_to_vec eBase (ourPhiBodyOut accBase n g h N d psiOut x y s))
                (kron_vec (kron_vec (basis_vector (2 ^ nx) j.val) (basis_vector (2 ^ ny) k.val))
                  (f_to_vec (nx + ny) (fun i =>
                    ourPhiBodyOut accBase n g h N d psiOut x y s (eBase + (nx + (ny + i))))))))))  := by
  unfold ourExpBitReverseX ourExpBitReverseY ourTwoRegIQFTmid
  simp only [uc_eval_seq, Matrix.mul_assoc]
  rw [fToVec_matReindex hspl (ourPhiBodyOut accBase n g h N d psiOut x y s)]
  rw [ucShift_matReindex hspl (fun q => eBase + q) (bit_reversal_swaps nx)]
  rw [ucShift_matReindex hspl (fun q => eBase + nx + q) (bit_reversal_swaps ny)]
  rw [ourPhiPostBitReverse_state eBase accBase n psiOut g h N d nx ny hband hpsiExp hnx hny x y s hx hy]
  rw [ehKron_regroup (f_to_vec eBase (ourPhiBodyOut accBase n g h N d psiOut x y s))
        (basis_vector (2 ^ nx) x) (basis_vector (2 ^ ny) y)
        (f_to_vec (nx + ny) (fun j =>
          ourPhiBodyOut accBase n g h N d psiOut x y s (eBase + (nx + (ny + j))))),
      qstate_cast_eq_matReindex, matReindex_matReindex]
  rw [ucShift_matReindex hgrp (fun q => eBase + q) (twoRegQFT nx ny)]
  rw [ehTwoRegIQFT_expand eBase nx ny (nx + ny) x y hnx hny hx hy]
  simp only [matReindex_sum, matReindex_smul]

/-============================================================================
  L2a -- generic per-branch basis identification (mirror `ehMatReindexKron_eq_basis`).
============================================================================-/

/-- **Generic per-branch basis identification (OUR grouping).**  The grouped, `matReindex`-recast tensor
    produced by `ourPhiPost_basis_state_sum` for a single branch is exactly the computational basis state
    `|ehOverwriteTwo ... j k>` at OUR dimension `dim`.  GENERIC in `f`; reuses `ehKron_expWindows_reassemble`
    (generic) + `fToVec_matReindex`.  Mirror of `ehMatReindexKron_eq_basis`, at `eBase`/`dim`. -/
theorem ourMatReindexKron_eq_basis (eBase dim nx ny : Nat) (f : Nat → Bool) (j k : Nat)
    (hj : j < 2 ^ nx) (hk : k < 2 ^ ny)
    (hgrp : dim = eBase + ((nx + ny) + (nx + ny))) :
    matReindex (show (2:Nat) ^ (eBase + ((nx + ny) + (nx + ny))) = 2 ^ dim by rw [hgrp])
      (kron_vec (f_to_vec eBase f)
        (kron_vec (kron_vec (basis_vector (2 ^ nx) j) (basis_vector (2 ^ ny) k))
          (f_to_vec (nx + ny) (fun i => f (eBase + (nx + (ny + i)))))))
      = basis_vector (2 ^ dim)
          (funbool_to_nat dim (ehOverwriteTwo eBase nx ny f j k)) := by
  rw [ehKron_expWindows_reassemble eBase nx ny f j k hj hk,
      ← fToVec_matReindex hgrp (ehOverwriteTwo eBase nx ny f j k)]
  rfl

/-============================================================================
  L2 -- OUR phi post-IQFT branch basis superposition (mirror `ehPhiPostState_branchSum`).
============================================================================-/

/-- OUR phi's per-branch amplitude: `= ehPhiBranchCoeff` (generic, reused directly). -/
noncomputable abbrev ourPhiBranchCoeff (nx ny W : Nat) (a : EHBranch nx ny) : Complex :=
  ehPhiBranchCoeff nx ny W a

/-- OUR phi's per-branch basis index: `ourPhiBodyOut` on seed `(x,y,s')` with the two exponent windows
    overwritten to the Fourier outcomes `(j,k)`, decoded at OUR dimension `dim`. -/
noncomputable def ourPhiBranchIdx (eBase dim accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat) (a : EHBranch nx ny) : Nat :=
  funbool_to_nat dim
    (ehOverwriteTwo eBase nx ny
      (ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2.1)
      a.2.2.2.1.val a.2.2.2.2.val)

/-- ***** OUR PHI POST-IQFT STATE AS A BRANCH BASIS SUPERPOSITION.**  `ourPhiPostState =
    uc_eval(ourQFTSuffix) * ourPhiState` equals a single sum over the `(x,y,s',j,k)` branches of
    `ourPhiBranchCoeff . |ourPhiBranchIdx>`.  Copy of `ehPhiPostState_branchSum` on OUR objects,
    composing L1 + `ourMatReindexKron_eq_basis`. -/
theorem ourPhiPostState_branchSum (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat)
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny →
      decodeExp eBase (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (hnx : 0 < nx) (hny : 0 < ny)
    (hgrp : dim = eBase + ((nx + ny) + (nx + ny)))
    (hspl : dim = eBase + (nx + (ny + (nx + ny)))) (W : Nat) :
    ourPhiPostState eBase nx ny dim accBase n psiOut g h N d W
      = Finset.sum (ehBranchSet nx ny W) (fun a =>
          HSMul.hSMul (ourPhiBranchCoeff nx ny W a)
            (basis_vector (2 ^ dim)
              (ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny a))) := by
  rw [ourPhiPostState_eq_suffix_mul eBase nx ny dim accBase n psiOut g h N d W, ourQFTSuffix]
  unfold ourPhiState
  rw [Matrix.mul_sum]
  unfold ehBranchSet
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul,
      ourPhiPost_basis_state_sum eBase accBase n dim psiOut g h N d nx ny hband hpsiExp hnx hny
        hgrp hspl x.val y.val s x.isLt y.isLt]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [smul_smul,
      ourMatReindexKron_eq_basis eBase dim nx ny
        (ourPhiBodyOut accBase n g h N d psiOut x.val y.val s)
        j.val k.val j.isLt k.isLt hgrp]
  rfl

/-============================================================================
  L3 -- OUR raw two-register `(j,k)` Born marginal (mirror `ehPhiPost_rawTwoReg_marginal`).
============================================================================-/

/-- ***** THE RAW TWO-REGISTER `(j,k)` BORN MARGINAL OF `ourPhiPostState`.**  The Born marginal weight of
    jointly reading the two exponent registers as `(j0,k0)` on the ACTUAL post-IQFT phi state
    `ourPhiPostState` is the PHASE-PRESERVING fibre sum.  Mirror of `ehPhiPost_rawTwoReg_marginal`, at
    OUR `dim`/`eBase`; composes `ourPhiPostState_branchSum` + the generic `decoderMarginalProb_basis_sum`. -/
theorem ourPhiPost_rawTwoReg_marginal (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d nx ny : Nat)
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny →
      decodeExp eBase (nx + ny) (psiOut x y s) = x + 2 ^ nx * y)
    (hnx : 0 < nx) (hny : 0 < ny)
    (hgrp : dim = eBase + ((nx + ny) + (nx + ny)))
    (hspl : dim = eBase + (nx + (ny + (nx + ny)))) (W : Nat) (j0 k0 : Nat) :
    ehTwoRegMarginalProb dim eBase nx ny
        (ourPhiPostState eBase nx ny dim accBase n psiOut g h N d W) j0 k0
      = Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
          if ehRawPairVal dim eBase nx ny i.val = j0 + 2 ^ nx * k0 then
            Complex.normSq (Finset.sum ((ehBranchSet nx ny W).filter
                (fun a => ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny a = i.val))
              (fun a => ourPhiBranchCoeff nx ny W a))
          else 0) := by
  unfold ehTwoRegMarginalProb
  rw [ourPhiPostState_branchSum eBase accBase n dim psiOut g h N d nx ny hband hpsiExp hnx hny
        hgrp hspl W,
      decoderMarginalProb_basis_sum dim
        (fun i => ehRawPairVal dim eBase nx ny i)
        (ehBranchSet nx ny W) (ourPhiBranchCoeff nx ny W)
        (ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny) (j0 + 2 ^ nx * k0)]

/-============================================================================
  L4 -- the CARRIED OUR-side wiring Props (honest-stop; SEE THE HEADER for why L4
  cannot reuse `ehWiringPhiCharSum_holds`: OUR clean oracle is a structurally
  different circuit -- contiguous accumulator + `ourReadout` coset-sum readout --
  with NO proven residue bridge to EH's `residueConst` residues).
============================================================================-/

/-- **(L4, part-c honest-stop)** OUR raw part-(c) sub-goal: the ACTUAL raw two-register `(j,k)` Born
    marginal of `ourPhiPostState` (`= uc_eval(suffix) * ourPhiState`) equals
    `M = 2^(ell+m)*2^ell` times the abstract group control-fibre `groupFibreSumPlus`.  The EXACT OUR
    analogue of `EHWiringPartCSubgoal`.  L1-L3 reduce it (via `ourPhiPost_rawTwoReg_marginal`) to a
    fully-explicit fibre-sum equation on OUR concrete branch objects `ourPhiBranchIdx`/`ourPhiBranchCoeff`;
    it is the genuine circuit->abstract char-sum on OUR object, CARRIED (not posited `rfl`, not an abstract
    stand-in). -/
def OurWiringPartCSubgoal (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W gbits : Nat) : Prop :=
  ∀ j k (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell),
    ehTwoRegMarginalProb dim eBase (ell + m) ell
        (ourPhiPostState eBase (ell + m) ell dim accBase n psiOut g h N d W) j k
      = ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) * groupFibreSumPlus ell m g h N gbits j k hj hk

/-- **(L4, unit wiring honest-stop)** OUR unit-phi wiring: the UNIT post-IQFT phi's two-register `(j,k)`
    marginal EQUALS the abstract group control-fibre `groupFibreSumPlus`.  The EXACT OUR analogue of
    `EHWiringMarginalIdentity`.  Derived from `OurWiringPartCSubgoal` by the normalization bridge L5
    (`ourWiring_of_partC`). -/
def OurWiringMarginalIdentity (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W gbits : Nat) : Prop :=
  ∀ j k (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell),
    ehTwoRegMarginalProb dim eBase (ell + m) ell
        (ourPhiUnitState eBase (ell + m) ell dim accBase n psiOut g h N d ell m W) j k
      = groupFibreSumPlus ell m g h N gbits j k hj hk

/-============================================================================
  L5 -- normalization bridge (copy of `ehWiring_of_partC`, EHPhysIdealTauState:3120).
============================================================================-/

/-- **L5 -- OUR unit wiring reduces to the raw part-(c) sub-goal.**  Since
    `ourPhiUnitState = ehUnifScalar . ourPhiPostState` (CleanPeakLaw:116) and `decoderMarginalProb`
    reads `normSq(psi i 0)`, the UNIT marginal is `|ehUnifScalar|^2 = 1/M` times the raw marginal.  Copy of
    `ehWiring_of_partC`; the `hscale` step is generic in the scaled state. -/
theorem ourWiring_of_partC (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W gbits : Nat)
    (hc : OurWiringPartCSubgoal eBase accBase n dim psiOut g h N d ell m W gbits) :
    OurWiringMarginalIdentity eBase accBase n dim psiOut g h N d ell m W gbits := by
  intro j k hj hk
  have hscale : ehTwoRegMarginalProb dim eBase (ell + m) ell
        (ourPhiUnitState eBase (ell + m) ell dim accBase n psiOut g h N d ell m W) j k
      = Complex.normSq (ehUnifScalar ell m)
        * ehTwoRegMarginalProb dim eBase (ell + m) ell
            (ourPhiPostState eBase (ell + m) ell dim accBase n psiOut g h N d W) j k := by
    unfold ehTwoRegMarginalProb decoderMarginalProb ourPhiUnitState
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    by_cases hcond : ehRawPairVal dim eBase (ell + m) ell i.val = j + 2 ^ (ell + m) * k
    · rw [if_pos hcond, if_pos hcond, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul]
    · rw [if_neg hcond, if_neg hcond, mul_zero]
  rw [hscale, hc j k hj hk, ehUnifScalar_normSq_eq_invM ell m]
  have hM : ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) ≠ 0 := by positivity
  rw [← mul_assoc, one_div_mul_cancel hM, one_mul]

/-============================================================================
  L6 -- OUR `hid` from the OUR wiring + EHNoWrap (copy of :3153).
============================================================================-/

/-- ***** L6 -- OUR `hid` (`OurPhiUnitMarginalIdentity`) FROM the OUR wiring + EHNoWrap.**  Copy of
    `ehPhiUnit_marginalIdentity_of_wiring_of_noWrap` (EHPhysIdealTauState:3153): given the OUR unit wiring
    `OurWiringMarginalIdentity` (L4/L5, honest-stopped) and the CARRIED order facts + EHNoWrap (`hnw`), the
    OUR unit-phi Born-marginal identity `OurPhiUnitMarginalIdentity` HOLDS.  The bridge is the PROVEN
    abstract no-wrap reindex `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` (consumes `hnw`).
    Produces EXACTLY the `hid` argument of `ourEH_end_to_end_clean_final` (`nx = ell+m`, `ny = ell`). -/
theorem ourPhiUnit_marginalIdentity_of_wiring_of_noWrap
    (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W gbits r : Nat)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (Nat.ModEq N (g ^ s) 1)) (hN : 0 < N) (hgbits : N ≤ 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d ≤ r)
    (hwiring : OurWiringMarginalIdentity eBase accBase n dim psiOut g h N d ell m W gbits) :
    OurPhiUnitMarginalIdentity eBase (ell + m) ell dim accBase n psiOut g h N d ell m W := by
  intro j k hj hk
  rw [hwiring j k hj hk]
  exact groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap ell m d g h N gbits r
    h_pow h_period hr h_min hN hgbits hnw j k hj hk

/-============================================================================
  SHAPE VALIDATION -- L6's output IS the `hid` the capstone consumer needs.

  `ourPhiUnit_hev_of_marginalIdentity_bare` (CleanPeakLaw:193) is the direct consumer of `hid`; it takes
  `hnxy : nx = ell+m`, `hny : ny = ell` and `hid : OurPhiUnitMarginalIdentity eBase nx ny dim ...`.  This
  lemma feeds L6's output as that `hid` (after rewriting `nx`,`ny` by the pin equations), proving L6
  produces EXACTLY the required shape -- the same reduction `ourEH_end_to_end_clean_final` performs at its
  concrete instantiation (CleanEndToEndFinal:124).
============================================================================-/

/-- **L6 feeds the capstone `hid` consumer.**  The OUR wiring + EHNoWrap (via L6) discharges the `hid`
    argument of `ourPhiUnit_hev_of_marginalIdentity_bare` at `nx = ell+m`, `ny = ell` -- confirming L6's
    conclusion is exactly the `OurPhiUnitMarginalIdentity` shape the Gidney2025 capstone requires. -/
theorem ourPhiUnit_hev_of_wiring_of_noWrap
    (eBase accBase n dim : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d ell m W gbits r tau : Nat)
    (balancedJ : Finset Nat) (hsub : balancedJ ⊆ Finset.range (2 ^ (ell + m)))
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (Nat.ModEq N (g ^ s) 1)) (hN : 0 < N) (hgbits : N ≤ 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d ≤ r)
    (hwiring : OurWiringMarginalIdentity eBase accBase n dim psiOut g h N d ell m W gbits) :
    FormalRV.Audit.Gidney2025.EHEndToEnd.OurTauEventPhi
      (FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourCleanTauEvent dim eBase ell m d tau balancedJ)
      (FormalRV.Audit.Gidney2025.CleanHovReconcile.ourPhiUnitFn
        eBase (ell + m) ell dim accBase n psiOut g h N d ell m W)
      ell m d tau balancedJ :=
  FormalRV.Audit.Gidney2025.CleanPeakLaw.ourPhiUnit_hev_of_marginalIdentity_bare
    eBase (ell + m) ell dim accBase n psiOut g h N d ell m W tau balancedJ hsub rfl rfl
    (ourPhiUnit_marginalIdentity_of_wiring_of_noWrap eBase accBase n dim psiOut g h N d ell m W gbits r
      h_pow h_period hr h_min hN hgbits hnw hwiring)

end FormalRV.Audit.Gidney2025.CleanWiring

/-! ## Verification gate. -/
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourDim_grouped
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourDim_split
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiBodyOut_xWindow_eq_bitReverse
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiBodyOut_yWindow_eq_bitReverse
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiBodyOut_split
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiPostBitReverse_state
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiPost_basis_state_sum
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourMatReindexKron_eq_basis
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiPostState_branchSum
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiPost_rawTwoReg_marginal
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourWiring_of_partC
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiUnit_marginalIdentity_of_wiring_of_noWrap
#verify_clean FormalRV.Audit.Gidney2025.CleanWiring.ourPhiUnit_hev_of_wiring_of_noWrap
