/-
  FormalRV.Shor.CFS.EHWiringPeakLaw -- Gidney 2025 A2 TERMINAL WIRING (M1: suffix reassembly).

  This file attacks `EHWiringPartCSubgoal` (EHPhysIdealTauState.lean): the ACTUAL uc_eval MSB-first
  two-register Born marginal of the QFT suffix applied to `ehPhiState` equals `M * groupFibreSumPlus`.

  ## MILESTONE 1 (the CRUX -- the suffix-reassembly branch-sum for `ehPhiState`).

  `ehPhiPostState = uc_eval(ehExpBitReverseX ; ehExpBitReverseY ; ehTwoRegIQFTmid) * ehPhiState`, and
  `ehPhiState = sum_{x,y,s'} ehAmp W * f_to_vec(ehPhiBodyOut ... x y s')`.  The reference lemma
  `ehPeriodFindingCircuitBR_postIQFT_basis_state_sum` is for the FULL welded circuit incl. ORACLE on the
  clean seed input; it does NOT exist for `uc_eval(suffix) * f_to_vec(ehPhiBodyOut ...)`.

  M1 builds it.  The STRUCTURAL FACT that makes it go through: `ehPhiBodyOut` differs from the actual
  oracle output ONLY on the interleaved target wires `target_idx i = 3*i+1 < accSpan <= gidney25Dim`
  (all in the DATA register `[0, gidney25Dim)`), so it AGREES with the oracle output on BOTH exponent
  windows `[gidney25Dim, gidney25Dim+nx+ny)` AND the scratch `[gidney25Dim+nx+ny, ...)`.  Hence:
    * the two exponent-window read-backs of `ehPhiBodyOut` are `bitReverseVal nx x` / `bitReverseVal ny y`
      (SAME as the oracle output, `ehPostOracle_xWindow_eq_bitReverse`), so the two bit-reversal stages
      recover `|x> (x) |y>` (`ehBitReverse_two_block_action`, GENERIC in the funbool);
    * the two-register IQFT then produces the product-kernel Fourier double sum
      `sum_{j,k} (IQFT nx j x * IQFT ny k y) * |ehOverwriteTwo gid nx ny (ehPhiBodyOut) j k>`
      (`ehTwoRegIQFT_expand`, GENERIC), exactly the phi analogue of the reference basis state-sum.

  This reuses the SAME QFT-kernel/reassembly machinery the reference lemma uses -- only the per-funbool
  split (`ehPhiBodyOut_split`) is new (its exponent-window read-backs come from phi's off-target agreement).

  M1b lifts to the uniform `(x,y,s')` branch sum and the raw two-register `(j,k)` Born marginal of
  `ehPhiPostState` (`ehPhiPost_rawTwoReg_marginal`), in the SAME phase-preserving fibre-sum form that
  `ehPeriodFindingCircuitBR_rawTwoReg_marginal` delivers for psi.

  M2 (the Gauss-sum) is honest-stopped at a NAMED sub-sub-goal (`EHWiringPhiGaussSum`): reindexing the
  ACTUAL phi fibre sum (over the seed-swept interleaved exact-target funbools) into the abstract group
  control-fibre `groupFibreSumPlus` requires the residue<->centered-phase Gauss-sum on the interleaved
  accumulator target, which is not a mechanical reassembly.  EHNoWrap (`hnw`) is CARRIED.

  No sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.EHPhysIdealTauState
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.Shor.CFS.EHPeriodFinding
import FormalRV.Shor.CFS.EHTwoRegBornMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (kron_vec basis_vector f_to_vec funbool_to_nat funbool_to_nat_lt
  nat_to_funbool bitReverseVal)
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps IQFT_matrix)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT)
open FormalRV.CFS.EHDirectPlusNoWrapReindex (groupFibreSumPlus
  groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open scoped BigOperators

/-! ## Section 1. phi agrees with the actual oracle output on ALL wires `>= gidney25Dim`.

    `ehPhiBodyOut` overwrites ONLY the interleaved target wires `target_idx i = 3*i+1` (`i < accBits+1`),
    all of which lie in the DATA register `[0, accSpan accBits) subseteq [0, gidney25Dim)`.  So off the
    data register -- i.e. at any wire `>= gidney25Dim`, which covers BOTH exponent windows and the whole
    scratch -- phi IS the actual oracle output.  This is the structural fact that lets the SAME suffix
    (bitrev+IQFT) machinery act on phi exactly as on psi. -/

/-- Every target wire lies strictly below `gidney25Dim` (in fact below `accSpan accBits`). -/
theorem target_idx_lt_gidney25Dim (accBits w bits numWin numP i : Nat) (hi : i < accBits + 1) :
    target_idx i < gidney25Dim accBits w bits numWin numP := by
  have h1 : target_idx i < accSpan accBits := by
    unfold target_idx accSpan loBase adder_n_qubits; omega
  have h2 : accSpan accBits <= gidney25Dim accBits w bits numWin numP := by
    unfold gidney25Dim; omega
  omega

/-- **phi = the actual oracle output on every wire `>= gidney25Dim`.**  A wire `p >= gidney25Dim` is
    strictly above every target wire (`target_idx i < gidney25Dim <= p`), so `ehPhiBodyOut`'s
    `writeTargetVal` fixes it: it equals the actual oracle output there.  This covers the two exponent
    windows and the scratch that the suffix reads. -/
theorem ehPhiBodyOut_agrees_high (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s p : Nat)
    (hp : gidney25Dim accBits w bits numWin numP <= p) :
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s p
      = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s) p :=
  ehPhiBodyOut_agrees_off_target P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s p
    (fun i hi => by
      have := target_idx_lt_gidney25Dim accBits w bits numWin numP i hi
      omega)

/-! ## Section 2. phi's exponent windows read as `bitReverseVal` (SAME as the oracle output). -/

/-- **phi's `x`-window read-back = `bitReverseVal nx x`.**  The `x`-window wires `gidney25Dim + j`
    (`j < nx`) are `>= gidney25Dim`, so phi agrees with the oracle output there
    (`ehPhiBodyOut_agrees_high`), and the oracle output's `x`-window reads `bitReverseVal nx x`
    (`ehPostOracle_xWindow_eq_bitReverse`). -/
theorem ehPhiBodyOut_xWindow_eq_bitReverse (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    funbool_to_nat nx (fun j =>
        ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
          (gidney25Dim accBits w bits numWin numP + j))
      = bitReverseVal nx x := by
  rw [funbool_to_nat_congr nx
        (fun j => ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
          (gidney25Dim accBits w bits numWin numP + j))
        (fun j =>
          Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
            (gidney25Dim accBits w bits numWin numP + j))
        (fun j _ => ehPhiBodyOut_agrees_high P ainvssOf numP w bits numWin g h N nx ny d M accBits t
          x y s (gidney25Dim accBits w bits numWin numP + j) (by omega))]
  exact ehPostOracle_xWindow_eq_bitReverse P ainvssOf numP w bits numWin g N nx ny d M accBits t
    hnumP hw hbits haccBits h2t x y s hx hy

/-- **phi's `y`-window read-back = `bitReverseVal ny y`.**  Mirror of the `x`-window read-back at base
    `gidney25Dim + nx`. -/
theorem ehPhiBodyOut_yWindow_eq_bitReverse (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    funbool_to_nat ny (fun j =>
        ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
          ((gidney25Dim accBits w bits numWin numP + nx) + j))
      = bitReverseVal ny y := by
  rw [funbool_to_nat_congr ny
        (fun j => ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
          ((gidney25Dim accBits w bits numWin numP + nx) + j))
        (fun j =>
          Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
            ((gidney25Dim accBits w bits numWin numP + nx) + j))
        (fun j _ => ehPhiBodyOut_agrees_high P ainvssOf numP w bits numWin g h N nx ny d M accBits t
          x y s ((gidney25Dim accBits w bits numWin numP + nx) + j) (by omega))]
  exact ehPostOracle_yWindow_eq_bitReverse P ainvssOf numP w bits numWin g N nx ny d M accBits t
    hnumP hw hbits haccBits h2t x y s hx hy

/-! ## Section 3. The phi post-oracle-level tensor split (phi analogue of `ehPostOracle_split`). -/

/-- **phi split.**  The phi funbool `f_to_vec (ehPhiBodyOut ...)` at the `data(gidney25Dim) ; x(nx) ;
    y(ny) ; scratch(nx+ny)` layout splits as `|data_phi> (x) |bitReverseVal x> (x) |bitReverseVal y> (x)
    |scratch>` -- EXACTLY the input `ehBitReverse_two_block_action` consumes.  The `data_phi` factor holds
    phi's overwritten target (differs from psi), but the two exponent windows and the scratch are read at
    positions `>= gidney25Dim` where phi AGREES with the oracle output -- so they carry the SAME values as
    psi's split.  Consumes `fToVec_split4` + phi's two window read-backs. -/
theorem ehPhiBodyOut_split (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    f_to_vec (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny))))
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = kron_vec
          (f_to_vec (gidney25Dim accBits w bits numWin numP)
            (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s))
          (kron_vec (basis_vector (2 ^ nx) (bitReverseVal nx x))
            (kron_vec (basis_vector (2 ^ ny) (bitReverseVal ny y))
              (f_to_vec (nx + ny) (fun j =>
                ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
                  (gidney25Dim accBits w bits numWin numP + (nx + (ny + j))))))) := by
  set out := ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s with hout
  rw [fToVec_split4 (gidney25Dim accBits w bits numWin numP) nx ny (nx + ny) out]
  have hxb : f_to_vec nx (fun j => out (gidney25Dim accBits w bits numWin numP + j))
      = basis_vector (2 ^ nx) (bitReverseVal nx x) := by
    show basis_vector (2 ^ nx)
        (funbool_to_nat nx (fun j => out (gidney25Dim accBits w bits numWin numP + j))) = _
    rw [hout, ehPhiBodyOut_xWindow_eq_bitReverse P ainvssOf numP w bits numWin g h N nx ny d M accBits t
          hnumP hw hbits haccBits h2t x y s hx hy]
  have hyb : f_to_vec ny (fun j => out (gidney25Dim accBits w bits numWin numP + (nx + j)))
      = basis_vector (2 ^ ny) (bitReverseVal ny y) := by
    show basis_vector (2 ^ ny)
        (funbool_to_nat ny (fun j => out (gidney25Dim accBits w bits numWin numP + (nx + j)))) = _
    rw [show (fun j => out (gidney25Dim accBits w bits numWin numP + (nx + j)))
          = (fun j => out ((gidney25Dim accBits w bits numWin numP + nx) + j)) from by
        funext j; rw [Nat.add_assoc],
      hout, ehPhiBodyOut_yWindow_eq_bitReverse P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t x y s hx hy]
  rw [hxb, hyb]

/-! ## Section 4. M1 CRUX -- the phi post-IQFT per-basis state-sum. -/

/-- **The post-bit-reversal phi state.**  Applying the two circuit bit-reversal stages (`x`- then
    `y`-reversal, the unfolded `ehExpBitReverseX`/`ehExpBitReverseY` at the split dimension) to phi's basis
    funbool `f_to_vec (ehPhiBodyOut ...)` rewrites the two exponent windows from `|bitReverseVal x> (x)
    |bitReverseVal y>` to the RAW `|x> (x) |y>`, leaving the phi data and scratch untouched.  Phi analogue
    of `ehPostBitReverse_state`; composes `ehPhiBodyOut_split` + `ehBitReverse_two_block_action`. -/
theorem ehPhiPostBitReverse_state (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hnx : 0 < nx) (hny : 0 < ny) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    uc_eval (map_qubits (fun q => (gidney25Dim accBits w bits numWin numP + nx) + q)
          (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom
              (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny)))))
        * (uc_eval (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q)
              (bit_reversal_swaps nx)
              : FormalRV.Framework.BaseUCom
                  (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny)))))
            * f_to_vec (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny))))
                (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s))
      = kron_vec
          (f_to_vec (gidney25Dim accBits w bits numWin numP)
            (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s))
          (kron_vec (basis_vector (2 ^ nx) x)
            (kron_vec (basis_vector (2 ^ ny) y)
              (f_to_vec (nx + ny) (fun j =>
                ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
                  (gidney25Dim accBits w bits numWin numP + (nx + (ny + j))))))) := by
  rw [ehPhiBodyOut_split P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t x y s hx hy]
  exact ehBitReverse_two_block_action (gidney25Dim accBits w bits numWin numP) nx ny (nx + ny) x y
    hnx hny hx hy _ _

/-- ***** M1 CRUX -- THE PHI POST-IQFT PER-BASIS STATE-SUM.**  `uc_eval` of the QFT SUFFIX
    `ehExpBitReverseX ; ehExpBitReverseY ; ehTwoRegIQFTmid` applied to phi's single-branch basis funbool
    `f_to_vec (ehPhiBodyOut ... x y s)` is the double Fourier superposition with the PRODUCT kernel
    `IQFT_matrix nx j<x> * IQFT_matrix ny k<y>` over outcomes `(j,k)`, on the phi data with the two
    exponent windows overwritten to `j,k`.  This is the phi analogue of
    `ehPeriodFindingCircuitBR_postIQFT_basis_state_sum` -- but for `uc_eval(suffix) * f_to_vec(ehPhiBodyOut)`
    (NO oracle unfold; the oracle is already baked into `ehPhiBodyOut` with the interleaved exact-target
    overwrite).  Composes `ehPhiPostBitReverse_state` (bit-reversals -> raw x,y on phi), `ehKron_regroup`
    (right-nested -> grouped), `ehTwoRegIQFT_expand` (two-register IQFT), threaded across the dimension
    associations with the same `matReindex` cast lemmas the reference uses. -/
theorem ehPhiPost_basis_state_sum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hnx : 0 < nx) (hny : 0 < ny) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    uc_eval (UCom.seq (UCom.seq (ehExpBitReverseX accBits w bits numWin numP nx ny)
          (ehExpBitReverseY accBits w bits numWin numP nx ny))
          (ehTwoRegIQFTmid accBits w bits numWin numP nx ny))
        * f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
            (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = Finset.sum Finset.univ (fun j : Fin (2 ^ nx) => Finset.sum Finset.univ (fun k : Fin (2 ^ ny) =>
          HSMul.hSMul (IQFT_matrix nx j (Fin.mk x hx) * IQFT_matrix ny k (Fin.mk y hy))
            (matReindex (show (2:Nat) ^ (gidney25Dim accBits w bits numWin numP + ((nx + ny) + (nx + ny)))
                = 2 ^ (selectModexpDim accBits w bits numWin numP (nx + ny))
                by rw [ehSelectModexpDim_grouped])
              (kron_vec (f_to_vec (gidney25Dim accBits w bits numWin numP)
                  (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s))
                (kron_vec (kron_vec (basis_vector (2 ^ nx) j.val) (basis_vector (2 ^ ny) k.val))
                  (f_to_vec (nx + ny) (fun i =>
                    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
                      (gidney25Dim accBits w bits numWin numP + (nx + (ny + i))))))))))  := by
  unfold ehExpBitReverseX ehExpBitReverseY ehTwoRegIQFTmid
  simp only [uc_eval_seq, Matrix.mul_assoc]
  rw [fToVec_matReindex (ehSelectModexpDim_split accBits w bits numWin numP nx ny)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)]
  rw [ucShift_matReindex (ehSelectModexpDim_split accBits w bits numWin numP nx ny)
        (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps nx)]
  rw [ucShift_matReindex (ehSelectModexpDim_split accBits w bits numWin numP nx ny)
        (fun q => gidney25Dim accBits w bits numWin numP + nx + q) (bit_reversal_swaps ny)]
  rw [ehPhiPostBitReverse_state P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hnx hny x y s hx hy]
  rw [ehKron_regroup (f_to_vec (gidney25Dim accBits w bits numWin numP)
          (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s))
        (basis_vector (2 ^ nx) x) (basis_vector (2 ^ ny) y)
        (f_to_vec (nx + ny) (fun j =>
          ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
            (gidney25Dim accBits w bits numWin numP + (nx + (ny + j))))),
      qstate_cast_eq_matReindex, matReindex_matReindex]
  rw [ucShift_matReindex (ehSelectModexpDim_grouped accBits w bits numWin numP nx ny)
        (fun q => gidney25Dim accBits w bits numWin numP + q) (twoRegQFT nx ny)]
  rw [ehTwoRegIQFT_expand (gidney25Dim accBits w bits numWin numP) nx ny (nx + ny) x y
        hnx hny hx hy]
  simp only [matReindex_sum, matReindex_smul]

/-! ## Section 5. M1b -- the phi post-IQFT branch basis superposition and raw two-register marginal. -/

/-- phi's per-`(x,y,s',j,k)` branch label (SAME shape as `EHBranch`). -/
abbrev EHPhiBranch (nx ny : Nat) : Type := EHBranch nx ny

/-- phi's per-branch amplitude: uniform `ehAmp W = 1/sqrt W` (weight `1` per exponent) times the product
    IQFT kernel `IQFT_matrix nx j<x> * IQFT_matrix ny k<y>`. -/
noncomputable def ehPhiBranchCoeff (nx ny : Nat) (W : Nat) (a : EHPhiBranch nx ny) : Complex :=
  ehAmp W * (IQFT_matrix nx a.2.2.2.1 a.1 * IQFT_matrix ny a.2.2.2.2 a.2.1)

/-- phi's per-branch basis index: the phi funbool `ehPhiBodyOut` on seed `(x,y,s')` with the two exponent
    windows overwritten to the Fourier outcomes `(j,k)`. -/
noncomputable def ehPhiBranchIdx (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (a : EHPhiBranch nx ny) : Nat :=
  funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
    (ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny
      (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t a.1.val a.2.1.val a.2.2.1)
      a.2.2.2.1.val a.2.2.2.2.val)

/-- ***** THE PHI POST-IQFT STATE AS A BRANCH BASIS SUPERPOSITION.**  `ehPhiPostState =
    uc_eval(suffix) * ehPhiState` equals a single sum over the `(x,y,s',j,k)` branches of
    `ehPhiBranchCoeff * |ehPhiBranchIdx>` -- every branch a computational basis state.  (Branch indices
    are NOT asserted distinct; collisions across branches ADD coherently, exactly what the phase-preserving
    `decoderMarginalProb_basis_sum` fibre sum handles.)  Composes linearity (`Matrix.mul_sum`,
    `Matrix.mul_smul`) with the M1 crux `ehPhiPost_basis_state_sum` + `ehMatReindexKron_eq_basis`
    reassembly. -/
theorem ehPhiPostState_branchSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hnx : 0 < nx) (hny : 0 < ny) (W : Nat) :
    ehPhiPostState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      = Finset.sum (ehBranchSet nx ny W) (fun a =>
          HSMul.hSMul (ehPhiBranchCoeff nx ny W a)
            (basis_vector (2 ^ (selectModexpDim accBits w bits numWin numP (nx + ny)))
              (ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t a))) := by
  rw [ehPhiPostState_eq_suffix_mul P ainvssOf numP w bits numWin g h N nx ny d M accBits t W,
      ehQFTSuffix]
  unfold ehPhiState
  rw [Matrix.mul_sum]
  -- flatten to the branch product set
  unfold ehBranchSet
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul,
      ehPhiPost_basis_state_sum P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hnx hny x.val y.val s x.isLt y.isLt]
  -- distribute the per-branch scalar over the (j,k) double sum, then reassemble each term
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [smul_smul,
      ehMatReindexKron_eq_basis accBits w bits numWin numP nx ny
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s)
        j.val k.val j.isLt k.isLt]
  rfl

/-- ***** THE RAW TWO-REGISTER `(j,k)` BORN MARGINAL OF `ehPhiPostState`.**  The Born marginal weight of
    jointly reading the two exponent registers as the frequency pair `(j0,k0)` on the ACTUAL post-IQFT phi
    state `ehPhiPostState` (`uc_eval(suffix) * ehPhiState` -- NO abstract stand-in) is the PHASE-PRESERVING
    fibre sum: for each basis index `i` in the `(j0,k0)` fibre, the squared modulus of the COHERENT sum of
    the `(x,y,s',j,k)`-branch amplitudes `ehPhiBranchCoeff` landing on `i`.  This is the raw two-register
    marginal `ehTwoRegMarginalProb (ehPhiPostState ...) j0 k0` that `EHWiringPartCSubgoal` reads -- the phi
    analogue of `ehPeriodFindingCircuitBR_rawTwoReg_marginal` (which is for psi, on the FULL welded circuit
    incl. oracle).  Composes `ehPhiPostState_branchSum` + `decoderMarginalProb_basis_sum`. -/
theorem ehPhiPost_rawTwoReg_marginal (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hnx : 0 < nx) (hny : 0 < ny) (W : Nat) (j0 k0 : Nat) :
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx ny
        (ehPhiPostState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W) j0 k0
      = Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)) =>
          if ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
              (gidney25Dim accBits w bits numWin numP) nx ny i.val = j0 + 2 ^ nx * k0 then
            Complex.normSq (Finset.sum ((ehBranchSet nx ny W).filter
                (fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t a
                  = i.val))
              (fun a => ehPhiBranchCoeff nx ny W a))
          else 0) := by
  unfold ehTwoRegMarginalProb
  rw [ehPhiPostState_branchSum P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hnx hny W,
      decoderMarginalProb_basis_sum (selectModexpDim accBits w bits numWin numP (nx + ny))
        (fun i => ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
          (gidney25Dim accBits w bits numWin numP) nx ny i)
        (ehBranchSet nx ny W) (ehPhiBranchCoeff nx ny W)
        (ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t) (j0 + 2 ^ nx * k0)]

/-! ## Section 6. M2 -- the honest-stopped Gauss-sum, and the discharge of `EHWiringPartCSubgoal`.

    M1/M1b delivered `ehPhiPost_rawTwoReg_marginal`: the ACTUAL raw MSB-first two-register `(j,k)` Born
    marginal of `ehPhiPostState` is the EXPLICIT phase-preserving fibre sum

        `sum_i [rawPair i = j + 2^(ell+m)*k] * normSq(sum_{branches a: ehPhiBranchIdx a = i} ehPhiBranchCoeff a)`.

    M2 must show this equals `M * groupFibreSumPlus ell m g h N gbits j k`, where (`fiberCtrl_apply_combine`)

        `groupFibreSumPlus = sum_{i:Fin 2^gbits} normSq(sum_{x} sum_{y: ehCfsTarget x y = i}
            ehInput x y * IQFT_matrix (ell+m) j<x> * IQFT_matrix ell k<y>)`.

    The residual analytic content -- where M2 STOPS -- is the reindex of the ACTUAL fibre into the GROUP
    fibre.  It is NOT a mechanical reassembly, for TWO coupled reasons:

    (S1) SEED SWEEP + INTERLEAVED TARGET.  A phi branch `(x,y,s',j',k')` lands on the FULL funbool
      `i = ehOverwriteTwo(ehPhiBodyOut x y s') j' k'`, whose interleaved accumulator target holds
      `s' + ehCfsTarget g h N x y mod 2^(accBits+1)` (NOT a contiguous `gbits`-wide group window) and which
      carries the residue ancillas `resBitIdx = (g^(x+d*y) mod P_j).testBit k`.  Collapsing the `s'` sweep
      (with the `ehAmp W = 1/sqrt W` weight) and the residue register onto the bare group element
      `ehCfsTarget x y` -- so the FINE full-funbool fibre coarsens to the group fibre -- is the seed/residue
      partial trace.

    (S2) FIBRE REINDEX `e = x + d*y` (needs EHNoWrap).  Two branches with the SAME group element
      `ehCfsTarget x y` but DIFFERENT `e = x + d*y` carry DIFFERENT residues (residues track `e`, not the
      group element), hence land on DIFFERENT full funbools `i`; the group fibre recombines them only after
      the injective reindex `e = x + d*y` (injective exactly under `hnw : 2^(ell+m) + 2^ell*d <= r`, EHNoWrap),
      followed by the residue<->centered-phase Gauss (character) sum that turns the IQFT product kernel into
      the group control-fibre amplitude and produces the `M = 2^(ell+m)*2^ell` normalization.

    This is EXACTLY the residue<->centered-phase Gauss-sum on the ACTUAL circuit-state marginal that the
    repo audit records as the genuinely-absent `~600-line` identity.  We NAME it (`EHWiringPhiGaussSum`,
    carrying EHNoWrap) and STOP -- we do NOT posit it as `rfl`, nor substitute an abstract stand-in for the
    ACTUAL marginal.  `EHWiringPartCSubgoal` is then discharged FROM `EHWiringPhiGaussSum` by rewriting its
    LHS with the PROVEN M1b marginal `ehPhiPost_rawTwoReg_marginal`. -/

/-- **(star) THE PRECISE M2 HONEST-STOP SUB-GOAL (the residue<->centered-phase Gauss-sum).**  For every
    in-range control outcome `(j,k)`, the M1b-PROVEN EXPLICIT phase-preserving fibre sum of the ACTUAL
    `ehPhiPostState` two-register marginal (the LHS of `EHWiringPartCSubgoal` after `ehPhiPost_rawTwoReg_marginal`)
    equals `M = 2^(ell+m)*2^ell` times the abstract group control-fibre sum `groupFibreSumPlus`.  This is
    the seed/residue partial trace (S1) + the EHNoWrap fibre reindex `e = x+d*y` + the residue Gauss-sum (S2)
    -- carried as a `Prop` with EHNoWrap (`hnw`) EXPLICIT, honest-stopped, NOT proven here.  `gbits` is the
    group register width (`N <= 2^gbits`); `hnw` is EHNoWrap. -/
def EHWiringPhiGaussSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat) : Prop :=
  forall j k (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell), 2 ^ (ell + m) + 2 ^ ell * d <= r ->
    Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) =>
        if ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
                = i.val))
            (fun a => ehPhiBranchCoeff (ell + m) ell W a))
        else 0)
      = ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) * groupFibreSumPlus ell m g h N gbits j k hj hk

/-! ## Section 6b. STEP A (mechanical, PROVEN): on the `(j,k)` fibre the branch outcome pair collapses. -/

/-- **The two exponent windows of a phi branch index read back `(j',k')`.**  For any branch
    `a = (x,y,s',j',k')`, reading the `x`-window and `y`-window of `ehPhiBranchIdx a` (via the joint raw
    decoder `ehRawPairVal`) returns `j' + 2^(ell+m)*k'` -- the branch's OWN Fourier outcome pair, because
    `ehPhiBranchIdx` is `ehOverwriteTwo (...) j' k'` and the two windows lie inside the selected dimension.
    Reuses `ehOverwriteTwo_x_value` / `ehOverwriteTwo_y_value` + `ehRawPairVal`. -/
theorem ehPhiBranchIdx_rawPair (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (a : EHPhiBranch nx ny) :
    ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx ny
        (ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t a)
      = a.2.2.2.1.val + 2 ^ nx * a.2.2.2.2.val := by
  unfold ehPhiBranchIdx ehRawPairVal
  have hgid : accSpan accBits <= gidney25Dim accBits w bits numWin numP := by
    unfold gidney25Dim; exact Nat.le_add_right _ _
  have hx : rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
      (gidney25Dim accBits w bits numWin numP) nx
      (funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
        (ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny
          (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t a.1.val a.2.1.val a.2.2.1)
          a.2.2.2.1.val a.2.2.2.2.val)) = a.2.2.2.1.val :=
    ehOverwriteTwo_x_value (gidney25Dim accBits w bits numWin numP) nx ny
      (selectModexpDim accBits w bits numWin numP (nx + ny)) _ a.2.2.2.1.val a.2.2.2.2.val a.2.2.2.1.isLt
      (fun i hi => by unfold selectModexpDim; omega)
  have hy : rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
      (gidney25Dim accBits w bits numWin numP + nx) ny
      (funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
        (ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny
          (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t a.1.val a.2.1.val a.2.2.1)
          a.2.2.2.1.val a.2.2.2.2.val)) = a.2.2.2.2.val :=
    ehOverwriteTwo_y_value (gidney25Dim accBits w bits numWin numP) nx ny
      (selectModexpDim accBits w bits numWin numP (nx + ny)) _ a.2.2.2.1.val a.2.2.2.2.val a.2.2.2.2.isLt
      (fun i hi => by unfold selectModexpDim; omega)
  rw [hx, hy]

/-- **On the `(j,k)` fibre a contributing phi branch has outcome pair EXACTLY `(j,k)`.**  If a branch
    `a = (x,y,s',j',k')` lands on a funbool `i` whose two windows read the pair `(j,k)` (the fibre
    condition `ehRawPairVal i = j + 2^(ell+m)*k`, with `j < 2^(ell+m)`), then `j' = j` and `k' = k`: the
    branch overwrote those very windows with its own `(j',k')`, so `(j',k') = (j,k)`.  This is the S0
    fibre-collapse that pins the Fourier outcome and lets the coefficient factor.  Reuses
    `ehPhiBranchIdx_rawPair` + base-`2^(ell+m)` uniqueness (`ehRawPairVal_eq_iff`). -/
theorem ehPhiBranch_pair_of_fibre (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (a : EHPhiBranch nx ny) (i j k : Nat)
    (hj : j < 2 ^ nx)
    (hidx : ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t a = i)
    (hfib : ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx ny i = j + 2 ^ nx * k) :
    a.2.2.2.1.val = j /\ a.2.2.2.2.val = k := by
  have hraw := ehPhiBranchIdx_rawPair P ainvssOf numP w bits numWin g h N nx ny d M accBits t a
  rw [hidx, hfib] at hraw
  -- hraw : j + 2 ^ nx * k = a.j'.val + 2 ^ nx * a.k'.val ; both j, a.j'.val < 2 ^ nx.
  have hjp : a.2.2.2.1.val < 2 ^ nx := a.2.2.2.1.isLt
  have hxeq : a.2.2.2.1.val = j := by
    have h1 : (j + 2 ^ nx * k) % 2 ^ nx = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have h2 : (a.2.2.2.1.val + 2 ^ nx * a.2.2.2.2.val) % 2 ^ nx = a.2.2.2.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjp]
    rw [hraw] at h1; rw [h1] at h2; exact h2.symm
  refine And.intro hxeq ?_
  have hmul : 2 ^ nx * k = 2 ^ nx * a.2.2.2.2.val := by omega
  exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos nx) hmul).symm

/-- **On the `(j,k)` fibre the branch coefficient FACTORS to the pinned kernel.**  For a branch `a` that
    lands on a funbool `i` in the `(j,k)` fibre (so `a.j' = j`, `a.k' = k` by `ehPhiBranch_pair_of_fibre`),
    `ehPhiBranchCoeff a` equals `ehAmp W * IQFT_matrix (ell+m) <j> x * IQFT_matrix ell <k> y` -- the Fourier
    outcome is pinned to `(j,k)` and only the input `(x,y)` (`= a.1, a.2.1`) still varies.  This is the
    payoff of STEP A: after this rewrite the inner coherent sum no longer ranges over `(j',k')`. -/
theorem ehPhiBranchCoeff_factor_on_fibre (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (a : EHPhiBranch nx ny) (i j k : Nat)
    (hj : j < 2 ^ nx) (hk : k < 2 ^ ny)
    (hidx : ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t a = i)
    (hfib : ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx ny i = j + 2 ^ nx * k) (W : Nat) :
    ehPhiBranchCoeff nx ny W a
      = ehAmp W * (IQFT_matrix nx (Fin.mk j hj) a.1 * IQFT_matrix ny (Fin.mk k hk) a.2.1) := by
  have hpair := ehPhiBranch_pair_of_fibre P ainvssOf numP w bits numWin g h N nx ny d M accBits t
    a i j k hj hidx hfib
  have hjv : a.2.2.2.1 = (Fin.mk j hj) := Fin.ext hpair.1
  have hkv : a.2.2.2.2 = (Fin.mk k hk) := Fin.ext hpair.2
  unfold ehPhiBranchCoeff
  rw [hjv, hkv]

/-! ## Section 6c. The SHARPENED irreducible core `EHWiringPhiCharSum` (STEP A already discharged).

    STEP A (`ehPhiBranchIdx_rawPair`, `ehPhiBranch_pair_of_fibre`, `ehPhiBranchCoeff_factor_on_fibre`) is
    now PROVEN: on the `(j,k)` fibre the Fourier outcome pair of every contributing branch is pinned to
    `(j,k)` and the branch coefficient factors to `ehAmp W * IQFT_matrix (ell+m) <j> x * IQFT_matrix ell <k> y`
    (only the INPUT `(x,y)` -- and the seed `s'` inside the fibre index -- still vary).  This lets us state a
    STRICTLY SHARPER named core `EHWiringPhiCharSum` in which the inner coherent sum carries the PINNED
    kernel instead of the general `ehPhiBranchCoeff`.  The residue<->centered-phase Gauss/character sum + the
    EHNoWrap seed/residue reindex are UNCHANGED (they are the genuinely-analytic core); STEP A -- the branch
    outcome-pair collapse and coefficient factoring -- is no longer part of the obligation.  We prove
    `EHWiringPhiCharSum -> EHWiringPhiGaussSum` (STEP A discharged inside the `Finset.sum_congr` on the fibre
    filter), so the whole downstream chain can be rethreaded through the SHARPER core. -/

/-- **(star) SHARPENED M2 CORE (STEP A discharged).**  Identical to `EHWiringPhiGaussSum` EXCEPT the inner
    coherent branch sum uses the PINNED kernel coefficient `ehAmp W * IQFT_matrix (ell+m) <j> a.x *
    IQFT_matrix ell <k> a.y` (Fourier outcome collapsed to `(j,k)`) instead of the general
    `ehPhiBranchCoeff`.  Equivalent to `EHWiringPhiGaussSum` via the PROVEN STEP-A factoring
    (`ehWiringPhiGaussSum_of_charSum`); this is the residue/seed/character-sum residual with the mechanical
    outcome-pair bookkeeping already removed.  EHNoWrap (`hnw`) carried EXPLICITLY, honest-stopped. -/
def EHWiringPhiCharSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat) : Prop :=
  forall j k (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell), 2 ^ (ell + m) + 2 ^ ell * d <= r ->
    Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) =>
        if ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
                = i.val))
            (fun a => ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j hj) a.1
                * IQFT_matrix ell (Fin.mk k hk) a.2.1)))
        else 0)
      = ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) * groupFibreSumPlus ell m g h N gbits j k hj hk

/-- **SHARPENED CORE -> ORIGINAL GAUSS-SUM (STEP A discharged).**  The pinned-kernel core
    `EHWiringPhiCharSum` implies the original `EHWiringPhiGaussSum`: on each `(j,k)` fibre every branch in the
    filter satisfies the fibre condition, so `ehPhiBranchCoeff_factor_on_fibre` rewrites its coefficient to the
    pinned kernel term-by-term (a `Finset.sum_congr` over the filtered set), matching the two inner sums. -/
theorem ehWiringPhiGaussSum_of_charSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat)
    (hc : EHWiringPhiCharSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r) :
    EHWiringPhiGaussSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r := by
  intro j k hj hk hnw
  rw [<- hc j k hj hk hnw]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hcond : ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
      (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j + 2 ^ (ell + m) * k
  . rw [if_pos hcond, if_pos hcond]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hidx : ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a = i.val :=
      (Finset.mem_filter.mp ha).2
    exact ehPhiBranchCoeff_factor_on_fibre P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
      a i.val j k hj hk hidx hcond W
  . rw [if_neg hcond, if_neg hcond]

/-- ***** M1+M2 -> `EHWiringPartCSubgoal`.**  Given the honest-stopped M2 Gauss-sum `EHWiringPhiGaussSum`
    (carrying EHNoWrap `hnw`), the ACTUAL raw MSB-first two-register `(j,k)` Born marginal of the QFT-suffix
    applied to `ehPhiState` -- `ehTwoRegMarginalProb (ehPhiPostState ...) j k` -- equals `M * groupFibreSumPlus`.
    The LHS is rewritten by the M1b-PROVEN `ehPhiPost_rawTwoReg_marginal` into the explicit fibre sum, which
    `EHWiringPhiGaussSum` equates to `M * groupFibreSumPlus`.  NO abstract stand-in for the marginal; the ONLY
    carried piece is the named M2 Gauss-sum + EHNoWrap. -/
theorem ehWiringPartC_of_phiGaussSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hgauss : EHWiringPhiGaussSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r) :
    EHWiringPartCSubgoal P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits := by
  intro j k hj hk
  rw [ehPhiPost_rawTwoReg_marginal P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
        hnumP hw hbits haccBits h2t (by omega) hell W j k]
  exact hgauss j k hj hk hnw

/-! ## Section 7. The A2 additive endpoint, CONDITIONAL on the named M2 Gauss-sum + EHNoWrap.

    Threading the M1+M2 discharge `ehWiringPartC_of_phiGaussSum` through the PROVEN normalization bridge
    `ehWiring_of_partC` (`EHWiringPartCSubgoal -> EHWiringMarginalIdentity`) and the PROVEN A2 transfer
    `ehPhiUnit_A2_transfer_prime`, the Gidney2025 A2 additive success endpoint

        `idealTauPlusSuccessMass - 2*sqrt(2*eps/S) <= ehWeldedTauSuccessMass`

    holds with the ONLY remaining analytic inputs being the named M2 Gauss-sum `EHWiringPhiGaussSum` and the
    carried order-size assumption EHNoWrap (`hnw`), plus the mechanical order/N conditions.  When
    `EHWiringPhiGaussSum` is discharged (M2), the endpoint is UNCONDITIONAL modulo Assumptions 1&2 + EHNoWrap
    -- the A2 TERMINAL.  M1 (the suffix reassembly, `ehPhiPost_rawTwoReg_marginal`) is PROVEN and consumed
    inside `ehWiringPartC_of_phiGaussSum`. -/
theorem ehPhiUnit_A2_transfer_of_phiGaussSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau S eps gbits r : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (hQfit : N / 2 ^ t <= 2 ^ accBits) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hP : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnwTrunc : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ (ell + m) -> y < 2 ^ ell -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
    (hdistN : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    -- the named M2 Gauss-sum (the SOLE remaining analytic input; M1 already PROVEN and consumed):
    (hgauss : EHWiringPhiGaussSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r) :
    idealTauPlusSuccessMass ell m d tau balancedJ
        - 2 * Real.sqrt (2 * ((eps : Real) / S))
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ :=
  ehPhiUnit_A2_transfer_prime P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau S eps gbits r
    balancedJ hsub hnumP hw hbits haccBits h2t hell hm hW hWfit hQfit hNq hS hP hnwTrunc hfitPhi hfa hfb
    hdist hdistN hmask h_pow h_period hr h_min hgbits hnw
    (ehWiring_of_partC P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits
      (ehWiringPartC_of_phiGaussSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r
        hnumP hw hbits haccBits h2t hell hm hnw hgauss))

/-! ## Section 7b. The A2 endpoint through the SHARPENED core `EHWiringPhiCharSum` (STEP A discharged).

    Same A2 additive endpoint, but the SOLE remaining analytic input is now the SHARPENED core
    `EHWiringPhiCharSum` (the Fourier-outcome collapse + coefficient factoring already discharged by STEP A).
    Routes through `ehWiringPhiGaussSum_of_charSum` then the existing `ehPhiUnit_A2_transfer_of_phiGaussSum`. -/

/-- **SHARPENED core -> `EHWiringPartCSubgoal`.**  `EHWiringPhiCharSum` (STEP A discharged) suffices for the
    part-(c) sub-goal: convert it to the original `EHWiringPhiGaussSum` (`ehWiringPhiGaussSum_of_charSum`),
    then apply the existing `ehWiringPartC_of_phiGaussSum`. -/
theorem ehWiringPartC_of_phiCharSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hchar : EHWiringPhiCharSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r) :
    EHWiringPartCSubgoal P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits :=
  ehWiringPartC_of_phiGaussSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r
    hnumP hw hbits haccBits h2t hell hm hnw
    (ehWiringPhiGaussSum_of_charSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r hchar)

/-- ***** THE A2 ADDITIVE ENDPOINT THROUGH THE SHARPENED CORE.**  Identical to
    `ehPhiUnit_A2_transfer_of_phiGaussSum` but the SOLE remaining analytic input is the SHARPENED core
    `EHWiringPhiCharSum` (STEP A -- Fourier-outcome collapse + coefficient factoring -- already PROVEN and no
    longer part of the obligation).  When `EHWiringPhiCharSum` is discharged the endpoint is UNCONDITIONAL
    modulo Assumptions 1&2 + EHNoWrap. -/
theorem ehPhiUnit_A2_transfer_of_phiCharSum (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau S eps gbits r : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (hQfit : N / 2 ^ t <= 2 ^ accBits) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hP : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnwTrunc : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ (ell + m) -> y < 2 ^ ell -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
    (hdistN : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    -- the SHARPENED M2 core (STEP A already PROVEN and consumed):
    (hchar : EHWiringPhiCharSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r) :
    idealTauPlusSuccessMass ell m d tau balancedJ
        - 2 * Real.sqrt (2 * ((eps : Real) / S))
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ :=
  ehPhiUnit_A2_transfer_of_phiGaussSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau S eps
    gbits r balancedJ hsub hnumP hw hbits haccBits h2t hell hm hW hWfit hQfit hNq hS hP hnwTrunc hfitPhi
    hfa hfb hdist hdistN hmask h_pow h_period hr h_min hgbits hnw
    (ehWiringPhiGaussSum_of_charSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r hchar)

/-! ## Section 8. Committed non-vacuity: `EHWiringPartCSubgoal` is SUM-CONSISTENT (both sides sum to `M`).

    The M2 target `EHWiringPartCSubgoal` is a pointwise equation `(actual marginal) = M * groupFibreSumPlus`.
    It is NOT sum-obstructed: summing BOTH sides over `(j,k)` gives `M`.  The LHS total is the raw phi
    marginal total `= normSq(ehPhiPostState) = normSq(ehPhiState) = M = 2^(ell+m)*2^ell`
    (`ehTwoRegMarginalProb_total_eq_normSq` + `ehPhiPostState_normSq_eq_pre` + `ehPhiState_normSq_eq_M`);
    the RHS total is `M * (sum of groupFibreSumPlus) = M * 1 = M` under EHNoWrap (`groupFibreSumPlus` sums
    to `ehCircuitMeasProbPlus` sums to `1`, `ehCircuitMeasProbPlus_total_eq_one`).  So the carried M2 Gauss-sum
    is the correct, satisfiable equation -- committed non-vacuity for the honest-stop. -/
theorem ehWiringPartC_sum_consistent (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hN : 0 < N) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hfitPhi : forall x y s, x < 2 ^ (ell + m) -> y < 2 ^ ell -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
          ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell
            (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) j.val k.val)))
      = (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
            ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
              * groupFibreSumPlus ell m g h N gbits j.val k.val j.isLt k.isLt))) := by
  -- LHS: raw two-register marginal total = normSq(ehPhiPostState) = normSq(ehPhiState) = M.
  rw [ehTwoRegMarginalProb_total_eq_normSq (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W),
      ehPhiPostState_normSq_eq_pre P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W
        (by omega) hell,
      ehPhiState_normSq_eq_M P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W
        hnumP hw hbits haccBits h2t hW hfitPhi]
  -- RHS: M * (sum of groupFibreSumPlus) = M * (sum of ehCircuitMeasProbPlus) = M * 1 = M.
  have hrhs : (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
          ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
            * groupFibreSumPlus ell m g h N gbits j.val k.val j.isLt k.isLt)))
      = ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
        * (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
            Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
              ehCircuitMeasProbPlus ell m d j.val k.val))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap ell m d g h N gbits r h_pow h_period hr
      h_min hN hgbits hnw j.val k.val j.isLt k.isLt]
  rw [hrhs, ehCircuitMeasProbPlus_total_eq_one ell m d, mul_one]
  push_cast; ring

/-! ## Section 8b. Committed non-vacuity for the SHARPENED core `EHWiringPhiCharSum`.

    The sharpened core is ALSO sum-consistent: for each `(j,k)` its explicit fibre LHS equals the ORIGINAL
    Gauss-sum LHS (the STEP-A factoring is a per-fibre `Finset.sum_congr`, `ehPhiBranchCoeff_factor_on_fibre`),
    which the M1b marginal `ehPhiPost_rawTwoReg_marginal` identifies with the RAW phi Born marginal.  Summing
    over `(j,k)` and chaining to `ehWiringPartC_sum_consistent` gives both sides `= M`.  So the SHARPENED core
    is the correct, satisfiable equation -- committed non-vacuity for the STEP-A-discharged honest-stop. -/

/-- **The SHARPENED-core fibre LHS equals the RAW phi Born marginal (per `(j,k)`).**  For an in-range control
    pair `(j,k)`, the explicit pinned-kernel fibre sum (the LHS body of `EHWiringPhiCharSum`) equals the raw
    two-register `(j,k)` Born marginal of `ehPhiPostState`.  Composes STEP-A factoring (backwards, term-by-term
    on each fibre filter) with the M1b marginal `ehPhiPost_rawTwoReg_marginal`.  This is the reusable per-fibre
    identity underlying both the CharSum -> GaussSum bridge and the CharSum non-vacuity. -/
theorem ehCharSumLHS_eq_rawMarginal (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (j k : Nat) (hj : j < 2 ^ (ell + m))
    (hk : k < 2 ^ ell) :
    Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) =>
        if ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
                = i.val))
            (fun a => ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j hj) a.1
                * IQFT_matrix ell (Fin.mk k hk) a.2.1)))
        else 0)
      = ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
          (gidney25Dim accBits w bits numWin numP) (ell + m) ell
          (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) j k := by
  rw [ehPhiPost_rawTwoReg_marginal P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
        hnumP hw hbits haccBits h2t (by omega) hell W j k]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hcond : ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
      (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j + 2 ^ (ell + m) * k
  . rw [if_pos hcond, if_pos hcond]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hidx : ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a = i.val :=
      (Finset.mem_filter.mp ha).2
    exact (ehPhiBranchCoeff_factor_on_fibre P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
      a i.val j k hj hk hidx hcond W).symm
  . rw [if_neg hcond, if_neg hcond]

/-- **(star) SHARPENED-CORE SUM-CONSISTENCY (committed non-vacuity).**  Summing the SHARPENED core's explicit
    pinned-kernel fibre LHS over all `(j,k)` gives the same value `M` as summing the RHS `M * groupFibreSumPlus`
    -- both totals are `M = 2^(ell+m)*2^ell`.  So `EHWiringPhiCharSum` is a genuine, satisfiable equation (not
    vacuous, not sum-obstructed).  Reduces per-fibre to the RAW phi marginal (`ehCharSumLHS_eq_rawMarginal`) and
    chains to `ehWiringPartC_sum_consistent`. -/
theorem ehWiringPhiCharSum_sum_consistent (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hN : 0 < N) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hfitPhi : forall x y s, x < 2 ^ (ell + m) -> y < 2 ^ ell -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
          Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) =>
              if ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
                  (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j.val + 2 ^ (ell + m) * k.val then
                Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
                    (fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
                      = i.val))
                  (fun a => ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j.val j.isLt) a.1
                      * IQFT_matrix ell (Fin.mk k.val k.isLt) a.2.1)))
              else 0))))
      = (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
            ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
              * groupFibreSumPlus ell m g h N gbits j.val k.val j.isLt k.isLt))) := by
  rw [<- ehWiringPartC_sum_consistent P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r
        hnumP hw hbits haccBits h2t hell hm hW h_pow h_period hr h_min hN hgbits hnw hfitPhi]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  exact ehCharSumLHS_eq_rawMarginal P ainvssOf numP w bits numWin g h N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm j.val k.val j.isLt k.isLt

#verify_clean target_idx_lt_gidney25Dim
#verify_clean ehPhiBodyOut_agrees_high
#verify_clean ehPhiBodyOut_xWindow_eq_bitReverse
#verify_clean ehPhiBodyOut_yWindow_eq_bitReverse
#verify_clean ehPhiBodyOut_split
#verify_clean ehPhiPostBitReverse_state
#verify_clean ehPhiPost_basis_state_sum
#verify_clean ehPhiPostState_branchSum
#verify_clean ehPhiPost_rawTwoReg_marginal
#verify_clean ehWiringPartC_of_phiGaussSum
#verify_clean ehPhiUnit_A2_transfer_of_phiGaussSum
#verify_clean ehWiringPartC_sum_consistent
-- STEP A (the mechanical Fourier-outcome collapse + coefficient factoring), PROVEN:
#verify_clean ehPhiBranchIdx_rawPair
#verify_clean ehPhiBranch_pair_of_fibre
#verify_clean ehPhiBranchCoeff_factor_on_fibre
-- SHARPENED core (STEP A discharged) + bridge to the original obligation + rethreaded A2 endpoint:
#verify_clean ehWiringPhiGaussSum_of_charSum
#verify_clean ehWiringPartC_of_phiCharSum
#verify_clean ehPhiUnit_A2_transfer_of_phiCharSum
-- committed non-vacuity for the SHARPENED core (both sides sum to M):
#verify_clean ehCharSumLHS_eq_rawMarginal
#verify_clean ehWiringPhiCharSum_sum_consistent

end FormalRV.CFS
