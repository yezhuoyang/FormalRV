/-
  FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone — welding the Round-86 from-|0…0⟩ two-coset prep
  onto the R77/from-wireLayoutInput AtMul success capstone (Round 87).
  ════════════════════════════════════════════════════════════════════════════

  Round 86 (`EHMulTwoCosetPlacement`) built the real from-|0…0⟩ two-coset contiguous-source prep
  `contigTwoCosetPrepWithScratch`, carrying `|0…0⟩` to `(|1⟩ ⊗ cw0 ⊗ cw1 ⊗ |0…0⟩_rest) ⊗ (clean 2·bits
  scratch)`, on the register `totalTC bits restDim` with coset-block width `bits = cm+rest`.

  The R77 AtMul success capstone (`EHMulInitPrep.…_from_wireLayoutInput`) takes as its physical input
  `ehTwoBaseAtMulInitState`, which places `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm` — the SAME
  ordinary two-coset source, but written at the footprint width `eBaseDefaultVMul wEmax wMmax bits`.

  These two source objects were, until now, only KNOWN to be equal in the reader's head: one file emits the
  source on register `1+(bits+(bits+restDim))`, the other consumes it on register `eBaseDefaultVMul`.  This file
  discharges that gap with a genuine STATE + DIMENSION weld:

   • `contigSum_width_recast` — the single load-bearing bridge: the split-factor coset sum at width
     `1+(bits+(bits+restDim))`, transported by the one register cast `colReindex hdim`, IS
     `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm` at width `eBaseDefaultVMul`.  The funbool
     `contigFunAtMul` is width-agnostic, so the cast passes through `∑/•/f_to_vec` cleanly (R86
     `colReindex_{sum,smul,f_to_vec}`).

   • `contigTwoCosetPrepWithScratch_source_recast` — CONSUMES the bridge: the R86 prep's output source band,
     transported by the same cast, IS `contigTwoCosetUniformStateAtMul` (⊗ the clean 2·bits scratch).  This is
     the exact object `dataWireRouteGateAtMul`/`ehTwoBaseAtMulInitState` consume — so the two files now provably
     compose at the SOURCE level.

  Round 88 CLOSES the full from-|0…0⟩ INITIALIZATION (Deliverable A/B):
   • `ehTwoBaseAtMulInitGateWithScratch` — a REAL `BaseUCom` from `|0…0⟩`: `UCom.seq` of the recast two-coset prep
     ; the data-band wire-routing SWAP network ; the exponent Hadamard placement, on the register
     `(eBaseDefaultVMul + Le) + 2·(cm+rest)`.
   • `uc_eval_ehTwoBaseAtMulInitGateWithScratch` — `uc_eval (initGate) · |0…0⟩ = ehTwoBaseAtMulInitState ⊗
     (clean 2·(cm+rest) scratch)`, in the EXACT clean form.  The "no-swap" insight: the prep-scratch and the
     exponent band are BOTH `|0…0⟩`, so they merge into one clean block that `expPlacementPrepAtMul` splits
     (Hadamarding the exponent part, leaving the scratch), needing only re-association, not a wire permutation.

  Round 88 also CLOSES the from-|0…0⟩ PHYSICAL SUCCESS CAPSTONE (Deliverable C/D):
   • `liftPermLowFix` / `permState_liftPermLowFix_kron` (Deliverable C) — the scratch-transport of any `permState`:
     the lift of a core basis-perm `σ` that fixes the low `s` scratch bits satisfies `permState (liftPermLowFix σ s)
     (kron_vec A B) = kron_vec (permState σ A) B` (general in `B`); `permState_cosetBandSwap_kron_basis0` is the
     `cosetBandSwapVMul` specialization onto a clean `basis0`.
   • `adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_zero_with_prepScratch`
     (Deliverable D) — the SAME `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` bound under `EHNoWrap S` as
     `…_from_wireLayoutInput`, but the physical input is now the LITERAL from-|0…0⟩ init circuit `uc_eval
     (ehTwoBaseAtMulInitGateWithScratch …) · basis0 fullDim`, with every pipeline stage lifted over the prep
     scratch (oracle ; bit-reversal ; QFT via `map_qubits id` + `control_register`; `permState` via the C lift;
     `colReindex` via `colReindex_kron_left`), the scratch stripped by `prob_partial_meas_kron_basis0`.  This is the
     coherent-QFT semantic success of the EH partial-window oracle, PROVED from `|0…0⟩` with EXPLICIT prep scratch.

  HONEST SCOPE (out of this file): concrete `EHNoWrap` witness; semi-classical / recycled QFT; same-object resource
  counting.  These remain open, as documented in `SemanticLedger`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCosetPlacement
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulInitPrep
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone

open FormalRV.Framework (uc_eval kron_vec f_to_vec uc_eval_seq_mul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (contigFunAtMul contigTwoCosetUniformStateAtMul contigTwoCosetUniformStateAtMul_split_factor
   cosetWindowLSBState)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
  (contigTwoCosetPrepWithScratch uc_eval_contigTwoCosetPrepWithScratch
   colReindex_sum colReindex_smul colReindex_f_to_vec basis0_eq_ftv colReindex_basis0
   colReindex_colReindex_symm)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex uc_eval_dimcast_mul)
open FormalRV.SQIRPort (map_qubits uc_eval_control_register_circuit_kron_vec wellTyped_map_qubits_shift)
open FormalRV.QFT.TwoRegisterQFT (wellTyped_map_qubits_id_embed)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork (wirePermSwapGate wirePermSwapGate_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
  (twoCosetInterleavedPrep twoCosetInterleavedPrepTC naturalDim_eq_totalTC wellTyped_dimcast
   singleCosetLSBPrepClean_wellTyped basis0_split)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (reorderGateTwoCoset reorderPerm)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (dataWireRouteGateAtMul dataWireRouteGateAtMul_uc_eval dataWireRouteAtMul expPlacementPrepAtMul
   expPlacementPrepAtMul_weld ehTwoBaseAtMulInitState eBaseDefaultVMul_pos)
open FormalRV.Shor.SelectedCosetFootprintSuperposition (wireBasisPerm)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW prefixW_widthsOf widthsOf numWindows prefixW_mono prefixW_concat_high prefixW_succ
   concatWidths mixedScheduleV mixedInvScheduleV widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehWindowInPlaceReducedFoldAtMul_wellTyped)
open FormalRV.Framework (UCom)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse flatControlBitReverse_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist (liftedTwoRegQFT_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (foldIdealStateAtMul_ehInput_eq_initState
   adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_wireLayoutInput)
open FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep (prob_partial_meas_kron_basis0)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)

/-! ### §1. The load-bearing width-reconciliation bridge. -/

/-- **★★★ The source-state width reconciliation.**  The contiguous two-coset coset sum written at the split
    register width `1+(bits+(bits+restDim))`, transported by the single register cast `colReindex hdim`, IS the
    footprint-width object `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm` (at `eBaseDefaultVMul`).  The
    funbool `contigFunAtMul bits va vy` does not depend on the register width, so the cast distributes through the
    coset double sum and the two scalars (`colReindex_sum`/`colReindex_smul`) and turns each width-`(1+(bits+
    (bits+restDim)))` `f_to_vec` into the width-`eBaseDefaultVMul` `f_to_vec` of the SAME funbool
    (`colReindex_f_to_vec`) — which is exactly the definition of `contigTwoCosetUniformStateAtMul`. -/
theorem contigSum_width_recast (wEmax wMmax bits N cm restDim : Nat)
    (hdim : 1 + (bits + (bits + restDim)) = eBaseDefaultVMul wEmax wMmax bits) :
    colReindex hdim
        (∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits (va : Nat) (vy : Nat)))
      = contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm := by
  simp_rw [colReindex_sum, colReindex_smul, colReindex_f_to_vec hdim]
  rfl

/-- **★★ The R86 prep's SOURCE BAND is the capstone's source object (up to the register cast).**  The source
    band the R86 prep emits — `|1⟩ ⊗ cw0 ⊗ cw1 ⊗ |0…0⟩_rest` — transported by the single register cast
    `colReindex hdim`, IS `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm`.  Via the split-factor identity
    (backwards) + `contigSum_width_recast`.  This is the exact object `dataWireRouteGateAtMul` /
    `ehTwoBaseAtMulInitState` consume. -/
theorem sourceBand_recast (wEmax wMmax bits N cm restDim : Nat)
    (hdim : 1 + (bits + (bits + restDim)) = eBaseDefaultVMul wEmax wMmax bits) :
    colReindex hdim
        (kron_vec (f_to_vec 1 (fun _ => true))
          (kron_vec (cosetWindowLSBState bits N cm 0)
            (kron_vec (cosetWindowLSBState bits N cm 1) (f_to_vec restDim (fun _ => false)))))
      = contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm := by
  rw [← contigTwoCosetUniformStateAtMul_split_factor bits N cm restDim]
  exact contigSum_width_recast wEmax wMmax bits N cm restDim hdim

/-! ### §2. Consuming the bridge — the R86 prep produces the capstone's source object (⊗ scratch). -/

/-- `colReindex` recasting only the left (core) qubit-count of a `kron` passes through to the left factor
    (entrywise reindex; the right/scratch factor is untouched). -/
theorem colReindex_kron_left {A B s : Nat} (h : A = B) (hs : A + s = B + s)
    (χ : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) (ψ : Matrix (Fin (2 ^ s)) (Fin 1) ℂ) :
    colReindex hs (kron_vec χ ψ) = kron_vec (colReindex h χ) ψ := by
  subst h; rfl

/-- **★★★ The R86 from-|0…0⟩ prep produces the capstone's SOURCE object ⊗ clean scratch.**  Combines the R86
    prep weld (`uc_eval_contigTwoCosetPrepWithScratch`) with `sourceBand_recast` (pushed through the `kron` by
    `colReindex_kron_left`): the R86 prep carries `|0…0⟩` to `(contigTwoCosetUniformStateAtMul wEmax wMmax
    (cm+rest) N cm) ⊗ (clean 2·(cm+rest) scratch)`, once the source band is transported by the register cast.
    This is the SOURCE-level composition of the two files — the R86 prep circuit provably prepares exactly the
    object `ehTwoBaseAtMulInitState` places. -/
theorem contigTwoCosetPrepWithScratch_source_recast (wEmax wMmax cm rest N restDim : Nat)
    (hcm : 0 < cm) (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N)
    (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hs : (1 + ((cm + rest) + ((cm + rest) + restDim))) + 2 * (cm + rest)
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    colReindex hs
        (uc_eval (contigTwoCosetPrepWithScratch cm rest N restDim hbits hN h1N hbudget)
          * basis0 (totalTC (cm + rest) restDim))
      = kron_vec (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
          (f_to_vec (2 * (cm + rest)) (fun _ => false)) := by
  rw [uc_eval_contigTwoCosetPrepWithScratch cm rest N restDim hcm hbits hN h1N hbudget,
      colReindex_kron_left hdim hs, sourceBand_recast wEmax wMmax (cm + rest) N cm restDim hdim]


/-! ### §3. The recast prep — from |0…0⟩ to `contigTwoCosetUniformStateAtMul ⊗ scratch` at footprint width. -/

/-- The R86 prep transported onto the footprint data-band register `eBaseDefaultVMul + 2·(cm+rest)` (the register
    cast `hs : totalTC = eBaseDefaultVMul + 2·bits` absorbed as a `▸`).  A genuine `BaseUCom` whose `uc_eval · |0…0⟩`
    is the footprint-width source object `contigTwoCosetUniformStateAtMul ⊗ (clean scratch)`. -/
noncomputable def dataScratchPrepRecast (wEmax wMmax cm rest N restDim : Nat)
    (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hs : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    FormalRV.Framework.BaseUCom (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :=
  hs ▸ contigTwoCosetPrepWithScratch cm rest N restDim hbits hN h1N hbudget

/-- **★★ The recast prep weld.**  `uc_eval dataScratchPrepRecast · |0…0⟩ = contigTwoCosetUniformStateAtMul ⊗
    (clean 2·(cm+rest) scratch)`, at the footprint data-band width.  `uc_eval_dimcast_mul` peels the register `▸`
    (the `|0…0⟩` casts back by `colReindex_basis0`), then `contigTwoCosetPrepWithScratch_source_recast` finishes. -/
theorem uc_eval_dataScratchPrepRecast (wEmax wMmax cm rest N restDim : Nat)
    (hcm : 0 < cm) (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N)
    (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hs : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    uc_eval (dataScratchPrepRecast wEmax wMmax cm rest N restDim hbits hN h1N hbudget hs)
        * basis0 (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
      = kron_vec (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
          (f_to_vec (2 * (cm + rest)) (fun _ => false)) := by
  unfold dataScratchPrepRecast
  rw [uc_eval_dimcast_mul hs (contigTwoCosetPrepWithScratch cm rest N restDim hbits hN h1N hbudget)
        (basis0 (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))),
      colReindex_basis0 hs.symm]
  exact contigTwoCosetPrepWithScratch_source_recast wEmax wMmax cm rest N restDim hcm hbits hN h1N
    hbudget hdim hs

/-! ### §3½. A `colReindex`-based `kron_vec` associativity (local, no heavy import). -/

/-- **`kron_vec` right-associativity via `colReindex`.**  `colReindex (Nat.add_assoc a b c)` carries the
    left-associated `kron_vec (kron_vec x y) z` (at `2^((a+b)+c)`) to the right-associated
    `kron_vec x (kron_vec y z)` (at `2^(a+(b+c))`).  Pointwise proof over the div/mod index decomposition
    (`kron_vec_apply` + `kron_vec_high`/`kron_vec_low`), mirroring `PostQFTCompletion.kron_vec_assoc`. -/
theorem colReindex_kron_vec_assoc {a b c : Nat}
    (x : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (y : Matrix (Fin (2 ^ b)) (Fin 1) ℂ)
    (z : Matrix (Fin (2 ^ c)) (Fin 1) ℂ) :
    colReindex (Nat.add_assoc a b c)
        (kron_vec (kron_vec x y) z : Matrix (Fin (2 ^ ((a + b) + c))) (Fin 1) ℂ)
      = (kron_vec x (kron_vec y z) : Matrix (Fin (2 ^ (a + (b + c)))) (Fin 1) ℂ) := by
  funext i col
  obtain rfl : col = 0 := Subsingleton.elim col 0
  show (kron_vec (kron_vec x y) z)
      (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc a b c)).symm i) 0
    = kron_vec x (kron_vec y z) i 0
  rw [FormalRV.Framework.kron_vec_apply, FormalRV.Framework.kron_vec_apply,
      FormalRV.Framework.kron_vec_apply, FormalRV.Framework.kron_vec_apply, mul_assoc]
  have h_cast : (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc a b c)).symm i).val = i.val := rfl
  have h_pow_eq : (2 ^ (b + c) : Nat) = 2 ^ b * 2 ^ c := by rw [pow_add]
  have h_x_idx : FormalRV.Framework.kron_vec_high
        (FormalRV.Framework.kron_vec_high
          (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc a b c)).symm i))
      = (FormalRV.Framework.kron_vec_high i : Fin (2 ^ a)) := by
    apply Fin.ext
    show (Fin.cast _ i).val / 2 ^ c / 2 ^ b = i.val / 2 ^ (b + c)
    rw [h_cast, Nat.div_div_eq_div_mul, mul_comm, ← pow_add]
  have h_y_idx : FormalRV.Framework.kron_vec_low
        (FormalRV.Framework.kron_vec_high
          (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc a b c)).symm i))
      = (FormalRV.Framework.kron_vec_high (FormalRV.Framework.kron_vec_low i) : Fin (2 ^ b)) := by
    apply Fin.ext
    show (Fin.cast _ i).val / 2 ^ c % 2 ^ b = i.val % 2 ^ (b + c) / 2 ^ c
    rw [h_cast, h_pow_eq, Nat.mod_mul_left_div_self]
  have h_z_idx : FormalRV.Framework.kron_vec_low
        (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc a b c)).symm i)
      = (FormalRV.Framework.kron_vec_low (FormalRV.Framework.kron_vec_low i) : Fin (2 ^ c)) := by
    apply Fin.ext
    show (Fin.cast _ i).val % 2 ^ c = i.val % 2 ^ (b + c) % 2 ^ c
    rw [h_cast, h_pow_eq, Nat.mod_mul_left_mod]
  rw [h_x_idx, h_y_idx, h_z_idx]

/-- **`kron_vec` left-associativity via `colReindex`.**  The inverse direction: `colReindex (Nat.add_assoc
    a b c).symm` carries `kron_vec x (kron_vec y z)` back to `kron_vec (kron_vec x y) z`.  Derived from
    `colReindex_kron_vec_assoc` by the `colReindex` round-trip. -/
theorem colReindex_kron_vec_assoc_symm {a b c : Nat}
    (x : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (y : Matrix (Fin (2 ^ b)) (Fin 1) ℂ)
    (z : Matrix (Fin (2 ^ c)) (Fin 1) ℂ) :
    colReindex (Nat.add_assoc a b c).symm
        (kron_vec x (kron_vec y z) : Matrix (Fin (2 ^ (a + (b + c)))) (Fin 1) ℂ)
      = (kron_vec (kron_vec x y) z : Matrix (Fin (2 ^ ((a + b) + c))) (Fin 1) ℂ) := by
  rw [← colReindex_kron_vec_assoc x y z]
  exact colReindex_colReindex_symm (Nat.add_assoc a b c).symm
    (kron_vec (kron_vec x y) z)

/-- `colReindex` composes: two successive reindexes = one reindex along the composed equality. -/
theorem colReindex_trans {A B C : Nat} (h1 : A = B) (h2 : B = C)
    (X : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) :
    colReindex h2 (colReindex h1 X) = colReindex (h1.trans h2) X := by
  subst h1; subst h2; rfl

/-- `colReindex` distributes through `kron_vec` on the RIGHT factor (left factor untouched). -/
theorem colReindex_kron_right {a b b' : Nat} (h : b = b') (hs : a + b = a + b')
    (χ : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (ψ : Matrix (Fin (2 ^ b)) (Fin 1) ℂ) :
    colReindex hs (kron_vec χ ψ) = kron_vec χ (colReindex h ψ) := by
  subst h; rfl

/-! ### §4. Well-typedness of the three initialization stages. -/

/-- The reorder SWAP network is well-typed at `totalTC`. -/
theorem reorderGateTwoCoset_wellTyped (bits restDim : Nat) :
    FormalRV.BQAlgo.Gate.WellTyped (totalTC bits restDim) (reorderGateTwoCoset bits restDim) := by
  unfold reorderGateTwoCoset
  exact wirePermSwapGate_wellTyped (totalTC bits restDim) (by unfold totalTC; omega)
    (reorderPerm bits restDim)

/-- The interleaved two-coset prep is well-typed on its natural register (mirrors the WellTyped
    witnesses used in `uc_eval_twoCosetInterleavedPrep`). -/
theorem twoCosetInterleavedPrep_wellTyped (cm rest N restDim : Nat) (hcm : 0 < cm)
    (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    UCom.WellTyped (1 + (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim)))
      (twoCosetInterleavedPrep cm rest N restDim hbits hN h1N hbudget) := by
  unfold twoCosetInterleavedPrep
  refine UCom.WellTyped.seq ?_ (UCom.WellTyped.seq ?_ ?_)
  · exact wellTyped_map_qubits_id_embed (by omega) _
      (wellTyped_toUCom_of_Gate_WellTyped 1 (FormalRV.Framework.Gate.X 0) Nat.one_pos)
  · exact wellTyped_map_qubits_shift _
      (wellTyped_map_qubits_id_embed (by omega) _
        (singleCosetLSBPrepClean_wellTyped cm rest N 0 hcm hbits hN hN hbudget))
  · exact wellTyped_map_qubits_shift _
      (wellTyped_map_qubits_shift _
        (wellTyped_map_qubits_id_embed (by omega) _
          (singleCosetLSBPrepClean_wellTyped cm rest N 1 hcm hbits hN h1N hbudget)))

/-- The interleaved two-coset prep transported to `totalTC` is well-typed. -/
theorem twoCosetInterleavedPrepTC_wellTyped (cm rest N restDim : Nat) (hcm : 0 < cm)
    (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    UCom.WellTyped (totalTC (cm + rest) restDim)
      (twoCosetInterleavedPrepTC cm rest N restDim hbits hN h1N hbudget) := by
  unfold twoCosetInterleavedPrepTC
  exact wellTyped_dimcast (naturalDim_eq_totalTC cm rest restDim)
    (twoCosetInterleavedPrep cm rest N restDim hbits hN h1N hbudget)
    (twoCosetInterleavedPrep_wellTyped cm rest N restDim hcm hbits hN h1N hbudget)

/-- The full two-coset prep with scratch (`interleaved prep ; reorder`) is well-typed at `totalTC`. -/
theorem contigTwoCosetPrepWithScratch_wellTyped (cm rest N restDim : Nat) (hcm : 0 < cm)
    (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    UCom.WellTyped (totalTC (cm + rest) restDim)
      (contigTwoCosetPrepWithScratch cm rest N restDim hbits hN h1N hbudget) := by
  unfold contigTwoCosetPrepWithScratch
  exact UCom.WellTyped.seq
    (twoCosetInterleavedPrepTC_wellTyped cm rest N restDim hcm hbits hN h1N hbudget)
    (wellTyped_toUCom_of_Gate_WellTyped (totalTC (cm + rest) restDim) _
      (reorderGateTwoCoset_wellTyped (cm + rest) restDim))

/-- The recast prep (`dataScratchPrepRecast`) is well-typed at the footprint data-band width. -/
theorem dataScratchPrepRecast_wellTyped (wEmax wMmax cm rest N restDim : Nat) (hcm : 0 < cm)
    (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hs : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    UCom.WellTyped (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
      (dataScratchPrepRecast wEmax wMmax cm rest N restDim hbits hN h1N hbudget hs) := by
  unfold dataScratchPrepRecast
  exact wellTyped_dimcast hs (contigTwoCosetPrepWithScratch cm rest N restDim hbits hN h1N hbudget)
    (contigTwoCosetPrepWithScratch_wellTyped cm rest N restDim hcm hbits hN h1N hbudget)

/-! ### §5. The from-|0…0⟩ initialization GATE and its state weld. -/

/-- **The from-|0…0⟩ two-base AtMul initialization gate (with explicit scratch).**  Three id-embedded stages
    on the register `fullDim = (eB + Le) + 2·(cm+rest)`:

     • `stage1` — the recast two-coset source prep `dataScratchPrepRecast` (`BaseUCom (eB + 2·bits)`) acting on
       the first `eB + 2·bits` wires (`Le` clean on the right), transported to `fullDim` by the register
       rearrangement `(eB + 2·bits) + Le = fullDim`;
     • `stage2` — the data-band wire-routing SWAP network `dataWireRouteGateAtMul` (`Gate.toUCom eB`) acting on
       the first `eB` wires, transported to `fullDim` by `eB + (Le + 2·bits) = fullDim`;
     • `stage3` — the exponent-Hadamard placement `expPlacementPrepAtMul … Le` (`BaseUCom (eB + Le)`) acting on
       the first `eB + Le` wires (`2·bits` scratch on the right), living natively at `fullDim` (no cast). -/
noncomputable def ehTwoBaseAtMulInitGateWithScratch (wEmax wMmax cm rest N restDim : Nat)
    (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hs : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    FormalRV.Framework.BaseUCom
      ((eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
        + 2 * (cm + rest)) :=
  UCom.seq
    -- stage1 : recast prep on first (eB + 2·bits), Le on the right; cast to fullDim
    ((by omega :
        (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
            + (prefixW wY nY + prefixW wX nX)
          = (eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
              + 2 * (cm + rest)) ▸
      (map_qubits (fun q => q)
          (dataScratchPrepRecast wEmax wMmax cm rest N restDim hbits hN h1N hbudget hs)
        : FormalRV.Framework.BaseUCom
            ((eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
              + (prefixW wY nY + prefixW wX nX))))
    (UCom.seq
      -- stage2 : data-route on first eB; cast to fullDim
      ((by omega :
          eBaseDefaultVMul wEmax wMmax (cm + rest)
              + ((prefixW wY nY + prefixW wX nX) + 2 * (cm + rest))
            = (eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
                + 2 * (cm + rest)) ▸
        (map_qubits (fun q => q)
            (FormalRV.BQAlgo.Gate.toUCom (eBaseDefaultVMul wEmax wMmax (cm + rest))
              (dataWireRouteGateAtMul wEmax wMmax (cm + rest)))
          : FormalRV.Framework.BaseUCom
              (eBaseDefaultVMul wEmax wMmax (cm + rest)
                + ((prefixW wY nY + prefixW wX nX) + 2 * (cm + rest)))))
      -- stage3 : exponent-Hadamard placement on first (eB + Le); native at fullDim
      (map_qubits (fun q => q)
        (expPlacementPrepAtMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))))

/-- **★★★ THE FROM-|0…0⟩ INIT WELD.**  `uc_eval ehTwoBaseAtMulInitGateWithScratch · |0…0⟩ =
    (ehTwoBaseAtMulInitState) ⊗ (clean 2·(cm+rest) scratch)`.  The three stages compose exactly:
    (1) `dataScratchPrepRecast` builds `contigSource ⊗ scratch`; (2) the two clean blocks re-associate
    ("no swap") so the wire-routing SWAP network acts on `contigSource` to produce `routedData`; (3) the
    exponent-Hadamard placement folds `routedData ⊗ (basis0 Le)` into `ehTwoBaseAtMulInitState`. -/
theorem uc_eval_ehTwoBaseAtMulInitGateWithScratch (wEmax wMmax cm rest N restDim : Nat)
    (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hcm : 0 < cm) (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N)
    (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hLe : 0 < (prefixW wY nY + prefixW wX nX))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hs : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest N restDim wY wX nX nY
        hbits hN h1N hbudget hs)
        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
            + 2 * (cm + rest))
      = kron_vec (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) N cm wY wX nX nY)
          (basis0 (2 * (cm + rest))) := by
  -- cast equalities (all Nat rearrangements)
  have hc1 : (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
        + (prefixW wY nY + prefixW wX nX)
      = (eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
        + 2 * (cm + rest) := by omega
  have hc2 : eBaseDefaultVMul wEmax wMmax (cm + rest)
        + ((prefixW wY nY + prefixW wX nX) + 2 * (cm + rest))
      = (eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
        + 2 * (cm + rest) := by omega
  unfold ehTwoBaseAtMulInitGateWithScratch
  rw [uc_eval_seq_mul, uc_eval_seq_mul]
  -- === stage1 : recast prep produces (contigSource ⊗ scratch) ⊗ (basis0 Le), transported by hc1 ===
  rw [uc_eval_dimcast_mul hc1
        (map_qubits (fun q => q)
          (dataScratchPrepRecast wEmax wMmax cm rest N restDim hbits hN h1N hbudget hs))
        (basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
          + 2 * (cm + rest))),
      colReindex_basis0 hc1.symm,
      basis0_split (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
        (prefixW wY nY + prefixW wX nX),
      uc_eval_control_register_circuit_kron_vec
        (dataScratchPrepRecast wEmax wMmax cm rest N restDim hbits hN h1N hbudget hs)
        (dataScratchPrepRecast_wellTyped wEmax wMmax cm rest N restDim hcm hbits hN h1N hbudget hs)
        (basis0 (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
        (basis0 (prefixW wY nY + prefixW wX nX)),
      uc_eval_dataScratchPrepRecast wEmax wMmax cm rest N restDim hcm hbits hN h1N hbudget hdim hs]
  -- === MERGE (no swap) : re-associate the two clean blocks so `contigSource` is the sole first factor ===
  have hmerge :
      colReindex hc1
          (kron_vec
            (kron_vec (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
              (f_to_vec (2 * (cm + rest)) fun _ => false))
            (basis0 (prefixW wY nY + prefixW wX nX)))
        = colReindex hc2
            (kron_vec (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
              (kron_vec (basis0 (prefixW wY nY + prefixW wX nX))
                (f_to_vec (2 * (cm + rest)) fun _ => false))) := by
    rw [← basis0_eq_ftv (2 * (cm + rest)),
        ← colReindex_kron_vec_assoc_symm (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
          (basis0 (2 * (cm + rest))) (basis0 (prefixW wY nY + prefixW wX nX)),
        colReindex_trans,
        ← basis0_split (2 * (cm + rest)) (prefixW wY nY + prefixW wX nX),
        ← basis0_split (prefixW wY nY + prefixW wX nX) (2 * (cm + rest)),
        ← colReindex_basis0 (Nat.add_comm (2 * (cm + rest)) (prefixW wY nY + prefixW wX nX)),
        ← colReindex_kron_right (Nat.add_comm (2 * (cm + rest)) (prefixW wY nY + prefixW wX nX))
          (by omega) (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
          (basis0 ((2 * (cm + rest)) + (prefixW wY nY + prefixW wX nX))),
        colReindex_trans]
  rw [hmerge]
  -- WellTyped of the data-band wire-routing gate (as a `toUCom`) at width eB
  have hwtRoute : UCom.WellTyped (eBaseDefaultVMul wEmax wMmax (cm + rest))
      (FormalRV.BQAlgo.Gate.toUCom (eBaseDefaultVMul wEmax wMmax (cm + rest))
        (dataWireRouteGateAtMul wEmax wMmax (cm + rest))) := by
    refine wellTyped_toUCom_of_Gate_WellTyped _ _ ?_
    unfold dataWireRouteGateAtMul
    exact wirePermSwapGate_wellTyped (eBaseDefaultVMul wEmax wMmax (cm + rest))
      (eBaseDefaultVMul_pos wEmax wMmax (cm + rest)) (dataWireRouteAtMul wEmax wMmax (cm + rest))
  -- === stage2 : the wire-routing SWAP network acts on `contigSource` → routedData ===
  rw [uc_eval_dimcast_mul hc2
        (map_qubits (fun q => q)
          (FormalRV.BQAlgo.Gate.toUCom (eBaseDefaultVMul wEmax wMmax (cm + rest))
            (dataWireRouteGateAtMul wEmax wMmax (cm + rest))))
        (colReindex hc2
          (kron_vec (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
            (kron_vec (basis0 (prefixW wY nY + prefixW wX nX))
              (f_to_vec (2 * (cm + rest)) fun _ => false)))),
      colReindex_colReindex_symm hc2.symm
        (kron_vec (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
          (kron_vec (basis0 (prefixW wY nY + prefixW wX nX))
            (f_to_vec (2 * (cm + rest)) fun _ => false))),
      uc_eval_control_register_circuit_kron_vec
        (FormalRV.BQAlgo.Gate.toUCom (eBaseDefaultVMul wEmax wMmax (cm + rest))
          (dataWireRouteGateAtMul wEmax wMmax (cm + rest)))
        hwtRoute (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
        (kron_vec (basis0 (prefixW wY nY + prefixW wX nX))
          (f_to_vec (2 * (cm + rest)) fun _ => false)),
      dataWireRouteGateAtMul_uc_eval wEmax wMmax (cm + rest)
        (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)]
  -- WellTyped of the exponent-Hadamard placement at width eB + Le
  have hwtExp : UCom.WellTyped
      (eBaseDefaultVMul wEmax wMmax (cm + rest) + (prefixW wY nY + prefixW wX nX))
      (expPlacementPrepAtMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)) := by
    unfold expPlacementPrepAtMul
    exact wellTyped_map_qubits_shift
      (FormalRV.Framework.BaseUCom.npar_H (prefixW wY nY + prefixW wX nX))
      (FormalRV.Framework.BaseUCom.npar_H_well_typed (prefixW wY nY + prefixW wX nX)
        (le_refl _) hLe)
  -- === stage3 : re-associate to place `routedData ⊗ (basis0 Le)` as the first factor, then fold ===
  rw [colReindex_kron_vec_assoc_symm
        (permState (Equiv.symm (wireBasisPerm (eBaseDefaultVMul wEmax wMmax (cm + rest))
            (dataWireRouteAtMul wEmax wMmax (cm + rest))))
          (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm))
        (basis0 (prefixW wY nY + prefixW wX nX)) (f_to_vec (2 * (cm + rest)) fun _ => false),
      ← basis0_eq_ftv (2 * (cm + rest)),
      uc_eval_control_register_circuit_kron_vec
        (expPlacementPrepAtMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
        hwtExp
        (kron_vec
          (permState (Equiv.symm (wireBasisPerm (eBaseDefaultVMul wEmax wMmax (cm + rest))
              (dataWireRouteAtMul wEmax wMmax (cm + rest))))
            (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm))
          (basis0 (prefixW wY nY + prefixW wX nX)))
        (basis0 (2 * (cm + rest)))]
  -- the first factor is `ehTwoBaseAtMulInitState` by definition
  rfl

/-! ### §5½. Deliverable C — scratch-transport of a `permState` past a clean `kron` factor. -/

/-- **The scratch-fixing lift of a basis permutation.**  Given `σ : Equiv.Perm (Fin (2^n))` on the core
    (high) register, `liftPermLowFix σ s` is the permutation of `Fin (2^(n+s))` that applies `σ` to the high
    `n` bits (`kron_vec_high`) and leaves the low `s` (scratch) bits (`kron_vec_low`) untouched.  A genuine
    `Equiv.Perm` — its inverse applies `σ.symm` on the high bits — via the `kron_vec_combine`/`_high`/`_low`
    round-trip identities (`kron_vec_high_combine`, `kron_vec_low_combine`, `kron_vec_combine_high_low`). -/
noncomputable def liftPermLowFix {n : Nat} (σ : Equiv.Perm (Fin (2 ^ n))) (s : Nat) :
    Equiv.Perm (Fin (2 ^ (n + s))) where
  toFun := fun i =>
    FormalRV.Framework.kron_vec_combine (σ (FormalRV.Framework.kron_vec_high i))
      (FormalRV.Framework.kron_vec_low i)
  invFun := fun j =>
    FormalRV.Framework.kron_vec_combine (σ.symm (FormalRV.Framework.kron_vec_high j))
      (FormalRV.Framework.kron_vec_low j)
  left_inv := by
    intro i
    simp only [FormalRV.Framework.kron_vec_high_combine, FormalRV.Framework.kron_vec_low_combine,
      Equiv.symm_apply_apply, FormalRV.Framework.kron_vec_combine_high_low]
  right_inv := by
    intro j
    simp only [FormalRV.Framework.kron_vec_high_combine, FormalRV.Framework.kron_vec_low_combine,
      Equiv.apply_symm_apply, FormalRV.Framework.kron_vec_combine_high_low]

/-- **★★★ Deliverable C — the scratch-transport of a `permState`.**  For any core permutation
    `σ : Equiv.Perm (Fin (2^n))`, any core state `A` and any scratch state `B` (of `s` qubits), the lifted
    permutation `liftPermLowFix σ s` (which fixes the low `s` scratch bits) satisfies:

    `permState (liftPermLowFix σ s) (kron_vec A B) = kron_vec (permState σ A) B`.

    Entrywise: `permState τ (kron_vec A B) i = kron_vec A B (τ i)` and `τ i = combine (σ (high i)) (low i)`,
    so `kron_vec_apply_combine` collapses it to `A (σ (high i)) * B (low i)`, which is
    `(permState σ A) (high i) * B (low i) = kron_vec (permState σ A) B i` (`kron_vec_apply`).  Fully general
    in `B` — no `basis0` needed — so it specializes immediately to the clean-scratch factor. -/
theorem permState_liftPermLowFix_kron {n s : Nat} (σ : Equiv.Perm (Fin (2 ^ n)))
    (A : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) (B : Matrix (Fin (2 ^ s)) (Fin 1) ℂ) :
    permState (liftPermLowFix σ s) (kron_vec A B)
      = kron_vec (permState σ A) B := by
  funext i col
  obtain rfl : col = 0 := Subsingleton.elim col 0
  show kron_vec A B (liftPermLowFix σ s i) 0 = kron_vec (permState σ A) B i 0
  simp only [liftPermLowFix, Equiv.coe_fn_mk]
  rw [FormalRV.Framework.kron_vec_apply_combine, FormalRV.Framework.kron_vec_apply]
  rfl

/-- **★★★ Deliverable C (specialized) — the `cosetBandSwapVMul` scratch-transport onto a clean `basis0`.**
    Instantiates `permState_liftPermLowFix_kron` at `σ := cosetBandSwapVMul wEmax wMmax bits Le`,
    `n := expTopIdxVMul wEmax wMmax bits Le`, `s := scratchN`, `B := basis0 scratchN`.  This is the exact
    object the with-scratch capstone needs to strip the `permState` stage past the prep scratch:

    `permState (liftPermLowFix (cosetBandSwapVMul …) scratchN) (kron_vec A (basis0 scratchN))
       = kron_vec (permState (cosetBandSwapVMul …) A) (basis0 scratchN)`. -/
theorem permState_cosetBandSwap_kron_basis0 (wEmax wMmax bits Le scratchN : Nat)
    (A : Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ) :
    permState (liftPermLowFix (cosetBandSwapVMul wEmax wMmax bits Le) scratchN)
        (kron_vec A (basis0 scratchN))
      = kron_vec (permState (cosetBandSwapVMul wEmax wMmax bits Le) A) (basis0 scratchN) :=
  permState_liftPermLowFix_kron (cosetBandSwapVMul wEmax wMmax bits Le) A (basis0 scratchN)

/-! ### §5¾. Deliverable D — the from-|0…0⟩ physical capstone (pipeline lifted over the prep scratch). -/

/-- **★★★ Deliverable D — THE FROM-|0…0⟩ PHYSICAL SUCCESS CAPSTONE.**  Identical hypotheses and identical
    `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` bound as
    `…_from_wireLayoutInput`, but the physical input is now the LITERAL from-|0…0⟩ initialization circuit:
    `uc_eval (ehTwoBaseAtMulInitGateWithScratch …) · basis0 fullDim`, with EVERY pipeline stage LIFTED over the
    `2·(cm+rest)` prep scratch by `map_qubits (fun q => q)` (oracle, bit-reversal, QFT), the scratch-fixing lift
    `liftPermLowFix (cosetBandSwapVMul …)` for the `permState` (Deliverable C), and `colReindex_kron_left` for the
    `colReindex`.  The `basis0 fullDim` folds through the init gate (`uc_eval_ehTwoBaseAtMulInitGateWithScratch`,
    Deliverable B) into `ehState ⊗ (clean scratch)`; the lifted pipeline factors past the scratch
    (`uc_eval_control_register_circuit_kron_vec` × 3, `permState_cosetBandSwap_kron_basis0`,
    `colReindex_kron_left`); and `prob_partial_meas_kron_basis0` (the clean-scratch measurement invariance) strips
    the scratch factor entirely, reducing each control measurement to the wireLayoutInput capstone. -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_zero_with_prepScratch
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw : 0 < mulNumWin (cm + rest) wMmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits) (hnw' : EHNoWrap S)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcm : 0 < cm) (hN : 0 < S.N) (h1N : 1 < S.N)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    (1 / 8 : ℝ) - 2 * (↑(nY + nX))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY),
          FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
            (uc_eval (map_qubits (fun q => q)
                  (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                : FormalRV.Framework.BaseUCom
                    (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
                      + 2 * (cm + rest)))
              * (uc_eval (map_qubits (fun q => q)
                    (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                      (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                  : FormalRV.Framework.BaseUCom
                      (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
                        + 2 * (cm + rest)))
                  * colReindex
                      (congrArg (· + 2 * (cm + rest))
                        (adapterDim_eqVMul wEmax wMmax (cm + rest) wY wX nX nY).symm)
                      (permState
                        (liftPermLowFix
                          (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                          (2 * (cm + rest)))
                        (uc_eval (map_qubits (fun q => q)
                              (FormalRV.BQAlgo.Gate.toUCom
                                (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N
                                  wY wX nX nY S.g ginv S.y_inv y_inv_inv)))
                          * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim
                                wY wX nX nY hb1 hN h1N hbudget2 hstc)
                              * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                                    + (prefixW wY nY + prefixW wX nX)) + 2 * (cm + rest))))))) := by
  -- window-count / prefix facts (mirror the parent partialWindowAtMul)
  have hA : prefixW wX nX = S.ℓ + S.m := by
    rw [hwX, hnXeq]; exact prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW wY nY = S.ℓ := by rw [hwY, hnYeq]; exact prefixW_widthsOf S.ℓ wEmax hwEmax
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  have hLe : 0 < prefixW wY nY + prefixW wX nX := by omega
  have hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < nY
    · rw [if_pos hkn, hwY]
      exact (widthsOf_pos_le S.ℓ wEmax hwEmax k (hnYeq ▸ hkn)).2
    · rw [if_neg hkn, hwX]
      have hkx : k - nY < numWindows (S.ℓ + S.m) wEmax := by rw [← hnXeq]; omega
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - nY) hkx).2
  -- The wireLayoutInput capstone (CORE pipeline over `ehTwoBaseAtMulInitState`).
  have hcap := adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_wireLayoutInput
    S wEmax wMmax (cm + rest) wY wX nX nY cm ginv y_inv_inv hwEmax hwMmax hwEM hb1 hnw hgg hyi
    hbudget hfit0 hfitAll hfitT ht hnw' hwX hwY hnXeq hnYeq
  -- well-typedness of the three lifted circuit stages
  have hOracleWT : UCom.WellTyped
      (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
      (FormalRV.BQAlgo.Gate.toUCom
        (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g ginv
          S.y_inv y_inv_inv)) :=
    wellTyped_toUCom_of_Gate_WellTyped _ _
      (ehWindowInPlaceReducedFoldAtMul_wellTyped wEmax wMmax (cm + rest) S.N
        (prefixW wY nY + prefixW wX nX) (nY + nX)
        (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)) (concatWidths wY wX nY)
        (mixedScheduleV S.g S.y_inv (concatWidths wY wX nY) nY)
        (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) hwEM hb1 hwMmax hwC
        (fun k hk => by
          rw [← prefixW_succ (concatWidths wY wX nY) k]
          calc prefixW (concatWidths wY wX nY) (k + 1)
              ≤ prefixW (concatWidths wY wX nY) (nY + nX) :=
                prefixW_mono (concatWidths wY wX nY) (by omega)
            _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX)
        (le_of_eq rfl))
  have hBitRevWT : UCom.WellTyped
      ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
      (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest))) :=
    flatControlBitReverse_wellTyped (prefixW wX nX) (prefixW wY nY)
      (eBaseDefaultVMul wEmax wMmax (cm + rest)) (by omega)
  have hQFTWT : UCom.WellTyped
      ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
      (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest))) :=
    liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY)
      (eBaseDefaultVMul wEmax wMmax (cm + rest)) hLX hLY
  -- The `colReindex` cast equalities (core + lifted over scratch).
  have hcr : expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)
      = (prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest) :=
    (adapterDim_eqVMul wEmax wMmax (cm + rest) wY wX nX nY).symm
  have hcrS : expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX) + 2 * (cm + rest)
      = ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest) := by
    rw [hcr]
  -- The pipeline term equals the CORE pipeline term (⊗ scratch) then strips the scratch.
  refine le_of_le_of_eq hcap (Finset.sum_congr rfl (fun x _ => ?_))
  -- rewrite the from-|0…0⟩ init input to `ehState ⊗ scratch` (Deliverable B).
  rw [uc_eval_ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim wY wX nX nY
        hcm hb1 hN h1N hbudget2 hLe hdim hstc]
  -- === factor the lifted pipeline past the scratch, innermost → outermost ===
  -- (1) oracle stage
  erw [uc_eval_control_register_circuit_kron_vec
        (FormalRV.BQAlgo.Gate.toUCom
          (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g ginv
            S.y_inv y_inv_inv))
        hOracleWT (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm wY wX nX nY)
        (basis0 (2 * (cm + rest)))]
  -- (2) permState stage (Deliverable C)
  rw [permState_cosetBandSwap_kron_basis0 wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)
        (2 * (cm + rest))]
  -- (3) colReindex stage
  rw [colReindex_kron_left hcr hcrS]
  -- (4) bit-reversal stage
  rw [uc_eval_control_register_circuit_kron_vec
        (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest)))
        hBitRevWT
        (colReindex hcr
          (permState (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
            (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g ginv
                  S.y_inv y_inv_inv))
              * ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm wY wX nX nY)))
        (basis0 (2 * (cm + rest)))]
  -- (5) QFT stage
  rw [uc_eval_control_register_circuit_kron_vec
        (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest)))
        hQFTWT
        (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
              (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          * colReindex hcr
              (permState (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                    (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                    (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g
                      ginv S.y_inv y_inv_inv))
                  * ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm wY wX nX nY)))
        (basis0 (2 * (cm + rest)))]
  -- strip the clean scratch factor from the measurement (Deliverable C prob-preservation).
  exact (prob_partial_meas_kron_basis0 (prefixW wX nX + prefixW wY nY)
    ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest)) (2 * (cm + rest))
    x.val (Nat.le_add_right _ _) x.isLt _).symm

/-! ### §6. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.contigSum_width_recast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.sourceBand_recast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.colReindex_kron_left
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.contigTwoCosetPrepWithScratch_source_recast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.uc_eval_dataScratchPrepRecast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.colReindex_trans
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.colReindex_kron_right
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.colReindex_kron_vec_assoc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.colReindex_kron_vec_assoc_symm
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.reorderGateTwoCoset_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.twoCosetInterleavedPrep_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.twoCosetInterleavedPrepTC_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.contigTwoCosetPrepWithScratch_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.dataScratchPrepRecast_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.uc_eval_ehTwoBaseAtMulInitGateWithScratch
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.permState_liftPermLowFix_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.permState_cosetBandSwap_kron_basis0
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.liftPermLowFix
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_zero_with_prepScratch

end FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
