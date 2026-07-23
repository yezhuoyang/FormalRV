/-
  FormalRV.Audit.GidneyEkera2021.EHMulInitPrep — PARTIAL from-|0…0⟩ initialization work for the hbits-free
  AtMul success capstone.  This file does NOT yet close a full from-|0…0⟩ syntactic init circuit — see the
  HONEST STATUS below.

  Round 77 closed the coherent-QFT `≥1/8−error` theorem
  `adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul` (in `EHMulSuccess`), but it
  starts from the prepared SEMANTIC input `foldIdealStateAtMul … (cFlatV … ehInput) 0`.  This file takes two
  honest steps toward preparing that input from `|0…0⟩`, following the fixed-width `At` templates in
  `EHTwoBaseFoldSuccess` (footprint `numWin*wM → bits`, `At → AtMul`).

  HONEST STATUS (from-|0…0⟩ syntactic init is PARTIAL, not closed):
   • EXPONENT leg — CLOSED: `expPlacementPrepAtMul` is a REAL `map_qubits`/`npar_H Le` `uc_eval` circuit that
     prepares the exponent register from `|0…0⟩` (Deliverable B).
   • DATA-band layout — CONCRETE but SEMANTIC: the data band is exhibited as `permState (wireBasisPerm dim π)`
     of the ordinary contiguous two-coset state, where `π := dataWireRouteAtMul` is a CONCRETE wire routing
     (NOT `Fintype.equivOfCardEq` / `Equiv.extendSubtype`), via the proven wire action `permState_wireBasisPerm_
     f_to_vec` (Deliverable C).  This is a `permState`, i.e. an INDUCED BASIS PERMUTATION — NOT yet a `uc_eval`
     gate.
   • DATA-band from-|0…0⟩ GATE — OPEN: collapsing that `permState` into a real `uc_eval` gate (a SWAP network for
     `dataWireRouteAtMul`) and the syntactic contiguous coset prep (`cosetStatePrep`) are NOT done here.  The
     capstone `…_from_wireLayoutInput` therefore has its data band as the wire-layout `permState` placement of a
     SEMANTIC contiguous coset state, NOT `uc_eval initGate * basis0`.

  Deliverables:
   • [A] `foldIdealStateAtMul_zero_eq_kron` — the exponent-register kron factorization of the pass-0 ideal state.
   • [B] `expPlacementPrepAtMul` + `expPlacementPrepAtMul_weld` — the real exponent-leg circuit (data band untouched).
   • [C] `dataWireRouteAtMul` (concrete `π : Equiv.Perm (Fin (eBaseDefaultVMul …))`) + `dataBandStateTwoAtMul_wire_
     layout_weld` (data band = `permState (wireBasisPerm dim π)` of the contiguous source).
   • [E/F] `…_from_wireLayoutInput` — the R77 bound re-based on `expPlacementPrep(circuit) ⊗ (wire-layout placement)`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.  Coherent ideal QFT scope only.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulSuccess
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCoset
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulFootprint
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccess
import FormalRV.Shor.SelectedCosetFootprintSuperposition
import FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork
import FormalRV.QFT.TwoRegisterQFT.Circuit
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulInitPrep

open FormalRV.Framework
open FormalRV.Framework (uc_eval kron_vec kron_vec_smul_left kron_vec_smul_right basis_vector f_to_vec
  funbool_to_nat funbool_to_nat_testBit funbool_to_nat_congr f_to_vec_kron_split kron_vec_apply)
open FormalRV.BQAlgo (cuccaroAdder ulookup_ctrl_idx)
open FormalRV.SQIRPort (map_qubits)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Shor.SelectedCosetFootprintSuperposition (wireBasisPerm wireBoolPerm
  permState_wireBasisPerm_f_to_vec permState_basis_vector f_to_vec_eq_basis_funboolEquiv)
open FormalRV.Shor.GidneyInPlace.GatePerm (funboolEquiv extendBool funboolEquiv_val)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint
  (expMulInputOfVMul expMulInputAccOfVMul expMulInputAccOfVMul_acc expMulInputAccOfVMul_y
   expMulInputAccOfVMul_e expMulInputAccOfVMul_offAugend expMulInputOfVMul_ctrl expMulInputOfVMul_low
   expMulInputOfVMul_y expMulInputOfVMul_e)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW mulResidueV concatWidths mixedScheduleV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (expPlacement_kron_weld npar_H_basis0_eq_expSuper)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess
  (adapterDim_eqVMul adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul)
open FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork
  (SwapNet wirePermSwapGate wirePermSwapGate_isSwapNet wirePermSwapGate_uc_eval)

/-! ### Deliverable A — the exponent-register kron factorization of the pass-0 ideal state. -/

/-- **★★ Deliverable A — the pass-0 ideal state FACTORS as (two-coset DATA band) ⊗ (exponent superposition).**
    `foldIdealStateAtMul … 0 = kron_vec (dataBandStateTwoAtMul … 0 1 0 id) (∑ₑ c e • expBasis Le e)`: the
    multiplicand residue at pass 0 is `1` (`mulResidueV … 0 = 1`), and the data band is exponent-independent
    (`dataBandStateTwoAtMul_e_indep`), so the exponent register factors out cleanly.  AtMul analogue of
    `EHTwoBaseFoldSuccess.foldIdealState_zero_eq_kron`; NO `hbits`. -/
theorem foldIdealStateAtMul_zero_eq_kron (wEmax wMmax bits Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ) :
    foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0
      = kron_vec (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 1 0 (fun v => v))
          (∑ e ∈ Finset.range (2 ^ Le), c e • expBasis Le e) := by
  have hper : ∀ e,
      cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (mulResidueV w gSchedule N e 0) e
        = kron_vec (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 1 0 (fun v => v))
            (expBasis Le e) := by
    intro e
    rw [show mulResidueV w gSchedule N e 0 = 1 from rfl, cosetBandStateTwoAtMul_eq_kron,
        dataBandStateTwoAtMul_e_indep wEmax wMmax bits Le N cm 0 1 e 0 (fun v => v)]
  unfold foldIdealStateAtMul cosetBandStateTwoExpSuperRAtMul
  simp_rw [hper]
  have hdist : kron_vec (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 1 0 (fun v => v))
        (∑ e ∈ Finset.range (2 ^ Le), c e • expBasis Le e)
      = ∑ e ∈ Finset.range (2 ^ Le),
          kron_vec (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 1 0 (fun v => v))
            (c e • expBasis Le e) := by
    funext i col
    rw [Matrix.sum_apply, kron_vec_apply, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => (kron_vec_apply _ _ i col).symm)
  rw [hdist]
  exact Finset.sum_congr rfl (fun e _ =>
    (kron_vec_smul_right (c e) _ (expBasis Le e)).symm)

/-! ### Deliverable B — the exponent placement circuit (real `map_qubits`/`npar_H Le`). -/

/-- **★★ Deliverable B — the AtMul exponent placement circuit.**  Parallel Hadamards `npar_H Le` lifted
    (`map_qubits (·+eBaseDefaultVMul)`) onto the exponent register `[eBaseDefaultVMul, expTopIdxVMul)` of the
    full bits-wide footprint — a genuine `BaseUCom (eBaseDefaultVMul + Le) = BaseUCom (expTopIdxVMul …)`
    circuit.  AtMul analogue of `EHTwoBaseFoldSuccess.expPlacementPrep`. -/
noncomputable def expPlacementPrepAtMul (wEmax wMmax bits Le : Nat) :
    FormalRV.Framework.BaseUCom (eBaseDefaultVMul wEmax wMmax bits + Le) :=
  map_qubits (fun q => eBaseDefaultVMul wEmax wMmax bits + q)
    (FormalRV.Framework.BaseUCom.npar_H Le : FormalRV.Framework.BaseUCom Le)

/-- **★★★ Deliverable B — the FULL-REGISTER exponent placement weld (AtMul).**  Applying `expPlacementPrepAtMul`
    to `(data band) ⊗ |0…0⟩` (any data state on the low `eBaseDefaultVMul` wires, `|0…0⟩` on the exponent
    register) yields `(data band) ⊗ (uniform exponent superposition)` — a genuine `uc_eval prep · kron_vec data
    basis0` identity, with the DATA register identity.  Via `uc_eval_map_qubits_shift_kron_vec` (the low-register
    kron factorization) + `npar_H_basis0_eq_expSuper`. -/
theorem expPlacementPrepAtMul_weld (wEmax wMmax bits Le : Nat) (hLe : 0 < Le)
    (data : Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ) :
    uc_eval (expPlacementPrepAtMul wEmax wMmax bits Le) * kron_vec data (basis0 Le)
      = kron_vec data
          (∑ e ∈ Finset.range (2 ^ Le), ((1 : ℂ) / Real.sqrt (2 ^ Le : ℝ)) • expBasis Le e) := by
  unfold expPlacementPrepAtMul
  rw [FormalRV.QFT.TwoRegisterQFT.uc_eval_map_qubits_shift_kron_vec
        (FormalRV.Framework.BaseUCom.npar_H Le : FormalRV.Framework.BaseUCom Le)
        (FormalRV.Framework.BaseUCom.npar_H_well_typed Le (le_refl _) hLe)
        data (basis0 Le),
      npar_H_basis0_eq_expSuper Le hLe]

/-! ### Deliverable C — the CONCRETE wire routing `π` and the wire-induced layout weld.

  The bits-wide data band `dataBandStateTwoAtMul … 0 1 0 id` reads, per representative pair `(va, vy)`, the
  footprint funbool `expMulInputAccOfVMul … va vy 0`, which places the control at wire `0`, the accumulator bit
  `i` at the augend wire `1+2W+2i+1` (`W = wEmax+wMmax`), and the multiplicand bit `i` at the y-register wire
  `1+2W+(2·bits+1)+i` (the TOP `bits` wires of the `eBaseDefaultVMul` band), everything else clean.  The
  CONTIGUOUS source instead lays the same values out as: control at wire `0`, accumulator in the block
  `[1, 1+bits)`, multiplicand in `[1+bits, 1+2·bits)`, clean above.  The two are related by an explicit WIRE
  ROUTING `π` (target-wire ↦ source-wire), realized here as a genuine `Equiv.Perm (Fin (eBaseDefaultVMul …))`
  with a hand-built two-sided inverse.  Its induced basis permutation `wireBasisPerm` carries the source to the
  target via `permState_wireBasisPerm_f_to_vec` (per summand), NOT an abstract cardinality bijection. -/

/-- The explicit target-wire ↦ source-wire map (`W = wEmax+wMmax`; footprint band width `dim = 2+2W+3·bits`).
    Control `0 ↦ 0`; augend odd offset `2i+1 ↦ 1+i`; top `bits` wires ↦ `1+bits+i`; the remaining wires
    (`{1..1+2W}` and the even augend offsets) ↦ the source complement `[1+2·bits, dim)` affinely. -/
def routeTgtSrc (W bits p : Nat) : Nat :=
  if p = 0 then 0
  else if 1 + 2 * W < p ∧ p ≤ 1 + 2 * W + 2 * bits ∧ (p - (1 + 2 * W)) % 2 = 1 then
    1 + (p - (1 + 2 * W) - 1) / 2
  else if 1 + 2 * W + 2 * bits + 1 ≤ p then
    1 + bits + (p - (1 + 2 * W + 2 * bits + 1))
  else if p ≤ 1 + 2 * W then
    2 * bits + p
  else
    2 * bits + 1 + 2 * W + (p - (1 + 2 * W)) / 2

/-- The explicit source-wire ↦ target-wire map (inverse of `routeTgtSrc`). -/
def routeSrcTgt (W bits q : Nat) : Nat :=
  if q = 0 then 0
  else if q < 1 + bits then 1 + 2 * W + 2 * (q - 1) + 1
  else if q < 1 + 2 * bits then 1 + 2 * W + 2 * bits + 1 + (q - 1 - bits)
  else if q < 1 + 2 * bits + (1 + 2 * W) then q - 2 * bits
  else 1 + 2 * W + 2 * ((q - (1 + 2 * bits + 1 + 2 * W)) + 1)

theorem routeTgtSrc_lt (W bits p : Nat) (hp : p < 2 + 2 * W + 3 * bits) :
    routeTgtSrc W bits p < 2 + 2 * W + 3 * bits := by
  unfold routeTgtSrc
  split_ifs <;> omega

theorem routeSrcTgt_lt (W bits q : Nat) (hq : q < 2 + 2 * W + 3 * bits) :
    routeSrcTgt W bits q < 2 + 2 * W + 3 * bits := by
  unfold routeSrcTgt
  split_ifs <;> omega

theorem routeTgtSrc_routeSrcTgt (W bits q : Nat) (hq : q < 2 + 2 * W + 3 * bits) :
    routeTgtSrc W bits (routeSrcTgt W bits q) = q := by
  rw [routeSrcTgt]
  split_ifs with h0 hA hM hRA
  · rw [routeTgtSrc, if_pos rfl]; omega
  · -- acc zone: q ∈ [1, 1+bits), value 1+2W+2*(q-1)+1
    have hm : (1 + 2 * W + 2 * (q - 1) + 1 - (1 + 2 * W)) % 2 = 1 := by omega
    have hd : (1 + 2 * W + 2 * (q - 1) + 1 - (1 + 2 * W) - 1) / 2 = q - 1 := by omega
    rw [routeTgtSrc, if_neg (by omega),
        if_pos ⟨by omega, by omega, hm⟩, hd]; omega
  · -- mul zone: q ∈ [1+bits, 1+2bits), value 1+2W+2bits+1+(q-1-bits)
    rw [routeTgtSrc, if_neg (by omega), if_neg (by intro h; omega),
        if_pos (by omega)]; omega
  · -- rest A: q ∈ [1+2bits, 1+2bits+1+2W), value q-2bits ∈ {1,...,1+2W}
    rw [routeTgtSrc, if_neg (by omega), if_neg (by intro h; omega),
        if_neg (by omega), if_pos (by omega)]; omega
  · -- rest B: q ∈ [1+2bits+1+2W, dim), value 1+2W+2*(j+1), j = q-(1+2bits+1+2W)
    have hm : (1 + 2 * W + 2 * ((q - (1 + 2 * bits + 1 + 2 * W)) + 1) - (1 + 2 * W)) % 2 = 0 := by omega
    rw [routeTgtSrc, if_neg (by omega), if_neg (by intro h; exact absurd h.2.2 (by omega)),
        if_neg (by omega), if_neg (by omega)]
    have hd : (1 + 2 * W + 2 * ((q - (1 + 2 * bits + 1 + 2 * W)) + 1) - (1 + 2 * W)) / 2
        = (q - (1 + 2 * bits + 1 + 2 * W)) + 1 := by omega
    rw [hd]; omega

theorem routeSrcTgt_routeTgtSrc (W bits p : Nat) (hp : p < 2 + 2 * W + 3 * bits) :
    routeSrcTgt W bits (routeTgtSrc W bits p) = p := by
  rw [routeTgtSrc]
  split_ifs with h0 hA hM hRA
  · simp [routeSrcTgt, h0]
  · -- acc zone: p with 1+2W<p≤1+2W+2bits, odd offset; value 1+i where i=(p-(1+2W)-1)/2
    obtain ⟨hlo, hhi, hpar⟩ := hA
    have hi : (p - (1 + 2 * W) - 1) / 2 < bits := by omega
    rw [routeSrcTgt, if_neg (by omega), if_pos (by omega)]; omega
  · -- mul zone: p ≥ 1+2W+2bits+1; value 1+bits+(p-(1+2W+2bits+1))
    rw [routeSrcTgt, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · -- rest A: p ≤ 1+2W (and p≠0, not acc, not mul); value 2bits+p
    rw [routeSrcTgt, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]; omega
  · -- rest B: even offset in (1+2W, 1+2W+2bits]; value 2bits+1+2W+(p-(1+2W))/2
    have hpar : (p - (1 + 2 * W)) % 2 = 0 := by
      by_contra hodd
      exact hA ⟨by omega, by omega, by omega⟩
    have hm : 1 ≤ (p - (1 + 2 * W)) / 2 ∧ (p - (1 + 2 * W)) / 2 ≤ bits := by omega
    rw [routeSrcTgt, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    have hd : (2 * bits + 1 + 2 * W + (p - (1 + 2 * W)) / 2 - (1 + 2 * bits + 1 + 2 * W)) + 1
        = (p - (1 + 2 * W)) / 2 := by omega
    rw [hd]; omega

/-- `eBaseDefaultVMul` in the `2+2W+3·bits` normal form (`W = wEmax+wMmax`). -/
theorem eBaseDefaultVMul_eq (wEmax wMmax bits : Nat) :
    eBaseDefaultVMul wEmax wMmax bits = 2 + 2 * (wEmax + wMmax) + 3 * bits := by
  unfold eBaseDefaultVMul; omega

theorem routeTgtSrc_lt' (wEmax wMmax bits p : Nat) (hp : p < eBaseDefaultVMul wEmax wMmax bits) :
    routeTgtSrc (wEmax + wMmax) bits p < eBaseDefaultVMul wEmax wMmax bits := by
  rw [eBaseDefaultVMul_eq] at hp ⊢; exact routeTgtSrc_lt _ _ _ hp

theorem routeSrcTgt_lt' (wEmax wMmax bits q : Nat) (hq : q < eBaseDefaultVMul wEmax wMmax bits) :
    routeSrcTgt (wEmax + wMmax) bits q < eBaseDefaultVMul wEmax wMmax bits := by
  rw [eBaseDefaultVMul_eq] at hq ⊢; exact routeSrcTgt_lt _ _ _ hq

theorem routeSrcTgt_routeTgtSrc' (wEmax wMmax bits p : Nat) (hp : p < eBaseDefaultVMul wEmax wMmax bits) :
    routeSrcTgt (wEmax + wMmax) bits (routeTgtSrc (wEmax + wMmax) bits p) = p := by
  rw [eBaseDefaultVMul_eq] at hp; exact routeSrcTgt_routeTgtSrc _ _ _ hp

theorem routeTgtSrc_routeSrcTgt' (wEmax wMmax bits q : Nat) (hq : q < eBaseDefaultVMul wEmax wMmax bits) :
    routeTgtSrc (wEmax + wMmax) bits (routeSrcTgt (wEmax + wMmax) bits q) = q := by
  rw [eBaseDefaultVMul_eq] at hq; exact routeTgtSrc_routeSrcTgt _ _ _ hq

/-- **★★ Deliverable C — the CONCRETE data-band wire routing** as a genuine `Equiv.Perm (Fin (eBaseDefaultVMul …))`,
    built from the explicit target-wire ↦ source-wire map `routeTgtSrc` with the hand-built inverse `routeSrcTgt`.
    This is a REAL wire routing of the `eBaseDefaultVMul`-qubit data band — NOT an abstract cardinality bijection. -/
noncomputable def dataWireRouteAtMul (wEmax wMmax bits : Nat) :
    Equiv.Perm (Fin (eBaseDefaultVMul wEmax wMmax bits)) where
  toFun := fun p => ⟨routeTgtSrc (wEmax + wMmax) bits p.val, routeTgtSrc_lt' wEmax wMmax bits p.val p.isLt⟩
  invFun := fun q => ⟨routeSrcTgt (wEmax + wMmax) bits q.val, routeSrcTgt_lt' wEmax wMmax bits q.val q.isLt⟩
  left_inv := fun p => Fin.ext (routeSrcTgt_routeTgtSrc' wEmax wMmax bits p.val p.isLt)
  right_inv := fun q => Fin.ext (routeTgtSrc_routeSrcTgt' wEmax wMmax bits q.val q.isLt)

/-- The CONTIGUOUS two-coset source funbool: control at wire `0`, accumulator value `va` in the block
    `[1, 1+bits)`, multiplicand value `vy` in `[1+bits, 1+2·bits)`, clean above. -/
def contigFunAtMul (bits va vy : Nat) : Nat → Bool := fun p =>
  if p = 0 then true
  else if p < 1 + bits then va.testBit (p - 1)
  else if p < 1 + 2 * bits then vy.testBit (p - 1 - bits)
  else false

/-- The CONTIGUOUS two-coset uniform source state on `Fin (2^eBaseDefaultVMul)` (accumulator residue `0` in the
    low `bits`, multiplicand residue `1` in the next `bits`) — the ordinary coset state in contiguous layout. -/
noncomputable def contigTwoCosetUniformStateAtMul (wEmax wMmax bits N cm : Nat) :
    Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (eBaseDefaultVMul wEmax wMmax bits) (contigFunAtMul bits (va : Nat) (vy : Nat))

/-! ### Deliverable C (R79 source factorization) — the contiguous source is a CLEAN TENSOR of two coset factors.

  The reviewer's Deliverable-C fallback: factor the contiguous two-coset source into two contiguous coset
  factors plus clean rest, and identify exactly the placement circuit needed for `cosetStatePrep`.  The
  source funbool `contigFunAtMul` factors per representative pair, on the split register
  `1 + (bits + (bits + restDim))`, as
      control|1⟩ ⊗ (`va` LSB block on `bits` wires) ⊗ (`vy` LSB block on `bits` wires) ⊗ |0…0⟩_rest,
  where each block is the LSB bit-encoding of the value.  Summing the two coset-window sums through the
  (bilinear) tensor, the whole source is `|1⟩ ⊗ cosetWindowLSBState(0) ⊗ cosetWindowLSBState(1) ⊗ |0…0⟩`
  (see `contigFunAtMul_factor`).  Each `cosetWindowLSBState bits N cm k` is an ORDINARY single-coset
  uniform state in LSB layout on `bits` wires — the object a single `RunwayPrepCore.cosetStatePrep`
  (npar_H + window permGate, with its OWN ancilla) prepares ONLY AFTER the R80 scaling + clean-ancilla +
  bit-reversal bridge (`EHMulScratchPrep.uc_eval_cosetStatePrep_factor` + `uc_eval_bitRevGate_cosetState`);
  `cosetStatePrep` itself outputs a SCALED, value-indexed coset state on `2·bits` wires, not this directly.
  The REMAINING C gap is the LSB-layout /
  value-scaling / ancilla bridge from `cosetStatePrep`'s `cosetState` to `cosetWindowLSBState`, plus
  placing the two factors at wire offsets `1` and `1+bits`.  (Not welded here — this is the concrete
  factorization the reviewer asked for as the C fallback.) -/

/-- One contiguous single-coset uniform state in LSB layout on `bits` wires (residue window `k`).  The
    object a single `RunwayPrepCore.cosetStatePrep` prepares (modulo the LSB / ancilla / scaling bridge). -/
noncomputable def cosetWindowLSBState (bits N cm k : Nat) : Matrix (Fin (2 ^ bits)) (Fin 1) ℂ :=
  ∑ v ∈ cosetWindow (2 ^ bits) N cm k, ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
    f_to_vec bits (fun j => (v : Nat).testBit j)

/-- **★★ Deliverable C (per-branch tensor factorization).**  The contiguous source funbool factors, on
    the split register `1 + (bits + (bits + restDim))`, as control ⊗ `va`-block ⊗ `vy`-block ⊗ clean rest,
    where the `va`/`vy` blocks are the LSB bit-encodings of `va`/`vy` and the control is `|1⟩`.  Three
    applications of `f_to_vec_kron_split`; each block matched pointwise from `contigFunAtMul`. -/
theorem contigFunAtMul_factor (bits va vy restDim : Nat) :
    f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits va vy)
      = kron_vec (f_to_vec 1 (fun _ => true))
          (kron_vec (f_to_vec bits (fun j => va.testBit j))
            (kron_vec (f_to_vec bits (fun j => vy.testBit j))
              (f_to_vec restDim (fun _ => false)))) := by
  have hc : f_to_vec 1 (contigFunAtMul bits va vy) = f_to_vec 1 (fun _ => true) :=
    FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun i hi => by
      interval_cases i; simp [contigFunAtMul])
  have ha : f_to_vec bits (fun j => contigFunAtMul bits va vy (1 + j))
      = f_to_vec bits (fun j => va.testBit j) :=
    FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun j hj => by
      show contigFunAtMul bits va vy (1 + j) = va.testBit j
      unfold contigFunAtMul; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega)
  have hb : f_to_vec bits (fun j => contigFunAtMul bits va vy (1 + (bits + j)))
      = f_to_vec bits (fun j => vy.testBit j) :=
    FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun j hj => by
      show contigFunAtMul bits va vy (1 + (bits + j)) = vy.testBit j
      unfold contigFunAtMul; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega)
  have hr : f_to_vec restDim (fun j => contigFunAtMul bits va vy (1 + (bits + (bits + j))))
      = f_to_vec restDim (fun _ => false) :=
    FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun j hj => by
      show contigFunAtMul bits va vy (1 + (bits + (bits + j))) = false
      unfold contigFunAtMul; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  rw [f_to_vec_kron_split 1 (bits + (bits + restDim)),
      f_to_vec_kron_split bits (bits + restDim),
      f_to_vec_kron_split bits restDim]
  rw [hc, ha, hb, hr]

/-- `kron_vec` distributes over a Finset sum in the LEFT factor. -/
theorem kron_finset_sum_left {a b : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (φ : Matrix (Fin (2 ^ b)) (Fin 1) ℂ) :
    kron_vec (∑ i ∈ s, f i) φ = ∑ i ∈ s, kron_vec (f i) φ := by
  funext i j
  rw [Matrix.sum_apply, kron_vec_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun y _ => (kron_vec_apply (f y) φ i j).symm)

/-- `kron_vec` distributes over a Finset sum in the RIGHT factor. -/
theorem kron_finset_sum_right {a b : Nat} {ι : Type*} (φ : Matrix (Fin (2 ^ a)) (Fin 1) ℂ)
    (s : Finset ι) (f : ι → Matrix (Fin (2 ^ b)) (Fin 1) ℂ) :
    kron_vec φ (∑ i ∈ s, f i) = ∑ i ∈ s, kron_vec φ (f i) := by
  funext i j
  rw [Matrix.sum_apply, kron_vec_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => (kron_vec_apply φ (f y) i j).symm)

/-- **★★★ Deliverable C (STATE factorization) — the contiguous two-coset source IS a clean tensor of two
    single-coset factors plus clean rest.**  On the split register `1 + (bits + (bits + restDim))`, the
    ordinary contiguous two-coset uniform state factors as
        |1⟩_control ⊗ cosetWindowLSBState(residue 0) ⊗ cosetWindowLSBState(residue 1) ⊗ |0…0⟩_rest,
    where each `cosetWindowLSBState bits N cm k` is an ORDINARY single-coset uniform state in LSB layout on
    `bits` wires (the object a single `RunwayPrepCore.cosetStatePrep` prepares ONLY VIA the R80 scaling +
    clean-ancilla + bit-reversal bridge — see `EHMulScratchPrep`; `cosetStatePrep` alone gives a SCALED
    value-indexed state on `2·bits` wires).  This is EXACTLY the
    reviewer's Deliverable-C fallback: `contigTwoCosetUniformStateAtMul` factored into two contiguous coset
    factors plus clean rest, isolating the remaining prep to two INDEPENDENT single-coset preps + a control
    NOT.  Proof: per-branch `contigFunAtMul_factor` + bilinear distribution of the two coset sums through the
    tensor.  (The full `cosetStatePrep`×2 weld — matching `cosetState`'s Nat-value/ancilla/scaling to
    `cosetWindowLSBState` — remains; this is the state-level factorization, not that weld.) -/
theorem contigTwoCosetUniformStateAtMul_split_factor (bits N cm restDim : Nat) :
    (∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits (va : Nat) (vy : Nat)))
      = kron_vec (f_to_vec 1 (fun _ => true))
          (kron_vec (cosetWindowLSBState bits N cm 0)
            (kron_vec (cosetWindowLSBState bits N cm 1)
              (f_to_vec restDim (fun _ => false)))) := by
  have hstep : (∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits (va : Nat) (vy : Nat)))
      = ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            kron_vec (f_to_vec 1 (fun _ => true))
              (kron_vec (f_to_vec bits (fun j => (va : Nat).testBit j))
                (kron_vec (f_to_vec bits (fun j => (vy : Nat).testBit j))
                  (f_to_vec restDim (fun _ => false)))) :=
    Finset.sum_congr rfl (fun va _ => Finset.sum_congr rfl (fun vy _ => by
      rw [contigFunAtMul_factor bits (va : Nat) (vy : Nat) restDim]))
  rw [hstep]
  unfold cosetWindowLSBState
  simp only [kron_finset_sum_right, kron_finset_sum_left, kron_vec_smul_left, kron_vec_smul_right,
    Finset.smul_sum]
  exact Finset.sum_comm

/-- **★★★ Deliverable C (the wire-INDEX theorem).**  Reading the CONTIGUOUS source funbool through the wire
    routing `routeTgtSrc` reproduces the footprint funbool `expMulInputAccOfVMul … va vy 0` bit-for-bit on the
    data band `[0, eBaseDefaultVMul)`: control at `0`, accumulator at the augend odd offsets, multiplicand at
    the top `bits` wires, clean elsewhere.  A genuine per-wire computation. -/
theorem contigFun_route_eq_footprint (wEmax wMmax bits Le : Nat) (va vy p : Nat)
    (hp : p < eBaseDefaultVMul wEmax wMmax bits) :
    contigFunAtMul bits va vy (routeTgtSrc (wEmax + wMmax) bits p)
      = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy 0 p := by
  set W := wEmax + wMmax with hW
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hdim : eBaseDefaultVMul wEmax wMmax bits = 2 + 2 * W + 3 * bits := by
    rw [eBaseDefaultVMul_eq]
  rw [hdim] at hp
  have haug : ∀ i, cuccaroAdder.augendIdx (1 + 2 * W) i = 1 + 2 * W + 2 * i + 1 := fun _ => rfl
  rw [routeTgtSrc]
  split_ifs with h0 hA hM hRA
  · -- control
    subst h0
    rw [contigFunAtMul, if_pos rfl]
    exact (expMulInputAccOfVMul_offAugend wEmax wMmax bits Le va vy 0 0
      (fun i _ heq => by rw [haug] at heq; omega)).trans
      (expMulInputOfVMul_ctrl cuccaroAdder wEmax wMmax bits Le vy 0) |>.symm
  · -- accumulator (augend odd offset): p = 1+2W+2i+1, i = (p-(1+2W)-1)/2 < bits
    obtain ⟨hlo, hhi, hpar⟩ := hA
    set i := (p - (1 + 2 * W) - 1) / 2 with hi
    have hib : i < bits := by omega
    have hpeq : p = cuccaroAdder.augendIdx (1 + 2 * W) i := by rw [haug]; omega
    rw [contigFunAtMul, if_neg (by omega), if_pos (by omega)]
    rw [hpeq, expMulInputAccOfVMul_acc wEmax wMmax bits Le va vy 0 i hib]
    congr 1; omega
  · -- multiplicand (top bits): p = 1+2W+2bits+1+i, i = p-(1+2W+2bits+1) < bits
    set i := p - (1 + 2 * W + 2 * bits + 1) with hi
    have hib : i < bits := by omega
    have hpeq : p = 1 + 2 * W + cuccaroAdder.span bits + i := by rw [hspan]; omega
    rw [contigFunAtMul, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hpeq, expMulInputAccOfVMul_y wEmax wMmax bits Le va vy 0 i hib]
    congr 1; omega
  · -- rest A: p ∈ {1,...,1+2W}; footprint false; contig source ≥ 1+2bits → false
    have hoff : ∀ j, j < bits → p ≠ cuccaroAdder.augendIdx (1 + 2 * W) j := by
      intro j hj heq; rw [haug] at heq; omega
    rw [expMulInputAccOfVMul_offAugend wEmax wMmax bits Le va vy 0 p hoff,
        expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le vy 0 p
          (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)]
    rw [contigFunAtMul, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · -- rest B: even augend offset in (1+2W, 1+2W+2bits]; footprint false; contig source ≥ 1+2bits → false
    have hoff : ∀ j, j < bits → p ≠ cuccaroAdder.augendIdx (1 + 2 * W) j := by
      intro j hj heq; rw [haug] at heq
      -- p = 1+2W+2j+1 is odd offset, contradicting even-offset rest B (hA fails ⇒ offset even)
      apply hA; exact ⟨by omega, by omega, by omega⟩
    rw [expMulInputAccOfVMul_offAugend wEmax wMmax bits Le va vy 0 p hoff,
        expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le vy 0 p
          (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)]
    rw [contigFunAtMul, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **★★ Deliverable C (per summand) — the wire routing carries ONE contiguous source basis state to the
    footprint basis state.**  Applying the induced basis permutation `(wireBasisPerm … (dataWireRouteAtMul …)).symm`
    to a contiguous `f_to_vec` summand yields the footprint `f_to_vec` summand, via
    `permState_wireBasisPerm_f_to_vec` (the REAL wire-level action) + `contigFun_route_eq_footprint`. -/
theorem dataWireRoute_branch_weld (wEmax wMmax bits Le va vy : Nat) :
    permState (wireBasisPerm (eBaseDefaultVMul wEmax wMmax bits) (dataWireRouteAtMul wEmax wMmax bits)).symm
        (f_to_vec (eBaseDefaultVMul wEmax wMmax bits) (contigFunAtMul bits va vy))
      = f_to_vec (eBaseDefaultVMul wEmax wMmax bits)
          (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy 0) := by
  rw [permState_wireBasisPerm_f_to_vec]
  unfold f_to_vec
  congr 1
  refine funbool_to_nat_congr (eBaseDefaultVMul wEmax wMmax bits) _ _ (fun q hq => ?_)
  show extendBool (eBaseDefaultVMul wEmax wMmax bits)
      ((fun i => contigFunAtMul bits va vy i.val) ∘ (dataWireRouteAtMul wEmax wMmax bits)) q
    = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy 0 q
  rw [extendBool, dif_pos hq]
  show contigFunAtMul bits va vy (routeTgtSrc (wEmax + wMmax) bits q)
    = expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy 0 q
  exact contigFun_route_eq_footprint wEmax wMmax bits Le va vy q hq

/-- **★★★ Deliverable C (KEY) — the CONCRETE WIRE-INDUCED layout weld.**  The bits-wide two-coset DATA band
    `dataBandStateTwoAtMul … 0 1 0 id` IS the induced basis permutation `wireBasisPerm … (dataWireRouteAtMul …)`
    of the ordinary CONTIGUOUS two-coset uniform source.  This SEPARATES coset preparation (the contiguous
    source, `cosetStatePrep`-preparable) from footprint PLACEMENT — and the placement is a REAL WIRE ROUTING
    `wireBasisPerm dim π` of a concrete `π = dataWireRouteAtMul` (NOT a cardinality bijection), proved summand-by
    summand via the wire-level action `permState_wireBasisPerm_f_to_vec`. -/
theorem dataBandStateTwoAtMul_wire_layout_weld (wEmax wMmax bits Le N cm : Nat) :
    permState (wireBasisPerm (eBaseDefaultVMul wEmax wMmax bits) (dataWireRouteAtMul wEmax wMmax bits)).symm
        (contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm)
      = dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 1 0 (fun v => v) := by
  unfold contigTwoCosetUniformStateAtMul dataBandStateTwoAtMul
  funext i z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  simp only [permState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun va _ => ?_)
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  have hbranch := dataWireRoute_branch_weld wEmax wMmax bits Le (va : Nat) (vy : Nat)
  have hpt := congrFun (congrFun hbranch i) 0
  simp only [permState] at hpt
  rw [hpt]

/-! ### Deliverable B (R79) — the DATA-band wire layout as a REAL SWAP-network `uc_eval` gate.

  Round 78 exhibited the data band as `permState (wireBasisPerm dim dataWireRouteAtMul)` of the
  contiguous source — an INDUCED BASIS PERMUTATION, not a circuit.  Round 79 collapses that into a
  real syntactic SWAP network `dataWireRouteGateAtMul` (built only from `swapPair`/`Gate.seq`, no
  `permGate`, no ancilla) via the reusable `WirePermSwapNetwork.wirePermSwapGate`.  Its `uc_eval`
  action is EXACTLY the Round-78 `permState` placement, so every Round-78 weld lifts to a `uc_eval`
  gate statement. -/

theorem eBaseDefaultVMul_pos (wEmax wMmax bits : Nat) : 0 < eBaseDefaultVMul wEmax wMmax bits := by
  rw [eBaseDefaultVMul_eq]; omega

/-- **★★ Deliverable B (R79) — the AtMul data-band wire-routing SWAP-network gate.**  A REAL
    syntactic circuit (a swap network — `dataWireRouteGateAtMul_isSwapNet`) realizing the concrete
    wire routing `dataWireRouteAtMul`, replacing the Round-78 `permState (wireBasisPerm …)`
    placement with a genuine `uc_eval` gate. -/
noncomputable def dataWireRouteGateAtMul (wEmax wMmax bits : Nat) : FormalRV.Framework.Gate :=
  wirePermSwapGate (eBaseDefaultVMul wEmax wMmax bits) (eBaseDefaultVMul_pos wEmax wMmax bits)
    (dataWireRouteAtMul wEmax wMmax bits)

/-- `dataWireRouteGateAtMul` is provably a swap network (`Gate.I`/`swapPair`/`Gate.seq` only). -/
theorem dataWireRouteGateAtMul_isSwapNet (wEmax wMmax bits : Nat) :
    SwapNet (dataWireRouteGateAtMul wEmax wMmax bits) :=
  wirePermSwapGate_isSwapNet _ _ _

/-- The gate's `uc_eval` action IS the induced basis permutation of the wire routing. -/
theorem dataWireRouteGateAtMul_uc_eval (wEmax wMmax bits : Nat)
    (s : Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ) :
    uc_eval (FormalRV.BQAlgo.Gate.toUCom (eBaseDefaultVMul wEmax wMmax bits)
        (dataWireRouteGateAtMul wEmax wMmax bits)) * s
      = permState (wireBasisPerm (eBaseDefaultVMul wEmax wMmax bits)
          (dataWireRouteAtMul wEmax wMmax bits)).symm s := by
  unfold dataWireRouteGateAtMul
  exact wirePermSwapGate_uc_eval _ _ _ s

/-- **★★★ Deliverable B (KEY) — the DATA band IS a REAL SWAP-network `uc_eval` gate applied to the
    contiguous source.**  Replaces `dataBandStateTwoAtMul_wire_layout_weld`'s `permState` with the
    actual circuit `dataWireRouteGateAtMul`: the bits-wide two-coset DATA band
    `dataBandStateTwoAtMul … 0 1 0 id` equals `uc_eval (dataWireRouteGateAtMul) ·
    contigTwoCosetUniformStateAtMul`.  This is the Round-79 minimum goal — a real syntactic layout
    gate replacing the `permState (wireBasisPerm …)` data placement. -/
theorem dataBandStateTwoAtMul_wire_layout_uc_eval (wEmax wMmax bits Le N cm : Nat) :
    uc_eval (FormalRV.BQAlgo.Gate.toUCom (eBaseDefaultVMul wEmax wMmax bits)
        (dataWireRouteGateAtMul wEmax wMmax bits))
        * contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm
      = dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 1 0 (fun v => v) := by
  rw [dataWireRouteGateAtMul_uc_eval]
  exact dataBandStateTwoAtMul_wire_layout_weld wEmax wMmax bits Le N cm

/-- **★★ Deliverable B (per-branch) — the SWAP-network gate carries ONE contiguous source basis
    state to the footprint basis state.**  `uc_eval (dataWireRouteGateAtMul) · f_to_vec (contigFunAtMul
    va vy) = f_to_vec (expMulInputAccOfVMul va vy 0)`. -/
theorem dataWireRouteGateAtMul_correct_branch (wEmax wMmax bits Le va vy : Nat) :
    uc_eval (FormalRV.BQAlgo.Gate.toUCom (eBaseDefaultVMul wEmax wMmax bits)
        (dataWireRouteGateAtMul wEmax wMmax bits))
        * f_to_vec (eBaseDefaultVMul wEmax wMmax bits) (contigFunAtMul bits va vy)
      = f_to_vec (eBaseDefaultVMul wEmax wMmax bits)
          (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy 0) := by
  rw [dataWireRouteGateAtMul_uc_eval]
  exact dataWireRoute_branch_weld wEmax wMmax bits Le va vy

/-! ### Deliverable E (semantic assembly) — `foldIdealStateAtMul … 0` as (exponent-Hadamard circuit) applied
    to (WIRE-PLACEMENT of an ordinary contiguous two-coset source) ⊗ |0…0⟩. -/

/-- **★★★ Deliverable E (semantic assembly) — the pass-0 ideal state IS the exponent-Hadamard circuit applied to
    `(placed data band) ⊗ |0…0⟩`.**  For any uniform-amplitude coefficient table (`c e = 1/√2^Le`), composes A
    (the fold factors as data ⊗ exponent super), B (the exponent super IS `uc_eval expPlacementPrepAtMul · |0…0⟩`)
    and C (the data band IS the wire-routing placement of the contiguous source).  The exponent register is a REAL
    Hadamard circuit on `|0…0⟩`; the data register is the CONCRETE WIRE-ROUTING placement
    (`permState (wireBasisPerm … dataWireRouteAtMul).symm`) of the ordinary contiguous two-coset uniform source. -/
theorem foldIdealStateAtMul_zero_eq_expPlacement_wireLayout
    (wEmax wMmax bits Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ) (hLe : 0 < Le)
    (hc : ∀ e ∈ Finset.range (2 ^ Le), c e = (1 : ℂ) / Real.sqrt (2 ^ Le : ℝ)) :
    foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0
      = uc_eval (expPlacementPrepAtMul wEmax wMmax bits Le)
          * kron_vec
              (permState (wireBasisPerm (eBaseDefaultVMul wEmax wMmax bits)
                  (dataWireRouteAtMul wEmax wMmax bits)).symm
                (contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm))
              (basis0 Le) := by
  rw [foldIdealStateAtMul_zero_eq_kron,
      dataBandStateTwoAtMul_wire_layout_weld wEmax wMmax bits Le N cm,
      expPlacementPrepAtMul_weld wEmax wMmax bits Le hLe]
  refine congrArg (fun z => kron_vec (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 1 0 (fun v => v)) z) ?_
  exact Finset.sum_congr rfl (fun e he => by rw [hc e he])

/-- **★★★ Deliverable E (two-base ehInput) — the R77 capstone's LITERAL physical input as (exponent-Hadamard
    circuit) applied to (WIRE-PLACEMENT of the ordinary contiguous two-coset source) ⊗ |0…0⟩.**  Specializes the
    assembly to the exact-width EH coefficient table `cFlatV wY nY (ehInput ℓ m)`: at the two-base widths
    `LX = ℓ+m`, `LY = ℓ` the exponent-register width `Le = 2ℓ+m`, so the uniform amplitude `1/√2^(2ℓ+m)` matches
    `1/√2^Le` (discharging `hc`).  The exact input to the R77 hbits-free AtMul capstone, synthesized from `|0…0⟩`
    up to the semantic contiguous source. -/
theorem foldIdealStateAtMul_ehInput_eq_expPlacement_wireLayout
    (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY N cm ℓ m g y_inv : Nat)
    (hℓ : 0 < ℓ)
    (hA : prefixW wX nX = ℓ + m) (hB : prefixW wY nY = ℓ) :
    foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
        (cFlatV wY nY (ehInput ℓ m)) 0
      = uc_eval (expPlacementPrepAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
          * kron_vec
              (permState (wireBasisPerm (eBaseDefaultVMul wEmax wMmax bits)
                  (dataWireRouteAtMul wEmax wMmax bits)).symm
                (contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm))
              (basis0 (prefixW wY nY + prefixW wX nX)) := by
  have hwidth : prefixW wY nY + prefixW wX nX = 2 * ℓ + m := by rw [hA, hB]; ring
  refine foldIdealStateAtMul_zero_eq_expPlacement_wireLayout wEmax wMmax bits
    (prefixW wY nY + prefixW wX nX) N cm (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY (ehInput ℓ m)) ?_ ?_
  · rw [hwidth]; omega
  · intro e _
    simp only [cFlatV, ehInput]
    rw [hwidth]

/-! ### Deliverable F — the FROM-|0…0⟩ physical `≥ 1/8 − error` capstone (semantic assembly of the init prep). -/

/-- The assembled from-|0…0⟩ initialization STATE: `(exponent-Hadamard circuit) · ((wire-routing placement of the
    contiguous two-coset source) ⊗ |0…0⟩)`, typed at the oracle's dimension `2^expTopIdxVMul` (defeq to
    `2^(eBaseDefaultVMul + Le)`). -/
noncomputable def ehTwoBaseAtMulInitState (wEmax wMmax bits N cm : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat) :
    Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))) (Fin 1) ℂ :=
  uc_eval (expPlacementPrepAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    * kron_vec
        (permState (wireBasisPerm (eBaseDefaultVMul wEmax wMmax bits)
            (dataWireRouteAtMul wEmax wMmax bits)).symm
          (contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm))
        (basis0 (prefixW wY nY + prefixW wX nX))

/-- `ehTwoBaseAtMulInitState` IS the R77 capstone's literal physical input (a defeq restatement of the E-assembly
    at the oracle dimension). -/
theorem foldIdealStateAtMul_ehInput_eq_initState
    (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY N cm ℓ m g y_inv : Nat)
    (hℓ : 0 < ℓ) (hA : prefixW wX nX = ℓ + m) (hB : prefixW wY nY = ℓ) :
    foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
        (cFlatV wY nY (ehInput ℓ m)) 0
      = ehTwoBaseAtMulInitState wEmax wMmax bits N cm wY wX nX nY :=
  foldIdealStateAtMul_ehInput_eq_expPlacement_wireLayout wEmax wMmax bits wY wX nX nY N cm ℓ m g y_inv
    hℓ hA hB

/-- **★★★ Deliverable F — the R77 hbits-free AtMul `≥ 1/8 − error` capstone, RE-BASED on the from-|0…0⟩
    initialization.**  The physical side now LITERALLY contains the initialization state
    `uc_eval (expPlacementPrepAtMul …) · kron_vec (permState (wireBasisPerm … dataWireRouteAtMul).symm
    contigTwoCosetUniformStateAtMul) (basis0 Le)` — a REAL parallel-Hadamard exponent circuit on `|0…0⟩` tensored
    with the CONCRETE WIRE-ROUTING placement of the ordinary contiguous two-coset source — followed by the real
    folded oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMul`, the real bit-reversal adapter `flatControlBitReverse`,
    and the coherent two-register QFT `liftedTwoRegQFT`.  Same `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` bound
    under `EHNoWrap S`.  Obtained by substituting the E-assembly
    (`foldIdealStateAtMul_ehInput_eq_expPlacement_wireLayout`) into the R77 partial-window capstone.

    HONEST SCOPE: the exponent leg is a genuine `uc_eval` circuit on `|0…0⟩`; the data-band leg is the CONCRETE
    WIRE-ROUTING placement `permState (wireBasisPerm … dataWireRouteAtMul).symm` of the ordinary contiguous
    two-coset source (Deliverable C).  A single fully-syntactic `uc_eval initGate · |0…0⟩` collapsing that
    `permState` into a `permGate` requires ancilla headroom on the tight `eBaseDefaultVMul` band that this
    footprint does not carry (Deliverable D blocker); the placement here is the induced basis permutation of a
    REAL wire routing, NOT an abstract cardinality bijection. -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_wireLayoutInput
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hnw : 0 < mulNumWin bits wMmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin bits wMmax * S.N ≤ 2 ^ bits)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits) (hnw' : EHNoWrap S)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax) :
    (1 / 8 : ℝ) - 2 * (↑(nY + nX)) * Real.sqrt (4 * (1 * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY),
          FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
            (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
              * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultVMul wEmax wMmax bits))
                  * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                      (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                        (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                            (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                            (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits S.N wY wX nX nY S.g ginv
                              S.y_inv y_inv_inv))
                          * ehTwoBaseAtMulInitState wEmax wMmax bits S.N cm wY wX nX nY)))) := by
  have hA : prefixW wX nX = S.ℓ + S.m := by
    rw [hwX, hnXeq]; exact prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW wY nY = S.ℓ := by rw [hwY, hnYeq]; exact prefixW_widthsOf S.ℓ wEmax hwEmax
  have hcap := adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul S wEmax wMmax
    bits wY wX nX nY cm ginv y_inv_inv hwEmax hwMmax hwEM hb1 hnw hgg hyi hbudget hfit0 hfitAll hfitT ht
    hnw' hwX hwY hnXeq hnYeq
  rw [foldIdealStateAtMul_ehInput_eq_initState wEmax wMmax bits wY wX nX nY S.N cm
        S.ℓ S.m S.g S.y_inv S.h_ℓ hA hB] at hcap
  exact hcap

/-! ### Verification. -/

-- A.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.foldIdealStateAtMul_zero_eq_kron

-- B.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.expPlacementPrepAtMul_weld

-- C.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.contigFun_route_eq_footprint
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataWireRoute_branch_weld
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataBandStateTwoAtMul_wire_layout_weld

-- C (R79 — contiguous source tensor factorization).
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.contigFunAtMul_factor
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.contigTwoCosetUniformStateAtMul_split_factor

-- B (R79 — SWAP-network layout gate).
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataWireRouteGateAtMul_uc_eval
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataBandStateTwoAtMul_wire_layout_uc_eval
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.dataWireRouteGateAtMul_correct_branch

-- E.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.foldIdealStateAtMul_zero_eq_expPlacement_wireLayout
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.foldIdealStateAtMul_ehInput_eq_expPlacement_wireLayout

-- F.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.foldIdealStateAtMul_ehInput_eq_initState
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulInitPrep.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_wireLayoutInput

end FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
