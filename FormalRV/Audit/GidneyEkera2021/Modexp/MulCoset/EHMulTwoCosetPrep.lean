/-
  FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep — the TWO-COSET contiguous-source prep with EXPLICIT
  scratch, via the reorder-SWAP architecture (Round 83).
  ════════════════════════════════════════════════════════════════════════════

  Round 82 gave the single-coset LSB prep as a real circuit (`singleCosetLSBPrepWithScratch`).  Two copies of
  it (residue 0 and residue 1) placed contiguously — value-then-scratch per coset — plus a control-`X`, give
  the INTERLEAVED state
      |1⟩ ⊗ (v0 ⊗ s0) ⊗ (v1 ⊗ s1) ⊗ |0…0⟩_rest.
  This file supplies the REORDER-SWAP core: a concrete wire permutation `reorderTwoCoset` (realized by the R79
  `wirePermSwapGate`, no `permGate`) that moves the two prep-scratch blocks `s0 s1` to the RIGHTMOST factor, so
  the state becomes `(|1⟩ ⊗ v0 ⊗ v1 ⊗ |0…0⟩_rest) ⊗ (s0 ⊗ s1)` = (contiguous two-coset source) ⊗ (clean
  scratch).  Summing the two coset windows and consuming `contigTwoCosetUniformStateAtMul_split_factor`, the
  reorder of the interleaved SUM state IS `kron_vec (source) (basis0 (2·bits))`.

  This is the mathematical CORE of the two-coset prep (`contigTwoCosetPrepWithScratch`): the reorder + the
  tensor factoring.  The remaining piece is the placement plumbing (two `singleCosetLSBPrepWithScratch`
  embeddings + control-`X`) producing the interleaved state, which uses the Round-82 cast machinery.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulInitPrep
import FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep

open FormalRV.Framework
open FormalRV.Framework (uc_eval kron_vec basis_vector f_to_vec f_to_vec_kron_split
  kron_vec_smul_left kron_vec_smul_right kron_vec_apply)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Shor.SelectedCosetFootprintSuperposition
  (wireBasisPerm permState_wireBasisPerm_f_to_vec)
open FormalRV.Shor.GidneyInPlace.GatePerm (extendBool)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (contigFunAtMul cosetWindowLSBState contigTwoCosetUniformStateAtMul_split_factor
   kron_finset_sum_left kron_finset_sum_right)
open FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork (wirePermSwapGate wirePermSwapGate_uc_eval)

/-! ### §1. The interleaved source funbool and the reorder wire permutation. -/

/-- Total register width of the interleaved prep layout: control (1) + `v0 s0 v1 s1` (`4·bits`) + rest, written
    in the `(source-band) + (2·bits scratch)` split form so the reordered state is `kron` at a matching dim. -/
abbrev totalTC (bits restDim : Nat) : Nat := (1 + (bits + (bits + restDim))) + 2 * bits

/-- The INTERLEAVED source funbool: control at `0`, value `va` at `[1,1+bits)`, scratch `s0=0` at
    `[1+bits,1+2bits)`, value `vy` at `[1+2bits,1+3bits)`, scratch `s1=0` at `[1+3bits,1+4bits)`, clean rest. -/
def interleavedFun (bits va vy : Nat) : Nat → Bool := fun p =>
  if p = 0 then true
  else if p < 1 + bits then va.testBit (p - 1)
  else if p < 1 + 2 * bits then false
  else if p < 1 + 3 * bits then vy.testBit (p - 1 - 2 * bits)
  else false

/-- The reorder (target-wire ↦ source-wire) that pulls `s0 s1` to the end.  Target layout:
    control, `v0`, `v1`, rest, `s0`, `s1`. -/
def reorderTgtSrc (bits restDim p : Nat) : Nat :=
  if p = 0 then 0
  else if p < 1 + bits then p
  else if p < 1 + 2 * bits then p + bits
  else if p < 1 + 2 * bits + restDim then p + 2 * bits
  else if p < 1 + 3 * bits + restDim then p - (bits + restDim)
  else p - restDim

/-- The inverse (source-wire ↦ target-wire). -/
def reorderSrcTgt (bits restDim q : Nat) : Nat :=
  if q = 0 then 0
  else if q < 1 + bits then q
  else if q < 1 + 2 * bits then q + (bits + restDim)
  else if q < 1 + 3 * bits then q - bits
  else if q < 1 + 4 * bits then q + restDim
  else q - 2 * bits

theorem reorderTgtSrc_lt (bits restDim p : Nat) (hp : p < totalTC bits restDim) :
    reorderTgtSrc bits restDim p < totalTC bits restDim := by
  unfold reorderTgtSrc totalTC at *; split_ifs <;> omega

theorem reorderSrcTgt_lt (bits restDim q : Nat) (hq : q < totalTC bits restDim) :
    reorderSrcTgt bits restDim q < totalTC bits restDim := by
  unfold reorderSrcTgt totalTC at *; split_ifs <;> omega

theorem reorderTgtSrc_srcTgt (bits restDim q : Nat) (hq : q < totalTC bits restDim) :
    reorderTgtSrc bits restDim (reorderSrcTgt bits restDim q) = q := by
  unfold totalTC at hq
  rw [reorderSrcTgt]
  split_ifs with h0 h1 h2 h3 h4 <;>
    (rw [reorderTgtSrc]; split_ifs <;> omega)

theorem reorderSrcTgt_tgtSrc (bits restDim p : Nat) (hp : p < totalTC bits restDim) :
    reorderSrcTgt bits restDim (reorderTgtSrc bits restDim p) = p := by
  unfold totalTC at hp
  rw [reorderTgtSrc]
  split_ifs with h0 h1 h2 h3 <;>
    (rw [reorderSrcTgt]; split_ifs <;> omega)

/-- The reorder as a genuine `Equiv.Perm (Fin (totalTC bits restDim))` (hand-built two-sided inverse). -/
noncomputable def reorderPerm (bits restDim : Nat) : Equiv.Perm (Fin (totalTC bits restDim)) where
  toFun p := ⟨reorderTgtSrc bits restDim p.val, reorderTgtSrc_lt bits restDim p.val p.isLt⟩
  invFun q := ⟨reorderSrcTgt bits restDim q.val, reorderSrcTgt_lt bits restDim q.val q.isLt⟩
  left_inv p := Fin.ext (reorderSrcTgt_tgtSrc bits restDim p.val p.isLt)
  right_inv q := Fin.ext (reorderTgtSrc_srcTgt bits restDim q.val q.isLt)

theorem reorderPerm_apply (bits restDim : Nat) (p : Fin (totalTC bits restDim)) :
    (reorderPerm bits restDim p).val = reorderTgtSrc bits restDim p.val := rfl

/-! ### §2. The per-wire funbool weld: reading the interleaved funbool through the reorder gives `contigFunAtMul`. -/

/-- **★★ The per-wire reorder weld.**  `interleavedFun bits va vy (reorderTgtSrc bits restDim p) = contigFunAtMul
    bits va vy p` for every `p < totalTC` — the reorder carries the interleaved layout to the contiguous
    two-coset source (`s0 s1` pulled to the end, everything else placed). -/
theorem interleavedFun_reorder_eq_contigFun (bits restDim va vy p : Nat)
    (hp : p < totalTC bits restDim) :
    interleavedFun bits va vy (reorderTgtSrc bits restDim p) = contigFunAtMul bits va vy p := by
  unfold totalTC at hp
  rw [reorderTgtSrc]
  split_ifs with h0 h1 h2 h3 h4
  · -- p = 0 (control)
    subst h0
    rw [interleavedFun, if_pos rfl, contigFunAtMul, if_pos rfl]
  · -- v0: p ∈ [1,1+bits)
    rw [interleavedFun, if_neg (by omega), if_pos (by omega),
        contigFunAtMul, if_neg (by omega), if_pos (by omega)]
  · -- v1: p ∈ [1+bits,1+2bits), arg = p+bits
    rw [interleavedFun, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        contigFunAtMul, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · -- rest: p ∈ [1+2bits,1+2bits+restDim), arg = p+2bits (≥ 1+4bits → false)
    rw [interleavedFun, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        contigFunAtMul, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · -- s0: p ∈ [1+2bits+restDim,1+3bits+restDim), arg = p-(bits+restDim) ∈ [1+bits,1+2bits) → false
    rw [interleavedFun, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        contigFunAtMul, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · -- s1: p ∈ [1+3bits+restDim, total), arg = p-restDim ∈ [1+3bits,1+4bits) → false
    rw [interleavedFun, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        contigFunAtMul, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **★★ Per-branch reorder state weld.**  Applying the reorder's induced basis permutation to one interleaved
    `f_to_vec` branch yields the contiguous-source `f_to_vec` branch (via `permState_wireBasisPerm_f_to_vec` +
    the per-wire weld). -/
theorem interleaved_branch_reorder (bits restDim va vy : Nat) :
    permState (wireBasisPerm (totalTC bits restDim) (reorderPerm bits restDim)).symm
        (f_to_vec (totalTC bits restDim) (interleavedFun bits va vy))
      = f_to_vec (totalTC bits restDim) (contigFunAtMul bits va vy) := by
  rw [permState_wireBasisPerm_f_to_vec]
  unfold f_to_vec
  congr 1
  refine FormalRV.Framework.funbool_to_nat_congr (totalTC bits restDim) _ _ (fun q hq => ?_)
  show extendBool (totalTC bits restDim)
      ((fun i => interleavedFun bits va vy i.val) ∘ reorderPerm bits restDim) q
    = contigFunAtMul bits va vy q
  rw [extendBool, dif_pos hq]
  show interleavedFun bits va vy (reorderTgtSrc bits restDim q) = contigFunAtMul bits va vy q
  exact interleavedFun_reorder_eq_contigFun bits restDim va vy q hq

/-! ### §3. The state-level reorder: interleaved SUM → `kron_vec (source) (basis0 (2·bits))`. -/

/-- The clean-zeros ancilla of width `w` (as an `f_to_vec` of the all-`false` funbool). -/
theorem f_to_vec_false_eq (w : Nat) :
    f_to_vec w (fun _ => false) = FormalRV.Framework.kron_zeros w :=
  (FormalRV.Framework.kron_zeros_eq_f_to_vec_false w).symm

/-- The INTERLEAVED two-coset SUM state (`Matrix`-typed): `∑_{va,vy} amp·amp · |interleaved va vy⟩`. -/
noncomputable def interleavedSumState (bits N cm restDim : Nat) :
    Matrix (Fin (2 ^ totalTC bits restDim)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (totalTC bits restDim) (interleavedFun bits (va : Nat) (vy : Nat))

/-- **★★★ Deliverable A/B core — the REORDER carries the interleaved two-coset SUM state to
    `(contiguous two-coset source) ⊗ (clean 2·bits scratch)`.**  Consumes
    `contigTwoCosetUniformStateAtMul_split_factor`: after the reorder each branch's interleaved `f_to_vec`
    becomes the contiguous-source `f_to_vec` (via `interleaved_branch_reorder`), which splits as `(source-band)
    ⊗ |0…0⟩_{2·bits}` (`contigFunAtMul` is `false` beyond `1+2·bits`); summing the two coset windows and
    factoring the constant scratch out gives `kron_vec (|1⟩ ⊗ cw0 ⊗ cw1 ⊗ |0…0⟩_rest) (basis0 (2·bits))`. -/
theorem reorder_interleaved_sum (bits N cm restDim : Nat) :
    permState (wireBasisPerm (totalTC bits restDim) (reorderPerm bits restDim)).symm
        (interleavedSumState bits N cm restDim)
      = kron_vec
          (kron_vec (f_to_vec 1 (fun _ => true))
            (kron_vec (cosetWindowLSBState bits N cm 0)
              (kron_vec (cosetWindowLSBState bits N cm 1) (f_to_vec restDim (fun _ => false)))))
          (f_to_vec (2 * bits) (fun _ => false)) := by
  -- Step 1: push the reorder through the double sum (permState is entrywise-linear).
  have hpush : permState (wireBasisPerm (totalTC bits restDim) (reorderPerm bits restDim)).symm
        (interleavedSumState bits N cm restDim)
      = ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            f_to_vec (totalTC bits restDim) (contigFunAtMul bits (va : Nat) (vy : Nat)) := by
    funext i z
    obtain rfl : z = 0 := Subsingleton.elim z 0
    unfold interleavedSumState
    simp only [permState, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl (fun va _ => Finset.sum_congr rfl (fun vy _ => ?_))
    have hbr := interleaved_branch_reorder bits restDim (va : Nat) (vy : Nat)
    have hpt := congrFun (congrFun hbr i) 0
    simp only [permState] at hpt
    rw [hpt]
  rw [hpush]
  -- Step 2: each `f_to_vec totalTC contigFun` splits as (source band) ⊗ |0…0⟩_{2·bits}.
  have hsplit : ∀ va vy,
      f_to_vec (totalTC bits restDim) (contigFunAtMul bits va vy)
        = kron_vec (f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits va vy))
            (f_to_vec (2 * bits) (fun _ => false)) := by
    intro va vy
    show f_to_vec ((1 + (bits + (bits + restDim))) + 2 * bits) (contigFunAtMul bits va vy)
        = kron_vec (f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits va vy))
            (f_to_vec (2 * bits) (fun _ => false))
    rw [f_to_vec_kron_split (1 + (bits + (bits + restDim))) (2 * bits)]
    congr 1
    refine FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun j hj => ?_)
    show contigFunAtMul bits va vy (1 + (bits + (bits + restDim)) + j) = false
    unfold contigFunAtMul; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp_rw [hsplit]
  -- Step 3: pull the constant scratch factor out of the double sum, then apply `split_factor`.
  have hpull : kron_vec
        (∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits (va : Nat) (vy : Nat)))
        (f_to_vec (2 * bits) (fun _ => false))
      = ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            kron_vec (f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits (va : Nat) (vy : Nat)))
              (f_to_vec (2 * bits) (fun _ => false)) := by
    rw [kron_finset_sum_left]
    refine Finset.sum_congr rfl (fun va _ => ?_)
    rw [kron_finset_sum_left]
    refine Finset.sum_congr rfl (fun vy _ => ?_)
    rw [kron_vec_smul_left, kron_vec_smul_left]
  rw [← hpull, contigTwoCosetUniformStateAtMul_split_factor bits N cm restDim]

/-! ### §4. The reorder as a REAL SWAP-network `uc_eval` gate. -/

/-- The reorder SWAP-network gate (a real circuit, no `permGate`) realizing `reorderPerm`. -/
noncomputable def reorderGateTwoCoset (bits restDim : Nat) : FormalRV.Framework.Gate :=
  wirePermSwapGate (totalTC bits restDim) (by unfold totalTC; omega) (reorderPerm bits restDim)

/-- **★★★ Deliverable B core (as a REAL gate) — the reorder SWAP network carries the interleaved two-coset SUM
    state to `(contiguous two-coset source) ⊗ (clean 2·bits scratch)`.**  A genuine `uc_eval` circuit
    (`wirePermSwapGate`, no `permGate`) composed with `reorder_interleaved_sum`. -/
theorem uc_eval_reorderGate_interleaved (bits N cm restDim : Nat) :
    uc_eval (FormalRV.BQAlgo.Gate.toUCom (totalTC bits restDim) (reorderGateTwoCoset bits restDim))
        * interleavedSumState bits N cm restDim
      = kron_vec
          (kron_vec (f_to_vec 1 (fun _ => true))
            (kron_vec (cosetWindowLSBState bits N cm 0)
              (kron_vec (cosetWindowLSBState bits N cm 1) (f_to_vec restDim (fun _ => false)))))
          (f_to_vec (2 * bits) (fun _ => false)) := by
  unfold reorderGateTwoCoset
  rw [wirePermSwapGate_uc_eval (totalTC bits restDim) (by unfold totalTC; omega)
        (reorderPerm bits restDim) (interleavedSumState bits N cm restDim)]
  exact reorder_interleaved_sum bits N cm restDim

/-! ### §5. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.interleavedFun_reorder_eq_contigFun
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.interleaved_branch_reorder
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.reorder_interleaved_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.uc_eval_reorderGate_interleaved

end FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep
