import FormalRV.QParamPPM.CczTeleport.Capsule
import FormalRV.QParamPPM.CczTeleport.Auto.AutoAlgebra

/-!
# Branch-sum steps of the automatic CCZ teleport channel

This module proves the per-step lemmas that evaluate the automatic CCZ teleport's ground commands on a
sum of branches. `condNot_step` shows that `condNotCom r Q` (`X r; cif r Q; X r`) runs `Q` exactly on the
branches whose record is clear, and `frame1` handles a frame step with no junk. For a routing pair it
defines the `Z` and `X` read blocks `zBlock` and `xBlock` and their guarded pair `pairCom`, and
`pair_step` shows that each branch splits by the two outcomes with the pair's projectors and frames
joining the branch operator.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliProductResources
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

/-- `when !r: Q`, as the ground commands `X r; cif r Q; X r`. -/
noncomputable def condNotCom (r : Nat) (Q : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X r)) (Com.useq (Com.meas r Q Com.cskip) (Com.embedU (BaseUCom.X r)))

theorem conjBy_sum_dm (K : Square dim) {ι : Type*} [Fintype ι] (f : ι → DensityMat dim) :
    conjBy K (∑ i, f i) = ∑ i, conjBy K (f i) := by
  simp only [conjBy, Finset.mul_sum, Finset.sum_mul]

theorem pad_σx_sq (r : Nat) (hr : r < dim) : pad_u dim r σx * pad_u dim r σx = 1 := by
  rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hr]

/-- **A negated record guard on a branch sum**: `X r; cif r Q; X r` runs `Q` on exactly the
branches whose record is clear, and leaves the others, when `Q` does not act on `r`. -/
theorem condNot_step {ι : Type*} [Fintype ι] (r : Nat) (hr : r < dim) (Q : BaseCom dim)
    (hQ : ∀ σ : DensityMat dim,
      c_eval Q (conjBy (pad_u dim r σx) σ) = conjBy (pad_u dim r σx) (c_eval Q σ))
    (S S' : ι → DensityMat dim) (sel : ι → Bool) (hsupp : ∀ i, SuppAt dim r (sel i) (S i))
    (hfalse : ∀ i, sel i = false → c_eval Q (S i) = S' i)
    (htrue : ∀ i, sel i = true → S' i = S i) :
    c_eval (condNotCom r Q) (∑ i, S i) = ∑ i, S' i := by
  simp only [condNotCom, c_eval_useq_rw, c_eval_embedU_rw, uc_eval_X_pad, conjBy_sum_dm]
  rw [cond_step r Q (fun i ↦ conjBy (pad_u dim r σx) (S i))
    (fun i ↦ conjBy (pad_u dim r σx) (S' i)) (fun i ↦ !sel i)
    (fun i ↦ by simpa only [conjBy, pad_u_conjTranspose, σx_conjTranspose] using
      suppAt_flip hr (hsupp i))
    (fun i h ↦ by
      have hs : sel i = false := by simpa using h
      rw [hQ, hfalse i hs])
    (fun i h ↦ by
      have hs : sel i = true := by simpa using h
      show conjBy _ (S' i) = conjBy _ (S i)
      rw [htrue i hs]), conjBy_sum_dm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← conjBy_mul, pad_σx_sq r hr]
  simp [conjBy]

/-! ## A routing pair's read block -/

/-- The `Z` read block of a routing pair `(p, q)` for the data pair `(u, v)`: both sites read in
`Z` into `z1 z2`, then the frames `u^(z2 + pv)` and `v^(z1 + pu)` (OCaml `Ppmc.auto_ccx`). -/
noncomputable def zBlock (M : Nat) (p q : Fin dim) (z1 z2 pu pv : Nat) (Fu Fv : BaseCom dim) :
    BaseCom dim :=
  Com.useq (measurementCom dim M z1 [⟨p, .z⟩]) (Com.useq (measurementCom dim M z2 [⟨q, .z⟩])
    (Com.useq (Com.meas z2 Fu Com.cskip) (Com.useq (Com.meas pv Fu Com.cskip)
      (Com.useq (Com.meas z1 Fv Com.cskip) (Com.meas pu Fv Com.cskip)))))

/-- The `X` read block: both sites read in `X` into `x1 x2`, then the frames `u^x1`, `v^x2`. -/
noncomputable def xBlock (M : Nat) (p q : Fin dim) (x1 x2 : Nat) (Fu Fv : BaseCom dim) :
    BaseCom dim :=
  Com.useq (measurementCom dim M x1 [⟨p, .x⟩]) (Com.useq (measurementCom dim M x2 [⟨q, .x⟩])
    (Com.useq (Com.meas x1 Fu Com.cskip) (Com.meas x2 Fv Com.cskip)))

/-- `D` when `s`. -/
noncomputable abbrev ifD (s : Bool) (D : Square dim) : Square dim := if s then D else 1

section blocks

variable {ι : Type*} [Fintype ι]

/-- `frame_step` with no junk. -/
theorem frame1 (r : Nat) (F : BaseCom dim) (D : Square dim) (hF : ∀ σ, c_eval F σ = conjBy D σ)
    (K : ι → Square dim) (hK : ∀ i, CommutesAt (K i) r) (T : ι → DensityMat dim)
    (sel : ι → Bool) (hT : ∀ i, SuppAt dim r (sel i) (T i)) :
    c_eval (Com.meas r F Com.cskip) (∑ i, conjBy (K i) (T i)) =
      ∑ i, conjBy (ifD (sel i) D * K i) (T i) :=
  frame_step r F D hF [] (fun _ h ↦ by simp at h) (fun _ ↦ id) (fun _ ↦ LocalJ.id [])
    (by simp) K hK T sel hT

theorem cProj {P : Square dim} {w : Nat} (h : CommutesAt P w) (b : Bool) :
    CommutesAt (projHalf P b) w := by
  rw [FormalRV.QParamPPM.GenericTChannel.projHalf_eq_halfProj]; exact h.halfProj _

theorem cIfD {D : Square dim} {w : Nat} (h : CommutesAt D w) (s : Bool) : CommutesAt (ifD s D) w := by
  unfold ifD; split
  · exact h
  · exact fun V ↦ by simp

/-- **A `Z` read block on a branch sum**: each branch splits by the two outcomes, written to
`z1 z2`; the two projectors and the four frames join the branch operator. -/
theorem zblock_sum (M : Nat) (p q : Fin dim) (z1 z2 pu pv : Nat) (Fu Fv : BaseCom dim)
    (Du Dv : Square dim) (hFu : ∀ σ, c_eval Fu σ = conjBy Du σ)
    (hFv : ∀ σ, c_eval Fv σ = conjBy Dv σ) (hM : M < dim) (hz1 : z1 < dim) (hz2 : z2 < dim)
    (hpM : (p : Nat) ≠ M) (hqM : (q : Nat) ≠ M) (hpz1 : (p : Nat) ≠ z1) (hqz2 : (q : Nat) ≠ z2)
    (hz1M : z1 ≠ M) (hz2M : z2 ≠ M) (hz12 : z1 ≠ z2)
    (hpu1 : pu ≠ z1) (hpu2 : pu ≠ z2) (hpv1 : pv ≠ z1) (hpv2 : pv ≠ z2)
    (hDu : ∀ w ∈ [z1, z2, pu, pv], CommutesAt Du w) (hDv : ∀ w ∈ [z1, z2, pu, pv], CommutesAt Dv w)
    (K : ι → Square dim) (T : ι → DensityMat dim) (selU selV : ι → Bool)
    (hTM : ∀ i, SuppAt dim M false (T i)) (hTz1 : ∀ i, SuppAt dim z1 false (T i))
    (hTz2 : ∀ i, SuppAt dim z2 false (T i))
    (hTu : ∀ i, SuppAt dim pu (selU i) (T i)) (hTv : ∀ i, SuppAt dim pv (selV i) (T i))
    (hK : ∀ i, ∀ w ∈ [M, z1, z2, pu, pv], CommutesAt (K i) w)
    (hPp : ∀ w ∈ [M, z1, z2, pu, pv], CommutesAt (paulis dim [⟨p, .z⟩]) w)
    (hPq : ∀ w ∈ [M, z1, z2, pu, pv], CommutesAt (paulis dim [⟨q, .z⟩]) w) :
    c_eval (zBlock M p q z1 z2 pu pv Fu Fv) (∑ i, conjBy (K i) (T i)) =
      ∑ r : (ι × Bool) × Bool, conjBy (ifD (selU r.1.1) Dv * (ifD r.1.2 Dv * (ifD (selV r.1.1) Du *
        (ifD r.2 Du * (projHalf (paulis dim [⟨q, .z⟩]) r.2 *
          (projHalf (paulis dim [⟨p, .z⟩]) r.1.2 * K r.1.1))))))
        (flip z2 r.2 (flip z1 r.1.2 (T r.1.1))) := by
  have flipS : ∀ {r w : Nat} (b b' : Bool) {σ : DensityMat dim}, r ≠ w → SuppAt dim w b' σ →
      SuppAt dim w b' (flip r b σ) := fun b b' _ h hs ↦ flip_supp_other h b b' hs
  simp only [zBlock, c_eval_useq_rw]
  rw [meas_step M z1 [⟨p, .z⟩] hM (by simp) (by simp) (by simpa using Ne.symm hpM)
    (by simpa using Ne.symm hpz1) hz1M K T hTM (fun i ↦ (hK i M (by simp)).proj false)
    (fun i ↦ hK i z1 (by simp)) (hPp z1 (by simp))]
  rw [meas_step M z2 [⟨q, .z⟩] hM (by simp) (by simp) (by simpa using Ne.symm hqM)
    (by simpa using Ne.symm hqz2) hz2M
    (fun r : ι × Bool ↦ projHalf (paulis dim [⟨p, .z⟩]) r.2 * K r.1)
    (fun r ↦ flip z1 r.2 (T r.1)) (fun r ↦ flipS _ _ hz1M (hTM r.1))
    (fun r ↦ ((cProj (hPp M (by simp)) r.2).mul (hK r.1 M (by simp))).proj false)
    (fun r ↦ (cProj (hPp z2 (by simp)) r.2).mul (hK r.1 z2 (by simp))) (hPq z2 (by simp))]
  have hK2 : ∀ w ∈ [M, z1, z2, pu, pv], ∀ r : (ι × Bool) × Bool,
      CommutesAt (projHalf (paulis dim [⟨q, .z⟩]) r.2 *
        (projHalf (paulis dim [⟨p, .z⟩]) r.1.2 * K r.1.1)) w :=
    fun w hw r ↦ (cProj (hPq w hw) r.2).mul ((cProj (hPp w hw) r.1.2).mul (hK r.1.1 w hw))
  have mem : ∀ w ∈ [z1, z2, pu, pv], w ∈ [M, z1, z2, pu, pv] := fun w hw ↦ List.mem_cons_of_mem _ hw
  rw [frame1 z2 Fu Du hFu _ (hK2 z2 (by simp)) _ (fun r ↦ r.2)
    (fun r ↦ flip_supp_self hz2 r.2 (flipS _ _ hz12 (hTz2 r.1.1)))]
  rw [frame1 pv Fu Du hFu _ (fun r ↦ (cIfD (hDu pv (by simp)) _).mul (hK2 pv (by simp) r)) _
    (fun r ↦ selV r.1.1) (fun r ↦ flipS _ _ (Ne.symm hpv2) (flipS _ _ (Ne.symm hpv1) (hTv r.1.1)))]
  rw [frame1 z1 Fv Dv hFv _ (fun r ↦ (cIfD (hDu z1 (by simp)) _).mul ((cIfD (hDu z1 (by simp)) _).mul
      (hK2 z1 (by simp) r))) _ (fun r ↦ r.1.2)
    (fun r ↦ flipS _ _ hz12.symm (flip_supp_self hz1 r.1.2 (hTz1 r.1.1)))]
  rw [frame1 pu Fv Dv hFv _ (fun r ↦ (cIfD (hDv pu (by simp)) _).mul ((cIfD (hDu pu (by simp)) _).mul
      ((cIfD (hDu pu (by simp)) _).mul (hK2 pu (by simp) r)))) _ (fun r ↦ selU r.1.1)
    (fun r ↦ flipS _ _ (Ne.symm hpu2) (flipS _ _ (Ne.symm hpu1) (hTu r.1.1)))]

/-- **An `X` read block on a branch sum**: each branch splits by the two outcomes, written to
`x1 x2`; the two projectors and the two frames join the branch operator. -/
theorem xblock_sum (M : Nat) (p q : Fin dim) (x1 x2 : Nat) (Fu Fv : BaseCom dim)
    (Du Dv : Square dim) (hFu : ∀ σ, c_eval Fu σ = conjBy Du σ)
    (hFv : ∀ σ, c_eval Fv σ = conjBy Dv σ) (hM : M < dim) (hx1 : x1 < dim) (hx2 : x2 < dim)
    (hpM : (p : Nat) ≠ M) (hqM : (q : Nat) ≠ M) (hpx1 : (p : Nat) ≠ x1) (hqx2 : (q : Nat) ≠ x2)
    (hx1M : x1 ≠ M) (hx2M : x2 ≠ M) (hx12 : x1 ≠ x2)
    (hDu : ∀ w ∈ [x1, x2], CommutesAt Du w) (hDv : ∀ w ∈ [x1, x2], CommutesAt Dv w)
    (K : ι → Square dim) (T : ι → DensityMat dim)
    (hTM : ∀ i, SuppAt dim M false (T i)) (hTx1 : ∀ i, SuppAt dim x1 false (T i))
    (hTx2 : ∀ i, SuppAt dim x2 false (T i))
    (hK : ∀ i, ∀ w ∈ [M, x1, x2], CommutesAt (K i) w)
    (hPp : ∀ w ∈ [M, x1, x2], CommutesAt (paulis dim [⟨p, .x⟩]) w)
    (hPq : ∀ w ∈ [M, x1, x2], CommutesAt (paulis dim [⟨q, .x⟩]) w) :
    c_eval (xBlock M p q x1 x2 Fu Fv) (∑ i, conjBy (K i) (T i)) =
      ∑ r : (ι × Bool) × Bool, conjBy (ifD r.2 Dv * (ifD r.1.2 Du *
        (projHalf (paulis dim [⟨q, .x⟩]) r.2 * (projHalf (paulis dim [⟨p, .x⟩]) r.1.2 * K r.1.1))))
        (flip x2 r.2 (flip x1 r.1.2 (T r.1.1))) := by
  have flipS : ∀ {r w : Nat} (b b' : Bool) {σ : DensityMat dim}, r ≠ w → SuppAt dim w b' σ →
      SuppAt dim w b' (flip r b σ) := fun b b' _ h hs ↦ flip_supp_other h b b' hs
  simp only [xBlock, c_eval_useq_rw]
  rw [meas_step M x1 [⟨p, .x⟩] hM (by simp) (by simp) (by simpa using Ne.symm hpM)
    (by simpa using Ne.symm hpx1) hx1M K T hTM (fun i ↦ (hK i M (by simp)).proj false)
    (fun i ↦ hK i x1 (by simp)) (hPp x1 (by simp))]
  rw [meas_step M x2 [⟨q, .x⟩] hM (by simp) (by simp) (by simpa using Ne.symm hqM)
    (by simpa using Ne.symm hqx2) hx2M
    (fun r : ι × Bool ↦ projHalf (paulis dim [⟨p, .x⟩]) r.2 * K r.1)
    (fun r ↦ flip x1 r.2 (T r.1)) (fun r ↦ flipS _ _ hx1M (hTM r.1))
    (fun r ↦ ((cProj (hPp M (by simp)) r.2).mul (hK r.1 M (by simp))).proj false)
    (fun r ↦ (cProj (hPp x2 (by simp)) r.2).mul (hK r.1 x2 (by simp))) (hPq x2 (by simp))]
  have hK2 : ∀ w ∈ [M, x1, x2], ∀ r : (ι × Bool) × Bool,
      CommutesAt (projHalf (paulis dim [⟨q, .x⟩]) r.2 *
        (projHalf (paulis dim [⟨p, .x⟩]) r.1.2 * K r.1.1)) w :=
    fun w hw r ↦ (cProj (hPq w hw) r.2).mul ((cProj (hPp w hw) r.1.2).mul (hK r.1.1 w hw))
  rw [frame1 x1 Fu Du hFu _ (hK2 x1 (by simp)) _ (fun r ↦ r.1.2)
    (fun r ↦ flipS _ _ hx12.symm (flip_supp_self hx1 r.1.2 (hTx1 r.1.1)))]
  rw [frame1 x2 Fv Dv hFv _ (fun r ↦ (cIfD (hDu x2 (by simp)) _).mul (hK2 x2 (by simp) r)) _
    (fun r ↦ r.2) (fun r ↦ flip_supp_self hx2 r.2 (flipS _ _ hx12 (hTx2 r.1.1)))]

theorem suppAt_finsum {k : Nat} {b : Bool} {κ : Type*} [Fintype κ] (f : κ → DensityMat dim)
    (h : ∀ j, SuppAt dim k b (f j)) : SuppAt dim k b (∑ j, f j) := by
  unfold SuppAt at h ⊢
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ h j

theorem fresh_xconj {m : Nat} (hm : m < dim) {Q : BaseCom dim} (h : ComFresh m Q)
    (σ : DensityMat dim) :
    c_eval Q (conjBy (pad_u dim m σx) σ) = conjBy (pad_u dim m σx) (c_eval Q σ) := by
  have := resourceLocal_c_eval_of_fresh σx hm Q h σ
  simp only [conjBy, pad_u_conjTranspose, σx_conjTranspose] at this ⊢
  exact this.symm

/-- One routing pair's two guarded read blocks: `when c: zBlock; when !c: xBlock`. -/
noncomputable def pairCom (M m : Nat) (p q : Fin dim) (z1 z2 x1 x2 pu pv : Nat)
    (Fu Fv : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.meas m (zBlock M p q z1 z2 pu pv Fu Fv) Com.cskip)
    (condNotCom m (xBlock M p q x1 x2 Fu Fv))

/-- The branch operator a routing pair contributes, by its choice `c` and outcomes `s1 s2`. -/
noncomputable def pairK (p q : Fin dim) (Du Dv : Square dim) (c s1 s2 su sv : Bool)
    (K : Square dim) : Square dim :=
  if c then ifD su Dv * (ifD s1 Dv * (ifD sv Du * (ifD s2 Du * (projHalf (paulis dim [⟨q, .z⟩]) s2 *
    (projHalf (paulis dim [⟨p, .z⟩]) s1 * K)))))
  else ifD s2 Dv * (ifD s1 Du * (projHalf (paulis dim [⟨q, .x⟩]) s2 *
    (projHalf (paulis dim [⟨p, .x⟩]) s1 * K)))

/-- The records a routing pair writes: `z1 z2` when chosen, `x1 x2` otherwise. -/
noncomputable def pairT (z1 z2 x1 x2 : Nat) (c s1 s2 : Bool) (T : DensityMat dim) : DensityMat dim :=
  if c then flip z2 s2 (flip z1 s1 T) else flip x2 s2 (flip x1 s1 T)

set_option maxHeartbeats 1000000 in
/-- **A routing pair's guarded read blocks on a branch sum**: on each branch, the choice record
`m` selects the `Z` block (records `z1 z2`) or the `X` block (records `x1 x2`); every branch
splits by the two outcomes, and the pair's projectors and frames join the branch operator. -/
theorem pair_step (M m : Nat) (p q : Fin dim) (z1 z2 x1 x2 pu pv : Nat) (Fu Fv : BaseCom dim)
    (Du Dv : Square dim) (hFu : ∀ σ, c_eval Fu σ = conjBy Du σ)
    (hFv : ∀ σ, c_eval Fv σ = conjBy Dv σ) (hM : M < dim) (hm : m < dim)
    (hz1 : z1 < dim) (hz2 : z2 < dim) (hx1 : x1 < dim) (hx2 : x2 < dim)
    (hpM : (p : Nat) ≠ M) (hqM : (q : Nat) ≠ M) (hpz1 : (p : Nat) ≠ z1) (hqz2 : (q : Nat) ≠ z2)
    (hpx1 : (p : Nat) ≠ x1) (hqx2 : (q : Nat) ≠ x2)
    (hz1M : z1 ≠ M) (hz2M : z2 ≠ M) (hz12 : z1 ≠ z2) (hx1M : x1 ≠ M) (hx2M : x2 ≠ M)
    (hx12 : x1 ≠ x2) (hz1m : z1 ≠ m) (hz2m : z2 ≠ m)
    (hpu1 : pu ≠ z1) (hpu2 : pu ≠ z2) (hpv1 : pv ≠ z1) (hpv2 : pv ≠ z2)
    (hDu : ∀ w ∈ [z1, z2, x1, x2, pu, pv, m], CommutesAt Du w)
    (hDv : ∀ w ∈ [z1, z2, x1, x2, pu, pv, m], CommutesAt Dv w)
    (hfresh : ComFresh m (xBlock M p q x1 x2 Fu Fv))
    {ι : Type*} [Fintype ι] (K : ι → Square dim) (T : ι → DensityMat dim)
    (sel selU selV : ι → Bool)
    (hTM : ∀ i, SuppAt dim M false (T i)) (hTz1 : ∀ i, SuppAt dim z1 false (T i))
    (hTz2 : ∀ i, SuppAt dim z2 false (T i)) (hTx1 : ∀ i, SuppAt dim x1 false (T i))
    (hTx2 : ∀ i, SuppAt dim x2 false (T i)) (hTm : ∀ i, SuppAt dim m (sel i) (T i))
    (hTu : ∀ i, SuppAt dim pu (selU i) (T i)) (hTv : ∀ i, SuppAt dim pv (selV i) (T i))
    (hK : ∀ i, ∀ w ∈ [M, z1, z2, x1, x2, pu, pv, m], CommutesAt (K i) w)
    (hPZp : ∀ w ∈ [M, z1, z2, pu, pv, m], CommutesAt (paulis dim [⟨p, .z⟩]) w)
    (hPZq : ∀ w ∈ [M, z1, z2, pu, pv, m], CommutesAt (paulis dim [⟨q, .z⟩]) w)
    (hPXp : ∀ w ∈ [M, x1, x2], CommutesAt (paulis dim [⟨p, .x⟩]) w)
    (hPXq : ∀ w ∈ [M, x1, x2], CommutesAt (paulis dim [⟨q, .x⟩]) w) :
    c_eval (pairCom M m p q z1 z2 x1 x2 pu pv Fu Fv) (∑ i, conjBy (K i) (T i)) =
      ∑ r : (ι × Bool) × Bool,
        conjBy (pairK p q Du Dv (sel r.1.1) r.1.2 r.2 (selU r.1.1) (selV r.1.1) (K r.1.1))
          (pairT z1 z2 x1 x2 (sel r.1.1) r.1.2 r.2 (T r.1.1)) := by
  have flipS : ∀ {r w : Nat} (b b' : Bool) {σ : DensityMat dim}, r ≠ w → SuppAt dim w b' σ →
      SuppAt dim w b' (flip r b σ) := fun b b' _ h hs ↦ flip_supp_other h b b' hs
  have one : ∀ i, conjBy (K i) (T i) = ∑ _u : Unit, conjBy (K i) (T i) := fun i ↦ by simp
  have sDz : ∀ w ∈ [z1, z2, pu, pv], w ∈ [z1, z2, x1, x2, pu, pv, m] := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have sKz : ∀ w ∈ [M, z1, z2, pu, pv], w ∈ [M, z1, z2, x1, x2, pu, pv, m] := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
  have sPz : ∀ w ∈ [M, z1, z2, pu, pv], w ∈ [M, z1, z2, pu, pv, m] := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
  simp only [pairCom, c_eval_useq_rw]
  rw [cond_step m _ (fun i ↦ conjBy (K i) (T i))
    (fun i ↦ if sel i then ∑ r : (Unit × Bool) × Bool,
        conjBy (pairK p q Du Dv true r.1.2 r.2 (selU i) (selV i) (K i))
          (pairT z1 z2 x1 x2 true r.1.2 r.2 (T i)) else conjBy (K i) (T i))
    sel (fun i ↦ suppAt_conjBy _ ((hK i m (by simp)).proj _) (hTm i))
    (fun i hi ↦ by
      beta_reduce
      rw [if_pos hi, one i, zblock_sum M p q z1 z2 pu pv Fu Fv Du Dv hFu hFv hM hz1 hz2 hpM hqM hpz1
        hqz2 hz1M hz2M hz12 hpu1 hpu2 hpv1 hpv2 (fun w hw ↦ hDu w (sDz w hw))
        (fun w hw ↦ hDv w (sDz w hw)) (fun _ : Unit ↦ K i) (fun _ ↦ T i)
        (fun _ ↦ selU i) (fun _ ↦ selV i) (fun _ ↦ hTM i) (fun _ ↦ hTz1 i) (fun _ ↦ hTz2 i)
        (fun _ ↦ hTu i) (fun _ ↦ hTv i) (fun _ w hw ↦ hK i w (sKz w hw))
        (fun w hw ↦ hPZp w (sPz w hw)) (fun w hw ↦ hPZq w (sPz w hw))]
      simp only [pairK, pairT, if_true])
    (fun i hi ↦ by beta_reduce; rw [if_neg (by simp [hi])])]
  -- the `X` block on the others
  have sKx : ∀ w ∈ [M, x1, x2], w ∈ [M, z1, z2, x1, x2, pu, pv, m] := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have sDx : ∀ w ∈ [x1, x2], w ∈ [z1, z2, x1, x2, pu, pv, m] := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp
  have cKm : ∀ i (s1 s2 : Bool), CommutesAt
      (pairK p q Du Dv true s1 s2 (selU i) (selV i) (K i)) m := by
    intro i s1 s2
    simp only [pairK, if_true]
    exact (cIfD (hDv m (by simp)) _).mul ((cIfD (hDv m (by simp)) _).mul
      ((cIfD (hDu m (by simp)) _).mul ((cIfD (hDu m (by simp)) _).mul
        ((cProj (hPZq m (by simp)) _).mul ((cProj (hPZp m (by simp)) _).mul (hK i m (by simp)))))))
  rw [condNot_step m hm (xBlock M p q x1 x2 Fu Fv) (fresh_xconj hm hfresh)
    (fun i ↦ if sel i then ∑ r : (Unit × Bool) × Bool,
        conjBy (pairK p q Du Dv true r.1.2 r.2 (selU i) (selV i) (K i))
          (pairT z1 z2 x1 x2 true r.1.2 r.2 (T i)) else conjBy (K i) (T i))
    (fun i ↦ if sel i then ∑ r : (Unit × Bool) × Bool,
        conjBy (pairK p q Du Dv true r.1.2 r.2 (selU i) (selV i) (K i))
          (pairT z1 z2 x1 x2 true r.1.2 r.2 (T i)) else ∑ r : (Unit × Bool) × Bool,
        conjBy (pairK p q Du Dv false r.1.2 r.2 (selU i) (selV i) (K i))
          (pairT z1 z2 x1 x2 false r.1.2 r.2 (T i)))
    sel
    (fun i ↦ by
      beta_reduce
      cases hs : sel i
      · simp only [Bool.false_eq_true, if_false]
        exact suppAt_conjBy _ ((hK i m (by simp)).proj _) (hs ▸ hTm i)
      · simp only [if_true]
        refine suppAt_finsum _ fun r ↦ suppAt_conjBy _ ((cKm i _ _).proj _) ?_
        simp only [pairT, if_true]
        exact flipS _ _ hz2m (flipS _ _ hz1m (hs ▸ hTm i)))
    (fun i hi ↦ by
      beta_reduce
      rw [if_neg (by simp [hi]), if_neg (by simp [hi]), one i,
        xblock_sum M p q x1 x2 Fu Fv Du Dv hFu hFv hM hx1 hx2 hpM hqM hpx1 hqx2 hx1M hx2M hx12
        (fun w hw ↦ hDu w (sDx w hw)) (fun w hw ↦ hDv w (sDx w hw)) (fun _ : Unit ↦ K i)
        (fun _ ↦ T i) (fun _ ↦ hTM i) (fun _ ↦ hTx1 i) (fun _ ↦ hTx2 i)
        (fun _ w hw ↦ hK i w (sKx w hw)) hPXp hPXq]
      simp only [pairK, pairT, Bool.false_eq_true, if_false])
    (fun i hi ↦ by beta_reduce; rw [if_pos hi, if_pos hi])]
  -- one sum
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : sel i <;> simp [Fintype.sum_prod_type, hs]

end blocks

end FormalRV.QParamPPM.CczTeleport
