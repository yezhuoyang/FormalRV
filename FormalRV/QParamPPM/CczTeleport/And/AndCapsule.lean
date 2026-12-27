import FormalRV.QParamPPM.CczTeleport.And.AndBody
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxFacts

/-!
# The AND cell as a channel

The cell reads its target in `X` before it writes it.  On every input clean on its records, its
reset records, the parity wire and the fix-up blocks' wires (`and_channel`):

    c_eval andCom ρ = ∑ s, andJunk s (conjBy (ccxP a b t * pad_u t (rowm s)) ρ)

where `rowm s = |0⟩(⟨0| + (-1)^s ⟨1|)` is what the readout `X_t = (-1)^s` leaves of the target,
and `andJunk s` acts on the sites, the records and the blocks' wires only: the branches whose
record 9 is `s`, each with its weight, readout states, written records and fired blocks' junk.

On an input whose target is `|0⟩` the row is the identity, and the cell is `CCX` followed by junk
(`and_channel_clean`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.Compile.Passes.Fusion
open FormalRV.PauliRotation (projHalf)

variable {dim : Nat}

/-! ## Clearing records -/

/-- Set each record of a list to `0`: the identity on the inputs the cell admits. -/
noncomputable def cleanAll : List Nat → BaseCom dim
  | [] => Com.cskip
  | r :: L => Com.useq (Com.meas r (Com.embedU (BaseUCom.X r)) Com.cskip) (cleanAll L)

theorem cleanAll_id : ∀ (L : List Nat) {σ : DensityMat dim}, (∀ r ∈ L, SuppAt dim r false σ) →
    c_eval (cleanAll L) σ = σ
  | [], _, _ => by simp [cleanAll]
  | r :: L, σ, h => by
      simp only [cleanAll, c_eval_useq]
      rw [cleanOne (h r List.mem_cons_self),
        cleanAll_id L (fun r' hr' ↦ h r' (List.mem_cons_of_mem _ hr'))]

/-! ## The preparations -/

/-- Reset a site and prepare `|Y+>` on it, past an operator off the site and its record. -/
theorem reset_prepY (A r : Nat) (U : Square dim) (σ : DensityMat dim) (hA : A < dim)
    (hr : r < dim) (hAr : A ≠ r) (hUA : CommutesAt U A) (hUr : CommutesAt U r)
    (hσ : SuppAt dim r false σ) :
    c_eval (prepYComC dim A) (c_eval (mzIntoComC dim A r) (conjBy U σ)) =
      conjBy (pad_u dim A prepY * U) (c_eval (mzIntoComC dim A r) σ) := by
  have e : c_eval (mzIntoComC dim A r) (conjBy U σ) = conjBy U (c_eval (mzIntoComC dim A r) σ) :=
    (resourceLocal_c_eval U (mzIntoComC dim A r) (mzInto_commutes hUA hUr) σ).symm
  rw [e, prepY_channel dim A _ (suppAt_conjBy _ (hUA.proj false)
    (mzInto_lands_clean dim A r hA hr hAr σ hσ)), conjBy_mul]

section template

variable (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (M : Nat) (R : Fin 12 → Nat)
  (Fa Fb Ft Fx B5 B6 : BaseCom dim)

theorem andReset_fresh {w : Nat} (h1 : ∀ k, w ≠ (W k : Nat)) (h2 : ∀ i, w ≠ rr i) :
    ComFresh w (resetAll (andResetL W rr) : BaseCom dim) :=
  resetAll_fresh _ (by simp [andResetL, h1, h2])

/-- **The cell's resets and preparations**: on an input whose reset records are clean, the cell
is `andTailCom` on the preparation `andPrepP` of the reset input. -/
theorem and_prep_eval (hw : AndWires dim W rr M R) (ρ : DensityMat dim)
    (hρ : ∀ i, SuppAt dim (rr i) false ρ) :
    c_eval (andCom W rr M R Fa Fb Ft Fx B5 B6) ρ =
      c_eval (andTailCom W M R Fa Fb Ft Fx B5 B6)
        (conjBy (andPrepP W) (c_eval (resetAll (andResetL W rr)) ρ)) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hw.hW e)
  have nn : ∀ i j : Fin 9, i ≠ j → (W i : Nat) ≠ W j := fun i j h e ↦ hne i j h (Fin.ext e)
  have wr : ∀ (k : Fin 9) (i : Fin 6), (W k : Nat) ≠ rr i := fun k i ↦ (hw.rr_W i k).symm
  have rn : ∀ i j : Fin 6, i ≠ j → rr i ≠ rr j := fun i j h ↦ hw.hrr.ne h
  have fr : ∀ {w A r : Nat} {σ : DensityMat dim}, w < dim → w ≠ A → w ≠ r →
      SuppAt dim w false σ → SuppAt dim w false (c_eval (mzIntoComC dim A r) σ) :=
    fun hw' h1 h2 h ↦ suppAt_c_eval_of_fresh hw' _ (mzInto_fresh h1 h2) h
  set ρ1 := c_eval (mzIntoComC dim (W 3) (rr 0)) ρ with hρ1
  set ρ2 := c_eval (mzIntoComC dim (W 4) (rr 1)) ρ1 with hρ2
  set ρ3 := c_eval (mzIntoComC dim (W 5) (rr 2)) ρ2 with hρ3
  set ρ4 := c_eval (mzIntoComC dim (W 6) (rr 3)) ρ3 with hρ4
  set ρ5 := c_eval (mzIntoComC dim (W 7) (rr 4)) ρ4 with hρ5
  have h3 : SuppAt dim (W 3) false ρ3 :=
    fr (W 3).isLt (nn 3 5 (by decide)) (wr 3 2) (fr (W 3).isLt (nn 3 4 (by decide)) (wr 3 1)
      (mzInto_lands_clean dim (W 3) (rr 0) (W 3).isLt (hw.rr_lt 0) (wr 3 0) ρ (hρ 0)))
  have h4 : SuppAt dim (W 4) false ρ3 :=
    fr (W 4).isLt (nn 4 5 (by decide)) (wr 4 2)
      (mzInto_lands_clean dim (W 4) (rr 1) (W 4).isLt (hw.rr_lt 1) (wr 4 1) ρ1
        (fr (hw.rr_lt 1) (hw.rr_W 1 3) (rn 1 0 (by decide)) (hρ 1)))
  have h5 : SuppAt dim (W 5) false ρ3 :=
    mzInto_lands_clean dim (W 5) (rr 2) (W 5).isLt (hw.rr_lt 2) (wr 5 2) ρ2
      (fr (hw.rr_lt 2) (hw.rr_W 2 4) (rn 2 1 (by decide))
        (fr (hw.rr_lt 2) (hw.rr_W 2 3) (rn 2 0 (by decide)) (hρ 2)))
  have c3 : SuppAt dim (rr 3) false ρ3 :=
    fr (hw.rr_lt 3) (hw.rr_W 3 5) (rn 3 2 (by decide)) (fr (hw.rr_lt 3) (hw.rr_W 3 4)
      (rn 3 1 (by decide)) (fr (hw.rr_lt 3) (hw.rr_W 3 3) (rn 3 0 (by decide)) (hρ 3)))
  have c4 : SuppAt dim (rr 4) false ρ4 :=
    fr (hw.rr_lt 4) (hw.rr_W 4 6) (rn 4 3 (by decide)) (fr (hw.rr_lt 4) (hw.rr_W 4 5)
      (rn 4 2 (by decide)) (fr (hw.rr_lt 4) (hw.rr_W 4 4) (rn 4 1 (by decide))
        (fr (hw.rr_lt 4) (hw.rr_W 4 3) (rn 4 0 (by decide)) (hρ 4))))
  have c5 : SuppAt dim (rr 5) false ρ5 :=
    fr (hw.rr_lt 5) (hw.rr_W 5 7) (rn 5 4 (by decide)) (fr (hw.rr_lt 5) (hw.rr_W 5 6)
      (rn 5 3 (by decide)) (fr (hw.rr_lt 5) (hw.rr_W 5 5) (rn 5 2 (by decide))
        (fr (hw.rr_lt 5) (hw.rr_W 5 4) (rn 5 1 (by decide))
          (fr (hw.rr_lt 5) (hw.rr_W 5 3) (rn 5 0 (by decide)) (hρ 5)))))
  -- the operators so far act within the sites already prepared
  have W1 : Within [(W 3 : Nat), W 4, W 5] (prepP (W 3) (W 4) (W 5)) :=
    within_prepP (by simp) (by simp) (by simp) (hne 3 4 (by decide)) (hne 3 5 (by decide))
      (hne 4 5 (by decide))
  have W2 : Within [(W 6 : Nat), W 3, W 4, W 5]
      (pad_u dim (W 6) prepY * prepP (W 3) (W 4) (W 5)) :=
    (Within.pad (by simp) _).mul (fun w hw' ↦ W1 w (fun h ↦ hw' (List.mem_cons_of_mem _ h)))
  have W3 : Within [(W 7 : Nat), W 6, W 3, W 4, W 5]
      (pad_u dim (W 7) prepY * (pad_u dim (W 6) prepY * prepP (W 3) (W 4) (W 5))) :=
    (Within.pad (by simp) _).mul (fun w hw' ↦ W2 w (fun h ↦ hw' (List.mem_cons_of_mem _ h)))
  have m1 : ∀ w : Nat, w ≠ W 3 → w ≠ W 4 → w ≠ W 5 → w ∉ [(W 3 : Nat), W 4, W 5] := by
    intro w a b c; simp [a, b, c]
  have m2 : ∀ w : Nat, w ≠ W 6 → w ≠ W 3 → w ≠ W 4 → w ≠ W 5 →
      w ∉ [(W 6 : Nat), W 3, W 4, W 5] := by
    intro w a b c d; simp [a, b, c, d]
  have m3 : ∀ w : Nat, w ≠ W 7 → w ≠ W 6 → w ≠ W 3 → w ≠ W 4 → w ≠ W 5 →
      w ∉ [(W 7 : Nat), W 6, W 3, W 4, W 5] := by
    intro w a b c d e; simp [a, b, c, d, e]
  unfold andCom
  simp only [c_eval_useq, resetCom, andResetL, resetAll, c_eval_skip]
  rw [prepCom_eval ρ3 h3 h4 h5,
    reset_prepY (W 6) (rr 3) _ ρ3 (W 6).isLt (hw.rr_lt 3) (wr 6 3)
      (W1 _ (m1 _ (nn 6 3 (by decide)) (nn 6 4 (by decide)) (nn 6 5 (by decide))))
      (W1 _ (m1 _ (hw.rr_W 3 3) (hw.rr_W 3 4) (hw.rr_W 3 5))) c3,
    reset_prepY (W 7) (rr 4) _ ρ4 (W 7).isLt (hw.rr_lt 4) (wr 7 4)
      (W2 _ (m2 _ (nn 7 6 (by decide)) (nn 7 3 (by decide)) (nn 7 4 (by decide))
        (nn 7 5 (by decide))))
      (W2 _ (m2 _ (hw.rr_W 4 6) (hw.rr_W 4 3) (hw.rr_W 4 4) (hw.rr_W 4 5))) c4,
    reset_prepY (W 8) (rr 5) _ ρ5 (W 8).isLt (hw.rr_lt 5) (wr 8 5)
      (W3 _ (m3 _ (nn 8 7 (by decide)) (nn 8 6 (by decide)) (nn 8 3 (by decide))
        (nn 8 4 (by decide)) (nn 8 5 (by decide))))
      (W3 _ (m3 _ (hw.rr_W 5 7) (hw.rr_W 5 6) (hw.rr_W 5 3) (hw.rr_W 5 4) (hw.rr_W 5 5))) c5]
  rfl

/-! ## The junk -/

/-- The wires the cell needs clean, besides the blocks' own: the reset records, the parity wire
and the measurement records. -/
def andPool : List Nat := List.ofFn rr ++ (M :: List.ofFn R)

theorem mem_andPool_rr (i : Fin 6) : rr i ∈ andPool rr M R :=
  List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem mem_andPool_M : M ∈ andPool rr M R :=
  List.mem_append_right _ List.mem_cons_self

theorem mem_andPool_R (j : Fin 12) : R j ∈ andPool rr M R :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

/-- The scalar of a branch. -/
noncomputable def andCwo (o : Outs (andMeasL W R)) : ℂ :=
  andCw (andBits W R o 0) (andBits W R o 1) (andBits W R o 2) (andBits W R o 3) (andBits W R o 4)
    (andBits W R o 5) (andBits W R o 6) (andBits W R o 7) (andBits W R o 8) (andBits W R o 9)
    (andBits W R o 10) (andBits W R o 11)

/-- The six sites' readout states of a branch. -/
noncomputable def andAnco (o : Outs (andMeasL W R)) : Square dim :=
  andAnc W (andBits W R o 1) (andBits W R o 3) (andBits W R o 4) (andBits W R o 7)
    (andBits W R o 8) (andBits W R o 11)

/-- One branch of the junk: the reset records cleared and the sites reset, the branch's records
written, its sites' readout states and weight, and the junk of its fired blocks. -/
noncomputable def andJunkAt (J5 J6 : DensityMat dim → DensityMat dim) (o : Outs (andMeasL W R))
    (σ : DensityMat dim) : DensityMat dim :=
  andGo J5 J6 (andBits W R o 5) (andBits W R o 6)
    ((andCwo W R o * star (andCwo W R o)) • conjBy (andAnco W R o)
      (writes (andMeasL W R) o (c_eval (resetAll (andResetL W rr))
        (c_eval (cleanAll (List.ofFn rr)) σ))))

/-- **The cell's junk at the target's readout `s`**: the branches whose record 9 is `s`. -/
noncomputable def andJunk (J5 J6 : DensityMat dim → DensityMat dim) (s : Bool)
    (σ : DensityMat dim) : DensityMat dim :=
  ∑ o : Outs (andMeasL W R), if andBits W R o 9 = s then andJunkAt W rr R J5 J6 o σ else 0

/-- An operator off the six sites passes their readout states. -/
theorem andAnc_comm {U : Square dim}
    (h : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → CommutesAt U (W k)) (m1 m3 m4 m7 m8 m11 : Bool) :
    U * andAnc W m1 m3 m4 m7 m8 m11 = andAnc W m1 m3 m4 m7 m8 m11 * U := by
  have sw : ∀ (k : Fin 9), k ≠ 0 → k ≠ 1 → k ≠ 2 → ∀ (V : Matrix (Fin 2) (Fin 2) ℂ)
      (X : Square dim), U * (pad_u dim (W k) V * X) = pad_u dim (W k) V * (U * X) := by
    intro k h0 h1 h2 V X
    rw [← Matrix.mul_assoc, h k h0 h1 h2 V, Matrix.mul_assoc]
  unfold andAnc
  simp only [Matrix.mul_assoc]
  rw [sw 8 (by decide) (by decide) (by decide), sw 5 (by decide) (by decide) (by decide),
    sw 6 (by decide) (by decide) (by decide), sw 3 (by decide) (by decide) (by decide),
    sw 4 (by decide) (by decide) (by decide), h 7 (by decide) (by decide) (by decide)]

/-! ## The channel -/

/-- **The AND cell reads its target in `X`, then is `CCX`, then junk.**  On every input clean on
its reset records, the parity wire, its records and the blocks' wires, the cell is the sum over
the target's readout `s` of `CCX` on the data after the row `rowm s` on the target, followed by
`andJunk s`. -/
theorem and_channel {J5 J6 : DensityMat dim → DensityMat dim} {WB5 WB6 WJ5 WJ6 : List Nat}
    (hw : AndWires dim W rr M R) (hb : AndBlocks W rr M R B5 B6 J5 J6 WB5 WB6 WJ5 WJ6)
    (hf : AndFrames W Fa Fb Ft Fx) (ρ : DensityMat dim)
    (hρ : CleanOn dim (andPool rr M R ++ (WB5 ++ WB6)) ρ) :
    c_eval (andCom W rr M R Fa Fb Ft Fx B5 B6) ρ =
      ∑ s : Bool, andJunk W rr R J5 J6 s
        (conjBy (ccxP (W 0) (W 1) (W 2) * pad_u dim (W 2) (rowm s)) ρ) := by
  have hρr : ∀ i, SuppAt dim (rr i) false ρ := fun i ↦
    hρ _ (List.mem_append_left _ (mem_andPool_rr rr M R i))
  have hρM : SuppAt dim M false ρ := hρ _ (List.mem_append_left _ (mem_andPool_M rr M R))
  have hρR : ∀ j, SuppAt dim (R j) false ρ := fun j ↦
    hρ _ (List.mem_append_left _ (mem_andPool_R rr M R j))
  have hρB : CleanOn dim (WB5 ++ WB6) ρ := fun w h ↦ hρ w (List.mem_append_right _ h)
  rw [and_prep_eval W rr M R Fa Fb Ft Fx B5 B6 hw ρ hρr]
  have fr : ∀ w, w < dim → (∀ k, w ≠ (W k : Nat)) → (∀ i, w ≠ rr i) → SuppAt dim w false ρ →
      SuppAt dim w false (c_eval (resetAll (andResetL W rr)) ρ) := fun w hlt h1 h2 h ↦
    suppAt_c_eval_of_fresh hlt _ (andReset_fresh W rr h1 h2) h
  rw [and_tail W rr M R Fa Fb Ft Fx B5 B6 hw hb hf _
    (fr M hw.M_lt hw.M_W (fun i ↦ (hw.rr_M i).symm) hρM)
    (fun j ↦ fr (R j) (hw.R_lt j) (hw.R_W j) (fun i ↦ (hw.rr_R i j).symm) (hρR j))
    (fun w h ↦ fr w (hb.WB_lt w h) (hb.WB_W w h) (hb.WB_rr w h) (hρB w h))]
  simp only [andJunk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  unfold andJunkAt
  refine congrArg (andGo J5 J6 (andBits W R o 5) (andBits W R o 6)) ?_
  rw [andKo, andK_eq W hw.hW, conjBy_smul]
  refine congrArg (fun σ : DensityMat dim ↦ (andCwo W R o * star (andCwo W R o)) • σ) ?_
  -- the operator on the data
  set U := ccxP (W 0) (W 1) (W 2) * pad_u dim (W 2) (rowm (andBits W R o 9)) with hU
  have W3 : Within [(W 0 : Nat), W 1, W 2] U :=
    (ccxP_within (W 0) (W 1) (W 2)).mul (Within.pad (by simp) _)
  have WD : Within (andD W) U := fun w hw' ↦ W3 w (fun h ↦ hw' (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h] <;> exact mem_andD W _))
  have site : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → CommutesAt U (W k) := fun k h0 h1 h2 ↦
    W3 _ (by simp [Fin.val_inj, hw.hW.eq_iff, h0, h1, h2])
  have siteC : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 →
      CommutesAt (ccxP (W 0) (W 1) (W 2)) (W k) := fun k h0 h1 h2 ↦
    ccxP_within (W 0) (W 1) (W 2) _ (by simp [Fin.val_inj, hw.hW.eq_iff, h0, h1, h2])
  have comm : ccxP (W 0) (W 1) (W 2) * (andAnc W (andBits W R o 1) (andBits W R o 3)
        (andBits W R o 4) (andBits W R o 7) (andBits W R o 8) (andBits W R o 11) *
        pad_u dim (W 2) (rowm (andBits W R o 9))) = andAnco W R o * U := by
    rw [← Matrix.mul_assoc, andAnc_comm W siteC, Matrix.mul_assoc]
    rfl
  rw [comm, conjBy_mul, writes_conj _ o (fun r hr ↦ by
      obtain ⟨j, rfl⟩ := exists_of_mem_recs W R hr
      exact WD _ (not_mem_andD W (hw.R_W j))),
    resetAll_conj _ (fun p hp ↦ by
      simp only [andResetL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨site _ (by decide) (by decide) (by decide),
          WD _ (not_mem_andD W (hw.rr_W _))⟩),
    cleanAll_id (List.ofFn rr) (fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact suppAt_conjBy _ ((WD _ (not_mem_andD W (hw.rr_W i))).proj false) (hρr i))]

/-! ## A clean target -/

/-- **The row is the identity on a wire that is `|0⟩`.** -/
theorem row_clean (t : Nat) (s : Bool) {ρ : DensityMat dim} (h : SuppAt dim t false ρ) :
    conjBy (pad_u dim t (rowm s)) ρ = ρ := by
  have e : pad_u dim t (rowm s) * BaseUCom.proj t dim false = BaseUCom.proj t dim false := by
    rw [proj_false_eq_pad, pad_u_mul_pad_u]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rowm, proj0, Matrix.mul_apply, Fin.sum_univ_two]
  have e' : BaseUCom.proj t dim false * (pad_u dim t (rowm s))ᴴ = BaseUCom.proj t dim false := by
    have := congrArg Matrix.conjTranspose e
    rwa [Matrix.conjTranspose_mul, BaseUCom.proj_conjTranspose] at this
  calc conjBy (pad_u dim t (rowm s)) ρ
      = pad_u dim t (rowm s) * (BaseUCom.proj t dim false * ρ * BaseUCom.proj t dim false) *
          (pad_u dim t (rowm s))ᴴ := by rw [suppAt_keep h]; rfl
    _ = (pad_u dim t (rowm s) * BaseUCom.proj t dim false) * ρ *
          (BaseUCom.proj t dim false * (pad_u dim t (rowm s))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = ρ := by rw [e, e', suppAt_keep h]

/-- The cell's junk on a clean target: both readouts of the target. -/
noncomputable def andJunkA (J5 J6 : DensityMat dim → DensityMat dim) (σ : DensityMat dim) :
    DensityMat dim :=
  ∑ s : Bool, andJunk W rr R J5 J6 s σ

/-- **The AND cell on a clean target is `CCX` followed by junk.**  On every input clean on the
cell's reset records, the parity wire, its records and the blocks' wires, and whose target `W 2`
is `|0⟩`, the cell is `CCX(W 0, W 1 → W 2)` on the data followed by `andJunkA`. -/
theorem and_channel_clean {J5 J6 : DensityMat dim → DensityMat dim} {WB5 WB6 WJ5 WJ6 : List Nat}
    (hw : AndWires dim W rr M R) (hb : AndBlocks W rr M R B5 B6 J5 J6 WB5 WB6 WJ5 WJ6)
    (hf : AndFrames W Fa Fb Ft Fx) (ρ : DensityMat dim)
    (hρ : CleanOn dim (andPool rr M R ++ (WB5 ++ WB6)) ρ) (hρt : SuppAt dim (W 2) false ρ) :
    c_eval (andCom W rr M R Fa Fb Ft Fx B5 B6) ρ =
      andJunkA W rr R J5 J6 (conjBy (ccxP (W 0) (W 1) (W 2)) ρ) := by
  rw [and_channel W rr M R Fa Fb Ft Fx B5 B6 hw hb hf ρ hρ]
  unfold andJunkA
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [conjBy_mul, row_clean _ s hρt]

end template

#verify_clean and_channel
#verify_clean and_channel_clean

end FormalRV.QParamPPM.CczTeleport
