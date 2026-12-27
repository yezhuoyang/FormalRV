import FormalRV.QParamPPM.CczTeleport.Capsule
import FormalRV.QParamPPM.CczTeleport.Auto.AutoSteps

/-!
# Runs of recorded measurements and of guarded frames, as lists

A straight-line template is a list of recorded Pauli measurements followed by record-guarded
commands.  `measAll` runs a list of measurements; on a branch sum it gives the sum over the
outcomes `Outs L` of the projectors `projsK` with the records written by `writes`
(`measAll_step`), and `valOf` reads a record back (`writes_val`).  `framesCom` runs a list of
frames, each under a list of guard records; on one branch it conjugates by `framesK`, the
product of the frames whose guards are all set (`framesCom_eval`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor)

variable {dim : Nat}

/-! ## Recorded measurements -/

/-- A recorded measurement: its Pauli product and its record wire. -/
abbrev MeasItem := PauliProduct × Nat

/-- The measurements of a list, in order, through the parity wire `M`. -/
noncomputable def measAll (M : Nat) : List MeasItem → BaseCom dim
  | [] => Com.cskip
  | x :: L => Com.useq (measurementCom dim M x.2 x.1) (measAll M L)

/-- The outcomes of a list of measurements, first measurement first. -/
def Outs : List MeasItem → Type
  | [] => Unit
  | _ :: L => Bool × Outs L

instance instFintypeOuts : (L : List MeasItem) → Fintype (Outs L)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: L => haveI := instFintypeOuts L; inferInstanceAs (Fintype (Bool × Outs L))

/-- The projectors of a branch, applied to its operator. -/
noncomputable def projsK : (L : List MeasItem) → Outs L → Square dim → Square dim
  | [], _, K => K
  | x :: L, o, K => projsK L o.2 (projHalf (paulis dim x.1) o.1 * K)

/-- The records of a branch, written. -/
noncomputable def writes : (L : List MeasItem) → Outs L → DensityMat dim → DensityMat dim
  | [], _, T => T
  | x :: L, o, T => writes L o.2 (flip x.2 o.1 T)

/-- The record wires of a list. -/
def recsOf (L : List MeasItem) : List Nat := L.map Prod.snd

/-- What a branch wrote on a wire: the outcome of the first measurement recorded there. -/
def valOf : (L : List MeasItem) → Outs L → Nat → Bool
  | [], _, _ => false
  | x :: L, o, w => if w = x.2 then o.1 else valOf L o.2 w

theorem mem_recsOf_cons (x : MeasItem) (L : List MeasItem) (w : Nat) :
    w ∈ recsOf (x :: L) ↔ w = x.2 ∨ w ∈ recsOf L := by
  simp [recsOf]

theorem within_projsK {D : List Nat} : ∀ (L : List MeasItem),
    (∀ x ∈ L, ∀ f ∈ x.1, f.qubit ∈ D) → ∀ (o : Outs L) {K : Square dim}, Within D K →
      Within D (projsK L o K)
  | [], _, _, _, hK => hK
  | x :: L, hL, o, _, hK =>
      within_projsK L (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) o.2
        ((Within.projHalf' (within_paulis _ (hL x List.mem_cons_self)) _).mul hK)

/-- **A run of recorded measurements on a branch sum**: every branch splits by the outcomes of
the whole run. -/
theorem measAll_step (M : Nat) (D : List Nat) (hM : M < dim) (hMD : M ∉ D) :
    ∀ (L : List MeasItem),
      (∀ x ∈ L, (x.1.map PFactor.qubit).Nodup ∧ (∀ f ∈ x.1, f.qubit < dim ∧ f.qubit ∈ D) ∧
        x.2 ∉ D ∧ x.2 ≠ M) →
      ∀ {ι : Type} [Fintype ι] (K : ι → Square dim) (T : ι → DensityMat dim),
        (∀ i, Within D (K i)) → (∀ i, SuppAt dim M false (T i)) →
        c_eval (measAll M L) (∑ i, conjBy (K i) (T i)) =
          ∑ p : ι × Outs L, conjBy (projsK L p.2 (K p.1)) (writes L p.2 (T p.1))
  | [], _, ι, _, K, T, _, _ => by
      simp only [measAll, c_eval_skip, projsK, writes]
      exact (Fintype.sum_equiv (Equiv.prodPUnit ι) _ _ (fun _ ↦ rfl)).symm
  | x :: L, hL, ι, _, K, T, hK, hT => by
      obtain ⟨hd, hf, hxD, hxM⟩ := hL x List.mem_cons_self
      have hq : ∀ f ∈ x.1, f.qubit ∈ D := fun f h ↦ (hf f h).2
      have hnot : ∀ w, w ∉ D → w ∉ x.1.map PFactor.qubit := by
        intro w hw hmem
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hmem
        exact hw (hq f hfm)
      simp only [measAll, c_eval_useq]
      rw [meas_step M x.2 x.1 hM hd (fun f h ↦ (hf f h).1) (hnot M hMD) (hnot x.2 hxD) hxM K T hT
        (fun i ↦ (hK i M hMD).proj false) (fun i ↦ hK i x.2 hxD) (within_paulis _ hq x.2 hxD)]
      rw [measAll_step M D hM hMD L (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
        (fun p : ι × Bool ↦ projHalf (paulis dim x.1) p.2 * K p.1)
        (fun p : ι × Bool ↦ flip x.2 p.2 (T p.1))
        (fun p ↦ (Within.projHalf' (within_paulis _ hq) _).mul (hK p.1))
        (fun p ↦ flip_supp_other hxM _ _ (hT p.1))]
      exact Fintype.sum_equiv (Equiv.prodAssoc ι Bool (Outs L)) _ _ (fun _ ↦ rfl)

theorem writes_other : ∀ (L : List MeasItem) (o : Outs L) {w : Nat}, w ∉ recsOf L →
    ∀ {b : Bool} {T : DensityMat dim}, SuppAt dim w b T → SuppAt dim w b (writes L o T)
  | [], _, _, _, _, _, h => h
  | x :: L, o, w, hw, b, T, h => by
      have h1 : x.2 ≠ w := fun e ↦ hw ((mem_recsOf_cons x L w).mpr (Or.inl e.symm))
      have h2 : w ∉ recsOf L := fun e ↦ hw ((mem_recsOf_cons x L w).mpr (Or.inr e))
      exact writes_other L o.2 h2 (flip_supp_other h1 _ _ h)

/-- **Every record holds its outcome**, when the record wires are distinct and clean before. -/
theorem writes_val : ∀ (L : List MeasItem), (recsOf L).Nodup → ∀ (o : Outs L)
    {T : DensityMat dim}, (∀ r ∈ recsOf L, r < dim ∧ SuppAt dim r false T) →
    ∀ w ∈ recsOf L, SuppAt dim w (valOf L o w) (writes L o T)
  | [], _, _, _, _, w, hw => by simp [recsOf] at hw
  | x :: L, hnd, o, T, hT, w, hw => by
      have hnd' : x.2 ∉ recsOf L ∧ (recsOf L).Nodup := by
        simpa only [recsOf, List.map_cons, List.nodup_cons] using! hnd
      have hx := hT x.2 ((mem_recsOf_cons x L _).mpr (Or.inl rfl))
      by_cases e : w = x.2
      · subst e
        simp only [valOf, ite_true]
        exact writes_other L o.2 hnd'.1 (flip_supp_self hx.1 o.1 hx.2)
      · have hwL : w ∈ recsOf L := ((mem_recsOf_cons x L w).mp hw).resolve_left e
        simp only [valOf, ite_eq_right e]
        refine writes_val L hnd'.2 o.2 (fun r hr ↦ ?_) w hwL
        have hr' := hT r ((mem_recsOf_cons x L r).mpr (Or.inr hr))
        exact ⟨hr'.1, flip_supp_other (fun (e' : x.2 = r) ↦ hnd'.1 (e' ▸ hr)) _ _ hr'.2⟩

theorem writes_conj : ∀ (L : List MeasItem) (o : Outs L) {U : Square dim},
    (∀ r ∈ recsOf L, CommutesAt U r) → ∀ T : DensityMat dim,
      conjBy U (writes L o T) = writes L o (conjBy U T)
  | [], _, _, _, _ => rfl
  | x :: L, o, U, hU, T => by
      simp only [writes]
      rw [writes_conj L o.2 (fun r hr ↦ hU r ((mem_recsOf_cons x L r).mpr (Or.inr hr))),
        flip_comm (hU x.2 ((mem_recsOf_cons x L _).mpr (Or.inl rfl)))]

/-! ## Guarded frames -/

/-- A command under a list of guard records, the first outermost. -/
noncomputable def guardCom : List Nat → BaseCom dim → BaseCom dim
  | [], F => F
  | r :: g, F => Com.meas r (guardCom g F) Com.cskip

theorem guardCom_eval (val : Nat → Bool) : ∀ (g : List Nat) (F : BaseCom dim) (S : DensityMat dim),
    (∀ r ∈ g, SuppAt dim r (val r) S) →
      c_eval (guardCom g F) S = if g.all val then c_eval F S else S
  | [], F, S, _ => by simp [guardCom]
  | r :: g, F, S, hS => by
      rw [guardCom, cond_one r _ (val r) (hS r List.mem_cons_self),
        guardCom_eval val g F S (fun r' hr' ↦ hS r' (List.mem_cons_of_mem _ hr'))]
      cases h : val r <;> simp [h]

/-- A guarded frame: its guards, its command and its operator. -/
abbrev FrameItem (dim : Nat) := List Nat × BaseCom dim × Square dim

/-- The guarded frames of a list, in order. -/
noncomputable def framesCom : List (FrameItem dim) → BaseCom dim
  | [] => Com.cskip
  | x :: L => Com.useq (guardCom x.1 x.2.1) (framesCom L)

/-- The product of the frames of a branch: each when all its guards are set, the last leftmost. -/
noncomputable def framesK (val : Nat → Bool) : List (FrameItem dim) → Square dim
  | [] => 1
  | x :: L => framesK val L * ifD (x.1.all val) x.2.2

/-- **A run of guarded frames on one branch** conjugates by the frames whose guards are set. -/
theorem framesCom_eval (val : Nat → Bool) (Rc : List Nat) : ∀ (L : List (FrameItem dim)),
    (∀ x ∈ L, (∀ σ, c_eval x.2.1 σ = conjBy x.2.2 σ) ∧ (∀ r ∈ Rc, CommutesAt x.2.2 r) ∧
      ∀ r ∈ x.1, r ∈ Rc) →
    ∀ S : DensityMat dim, (∀ r ∈ Rc, SuppAt dim r (val r) S) →
      c_eval (framesCom L) S = conjBy (framesK val L) S
  | [], _, S, _ => by simp [framesCom, framesK, conjBy]
  | x :: L, hL, S, hS => by
      obtain ⟨hF, hD, hg⟩ := hL x List.mem_cons_self
      have e : c_eval (guardCom x.1 x.2.1) S = conjBy (ifD (x.1.all val) x.2.2) S := by
        rw [guardCom_eval val x.1 x.2.1 S (fun r hr ↦ hS r (hg r hr)), hF]
        cases x.1.all val <;> simp [ifD, conjBy]
      simp only [framesCom, c_eval_useq, framesK]
      rw [e, framesCom_eval val Rc L (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) _
        (fun r hr ↦ suppAt_conjBy _ ((cIfD (hD r hr) _).proj _) (hS r hr)), conjBy_mul]

theorem within_framesK {D : List Nat} (val : Nat → Bool) : ∀ (L : List (FrameItem dim)),
    (∀ x ∈ L, Within D x.2.2) → Within D (framesK val L)
  | [], _ => Within.one
  | x :: L, hL =>
      (within_framesK val L (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))).mul
        (Within.ite (hL x List.mem_cons_self))

theorem framesK_append (val : Nat → Bool) : ∀ (L₁ L₂ : List (FrameItem dim)),
    framesK val (L₁ ++ L₂) = framesK val L₂ * framesK val L₁
  | [], L₂ => by simp [framesK]
  | x :: L₁, L₂ => by
      simp only [List.cons_append, framesK, framesK_append val L₁ L₂, Matrix.mul_assoc]

/-- The parity of the guard lists that are all set. -/
def parityOf (val : Nat → Bool) : List (List Nat) → Bool
  | [] => false
  | g :: gs => xor (parityOf val gs) (g.all val)

/-- **Frames of one involution merge**: the guarded copies of one frame `D` with `D² = 1` are `D`
when an odd number of the guard lists are set. -/
theorem framesK_group (val : Nat → Bool) (F : BaseCom dim) {D : Square dim} (hD : D * D = 1) :
    ∀ gs : List (List Nat),
      framesK val (gs.map (fun g ↦ ((g, F, D) : FrameItem dim))) = ifD (parityOf val gs) D
  | [] => by simp [framesK, parityOf, ifD]
  | g :: gs => by
      simp only [List.map_cons, framesK, framesK_group val F hD gs, parityOf]
      cases parityOf val gs <;> cases g.all val <;> simp [ifD, hD]

/-! ## One guarded block on one branch -/

/-- A gadget block, `C` and then its junk `J`, under the record `r`, on one branch. -/
theorem block_one (r : Nat) (B : BaseCom dim) (C : Square dim)
    (J : DensityMat dim → DensityMat dim) (WB : List Nat)
    (hB : ∀ σ, CleanOn dim WB σ → c_eval B σ = J (conjBy C σ))
    (WJ : List Nat) (hCJ : ∀ w ∈ WJ, CommutesAt C w)
    (G : DensityMat dim → DensityMat dim) (hG : LocalJ WJ G) (hrJ : r ∉ WJ)
    (hWBJ : ∀ w ∈ WB, w ∉ WJ) (K : Square dim) (hK : CommutesAt K r)
    (hKB : ∀ w ∈ WB, CommutesAt K w) (T : DensityMat dim) (b : Bool)
    (hT : SuppAt dim r b T) (hTB : CleanOn dim WB T) :
    c_eval (Com.meas r B Com.cskip) (G (conjBy K T)) =
      (if b then J ∘ G else G) (conjBy (ifD b C * K) T) := by
  rw [cond_one r B b (hG.supp hrJ _ (suppAt_conjBy _ (hK.proj _) hT))]
  cases b
  · simp only [Bool.false_eq_true, ite_false, ifD, Matrix.one_mul]
  · have hc : CleanOn dim WB (G (conjBy K T)) := fun w hw ↦
      hG.supp (hWBJ w hw) false (suppAt_conjBy _ ((hKB w hw).proj false) (hTB w hw))
    simp only [ite_true, ifD]
    rw [hB _ hc, hG.conj hCJ, conjBy_mul]
    rfl

/-! ## Resets -/

/-- Reset each site of a list into its record. -/
noncomputable def resetAll : List (Nat × Nat) → BaseCom dim
  | [] => Com.cskip
  | p :: L => Com.useq (mzIntoComC dim p.1 p.2) (resetAll L)

theorem resetAll_fresh {w : Nat} : ∀ L : List (Nat × Nat), (∀ p ∈ L, w ≠ p.1 ∧ w ≠ p.2) →
    ComFresh w (resetAll L : BaseCom dim)
  | [], _ => trivial
  | p :: L, h =>
      ⟨mzInto_fresh (h p List.mem_cons_self).1 (h p List.mem_cons_self).2,
        resetAll_fresh L (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))⟩

/-- **Every site is clean after the resets**, when sites and records are distinct and the records
are clean before. -/
theorem resetAll_lands : ∀ L : List (Nat × Nat), (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup →
    (∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2) → (∀ p ∈ L, p.1 < dim ∧ p.2 < dim) →
    ∀ σ : DensityMat dim, (∀ p ∈ L, SuppAt dim p.2 false σ) →
      ∀ p ∈ L, SuppAt dim p.1 false (c_eval (resetAll L) σ)
  | [], _, _, _, _, _, _, p, hp => by simp at hp
  | p :: L, hs, hr, hne, hlt, σ, hσ, q, hq => by
      have hs' : p.1 ∉ L.map Prod.fst ∧ (L.map Prod.fst).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using! hs
      have hr' : p.2 ∉ L.map Prod.snd ∧ (L.map Prod.snd).Nodup := by
        simpa only [List.map_cons, List.nodup_cons] using! hr
      have hp := List.mem_cons_self (a := p) (l := L)
      simp only [resetAll, c_eval_useq]
      rcases List.mem_cons.mp hq with rfl | hqL
      · refine suppAt_c_eval_of_fresh (hlt q hp).1 _ (resetAll_fresh L (fun q' hq' ↦ ⟨?_, ?_⟩))
          (mzInto_lands_clean dim q.1 q.2 (hlt q hp).1 (hlt q hp).2 (hne q hp q hp) σ (hσ q hp))
        · exact fun e ↦ hs'.1 (List.mem_map.mpr ⟨q', hq', e.symm⟩)
        · exact hne q hp q' (List.mem_cons_of_mem _ hq')
      · refine resetAll_lands L hs'.2 hr'.2
          (fun a ha b hb ↦ hne a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
          (fun a ha ↦ hlt a (List.mem_cons_of_mem _ ha)) _ (fun a ha ↦ ?_) q hqL
        refine suppAt_c_eval_of_fresh (hlt a (List.mem_cons_of_mem _ ha)).2 _
          (mzInto_fresh ?_ ?_) (hσ a (List.mem_cons_of_mem _ ha))
        · exact fun e ↦ hne p hp a (List.mem_cons_of_mem _ ha) e.symm
        · exact fun e ↦ hr'.1 (List.mem_map.mpr ⟨a, ha, e⟩)

theorem resetAll_conj {U : Square dim} : ∀ L : List (Nat × Nat),
    (∀ p ∈ L, CommutesAt U p.1 ∧ CommutesAt U p.2) → ∀ ρ : DensityMat dim,
      conjBy U (c_eval (resetAll L) ρ) = c_eval (resetAll L) (conjBy U ρ)
  | [], _, ρ => by simp [resetAll]
  | p :: L, h, ρ => by
      have hp := h p List.mem_cons_self
      have h1 := resourceLocal_c_eval U (mzIntoComC dim p.1 p.2) (mzInto_commutes hp.1 hp.2) ρ
      simp only [resetAll, c_eval_useq]
      rw [resetAll_conj L (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))]
      congr 1

end FormalRV.QParamPPM.CczTeleport
