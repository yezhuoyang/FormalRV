/-
  FormalRV.PPM.Proofs.RotCompose
  ──────────────────────────────
  **COMPOSING ROTATION GADGETS — the step from one gate to a circuit.**

  `QuarterRotAssembly.quarterRotZCom_is_S_dirty` and `XAxisCom.quarterRotXCom_is_sqrtX_dirty` each
  say what ONE emitted rotation does, with NO cleanliness assumed on the resource ancilla.  That
  last part is what makes them composable: rotation `k+1` inherits an ancilla that rotation `k`
  left dephased, and does not care.

  This file turns "one rotation" into "a sequence of rotations".  The shape is:

      forgetRest (all records) (c_eval (G₁ ; G₂ ; …) ρ)  =  forgetRest (all records) (U…U₁ ρ U₁†…U†)

  ## ★★★ WHY IT IS NOT JUST `rw`

  Each gadget's theorem forgets ITS OWN records, adjacent to itself.  In the composite every forget
  sits at the END.  Moving gadget `k`'s forgets inward past gadgets `k+1 …` is legal exactly because
  those gadgets never touch wire `k`'s records — which is `AvoidsWire`, walked structurally.

  ⚠ THE ONE FACT THAT IS NOT BOOKKEEPING: the parity ancilla `M` is SHARED, and rotation `k+1`
  requires it clean.  §3 proves a rotation gives it back clean.  Everything else here is transport.
-/
import FormalRV.PPM.Proofs.XAxisCom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.RotCompose

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Proofs.MeasPChannel
open FormalRV.PPM.Proofs.MeasBridge
open FormalRV.PPM.Proofs.QuarterRotGadget
open FormalRV.PPM.Proofs.QuarterRotAssembly
open FormalRV.PPM.Proofs.XAxisCom
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt resetChain forgetRest)
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 ★★★★★ **THE `forgetRest` LIST CALCULUS**

★ Three transport rules, each by induction on the wire list.  They replace the per-wire
`resetAt_comm_*` chains that would otherwise be written out by hand at every composition site. -/

/-- A reset chain avoids any wire not in its list. -/
theorem avoidsWire_resetChain (dim w : Nat) :
    ∀ (L : List Nat), w ∉ L → AvoidsWire dim w (resetChain dim L)
  | [], _ => trivial
  | v :: t, h => by
      have hv : v ≠ w := fun e => h (by simp [e])
      have ht : w ∉ t := fun e => h (List.mem_cons_of_mem _ e)
      exact ⟨avoidsWire_resetAt dim v w (Ne.symm hv), avoidsWire_resetChain dim w t ht⟩

/-- ★★★★★ **FORGETTING A SET OF WIRES SLIDES PAST A PROGRAM THAT USES NONE OF THEM.** -/
theorem forgetRest_comm_avoids (dim : Nat) (C : BaseCom dim) :
    ∀ (L : List Nat), (∀ w ∈ L, AvoidsWire dim w C) → ∀ ρ : DensityMat dim,
      forgetRest dim L (c_eval C ρ) = c_eval C (forgetRest dim L ρ)
  | [], _, _ => rfl
  | v :: t, h, ρ => by
      show forgetRest dim t (c_eval (resetAt dim v) (c_eval C ρ)) = _
      rw [resetAt_comm_avoids dim v C (h v (by simp)) ρ,
          forgetRest_comm_avoids dim C t (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      rfl

/-- ★★★★★ **AND PAST A CONJUGATION THAT COMMUTES WITH ALL OF THEM.** -/
theorem forgetRest_comm_conj (dim : Nat) (U : Square dim) :
    ∀ (L : List Nat),
      (∀ w ∈ L, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim w M * U = U * pad_u dim w M) →
      ∀ ρ : DensityMat dim,
        forgetRest dim L (U * ρ * Uᴴ) = U * forgetRest dim L ρ * Uᴴ
  | [], _, _ => rfl
  | v :: t, h, ρ => by
      show forgetRest dim t (c_eval (resetAt dim v) (U * ρ * Uᴴ)) = _
      rw [resetAt_comm_conj dim v U (h v (by simp)) ρ,
          forgetRest_comm_conj dim U t (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      rfl

/-- ★★★★ **TWO DISJOINT FORGET SETS COMMUTE.**  Both are reset chains, and a chain avoids every
wire outside its own list. -/
theorem forgetRest_swap (dim : Nat) (L1 L2 : List Nat)
    (hd : ∀ w ∈ L1, w ∉ L2) (ρ : DensityMat dim) :
    forgetRest dim L1 (forgetRest dim L2 ρ) = forgetRest dim L2 (forgetRest dim L1 ρ) :=
  forgetRest_comm_avoids dim (resetChain dim L2) L1
    (fun w hw => avoidsWire_resetChain dim w L2 (hd w hw)) ρ

/-- Forgetting a concatenation is forgetting each part in order. -/
theorem forgetRest_append (dim : Nat) :
    ∀ (L1 L2 : List Nat) (ρ : DensityMat dim),
      forgetRest dim (L1 ++ L2) ρ = forgetRest dim L2 (forgetRest dim L1 ρ)
  | [], _, _ => rfl
  | v :: t, L2, ρ => by
      show forgetRest dim (t ++ L2) (c_eval (resetAt dim v) ρ) = _
      rw [forgetRest_append dim t L2]
      rfl

/-! ## §2 ★★★★★ **CLEANLINESS SURVIVES ANY PROGRAM THAT AVOIDS THE WIRE**

★ The mirror of `resetAt_comm_avoids`, and the reason the RECORD wires of rotation `k+1` are still
clean when rotation `k` hands over.  ⚠ It does NOT cover the parity ancilla `M`, which every
rotation does touch — that is §3. -/

theorem cleanAt_avoids (dim w : Nat) :
    ∀ (C : BaseCom dim), AvoidsWire dim w C → ∀ ρ : DensityMat dim,
      CleanAt dim w ρ → CleanAt dim w (c_eval C ρ) := by
  intro C
  induction C with
  | cskip => intro _ ρ h; exact h
  | useq c1 c2 ih1 ih2 => intro hav ρ h; exact ih2 hav.2 _ (ih1 hav.1 ρ h)
  | embedU u =>
      intro hav ρ h
      exact cleanAt_conj dim w (uc_eval u) (hav _) ρ h
  | meas n c1 c2 ih1 ih2 =>
      intro hav ρ h
      refine cleanAt_meas dim w n c1 c2 ?_ (ih1 hav.2.1) (ih2 hav.2.2) ρ h
      intro b
      show _ * pad_u dim n (BaseUCom.bool_to_matrix b) = _
      exact pad_u_disjoint_comm' dim w n _ _ (Ne.symm hav.1)

/-- Every wire of a list stays clean through a program that avoids all of them. -/
theorem cleanAt_list_avoids (dim : Nat) (C : BaseCom dim) (L : List Nat)
    (hav : ∀ w ∈ L, AvoidsWire dim w C) (ρ : DensityMat dim)
    (h : ∀ w ∈ L, CleanAt dim w ρ) :
    ∀ w ∈ L, CleanAt dim w (c_eval C ρ) :=
  fun w hw => cleanAt_avoids dim w C (hav w hw) ρ (h w hw)

#print axioms avoidsWire_resetChain
#print axioms forgetRest_comm_avoids
#print axioms forgetRest_comm_conj
#print axioms forgetRest_swap
#print axioms forgetRest_append
#print axioms cleanAt_avoids


/-! ## §3 ★★★★★★ **A ROTATION GIVES THE PARITY ANCILLA BACK CLEAN**

★★★ THIS IS THE ONE FACT IN THIS FILE THAT IS NOT BOOKKEEPING.  Every rotation SHARES the parity
ancilla `M`, and every rotation's theorem REQUIRES it clean on entry.  Without this, rotations
compose only if the compiler hands each one a fresh `M` — which it does not.

★ The proof does not re-derive anything: `measP_pair_channel` already turns the two joint
measurements into `axisMeasWrite`s, a form in which `M` does not appear at all, and
`axisMeasWrite_preserves_cleanAt` reads the answer off. -/

theorem cleanAt_quarterRotZCom (dim Q A M Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hRr : Rr < dim)
    (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) (hMRr : M ≠ Rr)
    (hR0Q : R0 ≠ Q) (hR0A : R0 ≠ A) (hR0M : R0 ≠ M)
    (hR1A : R1 ≠ A) (hR1M : R1 ≠ M)
    (T : BaseCom dim) (hTav : AvoidsWire dim M T)
    (ρ : DensityMat dim) (hρM : CleanAt dim M ρ) :
    CleanAt dim M (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T) ρ) := by
  have h1 : CleanAt dim M (c_eval (resetCom dim A Rr) ρ) :=
    cleanAt_resetCom dim A Rr M hM hA hRr (Ne.symm hAM) hMRr ρ hρM
  have h2 : CleanAt dim M (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ)) :=
    cleanAt_prepCom dim A M hM hA (Ne.symm hAM) _ h1
  have hXop : BaseUCom.proj M dim false * (padX dim A hA).op
      = (padX dim A hA).op * BaseUCom.proj M dim false :=
    MeasBridge.projA_comm_pad dim M A hM hA (Ne.symm hAM) σx
  have h3 : CleanAt dim M
      (c_eval (Com.useq (measP2Com dim Q A M R0) (measP1Com dim A M R1))
        (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))) := by
    rw [measP_pair_channel dim Q A M R0 R1 hQ hA hM hR0 hR1 hQA hQM hAM
          hR0Q hR0A hR0M hR1A hR1M _ h2]
    refine axisMeasWrite_preserves_cleanAt dim R1 M _ _ hXop
      (MeasBridge.projA_comm_pad dim M R1 hM hR1 (Ne.symm hR1M) σx) ?_
    exact axisMeasWrite_preserves_cleanAt dim R0 M _ _
      (padZZ_comm_projM dim Q A M hQ hA hM hQA hQM hAM)
      (MeasBridge.projA_comm_pad dim M R0 hM hR0 (Ne.symm hR0M) σx) h2
  have hcond : ∀ (R : Nat), R < dim → M ≠ R → ∀ σ : DensityMat dim, CleanAt dim M σ →
      CleanAt dim M (c_eval (Com.meas R T Com.cskip) σ) := by
    intro R hR hMR σ hσ
    exact cleanAt_meas dim M R T Com.cskip
      (fun b => projW_comm_projV dim M R hM hR hMR b)
      (fun τ hτ => cleanAt_avoids dim M T hTav τ hτ) (fun τ hτ => hτ) σ hσ
  show CleanAt dim M (c_eval (Com.meas R1 T Com.cskip) (c_eval (Com.meas R0 T Com.cskip)
      (c_eval (Com.useq (measP2Com dim Q A M R0) (measP1Com dim A M R1))
        (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ)))))
  exact hcond R1 hR1 (Ne.symm hR1M) _ (hcond R0 hR0 (Ne.symm hR0M) _ h3)

/-- ★ And for the `X` axis: the gadget is the `Z` one conjugated by `H_Q`, and `H_Q` leaves `M`
clean. -/
theorem cleanAt_quarterRotXCom (dim Q A M Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hRr : Rr < dim)
    (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) (hMRr : M ≠ Rr)
    (hR0Q : R0 ≠ Q) (hR0A : R0 ≠ A) (hR0M : R0 ≠ M)
    (hR1A : R1 ≠ A) (hR1M : R1 ≠ M)
    (T : BaseCom dim) (hTav : AvoidsWire dim M T)
    (ρ : DensityMat dim) (hρM : CleanAt dim M ρ) :
    CleanAt dim M (c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) ρ) := by
  have hH : ∀ σ : DensityMat dim, CleanAt dim M σ →
      CleanAt dim M (c_eval (Com.embedU (BaseUCom.H Q) : BaseCom dim) σ) := by
    intro σ hσ
    refine cleanAt_embedU dim M _ ?_ σ hσ
    rw [uc_eval_H_pad]
    exact MeasBridge.projA_comm_pad dim M Q hM hQ (Ne.symm hQM) hMatrix
  show CleanAt dim M (c_eval (Com.embedU (BaseUCom.H Q))
      (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T)
        (c_eval (Com.embedU (BaseUCom.H Q)) ρ)))
  exact hH _ (cleanAt_quarterRotZCom dim Q A M Rr R0 R1 hQ hA hM hRr hR0 hR1
    hQA hQM hAM hMRr hR0Q hR0A hR0M hR1A hR1M T hTav _ (hH ρ hρM))

#print axioms cleanAt_quarterRotZCom
#print axioms cleanAt_quarterRotXCom

end FormalRV.PPM.Proofs.RotCompose
