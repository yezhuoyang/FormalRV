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


/-! ## §4 ★★★★★★ **THE COMPOSITION STEP**

★★★ This is the whole point of the file, and it is deliberately ABSTRACT: it knows nothing about
rotations, axes, ancillas or magic states.  It says only:

> if `G₁` implements `u₁` after forgetting the WHOLE junk set, and `G₂` implements `u₂` after
> forgetting ITS OWN records, then `G₁ ; G₂` implements `u₂·u₁` after forgetting the whole set.

★ The asymmetry is the content.  `G₂`'s theorem is stated at its own record set `S` — that is the
only form a gadget lemma can have, since a gadget cannot mention records that do not exist yet.
`G₁`'s is stated at the FULL set, because that is what the induction carries.  Reconciling the two
is three moves: split `Junk` as `S ++ Rest`, slide `u₂` out through both halves, rejoin.

⚠ `Junk.Perm (S ++ Rest)` — a PERMUTATION, not equality.  The record wires do not come out of the
compiler in the order any single gadget wants them, and forcing an order here would make every
call site permute by hand instead. -/

/-- ★★★★ **FORGETTING IS INVARIANT UNDER REORDERING THE WIRE LIST.**  Resets on distinct wires
commute; on equal wires the two lists are the same list. -/
theorem forgetRest_perm (dim : Nat) {L1 L2 : List Nat} (h : L1.Perm L2) :
    ∀ ρ : DensityMat dim, forgetRest dim L1 ρ = forgetRest dim L2 ρ := by
  induction h with
  | nil => intro ρ; rfl
  | cons a _ ih =>
      intro ρ
      show forgetRest dim _ (c_eval (resetAt dim a) ρ) = forgetRest dim _ (c_eval (resetAt dim a) ρ)
      exact ih _
  | swap a b l =>
      intro ρ
      show forgetRest dim l (c_eval (resetAt dim a) (c_eval (resetAt dim b) ρ))
        = forgetRest dim l (c_eval (resetAt dim b) (c_eval (resetAt dim a) ρ))
      by_cases hab : a = b
      · subst hab; rfl
      · rw [resetAt_comm_avoids dim a (resetAt dim b) (avoidsWire_resetAt dim b a hab) ρ]
  | trans _ _ ih1 ih2 => intro ρ; rw [ih1, ih2]

/-- ★★★★★★ **TWO GADGETS COMPOSE INTO THE PRODUCT OF THEIR UNITARIES.** -/
theorem compose_step (dim Q : Nat) (S Rest Junk : List Nat)
    (hJunk : Junk.Perm (S ++ Rest)) (hQ : ∀ w ∈ Junk, w ≠ Q)
    (G1 G2 : BaseCom dim) (u1 u2 : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim)
    (h2 : forgetRest dim S (c_eval G2 (c_eval G1 ρ))
            = forgetRest dim S (pad_u dim Q u2 * c_eval G1 ρ * (pad_u dim Q u2)ᴴ))
    (h1 : forgetRest dim Junk (c_eval G1 ρ)
            = forgetRest dim Junk (pad_u dim Q u1 * ρ * (pad_u dim Q u1)ᴴ)) :
    forgetRest dim Junk (c_eval (Com.useq G1 G2) ρ)
      = forgetRest dim Junk (pad_u dim Q (u2 * u1) * ρ * (pad_u dim Q (u2 * u1))ᴴ) := by
  have hcomm : ∀ (L : List Nat), (∀ w ∈ L, w ≠ Q) → ∀ (u : Matrix (Fin 2) (Fin 2) ℂ),
      ∀ w ∈ L, ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
        pad_u dim w M' * pad_u dim Q u = pad_u dim Q u * pad_u dim w M' :=
    fun L hL u w hw M' => pad_u_disjoint_comm' dim w Q M' u (hL w hw)
  have hSQ : ∀ w ∈ S, w ≠ Q :=
    fun w hw => hQ w (hJunk.mem_iff.mpr (List.mem_append_left _ hw))
  have hRQ : ∀ w ∈ Rest, w ≠ Q :=
    fun w hw => hQ w (hJunk.mem_iff.mpr (List.mem_append_right _ hw))
  have hL : forgetRest dim Junk (c_eval G2 (c_eval G1 ρ))
      = pad_u dim Q u2 * forgetRest dim Junk (c_eval G1 ρ) * (pad_u dim Q u2)ᴴ :=
    calc forgetRest dim Junk (c_eval G2 (c_eval G1 ρ))
        = forgetRest dim Rest (forgetRest dim S (c_eval G2 (c_eval G1 ρ))) := by
          rw [forgetRest_perm dim hJunk, forgetRest_append dim S Rest]
      _ = forgetRest dim Rest (forgetRest dim S
            (pad_u dim Q u2 * c_eval G1 ρ * (pad_u dim Q u2)ᴴ)) := by rw [h2]
      _ = forgetRest dim Rest
            (pad_u dim Q u2 * forgetRest dim S (c_eval G1 ρ) * (pad_u dim Q u2)ᴴ) := by
          rw [forgetRest_comm_conj dim (pad_u dim Q u2) S (hcomm S hSQ u2)]
      _ = pad_u dim Q u2 * forgetRest dim Rest (forgetRest dim S (c_eval G1 ρ))
            * (pad_u dim Q u2)ᴴ := by
          rw [forgetRest_comm_conj dim (pad_u dim Q u2) Rest (hcomm Rest hRQ u2)]
      _ = pad_u dim Q u2 * forgetRest dim Junk (c_eval G1 ρ) * (pad_u dim Q u2)ᴴ := by
          rw [← forgetRest_append dim S Rest, ← forgetRest_perm dim hJunk]
  show forgetRest dim Junk (c_eval G2 (c_eval G1 ρ)) = _
  rw [hL, h1, forgetRest_comm_conj dim (pad_u dim Q u1) Junk (hcomm Junk hQ u1),
      forgetRest_comm_conj dim (pad_u dim Q (u2 * u1)) Junk (hcomm Junk hQ (u2 * u1)),
      ← pad_u_mul_pad_u]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

#print axioms forgetRest_perm
#print axioms compose_step


/-! ## §5 ★★★★★★ **THE `H` GADGET — `Z ; X ; Z`, AS `10_DJ.qppm` EMITS IT**

★★★ THE SHAPE IS NOT INVENTED.  `10_DJ.qppm`'s loop body is, verbatim, three quarter rotations on
`q[i]` about `Z`, `X`, `Z`, sharing `anc[0]`; and its `nparH` row prices `meas: n·6` — six
measurements per trip, two per rotation.  `euler_ZXZ` (`S·√X·S = e^{iπ/4}·H`) is what makes that
an `H`, and `hGate_channel` cancels the phase under conjugation.

⚠ THE RECORD WIRES ARE DISTINCT PER ROTATION AND THE ANCILLAS ARE NOT.  That asymmetry is the
compiler's, not a modelling choice: `ToCirc` §5c's `toCircFresh` allocates a fresh slot per
measurement site (measured: 1118 writes, 1118 slots at `n = 3`), while `anc[0]` and the parity
ancilla are genuinely reused.  It is exactly why the rotation theorems had to tolerate a DIRTY
resource ancilla and why §3 had to prove the parity ancilla comes back clean. -/

/-- The six-wire geometry one rotation needs, packaged. -/
structure RotWires (dim Q A M Rr R0 R1 : Nat) : Prop where
  hQ : Q < dim
  hA : A < dim
  hM : M < dim
  hRr : Rr < dim
  hR0 : R0 < dim
  hR1 : R1 < dim
  hQA : Q ≠ A
  hQM : Q ≠ M
  hQRr : Q ≠ Rr
  hQR0 : Q ≠ R0
  hQR1 : Q ≠ R1
  hAM : A ≠ M
  hARr : A ≠ Rr
  hAR0 : A ≠ R0
  hAR1 : A ≠ R1
  hMRr : M ≠ Rr
  hMR0 : M ≠ R0
  hMR1 : M ≠ R1
  hR0Rr : R0 ≠ Rr
  hR1Rr : R1 ≠ Rr
  hR10 : R1 ≠ R0

/-- The `Z` rotation's contract, at its own record set, in `forgetRest` form. -/
theorem rotZ_contract (dim Q A M Rr R0 R1 : Nat) (w : RotWires dim Q A M Rr R0 R1)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ) (hρM : CleanAt dim M ρ) (hρr : CleanAt dim Rr ρ)
    (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    forgetRest dim [R0, R1, A, Rr] (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T) ρ)
      = forgetRest dim [R0, R1, A, Rr]
          (pad_u dim Q QuarterRotLift.sMatrix2 * ρ
            * (pad_u dim Q QuarterRotLift.sMatrix2)ᴴ) :=
  quarterRotZCom_is_S_dirty dim Q A M Rr R0 R1 w.hQ w.hA w.hM w.hRr w.hR0 w.hR1
    w.hQA w.hQM w.hQRr w.hQR0 w.hQR1 w.hAM w.hARr w.hAR0 w.hAR1
    w.hMRr w.hMR0 w.hMR1 w.hR0Rr w.hR1Rr w.hR10 T ρ hT hρh hρM hρr hρ0 hρ1

/-- The `X` rotation's contract, same shape. -/
theorem rotX_contract (dim Q A M Rr R0 R1 : Nat) (w : RotWires dim Q A M Rr R0 R1)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ) (hρM : CleanAt dim M ρ) (hρr : CleanAt dim Rr ρ)
    (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    forgetRest dim [R0, R1, A, Rr] (c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) ρ)
      = forgetRest dim [R0, R1, A, Rr]
          (pad_u dim Q sxMatrix2 * ρ * (pad_u dim Q sxMatrix2)ᴴ) :=
  quarterRotXCom_is_sqrtX_dirty dim Q A M Rr R0 R1 w.hQ w.hA w.hM w.hRr w.hR0 w.hR1
    w.hQA w.hQM w.hQRr w.hQR0 w.hQR1 w.hAM w.hARr w.hAR0 w.hAR1
    w.hMRr w.hMR0 w.hMR1 w.hR0Rr w.hR1Rr w.hR10 T ρ hT hρh hρM hρr hρ0 hρ1

/-- The `X` gadget avoids every wire it does not name — the `Z` gadget wrapped in two `H_Q`s. -/
theorem avoidsWire_quarterRotXCom (dim Q A M Rr R0 R1 w : Nat) (T : BaseCom dim)
    (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M) (hwRr : w ≠ Rr)
    (hwR0 : w ≠ R0) (hwR1 : w ≠ R1) (hwT : AvoidsWire dim w T) :
    AvoidsWire dim w (quarterRotXCom dim Q A M Rr R0 R1 T) :=
  ⟨avoidsWire_embedU_H dim Q w hwQ,
   ⟨avoidsWire_quarterRotZCom dim Q A M Rr R0 R1 w T hwQ hwA hwM hwRr hwR0 hwR1 hwT,
    avoidsWire_embedU_H dim Q w hwQ⟩⟩

/-- ★ Lifting a gadget's own-set conclusion to the full junk set: forgetting MORE wires cannot
distinguish states that forgetting FEWER already identifies. -/
theorem lift_to_junk (dim : Nat) (S Rest Junk : List Nat) (hJunk : Junk.Perm (S ++ Rest))
    (X Y : DensityMat dim) (h : forgetRest dim S X = forgetRest dim S Y) :
    forgetRest dim Junk X = forgetRest dim Junk Y := by
  rw [forgetRest_perm dim hJunk X, forgetRest_perm dim hJunk Y,
      forgetRest_append dim S Rest X, forgetRest_append dim S Rest Y, h]

#print axioms rotZ_contract
#print axioms rotX_contract
#print axioms avoidsWire_quarterRotXCom
#print axioms lift_to_junk


/-! ## §6 ★★★★★★ **THREE ROTATIONS ARE AN `H`** -/

/-- `w` is disjoint from every wire one rotation names. -/
structure AvoidsRot (dim Q A M Rr R0 R1 w : Nat) (T : BaseCom dim) : Prop where
  nQ : w ≠ Q
  nA : w ≠ A
  nM : w ≠ M
  nRr : w ≠ Rr
  nR0 : w ≠ R0
  nR1 : w ≠ R1
  nT : AvoidsWire dim w T

/-- ★ Two junk lists differing only in where the SHARED ancilla sits are permutations.  This is the
only reordering the assembly needs: each gadget's own theorem puts `A` next to its own records, and
the composite has just one `A`. -/
theorem perm_ancilla_moved (A : Nat) (l1 l2 m1 m2 : List Nat) (h : l1 ++ l2 = m1 ++ m2) :
    (l1 ++ A :: l2).Perm (m1 ++ A :: m2) := by
  refine List.perm_middle.trans ?_
  rw [h]
  exact List.perm_middle.symm

/-- The `H` gadget: `Z ; X ; Z`, sharing `A` and `M`, with a fresh record triple per rotation —
`10_DJ.qppm`'s loop body. -/
noncomputable def hGadgetCom (dim Q A M : Nat)
    (Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat) (T : BaseCom dim) : BaseCom dim :=
  Com.useq
    (Com.useq (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T)
              (quarterRotXCom dim Q A M Rr1 Ra1 Rb1 T))
    (quarterRotZCom dim Q A M Rr2 Ra2 Rb2 T)

/-- ★★★★★★ **THE `H` GADGET IMPLEMENTS `H`.**  `S·√X·S = e^{iπ/4}·H`, and the phase — a unit — is
cancelled by the conjugation. -/
theorem hGadgetCom_is_H (dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat)
    (w0 : RotWires dim Q A M Rr0 Ra0 Rb0)
    (w1 : RotWires dim Q A M Rr1 Ra1 Rb1)
    (w2 : RotWires dim Q A M Rr2 Ra2 Rb2)
    (T : BaseCom dim) (hTM : AvoidsWire dim M T)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (a10 : ∀ w ∈ [Ra1, Rb1, Rr1], AvoidsRot dim Q A M Rr0 Ra0 Rb0 w T)
    (a20 : ∀ w ∈ [Ra2, Rb2, Rr2], AvoidsRot dim Q A M Rr0 Ra0 Rb0 w T)
    (a21 : ∀ w ∈ [Ra2, Rb2, Rr2], AvoidsRot dim Q A M Rr1 Ra1 Rb1 w T)
    (ρ : DensityMat dim) (hρh : ρᴴ = ρ) (hρM : CleanAt dim M ρ)
    (hcl : ∀ w ∈ [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, Rr2], CleanAt dim w ρ) :
    forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2]
        (c_eval (hGadgetCom dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 T) ρ)
      = forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2]
          (pad_u dim Q hMatrix * ρ * (pad_u dim Q hMatrix)ᴴ) := by
  have hQJ : ∀ w ∈ [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2], w ≠ Q := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h|h|h|h|h|h|h|h|h|h <;> subst h
    exacts [Ne.symm w0.hQR0, Ne.symm w0.hQR1, Ne.symm w0.hQRr,
            Ne.symm w1.hQR0, Ne.symm w1.hQR1, Ne.symm w1.hQRr,
            Ne.symm w2.hQR0, Ne.symm w2.hQR1, Ne.symm w2.hQA, Ne.symm w2.hQRr]
  have hQJ01 : ∀ w ∈ [Ra0, Rb0, Rr0, Ra1, Rb1, A, Rr1], w ≠ Q := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h|h|h|h|h|h|h <;> subst h
    exacts [Ne.symm w0.hQR0, Ne.symm w0.hQR1, Ne.symm w0.hQRr,
            Ne.symm w1.hQR0, Ne.symm w1.hQR1, Ne.symm w1.hQA, Ne.symm w1.hQRr]
  -- ★ the three gadgets and their structural avoidance facts
  have av0 : ∀ w ∈ [Ra1, Rb1, Rr1],
      AvoidsWire dim w (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T) := by
    intro w hw
    have h := a10 w hw
    exact avoidsWire_quarterRotZCom dim Q A M Rr0 Ra0 Rb0 w T
      h.nQ h.nA h.nM h.nRr h.nR0 h.nR1 h.nT
  have av0' : ∀ w ∈ [Ra2, Rb2, Rr2],
      AvoidsWire dim w (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T) := by
    intro w hw
    have h := a20 w hw
    exact avoidsWire_quarterRotZCom dim Q A M Rr0 Ra0 Rb0 w T
      h.nQ h.nA h.nM h.nRr h.nR0 h.nR1 h.nT
  have av1' : ∀ w ∈ [Ra2, Rb2, Rr2],
      AvoidsWire dim w (quarterRotXCom dim Q A M Rr1 Ra1 Rb1 T) := by
    intro w hw
    have h := a21 w hw
    exact avoidsWire_quarterRotXCom dim Q A M Rr1 Ra1 Rb1 w T
      h.nQ h.nA h.nM h.nRr h.nR0 h.nR1 h.nT
  -- ★ state after rotation 0
  have hσ0h : (c_eval (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T) ρ)ᴴ
      = c_eval (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T) ρ := c_eval_preserves_herm _ ρ hρh
  have hσ0M : CleanAt dim M (c_eval (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T) ρ) :=
    cleanAt_quarterRotZCom dim Q A M Rr0 Ra0 Rb0 w0.hQ w0.hA w0.hM w0.hRr w0.hR0 w0.hR1
      w0.hQA w0.hQM w0.hAM w0.hMRr (Ne.symm w0.hQR0) (Ne.symm w0.hAR0) (Ne.symm w0.hMR0)
      (Ne.symm w0.hAR1) (Ne.symm w0.hMR1) T hTM ρ hρM
  -- ★ STEP 1: rotations 0 and 1 compose
  have step1 : forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, A, Rr1]
      (c_eval (Com.useq (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T)
                        (quarterRotXCom dim Q A M Rr1 Ra1 Rb1 T)) ρ)
    = forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, A, Rr1]
        (pad_u dim Q (sxMatrix2 * QuarterRotLift.sMatrix2) * ρ
          * (pad_u dim Q (sxMatrix2 * QuarterRotLift.sMatrix2))ᴴ) := by
    refine compose_step dim Q [Ra1, Rb1, A, Rr1] [Ra0, Rb0, Rr0] _
      (List.perm_append_comm) hQJ01 _ _ _ _ ρ ?_ ?_
    · exact rotX_contract dim Q A M Rr1 Ra1 Rb1 w1 T _ hT hσ0h hσ0M
        (cleanAt_avoids dim Rr1 _ (av0 Rr1 (by simp)) ρ (hcl Rr1 (by simp)))
        (cleanAt_avoids dim Ra1 _ (av0 Ra1 (by simp)) ρ (hcl Ra1 (by simp)))
        (cleanAt_avoids dim Rb1 _ (av0 Rb1 (by simp)) ρ (hcl Rb1 (by simp)))
    · refine lift_to_junk dim [Ra0, Rb0, A, Rr0] [Ra1, Rb1, Rr1] _
        (perm_ancilla_moved A [Ra0, Rb0, Rr0, Ra1, Rb1] [Rr1] [Ra0, Rb0] [Rr0, Ra1, Rb1, Rr1]
          rfl) _ _ ?_
      exact rotZ_contract dim Q A M Rr0 Ra0 Rb0 w0 T ρ hT hρh hρM
        (hcl Rr0 (by simp)) (hcl Ra0 (by simp)) (hcl Rb0 (by simp))
  -- ★ state after rotations 0 and 1
  have hσ1h : (c_eval (Com.useq (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T)
      (quarterRotXCom dim Q A M Rr1 Ra1 Rb1 T)) ρ)ᴴ = _ := c_eval_preserves_herm _ ρ hρh
  have hσ1M : CleanAt dim M (c_eval (Com.useq (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T)
      (quarterRotXCom dim Q A M Rr1 Ra1 Rb1 T)) ρ) :=
    cleanAt_quarterRotXCom dim Q A M Rr1 Ra1 Rb1 w1.hQ w1.hA w1.hM w1.hRr w1.hR0 w1.hR1
      w1.hQA w1.hQM w1.hAM w1.hMRr (Ne.symm w1.hQR0) (Ne.symm w1.hAR0) (Ne.symm w1.hMR0)
      (Ne.symm w1.hAR1) (Ne.symm w1.hMR1) T hTM _ hσ0M
  -- ★ STEP 2: rotation 2 composes on
  have step2 : forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2]
      (c_eval (hGadgetCom dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 T) ρ)
    = forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2]
        (pad_u dim Q (QuarterRotLift.sMatrix2 * (sxMatrix2 * QuarterRotLift.sMatrix2)) * ρ
          * (pad_u dim Q (QuarterRotLift.sMatrix2 * (sxMatrix2 * QuarterRotLift.sMatrix2)))ᴴ) := by
    refine compose_step dim Q [Ra2, Rb2, A, Rr2] [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1] _
      (List.perm_append_comm) hQJ _ _ _ _ ρ ?_ ?_
    · refine rotZ_contract dim Q A M Rr2 Ra2 Rb2 w2 T _ hT hσ1h hσ1M ?_ ?_ ?_
      · exact cleanAt_avoids dim Rr2 _ (av1' Rr2 (by simp)) _
          (cleanAt_avoids dim Rr2 _ (av0' Rr2 (by simp)) ρ (hcl Rr2 (by simp)))
      · exact cleanAt_avoids dim Ra2 _ (av1' Ra2 (by simp)) _
          (cleanAt_avoids dim Ra2 _ (av0' Ra2 (by simp)) ρ (hcl Ra2 (by simp)))
      · exact cleanAt_avoids dim Rb2 _ (av1' Rb2 (by simp)) _
          (cleanAt_avoids dim Rb2 _ (av0' Rb2 (by simp)) ρ (hcl Rb2 (by simp)))
    · refine lift_to_junk dim [Ra0, Rb0, Rr0, Ra1, Rb1, A, Rr1] [Ra2, Rb2, Rr2] _
        (perm_ancilla_moved A [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2] [Rr2]
          [Ra0, Rb0, Rr0, Ra1, Rb1] [Rr1, Ra2, Rb2, Rr2] rfl) _ _ step1
  -- ★ and `S·√X·S` IS `H` under conjugation
  rw [step2, ← Matrix.mul_assoc, hGate_channel dim Q w0.hQ]

#print axioms perm_ancilla_moved
#print axioms hGadgetCom_is_H


/-! ## §7 ★★★★★★ **THE COMPOSITION STEP, FOR GADGETS ON DIFFERENT WIRES**

⚠ §4's `compose_step` fixes ONE data wire `Q` and multiplies two `2×2` matrices on it.  That is the
right shape for `Z ; X ; Z` on a single qubit, and the WRONG shape for a LAYER: `nparH` applies `H`
to `n` DIFFERENT wires, so the composite is a product of `pad_u (base+i) H` over distinct `i`, not a
power on one wire.

★ §7 is the same proof with the two conjugators left abstract.  The only thing §4 ever used about
`pad_u dim Q u` was that it COMMUTES with every junk wire's operators — so that is what is
hypothesised, and `compose_step` becomes a corollary. -/

/-- ★★★★★★ **TWO GADGETS COMPOSE INTO THE PRODUCT OF THEIR UNITARIES — arbitrary conjugators.** -/
theorem compose_step_gen (dim : Nat) (S Rest Junk : List Nat)
    (hJunk : Junk.Perm (S ++ Rest)) (U1 U2 : Square dim)
    (hU1 : ∀ w ∈ Junk, ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
        pad_u dim w M' * U1 = U1 * pad_u dim w M')
    (hU2 : ∀ w ∈ Junk, ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
        pad_u dim w M' * U2 = U2 * pad_u dim w M')
    (G1 G2 : BaseCom dim) (ρ : DensityMat dim)
    (h2 : forgetRest dim S (c_eval G2 (c_eval G1 ρ))
            = forgetRest dim S (U2 * c_eval G1 ρ * U2ᴴ))
    (h1 : forgetRest dim Junk (c_eval G1 ρ) = forgetRest dim Junk (U1 * ρ * U1ᴴ)) :
    forgetRest dim Junk (c_eval (Com.useq G1 G2) ρ)
      = forgetRest dim Junk (U2 * U1 * ρ * (U2 * U1)ᴴ) := by
  have hSU2 : ∀ w ∈ S, ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w M' * U2 = U2 * pad_u dim w M' :=
    fun w hw => hU2 w (hJunk.mem_iff.mpr (List.mem_append_left _ hw))
  have hRU2 : ∀ w ∈ Rest, ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w M' * U2 = U2 * pad_u dim w M' :=
    fun w hw => hU2 w (hJunk.mem_iff.mpr (List.mem_append_right _ hw))
  have hL : forgetRest dim Junk (c_eval G2 (c_eval G1 ρ))
      = U2 * forgetRest dim Junk (c_eval G1 ρ) * U2ᴴ :=
    calc forgetRest dim Junk (c_eval G2 (c_eval G1 ρ))
        = forgetRest dim Rest (forgetRest dim S (c_eval G2 (c_eval G1 ρ))) := by
          rw [forgetRest_perm dim hJunk, forgetRest_append dim S Rest]
      _ = forgetRest dim Rest (forgetRest dim S (U2 * c_eval G1 ρ * U2ᴴ)) := by rw [h2]
      _ = forgetRest dim Rest (U2 * forgetRest dim S (c_eval G1 ρ) * U2ᴴ) := by
          rw [forgetRest_comm_conj dim U2 S hSU2]
      _ = U2 * forgetRest dim Rest (forgetRest dim S (c_eval G1 ρ)) * U2ᴴ := by
          rw [forgetRest_comm_conj dim U2 Rest hRU2]
      _ = U2 * forgetRest dim Junk (c_eval G1 ρ) * U2ᴴ := by
          rw [← forgetRest_append dim S Rest, ← forgetRest_perm dim hJunk]
  have hU21 : ∀ w ∈ Junk, ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w M' * (U2 * U1) = (U2 * U1) * pad_u dim w M' := by
    intro w hw M'
    rw [← Matrix.mul_assoc, hU2 w hw, Matrix.mul_assoc, hU1 w hw, ← Matrix.mul_assoc]
  show forgetRest dim Junk (c_eval G2 (c_eval G1 ρ)) = _
  rw [hL, h1, forgetRest_comm_conj dim U1 Junk hU1,
      forgetRest_comm_conj dim (U2 * U1) Junk hU21]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- §4's single-wire rule is the `pad_u` instance of §7. -/
theorem compose_step' (dim Q : Nat) (S Rest Junk : List Nat)
    (hJunk : Junk.Perm (S ++ Rest)) (hQ : ∀ w ∈ Junk, w ≠ Q)
    (G1 G2 : BaseCom dim) (u1 u2 : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim)
    (h2 : forgetRest dim S (c_eval G2 (c_eval G1 ρ))
            = forgetRest dim S (pad_u dim Q u2 * c_eval G1 ρ * (pad_u dim Q u2)ᴴ))
    (h1 : forgetRest dim Junk (c_eval G1 ρ)
            = forgetRest dim Junk (pad_u dim Q u1 * ρ * (pad_u dim Q u1)ᴴ)) :
    forgetRest dim Junk (c_eval (Com.useq G1 G2) ρ)
      = forgetRest dim Junk (pad_u dim Q (u2 * u1) * ρ * (pad_u dim Q (u2 * u1))ᴴ) := by
  have h := compose_step_gen dim S Rest Junk hJunk (pad_u dim Q u1) (pad_u dim Q u2)
    (fun w hw M' => pad_u_disjoint_comm' dim w Q M' u1 (hQ w hw))
    (fun w hw M' => pad_u_disjoint_comm' dim w Q M' u2 (hQ w hw))
    G1 G2 ρ h2 h1
  rwa [pad_u_mul_pad_u] at h

#print axioms compose_step_gen
#print axioms compose_step'


/-! ## §8 ★★★★★★ **A CHAIN OF CELLS — the loop layer**

★★★ `nparH`'s program is `for 0 <= i < n:` over an `H` gadget on `q[i]`.  §8 proves the general
rule: a chain of cells, each implementing its own unitary after forgetting ITS OWN records,
implements the PRODUCT after forgetting the whole junk set.

★ THE JUNK SET IS CONSTANT ACROSS THE INDUCTION.  That is the observation that makes this short.
One might expect the forget set to grow trip by trip, forcing a `forgetRest` over a list built by
recursion on `n`.  It does not: `compose_step_gen` carries `Junk` unchanged from premise to
conclusion, and only ever needs `Junk` to SPLIT as `S k ++ Rest`.  So `Junk` is the full set from
the start and the induction never touches it.

⚠ `chainCom` is a `foldl`, matching what the lowering produces for a `forRange`
(`Shor/.../CircMzFragment.toBaseCom_forRange_foldl_mem`), not a hand-rolled right-nested sequence. -/

/-- The cells run in list order, left-nested — the compiler's own `foldl` shape. -/
noncomputable def chainCom (dim : Nat) (cell : Nat → BaseCom dim) (L : List Nat) : BaseCom dim :=
  L.foldl (fun a k => Com.useq a (cell k)) Com.cskip

/-- The product of the cells' unitaries, in the order they are APPLIED (later on the left). -/
noncomputable def chainU (dim : Nat) (U : Nat → Square dim) (L : List Nat) : Square dim :=
  L.foldl (fun a k => U k * a) 1

theorem chainCom_nil (dim : Nat) (cell : Nat → BaseCom dim) :
    chainCom dim cell [] = Com.cskip := rfl

theorem chainU_nil (dim : Nat) (U : Nat → Square dim) : chainU dim U [] = 1 := rfl

theorem chainCom_snoc (dim : Nat) (cell : Nat → BaseCom dim) (L : List Nat) (k : Nat) :
    chainCom dim cell (L ++ [k]) = Com.useq (chainCom dim cell L) (cell k) := by
  simp [chainCom]

theorem chainU_snoc (dim : Nat) (U : Nat → Square dim) (L : List Nat) (k : Nat) :
    chainU dim U (L ++ [k]) = U k * chainU dim U L := by
  simp [chainU]

/-- ★★★★★★ **THE CHAIN RULE.**  Each cell need only be understood at its OWN record set; the
composite is understood at the whole junk set. -/
theorem chainU_comm (dim : Nat) (U : Nat → Square dim) (w : Nat)
    (M' : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (l : List Nat), (∀ k ∈ l, pad_u dim w M' * U k = U k * pad_u dim w M') →
      pad_u dim w M' * chainU dim U l = chainU dim U l * pad_u dim w M' := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; rw [chainU_nil, Matrix.mul_one, Matrix.one_mul]
  | append_singleton l' j ih =>
      intro h
      rw [chainU_snoc, ← Matrix.mul_assoc, h j (List.mem_append_right _ (by simp)),
          Matrix.mul_assoc, ih (fun k hk => h k (List.mem_append_left _ hk)),
          ← Matrix.mul_assoc]

/-- ★★★★★★ **THE CHAIN RULE.**  Each cell need only be understood at its OWN record set; the
composite is understood at the whole junk set.

⚠ `hU` IS RESTRICTED TO `k ∈ L`, AND THAT MATTERS.  An unrestricted `∀ k` is unusable in practice:
a real layout puts the cells' data wires and the junk band in DISJOINT ranges, so `U k` commutes
with the junk exactly while `k` indexes a real trip — at `k` past the end, `U k`'s wire can BE a
record wire.  The first version of this theorem asked for the unrestricted form and could not be
applied to `nparH` at all. -/
theorem chain_forgets (dim : Nat) (cell : Nat → BaseCom dim) (U : Nat → Square dim)
    (S : Nat → List Nat) (Junk : List Nat) (ρ : DensityMat dim)
    (hperm : ∀ k : Nat, ∃ Rest : List Nat, Junk.Perm (S k ++ Rest)) :
    ∀ (L : List Nat),
      (∀ w ∈ Junk, ∀ k ∈ L, ∀ M' : Matrix (Fin 2) (Fin 2) ℂ,
        pad_u dim w M' * U k = U k * pad_u dim w M') →
      (∀ (pre : List Nat) (k : Nat), (pre ++ [k]) <+: L →
          forgetRest dim (S k) (c_eval (cell k) (c_eval (chainCom dim cell pre) ρ))
            = forgetRest dim (S k)
                (U k * c_eval (chainCom dim cell pre) ρ * (U k)ᴴ)) →
      forgetRest dim Junk (c_eval (chainCom dim cell L) ρ)
        = forgetRest dim Junk (chainU dim U L * ρ * (chainU dim U L)ᴴ) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
      intro _ _
      rw [chainCom_nil, chainU_nil]
      simp [FormalRV.Framework.BaseCom.c_eval]
  | append_singleton L' k ih =>
      intro hU hstep
      have hprev : ∀ (pre : List Nat) (j : Nat), (pre ++ [j]) <+: L' →
          forgetRest dim (S j) (c_eval (cell j) (c_eval (chainCom dim cell pre) ρ))
            = forgetRest dim (S j)
                (U j * c_eval (chainCom dim cell pre) ρ * (U j)ᴴ) :=
        fun pre j hp => hstep pre j (hp.trans (List.prefix_append L' [k]))
      obtain ⟨Rest, hR⟩ := hperm k
      rw [chainCom_snoc, chainU_snoc]
      exact compose_step_gen dim (S k) Rest Junk hR (chainU dim U L') (U k)
        (fun w hw M' => chainU_comm dim U w M' L'
          (fun j hj => hU w hw j (List.mem_append_left _ hj) M'))
        (fun w hw M' => hU w hw k (List.mem_append_right _ (by simp)) M')
        (chainCom dim cell L') (cell k) ρ
        (hstep L' k (List.prefix_refl _))
        (ih (fun w hw j hj => hU w hw j (List.mem_append_left _ hj)) hprev)

#print axioms chainCom_snoc
#print axioms chain_forgets


/-! ## §9 ★★★★★ **THE `H` CELL'S TWO CHAIN OBLIGATIONS**

★ `chain_forgets` asks each cell for its own contract at its own record set.  Discharging that for
trip `k` needs two facts about trips `< k`: they left `M` clean, and they never touched trip `k`'s
records.  §9 proves both for the `H` gadget, by three applications of §3 and §15 respectively. -/

/-- The `H` gadget gives the shared parity ancilla back clean. -/
theorem cleanAt_hGadgetCom (dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat)
    (w0 : RotWires dim Q A M Rr0 Ra0 Rb0)
    (w1 : RotWires dim Q A M Rr1 Ra1 Rb1)
    (w2 : RotWires dim Q A M Rr2 Ra2 Rb2)
    (T : BaseCom dim) (hTM : AvoidsWire dim M T)
    (ρ : DensityMat dim) (hρM : CleanAt dim M ρ) :
    CleanAt dim M (c_eval (hGadgetCom dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 T) ρ) := by
  have z : ∀ (Rr R0 R1 : Nat), RotWires dim Q A M Rr R0 R1 → ∀ σ : DensityMat dim,
      CleanAt dim M σ → CleanAt dim M (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T) σ) :=
    fun Rr R0 R1 w σ hσ =>
      cleanAt_quarterRotZCom dim Q A M Rr R0 R1 w.hQ w.hA w.hM w.hRr w.hR0 w.hR1
        w.hQA w.hQM w.hAM w.hMRr (Ne.symm w.hQR0) (Ne.symm w.hAR0) (Ne.symm w.hMR0)
        (Ne.symm w.hAR1) (Ne.symm w.hMR1) T hTM σ hσ
  have x : ∀ (Rr R0 R1 : Nat), RotWires dim Q A M Rr R0 R1 → ∀ σ : DensityMat dim,
      CleanAt dim M σ → CleanAt dim M (c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) σ) :=
    fun Rr R0 R1 w σ hσ =>
      cleanAt_quarterRotXCom dim Q A M Rr R0 R1 w.hQ w.hA w.hM w.hRr w.hR0 w.hR1
        w.hQA w.hQM w.hAM w.hMRr (Ne.symm w.hQR0) (Ne.symm w.hAR0) (Ne.symm w.hMR0)
        (Ne.symm w.hAR1) (Ne.symm w.hMR1) T hTM σ hσ
  show CleanAt dim M (c_eval (quarterRotZCom dim Q A M Rr2 Ra2 Rb2 T)
      (c_eval (quarterRotXCom dim Q A M Rr1 Ra1 Rb1 T)
        (c_eval (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T) ρ)))
  exact z Rr2 Ra2 Rb2 w2 _ (x Rr1 Ra1 Rb1 w1 _ (z Rr0 Ra0 Rb0 w0 ρ hρM))

/-- The `H` gadget avoids every wire it does not name. -/
theorem avoidsWire_hGadgetCom (dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 w : Nat)
    (T : BaseCom dim)
    (h0 : AvoidsRot dim Q A M Rr0 Ra0 Rb0 w T)
    (h1 : AvoidsRot dim Q A M Rr1 Ra1 Rb1 w T)
    (h2 : AvoidsRot dim Q A M Rr2 Ra2 Rb2 w T) :
    AvoidsWire dim w (hGadgetCom dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 T) :=
  ⟨⟨avoidsWire_quarterRotZCom dim Q A M Rr0 Ra0 Rb0 w T
      h0.nQ h0.nA h0.nM h0.nRr h0.nR0 h0.nR1 h0.nT,
    avoidsWire_quarterRotXCom dim Q A M Rr1 Ra1 Rb1 w T
      h1.nQ h1.nA h1.nM h1.nRr h1.nR0 h1.nR1 h1.nT⟩,
   avoidsWire_quarterRotZCom dim Q A M Rr2 Ra2 Rb2 w T
      h2.nQ h2.nA h2.nM h2.nRr h2.nR0 h2.nR1 h2.nT⟩

/-- ★ And a chain of cells avoids any wire every cell avoids — so trip `k`'s records survive all
the trips before it. -/
theorem avoidsWire_chainCom (dim : Nat) (cell : Nat → BaseCom dim) (w : Nat) :
    ∀ (L : List Nat), (∀ k ∈ L, AvoidsWire dim w (cell k)) →
      AvoidsWire dim w (chainCom dim cell L) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _; exact trivial
  | append_singleton L' k ih =>
      intro h
      rw [chainCom_snoc]
      exact ⟨ih (fun j hj => h j (List.mem_append_left _ hj)),
             h k (List.mem_append_right _ (by simp))⟩

/-- ★ Cleanliness of the parity ancilla survives a whole chain. -/
theorem cleanAt_chainCom (dim : Nat) (cell : Nat → BaseCom dim) (W : Nat) (ρ : DensityMat dim) :
    ∀ (L : List Nat),
      (∀ k ∈ L, ∀ σ : DensityMat dim, CleanAt dim W σ → CleanAt dim W (c_eval (cell k) σ)) →
      CleanAt dim W ρ → CleanAt dim W (c_eval (chainCom dim cell L) ρ) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ h; exact h
  | append_singleton L' k ih =>
      intro hpres hρ
      rw [chainCom_snoc]
      exact hpres k (List.mem_append_right _ (by simp)) _
        (ih (fun j hj => hpres j (List.mem_append_left _ hj)) hρ)

/-- ★ Hermiticity survives a whole chain. -/
theorem herm_chainCom (dim : Nat) (cell : Nat → BaseCom dim) (L : List Nat)
    (ρ : DensityMat dim) (hρ : ρᴴ = ρ) :
    (c_eval (chainCom dim cell L) ρ)ᴴ = c_eval (chainCom dim cell L) ρ :=
  c_eval_preserves_herm _ ρ hρ

#print axioms cleanAt_hGadgetCom
#print axioms avoidsWire_hGadgetCom
#print axioms avoidsWire_chainCom
#print axioms cleanAt_chainCom


/-! ## §10 ★★★★★★ **THE FRAME HALF — the emitted `X` rotation IS the defined conjugate**

⚠⚠ THIS WAS THE ONE THING CARRIED AS "OWED" WITHOUT KNOWING IT WAS TRUE.  `quarterRotXCom` is
DEFINED as `H_Q ; quarterRotZCom ; H_Q`.  The compiler emits no such thing: it distributes the
`H`s into the measurement's basis-change slots (`measP2XCom`) and emits `frame X q` DIRECTLY.
`.recycle_design/validate_hgadget_is_H.py` control (e) checked the two forms agree numerically
(4.4e-15) before this was attempted.

★ THE ALGEBRA: insert `H² = 1` between the pieces.  `resetCom`, `prepCom` and `measP1Com` all
AVOID the data wire, so the `H`s slide straight through them; `measP2XCom_eval` converts the one
piece that does not; and `σz · H = H · σx` turns each `Z` frame into an `X` frame. -/

/-- ★★★★★ **A CONJUGATION ON THE DATA WIRE SLIDES THROUGH ANY PROGRAM THAT AVOIDS IT.**  The
general form of `resetAt_comm_conj`, for an arbitrary program rather than a reset. -/
theorem cEval_comm_padConj (dim Q : Nat) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (C : BaseCom dim), AvoidsWire dim Q C → ∀ ρ : DensityMat dim,
      c_eval C (pad_u dim Q u * ρ * (pad_u dim Q u)ᴴ)
        = pad_u dim Q u * c_eval C ρ * (pad_u dim Q u)ᴴ := by
  intro C
  induction C with
  | cskip => intro _ ρ; rfl
  | useq c1 c2 ih1 ih2 =>
      intro hav ρ
      show c_eval c2 (c_eval c1 (pad_u dim Q u * ρ * (pad_u dim Q u)ᴴ))
        = pad_u dim Q u * c_eval c2 (c_eval c1 ρ) * (pad_u dim Q u)ᴴ
      rw [ih1 hav.1, ih2 hav.2]
  | embedU u' =>
      intro hav ρ
      have hc : pad_u dim Q u * uc_eval u' = uc_eval u' * pad_u dim Q u := hav u
      have hc' : (pad_u dim Q u)ᴴ * (uc_eval u')ᴴ = (uc_eval u')ᴴ * (pad_u dim Q u)ᴴ := by
        rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hc]
      show uc_eval u' * (pad_u dim Q u * ρ * (pad_u dim Q u)ᴴ) * (uc_eval u')ᴴ
        = pad_u dim Q u * (uc_eval u' * ρ * (uc_eval u')ᴴ) * (pad_u dim Q u)ᴴ
      simp only [← Matrix.mul_assoc, ← hc]
      simp only [Matrix.mul_assoc, hc']
  | meas n c1 c2 ih1 ih2 =>
      intro hav ρ
      have hp : ∀ b : Bool,
          pad_u dim Q u * BaseUCom.proj n dim b = BaseUCom.proj n dim b * pad_u dim Q u := by
        intro b
        show _ * pad_u dim n (BaseUCom.bool_to_matrix b) = _
        exact pad_u_disjoint_comm' dim Q n u _ (Ne.symm hav.1)
      have hp' : ∀ b : Bool, (BaseUCom.proj n dim b)ᴴ * (pad_u dim Q u)ᴴ
          = (pad_u dim Q u)ᴴ * (BaseUCom.proj n dim b)ᴴ := by
        intro b
        rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hp]
      have key : ∀ b : Bool,
          BaseUCom.proj n dim b * (pad_u dim Q u * ρ * (pad_u dim Q u)ᴴ)
              * (BaseUCom.proj n dim b)ᴴ
            = pad_u dim Q u * (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ)
              * (pad_u dim Q u)ᴴ := by
        intro b
        simp only [← Matrix.mul_assoc, ← hp]
        simp only [Matrix.mul_assoc, hp']
      show c_eval c1 (BaseUCom.proj n dim true * (pad_u dim Q u * ρ * (pad_u dim Q u)ᴴ)
              * (BaseUCom.proj n dim true)ᴴ)
          + c_eval c2 (BaseUCom.proj n dim false * (pad_u dim Q u * ρ * (pad_u dim Q u)ᴴ)
              * (BaseUCom.proj n dim false)ᴴ)
        = pad_u dim Q u
            * (c_eval c1 (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
              + c_eval c2 (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))
            * (pad_u dim Q u)ᴴ
      rw [key true, key false, ih1 hav.2.1, ih2 hav.2.2, Matrix.mul_add, Matrix.add_mul]

/-- `σz · H = H · σx` — what turns a `Z` frame into an `X` frame under the basis change. -/
theorem z_h_eq_h_x : σz * hMatrix = hMatrix * σx := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σz, σx, hMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The adjoint form.  ⚠ BOTH DIRECTIONS ARE NEEDED: the frame appears on the LEFT of the state in
one summand and on the RIGHT in the other, and `σz`, `σx`, `hMatrix` being Hermitian is what makes
the second follow from the first. -/
theorem h_z_eq_x_h : hMatrix * σz = σx * hMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σz, σx, hMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- ★ The conditional frame converts: a `Z` frame on an `H`-conjugated state is the `H`-conjugate
of an `X` frame. -/
theorem cond_frame_conj (dim Q R : Nat) (hQR : Q ≠ R) (T TX : BaseCom dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hTX : ∀ τ : DensityMat dim, c_eval TX τ = pad_u dim Q σx * τ * pad_u dim Q σx)
    (ν : DensityMat dim) :
    c_eval (Com.meas R T Com.cskip)
        (pad_u dim Q hMatrix * ν * pad_u dim Q hMatrix)
      = pad_u dim Q hMatrix * c_eval (Com.meas R TX Com.cskip) ν * pad_u dim Q hMatrix := by
  have hzh : pad_u dim Q σz * pad_u dim Q hMatrix = pad_u dim Q hMatrix * pad_u dim Q σx := by
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, z_h_eq_h_x]
  have hzh2 : pad_u dim Q hMatrix * pad_u dim Q σz = pad_u dim Q σx * pad_u dim Q hMatrix := by
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, h_z_eq_x_h]
  have hp : ∀ b : Bool, pad_u dim Q hMatrix * BaseUCom.proj R dim b
      = BaseUCom.proj R dim b * pad_u dim Q hMatrix := by
    intro b
    show _ * pad_u dim R (BaseUCom.bool_to_matrix b) = _
    exact pad_u_disjoint_comm' dim Q R hMatrix _ hQR
  have hph : ∀ b : Bool, (BaseUCom.proj R dim b)ᴴ = BaseUCom.proj R dim b := by
    intro b
    show (pad_u dim R (BaseUCom.bool_to_matrix b))ᴴ = _
    rw [pad_u_conjTranspose]
    congr 1
    cases b <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.conjTranspose_apply]
  show c_eval T (BaseUCom.proj R dim true * (pad_u dim Q hMatrix * ν * pad_u dim Q hMatrix)
          * (BaseUCom.proj R dim true)ᴴ)
      + BaseUCom.proj R dim false * (pad_u dim Q hMatrix * ν * pad_u dim Q hMatrix)
          * (BaseUCom.proj R dim false)ᴴ
    = pad_u dim Q hMatrix
        * (c_eval TX (BaseUCom.proj R dim true * ν * (BaseUCom.proj R dim true)ᴴ)
          + BaseUCom.proj R dim false * ν * (BaseUCom.proj R dim false)ᴴ)
        * pad_u dim Q hMatrix
  rw [hT, hTX, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · simp only [hph, ← Matrix.mul_assoc, ← hp, hzh]
    simp only [Matrix.mul_assoc, hp, hzh2]
  · simp only [hph, ← Matrix.mul_assoc, ← hp]
    simp only [Matrix.mul_assoc, hp]

/-- The `X` rotation AS THE COMPILER EMITS IT: an `X`-basis measurement and `frame X q` directly. -/
noncomputable def quarterRotXComEmitted (dim Q A M Rr R0 R1 : Nat) (TX : BaseCom dim) :
    BaseCom dim :=
  Com.useq (resetCom dim A Rr)
    (Com.useq (prepCom dim A)
      (Com.useq (Com.useq (measP2XCom dim Q A M R0) (measP1Com dim A M R1))
        (Com.useq (Com.meas R0 TX Com.cskip) (Com.meas R1 TX Com.cskip))))

/-- ★★★★★★ **THE EMITTED `X` ROTATION IS THE DEFINED CONJUGATE.**  This closes the frame half. -/
theorem quarterRotXComEmitted_eq (dim Q A M Rr R0 R1 : Nat) (hQ : Q < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQRr : Q ≠ Rr) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (T TX : BaseCom dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hTX : ∀ τ : DensityMat dim, c_eval TX τ = pad_u dim Q σx * τ * pad_u dim Q σx)
    (ρ : DensityMat dim) :
    c_eval (quarterRotXComEmitted dim Q A M Rr R0 R1 TX) ρ
      = c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) ρ := by
  have hHh : (pad_u dim Q hMatrix)ᴴ = pad_u dim Q hMatrix := padH_herm dim Q
  have hsq : pad_u dim Q hMatrix * pad_u dim Q hMatrix = 1 := padH_sq dim Q hQ
  have hcollapse : ∀ Y : DensityMat dim,
      pad_u dim Q hMatrix * (pad_u dim Q hMatrix * Y * pad_u dim Q hMatrix)
          * pad_u dim Q hMatrix = Y := by
    intro Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq, Matrix.one_mul, Matrix.mul_assoc, hsq,
        Matrix.mul_one]
  have hslide : ∀ (C : BaseCom dim), AvoidsWire dim Q C → ∀ τ : DensityMat dim,
      c_eval C (pad_u dim Q hMatrix * τ * pad_u dim Q hMatrix)
        = pad_u dim Q hMatrix * c_eval C τ * pad_u dim Q hMatrix := by
    intro C hav τ
    have h := cEval_comm_padConj dim Q hMatrix C hav τ
    rwa [hHh] at h
  have hres := hslide (resetCom dim A Rr)
    (avoidsWire_resetCom dim A Rr Q (Ne.symm hQA) (Ne.symm hQRr))
  have hprep := hslide (prepCom dim A) (avoidsWire_prepCom dim A Q (Ne.symm hQA))
  have hp1 := hslide (measP1Com dim A M R1)
    (avoidsWire_measP1Com dim A M R1 Q hQA hQM hQR1)
  have hp2 : ∀ σ : DensityMat dim,
      c_eval (measP2Com dim Q A M R0) (pad_u dim Q hMatrix * σ * pad_u dim Q hMatrix)
        = pad_u dim Q hMatrix * c_eval (measP2XCom dim Q A M R0) σ * pad_u dim Q hMatrix := by
    intro σ
    rw [measP2XCom_eval, hcollapse]
  have hRHS : c_eval (quarterRotXCom dim Q A M Rr R0 R1 T) ρ
      = pad_u dim Q hMatrix
        * (c_eval (Com.meas R1 T Com.cskip) (c_eval (Com.meas R0 T Com.cskip)
            (c_eval (measP1Com dim A M R1) (c_eval (measP2Com dim Q A M R0)
              (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr)
                (pad_u dim Q hMatrix * ρ * pad_u dim Q hMatrix)))))))
        * pad_u dim Q hMatrix :=
    quarterRotXCom_conj_eval dim Q A M Rr R0 R1 T ρ
  show c_eval (Com.meas R1 TX Com.cskip) (c_eval (Com.meas R0 TX Com.cskip)
      (c_eval (measP1Com dim A M R1) (c_eval (measP2XCom dim Q A M R0)
        (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))))) = _
  rw [hRHS, hres, hprep, hp2, hp1,
      cond_frame_conj dim Q R0 hQR0 T TX hT hTX,
      cond_frame_conj dim Q R1 hQR1 T TX hT hTX, hcollapse]

#print axioms cEval_comm_padConj
#print axioms z_h_eq_h_x
#print axioms cond_frame_conj
#print axioms quarterRotXComEmitted_eq


/-! ## §11 ★★★★★★ **THE `H` GADGET, OVER THE EMITTED TEXT**

★★★ §6's `hGadgetCom_is_H` is about `quarterRotXCom`, which is DEFINED as a conjugate.  §10 shows
the compiler's own form has the same channel, so §11 restates the headline over the emitted text
and nothing is owed on the `X` rotation any more. -/

/-- The `H` gadget with the `X` rotation IN THE FORM THE COMPILER EMITS. -/
noncomputable def hGadgetComEmitted (dim Q A M : Nat)
    (Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat) (T TX : BaseCom dim) : BaseCom dim :=
  Com.useq
    (Com.useq (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T)
              (quarterRotXComEmitted dim Q A M Rr1 Ra1 Rb1 TX))
    (quarterRotZCom dim Q A M Rr2 Ra2 Rb2 T)

theorem hGadgetComEmitted_eval (dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat)
    (hQ : Q < dim) (hQA : Q ≠ A) (hQM : Q ≠ M)
    (hQRr1 : Q ≠ Rr1) (hQRa1 : Q ≠ Ra1) (hQRb1 : Q ≠ Rb1)
    (T TX : BaseCom dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hTX : ∀ τ : DensityMat dim, c_eval TX τ = pad_u dim Q σx * τ * pad_u dim Q σx)
    (ρ : DensityMat dim) :
    c_eval (hGadgetComEmitted dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 T TX) ρ
      = c_eval (hGadgetCom dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 T) ρ := by
  show c_eval (quarterRotZCom dim Q A M Rr2 Ra2 Rb2 T)
      (c_eval (quarterRotXComEmitted dim Q A M Rr1 Ra1 Rb1 TX)
        (c_eval (quarterRotZCom dim Q A M Rr0 Ra0 Rb0 T) ρ)) = _
  rw [quarterRotXComEmitted_eq dim Q A M Rr1 Ra1 Rb1 hQ hQA hQM hQRr1 hQRa1 hQRb1 T TX hT hTX]
  rfl

/-- ★★★★★★ **THE EMITTED `H` GADGET IMPLEMENTS `H`.**  No definitional stand-in anywhere on the
`X` rotation: this is about the text `10_DJ.qppm` compiles to. -/
theorem hGadgetComEmitted_is_H (dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 : Nat)
    (w0 : RotWires dim Q A M Rr0 Ra0 Rb0)
    (w1 : RotWires dim Q A M Rr1 Ra1 Rb1)
    (w2 : RotWires dim Q A M Rr2 Ra2 Rb2)
    (T TX : BaseCom dim) (hTM : AvoidsWire dim M T)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hTX : ∀ τ : DensityMat dim, c_eval TX τ = pad_u dim Q σx * τ * pad_u dim Q σx)
    (a10 : ∀ w ∈ [Ra1, Rb1, Rr1], AvoidsRot dim Q A M Rr0 Ra0 Rb0 w T)
    (a20 : ∀ w ∈ [Ra2, Rb2, Rr2], AvoidsRot dim Q A M Rr0 Ra0 Rb0 w T)
    (a21 : ∀ w ∈ [Ra2, Rb2, Rr2], AvoidsRot dim Q A M Rr1 Ra1 Rb1 w T)
    (ρ : DensityMat dim) (hρh : ρᴴ = ρ) (hρM : CleanAt dim M ρ)
    (hcl : ∀ w ∈ [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, Rr2], CleanAt dim w ρ) :
    forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2]
        (c_eval (hGadgetComEmitted dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 T TX) ρ)
      = forgetRest dim [Ra0, Rb0, Rr0, Ra1, Rb1, Rr1, Ra2, Rb2, A, Rr2]
          (pad_u dim Q hMatrix * ρ * (pad_u dim Q hMatrix)ᴴ) := by
  rw [hGadgetComEmitted_eval dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2
        w1.hQ w1.hQA w1.hQM w1.hQRr w1.hQR0 w1.hQR1 T TX hT hTX]
  exact hGadgetCom_is_H dim Q A M Rr0 Ra0 Rb0 Rr1 Ra1 Rb1 Rr2 Ra2 Rb2 w0 w1 w2
    T hTM hT a10 a20 a21 ρ hρh hρM hcl

#print axioms hGadgetComEmitted_eval
#print axioms hGadgetComEmitted_is_H


/-! ## §12 ★★★★★ **THE SAME-WIRE CHAIN — `n` cells on one wire give the `n`-th POWER**

★ `nparH` runs its cells on `n` DIFFERENT wires; `hLayerCollapsed` runs them on ONE.  §8 covers
both, but the one-wire case collapses to a power, which is the form a spec row states. -/

theorem chainU_const (dim Q : Nat) (hQd : Q < dim) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (L : List Nat), chainU dim (fun _ => pad_u dim Q u) L = pad_u dim Q (u ^ L.length) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => rw [chainU_nil]; simp [pad_u_one hQd]
  | append_singleton L' k ih =>
      rw [chainU_snoc, ih, pad_u_mul_pad_u]
      congr 1
      -- ⚠ the LENGTH must be reduced first: with `(L' ++ [k]).length` unsimplified there is no
      -- `_ ^ (_ + 1)` for `pow_succ'` to match, and every power lemma silently fails to fire.
      have hlen : (L' ++ [k]).length = L'.length + 1 := by simp
      rw [hlen, pow_succ']

/-- ★★★★★ **`n` CELLS ON ONE WIRE IMPLEMENT `uⁿ`.** -/
theorem chain_forgets_same_wire (dim Q : Nat) (cell : Nat → BaseCom dim)
    (u : Matrix (Fin 2) (Fin 2) ℂ) (S : Nat → List Nat) (Junk : List Nat) (ρ : DensityMat dim)
    (hQd : Q < dim) (hQ : ∀ w ∈ Junk, w ≠ Q)
    (hperm : ∀ k : Nat, ∃ Rest : List Nat, Junk.Perm (S k ++ Rest))
    (L : List Nat)
    (hstep : ∀ (pre : List Nat) (k : Nat), (pre ++ [k]) <+: L →
        forgetRest dim (S k) (c_eval (cell k) (c_eval (chainCom dim cell pre) ρ))
          = forgetRest dim (S k)
              (pad_u dim Q u * c_eval (chainCom dim cell pre) ρ * (pad_u dim Q u)ᴴ)) :
    forgetRest dim Junk (c_eval (chainCom dim cell L) ρ)
      = forgetRest dim Junk
          (pad_u dim Q (u ^ L.length) * ρ * (pad_u dim Q (u ^ L.length))ᴴ) := by
  have h := chain_forgets dim cell (fun _ => pad_u dim Q u) S Junk ρ hperm L
    (fun w hw _ _ M' => pad_u_disjoint_comm' dim w Q M' u (hQ w hw)) hstep
  rwa [chainU_const dim Q hQd u L] at h

#print axioms chainU_const
#print axioms chain_forgets_same_wire

end FormalRV.PPM.Proofs.RotCompose
