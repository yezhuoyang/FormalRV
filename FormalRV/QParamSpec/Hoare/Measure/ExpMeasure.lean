import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Basis.MeasBasis
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail

/-!
# Coherent transfer for record writing and exponent measurement

This module proves coherent measurement transfer for the record-writing and exponent-measurement
commands: pair-channel lemmas for `writeCell`, `mzInto`, CNOT, CCX and the measurement cell
(`writeCell_pair_channel`, `mzInto_pair_channel`, `emCell_pair`), and the loop results `emLoop_pair` and
`emLoop_superposition`. These results retain off-diagonal entries until the actual measured source bits
disagree. Record initialization is explicit; basis-state correctness alone does not justify this
extension. The file ends with `cif_deterministic` in `FormalRV.Audit.Gidney2025.HoareLoop4StepChannel`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.Shor.Program.GateLang
open FormalRV.Arithmetic

/-- The actual record-write primitive on a pair of basis vectors. -/
theorem writeCell_pair_channel (dim q r : Nat) (hq : q < dim) (hr : r < dim)
    (f g : Nat → Bool) :
    c_eval (writeCell dim q r) (outerOf dim f g) =
      (if f q = g q then (1 : ℂ) else 0) •
        outerOf dim (if f q then update f r (!f r) else f)
          (if g q then update g r (!g r) else g) := by
  rw [writeCell, cif_pair_channel dim q hq _ _ _ (embedU_X_pair dim r hr)]
  simp only [cifKappa, cifSem, ite_self]

/-- A fresh record makes the write primitive an assignment, including cross terms. -/
theorem writeCell_pair_clean (dim q r : Nat) (hq : q < dim) (hr : r < dim)
    (f g : Nat → Bool) (hf : f r = false) (hg : g r = false) :
    c_eval (writeCell dim q r) (outerOf dim f g) =
      (if f q = g q then (1 : ℂ) else 0) •
        outerOf dim (update f r (f q)) (update g r (g q)) := by
  rw [writeCell_pair_channel dim q r hq hr]
  have hlabel (a : Nat → Bool) (ha : a r = false) :
      (if a q then update a r (!a r) else a) = update a r (a q) := by
    cases he : a q
    · simp only [Bool.false_eq_true, ite_false]
      rw [← ha]
      exact (FormalRV.Framework.update_self a r).symm
    · simp [ha]
  rw [hlabel f hf, hlabel g hg]

/-- The two writes used by `mzInto` preserve the outcome in the fresh record and reset
the source; coherence between different outcomes is removed by the real channel. -/
theorem mzInto_pair_channel (dim q r : Nat) (hq : q < dim) (hr : r < dim)
    (hqr : q ≠ r) (f g : Nat → Bool) (hf : f r = false) (hg : g r = false) :
    c_eval (Com.useq (writeCell dim q r) (writeCell dim r q)) (outerOf dim f g) =
      (if f q = g q then (1 : ℂ) else 0) •
        outerOf dim (update (update f r (f q)) q false)
          (update (update g r (g q)) q false) := by
  show c_eval (writeCell dim r q) (c_eval (writeCell dim q r) _) = _
  rw [writeCell_pair_clean dim q r hq hr f g hf hg, c_eval_smul,
    writeCell_pair_channel dim r q hr hq]
  cases hqf : f q <;> cases hqg : g q <;>
    simp [hqf, hqg, update, hqr]
  congr 1 <;> symm
  · funext k; simp only [update]; split <;> simp_all
  · funext k; simp only [update]; split <;> simp_all

/-- Hadamard readout into a fresh record, followed by reset, at coherent pair strength.
The two outcomes keep all spectator cross terms and the relative Hadamard sign. -/
theorem hadamard_mzInto_pair_channel (dim q r : Nat) (hq : q < dim) (hr : r < dim)
    (hqr : q ≠ r) (f g : Nat → Bool) (hf : f r = false) (hg : g r = false) :
    c_eval (Com.useq (Com.embedU (BaseUCom.H q))
      (Com.useq (writeCell dim q r) (writeCell dim r q))) (outerOf dim f g) =
      ((1 : ℂ) / 2) • outerOf dim (update (update f r false) q false)
        (update (update g r false) q false) +
      ((if f q then (-1 : ℂ) else 1) * (if g q then (-1 : ℂ) else 1) * (1 / 2)) •
        outerOf dim (update (update f r true) q false)
          (update (update g r true) q false) := by
  change c_eval (Com.useq (writeCell dim q r) (writeCell dim r q))
    (c_eval (Com.embedU (BaseUCom.H q)) _) = _
  rw [embedU_H_outer dim q hq]
  simp only [c_eval_add, c_eval_smul]
  have hfr (b : Bool) : update f q b r = false := by simp [update, Ne.symm hqr, hf]
  have hgr (b : Bool) : update g q b r = false := by simp [update, Ne.symm hqr, hg]
  rw [mzInto_pair_channel dim q r hq hr hqr _ _ (hfr false) (hgr false),
    mzInto_pair_channel dim q r hq hr hqr _ _ (hfr false) (hgr true),
    mzInto_pair_channel dim q r hq hr hqr _ _ (hfr true) (hgr false),
    mzInto_pair_channel dim q r hq hr hqr _ _ (hfr true) (hgr true)]
  have hreset (a : Nat → Bool) (b : Bool) :
      update (update (update a q b) r b) q false = update (update a r b) q false := by
    funext k
    simp only [update]
    split <;> simp_all
  simp [update, hreset]

theorem embedU_CNOT_pair (dim q t : Nat) (hq : q < dim) (ht : t < dim)
    (hqt : q ≠ t) (f g : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.CNOT q t)) (outerOf dim f g) =
      (1 : ℂ) • outerOf dim (update f t (xor (f t) (f q)))
        (update g t (xor (g t) (g q))) := by
  rw [one_smul]
  change uc_eval (BaseUCom.CNOT q t : BaseUCom dim) * outerOf dim f g *
    (uc_eval (BaseUCom.CNOT q t : BaseUCom dim)).conjTranspose = _
  exact conj_outerOf_of_basisAction dim (uc_eval (BaseUCom.CNOT q t : BaseUCom dim))
    (fun a => update a t (xor (a t) (a q)))
    (fun a => by
      rw [← Gate.toUCom_CX dim q t]
      exact gate_cx_acts_on_basis dim q t hq ht hqt a) f g

/-- Pair action of a Toffoli: on both labels the target takes the controls' `AND`. -/
theorem embedU_CCX_pair (dim a b t : Nat) (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (f g : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.CCX a b t)) (outerOf dim f g) =
      outerOf dim (update f t (xor (f t) (f a && f b)))
        (update g t (xor (g t) (g a && g b))) := by
  change uc_eval (BaseUCom.CCX a b t : BaseUCom dim) * outerOf dim f g *
    (uc_eval (BaseUCom.CCX a b t : BaseUCom dim)).conjTranspose = _
  exact conj_outerOf_of_basisAction dim (uc_eval (BaseUCom.CCX a b t : BaseUCom dim))
    (fun x => update x t (xor (x t) (x a && x b)))
    (fun x => by
      have h := gate_ccx_acts_on_basis dim a b t ha hb ht hab hat hbt x
      rw [Gate.toUCom_CCX] at h
      exact h) f g

/-- Pair action of the shipped measure/copy/reset cell. Target contents may be arbitrary;
only the measurement record must initially be clear. -/
theorem emCell_pair (dim q c t : Nat) (hq : q < dim) (hc : c < dim) (ht : t < dim)
    (hqt : q ≠ t) (f g : Nat → Bool) (hf : f c = false) (hg : g c = false) :
    c_eval (emCellCom dim q c t) (outerOf dim f g) =
      (if f q = g q then (1 : ℂ) else 0) • outerOf dim (emAct q c t f) (emAct q c t g) := by
  have hbody : ∀ a b, c_eval (Com.useq (Com.embedU (BaseUCom.CNOT q t))
      (Com.embedU (BaseUCom.X q)) : BaseCom dim) (outerOf dim a b) =
      (1 : ℂ) • outerOf dim
        (update (update a t (xor (a t) (a q))) q (!(update a t (xor (a t) (a q))) q))
        (update (update b t (xor (b t) (b q))) q (!(update b t (xor (b t) (b q))) q)) := by
    intro a b
    show c_eval (Com.embedU (BaseUCom.X q))
      (c_eval (Com.embedU (BaseUCom.CNOT q t)) _) = _
    rw [embedU_CNOT_pair dim q t hq ht hqt, one_smul, embedU_X_pair dim q hq]
  show c_eval (Com.meas c _ _) (c_eval (writeCell dim q c) _) = _
  rw [writeCell_pair_channel dim q c hq hc, c_eval_smul,
    cif_pair_channel dim c hc _ _ _ hbody]
  cases hqf : f q <;> cases hqg : g q <;>
    simp [cifKappa, cifSem, emAct, hqf, hqg, hf, hg, update]

/-- The source and record wires of a future trip have not been touched by earlier trips. -/
private theorem emFold_future (EW CB RB N : Nat)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (f : Nat → Bool) (k : Nat) (hk : k < N) :
    emFold EW CB RB k f (EW + k) = f (EW + k) ∧
      emFold EW CB RB k f (CB + k) = f (CB + k) := by
  constructor
  · exact emFold_off EW CB RB k f (EW + k)
      (fun j hj => ⟨by omega, hEC k j hk (by omega), hER k j hk (by omega)⟩) k le_rfl
  · exact emFold_off EW CB RB k f (CB + k)
      (fun j hj => ⟨Ne.symm (hEC j k (by omega) hk), by omega,
        Ne.symm (hRC j k (by omega) hk)⟩) k le_rfl

/-- Exact coherent action of the actual exponent-measurement loop. It removes precisely
the cross terms whose measured source labels differ; the remaining labels are the existing
`emFold`. The loop is composed with the canonical bounded Hoare rule. -/
theorem emLoop_pair (dim EW CB RB N : Nat)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (f g : Nat → Bool)
    (hf : ∀ k, k < N → f (CB + k) = false)
    (hg : ∀ k, k < N → g (CB + k) = false) :
    c_eval ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (outerOf dim f g) =
      (if ∀ k, k < N → f (EW + k) = g (EW + k) then (1 : ℂ) else 0) •
        outerOf dim (emFold EW CB RB N f) (emFold EW CB RB N g) := by
  classical
  let σ : Nat → DensityMat dim := fun k =>
    (if ∀ j, j < k → f (EW + j) = g (EW + j) then (1 : ℂ) else 0) •
      outerOf dim (emFold EW CB RB k f) (emFold EW CB RB k g)
  have hstep : ∀ k, k < N →
      Triple (fun ρ => ρ = σ k) (emCellCom dim (EW + k) (CB + k) (RB + k))
        (fun ρ => ρ = σ (k + 1)) := by
    intro k hk
    apply Triple.exactState
    obtain ⟨hfe, hfc⟩ := emFold_future EW CB RB N hEC hRC hER f k hk
    obtain ⟨hge, hgc⟩ := emFold_future EW CB RB N hEC hRC hER g k hk
    dsimp only [σ]
    rw [c_eval_smul, emCell_pair dim (EW + k) (CB + k) (RB + k)
      (hE k hk) (hC k hk) (hR k hk) (hER k k hk hk) _ _
      (hfc.trans (hf k hk)) (hgc.trans (hg k hk)), hfe, hge, smul_smul,
      emFold_succ, emFold_succ]
    have hall : (∀ j, j < k + 1 → f (EW + j) = g (EW + j)) ↔
        (∀ j, j < k → f (EW + j) = g (EW + j)) ∧ f (EW + k) = g (EW + k) := by
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h, he⟩ j hj
        by_cases hlast : j = k
        · simpa [hlast] using! he
        · exact h j (by omega)
    simp only [hall]
    split_ifs <;> simp_all
  exact Triple.range (fun k => emCellCom dim (EW + k) (CB + k) (RB + k))
    (fun k ρ => ρ = σ k) N hstep (outerOf dim f g) (by simp [σ, emFold_zero])

/-- Finite coherent inputs retain all surviving cross terms. No mixture assumption,
normalization assumption, or postulated probability transfer is used. -/
theorem emLoop_superposition (dim EW CB RB N : Nat)
    (hE : ∀ k, k < N → EW + k < dim)
    (hC : ∀ k, k < N → CB + k < dim)
    (hR : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hclean : ∀ a ∈ S, ∀ k, k < N → F a (CB + k) = false) :
    c_eval ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (superOf dim S α F) =
      ∑ a ∈ S, ∑ b ∈ S,
        ((α a * star (α b)) *
          (if ∀ k, k < N → F a (EW + k) = F b (EW + k) then (1 : ℂ) else 0)) •
          outerOf dim (emFold EW CB RB N (F a)) (emFold EW CB RB N (F b)) := by
  classical
  rw [superOf, c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [c_eval_smul, emLoop_pair dim EW CB RB N hE hC hR hEC hRC hER _ _
    (hclean a ha) (hclean b hb), smul_smul]

#verify_clean writeCell_pair_channel
#verify_clean writeCell_pair_clean
#verify_clean mzInto_pair_channel
#verify_clean hadamard_mzInto_pair_channel
#verify_clean emCell_pair
#verify_clean emLoop_pair
#verify_clean emLoop_superposition

end FormalRV.QParamSpec.Hoare

-- Retain the declaration name while placing the shared primitive below its callers.
namespace FormalRV.Audit.Gidney2025.HoareLoop4StepChannel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-- A deterministic record selects its arm even when that arm has further measurements. -/
theorem cif_deterministic {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F : ι → Nat → Bool) (q : Nat) (hq : q < dim) (T E : BaseCom dim) (b : Bool)
    (hF : ∀ x ∈ S, F x q = b) :
    c_eval (.meas q T E) (superOf dim S α F) =
      c_eval (if b then T else E) (superOf dim S α F) := by
  unfold superOf
  rw [c_eval_finset_sum, c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum, c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, c_eval_smul, c_eval_meas,
    FormalRV.Shor.ProgramAdapters.CircPairRail.proj_outerOf dim q hq true,
    FormalRV.Shor.ProgramAdapters.CircPairRail.proj_outerOf dim q hq false,
    hF x hx, hF y hy]
  cases b <;> simp [c_eval_zero]

#verify_clean cif_deterministic

end FormalRV.Audit.Gidney2025.HoareLoop4StepChannel
