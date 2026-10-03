import FormalRV.Descent.CtrlElim
import FormalRV.Audit.Vanilla.Semantic.Composition.ControlLift

/-! Quantum rules needed to relate Shor's control-eliminated source to its original source.
The copy and single-scratch rules reuse existing phase-sensitive control and gate semantics.
They preserve off-diagonal basis pairs; the copy rule also lifts to finite superpositions.
These local rules do not yet identify the parsed Shor gadget calls with their controlled twins.
-/

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlCopy

def copy (control slot : Nat) (f : Nat → Bool) : Nat → Bool :=
  Function.update f slot (Bool.xor (f slot) (f control))

def controlled (control : Nat) (g : (Nat → Bool) → Nat → Bool) (f : Nat → Bool) :=
  if f control then g f else f

/-- A clean copied control can be erased after a body that does not use its storage wire. -/
theorem copy_control_uncopy (control slot : Nat) (g : (Nat → Bool) → Nat → Bool)
    (different : control ≠ slot)
    (fresh : ∀ f b, g (Function.update f slot b) = Function.update (g f) slot b)
    (preserves : ∀ f, g f control = f control)
    (f : Nat → Bool) (clean : f slot = false) :
    copy control slot (controlled slot g (copy control slot f)) = controlled control g f := by
  have fixes : g f slot = f slot := by
    have h := congrFun (fresh f (f slot)) slot
    simpa using h
  cases hc : f control <;>
    simp [copy, controlled, clean, hc, different, fresh, preserves,
      fixes, Function.update_idem]

#verify_clean copy_control_uncopy

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.BQAlgo
open FormalRV.QParamSpec.CorpusShorRow.WorkBand
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.QParamSpec.BasisRail (gateCom)
open Matrix

theorem copy_eq_cx (control slot : Nat) :
    copy control slot = Gate.applyNat (.CX control slot) := by
  funext f i
  simp [copy, Gate.applyNat, FormalRV.Framework.update, Function.update_apply]

/-- The copy rule preserves off-diagonal matrix entries, so it respects coherence. -/
theorem copy_control_uncopy_quantum {dim control slot : Nat}
    (C Ccontrol Cslot : BaseCom dim) (g : (Nat → Bool) → Nat → Bool)
    (hcontrol : control < dim) (hslot : slot < dim) (different : control ≠ slot)
    (control_compiles : Com.control? control C = some Ccontrol)
    (slot_compiles : Com.control? slot C = some Cslot)
    (wellTyped : Com.LeafWT C) (relabels : Relabels C g)
    (fresh : ∀ f b, g (Function.update f slot b) = Function.update (g f) slot b)
    (f f' : Nat → Bool) (clean : f slot = false) (clean' : f' slot = false) :
    c_eval (Com.useq (gateCom dim (.CX control slot))
      (Com.useq Cslot (gateCom dim (.CX control slot))))
      (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
      c_eval Ccontrol (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  have copies : OuterRelabel dim (gateCom dim (.CX control slot)) (copy control slot) := by
    rw [copy_eq_cx]
    exact outerRelabel_gateCom _ ⟨hcontrol, hslot, different⟩
  have inner := (outerRelabel_control? C Cslot g hslot slot_compiles wellTyped relabels).1
  have outer := (outerRelabel_control? C Ccontrol g hcontrol
    control_compiles wellTyped relabels).1
  have preserves := relabels_fixesWire hcontrol C Ccontrol control_compiles g relabels
  rw [c_eval_useq, copies, c_eval_useq, inner, copies, outer]
  change f_to_vec dim (copy control slot (controlled slot g (copy control slot f))) *
    (f_to_vec dim (copy control slot (controlled slot g (copy control slot f'))))ᴴ =
      f_to_vec dim (controlled control g f) * (f_to_vec dim (controlled control g f'))ᴴ
  rw [copy_control_uncopy control slot g different fresh preserves f clean,
    copy_control_uncopy control slot g different fresh preserves f' clean']

#verify_clean copy_eq_cx
#verify_clean copy_control_uncopy_quantum

/-- The quantum copy identity extends to every finite superposition with a clean copy wire. -/
theorem copy_control_uncopy_superposition {dim control slot : Nat} {ι : Type*}
    (C Ccontrol Cslot : BaseCom dim) (g : (Nat → Bool) → Nat → Bool)
    (hcontrol : control < dim) (hslot : slot < dim) (different : control ≠ slot)
    (control_compiles : Com.control? control C = some Ccontrol)
    (slot_compiles : Com.control? slot C = some Cslot)
    (wellTyped : Com.LeafWT C) (relabels : Relabels C g)
    (fresh : ∀ f b, g (Function.update f slot b) = Function.update (g f) slot b)
    (s : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (clean : ∀ i ∈ s, F i slot = false) :
    c_eval (Com.useq (gateCom dim (.CX control slot))
      (Com.useq Cslot (gateCom dim (.CX control slot))))
      ((∑ i ∈ s, α i • f_to_vec dim (F i)) *
        (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ) =
      c_eval Ccontrol ((∑ i ∈ s, α i • f_to_vec dim (F i)) *
        (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ) := by
  rw [FormalRV.Shor.CEvalSupportLift.outer_sum_expand]
  simp only [c_eval_finset_sum, c_eval_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact copy_control_uncopy_quantum C Ccontrol Cslot g hcontrol hslot different
    control_compiles slot_compiles wellTyped relabels fresh (F i) (F j)
    (clean i hi) (clean j hj)

/-- The freshness premise follows from the already-proved source gate footprint. -/
theorem gate_fresh_of_within (lo hi slot : Nat) (G : Gate)
    (within : FormalRV.QParamSpec.BasisRail.gWithin lo hi G)
    (outside : slot < lo ∨ hi ≤ slot) :
    ∀ f b, Gate.applyNat G (Function.update f slot b) =
      Function.update (Gate.applyNat G f) slot b := by
  intro f b
  have same (h : Nat → Bool) (w : Nat) (v : Bool) :
      FormalRV.Framework.update h w v = Function.update h w v := by
    funext i
    simp [FormalRV.Framework.update, Function.update_apply]
  simpa only [same] using
    FormalRV.QParamSpec.BasisRail.applyNat_update_out lo hi G within f slot b outside

#verify_clean copy_control_uncopy_superposition
#verify_clean gate_fresh_of_within

open FormalRV.Descent FormalRV.Descent.CtrlElim
open FormalRV.Resource (width)
open FormalRV.PauliRotation (opsOK)

theorem gate_ops_of_wellTyped {dim : Nat} (G : Gate) (h : Gate.WellTyped dim G) :
    opsOK G = true := by
  induction G <;> simp_all [Gate.WellTyped, opsOK]

theorem gate_avoids_above (control : Nat) (G : Gate) (h : width G ≤ control) :
    FormalRV.Descent.avoids control G = true := by
  induction G <;> simp_all [FormalRV.Descent.avoids, width] <;> omega

theorem controlled_wellTyped {dim control scratch : Nat}
    (hcs : control < scratch) (hs : scratch < dim) (G : Gate)
    (wellTyped : Gate.WellTyped dim G) (widthFits : width G ≤ control) :
    Gate.WellTyped dim (ctrlAnc1 control scratch G) := by
  induction G with
  | I => simp only [ctrlAnc1, Gate.WellTyped]; omega
  | X q => simp_all [ctrlAnc1, Gate.WellTyped, width] <;> omega
  | CX a b => simp_all [ctrlAnc1, Gate.WellTyped, width] <;> omega
  | CCX a b t => simp_all [ctrlAnc1, Gate.WellTyped, width] <;> omega
  | seq a b iha ihb =>
      simp only [Gate.WellTyped, width, Nat.max_le] at wellTyped widthFits
      exact ⟨iha wellTyped.1 widthFits.1, ihb wellTyped.2 widthFits.2⟩

/-- The existing single-scratch control compiler is quantum-correct on the clean subspace. -/
theorem scratch_control_quantum {dim control scratch : Nat} (G : Gate)
    (Ccontrol : BaseCom dim) (hcs : control < scratch) (hs : scratch < dim)
    (wellTyped : Gate.WellTyped dim G) (widthFits : width G ≤ control)
    (compiled : Com.control? control (gateCom dim G) = some Ccontrol)
    (f f' : Nat → Bool) (clean : f scratch = false) (clean' : f' scratch = false) :
    c_eval (gateCom dim (ctrlAnc1 control scratch G))
      (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
      c_eval Ccontrol (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  have target := outerRelabel_gateCom _ (controlled_wellTyped hcs hs G wellTyped widthFits)
  have source := (outerRelabel_control? (gateCom dim G) Ccontrol (Gate.applyNat G)
    (by omega) compiled (leafWT_gateCom G wellTyped) (relabels_gateCom G wellTyped)).1
  rw [target, source]
  rw [applyNat_ctrlAnc1 control scratch G f hcs (by omega)
    (gate_avoids_above control G widthFits) (gate_ops_of_wellTyped G wellTyped) clean,
    applyNat_ctrlAnc1 control scratch G f' hcs (by omega)
    (gate_avoids_above control G widthFits) (gate_ops_of_wellTyped G wellTyped) clean']
  rfl

#verify_clean gate_ops_of_wellTyped
#verify_clean gate_avoids_above
#verify_clean controlled_wellTyped
#verify_clean scratch_control_quantum

/-- The complete copy/control/uncompute block, with the controlled body implemented using
one clean scratch wire. Both off-diagonal inputs retain their phase relation. -/
theorem copied_scratch_control_quantum {dim control slot scratch : Nat}
    (G : Gate) (Ccontrol Cslot : BaseCom dim)
    (hcontrol : control < dim) (hss : slot < scratch) (hs : scratch < dim)
    (different : control ≠ slot) (wellTyped : Gate.WellTyped dim G)
    (widthFits : width G ≤ slot)
    (control_compiles : Com.control? control (gateCom dim G) = some Ccontrol)
    (slot_compiles : Com.control? slot (gateCom dim G) = some Cslot)
    (fresh : ∀ f b, Gate.applyNat G (Function.update f slot b) =
      Function.update (Gate.applyNat G f) slot b)
    (f f' : Nat → Bool)
    (cleanSlot : f slot = false) (cleanSlot' : f' slot = false)
    (cleanScratch : f scratch = false) (cleanScratch' : f' scratch = false) :
    c_eval (Com.useq (gateCom dim (.CX control slot))
      (Com.useq (gateCom dim (ctrlAnc1 slot scratch G))
        (gateCom dim (.CX control slot))))
      (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
      c_eval Ccontrol (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  have copies : OuterRelabel dim (gateCom dim (.CX control slot)) (copy control slot) := by
    rw [copy_eq_cx]
    exact outerRelabel_gateCom _ ⟨hcontrol, by omega, different⟩
  have hc : copy control slot f scratch = false := by
    simp [copy, Nat.ne_of_gt hss, cleanScratch]
  have hc' : copy control slot f' scratch = false := by
    simp [copy, Nat.ne_of_gt hss, cleanScratch']
  have inner := scratch_control_quantum G Cslot hss hs wellTyped widthFits slot_compiles
    (copy control slot f) (copy control slot f') hc hc'
  rw [c_eval_useq, copies, c_eval_useq, inner]
  have result := copy_control_uncopy_quantum (gateCom dim G) Ccontrol Cslot
    (Gate.applyNat G) hcontrol (by omega) different control_compiles slot_compiles
    (leafWT_gateCom G wellTyped) (relabels_gateCom G wellTyped) fresh f f'
    cleanSlot cleanSlot'
  rw [c_eval_useq, copies, c_eval_useq] at result
  exact result

#verify_clean copied_scratch_control_quantum
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlCopy




