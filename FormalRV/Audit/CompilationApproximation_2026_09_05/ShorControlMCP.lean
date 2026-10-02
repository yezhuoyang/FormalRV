import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlCopy
import FormalRV.Audit.Vanilla.Semantic.Composition.RowClose

/-! Coherent correctness of MCP's copy/control/uncompute composition.
The parsed gadget connection is a separate obligation; these rules prove the circuit identity. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCP
open FormalRV.Framework FormalRV.BQAlgo FormalRV.Descent.CtrlElim
open FormalRV.Resource (width)
open FormalRV.QParamSpec.BasisRail (gateCom gWithin)
open ShorControlCopy

def wrapped (control slot scratch : Nat) (g : Gate) : Gate :=
  .seq (.seq (.CX control slot) (ctrlAnc1 slot scratch g)) (.CX control slot)

theorem within_bound (g : Gate) (hi : Nat) (h : width g ≤ hi) : gWithin 0 hi g := by
  induction g <;> simp_all [gWithin, width]

theorem controlled_above (control : Nat) (g : Gate) (f : Nat → Bool) (i : Nat)
    (h : width g ≤ i) : controlled control (Gate.applyNat g) f i = f i := by
  simp only [controlled]
  split
  · exact FormalRV.Descent.applyNat_above g f i h
  · rfl

theorem wrapped_sound (dim control slot scratch : Nat) (g : Gate)
    (hss : slot < scratch) (hne : control ≠ slot)
    (hwt : Gate.WellTyped dim g) (hslot : width g ≤ slot) (hc : width g ≤ control)
    (f : Nat → Bool) (hz : f slot = false) (hs : f scratch = false) :
    Gate.applyNat (wrapped control slot scratch g) f =
      controlled control (Gate.applyNat g) f := by
  change Gate.applyNat (.CX control slot)
    (Gate.applyNat (ctrlAnc1 slot scratch g) (Gate.applyNat (.CX control slot) f)) = _
  rw [← copy_eq_cx]
  have hs' : copy control slot f scratch = false := by
    simp [copy, Nat.ne_of_gt hss, hs]
  rw [applyNat_ctrlAnc1 slot scratch g (copy control slot f) hss (by omega)
    (gate_avoids_above slot g hslot) (gate_ops_of_wellTyped g hwt) hs']
  exact copy_control_uncopy control slot (Gate.applyNat g) hne
    (gate_fresh_of_within 0 slot slot g (within_bound g slot hslot) (Or.inr (Nat.le_refl slot)))
    (fun f => FormalRV.Descent.applyNat_above g f control hc) f hz

theorem wrapped_wellTyped (dim control slot scratch : Nat) (g : Gate)
    (hcontrol : control < dim) (hss : slot < scratch) (hs : scratch < dim)
    (hne : control ≠ slot) (hwt : Gate.WellTyped dim g) (hslot : width g ≤ slot) :
    Gate.WellTyped dim (wrapped control slot scratch g) := by
  exact ⟨⟨⟨hcontrol, by omega, hne⟩, controlled_wellTyped hss hs g hwt hslot⟩,
    ⟨hcontrol, by omega, hne⟩⟩

theorem controlled_seq (control : Nat) (g h : (Nat → Bool) → Nat → Bool)
    (preserves : ∀ f, g f control = f control) (f : Nat → Bool) :
    controlled control h (controlled control g f) =
      controlled control (fun f => h (g f)) f := by
  cases hc : f control <;> simp [controlled, hc, preserves]


def implemented (control outerScratch slot innerScratch : Nat) (adapter multiply : Gate) : Gate :=
  .seq (ctrlAnc1 control outerScratch adapter)
    (.seq (wrapped control slot innerScratch multiply) (ctrlAnc1 control outerScratch adapter))

theorem implemented_sound (dim control outerScratch slot innerScratch : Nat)
    (adapter multiply : Gate)
    (hsi : slot < innerScratch) (hic : innerScratch < control) (hco : control < outerScratch)
    (ha : Gate.WellTyped dim adapter) (hb : Gate.WellTyped dim multiply)
    (wa : width adapter ≤ slot) (wb : width multiply ≤ slot)
    (f : Nat → Bool) (hz : f slot = false) (hi : f innerScratch = false)
    (ho : f outerScratch = false) :
    Gate.applyNat (implemented control outerScratch slot innerScratch adapter multiply) f =
      controlled control (Gate.applyNat (.seq adapter (.seq multiply adapter))) f := by
  have wa' : width adapter ≤ control := by omega
  have wb' : width multiply ≤ control := by omega
  have first : Gate.applyNat (ctrlAnc1 control outerScratch adapter) f =
      controlled control (Gate.applyNat adapter) f :=
    applyNat_ctrlAnc1 control outerScratch adapter f hco (by omega)
      (gate_avoids_above control adapter wa') (gate_ops_of_wellTyped adapter ha) ho
  change Gate.applyNat (ctrlAnc1 control outerScratch adapter)
    (Gate.applyNat (wrapped control slot innerScratch multiply)
      (Gate.applyNat (ctrlAnc1 control outerScratch adapter) f)) = _
  rw [first]
  have hz1 : controlled control (Gate.applyNat adapter) f slot = false := by
    rw [controlled_above control adapter f slot wa, hz]
  have hi1 : controlled control (Gate.applyNat adapter) f innerScratch = false := by
    rw [controlled_above control adapter f innerScratch (by omega), hi]
  rw [wrapped_sound dim control slot innerScratch multiply hsi (by omega) hb wb wb'
    _ hz1 hi1]
  have ho2 : controlled control (Gate.applyNat multiply)
      (controlled control (Gate.applyNat adapter) f) outerScratch = false := by
    rw [controlled_above control multiply _ outerScratch (by omega),
      controlled_above control adapter f outerScratch (by omega), ho]
  rw [applyNat_ctrlAnc1 control outerScratch adapter _ hco (by omega)
    (gate_avoids_above control adapter wa') (gate_ops_of_wellTyped adapter ha) ho2]
  change controlled control (Gate.applyNat adapter)
    (controlled control (Gate.applyNat multiply)
      (controlled control (Gate.applyNat adapter) f)) = _
  rw [controlled_seq control (Gate.applyNat adapter) (Gate.applyNat multiply)
    (fun f => FormalRV.Descent.applyNat_above adapter f control wa')]
  rw [controlled_seq control (fun f => Gate.applyNat multiply (Gate.applyNat adapter f))
    (Gate.applyNat adapter) (fun f => by
      change Gate.applyNat multiply (Gate.applyNat adapter f) control = f control
      rw [FormalRV.Descent.applyNat_above multiply _ control wb',
        FormalRV.Descent.applyNat_above adapter f control wa'])]
  rfl

theorem implemented_wellTyped (dim control outerScratch slot innerScratch : Nat)
    (adapter multiply : Gate)
    (hsi : slot < innerScratch) (hic : innerScratch < control) (hco : control < outerScratch)
    (hod : outerScratch < dim)
    (ha : Gate.WellTyped dim adapter) (hb : Gate.WellTyped dim multiply)
    (wa : width adapter ≤ slot) (wb : width multiply ≤ slot) :
    Gate.WellTyped dim (implemented control outerScratch slot innerScratch adapter multiply) := by
  have hc := controlled_wellTyped hco hod adapter ha (by omega)
  exact ⟨hc, wrapped_wellTyped dim control slot innerScratch multiply
    (by omega) hsi (by omega) (by omega) hb wb, hc⟩

open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.WorkBand
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open Matrix

/-- The MCP copy/shift layout preserves coherent control, including off-diagonal terms. -/
theorem implemented_quantum (dim control outerScratch slot innerScratch : Nat)
    (adapter multiply : Gate) (Ccontrol : BaseCom dim)
    (hsi : slot < innerScratch) (hic : innerScratch < control) (hco : control < outerScratch)
    (hod : outerScratch < dim)
    (ha : Gate.WellTyped dim adapter) (hb : Gate.WellTyped dim multiply)
    (wa : width adapter ≤ slot) (wb : width multiply ≤ slot)
    (compiled : Com.control? control (gateCom dim (.seq adapter (.seq multiply adapter))) =
      some Ccontrol)
    (f f' : Nat → Bool) (hz : f slot = false) (hz' : f' slot = false)
    (hi : f innerScratch = false) (hi' : f' innerScratch = false)
    (ho : f outerScratch = false) (ho' : f' outerScratch = false) :
    c_eval (gateCom dim (implemented control outerScratch slot innerScratch adapter multiply))
      (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
        c_eval Ccontrol (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  have ht := implemented_wellTyped dim control outerScratch slot innerScratch adapter multiply
    hsi hic hco hod ha hb wa wb
  have hg : Gate.WellTyped dim (.seq adapter (.seq multiply adapter)) := ⟨ha, hb, ha⟩
  have source := (outerRelabel_control? _ Ccontrol
    (Gate.applyNat (.seq adapter (.seq multiply adapter))) (by omega) compiled
    (leafWT_gateCom _ hg) (relabels_gateCom _ hg)).1
  rw [outerRelabel_gateCom _ ht, source,
    implemented_sound dim control outerScratch slot innerScratch adapter multiply
      hsi hic hco ha hb wa wb f hz hi ho,
    implemented_sound dim control outerScratch slot innerScratch adapter multiply
      hsi hic hco ha hb wa wb f' hz' hi' ho']
  rfl

#verify_clean implemented_sound
#verify_clean implemented_wellTyped
#verify_clean implemented_quantum

#verify_clean within_bound
#verify_clean controlled_above
#verify_clean wrapped_sound
#verify_clean wrapped_wellTyped
#verify_clean controlled_seq
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCP

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCP
open FormalRV.Framework FormalRV.BQAlgo FormalRV.Descent.CtrlElim
open FormalRV.Shor.Program.GateLang
open FormalRV.Resource (width)
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParamSpec.CorpusShorRow.WireA (ctrlGateCom)
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed (gateShift_add)

theorem width_of_wellTyped (dim : Nat) (g : Gate) (h : Gate.WellTyped dim g) :
    width g ≤ dim := by
  induction g <;> simp_all [Gate.WellTyped, width]

theorem control_above (dim control : Nat) (g : Gate) (h : width g ≤ control) :
    Com.control? control (gateCom dim g) = some (ctrlGateCom dim control g) := by
  induction g with
  | I => rfl
  | X q =>
      apply Com.control?_embedU_of_not_mem
      simp only [BaseUCom.X, UCom.support_app1, List.mem_singleton]
      simp only [width] at h
      omega
  | CX a b =>
      apply Com.control?_embedU_of_not_mem
      simp only [BaseUCom.CNOT, UCom.support_app2, List.mem_cons, List.not_mem_nil, or_false]
      simp only [width] at h
      omega
  | CCX a b t =>
      apply Com.control?_embedU_of_not_mem
      intro hm
      rcases FormalRV.Framework.mem_support_CCX a b t control hm with hc | hc | hc <;>
        simp only [width] at h <;> omega
  | seq g k ihg ihk =>
      apply Com.control?_useq
      · exact ihg (by simp only [width, Nat.max_le] at h; exact h.1)
      · exact ihk (by simp only [width, Nat.max_le] at h; exact h.2)

theorem shifted_wellTyped (off dim : Nat) (g : Gate) (h : Gate.WellTyped dim g) :
    Gate.WellTyped (off + dim) (gateShift off g) := by
  exact FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_gateShift g dim off h

theorem shift_control (off control scratch : Nat) (g : Gate) :
    gateShift off (ctrlAnc1 control scratch g) =
      ctrlAnc1 (off + control) (off + scratch) (gateShift off g) := by
  induction g <;> simp_all [gateShift, ctrlAnc1]

theorem shift_implemented (off control outerScratch slot innerScratch : Nat)
    (adapter multiply : Gate) :
    gateShift off (implemented control outerScratch slot innerScratch adapter multiply) =
      implemented (off + control) (off + outerScratch) (off + slot) (off + innerScratch)
        (gateShift off adapter) (gateShift off multiply) := by
  simp only [implemented, wrapped, gateShift, shift_control]

#verify_clean width_of_wellTyped
#verify_clean control_above
#verify_clean shifted_wellTyped
#verify_clean shift_control
#verify_clean shift_implemented
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCP
