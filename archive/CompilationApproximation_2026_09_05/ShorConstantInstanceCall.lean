import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceLoop

/-! Checked constant-preparation instances at arbitrary caller operands and placement. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)

noncomputable def called (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      (.call "!ctl!prepConst" (args op) MapExpr.idM)
      (.call "!ctl!prepConst" (args op) MapExpr.idM) :=
  CitedPacketDraft.callWithEntryBodies (ShorControlledPrep.source_lookup .constant)
    (ShorControlledPrep.target_lookup .constant)
    (CitedPacketDraft.ofDraft (loop cap op dim D R M off site record hygiene))
    rfl rfl (source_pin op) (target_pin op site h hs)

def key (cap : Capacity) (op : Operands) (off site record : GExpr) : CitedBodyCatalog.Key :=
  ⟨cap.sf + 2, cap.tf + 2, site, record, cap.cmap, off, sourceLoop op, targetLoop op⟩

noncomputable def entry (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) :
    CitedBodyCatalog.Entry (context dim D R M) :=
  ⟨key cap op off site record,
    CitedPacketDraft.ofDraft (loop cap op dim D R M off site record hygiene)⟩

theorem key_pin (cap : Capacity) (op : Operands) (off site record : GExpr)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) :
    key cap op off site record = CitedBodyCatalog.request (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (ShorControlledPrep.gadget .constant)
      (ShorControlledPrep.targetGadget .constant) (args op) := by
  unfold key CitedBodyCatalog.request
  rw [← source_pin op, ← target_pin op site h hs]

theorem source_capture (op : Operands) (h : Hygiene op) :
    SourceScopedSubstitution.avoidsCheck (bindings op)
      (ShorControlledPrep.gadget .constant).body = true := by
  have hb := h op.bits (by simp [args])
  have ha := h op.base (by simp [args])
  have hv := h op.value (by simp [args])
  have hc := h op.control (by simp [args])
  have hx := h op.scratch (by simp [args])
  simp [SourceScopedSubstitution.avoidsCheck, bindings, args, ShorControlledPrep.gadget,
    Circ.loopBinders]
  exact ⟨fun _ mem eq ↦ hb (eq ▸ mem), fun _ mem eq ↦ ha (eq ▸ mem),
    fun _ mem eq ↦ hv (eq ▸ mem),
    fun _ mem eq ↦ hc (eq ▸ mem), fun _ mem eq ↦ hx (eq ▸ mem)⟩

#verify_clean called
#verify_clean entry
#verify_clean key_pin
#verify_clean source_capture

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
