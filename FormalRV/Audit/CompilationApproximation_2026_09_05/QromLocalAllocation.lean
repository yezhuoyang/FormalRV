import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput
import FormalRV.QParamSpecPPM.RecordAllocationCapsule

/-! Allocation capsules for the independently scoped blocks of the saved Lookup gadget.
The private counts include preparation resets. Every capsule checks the actual allocator
with arbitrary placement, incoming counter, and incoming record bindings. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAllocation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ClosedScopeSpine QromTargetSpine QromTargetParameters RecordAllocationCapsule

theorem front_capsule (σ : List (String × GExpr)) (base : GExpr) :
    Capsule (prefixResult σ base).1 63 := by
  constructor
  · qppm_kernel_rfl
  · intro env ae; qppm_kernel_rfl
  · intro start hs; qppm_kernel_rfl
  · intro ab mb ma off start cm; qppm_kernel_rfl

theorem middle_capsule (σ : List (String × GExpr)) (base : GExpr) :
    Capsule (middleResult σ base).1 9 := by
  constructor
  · qppm_kernel_rfl
  · intro env ae; qppm_kernel_rfl
  · intro start hs; qppm_kernel_rfl
  · intro ab mb ma off start cm; qppm_kernel_rfl

theorem suffix_capsule (σ : List (String × GExpr)) (base : GExpr) :
    Capsule (suffixResult σ base).1 45 := by
  constructor
  · qppm_kernel_rfl
  · intro env ae; qppm_kernel_rfl
  · intro start hs; qppm_kernel_rfl
  · intro ab mb ma off start cm; qppm_kernel_rfl

theorem leaf_capsule (p : Parameters) (base : GExpr) :
    Capsule (leafResult p base).1 9 := by
  constructor
  · qppm_kernel_rfl
  · intro env ae; qppm_kernel_rfl
  · intro start hs; qppm_kernel_rfl
  · intro ab mb ma off start cm; qppm_kernel_rfl

theorem leaf_layout (p : Parameters) (base start : GExpr) :
    AllocatorRecordLayout.check start (leafResult p base).1 = true := by qppm_kernel_rfl

theorem node_capsule (gs : PPMGadgetEnv) (f : Nat) (hf : 256 ≤ f)
    (σ : List (String × GExpr)) (base n1 n2 : GExpr) (out1 out2 : QParamPPMAST)
    (n m : Nat)
    (h1 : ClosedBranchScoping.inlineAt gs (f+18) (advance base 21) []
      (parts.first.substEWithAvoid [] σ) = some (out1,n1,[]))
    (h2 : ClosedBranchScoping.inlineAt gs f (advance n1 3) []
      (parts.second.substEWithAvoid [] σ) = some (out2,n2,[]))
    (c1 : Capsule out1 n) (c2 : Capsule out2 m) :
    ∃ out, ClosedBranchScoping.inlineAt gs (f+93) base [] (node σ) =
      some (out,advance n2 15,[]) ∧ Capsule out (63+n+9+m+45) := by
  obtain ⟨ctx,ho⟩ := QromTargetOutput.node_output gs f hf σ base n1 n2 out1 out2 h1 h2
  have cf : Capsule (plug ctx.fs .nop) 63 := by
    rw [← ctx.front_pin]
    exact front_capsule σ base
  have cm : Capsule (plug ctx.ms .nop) 9 := by
    rw [← ctx.middle_pin]
    exact middle_capsule σ n1
  have co := splice ctx.fs _ cf (RecordAllocationCapsule.app c1
    (splice ctx.ms _ cm (RecordAllocationCapsule.app c2 (suffix_capsule σ n2))))
  exact ⟨ctx.fill out1 out2 n2, ho,
    by simpa only [QromTargetOutput.Context.fill, Nat.add_assoc] using co⟩

theorem loop_capsule (gs : PPMGadgetEnv) (extra : Nat) (p : Parameters) (base : GExpr)
    (hb : closedE base = true) :
    ∃ out, ClosedBranchScoping.inlineAt gs (extra+257) base []
      (parts.leaf.substEWithAvoid [] p.sigma) = some (out,leafEnd p base,[]) ∧
      Capsule out (9*p.width.1.eval [] []) := by
  refine ⟨QromTargetOutput.leafOutput p base, QromTargetOutput.leaf_output gs extra p base hb, ?_⟩
  simpa only [QromTargetOutput.leafOutput, nexpr_eval, Nat.sub_zero, Nat.mul_comm] using
    RecordAllocationCapsule.loop "j" (.lit 0) p.width.1 rfl p.width.2
      (leaf_capsule p (QromTargetOutput.leafInside base))
      (leaf_layout p (QromTargetOutput.leafInside base))

#verify_clean front_capsule
#verify_clean middle_capsule
#verify_clean suffix_capsule
#verify_clean leaf_capsule
#verify_clean leaf_layout
#verify_clean node_capsule
#verify_clean loop_capsule

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAllocation
