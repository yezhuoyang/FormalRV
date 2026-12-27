import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4LawNumeric

/-!
# Fourth-loop table clauses at the rebased callee context

Every fourth-loop table clause is transferred to the rebased callee context. The lookup values are the
context's tables (`T.At c`); `0 < trunc` is read off the comparison clause (`trunc_pos_of_requires`), since
the arithmetic guard `Mtrunc(modN, shT) ≤ trunc` alone does not imply it. `step_laws_of_loop`,
`step_requires_of_loop` and `step_requires_at_amplitude` give the step's `requires` at every amplitude.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LoopAdmission

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gL4StepReq gL4Req)
open HoareLoop4StepCells (fuel)
open HoareLoop4Admission (LoopGuard StepGuard stepValues stepCtx step_values)
open HoareLoop4LawNumeric
open HoareDlogTables (Tables)

theorem guard_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires) : LoopGuard v :=
  ((HoareLoop4Admission.loop_guard_iff (fuel F v - 1) c v hv).mp (by
    rwa [show fuel F v - 1 + 1 = fuel F v by unfold fuel; omega])).2

/-- The target context may have a new amplitude environment. Only the source variables and
the two actual table arrays determine these clauses. -/
theorem step_laws_of_loop (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires)
    (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (T : Tables) (hT : T.At c)
    (j : Nat) (hj : j < v "W4") (a : Nat) (cc : Ctx)
    (hc : ∀ s, cc.lookupVar s = (stepValues v j a s : ℂ))
    (hct : ∀ n, cc.lookupArr "Tanf" n = (tanf n : ℂ))
    (hcb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (hcT : T.At cc) :
    SProp'.holds gDefs (fuel F v) cc HoareLoop4Admission.stepLaw := by
  have hg := guard_of_requires F c v hv hr
  have h730 := hg.2.2.2.2.2.1
  have htl := hg.2.2.2.1
  have hfuel : fuel F v - 1 + 1 = fuel F v := by unfold fuel; omega
  have hW : j < toN (SExpr.evalF gDefs (fuel F v) c (.var "W4")) := by
    rwa [valN_toN (valN_var _ _ _ _ _ (hv "W4"))]
  rw [HoareLoop4Admission.loop_requires_split, loop_shape] at hr
  have hmain := hr.1.1 j hW
  have hvent := hr.1.2.1 j hW
  have hcmp := hr.1.2.2 j hW
  let cj := c.withVar "j" (j : ℂ)
  let vj := Symbolic.Env.update v "j" j
  have hvj := bind_values c v hv "j" j
  have nmain : LookupNumeric T true false vj tanf :=
    (lookup_iff F cj vj hvj true false tanf ht T hT h730 htl).mp hmain
  have nvent : VentNumeric true vj tanf tb :=
    (vent_iff (fuel F v - 1) cj vj hvj true tanf tb ht hb).mp (by rwa [hfuel])
  have ncmp : LookupNumeric T true true vj tanf :=
    (lookup_iff F cj vj hvj true true tanf ht T hT h730 htl).mp hcmp
  rw [step_shape]
  refine ⟨?_, ?_, ?_⟩
  · exact (lookup_iff F cc (stepValues v j a) hc false false tanf hct T hcT h730 htl).mpr nmain
  · rw [← hfuel]
    exact (vent_iff (fuel F v - 1) cc (stepValues v j a) hc false tanf tb hct hcb).mpr nvent
  · exact (lookup_iff F cc (stepValues v j a) hc false true tanf hct T hcT h730 htl).mpr ncmp

theorem step_requires_at (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires)
    (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (T : Tables) (hT : T.At c)
    (j : Nat) (hj : j < v "W4") (a : Nat) (ha : a < v "trunc") (cc : Ctx)
    (hc : ∀ s, cc.lookupVar s = (stepValues v j a s : ℂ))
    (hct : ∀ n, cc.lookupArr "Tanf" n = (tanf n : ℂ))
    (hcb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (hcT : T.At cc) :
    SProp'.holds gDefs (fuel F v) cc gL4StepReq.requires := by
  have hg := guard_of_requires F c v hv hr
  have hs := HoareLoop4Admission.step_guard_of_loop v j a hg hj ha
  have hfuel : fuel F v - 1 + 1 = fuel F v := by unfold fuel; omega
  rw [HoareLoop4Admission.step_requires_split]
  refine ⟨step_laws_of_loop F c v hv hr tanf tb ht hb T hT j hj a cc hc hct hcb hcT, ?_⟩
  rw [← hfuel]
  exact (HoareLoop4Admission.step_arith_iff (fuel F v - 1) cc (stepValues v j a) hc).mpr hs

theorem step_requires_of_loop (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires)
    (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (T : Tables) (hT : T.At c)
    (j : Nat) (hj : j < v "W4") (a : Nat) (ha : a < v "trunc") :
    SProp'.holds gDefs (fuel F v) (stepCtx c v j a) gL4StepReq.requires :=
  step_requires_at F c v hv hr tanf tb ht hb T hT j hj a ha _ (step_values c v j a hv) ht hb hT

theorem step_requires_at_amplitude (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires)
    (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (T : Tables) (hT : T.At c)
    (j : Nat) (hj : j < v "W4") (a : Nat) (ha : a < v "trunc") (α : Nat → ℂ) :
    SProp'.holds gDefs (fuel F v)
      (HoareLoop1Contract.ampCtx (stepCtx c v j a) (stepValues v j a) α) gL4StepReq.requires :=
  step_requires_at F c v hv hr tanf tb ht hb T hT j hj a ha _
    (HoareLoop1Contract.ampCtx_values _ _ (step_values c v j a hv) α) ht hb hT

/-- `0 < trunc` from the loop's own comparison clause at window `0` (the arithmetic guard
`Mtrunc(modN, shT) ≤ trunc` alone does not give it). -/
theorem trunc_pos_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4Req.requires)
    (tanf : Nat → Nat) (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (T : Tables) (hT : T.At c) : 0 < v "trunc" := by
  have hg := guard_of_requires F c v hv hr
  have h730 := hg.2.2.2.2.2.1
  have htl := hg.2.2.2.1
  have hW : 0 < v "W4" := by
    have he := hg.2.2.1
    rcases Nat.eq_zero_or_pos (v "W4") with h0 | h0
    · rw [h0, Nat.zero_mul] at he; omega
    · exact h0
  have hW' : 0 < toN (SExpr.evalF gDefs (fuel F v) c (.var "W4")) := by
    rwa [valN_toN (valN_var _ _ _ _ _ (hv "W4"))]
  rw [HoareLoop4Admission.loop_requires_split, loop_shape] at hr
  have hcmp := hr.1.2.2 0 hW'
  have hvj := bind_values c v hv "j" 0
  have ncmp : LookupNumeric T true true (Symbolic.Env.update v "j" 0) tanf :=
    (lookup_iff F (c.withVar "j" ((0 : Nat) : ℂ)) (Symbolic.Env.update v "j" 0) hvj true true tanf ht T hT
      h730 htl).mp hcmp
  have hpos := trunc_pos_of_comparison T true (Symbolic.Env.update v "j" 0) tanf ncmp
  simpa [Symbolic.Env.update] using! hpos

#verify_clean guard_of_requires
#verify_clean step_laws_of_loop
#verify_clean step_requires_at
#verify_clean step_requires_of_loop
#verify_clean step_requires_at_amplitude
#verify_clean trunc_pos_of_requires

end FormalRV.Audit.Gidney2025.HoareLoop4LoopAdmission
