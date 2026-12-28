import FormalRV.Compile.Passes.CallScope
import FormalRV.Compile.Passes.Select.SelectLayout
import FormalRV.Verifier.ProofGate

/-!
# Dynamic versus static scope, for the layout leaf semantics

The congruence of the leaves and the two scope theorems for the layout leaf semantics
`Select.vLeafL N dc lw`: `veval_congr` (a run depends only on the names the program mentions and
those read below it) and `called_static` (a closed callee runs the same from the dynamic context as
from the static one).  The free names, `VClosed`, `Visible`, `CtxAgree` and the patterns' names are
those of `CallScope`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Symbolic (ScalarEnv NExpr)
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Select

/-! ## §3. The leaves read only their own names -/

variable {N : PLayout} {dataCapacity logicalWidth : Nat}

theorem vWord_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) (o : Operand)
    (ho : ∀ x ∈ o.fv, x ∈ xs) :
    vWordL N dataCapacity logicalWidth c1 o = vWordL N dataCapacity logicalWidth c2 o := by
  cases o with
  | data f =>
      simp only [vWordL, h.eval (e := f.patch) (fun x hx ↦ ho x (by simp [Operand.fv, hx])),
        h.eval (e := f.logical) (fun x hx ↦ ho x (by simp [Operand.fv, hx]))]
  | port e kind => simp only [vWordL, h.eval (e := e) (fun x hx ↦ ho x (by simp [Operand.fv, hx]))]

theorem vWords_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) :
    ∀ (ops : List Operand), (∀ x ∈ opsFv ops, x ∈ xs) →
      vWordsL N dataCapacity logicalWidth c1 ops = vWordsL N dataCapacity logicalWidth c2 ops
  | [], _ => rfl
  | o :: ops, ho => by
      have hsub : ∀ x ∈ opsFv ops, x ∈ opsFv (o :: ops) := fun x hx ↦ by
        simp only [opsFv, List.flatMap_cons, List.mem_append] at hx ⊢
        exact Or.inr hx
      have h1 := vWord_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h o (fun x hx ↦ ho x (by simp [opsFv, hx]))
      have h2 := vWords_congr h ops (fun x hx ↦ ho x (hsub x hx))
      simp only [vWordsL] at h2 ⊢
      rw [List.mapM_cons, List.mapM_cons, h1, h2]

theorem vBase_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) (l : VLeaf)
    (hl : ∀ x ∈ l.fv, x ∈ xs) :
    vBaseL N dataCapacity logicalWidth c1 l = vBaseL N dataCapacity logicalWidth c2 l := by
  funext s
  cases l with
  | measure ops dst =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := dst.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vBaseL, hw, hd]
  | prepare sp slot =>
      have hd := h.eval (e := slot) (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vBaseL, hd]
  | frame ops =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h ops (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vBaseL, vFrameL, hw]
  | condFrame site ops =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := site.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vBaseL, vFrameL, hw, hd]
  | rotate => rfl
  | readout => rfl
  | fused => rfl
  | fusedH => rfl
  | hadamard => rfl
  | fusedPair => rfl
  | ccz => rfl
  | toffoli => rfl

theorem runBase_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) :
    ∀ ls : List VLeaf, (∀ l ∈ ls, ∀ x ∈ l.fv, x ∈ xs) →
      runBaseL N dataCapacity logicalWidth c1 ls = runBaseL N dataCapacity logicalWidth c2 ls
  | [], _ => rfl
  | l :: ls, hl => by
      funext s
      simp only [runBaseL]
      rw [vBase_congr h l (hl l (List.mem_cons_self ..)),
        runBase_congr h ls (fun l' hl' ↦ hl l' (List.mem_cons_of_mem _ hl'))]

theorem runGItems_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) :
    ∀ items : List GItem, (∀ it ∈ items, ∀ x ∈ it.fv, x ∈ xs) →
      runGItemsL N dataCapacity logicalWidth c1 items = runGItemsL N dataCapacity logicalWidth
      c2 items
  | [], _ => rfl
  | .leaf l :: rest, hl => by
      funext s
      simp only [runGItemsL]
      rw [vBase_congr h l (fun x hx ↦ hl _ (List.mem_cons_self ..) x hx),
        runGItems_congr h rest (fun it hit ↦ hl it (List.mem_cons_of_mem _ hit))]
  | .guard site ls :: rest, hl => by
      funext s
      have hs := hl _ (List.mem_cons_self ..)
      have he := h.eval (e := site.idx) (fun x hx ↦ hs x (by simp [GItem.fv, hx]))
      simp only [runGItemsL]
      rw [he, runBase_congr h ls (fun l hl' x hx ↦ hs x (by
          simp only [GItem.fv, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨l, hl', hx⟩)),
        runGItems_congr h rest (fun it hit ↦ hl it (List.mem_cons_of_mem _ hit))]

theorem vLeaf_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) (l : VLeaf)
    (hl : ∀ x ∈ l.fv, x ∈ xs) :
    vLeafL N dataCapacity logicalWidth c1 l = vLeafL N dataCapacity logicalWidth c2 l := by
  funext s
  cases l with
  | measure ops dst =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := dst.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeafL, hw, hd]
  | prepare sp slot =>
      have hd := h.eval (e := slot) (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vLeafL, hd]
  | rotate ng axis exp magic al ah cl ch =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h axis (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := exp) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeafL, hw, hd]
  | frame ops =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h ops (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vLeafL, vFrameL, hw]
  | condFrame site ops =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := site.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeafL, vFrameL, hw, hd]
  | readout slot kind dst =>
      have hw := vWords_congr (N := N) (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        h [.port slot kind] (fun x hx ↦ hl x (by
          simp only [opsFv, Operand.fv, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
          simp [VLeaf.fv, hx]))
      have hd := h.eval (e := dst.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeafL, hw, hd]
  | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      simp only [vLeafL]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (fusedLeaves_fv g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅
        l hl' x hx))]
  | fusedH c t h₁ p h₂ =>
      simp only [vLeafL]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (fusedHLeaves_fv c t h₁ p h₂ l hl' x hx))]
  | hadamard q xFirst h' =>
      simp only [vLeafL]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (hadLeaves_fv q xFirst h' l hl' x hx))]
  | fusedPair c t u p a₃ r₆ r₇ =>
      simp only [vLeafL]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (pairLeaves_fv c t u p a₃ r₆ r₇ l hl' x hx))]
  | ccz a b c us ns =>
      simp only [vLeafL]
      rw [runGItems_congr h _ (fun it hit x hx ↦ hl x (cczGItems_fv a b c us ns it hit x hx))]
  | toffoli a b t pre x₁ us ns x₂ post =>
      simp only [vLeafL]
      rw [runGItems_congr h _ (fun it hit x hx ↦
        hl x (toffGItems_fv a b t pre x₁ us ns x₂ post it hit x hx))]

/-! ## §4. Runs read only their own names -/

/-- **Structural congruence**, for call algebras that read only their arguments and what
the callee's cone reads. -/
theorem vevalBody_congr (R : String → List String)
    (call1 call2 : VCallAlgebra (Density logicalWidth))
    (hcall : ∀ c1 c2 g args base, CtxAgree (args.flatMap (·.freeVars []) ++ base.freeVars [] ++ R g)
      c1 c2 → call1 c1 g args base = call2 c2 g args base) :
    ∀ (v : VProg) (c1 c2 : VContext), CtxAgree (vfv v ++ vbelow R v) c1 c2 →
      vevalBody (vLeafL N dataCapacity logicalWidth) call1 c1 v =
        vevalBody (vLeafL N dataCapacity logicalWidth) call2 c2 v
  | .skip, _, _, _ => rfl
  | .leaf l, c1, c2, h => by
      funext s
      exact congrFun (vLeaf_congr h l (fun x hx ↦ by simp [vfv, hx])) s
  | .seq a b, c1, c2, h => by
      funext s
      have ha := vevalBody_congr R call1 call2 hcall a c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append,
        List.mem_append] at hx ⊢; tauto))
      have hb := vevalBody_congr R call1 call2 hcall b c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append,
        List.mem_append] at hx ⊢; tauto))
      simp only [vevalBody, ha, hb]
  | .forRange v lo hi b, c1, c2, h => by
      funext s
      have hlo := h.eval (e := lo) (fun x hx ↦ by simp [vfv, hx])
      have hhi := h.eval (e := hi) (fun x hx ↦ by simp [vfv, hx])
      simp only [vevalBody, hlo, hhi]
      congr 1
      funext i
      exact vevalBody_congr R call1 call2 hcall b _ _ (h.bind v _ _ (fun x hx hv ↦ by
        simp only [List.mem_append, vfv, vbelow, vcalls, List.mem_filter, bne_iff_ne, ne_eq] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (Or.inr ⟨hx, hv⟩)
        · exact Or.inr hx))
  | .forDown v hi b, c1, c2, h => by
      funext s
      have hhi := h.eval (e := hi) (fun x hx ↦ by simp [vfv, hx])
      simp only [vevalBody, hhi]
      congr 1
      funext i
      exact vevalBody_congr R call1 call2 hcall b _ _ (h.bind v _ _ (fun x hx hv ↦ by
        simp only [List.mem_append, vfv, vbelow, vcalls, List.mem_filter, bne_iff_ne, ne_eq] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (Or.inr ⟨hx, hv⟩)
        · exact Or.inr hx))
  | .ite p a b, c1, c2, h => by
      funext s
      have hp := h.pred (p := p) (fun x hx ↦ by simp [vfv, hx])
      have ha := vevalBody_congr R call1 call2 hcall a c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append,
        List.mem_append] at hx ⊢; tauto))
      have hb := vevalBody_congr R call1 call2 hcall b c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append,
        List.mem_append] at hx ⊢; tauto))
      simp only [vevalBody, hp, ha, hb]
  | .guard site b, c1, c2, h => by
      funext s
      have hs := h.eval (e := site.idx) (fun x hx ↦ by simp [vfv, hx])
      have hb := vevalBody_congr R call1 call2 hcall b c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.mem_append] at hx ⊢; tauto))
      simp only [vevalBody, hs, hb]
  | .call g args base, c1, c2, h => by
      funext s
      exact congrFun (hcall c1 c2 g args base (h.mono (fun x hx ↦ by
        simp only [vfv, vbelow_call, List.mem_append] at hx ⊢; tauto))) s

/-- **Congruence of runs**, for a read map covering the gadgets. -/
theorem veval_congr (R : String → List String) {vgs : List VGadget} (hclosed : VClosed R vgs) :
    ∀ (n : Nat) (v : VProg) (c1 c2 : VContext), CtxAgree (vfv v ++ vbelow R v) c1 c2 →
      veval (vLeafL N dataCapacity logicalWidth) vgs n c1 v =
        veval (vLeafL N dataCapacity logicalWidth) vgs n c2 v := by
  intro n
  induction n with
  | zero =>
      intro v c1 c2 h
      simp only [veval]
      exact vevalBody_congr R (fun _ name _ _ _ ↦ .error (.callFuel name))
        (fun _ name _ _ _ ↦ .error (.callFuel name)) (fun _ _ _ _ _ _ ↦ rfl) v c1 c2 h
  | succ n ih =>
      intro v c1 c2 h
      simp only [veval]
      apply vevalBody_congr R _ _ ?_ v c1 c2 h
      intro d1 d2 g args base hd
      funext s
      cases hf : vgs.find? (fun vg ↦ vg.name == g) with
      | none => simp only
      | some vg =>
          simp only
          have hname := find_name hf
          split
          · rename_i hlen
            exact congrFun (ih vg.body _ _ (called_agree R vg args base (hname ▸ hd)
              (hclosed vg (List.mem_of_find?_eq_some hf)) hlen)) s
          · rfl

/-! ## §5. The static callee context -/

/-- **A closed callee runs the same under dynamic and static scope**, from a caller that
still shows the globals its cone reads. -/
theorem called_static (R : String → List String) {vgs : List VGadget} (hclosed : VClosed R vgs)
    {vg : VGadget} (hvg : vg ∈ vgs) {P : VarEnv} {vctx : VContext}
    (hvis : Visible (R vg.name) P vctx)
    (args : List GExpr) (base : GExpr) (hlen : vg.params.length = args.length) (n : Nat) :
    veval (vLeafL N dataCapacity logicalWidth) vgs n (vctx.called vg args base) vg.body =
      veval (vLeafL N dataCapacity logicalWidth) vgs n (staticCtx P vctx vg args base) vg.body := by
  apply veval_congr R hclosed
  refine ⟨rfl, rfl, fun x hx hd ↦ ?_⟩
  have hkeys := zip_keys vg (args.map vctx.eval) (by simp [hlen])
  simp only [VContext.called, staticCtx]
  by_cases hk : x ∈ vg.params
  · exact get_append_key x _ _ _ (by rw [hkeys]; exact hk)
  · have hk' : x ∉ (vg.params.zip (args.map vctx.eval)).map Prod.fst := by rw [hkeys]; exact hk
    rw [get_append_notKey x _ _ hk', get_append_notKey x _ _ hk']
    apply hvis x ?_ hd
    rcases List.mem_append.mp hx with hx | hx
    · rcases (hclosed vg hvg).1 x hx with hp | hp | hp
      · exact absurd hp hk
      · exact absurd hp hd
      · exact hp
    · exact (hclosed vg hvg).2 x hx

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean vLeaf_congr
open FormalRV.Compile.Passes.LayoutM in
#verify_clean veval_congr
open FormalRV.Compile.Passes.LayoutM in
#verify_clean called_static
