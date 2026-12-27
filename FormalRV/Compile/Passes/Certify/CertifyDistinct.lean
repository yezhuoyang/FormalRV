import FormalRV.Compile.Passes.Certify.Certify
import FormalRV.Compile.Register.AddressedActionComplete

/-!
# The decided model obligation is monotone in its tests

`qokB_mono`: `qokB` (and `stmtB`, `qokBody`, `qcallB`) accepts a printed program under weaker tests
whenever it accepts it under stronger ones; `mem_addresses` reads the addresses of a target.
`CertifyDistinctM` and `CertifyDistinctSeg` use them to prove, once for every table of codes that
`checkCode` accepts, that a syntactic test on the target decides the model obligation.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State GroundFactor Delivery codeModel
  codeModel_laws enter)
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog Stmt)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.AddressedPauliMatrix (Address Density Placement address addresses
  interpret quantumCheck)
open FormalRV.Compile.CodeInterpretation (checkCode)
open FormalRV.Compile.TranslationValidation (factorsCommute)

/-! ## §1. Monotonicity of the decided obligations -/

section Mono

variable {lb₁ lb₂ : List GroundFactor → Bool} {db₁ db₂ : Delivery → String × Nat × Nat → Bool}

theorem stmtB_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true) (env : Env) :
    ∀ i : Stmt, stmtB lb₁ db₁ env i = true → stmtB lb₂ db₂ env i = true
  | .frame _, h => hl _ h
  | .condFrame _ _, h => hl _ h
  | .mergeOp _ _, h => hl _ h
  | .magic _ _ (some _), h => hd _ _ h
  | .magic _ _ none, _ => rfl
  | .prepState _ _, h => hd _ _ h
  | .alloc _ _, _ => rfl
  | .prepPlus _, _ => rfl
  | .request _, _ => rfl
  | .condMerge _ _ _, _ => rfl
  | .mergeBatch _, _ => rfl
  | .extract _ none, _ => rfl
  | .extract _ (some ⟨_, _, _, _, _, none⟩), _ => rfl
  | .extract _ (some ⟨_, _, _, _, _, some _⟩), h => by
      simp only [stmtB, List.all_eq_true] at h ⊢
      exact fun f hf ↦ hl _ (h f hf)
  | .split _, _ => rfl
  | .release, _ => rfl
  | .decode _ _, _ => rfl
  | .measLogical _ _, h => hl _ h
  | .ppmRot _, h => hl _ h
  | .storeSrc _ _ _, _ => rfl
  | .transversal _ _, _ => rfl

theorem qokBody_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true)
    {qcb₁ qcb₂ : Env → String → List IdxExpr → Bool}
    (hcall : ∀ env g args, qcb₁ env g args = true → qcb₂ env g args = true) :
    ∀ (q : Prog) (env : Env), qokBody lb₁ db₁ qcb₁ env q = true →
      qokBody lb₂ db₂ qcb₂ env q = true
  | .skip, _, _ => rfl
  | .stmt i, env, h => stmtB_mono hl hd env i h
  | .seq a b, env, h => by
      simp only [qokBody, Bool.and_eq_true] at h ⊢
      exact ⟨qokBody_mono hl hd hcall a env h.1, qokBody_mono hl hd hcall b env h.2⟩
  | .forRange v lo hi b, env, h => by
      simp only [qokBody, List.all_eq_true, List.mem_range] at h ⊢
      exact fun j hj ↦ qokBody_mono hl hd hcall b _ (h j hj)
  | .guard _ b, env, h => qokBody_mono hl hd hcall b env h
  | .call g args, env, h => hcall env g args h

theorem qcallB_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true) (qgs : List Gadget) :
    ∀ (n : Nat) (env : Env) (g : String) (args : List IdxExpr),
      qcallB lb₁ db₁ qgs n env g args = true → qcallB lb₂ db₂ qgs n env g args = true
  | 0, _, _, _, _ => rfl
  | n + 1, env, g, args, h => by
      cases hf : qgs.find? (fun h ↦ h.gname == g) with
      | none => simp only [qcallB, hf]
      | some qg =>
          cases he : enter env qg args with
          | none => simp only [qcallB, hf, he]
          | some callee =>
              simp only [qcallB, hf, he] at h ⊢
              exact qokBody_mono hl hd (qcallB_mono hl hd qgs n) qg.gbody callee h

/-- **`qokB` is monotone in its tests**: a program whose obligations the stronger tests accept
has them accepted by the weaker ones. -/
theorem qokB_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true) {qgs : List Gadget} {fuel : Nat} {env : Env}
    {body : Prog} (h : qokB lb₁ db₁ qgs fuel env body = true) :
    qokB lb₂ db₂ qgs fuel env body = true :=
  qokBody_mono hl hd (qcallB_mono hl hd qgs fuel) body env h

end Mono

/-! ## §2. The addresses of a target -/

theorem mem_addresses {t : List GroundFactor} {a : Address} (ha : a ∈ addresses t) :
    ∃ f ∈ t, address f = a := by
  simpa only [addresses, List.mem_eraseDups, List.mem_map] using! ha

#verify_clean qokB_mono

end FormalRV.Compile.Passes
