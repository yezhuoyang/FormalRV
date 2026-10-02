import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromData
import FormalRV.QParamSpecPPM.SourceWriteSupport

/-! All-depth source write support for the independently parsed lookup gadget. This is a
compiler side condition: it proves which earlier classical records survive recursive calls,
without proving the lookup algorithm or assuming a quantum theorem for its compiled body. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSupport

open FormalRV.Shor.Program.GateLang FormalRV.QParamSpecPPM
open SourceWriteSupport ClosedQromData

structure Parameters where
  width : Nat
  addr : Nat
  anc : Nat
  pos : Nat
  stride : Nat
  segLen : Nat
  segStride : Nat
  ctl : Nat
  base : Nat
  tableOff : Nat
  cb : Nat

def args (d : Nat) (p : Parameters) : List GExpr :=
  [d, p.width, p.addr, p.anc, p.pos, p.stride, p.segLen, p.segStride,
    p.ctl, p.base, p.tableOff, p.cb].map GExpr.lit

def body (d : Nat) (p : Parameters) : Circ :=
  lookup_source.body.substE (lookup_source.params.zip (args d p))

def allowed (D cb d : Nat) (w : Nat) : Prop := w < D ∨ cb ≤ w ∧ w < cb + (2^d-1)

def Fits (D d : Nat) (p : Parameters) : Prop :=
  p.addr+d ≤ D ∧ p.anc+d ≤ D ∧ p.ctl < D ∧
    ∀ j < p.width,
      p.pos + p.segStride*((p.width-1-j)/p.segLen) +
        p.stride*((p.width-1-j)%p.segLen) < D

theorem body_supported (gs : GadgetEnv)
    (hfound : gs.find lookup_source.name = some lookup_source) (d sf dim D : Nat)
    (p : Parameters) (env : VarEnv) (ae : ArrEnv)
    (hf : 16*d+16 ≤ sf) (hp : Fits D d p) :
    Supported gs sf ae dim env 0 (body d p) (allowed D p.cb d) := by
  induction d generalizing sf p env with
  | zero =>
    obtain ⟨sf, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sf ≠ 0)
    apply Supported.ite
    change Supported _ sf _ _ _ _ (if false then _ else _) _
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨sf, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sf ≠ 0)
    apply Supported.forRange
    intro j hj
    obtain ⟨sf, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sf ≠ 0)
    apply Supported.ite
    split
    · obtain ⟨sf, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sf ≠ 0)
      apply cx
      · apply Or.inl
        simpa [args, lookup_source, FormalRV.Symbolic.NExpr.subst, nexpr_eval] using hp.2.2.1
      · apply Or.inl
        have hj' : j < p.width := by simpa [args, lookup_source, FormalRV.Symbolic.NExpr.subst, nexpr_eval] using hj
        simpa [args, lookup_source, FormalRV.Symbolic.NExpr.subst, nexpr_eval] using hp.2.2.2 j hj'
    · obtain ⟨sf, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sf ≠ 0)
      exact skip
  | succ d ih =>
    obtain ⟨sf, rfl⟩ : ∃ f, sf = f+16 := ⟨sf-16, by omega⟩
    apply Supported.ite
    change Supported _ (sf+15) _ _ _ _ (if (d+1 != 0) then _ else _) _
    simp only [Nat.add_one_ne_zero, bne_iff_ne, ne_eq, not_false_eq_true, if_true]
    repeat' first
    | apply Supported.seq
    | apply Supported.cif
    | apply ccx
    | apply cx
    | apply h
    | apply x
    | apply SourceWriteSupport.measure
    all_goals try (
      apply Or.inl
      simp [args, lookup_source, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
      have := hp.1
      have := hp.2.1
      have := hp.2.2.1
      omega)
    all_goals try (
      apply Or.inr
      have hpow : 0 < 2^d := by positivity
      simp [args, lookup_source, FormalRV.Symbolic.NExpr.subst, nexpr_eval, pow_succ]
      omega)
    · apply Supported.call_id _ _ lookup_source hfound rfl rfl
      change Supported _ (sf+12) _ _ _ _
        (body d {p with ctl := p.anc+d, base := p.base+2^d}) _
      apply (ih (sf+12) {p with ctl := p.anc+d, base := p.base+2^d} env (by omega) ?_).mono
      · intro w hw
        have hpow : 0 < 2^d := by positivity
        simp only [allowed, pow_succ] at hw ⊢
        omega
      · dsimp only [Fits]
        exact ⟨by have := hp.1; omega, by have := hp.2.1; omega,
          by have := hp.2.1; omega, hp.2.2.2⟩
    · apply Supported.call_id _ _ lookup_source hfound rfl rfl
      change Supported _ (sf+10) _ _ _ _
        (body d {p with ctl := p.anc+d, cb := p.cb+2^d-1}) _
      apply (ih (sf+10) {p with ctl := p.anc+d, cb := p.cb+2^d-1} env (by omega) ?_).mono
      · intro w hw
        have hpow : 0 < 2^d := by positivity
        simp only [allowed, pow_succ] at hw ⊢
        omega
      · dsimp only [Fits]
        exact ⟨by have := hp.1; omega, by have := hp.2.1; omega,
          by have := hp.2.1; omega, hp.2.2.2⟩

#verify_clean body_supported

theorem call_supported (gs : GadgetEnv)
    (hfound : gs.find lookup_source.name = some lookup_source) (d sf dim D : Nat)
    (p : Parameters) (env : VarEnv) (ae : ArrEnv) (actual : List GExpr)
    (hargs : actual.map (fun e ↦ GExpr.lit (e.eval env ae)) = args d p)
    (hf : 16*d+17 ≤ sf) (hp : Fits D d p) :
    Supported gs sf ae dim env 0 (.call lookup_source.name actual MapExpr.idM)
      (allowed D p.cb d) := by
  obtain ⟨sf, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sf ≠ 0)
  apply Supported.call_id _ _ lookup_source hfound rfl
  · have he := congrArg List.length hargs
    simpa [args, lookup_source] using he
  · rw [hargs]
    exact body_supported gs hfound d sf dim D p env ae (by omega) hp

theorem previous_records (gs : GadgetEnv)
    (hfound : gs.find lookup_source.name = some lookup_source) (d sf dim D : Nat)
    (p : Parameters) (env : VarEnv) (ae : ArrEnv) (actual : List GExpr)
    (hargs : actual.map (fun e ↦ GExpr.lit (e.eval env ae)) = args d p)
    (hf : 16*d+17 ≤ sf) (hp : Fits D d p) (r : Nat) (hD : D ≤ r) (hr : r < p.cb) :
    ClassicalRead.ReadOnly r (ScopedProductionCore.sourceCommand gs sf ae dim env 0
      (.call lookup_source.name actual MapExpr.idM)) :=
  (call_supported gs hfound d sf dim D p env ae actual hargs hf hp).readOnly r
    (by simp only [allowed]; omega)

theorem following_records (gs : GadgetEnv)
    (hfound : gs.find lookup_source.name = some lookup_source) (d sf dim D : Nat)
    (p : Parameters) (env : VarEnv) (ae : ArrEnv) (actual : List GExpr)
    (hargs : actual.map (fun e ↦ GExpr.lit (e.eval env ae)) = args d p)
    (hf : 16*d+17 ≤ sf) (hp : Fits D d p) (r : Nat) (hD : D ≤ r)
    (hr : p.cb+(2^d-1) ≤ r) :
    ClassicalRead.ReadOnly r (ScopedProductionCore.sourceCommand gs sf ae dim env 0
      (.call lookup_source.name actual MapExpr.idM)) :=
  (call_supported gs hfound d sf dim D p env ae actual hargs hf hp).readOnly r
    (by simp only [allowed]; omega)

#verify_clean call_supported
#verify_clean previous_records
#verify_clean following_records

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSupport
