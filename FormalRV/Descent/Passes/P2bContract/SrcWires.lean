import FormalRV.Descent.Passes.P2bContract.Program
import FormalRV.Descent.Passes.P2b.P2bSlots

/-!
# The wires a source execution names, from a walk of the source

`srcChk` walks the source at a parameter point (calls inlined, as `P2bSlots.wiresAt` does) and
returns every wire a gate, a measurement or a record names, refusing a gate whose wires are not
distinct and below `dim`.  `srcChk_sound`: if the source executes to `C`, every wire `C` names is
in the list, and a control-free source executes to a well-typed command.

The `ctrl` arm needs the source execution of the body back from the execution of the `ctrl`
node.  The lowering compiles a control onto the body's execution (`Com.control?`), and that
compile is injective (`control?_inj`), so the body's execution is determined.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.SQIRPort.ControlChannel
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Framework.BaseUCom

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-! ## §1. The control compile is injective -/

theorem control_app2_CNOT (q m n : Nat) :
    control q (UCom.app2 BaseUnitary.CNOT m n : BaseUCom dim) = BaseUCom.CCX q m n := rfl

theorem control_isSeq (q : Nat) : ∀ u : BaseUCom dim, ∃ a b, control q u = UCom.seq a b
  | UCom.seq _ _ => ⟨_, _, rfl⟩
  | UCom.app1 (BaseUnitary.R _ _ _) _ => ⟨_, _, rfl⟩
  | UCom.app2 BaseUnitary.CNOT _ _ => ⟨_, _, rfl⟩
  | UCom.app3 u _ _ _ => nomatch u

theorem control_ne_app1 (q : Nat) (u : BaseUCom dim) (v : BaseUnitary 1) (n : Nat) :
    control q u ≠ UCom.app1 v n := by
  obtain ⟨a, b, h⟩ := control_isSeq q u
  rw [h]; intro e; cases e

theorem pi_half_ne_zero : (Real.pi / 2) ≠ 0 := by
  have := Real.pi_pos; intro h; linarith

/-- The first gate of a compiled control is never a Hadamard on a wire. -/
theorem control_head_ne_H (q n : Nat) (u : BaseUCom dim) (X : BaseUCom dim) :
    control q u ≠ UCom.seq (BaseUCom.H n) X := by
  intro h
  match u, h with
  | UCom.seq a b, h =>
      rw [control_seq] at h
      injection h with h1 _
      exact control_ne_app1 q a _ _ h1
  | UCom.app1 (BaseUnitary.R θ φ lam) t, h =>
      simp only [control_app1_R, controlled_R, BaseUCom.Rz, U_Rz, BaseUCom.H, U_H] at h
      injection h with h1 _
      injection h1 with h2 _
      injection h2 with h3 _ _
      exact pi_half_ne_zero h3.symm
  | UCom.app2 BaseUnitary.CNOT m n', h =>
      simp only [control_app2_CNOT, BaseUCom.CCX] at h
      injection h with h1 _
      injection h1
  | UCom.app3 u _ _ _, _ => nomatch u

theorem control_inj (q : Nat) : ∀ u v : BaseUCom dim, control q u = control q v → u = v := by
  intro u
  induction u with
  | seq a b iha ihb =>
      intro v h
      match v, h with
      | UCom.seq c d, h =>
          rw [control_seq, control_seq] at h
          injection h with h1 h2
          rw [iha c h1, ihb d h2]
      | UCom.app1 (BaseUnitary.R θ φ lam) t, h =>
          rw [control_seq, control_app1_R, controlled_R] at h
          injection h with h1 _
          exact absurd h1 (control_ne_app1 q a _ _)
      | UCom.app2 BaseUnitary.CNOT m n, h =>
          rw [control_seq, control_app2_CNOT, BaseUCom.CCX] at h
          injection h with h1 _
          exact absurd h1 (control_head_ne_H q _ a _)
      | UCom.app3 u _ _ _, _ => nomatch u
  | app1 w t =>
      intro v h
      match w, v, h with
      | BaseUnitary.R θ φ lam, UCom.seq c d, h =>
          rw [control_seq, control_app1_R, controlled_R] at h
          injection h with h1 _
          exact absurd h1.symm (control_ne_app1 q c _ _)
      | BaseUnitary.R θ φ lam, UCom.app1 (BaseUnitary.R θ' φ' lam') t', h =>
          simp only [control_app1_R, controlled_R, BaseUCom.Rz, U_Rz, BaseUCom.CNOT] at h
          injection h with h1 h2
          injection h1 with h1a _
          injection h1a with _ _ e1
          injection h2 with h2a h2b
          injection h2a with h2c ht
          injection h2c with _ _ e2
          injection h2b with _ h3
          injection h3 with h3a _
          injection h3a with h3b _
          injection h3b with e3 _ _
          have hθ : θ = θ' := by linarith
          have hφ : φ = φ' := by linarith
          have hl : lam = lam' := by linarith
          subst hθ hφ hl ht
          rfl
      | BaseUnitary.R θ φ lam, UCom.app2 BaseUnitary.CNOT m n, h =>
          simp only [control_app1_R, controlled_R, control_app2_CNOT, BaseUCom.CCX,
            BaseUCom.Rz] at h
          injection h with h1 _
          injection h1
      | _, UCom.app3 u _ _ _, _ => nomatch u
  | app2 w m n =>
      intro v h
      match w, v, h with
      | BaseUnitary.CNOT, UCom.seq c d, h =>
          rw [control_seq, control_app2_CNOT, BaseUCom.CCX] at h
          injection h with h1 _
          exact absurd h1.symm (control_head_ne_H q _ c _)
      | BaseUnitary.CNOT, UCom.app1 (BaseUnitary.R θ φ lam) t, h =>
          simp only [control_app1_R, controlled_R, control_app2_CNOT, BaseUCom.CCX,
            BaseUCom.Rz] at h
          injection h with h1 _
          injection h1
      | BaseUnitary.CNOT, UCom.app2 BaseUnitary.CNOT m' n', h =>
          simp only [control_app2_CNOT, BaseUCom.CCX, BaseUCom.H, BaseUCom.CNOT] at h
          injection h with h1 _
          injection h1 with h2 h3
          injection h2 with _ hn
          injection h3 with h4 _
  | app3 w _ _ _ => exact nomatch w

theorem control?_inj (q : Nat) :
    ∀ (B₁ B₂ C : BaseCom dim), Com.control? q B₁ = some C → Com.control? q B₂ = some C → B₁ =
    B₂ := by
  intro B₁
  induction B₁ with
  | cskip =>
      intro B₂ C h1 h2
      cases Option.some.inj h1
      cases B₂ with
      | cskip => rfl
      | embedU u =>
          by_cases hm : q ∈ u.support
          · rw [Com.control?_embedU_of_mem q u hm] at h2; cases h2
          · rw [Com.control?_embedU_of_not_mem q u hm] at h2; cases h2
      | useq a b =>
          obtain ⟨_, _, _, _, e⟩ := Com.control?_useq_inv q h2; cases e
      | meas _ _ _ => cases h2
  | embedU u =>
      intro B₂ C h1 h2
      by_cases hm : q ∈ u.support
      · rw [Com.control?_embedU_of_mem q u hm] at h1; cases h1
      rw [Com.control?_embedU_of_not_mem q u hm] at h1
      cases Option.some.inj h1
      cases B₂ with
      | cskip => cases h2
      | embedU v =>
          by_cases hv : q ∈ v.support
          · rw [Com.control?_embedU_of_mem q v hv] at h2; cases h2
          · rw [Com.control?_embedU_of_not_mem q v hv] at h2
            injection h2 with h3
            injection h3 with h4
            rw [control_inj q u v h4.symm]
      | useq a b =>
          obtain ⟨_, _, _, _, e⟩ := Com.control?_useq_inv q h2; cases e
      | meas _ _ _ => cases h2
  | useq a b iha ihb =>
      intro B₂ C h1 h2
      obtain ⟨a', b', ha, hb, rfl⟩ := Com.control?_useq_inv q h1
      cases B₂ with
      | cskip => cases h2
      | embedU v =>
          by_cases hv : q ∈ v.support
          · rw [Com.control?_embedU_of_mem q v hv] at h2; cases h2
          · rw [Com.control?_embedU_of_not_mem q v hv] at h2; cases h2
      | useq c d =>
          obtain ⟨c', d', hc, hd, e⟩ := Com.control?_useq_inv q h2
          injection e with e1 e2
          subst e1 e2
          rw [iha c _ ha hc, ihb d _ hb hd]
      | meas _ _ _ => cases h2
  | meas _ _ _ _ _ => intro B₂ C h1; cases h1

/-- **The source execution of a controlled body, from the `ctrl` node's.** -/
theorem gat_ctrl_inv {env : VarEnv} {off : Nat} {cw : GExpr} {b : Circ} {C : BaseCom dim}
    (hrh : RzHeadFree b = true) (h : GAt gs ae dim env off (.ctrl cw b) C) :
    ∃ B, GAt gs ae dim env off b B ∧ Com.control? (off + cw.eval env ae) B = some C := by
  obtain ⟨f, hf⟩ := h
  have step : ∀ g, f ≤ g → ∀ r, ∃ B, (elabAt gs ae g env b).toBaseCom ae dim r off = some B ∧
      Com.control? (off + cw.eval env ae) B = some C := by
    intro g hg r
    have h1 := hf (g + 1) (by omega) r
    rw [elab_ctrl, toBaseCom_ctrl_of_not_rz (elab_not_rz hrh g env) r off] at h1
    cases hB : (elabAt gs ae g env b).toBaseCom ae dim r off with
    | none => rw [hB] at h1; cases h1
    | some B => rw [hB] at h1; exact ⟨B, rfl, h1⟩
  obtain ⟨B, hB, hC⟩ := step f le_rfl env
  refine ⟨B, ⟨f, fun g hg r ↦ ?_⟩, hC⟩
  obtain ⟨B', hB', hC'⟩ := step g hg r
  rw [hB', control?_inj _ B' B C hC' hC]

end FormalRV.Descent.Passes.P2bContract
