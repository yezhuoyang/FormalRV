import FormalRV.Descent.Passes.P2bContract.Program

/-!
# P2b's program rule and unit pass are sound

`prog_rel` (the rules of `ElimCtrl`) and `ctrlElim_sound` (the unit pass `ctrlElim`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b

variable {gs gs' : GadgetEnv} {ae : ArrEnv} {dim : Nat} {slots : SlotTable} {S : String → List String}

/-- ★ **What each `ctrl` node of the source needs, at a parameter point.**  The control is a wire
below `dim` outside `W`; the body's head does not elaborate to a bare `Rz`; no loop of the body
rebinds what the control or scratch expression reads; `WinOK` holds along the body; and the
body's execution is well typed and touches neither the control nor `W` (`Fct`). -/
def ProgOK (slots : SlotTable) (gs gs' : GadgetEnv) (S : String → List String) (ae : ArrEnv)
    (dim : Nat) (anc : GExpr) (W : List Nat) : Nat → VarEnv → Nat → Circ → Prop
  | 0, _, _, _ => False
  | F + 1, env, off, c =>
    match c with
    | .ctrl _ (.Rz _ _) => True
    | .ctrl cw b =>
        RzHeadFree b = true ∧ off + cw.eval env ae < dim ∧ off + cw.eval env ae ∉ W ∧
          NoBind cw anc b ∧
          (∃ Fw, WinOK slots gs gs' S ae Fw env off (cw.eval env ae) (anc.eval env ae) W b) ∧
          ∀ B : BaseCom dim, GAt gs ae dim env off b B → Fct (off + cw.eval env ae) W B
    | .seq x y => ProgOK slots gs gs' S ae dim anc W F env off x ∧
        ProgOK slots gs gs' S ae dim anc W F env off y
    | .ite p x y =>
        if p.eval env ae then ProgOK slots gs gs' S ae dim anc W F env off x
        else ProgOK slots gs gs' S ae dim anc W F env off y
    | .forRange v lo hi b => ∀ k < hi.eval env ae - lo.eval env ae,
        ProgOK slots gs gs' S ae dim anc W F ((v, lo.eval env ae + k) :: env) off b
    | .forRangeH v lo hi b => ∀ k < hi.eval env ae - lo.eval env ae,
        ProgOK slots gs gs' S ae dim anc W F ((v, lo.eval env ae + k) :: env) off b
    | .forRangeDown v hi b => ∀ k < hi.eval env ae,
        ProgOK slots gs gs' S ae dim anc W F ((v, k) :: env) off b
    | _ => True

theorem progOK_ctrl {anc : GExpr} {W : List Nat} {F : Nat} {env : VarEnv} {off : Nat} {cw : GExpr}
    {b : Circ} (hb : ∀ q k, b ≠ .Rz q k)
    (h : ProgOK slots gs gs' S ae dim anc W (F + 1) env off (.ctrl cw b)) :
    RzHeadFree b = true ∧ off + cw.eval env ae < dim ∧ off + cw.eval env ae ∉ W ∧
      NoBind cw anc b ∧
      (∃ Fw, WinOK slots gs gs' S ae Fw env off (cw.eval env ae) (anc.eval env ae) W b) ∧
      ∀ B : BaseCom dim, GAt gs ae dim env off b B → Fct (off + cw.eval env ae) W B := by
  cases b <;> first | exact absurd rfl (hb _ _) | exact h

/-- ★★★★ **P2b's program rule is sound.**  The eliminated program's execution has a source
execution, and on every state clean on `W` the two channels are equal (when the source names no
wire of `W`). -/
theorem prog_rel {anc : GExpr} {W : List Nat}
    (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) (hS : NoCapture gs S)
    (hgs' : GadgetsOK gs') (hext : ∀ n d, gs.find n = some d → gs'.find n = some d)
    (hW : ∀ w ∈ W, w < dim) :
    ∀ (F : Nat) (env : VarEnv) (off : Nat) (c p : Circ) (P : BaseCom dim),
      ElimCtrl slots anc c p → callOK gs c = true →
      ProgOK slots gs gs' S ae dim anc W F env off c → GAt gs' ae dim env off p P →
      ∃ C, GAt gs ae dim env off c C ∧ (NoTouch W C → PRel W C P) := by
  intro F
  induction F with
  | zero => intro env off c p P _ _ hp; simp [ProgOK] at hp
  | succ F ih =>
    intro env off c p P hder hcall hprog hP
    have same : GAt gs' ae dim env off c P → callOK gs c = true →
        ∃ C, GAt gs ae dim env off c C ∧ (NoTouch W C → PRel W C P) :=
      fun h hc ↦ ⟨P, gat_ext hext hok hc h, fun _ _ _ ↦ rfl⟩
    cases hder with
    | ctrlRz cw q k => exact same hP hcall
    | ctrl cw hb hcb hel hone =>
        rename_i b b'
        have hbb := elimCtrl_id hel hcb
        rw [hbb] at hone
        obtain ⟨hrh, hc, hcW, hnb, ⟨Fw, hwin⟩, hfct⟩ := progOK_ctrl hb hprog
        have hcall' : callOK gs b = true := by simpa [callOK] using hcall
        obtain ⟨B, hB, mB, mP, hag⟩ :=
          body_rel (slots := slots) hok hS hgs' Fw env off cw anc W b p P hone hcall' hnb hwin hW
            hc hcW hP
        have hf := hfct B hB
        obtain ⟨C, hC⟩ := control?_some B mB hf.2.1
        refine ⟨C, gat_ctrl hrh hB hC, fun _ ρ hρ ↦ ?_⟩
        rw [channelDecomp_comMat P mP ρ, c_eval_control?_eq hc B C hC hf.1 ρ]
        exact conj_agree (hag hf) hρ
    | seq hx hy =>
        rename_i x y x' y'
        obtain ⟨X', Y', hX', hY', rfl⟩ := hP.seq_inv
        simp only [callOK, Bool.and_eq_true] at hcall
        simp only [ProgOK] at hprog
        obtain ⟨X, hX, rx⟩ := ih env off x x' X' hx hcall.1 hprog.1 hX'
        obtain ⟨Y, hY, ry⟩ := ih env off y y' Y' hy hcall.2 hprog.2 hY'
        refine ⟨_, hX.seq hY, fun hn ↦ ?_⟩
        obtain ⟨h1, h2⟩ := noTouch_useq hn
        exact prel_useq (rx h1) (ry h2) h1
    | ite pr hx hy =>
        rename_i x y x' y'
        simp only [callOK, Bool.and_eq_true] at hcall
        simp only [ProgOK] at hprog
        rw [GAt.ite_iff] at hP
        cases hpr : pr.eval env ae
        · simp only [hpr, Bool.false_eq_true, if_false] at hP hprog
          obtain ⟨Y, hY, ry⟩ := ih env off y y' P hy hcall.2 hprog hP
          exact ⟨Y, GAt.ite_iff.mpr (by simpa [hpr] using hY), ry⟩
        · simp only [hpr, if_true] at hP hprog
          obtain ⟨X, hX, rx⟩ := ih env off x x' P hx hcall.1 hprog hP
          exact ⟨X, GAt.ite_iff.mpr (by simpa [hpr] using hX), rx⟩
    | forRange v lo hi hb =>
        rename_i b0 b0'
        obtain ⟨Y, hY, rfl⟩ := GAt.forRange_iff.mp hP
        simp only [callOK] at hcall
        simp only [ProgOK] at hprog
        have hk : ∀ k < hi.eval env ae - lo.eval env ae, ∃ B,
            GAt gs ae dim ((v, lo.eval env ae + k) :: env) off b0 B ∧ (NoTouch W B → PRel W B (Y k)) :=
          fun k hk' ↦ ih _ off b0 b0' (Y k) hb hcall (hprog k hk') (hY k hk')
        obtain ⟨X, hX⟩ := choose_family hk
        exact ⟨_, GAt.forRange_iff.mpr ⟨X, fun k hk' ↦ (hX k hk').1, rfl⟩,
          prel_foldl X Y _ _ _ (fun _ _ _ ↦ rfl) (fun k hk' ↦ (hX k (List.mem_range.mp hk')).2)⟩
    | forRangeH v lo hi hb =>
        rename_i b0 b0'
        obtain ⟨Y, hY, rfl⟩ := GAt.forRangeH_iff.mp hP
        simp only [callOK] at hcall
        simp only [ProgOK] at hprog
        have hk : ∀ k < hi.eval env ae - lo.eval env ae, ∃ B,
            GAt gs ae dim ((v, lo.eval env ae + k) :: env) off b0 B ∧ (NoTouch W B → PRel W B (Y k)) :=
          fun k hk' ↦ ih _ off b0 b0' (Y k) hb hcall (hprog k hk') (hY k hk')
        obtain ⟨X, hX⟩ := choose_family hk
        exact ⟨_, GAt.forRangeH_iff.mpr ⟨X, fun k hk' ↦ (hX k hk').1, rfl⟩,
          prel_foldr X Y _ (fun k hk' ↦ (hX k (List.mem_range.mp hk')).2)⟩
    | forRangeDown v hi hb =>
        rename_i b0 b0'
        obtain ⟨Y, hY, rfl⟩ := GAt.forRangeDown_iff.mp hP
        simp only [callOK] at hcall
        simp only [ProgOK] at hprog
        have hk : ∀ k < hi.eval env ae, ∃ B,
            GAt gs ae dim ((v, k) :: env) off b0 B ∧ (NoTouch W B → PRel W B (Y k)) :=
          fun k hk' ↦ ih _ off b0 b0' (Y k) hb hcall (hprog k hk') (hY k hk')
        obtain ⟨X, hX⟩ := choose_family hk
        exact ⟨_, GAt.forRangeDown_iff.mpr ⟨X, fun k hk' ↦ (hX k hk').1, rfl⟩,
          prel_foldl X Y _ _ _ (fun _ _ _ ↦ rfl)
            (fun k hk' ↦ (hX k (List.mem_range.mp (List.mem_reverse.mp hk'))).2)⟩
    | embed o b _ => exact same hP hcall
    | cif k b _ => exact same hP hcall
    | cifPar v n k q b _ => exact same hP hcall
    | skip => exact same hP hcall
    | x q => exact same hP hcall
    | cx a b => exact same hP hcall
    | ccx a b t => exact same hP hcall
    | h q => exact same hP hcall
    | rz q k => exact same hP hcall
    | measure q k => exact same hP hcall
    | prim n a => exact same hP hcall
    | call n a m => exact same hP hcall

theorem find_append_of {gs X : GadgetEnv} {n : String} {d : GadgetDef} (h : gs.find n = some d) :
    (gs ++ X).find n = some d := by
  simp only [GadgetEnv.find] at h ⊢
  rw [List.find?_append, h]
  rfl

/-- ★★★★★ **P2b is sound.**  If `ctrlElim` maps the unit `(gs, c)` to `(gs', c')`, then for every
execution `P` of `c'` over `gs'` there is an execution `C` of `c` — the program as written, with
its `ctrl` nodes — over `gs`, and if `C` names no wire of `W` the two channels are equal on every
state clean on `W`. -/
theorem ctrlElim_sound {anc : GExpr} {W : List Nat} {c c' : Circ}
    (hu : ctrlElim slots anc (gs, c) = some (gs', c'))
    (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) (hS : NoCapture gs S)
    (hgs' : GadgetsOK gs') (hW : ∀ w ∈ W, w < dim) (hcall : callOK gs c = true)
    {F : Nat} {env : VarEnv} (hprog : ProgOK slots gs gs' S ae dim anc W F env 0 c)
    {P : BaseCom dim} (hP : GAt gs' ae dim env 0 c' P) :
    ∃ C, GAt gs ae dim env 0 c C ∧ (NoTouch W C → ∀ ρ, Clean W ρ → c_eval P ρ = c_eval C ρ) := by
  have hu' := (ctrlElim_iff slots anc _ _).mp hu
  cases hu' with
  | noCtrl _ _ _ => exact ⟨P, hP, fun _ _ _ ↦ rfl⟩
  | twins _ genv _ _ _ _ hel =>
      exact prog_rel hok hS hgs' (fun n d hd ↦ find_append_of hd) hW F env 0 c c' P
        ((elimCtrlG_iff slots anc c c').mp hel) hcall hprog hP

end FormalRV.Descent.Passes.P2bContract
