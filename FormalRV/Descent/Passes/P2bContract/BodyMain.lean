import FormalRV.Descent.Passes.P2bContract.Body

/-!
# The body theorem, rule by rule

`body_rel`: by induction on the fuel of `WinOK`, over the rules of `CtrlOne`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.SQIRPort.ControlChannel
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b

variable {gs gs' : GadgetEnv} {ae : ArrEnv} {dim : Nat} {slots : SlotTable}
    {S : String → List String}

theorem nobind_seq {cwE ancE : GExpr} {x y : Circ} (h : NoBind cwE ancE (.seq x y)) :
    NoBind cwE ancE x ∧ NoBind cwE ancE y :=
  ⟨fun v hv ↦ h v (by simp [bindersC, hv]), fun v hv ↦ h v (by simp [bindersC, hv])⟩

theorem nobind_ite {cwE ancE : GExpr} {pr : GPred} {x y : Circ}
    (h : NoBind cwE ancE (.ite pr x y)) : NoBind cwE ancE x ∧ NoBind cwE ancE y :=
  ⟨fun v hv ↦ h v (by simp [bindersC, hv]), fun v hv ↦ h v (by simp [bindersC, hv])⟩

/-- The callee of a `callOK` identity call. -/
theorem callOK_call {n : String} {args : List GExpr} {m : MapExpr}
    (h : callOK gs (.call n args m) = true) :
    ∃ d, gs.find n = some d ∧ isRev n = false ∧ m.isId = true ∧ d.params.length = args.length := by
  simp only [callOK] at h
  cases hd : gs.find n with
  | none => simp [hd] at h
  | some d =>
    simp only [hd, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨d, rfl, h.1.1, h.1.2, h.2⟩

/-- **P2b's body rule is sound**, to every fuel. -/
theorem body_rel (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) (hS : NoCapture gs S)
    (hgs' : GadgetsOK gs') : ∀ F, BodyIH slots gs gs' S ae dim F := by
  intro F
  induction F with
  | zero => intro env off cwE ancE W b p P _ _ _ hwin; simp [WinOK] at hwin
  | succ F ih =>
    intro env off cwE ancE W b p P hder hcall hnb hwin hW hc hcW hP
    cases hder with
    | skip =>
        refine ⟨Com.cskip, GAt.skip env off, ?_⟩
        rw [GAt.skip_inv hP]; exact rel_skip hc W
    | x q =>
        rw [GAt.unique hP (gat_CX gs' ae dim env off cwE q)]
        exact ⟨_, gat_X gs ae dim env off q, trivial, trivial,
          fun _ ↦ agreeOn_of_eq (cnot_frame _ _)⟩
    | cx a t =>
        rw [GAt.unique hP (gat_CCX gs' ae dim env off cwE a t)]
        refine ⟨_, gat_CX gs ae dim env off a t, trivial, trivial, fun hf ↦ agreeOn_of_eq ?_⟩
        obtain ⟨hwt, hcB, -⟩ := hf
        obtain ⟨ha, ht, hat⟩ := wt_cnot hwt
        have h1 : off + cwE.eval env ae ≠ off + a.eval env ae :=
          fun e ↦ hcB (by simp [e, BaseUCom.CNOT, UCom.support])
        have h2 : off + cwE.eval env ae ≠ off + t.eval env ae :=
          fun e ↦ hcB (by simp [e, BaseUCom.CNOT, UCom.support])
        exact ccx_frame hc ha ht h1 h2 hat
    | ccx a b t =>
        rw [GAt.unique hP (((gat_CCX gs' ae dim env off cwE a ancE).seq
          (gat_CCX gs' ae dim env off ancE b t)).seq (gat_CCX gs' ae dim env off cwE a ancE))]
        simp only [WinOK] at hwin
        refine ⟨_, gat_CCX gs ae dim env off a b t, trivial, ⟨⟨trivial, trivial⟩, trivial⟩,
          fun hf ↦ ?_⟩
        obtain ⟨hwt, hcB, hWB⟩ := hf
        obtain ⟨ha, hb, ht, hab, hat, hbt⟩ := wt_ccx hwt
        obtain ⟨ma, mb, mt⟩ := mem_support_ccx (dim := dim) (off + a.eval env ae)
          (off + b.eval env ae) (off + t.eval env ae)
        have hsB := hWB _ hwin
        simp only [Com.leafWires_embedU] at hcB hsB
        simp only [comMat_useq, comMat_embedU]
        exact toffoli3_agree hW hwin hc ha hb ht
          (fun e ↦ hcB (by rw [e]; exact ma)) (fun e ↦ hcB (by rw [e]; exact mb))
          (fun e ↦ hcB (by rw [e]; exact mt)) hab hat hbt
          (fun e ↦ hcW (by rw [← e]; exact hwin)) (fun e ↦ hsB (by rw [e]; exact ma))
          (fun e ↦ hsB (by rw [e]; exact mb)) (fun e ↦ hsB (by rw [e]; exact mt))
    | h q =>
        rw [GAt.unique hP (gat_ctrlH (gs := gs') (ae := ae) (dim := dim) env off cwE q)]
        refine ⟨_, gat_H gs ae dim env off q, trivial, measFree_hCom _ _, fun hf ↦ agreeOn_of_eq ?_⟩
        obtain ⟨hwt, hcB, -⟩ := hf
        have ht : off + q.eval env ae < dim := wt_app1 hwt
        have hct : off + cwE.eval env ae ≠ off + q.eval env ae :=
          fun e ↦ hcB (by simp [e, BaseUCom.H, UCom.support])
        rw [comMat_hCom hc ht hct, comMat_embedU, uc_eval_H_eq]
    | rz q k =>
        rw [GAt.unique hP (gat_crz gs' ae dim env off cwE q k)]
        refine ⟨_, gat_Rz gs ae dim env off q k, trivial, trivial, fun hf ↦ agreeOn_of_eq ?_⟩
        obtain ⟨hwt, hcB, -⟩ := hf
        have ht : off + q.eval env ae < dim := wt_app1 hwt
        have hct : off + cwE.eval env ae ≠ off + q.eval env ae :=
          fun e ↦ hcB (by simp [e, BaseUCom.Rz, UCom.support])
        exact crz_frame hc ht hct _
    | seq hx hy =>
        rename_i x y x' y'
        obtain ⟨X', Y', hX', hY', rfl⟩ := hP.seq_inv
        simp only [callOK, Bool.and_eq_true] at hcall
        simp only [WinOK] at hwin
        obtain ⟨nbx, nby⟩ := nobind_seq hnb
        obtain ⟨X, hX, rx⟩ := ih env off cwE ancE W x x' X' hx hcall.1 nbx hwin.1 hW hc hcW hX'
        obtain ⟨Y, hY, ry⟩ := ih env off cwE ancE W y y' Y' hy hcall.2 nby hwin.2 hW hc hcW hY'
        exact ⟨_, hX.seq hY, rel_useq hcW rx ry⟩
    | ite pr hx hy =>
        rename_i x y x' y'
        simp only [callOK, Bool.and_eq_true] at hcall
        simp only [WinOK] at hwin
        obtain ⟨nbx, nby⟩ := nobind_ite hnb
        rw [GAt.ite_iff] at hP
        cases hpr : pr.eval env ae
        · simp only [hpr, Bool.false_eq_true, ite_false] at hP hwin
          obtain ⟨Y, hY, ry⟩ := ih env off cwE ancE W y y' P hy hcall.2 nby hwin hW hc hcW hP
          exact ⟨Y, GAt.ite_iff.mpr (by simpa [hpr] using hY), ry⟩
        · simp only [hpr, ite_true] at hP hwin
          obtain ⟨X, hX, rx⟩ := ih env off cwE ancE W x x' P hx hcall.1 nbx hwin hW hc hcW hP
          exact ⟨X, GAt.ite_iff.mpr (by simpa [hpr] using hX), rx⟩
    | forRange v lo hi hb =>
        rename_i b0 b0'
        obtain ⟨Y, hY, rfl⟩ := GAt.forRange_iff.mp hP
        simp only [callOK] at hcall
        simp only [WinOK] at hwin
        have hv : v ∉ cwE.freeVars [] ∧ v ∉ ancE.freeVars [] := hnb v (by simp [bindersC])
        have hnb' : NoBind cwE ancE b0 := fun u hu ↦ hnb u (by simp [bindersC, hu])
        have hcwk : ∀ j, cwE.eval ((v, j) :: env) ae = cwE.eval env ae :=
          fun j ↦ EmbedMap.eval_cons_notFree cwE v j env ae hv.1
        have hank : ∀ j, ancE.eval ((v, j) :: env) ae = ancE.eval env ae :=
          fun j ↦ EmbedMap.eval_cons_notFree ancE v j env ae hv.2
        have hk : ∀ k < hi.eval env ae - lo.eval env ae, ∃ B,
            GAt gs ae dim ((v, lo.eval env ae + k) :: env) off b0 B ∧
              Rel (off + cwE.eval env ae) W B (Y k) := by
          intro k hk'
          have := ih ((v, lo.eval env ae + k) :: env) off cwE ancE W b0 b0' (Y k) hb hcall hnb'
            (by rw [hcwk, hank]; exact hwin k hk') hW (by rw [hcwk]; exact hc)
            (by rw [hcwk]; exact hcW) (hY k hk')
          rw [hcwk] at this
          exact this
        obtain ⟨X, hX⟩ := choose_family hk
        exact ⟨_, GAt.forRange_iff.mpr ⟨X, fun k hk' ↦ (hX k hk').1, rfl⟩,
          rel_foldl hcW X Y _ _ _ (rel_skip hc W) (fun k hk' ↦ (hX k (List.mem_range.mp hk')).2)⟩
    | forRangeH v lo hi hb =>
        rename_i b0 b0'
        obtain ⟨Y, hY, rfl⟩ := GAt.forRangeH_iff.mp hP
        simp only [callOK] at hcall
        simp only [WinOK] at hwin
        have hv : v ∉ cwE.freeVars [] ∧ v ∉ ancE.freeVars [] := hnb v (by simp [bindersC])
        have hnb' : NoBind cwE ancE b0 := fun u hu ↦ hnb u (by simp [bindersC, hu])
        have hcwk : ∀ j, cwE.eval ((v, j) :: env) ae = cwE.eval env ae :=
          fun j ↦ EmbedMap.eval_cons_notFree cwE v j env ae hv.1
        have hank : ∀ j, ancE.eval ((v, j) :: env) ae = ancE.eval env ae :=
          fun j ↦ EmbedMap.eval_cons_notFree ancE v j env ae hv.2
        have hk : ∀ k < hi.eval env ae - lo.eval env ae, ∃ B,
            GAt gs ae dim ((v, lo.eval env ae + k) :: env) off b0 B ∧
              Rel (off + cwE.eval env ae) W B (Y k) := by
          intro k hk'
          have := ih ((v, lo.eval env ae + k) :: env) off cwE ancE W b0 b0' (Y k) hb hcall hnb'
            (by rw [hcwk, hank]; exact hwin k hk') hW (by rw [hcwk]; exact hc)
            (by rw [hcwk]; exact hcW) (hY k hk')
          rw [hcwk] at this
          exact this
        obtain ⟨X, hX⟩ := choose_family hk
        exact ⟨_, GAt.forRangeH_iff.mpr ⟨X, fun k hk' ↦ (hX k hk').1, rfl⟩,
          rel_foldr hc hcW X Y _ (fun k hk' ↦ (hX k (List.mem_range.mp hk')).2)⟩
    | forRangeDown v hi hb =>
        rename_i b0 b0'
        obtain ⟨Y, hY, rfl⟩ := GAt.forRangeDown_iff.mp hP
        simp only [callOK] at hcall
        simp only [WinOK] at hwin
        have hv : v ∉ cwE.freeVars [] ∧ v ∉ ancE.freeVars [] := hnb v (by simp [bindersC])
        have hnb' : NoBind cwE ancE b0 := fun u hu ↦ hnb u (by simp [bindersC, hu])
        have hcwk : ∀ j, cwE.eval ((v, j) :: env) ae = cwE.eval env ae :=
          fun j ↦ EmbedMap.eval_cons_notFree cwE v j env ae hv.1
        have hank : ∀ j, ancE.eval ((v, j) :: env) ae = ancE.eval env ae :=
          fun j ↦ EmbedMap.eval_cons_notFree ancE v j env ae hv.2
        have hk : ∀ k < hi.eval env ae, ∃ B,
            GAt gs ae dim ((v, k) :: env) off b0 B ∧ Rel (off + cwE.eval env ae) W B (Y k) := by
          intro k hk'
          have := ih ((v, k) :: env) off cwE ancE W b0 b0' (Y k) hb hcall hnb'
            (by rw [hcwk, hank]; exact hwin k hk') hW (by rw [hcwk]; exact hc)
            (by rw [hcwk]; exact hcW) (hY k hk')
          rw [hcwk] at this
          exact this
        obtain ⟨X, hX⟩ := choose_family hk
        exact ⟨_, GAt.forRangeDown_iff.mpr ⟨X, fun k hk' ↦ (hX k hk').1, rfl⟩,
          rel_foldl hcW X Y _ _ _ (rel_skip hc W)
            (fun k hk' ↦ (hX k (List.mem_range.mp (List.mem_reverse.mp hk'))).2)⟩
    | callId n args m hm =>
        obtain ⟨d, hd, hr, -, hlen⟩ := callOK_call hcall
        simp only [WinOK] at hwin
        obtain ⟨d', hd', htw, hfr, hw⟩ := hwin
        rw [hd] at hd'
        cases hd'
        have hm' := isId_eq hm
        subst hm'
        exact twin_step hok hS hgs' ih hd hr hlen htw hfr hw hW hc hcW hP
    | callShift n args m o hm ho =>
        obtain ⟨d, -, -, hm', -⟩ := callOK_call hcall
        rw [hm] at hm'
        exact absurd hm' (by simp)
    | window o n args m hm =>
        have hcall' : callOK gs (.call n args m) = true := by simpa [callOK] using hcall
        obtain ⟨d, hd, hr, -, hlen⟩ := callOK_call hcall'
        simp only [WinOK] at hwin
        obtain ⟨d', hd', htw, hfr, hc'W, hw⟩ := hwin
        rw [hd] at hd'
        cases hd'
        have hm' := isId_eq hm
        subst hm'
        obtain ⟨A12, A3, h12, h3, rfl⟩ := hP.seq_inv
        obtain ⟨A1, Pw, h1, hw2, rfl⟩ := h12.seq_inv
        rw [GAt.unique h1 (gat_CX gs' ae dim env off cwE (.add o (slots n).cw)),
          GAt.unique h3 (gat_CX gs' ae dim env off cwE (.add o (slots n).cw))]
        have hPw := GAt.embed_iff.mp hw2
        have hc'eq : off + (GExpr.add o (slots n).cw).eval env ae =
            off + o.eval env ae + (slots n).cw.eval env ae := by
          simp only [nexpr_eval]; omega
        have hW' : ∀ w ∈ W.filter (fun w ↦ w ≠ off + o.eval env ae + (slots n).cw.eval env ae),
            w < dim := fun w hw' ↦ hW w (List.mem_filter.mp hw').1
        have hnot : off + o.eval env ae + (slots n).cw.eval env ae ∉
            W.filter (fun w ↦ w ≠ off + o.eval env ae + (slots n).cw.eval env ae) := by simp
        obtain ⟨B, hB, hrel⟩ := twin_step hok hS hgs' ih hd hr hlen htw hfr hw hW'
          (hW _ hc'W) hnot hPw
        refine ⟨B, GAt.embed_iff.mpr hB, ?_⟩
        rw [hc'eq]
        exact rel_window hW hc hc'W hcW hrel

end FormalRV.Descent.Passes.P2bContract
