import FormalRV.Descent.Passes.P2bContract.ProgramMain
import FormalRV.Descent.Passes.P2bContract.SrcChkSound

/-!
# The slot conditions as a kernel-evaluable checker

`winOKB` and `progOKB` are `WinOK` and `ProgOK` with every condition decided: the twin is looked
up and compared with `ctrlOneG` of the callee, the freshness and binder conditions are list
membership, and the semantic condition on a controlled body's execution (`Fct`) is replaced by
`srcChk` (its wires avoid the control and `W`, and it is well typed).  `winOK_of_b`,
`progOK_of_b`: the checker implies the conditions.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b

variable {gs gs' : GadgetEnv} {ae : ArrEnv} {dim : Nat} {slots : SlotTable} {S : String → List String}

def noBindB (cwE ancE : GExpr) (b : Circ) : Bool :=
  (bindersC b).all (fun v ↦ !(cwE.freeVars []).contains v && !(ancE.freeVars []).contains v)

def twinOfB (slots : SlotTable) (gs' : GadgetEnv) (n : String) (d : GadgetDef) : Bool :=
  match gs'.find (ctlName n) with
  | some t => decide (t.params = d.params ++ [ctlCwParam, ctlAncParam]) &&
      decide (ctrlOneG slots (.var ctlAncParam) (.var ctlCwParam) d.body = some t.body)
  | none => false

def freshTwinB (S : String → List String) (d : GadgetDef) : Bool :=
  !d.params.contains ctlCwParam && !d.params.contains ctlAncParam &&
    !(readsC S d.body).contains ctlCwParam && !(readsC S d.body).contains ctlAncParam &&
    noBindB (.var ctlCwParam) (.var ctlAncParam) d.body

def winOKB (slots : SlotTable) (gs gs' : GadgetEnv) (S : String → List String) (ae : ArrEnv) :
    Nat → VarEnv → Nat → Nat → Nat → List Nat → Circ → Bool
  | 0, _, _, _, _, _, _ => false
  | F + 1, env, off, cv, av, W, c =>
    match c with
    | .skip => true
    | .X _ => true
    | .CX _ _ => true
    | .H _ => true
    | .Rz _ _ => true
    | .CCX _ _ _ => W.contains (off + av)
    | .seq x y => winOKB slots gs gs' S ae F env off cv av W x && winOKB slots gs gs' S ae F env off cv av W y
    | .ite p x y =>
        if p.eval env ae then winOKB slots gs gs' S ae F env off cv av W x
        else winOKB slots gs gs' S ae F env off cv av W y
    | .forRange v lo hi b => (List.range (hi.eval env ae - lo.eval env ae)).all fun k ↦
        winOKB slots gs gs' S ae F ((v, lo.eval env ae + k) :: env) off cv av W b
    | .forRangeH v lo hi b => (List.range (hi.eval env ae - lo.eval env ae)).all fun k ↦
        winOKB slots gs gs' S ae F ((v, lo.eval env ae + k) :: env) off cv av W b
    | .forRangeDown v hi b => (List.range (hi.eval env ae)).all fun k ↦
        winOKB slots gs gs' S ae F ((v, k) :: env) off cv av W b
    | .call n args _ =>
        match gs.find n with
        | some d => twinOfB slots gs' n d && freshTwinB S d &&
            winOKB slots gs gs' S ae F (twinEnv ae d args env cv av) off cv av W d.body
        | none => false
    | .embed o (.call n args _) =>
        match gs.find n with
        | some d => twinOfB slots gs' n d && freshTwinB S d &&
            W.contains (off + o.eval env ae + (slots n).cw.eval env ae) &&
            winOKB slots gs gs' S ae F
              (twinEnv ae d args env ((slots n).cw.eval env ae) ((slots n).anc.eval env ae))
              (off + o.eval env ae) ((slots n).cw.eval env ae) ((slots n).anc.eval env ae)
              (W.filter (fun w ↦ w ≠ off + o.eval env ae + (slots n).cw.eval env ae)) d.body
        | none => false
    | _ => false

theorem noBind_of_b {cwE ancE : GExpr} {b : Circ} (h : noBindB cwE ancE b = true) : NoBind cwE ancE b := by
  intro v hv
  have := List.all_eq_true.mp h v hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact this

theorem twinOf_of_b {n : String} {d : GadgetDef} (h : twinOfB slots gs' n d = true) : TwinOf slots gs' n d := by
  unfold twinOfB at h
  split at h
  · rename_i t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨t, ht, h.1, (ctrlOneG_iff _ _ _ _ _).mp h.2⟩
  · cases h

theorem freshTwin_of_b {d : GadgetDef} (h : freshTwinB S d = true) : FreshTwin S d := by
  unfold freshTwinB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, noBind_of_b h.2⟩

theorem winOK_of_b : ∀ (F : Nat) (env : VarEnv) (off cv av : Nat) (W : List Nat) (c : Circ),
    winOKB slots gs gs' S ae F env off cv av W c = true → WinOK slots gs gs' S ae F env off cv av W c := by
  intro F
  induction F with
  | zero => intro _ _ _ _ _ _ h; simp [winOKB] at h
  | succ F ih =>
    intro env off cv av W c h
    cases c with
    | skip => trivial
    | X _ => trivial
    | CX _ _ => trivial
    | H _ => trivial
    | Rz _ _ => trivial
    | CCX _ _ _ => simpa [winOKB, WinOK] using h
    | seq x y =>
        simp only [winOKB, Bool.and_eq_true] at h
        exact ⟨ih _ _ _ _ _ _ h.1, ih _ _ _ _ _ _ h.2⟩
    | ite p x y =>
        simp only [winOKB] at h
        simp only [WinOK]
        split
        · rename_i hp; simp only [hp, if_true] at h; exact ih _ _ _ _ _ _ h
        · rename_i hp; simp only [hp, Bool.false_eq_true, if_false] at h; exact ih _ _ _ _ _ _ h
    | forRange v lo hi b =>
        simp only [winOKB, List.all_eq_true, List.mem_range] at h
        exact fun k hk ↦ ih _ _ _ _ _ _ (h k hk)
    | forRangeH v lo hi b =>
        simp only [winOKB, List.all_eq_true, List.mem_range] at h
        exact fun k hk ↦ ih _ _ _ _ _ _ (h k hk)
    | forRangeDown v hi b =>
        simp only [winOKB, List.all_eq_true, List.mem_range] at h
        exact fun k hk ↦ ih _ _ _ _ _ _ (h k hk)
    | call n args m =>
        simp only [winOKB] at h
        split at h
        · rename_i d hd
          simp only [Bool.and_eq_true] at h
          exact ⟨d, hd, twinOf_of_b h.1.1, freshTwin_of_b h.1.2, ih _ _ _ _ _ _ h.2⟩
        · cases h
    | embed o b =>
        cases b with
        | call n args m =>
            simp only [winOKB] at h
            split at h
            · rename_i d hd
              simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
              exact ⟨d, hd, twinOf_of_b h.1.1.1, freshTwin_of_b h.1.1.2, h.1.2, ih _ _ _ _ _ _ h.2⟩
            · cases h
        | _ => simp [winOKB] at h
    | measure _ _ => simp [winOKB] at h
    | prim _ _ => simp [winOKB] at h
    | cif _ _ => simp [winOKB] at h
    | cifPar _ _ _ _ _ => simp [winOKB] at h
    | ctrl _ _ => simp [winOKB] at h

/-- The check at one controlled body: its execution's wires avoid the control and `W`, and it is
well typed. -/
def bodyChkB (gs : GadgetEnv) (ae : ArrEnv) (bd Fs : Nat) (env : VarEnv) (off c : Nat)
    (W : List Nat) (b : Circ) : Bool :=
  match srcChk gs ae bd Fs env off b with
  | some (ws, cf) => cf && !ws.contains c && W.all (fun w ↦ !ws.contains w)
  | none => false

def progOKB (slots : SlotTable) (gs gs' : GadgetEnv) (S : String → List String) (ae : ArrEnv)
    (bd : Nat) (anc : GExpr) (W : List Nat) (Fw Fs : Nat) : Nat → VarEnv → Nat → Circ → Bool
  | 0, _, _, _ => false
  | F + 1, env, off, c =>
    match c with
    | .ctrl _ (.Rz _ _) => true
    | .ctrl cw b =>
        RzHeadFree b && decide (off + cw.eval env ae < bd) && !W.contains (off + cw.eval env ae) &&
          noBindB cw anc b &&
          winOKB slots gs gs' S ae Fw env off (cw.eval env ae) (anc.eval env ae) W b &&
          bodyChkB gs ae bd Fs env off (off + cw.eval env ae) W b
    | .seq x y => progOKB slots gs gs' S ae bd anc W Fw Fs F env off x &&
        progOKB slots gs gs' S ae bd anc W Fw Fs F env off y
    | .ite p x y =>
        if p.eval env ae then progOKB slots gs gs' S ae bd anc W Fw Fs F env off x
        else progOKB slots gs gs' S ae bd anc W Fw Fs F env off y
    | .forRange v lo hi b => (List.range (hi.eval env ae - lo.eval env ae)).all fun k ↦
        progOKB slots gs gs' S ae bd anc W Fw Fs F ((v, lo.eval env ae + k) :: env) off b
    | .forRangeH v lo hi b => (List.range (hi.eval env ae - lo.eval env ae)).all fun k ↦
        progOKB slots gs gs' S ae bd anc W Fw Fs F ((v, lo.eval env ae + k) :: env) off b
    | .forRangeDown v hi b => (List.range (hi.eval env ae)).all fun k ↦
        progOKB slots gs gs' S ae bd anc W Fw Fs F ((v, k) :: env) off b
    | _ => true

theorem fct_of_b (hgs : GadgetsOK gs) {bd : Nat} (hbd : bd ≤ dim) {Fs : Nat} {env : VarEnv}
    {off c : Nat} {W : List Nat}
    {b : Circ} (hb : callOK gs b = true) (h : bodyChkB gs ae bd Fs env off c W b = true)
    (B : BaseCom dim) (hB : GAt gs ae dim env off b B) : Fct c W B := by
  unfold bodyChkB at h
  split at h
  · rename_i ws cf hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := srcChk_sound hgs hbd Fs env off b B (ws, cf) hb hB hs
    refine ⟨h2 h.1.1, fun hm ↦ h.1.2 (h1 c (leafWires_sub_allW B c hm)), fun w hw hm ↦ ?_⟩
    have := h.2 w hw
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this (h1 w (leafWires_sub_allW B w hm))
  · cases h

theorem progOK_of_b {anc : GExpr} {W : List Nat} {Fw Fs : Nat} (hgs : GadgetsOK gs) {bd : Nat}
    (hbd : bd ≤ dim) :
    ∀ (F : Nat) (env : VarEnv) (off : Nat) (c : Circ), callOK gs c = true →
      progOKB slots gs gs' S ae bd anc W Fw Fs F env off c = true →
      ProgOK slots gs gs' S ae dim anc W F env off c := by
  intro F
  induction F with
  | zero => intro _ _ _ _ h; simp [progOKB] at h
  | succ F ih =>
    intro env off c hc h
    cases c with
    | ctrl cw b =>
        by_cases hrz : ∃ q k, b = .Rz q k
        · obtain ⟨q, k, rfl⟩ := hrz; trivial
        · have hb : ∀ q k, b ≠ .Rz q k := fun q k e ↦ hrz ⟨q, k, e⟩
          have hb' : callOK gs b = true := by simpa [callOK] using hc
          have e1 : progOKB slots gs gs' S ae bd anc W Fw Fs (F + 1) env off (.ctrl cw b) =
              (RzHeadFree b && decide (off + cw.eval env ae < bd) && !W.contains (off + cw.eval env ae) &&
                noBindB cw anc b &&
                winOKB slots gs gs' S ae Fw env off (cw.eval env ae) (anc.eval env ae) W b &&
                bodyChkB gs ae bd Fs env off (off + cw.eval env ae) W b) := by
            cases b <;> first | exact absurd rfl (hb _ _) | rfl
          have e2 : ProgOK slots gs gs' S ae dim anc W (F + 1) env off (.ctrl cw b) =
              (RzHeadFree b = true ∧ off + cw.eval env ae < dim ∧ off + cw.eval env ae ∉ W ∧
                NoBind cw anc b ∧
                (∃ Fw, WinOK slots gs gs' S ae Fw env off (cw.eval env ae) (anc.eval env ae) W b) ∧
                ∀ B : BaseCom dim, GAt gs ae dim env off b B → Fct (off + cw.eval env ae) W B) := by
            cases b <;> first | exact absurd rfl (hb _ _) | rfl
          rw [e1] at h
          rw [e2]
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at h
          exact ⟨h.1.1.1.1.1, lt_of_lt_of_le h.1.1.1.1.2 hbd, h.1.1.1.2, noBind_of_b h.1.1.2,
            ⟨Fw, winOK_of_b _ _ _ _ _ _ _ h.1.2⟩, fct_of_b hgs hbd hb' h.2⟩
    | seq x y =>
        simp only [progOKB, Bool.and_eq_true] at h
        simp only [callOK, Bool.and_eq_true] at hc
        exact ⟨ih _ _ _ hc.1 h.1, ih _ _ _ hc.2 h.2⟩
    | ite p x y =>
        simp only [progOKB] at h
        simp only [callOK, Bool.and_eq_true] at hc
        simp only [ProgOK]
        split
        · rename_i hp; simp only [hp, if_true] at h; exact ih _ _ _ hc.1 h
        · rename_i hp; simp only [hp, Bool.false_eq_true, if_false] at h; exact ih _ _ _ hc.2 h
    | forRange v lo hi b =>
        simp only [progOKB, List.all_eq_true, List.mem_range] at h
        simp only [callOK] at hc
        exact fun k hk ↦ ih _ _ _ hc (h k hk)
    | forRangeH v lo hi b =>
        simp only [progOKB, List.all_eq_true, List.mem_range] at h
        simp only [callOK] at hc
        exact fun k hk ↦ ih _ _ _ hc (h k hk)
    | forRangeDown v hi b =>
        simp only [progOKB, List.all_eq_true, List.mem_range] at h
        simp only [callOK] at hc
        exact fun k hk ↦ ih _ _ _ hc (h k hk)
    | _ => trivial

/-- `NoTouch` of the whole execution, from the checker. -/
theorem noTouch_of_b (hgs : GadgetsOK gs) {bd : Nat} (hbd : bd ≤ dim) {Fs : Nat} {env : VarEnv}
    {off : Nat} {W : List Nat}
    {c : Circ} (hc : callOK gs c = true) {ws : List Nat} {cf : Bool}
    (hs : srcChk gs ae bd Fs env off c = some (ws, cf)) (hW : W.all (fun w ↦ !ws.contains w) = true)
    (C : BaseCom dim) (hC : GAt gs ae dim env off c C) : NoTouch W C := by
  obtain ⟨h1, -⟩ := srcChk_sound hgs hbd Fs env off c C (ws, cf) hc hC hs
  intro w hw hm
  have := List.all_eq_true.mp hW w hw
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact this (h1 w hm)

end FormalRV.Descent.Passes.P2bContract
