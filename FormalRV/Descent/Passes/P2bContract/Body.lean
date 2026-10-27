import FormalRV.Descent.Passes.P2bContract.Rel
import FormalRV.Descent.Passes.P2b.P2b
import FormalRV.Descent.Passes.SourceSubst

/-!
# P2b's body rule is sound: `ctrl c: b` and `ctrlOneG b` agree on the clean states

`body_rel`: if `CtrlOne slots anc cw b p` and the control-eliminated library executes `p` to `P`,
then the source library executes `b` to some `B`, both are measurement-free, and whenever `B` is
well typed and touches neither the control nor the clean wires `W` (`Fct`), the matrix of `P`
agrees with `|0⟩⟨0|_c + |1⟩⟨1|_c · B` on every state clean on `W`.

The induction is on the fuel of `WinOK`, the walk of the source along `ctrlOneG`'s arms (calls
inlined, as `P2bSlots.sitesUnder` walks it).  `WinOK` carries exactly the facts the rules use:
the frame's scratch wire is clean where a `CCX` uses it, each window's copy and scratch wires are
clean and distinct, each callee has its twin in the eliminated library, and the twin's two extra
formals are fresh.  Each is a checkable condition at a parameter point.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open FormalRV.QParamSpec.CorpusShorRow.ControlLift (leafWT_useq_iff leafWT_embedU_iff)
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Framework.BaseUCom (WellTyped_seq_iff WellTyped_app1_iff WellTyped_app2_iff)

variable {gs gs' : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-! ## §1. Leaf executions -/

section Leaves

variable (gs ae dim)

private theorem gat_of_one {env : VarEnv} {off : Nat} {c : Circ} {C : BaseCom dim}
    (h : ∀ g r, (elabAt gs ae (g + 1) env c).toBaseCom ae dim r off = some C) :
    GAt gs ae dim env off c C := by
  refine ⟨1, fun g hg ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  exact h g

theorem gat_X (env : VarEnv) (off : Nat) (q : GExpr) :
    GAt gs ae dim env off (.X q) (Com.embedU (BaseUCom.X (off + q.eval env ae))) :=
  gat_of_one gs ae dim (fun _ _ ↦ rfl)

theorem gat_CX (env : VarEnv) (off : Nat) (a b : GExpr) :
    GAt gs ae dim env off (.CX a b)
      (Com.embedU (BaseUCom.CNOT (off + a.eval env ae) (off + b.eval env ae))) :=
  gat_of_one gs ae dim (fun _ _ ↦ rfl)

theorem gat_CCX (env : VarEnv) (off : Nat) (a b t : GExpr) :
    GAt gs ae dim env off (.CCX a b t)
      (Com.embedU (BaseUCom.CCX (off + a.eval env ae) (off + b.eval env ae) (off + t.eval env ae))) :=
  gat_of_one gs ae dim (fun _ _ ↦ rfl)

theorem gat_H (env : VarEnv) (off : Nat) (q : GExpr) :
    GAt gs ae dim env off (.H q) (Com.embedU (BaseUCom.H (off + q.eval env ae))) :=
  gat_of_one gs ae dim (fun _ _ ↦ rfl)

theorem gat_Rz (env : VarEnv) (off : Nat) (q k : GExpr) :
    GAt gs ae dim env off (.Rz q k)
      (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env ae))) (off + q.eval env ae))) :=
  gat_of_one gs ae dim (fun _ _ ↦ rfl)

theorem gat_crz (env : VarEnv) (off : Nat) (cw q k : GExpr) :
    GAt gs ae dim env off (.ctrl cw (.Rz q k))
      (Com.embedU (crzU (off + cw.eval env ae) (off + q.eval env ae)
        (-(Real.pi / (2 : ℝ) ^ (k.eval env ae))))) := by
  refine ⟨2, fun g hg ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  intro r; rfl

end Leaves

/-! ## §2. The controlled Hadamard's lowering -/

/-- `Rz t k`'s lowering. -/
noncomputable def eR (k t : Nat) : BaseCom dim := Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ k)) t)

noncomputable def eH (t : Nat) : BaseCom dim := Com.embedU (BaseUCom.H t)

noncomputable def negCom (t : Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq (Com.useq (eR 1 t) (eH t)) (eR 2 t)) (eH t))
    (Com.useq (eR 0 t) (eR 1 t))

noncomputable def posCom (t : Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq (Com.useq (eR 1 t) (eH t))
      (Com.useq (Com.useq (eR 0 t) (eR 1 t)) (eR 2 t))) (eH t))
    (Com.useq (eR 0 t) (eR 1 t))

/-- `ctrlH c t`'s lowering. -/
noncomputable def hCom (c t : Nat) : BaseCom dim :=
  Com.useq (Com.useq (negCom t) (Com.embedU (crzU c t (-(Real.pi / (2 : ℝ) ^ 0))))) (posCom t)

theorem gat_ctrlH (env : VarEnv) (off : Nat) (cw q : GExpr) :
    GAt gs ae dim env off (ctrlH cw q) (hCom (off + cw.eval env ae) (off + q.eval env ae)) := by
  have r : ∀ k : Nat, GAt gs ae dim env off (.Rz q (.lit k)) (eR k (off + q.eval env ae)) :=
    fun k ↦ gat_Rz gs ae dim env off q (.lit k)
  have h : GAt gs ae dim env off (.H q) (eH (off + q.eval env ae)) := gat_H gs ae dim env off q
  exact ((((((r 1).seq h).seq (r 2)).seq h).seq ((r 0).seq (r 1))).seq
    (gat_crz gs ae dim env off cw q (.lit 0))).seq
    (((((r 1).seq h).seq (((r 0).seq (r 1)).seq (r 2))).seq h).seq ((r 0).seq (r 1)))

theorem uc_eval_H (t : Nat) : uc_eval (BaseUCom.H t : BaseUCom dim) = pad_u dim t hMatrix := by
  show pad_u dim t (rotation (Real.pi / 2) 0 Real.pi) = _
  rw [rotation_H]

theorem comMat_eR (k t : Nat) : comMat (eR k t : BaseCom dim) = pad_u dim t (Rk k) := rfl

theorem comMat_eH (t : Nat) : comMat (eH t : BaseCom dim) = pad_u dim t hMatrix := uc_eval_H t

theorem comMat_negCom (t : Nat) : comMat (negCom t : BaseCom dim) = pad_u dim t Uneg := by
  simp only [negCom, comMat_useq, comMat_eR, comMat_eH, pad_u_mul_pad_u, Uneg, Matrix.mul_assoc]

theorem comMat_posCom (t : Nat) : comMat (posCom t : BaseCom dim) = pad_u dim t Upos := by
  simp only [posCom, comMat_useq, comMat_eR, comMat_eH, pad_u_mul_pad_u, Upos, Matrix.mul_assoc]

theorem comMat_hCom {c t : Nat} (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    comMat (hCom c t : BaseCom dim) = frameM dim c (pad_u dim t hMatrix) := by
  rw [hCom, comMat_useq, comMat_useq, comMat_negCom, comMat_posCom, comMat_embedU,
    crz_frame hc ht hct, uc_eval_Rz]
  exact ctrlH_frame ht hct

theorem measFree_hCom (c t : Nat) : MeasFree (hCom c t : BaseCom dim) := by
  simp only [hCom, negCom, posCom, eR, eH, MeasFree, and_self]

/-! ## §3. Well-typedness of the leaves -/

theorem wt_app1 {u : BaseUnitary 1} {t : Nat} (h : Com.LeafWT (Com.embedU (UCom.app1 u t : BaseUCom dim))) :
    t < dim := (WellTyped_app1_iff u t).mp h

theorem wt_cnot {a t : Nat} (h : Com.LeafWT (Com.embedU (BaseUCom.CNOT a t : BaseUCom dim))) :
    a < dim ∧ t < dim ∧ a ≠ t := (WellTyped_app2_iff _ a t).mp h

theorem wt_ccx {a b t : Nat} (h : Com.LeafWT (Com.embedU (BaseUCom.CCX a b t : BaseUCom dim))) :
    a < dim ∧ b < dim ∧ t < dim ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t := by
  have h' : UCom.WellTyped dim (BaseUCom.CCX a b t : BaseUCom dim) := h
  simp only [BaseUCom.CCX, BaseUCom.CNOT, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, WellTyped_seq_iff,
    WellTyped_app1_iff, WellTyped_app2_iff] at h'
  tauto

theorem mem_support_ccx (a b t : Nat) :
    a ∈ (BaseUCom.CCX a b t : BaseUCom dim).support ∧ b ∈ (BaseUCom.CCX a b t : BaseUCom dim).support ∧
      t ∈ (BaseUCom.CCX a b t : BaseUCom dim).support := by
  simp [BaseUCom.CCX, BaseUCom.CNOT, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, UCom.support]

/-! ## §4. Environments -/

theorem eval_var_lookup (e : VarEnv) (x : String) :
    (GExpr.var x).eval e ae = ((e.find? (fun p ↦ p.1 == x)).map (·.2)).getD 0 := rfl

/-- The twin's environment, reordered: its two extra formals first. -/
def twinEnv (ae : ArrEnv) (d : GadgetDef) (args : List GExpr) (env : VarEnv) (cv av : Nat) : VarEnv :=
  (ctlCwParam, cv) :: (ctlAncParam, av) :: (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env)

theorem ctl_params_ne : ctlCwParam ≠ ctlAncParam := by decide

theorem find_zip_none {params : List String} {vals : List Nat} {x : String} (hx : x ∉ params) :
    (params.zip vals).find? (fun p ↦ p.1 == x) = none := by
  rw [List.find?_eq_none]
  intro a ha
  have := (List.of_mem_zip ha).1
  simp only [beq_iff_eq]
  intro e
  exact hx (e ▸ this)

theorem twin_env_agree (d : GadgetDef) (args : List GExpr) (cwA ancA : GExpr) (env : VarEnv)
    (hlen : d.params.length = args.length) (hcw : ctlCwParam ∉ d.params) (hanc : ctlAncParam ∉ d.params)
    (xs : List String) :
    Agrees xs ((d.params ++ [ctlCwParam, ctlAncParam]).zip
        ((args ++ [cwA, ancA]).map (fun e ↦ e.eval env ae)) ++ env)
      (twinEnv ae d args env (cwA.eval env ae) (ancA.eval env ae)) := by
  intro x _
  have hl : d.params.length = (args.map (fun e ↦ e.eval env ae)).length := by simp [hlen]
  rw [eval_var_lookup, eval_var_lookup, List.map_append, List.zip_append hl, twinEnv]
  by_cases h1 : x = ctlCwParam
  · subst h1
    simp [List.find?_append, find_zip_none hcw, List.find?]
  · by_cases h2 : x = ctlAncParam
    · subst h2
      simp [List.find?_append, find_zip_none hanc, List.find?, Ne.symm ctl_params_ne]
    · have e1 : (ctlCwParam == x) = false := beq_eq_false_iff_ne.mpr (fun e ↦ h1 e.symm)
      have e2 : (ctlAncParam == x) = false := beq_eq_false_iff_ne.mpr (fun e ↦ h2 e.symm)
      simp [List.find?_append, List.find?, e1, e2, List.zip_cons_cons]

theorem twin_env_agree_src (d : GadgetDef) (args : List GExpr) (env : VarEnv) (cv av : Nat)
    (xs : List String) (hcw : ctlCwParam ∉ xs) (hanc : ctlAncParam ∉ xs) :
    Agrees xs (twinEnv ae d args env cv av) (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) := by
  intro x hx
  have h1 : (ctlCwParam == x) = false := beq_eq_false_iff_ne.mpr (fun e ↦ hcw (e ▸ hx))
  have h2 : (ctlAncParam == x) = false := beq_eq_false_iff_ne.mpr (fun e ↦ hanc (e ▸ hx))
  rw [eval_var_lookup, eval_var_lookup, twinEnv]
  simp only [List.find?, h1, h2]

/-- Source execution reads only what the source reads. -/
theorem gat_agree {S : String → List String} (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true)
    (hS : NoCapture gs S) {c : Circ} (hc : callOK gs c = true) {e₁ e₂ : VarEnv}
    (h : Agrees (readsC S c) e₁ e₂) {off : Nat} {C : BaseCom dim} :
    GAt gs ae dim e₁ off c C ↔ GAt gs ae dim e₂ off c C := by
  have key : ∀ g, elabAt gs ae g e₁ c = elabAt gs ae g e₂ c :=
    fun g ↦ elab_agree S gs ae hok hS g c e₁ e₂ hc h
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, fun g hg r ↦ by rw [← key g]; exact hf g hg r⟩
  · rintro ⟨f, hf⟩; exact ⟨f, fun g hg r ↦ by rw [key g]; exact hf g hg r⟩

theorem isRev_ctlName (n : String) : isRev (ctlName n) = false := by
  simp [isRev, ctlName, ctlPrefix, ctlMark, revMark, List.isPrefixOf]

/-! ## §5. The conditions `ctrlOneG` relies on, at a parameter point -/

/-- The loop binders of a body, up to calls and windows. -/
def bindersC : Circ → List String
  | .seq a b => bindersC a ++ bindersC b
  | .ite _ a b => bindersC a ++ bindersC b
  | .forRange v _ _ b => v :: bindersC b
  | .forRangeH v _ _ b => v :: bindersC b
  | .forRangeDown v _ b => v :: bindersC b
  | _ => []

/-- No loop of the body rebinds a name the frame's control or scratch expression reads (else the
rewritten leaves would read the control at the loop's binding, the source at the frame's). -/
def NoBind (cwE ancE : GExpr) (b : Circ) : Prop :=
  ∀ v ∈ bindersC b, v ∉ cwE.freeVars [] ∧ v ∉ ancE.freeVars []

/-- The eliminated library holds the twin of `n = d` as P2b builds it. -/
def TwinOf (slots : SlotTable) (gs' : GadgetEnv) (n : String) (d : GadgetDef) : Prop :=
  ∃ t, gs'.find (ctlName n) = some t ∧ t.params = d.params ++ [ctlCwParam, ctlAncParam] ∧
    CtrlOne slots (.var ctlAncParam) (.var ctlCwParam) d.body t.body

/-- The twin's two extra formals are fresh in the callee: not formals, not read (globals of its
callees included), not rebound by a loop. -/
def FreshTwin (S : String → List String) (d : GadgetDef) : Prop :=
  ctlCwParam ∉ d.params ∧ ctlAncParam ∉ d.params ∧ ctlCwParam ∉ readsC S d.body ∧
    ctlAncParam ∉ readsC S d.body ∧ NoBind (.var ctlCwParam) (.var ctlAncParam) d.body

/-- ★ **The slot conditions along `ctrlOneG`'s arms, at a parameter point.**  `cv`/`av` are the
frame's control and scratch, relative to `off`; `W` the wires clean on entry.  A `CCX` needs the
scratch clean; a window needs its copy wire clean, and its inner frame is clean on `W` minus the
copy wire; every callee needs its twin and fresh twin formals. -/
def WinOK (slots : SlotTable) (gs gs' : GadgetEnv) (S : String → List String) (ae : ArrEnv) :
    Nat → VarEnv → Nat → Nat → Nat → List Nat → Circ → Prop
  | 0, _, _, _, _, _, _ => False
  | F + 1, env, off, cv, av, W, c =>
    match c with
    | .skip => True
    | .X _ => True
    | .CX _ _ => True
    | .H _ => True
    | .Rz _ _ => True
    | .CCX _ _ _ => off + av ∈ W
    | .seq x y => WinOK slots gs gs' S ae F env off cv av W x ∧ WinOK slots gs gs' S ae F env off cv av W y
    | .ite p x y =>
        if p.eval env ae then WinOK slots gs gs' S ae F env off cv av W x
        else WinOK slots gs gs' S ae F env off cv av W y
    | .forRange v lo hi b => ∀ k < hi.eval env ae - lo.eval env ae,
        WinOK slots gs gs' S ae F ((v, lo.eval env ae + k) :: env) off cv av W b
    | .forRangeH v lo hi b => ∀ k < hi.eval env ae - lo.eval env ae,
        WinOK slots gs gs' S ae F ((v, lo.eval env ae + k) :: env) off cv av W b
    | .forRangeDown v hi b => ∀ k < hi.eval env ae,
        WinOK slots gs gs' S ae F ((v, k) :: env) off cv av W b
    | .call n args _ => ∃ d, gs.find n = some d ∧ TwinOf slots gs' n d ∧ FreshTwin S d ∧
        WinOK slots gs gs' S ae F (twinEnv ae d args env cv av) off cv av W d.body
    | .embed o (.call n args _) => ∃ d, gs.find n = some d ∧ TwinOf slots gs' n d ∧ FreshTwin S d ∧
        off + o.eval env ae + (slots n).cw.eval env ae ∈ W ∧
        WinOK slots gs gs' S ae F
          (twinEnv ae d args env ((slots n).cw.eval env ae) ((slots n).anc.eval env ae))
          (off + o.eval env ae) ((slots n).cw.eval env ae) ((slots n).anc.eval env ae)
          (W.filter (fun w ↦ w ≠ off + o.eval env ae + (slots n).cw.eval env ae)) d.body
    | _ => False

/-! ## §6. The body theorem -/

variable {slots : SlotTable} {S : String → List String}

/-- The induction hypothesis of `body_rel`, at one fuel. -/
def BodyIH (slots : SlotTable) (gs gs' : GadgetEnv) (S : String → List String) (ae : ArrEnv)
    (dim F : Nat) : Prop :=
  ∀ (env : VarEnv) (off : Nat) (cwE ancE : GExpr) (W : List Nat) (b p : Circ) (P : BaseCom dim),
    CtrlOne slots ancE cwE b p → callOK gs b = true → NoBind cwE ancE b →
    WinOK slots gs gs' S ae F env off (cwE.eval env ae) (ancE.eval env ae) W b →
    (∀ w ∈ W, w < dim) → off + cwE.eval env ae < dim → off + cwE.eval env ae ∉ W →
    GAt gs' ae dim env off p P → ∃ B, GAt gs ae dim env off b B ∧ Rel (off + cwE.eval env ae) W B P

theorem eval_twin_cw (d : GadgetDef) (args : List GExpr) (env : VarEnv) (cv av : Nat) :
    (GExpr.var ctlCwParam).eval (twinEnv ae d args env cv av) ae = cv := by
  rw [eval_var_lookup, twinEnv]; simp [List.find?]

theorem eval_twin_anc (d : GadgetDef) (args : List GExpr) (env : VarEnv) (cv av : Nat) :
    (GExpr.var ctlAncParam).eval (twinEnv ae d args env cv av) ae = av := by
  have h : (ctlCwParam == ctlAncParam) = false := beq_eq_false_iff_ne.mpr ctl_params_ne
  rw [eval_var_lookup, twinEnv]; simp [List.find?, h]

/-- ★★ **A call to a twin.**  The twin's execution is its body's at the bound environment; its
body is `ctrlOneG` of the callee's, so one fuel level down the frame relation holds between the
callee's body and the twin's, with the twin's formals bound to the call's control and scratch. -/
theorem twin_step (hok : ∀ n d, gs.find n = some d → callOK gs d.body = true) (hS : NoCapture gs S)
    (hgs' : GadgetsOK gs') {F : Nat} (IH : BodyIH slots gs gs' S ae dim F)
    {n : String} {args : List GExpr} {d : GadgetDef} (hd : gs.find n = some d) (hr : isRev n = false)
    (hlen : d.params.length = args.length) (htw : TwinOf slots gs' n d) (hfr : FreshTwin S d)
    {env : VarEnv} {off : Nat} {cwA ancA : GExpr} {W : List Nat}
    (hwin : WinOK slots gs gs' S ae F (twinEnv ae d args env (cwA.eval env ae) (ancA.eval env ae)) off
      (cwA.eval env ae) (ancA.eval env ae) W d.body)
    (hW : ∀ w ∈ W, w < dim) (hc : off + cwA.eval env ae < dim) (hcW : off + cwA.eval env ae ∉ W)
    {P : BaseCom dim}
    (hP : GAt gs' ae dim env off (.call (ctlName n) (args ++ [cwA, ancA]) MapExpr.idM) P) :
    ∃ B, GAt gs ae dim env off (.call n args MapExpr.idM) B ∧ Rel (off + cwA.eval env ae) W B P := by
  obtain ⟨t, ht, htp, hder⟩ := htw
  obtain ⟨hcw, hanc, hcwr, hancr, hnb⟩ := hfr
  have hP1 := (GAt.call_iff gs' ae dim hgs' ht (isRev_ctlName n) env off P).mp hP
  rw [htp] at hP1
  obtain ⟨hok', S', hS'⟩ := hgs'
  have hP2 := (gat_agree hok' hS' (hok' _ t ht)
    (twin_env_agree d args cwA ancA env hlen hcw hanc _)).mp hP1
  have hcv := eval_twin_cw (ae := ae) d args env (cwA.eval env ae) (ancA.eval env ae)
  have hav := eval_twin_anc (ae := ae) d args env (cwA.eval env ae) (ancA.eval env ae)
  obtain ⟨B, hB, hrel⟩ := IH _ off (.var ctlCwParam) (.var ctlAncParam) W d.body t.body P hder
    (hok n d hd) hnb (by rw [hcv, hav]; exact hwin) hW (by rw [hcv]; exact hc)
    (by rw [hcv]; exact hcW) hP2
  refine ⟨B, ?_, by rw [hcv] at hrel; exact hrel⟩
  have hB' := (gat_agree hok hS (hok n d hd) (twin_env_agree_src d args env _ _ _ hcwr hancr)).mp hB
  exact (GAt.call_iff gs ae dim ⟨hok, S, hS⟩ hd hr env off B).mpr hB'

end FormalRV.Descent.Passes.P2bContract
