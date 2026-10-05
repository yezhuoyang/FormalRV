import FormalRV.Descent.Passes.P2bContract.SrcWires

/-!
# A checker for the wires and the well-typedness of a source execution

`srcChk gs ae dim F env off c` walks the source like `P2bSlots.wiresAt` and returns `(ws, cf)`:
every wire a gate, a measurement or a record of the execution names lies in `ws`, and if no `ctrl`
was met (`cf`) every gate is on distinct wires below `dim`.  `srcChk_sound` proves it.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Framework.BaseUCom (WellTyped_seq_iff WellTyped_app1_iff WellTyped_app2_iff)

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- One gate's wires: distinct, below `dim`. -/
def gateOK (dim : Nat) (ws : List Nat) : Bool := ws.all (fun w ↦ decide (w < dim)) && decide ws.Nodup

/-- Concatenate the wire lists and conjoin the flags; `none` if any is. -/
def collect2 {α : Type} (f : α → Option (List Nat × Bool)) : List α → Option (List Nat × Bool)
  | [] => some ([], true)
  | a :: as =>
      match f a, collect2 f as with
      | some (x, b), some (xs, bs) => some (x ++ xs, b && bs)
      | _, _ => none

def srcChk (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) :
    Nat → VarEnv → Nat → Circ → Option (List Nat × Bool)
  | 0, _, _, _ => none
  | F + 1, env, off, c =>
    match c with
    | .skip => some ([], true)
    | .X q => if gateOK dim [off + q.eval env ae] then some ([off + q.eval env ae], true) else none
    | .H q => if gateOK dim [off + q.eval env ae] then some ([off + q.eval env ae], true) else none
    | .Rz q _ => if gateOK dim [off + q.eval env ae] then some ([off + q.eval env ae], true) else none
    | .CX a b =>
        if gateOK dim [off + a.eval env ae, off + b.eval env ae] then
          some ([off + a.eval env ae, off + b.eval env ae], true) else none
    | .CCX a b t =>
        if gateOK dim [off + a.eval env ae, off + b.eval env ae, off + t.eval env ae] then
          some ([off + a.eval env ae, off + b.eval env ae, off + t.eval env ae], true) else none
    | .measure q k =>
        if gateOK dim [off + q.eval env ae] && gateOK dim [k.eval env ae] then
          some ([off + q.eval env ae, k.eval env ae], true) else none
    | .cif k b => (srcChk gs ae dim F env off b).map (fun r ↦ (k.eval env ae :: r.1, r.2))
    | .ctrl cw (.Rz q _) => some ([off + cw.eval env ae, off + q.eval env ae], false)
    | .ctrl cw b =>
        if RzHeadFree b then (srcChk gs ae dim F env off b).map (fun r ↦ ((off + cw.eval env ae) :: r.1, false))
        else none
    | .embed o b => srcChk gs ae dim F env (off + o.eval env ae) b
    | .seq a b =>
        match srcChk gs ae dim F env off a, srcChk gs ae dim F env off b with
        | some (x, p), some (y, q) => some (x ++ y, p && q)
        | _, _ => none
    | .ite p a b => if p.eval env ae then srcChk gs ae dim F env off a else srcChk gs ae dim F env off b
    | .forRange v lo hi b =>
        collect2 (fun k ↦ srcChk gs ae dim F ((v, lo.eval env ae + k) :: env) off b)
          (List.range (hi.eval env ae - lo.eval env ae))
    | .forRangeH v lo hi b =>
        collect2 (fun k ↦ srcChk gs ae dim F ((v, lo.eval env ae + k) :: env) off b)
          (List.range (hi.eval env ae - lo.eval env ae))
    | .forRangeDown v hi b =>
        collect2 (fun k ↦ srcChk gs ae dim F ((v, k) :: env) off b) (List.range (hi.eval env ae))
    | .call n args _ =>
        match gs.find n with
        | some d => srcChk gs ae dim F (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) off d.body
        | none => none
    | _ => none

/-- The two facts a checked execution has. -/
def ChkFacts (C : BaseCom dim) (r : List Nat × Bool) : Prop :=
  (∀ w ∈ allW C, w ∈ r.1) ∧ (r.2 = true → Com.LeafWT C)

theorem collect2_mem {α : Type} (f : α → Option (List Nat × Bool)) :
    ∀ (l : List α) (r : List Nat × Bool), collect2 f l = some r →
      ∀ a ∈ l, ∃ x, f a = some x ∧ (∀ w ∈ x.1, w ∈ r.1) ∧ (r.2 = true → x.2 = true)
  | [], _, _, a, ha => absurd ha (by simp)
  | b :: bs, r, h, a, ha => by
      simp only [collect2] at h
      cases hb : f b with
      | none => simp [hb] at h
      | some x =>
        cases hbs : collect2 f bs with
        | none => simp [hb, hbs] at h
        | some xs =>
          obtain ⟨x1, x2⟩ := x
          obtain ⟨xs1, xs2⟩ := xs
          simp only [hb, hbs, Option.some.injEq] at h
          subst h
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨_, hb, fun w hw ↦ List.mem_append_left _ hw, fun h2 ↦ by
              simp only [Bool.and_eq_true] at h2; exact h2.1⟩
          · obtain ⟨y, hy, hw, hf⟩ := collect2_mem f bs _ hbs a ha'
            exact ⟨y, hy, fun w hw' ↦ List.mem_append_right _ (hw w hw'), fun h2 ↦ by
              simp only [Bool.and_eq_true] at h2; exact hf h2.2⟩

theorem facts_foldl (X : Nat → BaseCom dim) (r : List Nat × Bool) :
    ∀ (ks : List Nat) (S0 : BaseCom dim), ChkFacts S0 r → (∀ k ∈ ks, ChkFacts (X k) r) →
      ChkFacts (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S0) r
  | [], _, h, _ => h
  | k :: ks, S0, h, hk => facts_foldl X r ks _ (by
      obtain ⟨h1, h2⟩ := h
      obtain ⟨k1, k2⟩ := hk k (by simp)
      refine ⟨fun w hw ↦ ?_, fun hb ↦ ⟨h2 hb, k2 hb⟩⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact h1 w hw
      · exact k1 w hw) (fun j hj ↦ hk j (by simp [hj]))

theorem facts_foldr (X : Nat → BaseCom dim) (r : List Nat × Bool) :
    ∀ (ks : List Nat), (∀ k ∈ ks, ChkFacts (X k) r) →
      ChkFacts (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip) r
  | [], _ => ⟨fun w hw ↦ absurd hw (by simp [allW]), fun _ ↦ trivial⟩
  | k :: ks, hk => by
      obtain ⟨k1, k2⟩ := hk k (by simp)
      obtain ⟨t1, t2⟩ := facts_foldr X r ks (fun j hj ↦ hk j (by simp [hj]))
      refine ⟨fun w hw ↦ ?_, fun hb ↦ ⟨k2 hb, t2 hb⟩⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact k1 w hw
      · exact t1 w hw

theorem allW_eq_leafWires_of_measFree : ∀ (C : BaseCom dim), MeasFree C → allW C = C.leafWires
  | Com.cskip, _ => rfl
  | Com.embedU _, _ => rfl
  | Com.useq a b, h => by
      simp only [allW, Com.leafWires_useq, allW_eq_leafWires_of_measFree a h.1,
        allW_eq_leafWires_of_measFree b h.2]
  | Com.meas _ _ _, h => h.elim

theorem leafWires_sub_allW : ∀ (C : BaseCom dim) (w : Nat), w ∈ C.leafWires → w ∈ allW C
  | Com.cskip, _, h => h
  | Com.embedU _, _, h => h
  | Com.useq a b, w, h => by
      simp only [Com.leafWires_useq, List.mem_append] at h
      rcases h with h | h
      · exact List.mem_append_left _ (leafWires_sub_allW a w h)
      · exact List.mem_append_right _ (leafWires_sub_allW b w h)
  | Com.meas n a b, w, h => by
      simp only [Com.leafWires, List.mem_append] at h
      rcases h with h | h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (leafWires_sub_allW a w h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (leafWires_sub_allW b w h))

theorem gat_measure (env : VarEnv) (off : Nat) (q k : GExpr) :
    GAt gs ae dim env off (.measure q k)
      (Com.meas (off + q.eval env ae) (Com.embedU (BaseUCom.X (k.eval env ae))) Com.cskip) := by
  refine ⟨1, fun g hg ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro r; rfl

theorem srcChk_ctrl {bd F : Nat} {env : VarEnv} {off : Nat} {cw : GExpr} {b : Circ}
    (hb : ∀ q k, b ≠ .Rz q k) :
    srcChk gs ae bd (F + 1) env off (.ctrl cw b) =
      if RzHeadFree b then (srcChk gs ae bd F env off b).map (fun r ↦ ((off + cw.eval env ae) :: r.1, false))
      else none := by
  cases b <;> first | exact absurd rfl (hb _ _) | rfl

theorem wt_ccx_of {a b t : Nat} (ha : a < dim) (hb : b < dim) (ht : t < dim) (hab : a ≠ b)
    (hat : a ≠ t) (hbt : b ≠ t) : UCom.WellTyped dim (BaseUCom.CCX a b t : BaseUCom dim) := by
  simp only [BaseUCom.CCX, BaseUCom.CNOT, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, WellTyped_seq_iff,
    WellTyped_app1_iff, WellTyped_app2_iff]
  tauto

end FormalRV.Descent.Passes.P2bContract
