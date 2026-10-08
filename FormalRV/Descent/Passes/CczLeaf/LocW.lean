import FormalRV.Descent.Passes.CczLeaf.Level
import FormalRV.Descent.Passes.LocatedAdmit

/-!
# The data condition under the window rule

Every block P5 lays for a run whose rotations act on the data, with or without `S-CCZ` and
`S-CCX`, instantiates to instructions with the data condition (`W_selectRun`).  ⚠ Not for `S-ACCX`
(`tof = .auto`): the data condition of its template is not proved, so both theorems take
`tof ≠ .auto`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable {genv : PPMGadgetEnv} {ae : ArrEnv} {D : Nat}

/-- The ground `|CCZ>` template has the data condition when its operands are on the data. -/
theorem ccz_DOK {off : Nat} (s m : Nat → GExpr) (a b c : GExpr)
    (ha : off + a.eval [] ae < D) (hb : off + b.eval [] ae < D) (hc : off + c.eval [] ae < D) :
    ∀ x ∈ cczList s m a b c, DOK ae D off x := by
  have hq : ∀ u v : GExpr, off + u.eval [] ae < D → off + v.eval [] ae < D →
      AxisOK ae D [] off [⟨u, .z, .q⟩, ⟨v, .z, .q⟩] := by
    intro u v hu hv f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨rfl, hu⟩
    · exact ⟨rfl, hv⟩
  have h1 : ∀ u : GExpr, off + u.eval [] ae < D → AxisOK ae D [] off [⟨u, .z, .q⟩] := by
    intro u hu f hf
    simp only [List.mem_singleton] at hf
    subst hf
    exact ⟨rfl, hu⟩
  have cz : ∀ (s' m' : Nat → GExpr) (u v : GExpr), off + u.eval [] ae < D →
      off + v.eval [] ae < D → ∀ x ∈ czList s' m' u v, DOK ae D off x := by
    intro s' m' u v hu hv x hx
    simp only [czList, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact quarter_DOK _ _ _ _ (h1 u hu) x hx
    · exact quarter_DOK _ _ _ _ (h1 v hv) x hx
    · exact quarter_DOK _ _ _ _ (hq u v hu hv) x hx
  have meas2 : ∀ (u s0 k : GExpr), off + u.eval [] ae < D →
      DOK ae D off (.measP [⟨u, .z, .q⟩, ⟨s0, .z, .anc⟩] ⟨k, .m⟩) := by
    intro u s0 k hu
    simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simpa [FacOK] using hu
    · exact fac_anc ae D off _ _
  have meas1 : ∀ (s0 k : GExpr), DOK ae D off (.measP [⟨s0, .x, .anc⟩] ⟨k, .m⟩) := by
    intro s0 k
    simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hf
    subst hf
    exact fac_anc ae D off _ _
  have fr : ∀ (k u : GExpr), off + u.eval [] ae < D →
      DOK ae D off (.cond ⟨k, .m⟩ (.frameP [⟨u, .z, .q⟩])) := by
    intro k u hu
    simp only [GOK]
    exact ⟨by simp, axisOK_fac (h1 u hu)⟩
  have fr2 : ∀ (k k' u : GExpr), off + u.eval [] ae < D →
      DOK ae D off (.cond ⟨k, .m⟩ (.cond ⟨k', .m⟩ (.frameP [⟨u, .z, .q⟩]))) := by
    intro k k' u hu
    simp only [GOK]
    exact ⟨by simp, by simp, axisOK_fac (h1 u hu)⟩
  have blk : ∀ (k : GExpr) (s' m' : Nat → GExpr) (u v : GExpr), off + u.eval [] ae < D →
      off + v.eval [] ae < D →
      DOK ae D off (.cond ⟨k, .m⟩ (QParamPPMAST.seqAll (czList s' m' u v))) := by
    intro k s' m' u v hu hv
    simp only [GOK]
    exact ⟨by simp, GOK_seqAll _ (cz s' m' u v hu hv)⟩
  intro x hx
  simp only [cczList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · simp [GOK]
  · exact meas2 _ _ _ ha
  · exact meas2 _ _ _ hb
  · exact meas2 _ _ _ hc
  · exact meas1 _ _
  · exact meas1 _ _
  · exact meas1 _ _
  · exact fr _ _ ha
  · exact fr _ _ hb
  · exact fr _ _ hc
  · exact blk _ _ _ _ _ hb hc
  · exact blk _ _ _ _ _ ha hc
  · exact blk _ _ _ _ _ ha hb
  · exact fr2 _ _ _ hc
  · exact fr2 _ _ _ hb
  · exact fr2 _ _ _ ha

/-- The ground S-CCX template has the data condition when its operands are on the data. -/
theorem ccx_DOK {off : Nat} (s m : Nat → GExpr) (a b t : GExpr)
    (ha : off + a.eval [] ae < D) (hb : off + b.eval [] ae < D) (ht : off + t.eval [] ae < D) :
    ∀ x ∈ ccxList s m a b t, DOK ae D off x := by
  have hq : ∀ (u v : GExpr) (k₁ k₂ : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      off + v.eval [] ae < D → AxisOK ae D [] off [⟨u, k₁, .q⟩, ⟨v, k₂, .q⟩] := by
    intro u v k₁ k₂ hu hv f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨rfl, hu⟩
    · exact ⟨rfl, hv⟩
  have h1 : ∀ (u : GExpr) (k : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      AxisOK ae D [] off [⟨u, k, .q⟩] := by
    intro u k hu f hf
    simp only [List.mem_singleton] at hf
    subst hf
    exact ⟨rfl, hu⟩
  have cz : ∀ (s' m' : Nat → GExpr) (u v : GExpr), off + u.eval [] ae < D →
      off + v.eval [] ae < D → ∀ x ∈ czList s' m' u v, DOK ae D off x := by
    intro s' m' u v hu hv x hx
    simp only [czList, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact quarter_DOK _ _ _ _ (h1 u .z hu) x hx
    · exact quarter_DOK _ _ _ _ (h1 v .z hv) x hx
    · exact quarter_DOK _ _ _ _ (hq u v .z .z hu hv) x hx
  have cn : ∀ (s' m' : Nat → GExpr) (u v : GExpr), off + u.eval [] ae < D →
      off + v.eval [] ae < D → ∀ x ∈ cnotList s' m' u v, DOK ae D off x := by
    intro s' m' u v hu hv x hx
    simp only [cnotList, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact quarter_DOK _ _ _ _ (hq u v .z .x hu hv) x hx
    · exact quarter_DOK _ _ _ _ (h1 u .z hu) x hx
    · exact quarter_DOK _ _ _ _ (h1 v .x hv) x hx
  have meas2 : ∀ (u s0 k : GExpr) (kd : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      DOK ae D off (.measP [⟨u, kd, .q⟩, ⟨s0, .z, .anc⟩] ⟨k, .m⟩) := by
    intro u s0 k kd hu
    simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simpa [FacOK] using hu
    · exact fac_anc ae D off _ _
  have meas1 : ∀ (s0 k : GExpr), DOK ae D off (.measP [⟨s0, .x, .anc⟩] ⟨k, .m⟩) := by
    intro s0 k
    simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hf
    subst hf
    exact fac_anc ae D off _ _
  have fr : ∀ (k u : GExpr) (kd : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      DOK ae D off (.cond ⟨k, .m⟩ (.frameP [⟨u, kd, .q⟩])) := by
    intro k u kd hu
    simp only [GOK]
    exact ⟨by simp, axisOK_fac (h1 u kd hu)⟩
  have fr2 : ∀ (k k' u : GExpr) (kd : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      DOK ae D off (.cond ⟨k, .m⟩ (.cond ⟨k', .m⟩ (.frameP [⟨u, kd, .q⟩]))) := by
    intro k k' u kd hu
    simp only [GOK]
    exact ⟨by simp, by simp, axisOK_fac (h1 u kd hu)⟩
  have blk : ∀ (k : GExpr) (s' m' : Nat → GExpr) (u v : GExpr), off + u.eval [] ae < D →
      off + v.eval [] ae < D →
      DOK ae D off (.cond ⟨k, .m⟩ (QParamPPMAST.seqAll (czList s' m' u v))) := by
    intro k s' m' u v hu hv
    simp only [GOK]
    exact ⟨by simp, GOK_seqAll _ (cz s' m' u v hu hv)⟩
  have blkx : ∀ (k : GExpr) (s' m' : Nat → GExpr) (u v : GExpr), off + u.eval [] ae < D →
      off + v.eval [] ae < D →
      DOK ae D off (.cond ⟨k, .m⟩ (QParamPPMAST.seqAll (cnotList s' m' u v))) := by
    intro k s' m' u v hu hv
    simp only [GOK]
    exact ⟨by simp, GOK_seqAll _ (cn s' m' u v hu hv)⟩
  intro x hx
  simp only [ccxList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · simp [GOK]
  · exact meas2 _ _ _ _ ha
  · exact meas2 _ _ _ _ hb
  · exact meas2 _ _ _ _ ht
  · exact meas1 _ _
  · exact meas1 _ _
  · exact meas1 _ _
  · exact fr _ _ _ ha
  · exact fr _ _ _ hb
  · exact fr _ _ _ ht
  · exact blkx _ _ _ _ _ hb ht
  · exact blkx _ _ _ _ _ ha ht
  · exact blk _ _ _ _ _ ha hb
  · exact fr2 _ _ _ _ ht
  · exact fr2 _ _ _ _ hb
  · exact fr2 _ _ _ _ ha

/-- One rotation's own template has the claim. -/
theorem W.select1 (env : VarEnv) (off : Nat) (σ : Cursor) (r : RotSym) (n mn : Nat)
    (hax : AxisOK ae D env off r.axis) :
    W genv ae D env off ((select r).inst (.add σ.anc (.lit n)) (.add σ.recd (.lit mn))) := by
  rcases select_cases r with hp | hs
  · have h := W.block (genv := genv) env off σ [r] n mn
      (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hp)
      (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hax)
    simpa [blockList, QParamPPMAST.seqAll] using h
  · have h := W.synth (genv := genv) env off σ n mn [r]
      (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hs)
      (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hax)
    simpa [blockList, QParamPPMAST.seqAll] using h

theorem W.cons {env : VarEnv} {off : Nat} {x : QParamPPMAST} {L : List QParamPPMAST}
    (hx : W genv ae D env off x) (hL : W genv ae D env off (QParamPPMAST.seqAll L)) :
    W genv ae D env off (QParamPPMAST.seqAll (x :: L)) := by
  cases L with
  | nil => simpa [QParamPPMAST.seqAll] using hx
  | cons y ys => simpa [QParamPPMAST.seqAll] using W.seq hx hL

/-- ★ **Every block P5 lays, with or without `S-CCZ` and `S-CCX`, has the claim** when the run's
rotations act on the data. -/
theorem W_selectRun (env : VarEnv) (off : Nat) (σ : Cursor) (ccz : Bool) (tof : TofForm)
    (htof : tof ≠ .auto) (d : PauliAlgebra.DistinctWires) :
    ∀ (fuel : Nat) (rs : List RotSym) (n mn : Nat), (∀ r ∈ rs, AxisOK ae D env off r.axis) →
      W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (selectRunF ccz tof d fuel rs)))
  | fuel, [], _, _, _ => by
      cases fuel <;> exact W.skip env off
  | 0, _ :: _, _, _, _ => W.skip env off
  | fuel + 1, r :: rs, n, mn, hax => by
      cases hmx : (if tof.window then matchCcx d (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, t⟩, rest⟩ := v
        have hmx' : matchCcx d (r :: rs) = some ((a, b, t), rest) := by
          cases hw : tof.window
          · simp [hw] at hmx
          · simpa [hw] using hmx
        obtain ⟨e₁, e₂, e₃, e₄, e₅, fneg, hrs, -⟩ := matchCcx_spec hmx'
        have hax' : ∀ x ∈ ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest,
            AxisOK ae D env off x.axis := fun x hx ↦ hax x (hrs ▸ hx)
        have e : selectRunF ccz tof d (fuel + 1) (r :: rs) =
            .ccxTel a b t :: selectRunF ccz tof d fuel rest := by
          simp only [selectRunF, hmx, TofForm.tmpl_of_ne_auto htof]
        rw [e]
        simp only [blockList]
        have op : ∀ u, (⟨false, .lit 3, [⟨u, .z, .q⟩]⟩ : RotSym) ∈
            ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg → off + u.eval env ae < D := fun u hu ↦
          (hax' _ (List.mem_append_left _ hu) ⟨u, .z, .q⟩ (by simp)).2
        have head : W genv ae D env off (Tmpl.inst (.add σ.anc (.lit n))
            (.add σ.recd (.lit mn)) (.ccxTel a b t)) :=
          ⟨_, ⟨_, inst_ccx genv ae env 0 _ _ a b t⟩, ccx_DOK _ _ _ _ _
            (by simpa [litE, nexpr_eval] using op a (by simp [ccxWindow, cczRotsSym]))
            (by simpa [litE, nexpr_eval] using op b (by simp [ccxWindow, cczRotsSym]))
            (by simpa [litE, nexpr_eval] using op t (by simp [ccxWindow, cczRotsSym]))⟩
        exact W.cons head (W_selectRun env off σ ccz tof htof d fuel rest _ _
          (fun x hx ↦ hax' x (List.mem_append_right _ hx)))
      | none =>
      cases hmc : (if ccz then matchCcz d (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, c⟩, rest⟩ := v
        have hccz : ccz = true := by
          cases ccz
          · simp at hmc
          · rfl
        subst hccz
        simp only [if_true] at hmc
        obtain ⟨hrs, -, -, -⟩ := matchCcz_spec hmc
        have hax' : ∀ x ∈ cczRotsSym a b c ++ rest, AxisOK ae D env off x.axis :=
          fun x hx ↦ hax x (hrs ▸ hx)
        have e : selectRunF true tof d (fuel + 1) (r :: rs) =
            .cczTel a b c :: selectRunF true tof d fuel rest := by
          simp only [selectRunF, hmx, if_true, hmc]
        rw [e]
        simp only [blockList]
        have op : ∀ u, (⟨false, .lit 3, [⟨u, .z, .q⟩]⟩ : RotSym) ∈ cczRotsSym a b c →
            off + u.eval env ae < D := fun u hu ↦
          (hax' _ (List.mem_append_left _ hu) ⟨u, .z, .q⟩ (by simp)).2
        have head : W genv ae D env off (Tmpl.inst (.add σ.anc (.lit n))
            (.add σ.recd (.lit mn)) (.cczTel a b c)) :=
          ⟨_, ⟨_, inst_ccz genv ae env 0 _ _ a b c⟩, ccz_DOK _ _ _ _ _
            (by simpa [litE, nexpr_eval] using op a (by simp [cczRotsSym]))
            (by simpa [litE, nexpr_eval] using op b (by simp [cczRotsSym]))
            (by simpa [litE, nexpr_eval] using op c (by simp [cczRotsSym]))⟩
        exact W.cons head (W_selectRun env off σ true tof htof d fuel rest _ _
          (fun x hx ↦ hax' x (List.mem_append_right _ hx)))
      | none =>
        have e : selectRunF ccz tof d (fuel + 1) (r :: rs) =
            select r :: selectRunF ccz tof d fuel rs := by
          simp only [selectRunF, hmx, hmc]
        rw [e]
        simp only [blockList]
        exact W.cons (W.select1 (genv := genv) env off σ r n mn (hax r (by simp)))
          (W_selectRun env off σ ccz tof htof d fuel rs _ _ (fun x hx ↦ hax x (by simp [hx])))

/-- A checked run's block, with or without `S-CCZ` and `S-CCX`, has the claim. -/
theorem W_selC (env : VarEnv) (off : Nat) (σ : Cursor) (ccz : Bool) (tof : TofForm)
    (htof : tof ≠ .auto) (c : Circ) (n mn : Nat)
    (hc : check D env ae off c = true) :
    W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (selC ccz tof c))) :=
  W_selectRun env off σ ccz tof htof _ _ (merged c) n mn (check_axes hc)

#verify_clean W_selectRun

end FormalRV.Descent.Passes
