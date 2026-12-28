import FormalRV.Descent.Passes.CczLeaf.Level
import FormalRV.Descent.Passes.CczLeaf.AccxText
import FormalRV.Descent.Passes.CczLeaf.AndAlloc
import FormalRV.Descent.Passes.Noise.LocatedAdmit

/-!
# The data condition under the window rule

Every block P5 lays for a run whose rotations act on the data, with or without `S-CCZ` and
the Toffoli window rule (`S-CCX`, `S-ACCX`, or `S-AND` at the head of the run), and with the cat
form's rules under `.andOpen`, instantiates to instructions with the data condition
(`W_selectRunR`, `W_selectRun`, `W_selC`).  The templates: `ccz_DOK`, `ccx_DOK`, `accx_DOK`,
`and_DOK`, `quarterX_DOK`.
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

/-- The three quarters of a ground `CNOT` have the data condition when its wires are on the data. -/
theorem cnotList_DOK {off : Nat} (s m : Nat → GExpr) (u v : GExpr) (hu : off + u.eval [] ae < D)
    (hv : off + v.eval [] ae < D) : ∀ x ∈ cnotList s m u v, DOK ae D off x := by
  have hq : AxisOK ae D [] off [⟨u, .z, .q⟩, ⟨v, .x, .q⟩] := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨rfl, hu⟩
    · exact ⟨rfl, hv⟩
  have h1 : ∀ (w : GExpr) (k : FormalRV.PPM.Prog.PKind), off + w.eval [] ae < D →
      AxisOK ae D [] off [⟨w, k, .q⟩] := by
    intro w k hw f hf
    simp only [List.mem_singleton] at hf
    subst hf
    exact ⟨rfl, hw⟩
  intro x hx
  simp only [cnotList, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · exact quarter_DOK _ _ _ _ hq x hx
  · exact quarter_DOK _ _ _ _ (h1 u .z hu) x hx
  · exact quarter_DOK _ _ _ _ (h1 v .x hv) x hx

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
      off + v.eval [] ae < D → ∀ x ∈ cnotList s' m' u v, DOK ae D off x :=
    fun s' m' u v hu hv ↦ cnotList_DOK s' m' u v hu hv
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

/-- The ground S-ACCX template has the data condition when its operands are on the data: the
`|AutoCCZ>` preparation and every measured or guarded ancilla factor are ancilla sites, the
surgeries' and frames' data factors are the operands, and every guard (plain or negated) reads a
record of the template. -/
theorem accx_DOK {off : Nat} (s m : Nat → GExpr) (a b t : GExpr)
    (ha : off + a.eval [] ae < D) (hb : off + b.eval [] ae < D) (ht : off + t.eval [] ae < D) :
    ∀ x ∈ accxList s m a b t, DOK ae D off x := by
  have h1 : ∀ (u : GExpr) (k : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      AxisOK ae D [] off [⟨u, k, .q⟩] := by
    intro u k hu f hf
    simp only [List.mem_singleton] at hf
    subst hf
    exact ⟨rfl, hu⟩
  have meas2 : ∀ (u s0 k : GExpr) (kd : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      DOK ae D off (.measP [⟨u, kd, .q⟩, ⟨s0, .z, .anc⟩] ⟨k, .m⟩) := by
    intro u s0 k kd hu
    simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simpa [FacOK] using hu
    · exact fac_anc ae D off _ _
  have meas1 : ∀ (s0 k : GExpr) (kd : FormalRV.PPM.Prog.PKind),
      DOK ae D off (.measP [⟨s0, kd, .anc⟩] ⟨k, .m⟩) := by
    intro s0 k kd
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
  have pair : ∀ (c uq : GExpr) (uk : FormalRV.PPM.Prog.PKind) (pu vq : GExpr)
      (vk : FormalRV.PPM.Prog.PKind) (pv k1 k2 : GExpr) (r : Nat),
      off + uq.eval [] ae < D → off + vq.eval [] ae < D →
      ∀ x ∈ accxPairList m c ⟨uq, uk, .q⟩ pu ⟨vq, vk, .q⟩ pv k1 k2 r, DOK ae D off x := by
    intro c uq uk pu vq vk pv k1 k2 r hu hv x hx
    simp only [accxPairList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only [GOK]
      refine ⟨by simp, GOK_seqAll _ (fun y hy ↦ ?_)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact meas1 _ _ _
      · exact meas1 _ _ _
      · exact fr _ _ _ hu
      · exact fr _ _ _ hu
      · exact fr _ _ _ hv
      · exact fr _ _ _ hv
    · simp only [GOK]
      refine ⟨by simp, GOK_seqAll _ (fun y hy ↦ ?_)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact meas1 _ _ _
      · exact meas1 _ _ _
      · exact fr _ _ _ hu
      · exact fr _ _ _ hv
  intro x hx
  simp only [accxList, List.mem_append] at hx
  rcases hx with hx | hx | hx | hx | hx
  · simp only [accxHead, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [GOK]
    · exact meas2 _ _ _ _ ha
    · exact meas2 _ _ _ _ hb
    · exact meas2 _ _ _ _ ht
    · exact meas1 _ _ _
    · exact meas1 _ _ _
    · exact meas1 _ _ _
  · exact pair _ _ _ _ _ _ _ _ _ _ hb ht x hx
  · exact pair _ _ _ _ _ _ _ _ _ _ ha ht x hx
  · exact pair _ _ _ _ _ _ _ _ _ _ ha hb x hx
  · simp only [accxTail, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr2 _ _ _ _ ht
    · exact fr2 _ _ _ _ hb
    · exact fr2 _ _ _ _ ha
    · exact fr _ _ _ ha
    · exact fr _ _ _ hb
    · exact fr _ _ _ ht

/-- A body under guards on template records keeps the data condition. -/
theorem andOn_DOK {off : Nat} (m : Nat → GExpr) {body : QParamPPMAST} (h : DOK ae D off body)
    (g : List Nat) : DOK ae D off (andOn m g body) := by
  induction g with
  | nil => exact h
  | cons i g ih =>
    simp only [andOn, List.foldr_cons, GOK] at ih ⊢
    exact ⟨by simp, ih⟩

/-- The ground S-AND template has the data condition when its operands are on the data: the
preparations and every measured ancilla factor are ancilla sites, the data factors and the frames
are on the operands, and every guard reads a record of the template. -/
theorem and_DOK {off : Nat} (s m : Nat → GExpr) (a b t : GExpr)
    (ha : off + a.eval [] ae < D) (hb : off + b.eval [] ae < D) (ht : off + t.eval [] ae < D) :
    ∀ x ∈ andList s m a b t, DOK ae D off x := by
  have hm : ∀ p ∈ andMeasList s m a b t, ∀ f ∈ p.1, FacOK ae D (fun _ ↦ True) off f := by
    simp [andMeasList, FacOK, ha, hb, ht]
  have fr : ∀ (u : GExpr) (kd : FormalRV.PPM.Prog.PKind), off + u.eval [] ae < D →
      ∀ g, DOK ae D off (andOn m g (.frameP [⟨u, kd, .q⟩])) := fun u kd hu g ↦
    andOn_DOK m (by simpa [GOK, FacOK] using hu) g
  intro x hx
  simp only [andList, List.mem_append] at hx
  rcases hx with hx | hx | hx | hx | hx | hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [GOK]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simp only [GOK]
    exact ⟨hm p hp, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only [GOK]
      exact ⟨by simp, GOK_seqAll _ (cnotList_DOK _ _ _ _ hb ht)⟩
    · simp only [GOK]
      exact ⟨by simp, GOK_seqAll _ (cnotList_DOK _ _ _ _ ha ht)⟩
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact fr _ _ ht g
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact fr _ _ ht g
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact fr _ _ ha g
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact fr _ _ hb g

/-- The ground `X`-coupled quarter template has the data condition when its rotation is on the
data. -/
theorem quarterX_DOK {off : Nat} (site m0 m1 : GExpr) (r : RotSym)
    (h : AxisOK ae D [] off r.axis) :
    ∀ x ∈ qxList site m0 m1 r, DOK ae D off x := by
  have hax := axisOK_fac h
  intro x hx
  simp only [qxList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
  · simp [GOK]
  · simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    rcases List.mem_append.mp hf with hf | hf
    · exact hax f hf
    · simp only [List.mem_singleton] at hf
      subst hf
      exact fac_anc ae D off _ _
  · simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hf
    subst hf
    exact fac_anc ae D off _ _
  · simp only [GOK]
    exact ⟨by simp, hax⟩
  · simp only [GOK]
    exact ⟨by simp, hax⟩
  · split_ifs at hx
    · simp at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      simp only [GOK]
      exact hax

/-- The operands and the rest of a Toffoli window match act on the data when the run does. -/
theorem matchCcx_axes {env : VarEnv} {off : Nat} {d : PauliAlgebra.DistinctWires} {opn : Bool}
    {rs rest : List RotSym} {a b t : GExpr} (h : matchCcx d opn rs = some ((a, b, t), rest))
    (hax : ∀ r ∈ rs, AxisOK ae D env off r.axis) :
    off + (litE env ae a).eval [] ae < D ∧ off + (litE env ae b).eval [] ae < D ∧
      off + (litE env ae t).eval [] ae < D ∧ ∀ x ∈ rest, AxisOK ae D env off x.axis := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, fneg, -, hrx, -⟩ := matchCcx_spec h
  have hax' : ∀ x ∈ ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest,
      AxisOK ae D env off x.axis := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := hrx x hx
    exact hxy ▸ hax y hy
  have op : ∀ u, (⟨false, .lit 3, [⟨u, .z, .q⟩]⟩ : RotSym) ∈
      ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg → off + u.eval env ae < D := fun u hu ↦
    (hax' _ (List.mem_append_left _ hu) ⟨u, .z, .q⟩ (by simp)).2
  exact ⟨by simpa [litE, nexpr_eval] using op a (by simp [ccxWindow, cczRotsSym]),
    by simpa [litE, nexpr_eval] using op b (by simp [ccxWindow, cczRotsSym]),
    by simpa [litE, nexpr_eval] using op t (by simp [ccxWindow, cczRotsSym]),
    fun x hx ↦ hax' x (List.mem_append_right _ hx)⟩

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

/-- Rotations' own templates, then a block that has the claim. -/
theorem W_selects (env : VarEnv) (off : Nat) (σ : Cursor) :
    ∀ (xs : List RotSym) (n mn : Nat) {B : Block}, (∀ x ∈ xs, AxisOK ae D env off x.axis) →
      W genv ae D env off (QParamPPMAST.seqAll (blockList σ (n + Block.anc (xs.map select))
        (mn + Block.recs (xs.map select)) B)) →
      W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (xs.map select ++ B)))
  | [], n, mn, B, _, h => by simpa [Block.anc, Block.recs] using h
  | x :: xs, n, mn, B, hax, h => by
      simp only [List.map_cons, List.cons_append, blockList]
      exact W.cons (W.select1 env off σ x n mn (hax x (by simp)))
        (W_selects env off σ xs _ _ (fun y hy ↦ hax y (by simp [hy]))
          (by simpa [Block.anc, Block.recs, Nat.add_assoc] using h))

/-- **Every block P5 lays, with or without `S-CCZ`, the Toffoli window rule (`S-CCX` or `S-ACCX`,
with or without the open window) and the cat form's rules, has the claim** when the run's
rotations act on the data, for every read. -/
theorem W_selectRunR (env : VarEnv) (off : Nat) (σ : Cursor) (ccz : Bool) (tof : TofForm)
    (d : PauliAlgebra.DistinctWires) (read : Option GExpr) :
    ∀ (fuel : Nat) (rs : List RotSym) (n mn : Nat), (∀ r ∈ rs, AxisOK ae D env off r.axis) →
      W genv ae D env off
        (QParamPPMAST.seqAll (blockList σ n mn (selectRunR ccz tof d read fuel rs)))
  | fuel, [], _, _, _ => by
      cases fuel <;> exact W.skip env off
  | 0, _ :: _, _, _, _ => W.skip env off
  | fuel + 1, r :: rs, n, mn, hax => by
      cases hmx : (if tof.window then matchCcx d tof.opens (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, t⟩, rest⟩ := v
        have hmx' : matchCcx d tof.opens (r :: rs) = some ((a, b, t), rest) := by
          cases hw : tof.window
          · simp [hw] at hmx
          · simpa [hw] using hmx
        obtain ⟨oa, ob, ot, hrest⟩ := matchCcx_axes hmx' hax
        have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
            tof.tmpl a b t :: selectRunR ccz tof d read fuel rest := by
          simp only [selectRunR, hmx]
        rw [e]
        simp only [blockList]
        have head : W genv ae D env off (Tmpl.inst (.add σ.anc (.lit n))
            (.add σ.recd (.lit mn)) (tof.tmpl a b t)) := by
          cases tof with
          | auto => exact ⟨_, ⟨_, inst_accx genv ae env 0 _ _ a b t⟩, accx_DOK _ _ _ _ _ oa ob ot⟩
          | autoOpen =>
            exact ⟨_, ⟨_, inst_accx genv ae env 0 _ _ a b t⟩, accx_DOK _ _ _ _ _ oa ob ot⟩
          | andOpen =>
            exact ⟨_, ⟨_, inst_accx genv ae env 0 _ _ a b t⟩, accx_DOK _ _ _ _ _ oa ob ot⟩
          | plainOpen => exact ⟨_, ⟨_, inst_ccx genv ae env 0 _ _ a b t⟩,
            ccx_DOK _ _ _ _ _ oa ob ot⟩
          | off => exact ⟨_, ⟨_, inst_ccx genv ae env 0 _ _ a b t⟩, ccx_DOK _ _ _ _ _ oa ob ot⟩
          | plain => exact ⟨_, ⟨_, inst_ccx genv ae env 0 _ _ a b t⟩, ccx_DOK _ _ _ _ _ oa ob ot⟩
        exact W.cons head (W_selectRunR env off σ ccz tof d read fuel rest _ _ hrest)
      | none =>
      cases hmc : (if ccz then matchCcz d (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, c⟩, rest⟩ := v
        have hccz : ccz = true := by
          cases ccz
          · simp at hmc
          · rfl
        subst hccz
        simp only [ite_true] at hmc
        obtain ⟨hrs, -, -, -⟩ := matchCcz_spec hmc
        have hax' : ∀ x ∈ cczRotsSym a b c ++ rest, AxisOK ae D env off x.axis :=
          fun x hx ↦ hax x (hrs ▸ hx)
        have e : selectRunR true tof d read (fuel + 1) (r :: rs) =
            .cczTel a b c :: selectRunR true tof d read fuel rest := by
          simp only [selectRunR, hmx, ite_true, hmc]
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
        exact W.cons head (W_selectRunR env off σ true tof d read fuel rest _ _
          (fun x hx ↦ hax' x (List.mem_append_right _ hx)))
      | none =>
      cases hmh : (if tof.cat then matchH read (r :: rs) else none) with
      | some v =>
        obtain ⟨qz, qx, rest⟩ := v
        have hcat : tof.cat = true := by
          cases hc : tof.cat
          · simp [hc] at hmh
          · rfl
        simp only [hcat, ite_true] at hmh
        obtain ⟨hrs, hsel, -, -⟩ := matchH_spec hmh
        have hax' : ∀ x ∈ qz :: qx :: rest, AxisOK ae D env off x.axis :=
          fun x hx ↦ hax x (hrs ▸ hx)
        have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
            .quarter qz :: .quarterX qx :: selectRunR ccz tof d read fuel rest := by
          simp only [selectRunR, hmx, hmc, hcat, ite_true, hmh]
        rw [e]
        simp only [blockList]
        have hq : W genv ae D env off ((Tmpl.quarter qz).inst (.add σ.anc (.lit n))
            (.add σ.recd (.lit mn))) := by
          rw [← hsel]; exact W.select1 env off σ qz n mn (hax' qz (by simp))
        have hx : W genv ae D env off
          ((Tmpl.quarterX qx).inst (.add σ.anc (.lit (n + Tmpl.anc (.quarter qz))))
            (.add σ.recd (.lit (mn + Tmpl.recs (.quarter qz))))) :=
          ⟨_, ⟨_, inst_quarterX genv ae env 0 _ _ qx⟩, quarterX_DOK _ _ _ _ (fun f hf ↦ by
            simp only [groundRot, List.mem_map] at hf
            obtain ⟨g, hg, rfl⟩ := hf
            have := hax' qx (by simp) g hg
            exact ⟨this.1, by simpa [litF, litE, nexpr_eval] using this.2⟩)⟩
        exact W.cons hq (W.cons hx (W_selectRunR env off σ ccz tof d read fuel rest _ _
          (fun x hx ↦ hax' x (by simp [hx]))))
      | none =>
      cases hmp : (if tof.cat then matchCxPair (r :: rs) else none) with
      | some v =>
        obtain ⟨six, rest⟩ := v
        have hcat : tof.cat = true := by
          cases hc : tof.cat
          · simp [hc] at hmp
          · rfl
        simp only [hcat, ite_true] at hmp hmh
        obtain ⟨c, t, u, z, hsix, hrs, -, -⟩ := matchCxPair_spec hmp
        have hax' : ∀ x ∈ [⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩, z,
            ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩, ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩,
            ⟨true, .lit 2, [⟨u, .x, .q⟩]⟩] ++ rest, AxisOK ae D env off (RotSym.axis x) :=
          fun x hx ↦ hax x (hrs ▸ hx)
        have hA := hax' ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩ (by simp)
        have hB := hax' ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩ (by simp)
        have hsixax : ∀ x ∈ six, AxisOK ae D env off x.axis := by
          rw [hsix]
          intro x hx
          simp only [cxRotsSym, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hA
          · exact fun f hf ↦ hA f (by simp at hf ⊢; exact Or.inl hf)
          · exact fun f hf ↦ hA f (by simp at hf ⊢; exact Or.inr hf)
          · exact hB
          · exact fun f hf ↦ hB f (by simp at hf ⊢; exact Or.inl hf)
          · exact fun f hf ↦ hB f (by simp at hf ⊢; exact Or.inr hf)
        have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
            six.map select ++ selectRunR ccz tof d read fuel rest := by
          simp only [selectRunR, hmx, hmc, hcat, ite_true, hmh, hmp]
        rw [e]
        exact W_selects env off σ six n mn hsixax (W_selectRunR env off σ ccz tof d read fuel rest
          _ _ (fun x hx ↦ hax' x (by simp [hx])))
      | none =>
        have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
            select r :: selectRunR ccz tof d read fuel rs := by
          simp only [selectRunR, hmx, hmc, hmh, hmp]
        rw [e]
        simp only [blockList]
        exact W.cons (W.select1 (genv := genv) env off σ r n mn (hax r (by simp)))
          (W_selectRunR env off σ ccz tof d read fuel rs _ _ (fun x hx ↦ hax x (by simp [hx])))

/-- `W_selectRunR` for a run with no read. -/
theorem W_selectRun (env : VarEnv) (off : Nat) (σ : Cursor) (ccz : Bool) (tof : TofForm)
    (d : PauliAlgebra.DistinctWires) :
    ∀ (fuel : Nat) (rs : List RotSym) (n mn : Nat), (∀ r ∈ rs, AxisOK ae D env off r.axis) →
      W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (selectRunF ccz tof d fuel rs))) :=
  W_selectRunR env off σ ccz tof d none

/-- P4's output for a checked run has its axes on the data, for every Toffoli form. -/
theorem checkW_axes {env : VarEnv} {off : Nat} {c : Circ} (tof : TofForm)
    (hc : check D env ae off c = true) : ∀ r ∈ mergedW tof c, AxisOK ae D env off r.axis := by
  intro r hr f hf
  have h := mergedW_axes tof c hc r hr
  have hq := h.quantum f hf
  have hb := h.bounded f hf
  simp only [SymbolicPauliExchange.wire, hq, PReg.offset] at hb
  exact ⟨hq, hb⟩

/-- A checked run's block, with or without `S-CCZ` and the Toffoli window rule, and with the cat
form's rules and any read under `.andOpen`, has the claim. -/
theorem W_selC (env : VarEnv) (off : Nat) (σ : Cursor) (ccz : Bool) (tof : TofForm)
    (read : Option GExpr) (c : Circ) (n mn : Nat) (hc : check D env ae off c = true) :
    W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (selC ccz tof read c))) := by
  by_cases hand : tof = .andOpen
  · subst hand
    simp only [selC, selectRunSrc]
    split
    · rename_i a b t rest hm
      obtain ⟨oa, ob, ot, hrest⟩ := matchCcx_axes (andHead_spec hm).1 (checkW_axes .andOpen hc)
      simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
      exact W.cons ⟨_, ⟨_, inst_and genv ae env 0 _ _ a b t⟩, and_DOK _ _ _ _ _ oa ob ot⟩
        (W_selectRunR env off σ ccz .andOpen _ read _ rest _ _ hrest)
    · exact W_selectRunR env off σ ccz .andOpen _ read _ _ n mn (checkW_axes .andOpen hc)
  · rw [selC_of_ne hand]
    exact W_selectRun env off σ ccz tof _ _ (merged c) n mn (check_axes hc)

#verify_clean quarterX_DOK
#verify_clean accx_DOK
#verify_clean and_DOK
#verify_clean W_selectRunR
#verify_clean W_selectRun
#verify_clean W_selC

end FormalRV.Descent.Passes
