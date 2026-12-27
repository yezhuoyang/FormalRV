import FormalRV.Compile.Passes.Toffoli.ToffoliSound
import FormalRV.Compile.Passes.Ccz.CczSoundM
import FormalRV.Compile.Passes.Fuse.FusionL
import FormalRV.Compile.Passes.Toffoli.ToffoliBridge

/-!
# L5 over a family table: the simulation of the Toffoli leaf (`simK_toffoli`)

`simK_toffoli`: the program `toffV` that `Lays.toffoli` lays out simulates ppmc's `CCX(a, b, t)`:
the derivation of that program simulates it (the rules' induction), and the pairing of
`ToffoliSound` (`toff_fibre`, `simR_transfer`) carries the simulation to the pattern.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL PLayout PFam FusedGate Trio phiF phiO phiL
  toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0 resets)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

/-! ## §1. Moving a simulation along a pairing -/

variable {width lw : Nat}

/-! ## §4. A-Toffoli -/

theorem vWord_asX {N : PLayout} {dc lw : Nat} {vctx : VContext} {t : LFactor} {w : Nat}
    (h : vWordL N dc lw vctx (.data t) = some (.z, w)) :
    vWordL N dc lw vctx (.data t.asX) = some (.x, w) := by
  simp only [vWordL, LFactor.asX] at h ⊢
  cases hN : N.lookup t.lfam with
  | none => rw [hN] at h; cases h
  | some nf =>
      rw [hN] at h
      simp only at h ⊢
      split_ifs at h with hh
      · rw [ite_eq_left hh]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h ⊢
        exact h.2
      all_goals first | done | (cases h)

variable {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout} {dc k : Nat} {π : Protocol}
  {ck : String → Nat} {πm : ProtocolM}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)

set_option maxHeartbeats 16000000 in

/-! ### The quarters' ports read out (`Readout.toffVR`)

The readout pass on the program's leaves changes what a measured port's leaf is, not what it
writes or means: a readout writes its record as the measurement did, adds one port entry (the
port it reads out), and asks what the measurement asked of its operand. -/

/-- **A-Toffoli is sound**: the laid-out program’s simulation is ppmc’s `CCX` pattern’s, the
pattern’s records behind barriers and its ports masked. -/
theorem simK_toffoli {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {F : List Fact}
    {sums : String → Option GSum} {C : IdxExpr} {Γ Γ₁ : LState} {a b t : LFactor}
    {pre : Option Quart} {x₁ : Quart} {us : List TUnit} {ns : List Quart} {x₂ : Quart}
    {post : Option Quart} {q : Prog}
    (hpfree : (toffPorts pre x₁ us ns x₂ post).all srcFree = true)
    (hrec : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) = true)
    (hdist : sdistinctAll (toffRecords pre x₁ us ns x₂ post) = true)
    (hkind : a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z)
    (hlen : us.length = 7 ∧ ns.length = 3)
    (hmir : (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    {rd : FormalRV.PPM.Prog.PKind → Bool}
    (hbody : Lays fams πm ck sums C F Γ (Readout.toffVR rd a b t pre x₁ us ns x₂ post) q Γ₁)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.toffoli a b t pre x₁ us ns x₂ post)))
    {K : Kernel (Fin (2 ^ width))}
    (hV : SimK E env Γ Γ₁
      (vevalBody (vLeafL N dc lw) vcall vctx (Readout.toffVR rd a b t pre x₁ us ns x₂ post))
      (runBody M qcall env q) K) :
    SimK E env Γ { Γ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs
                           ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Γ.ports }
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.toffoli a b t pre x₁ us ns x₂ post)))
      (runBody M qcall env q) K := by
  rw [vevalBodyL_toffVR] at hV
  /- §1. The data qubits. -/
  obtain ⟨⟨wa, wb, wt, hwords, hab₀, hat₀, hbt₀⟩, hfit⟩ := hok
  obtain ⟨hvA, hvB, hvT⟩ := vWords_triple hwords
  obtain ⟨hwa, hal, had⟩ := vWord_data hvA
  obtain ⟨hwb, hbl, hbd⟩ := vWord_data hvB
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvT
  subst hwa hwb hwt
  obtain ⟨hka, hkb, hkt⟩ := hkind
  set ya : Fin lw := ⟨dataWire N vctx a, hal⟩ with hya
  set yb : Fin lw := ⟨dataWire N vctx b, hbl⟩ with hyb
  set yt : Fin lw := ⟨dataWire N vctx t, htl⟩ with hyt
  have hab : ya ≠ yb := fun h ↦ hab₀ (congrArg Fin.val h)
  have hat : ya ≠ yt := fun h ↦ hat₀ (congrArg Fin.val h)
  have hbt : yb ≠ yt := fun h ↦ hbt₀ (congrArg Fin.val h)
  have hvA₁ : vWordL N dc lw vctx (.data a) = some (a.lkind, ya.val) := hvA
  have hvB₁ : vWordL N dc lw vctx (.data b) = some (b.lkind, yb.val) := hvB
  have hvT₁ : vWordL N dc lw vctx (.data t) = some (t.lkind, yt.val) := hvT
  have hvA₂ : vWordL N dc lw vctx (.data a) = some (.z, ya.val) := by rw [hvA₁, hka]
  have hvB₂ : vWordL N dc lw vctx (.data b) = some (.z, yb.val) := by rw [hvB₁, hkb]
  have hvT₂ : vWordL N dc lw vctx (.data t) = some (.z, yt.val) := by rw [hvT₁, hkt]
  have hvX : vWordL N dc lw vctx (.data t.asX) = some (.x, yt.val) := vWord_asX hvT₂
  /- §2. The pattern’s ports and records. -/
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, rfl⟩ := exists_seven hlen.1
  obtain ⟨n₄, n₅, n₆, rfl⟩ := exists_three hlen.2
  set us := [u₁, u₂, u₃, u₄, u₅, u₆, u₇] with hus
  set ns := [n₄, n₅, n₆] with hns
  have hpe : ∀ e ∈ toffPorts pre x₁ us ns x₂ post, env.eval e = vctx.eval e :=
    fun e he ↦ hA.eval (List.all_eq_true.mp hpfree e he)
  have hre : ∀ x ∈ toffRecords pre x₁ us ns x₂ post, env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  have hmir₁ : ∀ x ∈ toffRecords pre x₁ us ns x₂ post, x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  have happ : (toffRecords pre x₁ us ns x₂ post).Pairwise
      (fun x y ↦ ¬ (y.reg = x.reg ∧ vctx.eval y.idx = vctx.eval x.idx)) := by
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy hd ↦ ?_) (sdistinctAll_pairwise hdist)
    rintro ⟨h1, h2⟩
    exact sdistinct_sound env hd (Prod.ext h1.symm (by rw [hre x hx, hre y hy]; exact h2.symm))
  have happ₂ := happ
  simp only [toffRecords, List.pairwise_append] at happ₂
  obtain ⟨⟨⟨⟨hpreP, hx₁P, -⟩, hcczP, -⟩, hx₂P, -⟩, hpostP, -⟩ := happ₂
  have h01 : ∀ x : Quart, [x.r₀, x.r₁].Pairwise
      (fun x y ↦ ¬ (y.reg = x.reg ∧ vctx.eval y.idx = vctx.eval x.idx)) →
      ¬ (x.r₁.reg = x.r₀.reg ∧ vctx.eval x.r₁.idx = vctx.eval x.r₀.idx) := by
    intro x h
    obtain _ | ⟨h1, -⟩ := h
    exact h1 _ (by simp)
  have h₁01 := h01 x₁ hx₁P
  have h₂01 := h01 x₂ hx₂P
  have hpre01 : ∀ q₀ ∈ pre, ¬ (q₀.r₁.reg = q₀.r₀.reg ∧ vctx.eval q₀.r₁.idx = vctx.eval q₀.r₀.idx) := by
    intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀; exact h01 q₀ hpreP
  have hpost01 : ∀ q₀ ∈ post, ¬ (q₀.r₁.reg = q₀.r₀.reg ∧ vctx.eval q₀.r₁.idx = vctx.eval q₀.r₀.idx) := by
    intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀; exact h01 q₀ hpostP
  obtain ⟨hu, hn⟩ := units_apart hcczP
  have hfitc : ∀ e ∈ cczPorts us ns, dc + vctx.eval e + 1 ≤ lw :=
    fun e he ↦ hfit e (by simp [toffPorts, he])
  have hcczP : ∀ e ∈ cczPorts us ns, e ∈ toffPorts pre x₁ us ns x₂ post := fun e he ↦ by
    simp only [toffPorts, List.mem_append]; exact Or.inl (Or.inl (Or.inr he))
  have hcczR : ∀ r ∈ cczRecords us ns, r ∈ toffRecords pre x₁ us ns x₂ post := fun r hr ↦ by
    simp only [toffRecords, List.mem_append]; exact Or.inl (Or.inl (Or.inr hr))
  /- §3. The `CCZ` units on `Z_t`, the pattern’s, and on `X_t`, the program’s. -/
  obtain ⟨Us, hUL, hUneg, hUgood, hUQ, hUrun, hUports, hUcells⟩ := Fusion.ccz_source (k := 1) vctx
    (Or.inl rfl) (vWord_phi_of hvA₂) (vWord_phi_of hvB₂) (vWord_phi_of hvT₂) had hbd htd hab hat hbt u₁ u₂ u₃ u₄ u₅ u₆ u₇ n₄ n₅ n₆ hfitc
    (fun u hu₀ ↦ ⟨(hu u hu₀).1, (hu u hu₀).2⟩) hn
  obtain ⟨Vs, hVL, hVneg, hVgood, hVQ, hVrun, hVports, hVcells⟩ := Fusion.ccz_source (k := 1) vctx
    (Or.inr rfl) (vWord_phi_of hvA₂) (vWord_phi_of hvB₂) (vWord_phi_asX hvX) had hbd htd hab hat hbt u₁ u₂ u₃ u₄ u₅ u₆ u₇ n₄ n₅ n₆ hfitc
    (fun u hu₀ ↦ ⟨(hu u hu₀).1, (hu u hu₀).2⟩) hn
  /- §4. The quarters and the words. -/
  have hfx₁ : dc + vctx.eval x₁.a + 1 ≤ lw := hfit _ (by simp [toffPorts, Quart.ports])
  have hfx₂ : dc + vctx.eval x₂.a + 1 ≤ lw := hfit _ (by simp [toffPorts, Quart.ports])
  have hfpre : ∀ q₀ ∈ pre, dc + vctx.eval q₀.a + 1 ≤ lw := by
    intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀
    exact hfit _ (by simp [toffPorts, optPorts, Quart.ports])
  have hfpost : ∀ q₀ ∈ post, dc + vctx.eval q₀.a + 1 ≤ lw := by
    intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀
    exact hfit _ (by simp [toffPorts, optPorts, Quart.ports])
  have hwz : vWords dc lw 1 vctx [.data (phiF N lw t)] = some [(.z, yt.val)] := vWords_one_phi hvT₂
  have hwx : vWords dc lw 1 vctx [.data (phiF N lw t).asX] = some [(.x, yt.val)] :=
    Fusion.vWords_one (vWord_phi_asX hvX)
  have hdw : ∀ kd : FormalRV.PPM.Prog.PKind, Fusion.DataWords dc lw [(kd, yt.val)] := by
    intro kd v hv
    simp only [List.mem_singleton] at hv
    rw [hv]
    exact ⟨htd, yt.isLt⟩
  have hPz : product lw [(.z, yt.val)] = Fusion.zW yt := Fusion.product_port .z yt
  have hPx : product lw [(.x, yt.val)] = wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix :=
    Fusion.product_port .x yt
  set x₁V := Fusion.quartV dc lw vctx x₁ hfx₁ with hx₁V
  set x₂V := Fusion.quartV dc lw vctx x₂ hfx₂ with hx₂V
  set preV := Fusion.optV dc lw vctx pre hfpre with hpreV
  set postV := Fusion.optV dc lw vctx post hfpost with hpostV
  set n₁ := Fusion.negV x₁V pre with hn₁
  set n₂ := Fusion.negV x₂V post with hn₂
  set Pz := product lw [(.z, yt.val)] with hPzdef
  set Px := product lw [(.x, yt.val)] with hPxdef
  set Γ₂ : LState := { Γ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs,
                                ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Γ.ports }
    with hΓ₂
  /- §5. Out of the program’s derivation: the pattern’s records barriers, its ports masks. -/
  obtain ⟨preR, hpreR, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hbody
  have hexit : ∀ {s₁ : SState lw} {t₁ : TState width},
      Fresh env (env.recAt Γ.cur.records) Γ.recs → Rel E env Γ₁ s₁ t₁ → Rel E env Γ₂ s₁ t₁ :=
    fun hf hr₁ ↦ rel_exitM E Γ₁.cur Γ₁.blk hpreR (hslots.mono (toffVR_written sums))
      EnvAgreeOn.rfl' hf (lays_recAt env hbody) hppre
      (Mp := (toffPorts pre x₁ us ns x₂ post).map .mask)
      (fun m hm ↦ by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hm; trivial)
      (fun e he i hh ↦ by
        obtain ⟨m, hm, hmh⟩ := hpslots env e he i hh
        obtain ⟨e₂, he₂, rfl⟩ := toffVR_pmasks sums env hpfree m hm i hmh
        exact ⟨.mask e₂, List.mem_map.mpr ⟨e₂, he₂, rfl⟩, rfl⟩)
      EnvAgreeOn.rfl' le_rfl rfl hr₁
  refine ⟨hV.1, fun s tt hr ↦ ?_⟩
  obtain ⟨SV, hSV, hsim⟩ := hV.2 s tt hr
  rw [vevalBody_toffV_phi, Fusion.vevalBody_toffV (k := 1) vcall vctx hwz hfx₁ hfx₂ h₁01 h₂01 Vs hVrun s] at hSV
  injection hSV with hSV
  subst hSV
  refine ⟨Fusion.toffS preV x₁V Us x₂V postV Pz Px s,
    (leafL_run N dc lw vcall vctx _ s).trans (Fusion.runGItems_toff (k := 1) vctx hwz hwx hfpre hfpost hfx₁ hfx₂
      hpre01 hpost01 h₁01 h₂01 Us hUrun s),
    ?_⟩
  have hsim₂ := simR_mono (fun _ _ h ↦ hexit hr.fresh h) hsim
  rw [Fusion.toffVB_eq] at hsim₂
  rw [Fusion.toffS_eq]
  have hML : prodL (Fusion.unitsL Vs) = prodL (Fusion.unitsL Us) := by rw [hVL, hUL]
  have hMn : (prodL (Fusion.unitsL Us)).Nodup := by
    refine prodL_nodup _ (fun L hL ↦ ?_)
    rw [hUL] at hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine simR_transfer (Fusion.sIdx preV Us postV) _ (Fusion.vIdx n₁ Vs n₂) ?_ _ tt hsim₂
    (toffPhi pre.isSome post.isSome) ?_ (fun _ ↦ toffPart pre.isSome post.isSome) ?_ ?_
  · rw [Fusion.vIdx, hML]
    exact vIdx_nodup n₁ n₂ hMn (by rw [hn₁, optI_negV]; exact optIb_nodup _)
      (by rw [hn₂, optI_negV]; exact optIb_nodup _)
  · intro i hi
    simp only [Fusion.sIdx, hpreV, hpostV, optI_optV, List.mem_flatMap, List.mem_map] at hi
    obtain ⟨o₀, ho₀, o₁, ho₁, m, hm, o₂, ho₂, o₃, ho₃, rfl⟩ := hi
    simp only [Fusion.vIdx, hn₁, hn₂, optI_negV, hML, toffPhi, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq]
    refine ⟨_, ?_, m, hm, _, ?_, rfl, rfl, rfl⟩
    · cases pre <;> simp [optIb, Fusion.quadB] at ho₁ ⊢ <;> tauto
    · cases post <;> simp [optIb, Fusion.quadB] at ho₂ ⊢ <;> tauto
  · intro j hj
    have hj₂ := hj
    simp only [Fusion.vIdx, hn₁, hn₂, optI_negV, hML] at hj₂
    have := toff_fibre hMn pre.isSome post.isSome j hj₂
    simp only [Fusion.sIdx, hpreV, hpostV, optI_optV]
    exact this
  · intro i hi tt₂ hr₂
    obtain ⟨ω, R, hPo, hqt, hsq⟩ := hr₂.quantum
    /- the pattern’s port wires, both sides -/
    set PS : List (Fin lw) := Fusion.optP postV ++ ([x₂V.y] ++ (Fusion.unitsPorts Us ++
      ([x₁V.y] ++ Fusion.optP preV))) with hPS
    set PV : List (Fin lw) := Fusion.optP n₂ ++ (Fusion.unitsPorts Vs ++ Fusion.optP n₁) with hPV
    set PU := PS ++ PV with hPU
    have hquart : ∀ (x : Quart) (hx : dc + vctx.eval x.a + 1 ≤ lw), x.a ∈ toffPorts pre x₁ us ns x₂ post →
        ∃ e ∈ toffPorts pre x₁ us ns x₂ post, (Fusion.quartV dc lw vctx x hx).y.val = dc + env.eval e :=
      fun x hx hxa ↦ ⟨x.a, hxa, by rw [hpe x.a hxa]; rfl⟩
    have hoptP : ∀ (v : Option (Fusion.QV lw)), (∀ y ∈ Fusion.optP v, y = x₁V.y ∨ y = x₂V.y ∨
        (∃ q₀ ∈ pre, ∃ h, y = (Fusion.quartV dc lw vctx q₀ h).y) ∨
        (∃ q₀ ∈ post, ∃ h, y = (Fusion.quartV dc lw vctx q₀ h).y)) →
        ∀ y ∈ Fusion.optP v, ∃ e ∈ toffPorts pre x₁ us ns x₂ post, y.val = dc + env.eval e := by
      intro v hv y hy
      rcases hv y hy with rfl | rfl | ⟨q₀, hq₀, h, rfl⟩ | ⟨q₀, hq₀, h, rfl⟩
      · exact hquart x₁ hfx₁ (by simp [toffPorts, Quart.ports])
      · exact hquart x₂ hfx₂ (by simp [toffPorts, Quart.ports])
      · simp only [Option.mem_def] at hq₀; subst hq₀
        exact hquart q₀ h (by simp [toffPorts, optPorts, Quart.ports])
      · simp only [Option.mem_def] at hq₀; subst hq₀
        exact hquart q₀ h (by simp [toffPorts, optPorts, Quart.ports])
    have hPUp : ∀ y ∈ PU, ∃ e ∈ toffPorts pre x₁ us ns x₂ post, y.val = dc + env.eval e := by
      intro y hy
      simp only [hPU, hPS, hPV, List.mem_append, List.mem_singleton] at hy
      rcases hy with (hy | rfl | hy | rfl | hy) | (hy | hy | hy)
      · refine hoptP postV (fun y₁ hy₁ ↦ ?_) y hy
        cases post with
        | none => simp [hpostV, Fusion.optV, Fusion.optP] at hy₁
        | some q₀ =>
            simp only [hpostV, Fusion.optV, Fusion.optP, List.mem_singleton] at hy₁
            exact Or.inr (Or.inr (Or.inr ⟨q₀, rfl, _, hy₁⟩))
      · exact hquart x₂ hfx₂ (by simp [toffPorts, Quart.ports])
      · obtain ⟨e, he, hye⟩ := hUports y hy
        exact ⟨e, hcczP e he, by rw [hpe e (hcczP e he)]; exact hye⟩
      · exact hquart x₁ hfx₁ (by simp [toffPorts, Quart.ports])
      · refine hoptP preV (fun y₁ hy₁ ↦ ?_) y hy
        cases pre with
        | none => simp [hpreV, Fusion.optV, Fusion.optP] at hy₁
        | some q₀ =>
            simp only [hpreV, Fusion.optV, Fusion.optP, List.mem_singleton] at hy₁
            exact Or.inr (Or.inr (Or.inl ⟨q₀, rfl, _, hy₁⟩))
      · refine hoptP n₂ (fun y₁ hy₁ ↦ ?_) y hy
        cases post <;> simp [hn₂, Fusion.negV, Fusion.optP] at hy₁ <;> exact Or.inr (Or.inl hy₁)
      · obtain ⟨e, he, hye⟩ := hVports y hy
        exact ⟨e, hcczP e he, by rw [hpe e (hcczP e he)]; exact hye⟩
      · refine hoptP n₁ (fun y₁ hy₁ ↦ ?_) y hy
        cases pre <;> simp [hn₁, Fusion.negV, Fusion.optP] at hy₁ <;> exact Or.inl hy₁
    have hPUge : ∀ y ∈ PU, dc ≤ y.val := by
      intro y hy
      obtain ⟨e, -, h⟩ := hPUp y hy
      omega
    /- each pattern branch, its ports reset, is a multiple of the program branch -/
    have hzz : Pz * Pz = 1 := by rw [hPz]; exact Fusion.wireOp_pauliZ_sq yt
    have hzh : Pzᴴ = Pz := by rw [hPz]; exact Fusion.wireOp_pauliZ_herm yt
    have hxx : Px * Px = 1 := by rw [hPx]; exact Fusion.wireOp_pauliX_sq yt
    have hxh : Pxᴴ = Px := by rw [hPx]; exact Fusion.wireOp_pauliX_herm yt
    have hid : (Wiring.id lw).clean s.quantum = (Wiring.id lw).view s.quantum := by
      rw [Fusion.clean_id, Wiring.id_view]
    have eS := Fusion.fS_view (Pz := Pz) (Px := Px) rfl rfl (hdw .z) (hdw .x) hzz hzh hxx hxh
      (optV_good vctx pre hfpre) (optV_good vctx post hfpost) (Fusion.quartV_good vctx x₁ hfx₁)
      (Fusion.quartV_good vctx x₂ hfx₂) hUgood (Fusion.id_fixed (dc := dc)) hid i hi
    simp only [Fusion.killSrcs_killSrcs, Fusion.id_killed_clean, Fusion.id_killed_view] at eS
    have hφi : toffPhi pre.isSome post.isSome i ∈ Fusion.vIdx n₁ Vs n₂ := by
      simp only [Fusion.sIdx, hpreV, hpostV, optI_optV, List.mem_flatMap, List.mem_map] at hi
      obtain ⟨o₀, ho₀, o₁, ho₁, m, hm, o₂, ho₂, o₃, ho₃, rfl⟩ := hi
      simp only [Fusion.vIdx, hn₁, hn₂, optI_negV, hML, toffPhi, List.mem_flatMap, List.mem_map,
        Prod.mk.injEq]
      refine ⟨_, ?_, m, hm, _, ?_, rfl, rfl, rfl⟩
      · cases pre <;> simp [optIb, Fusion.quadB] at ho₁ ⊢ <;> tauto
      · cases post <;> simp [optIb, Fusion.quadB] at ho₂ ⊢ <;> tauto
    have eV := Fusion.fV_view (Pz := Pz) rfl (hdw .z) hzz hzh
      (negV_good (Fusion.quartV_good vctx x₁ hfx₁) pre)
      (negV_good (Fusion.quartV_good vctx x₂ hfx₂) post) hVgood (Fusion.id_fixed (dc := dc)) hid
      _ hφi
    simp only [Fusion.killSrcs_killSrcs, Fusion.id_killed_clean, Fusion.id_killed_view] at eV
    have hU : Fusion.optQ postV Pz false * (Fusion.injQ Px false * (Fusion.unitsQ Us *
        (Pz * (Fusion.injQ Px false * Fusion.optQ preV Pz false)))) =
        Complex.I • (Fusion.optQ n₂ Pz true * (Fusion.unitsQ Vs * Fusion.optQ n₁ Pz true)) := by
      rw [hpreV, hpostV, hn₁, hn₂, Fusion.optQ_optV, Fusion.optQ_optV, Fusion.optQ_negV,
        Fusion.optQ_negV, hUQ, hVQ, hPz, hPx, Fusion.kW_z, Fusion.kW_x]
      exact Fusion.toff_ops hab hat hbt _ _
    have hWt : ∀ bs, Fusion.unitsWt Vs bs = Fusion.unitsWt Us bs := by
      intro bs
      have e1 := congrArg (List.map Fusion.tbWt) hVneg
      have e2 := congrArg (List.map Fusion.tbWt) hUneg
      simp only [List.map_map] at e1 e2
      simp only [Fusion.unitsWt]
      rw [show Vs.map (fun U ↦ Fusion.tbWt U.tn.isSome) = Us.map (fun U ↦ Fusion.tbWt U.tn.isSome)
        from (e1.trans e2.symm)]
    have hw : Fusion.optW postV * (1 / 4 * (Fusion.unitsWt Us i.2.2.1 * (1 * (1 / 4 *
        Fusion.optW preV)))) = toffPart pre.isSome post.isSome *
        (Fusion.optW n₂ * (Fusion.unitsWt Vs (toffPhi pre.isSome post.isSome i).2.1 *
          Fusion.optW n₁)) := by
      rw [hpreV, hpostV, hn₁, hn₂, Fusion.optW_optV, Fusion.optW_optV, Fusion.optW_negV,
        Fusion.optW_negV, hWt]
      simp only [toffPhi]
      cases pre <;> cases post <;> simp [toffPart] <;> ring
    have hc : Complex.I * star Complex.I = 1 := by simp [Complex.star_def, Complex.conj_I]
    have hstar := Fusion.resets_compare eS eV hU hc hw
    have hstar₂ : resets lw PU (Fusion.fS preV x₁V Us x₂V postV Pz Px s i).quantum =
        toffPart pre.isSome post.isSome •
          resets lw PU (Fusion.fV n₁ Vs n₂ Pz s (toffPhi pre.isSome post.isSome i)).quantum :=
      hstar
    /- the wiring with the pattern’s port wires killed -/
    set ω₂ := ω.killSrcs PU with hω₂
    have hPo₂ : PortsOK dc k env Γ₂ ω₂ := by
      refine ⟨hPo.lfam, (show Fusion.DataFixed dc ω from hPo.data).killSrcs hPUge, ?_, ?_⟩
      · have h1 := pholds_append env dc k ω Γ.ports _ _ hPo.holds
        have h2 := pholds_frame env dc k ω ω₂
          (fun i ↦ ∃ e ∈ toffPorts pre x₁ us ns x₂ post, i = env.eval e)
          (fun e w he hS ↦ by
            rw [hω₂, Wiring.killSrcs_src, he]
            simp only
            rw [ite_eq_right]
            intro hm
            apply hS
            obtain ⟨e₂, he₂, hye⟩ := hPUp _ hm
            exact ⟨e₂, he₂, by omega⟩) Γ.ports _ h1
        refine pholds_prepend env dc k ω₂ Γ.ports _ _ (fun e he _ ↦ ?_)
          (pholds_weaken env dc k ω₂ Γ.ports _ _ (fun i hi ↦ ?_) h2)
        · obtain ⟨a₀, -, rfl⟩ := List.mem_map.mp he
          trivial
        · rcases hi with (hF | hm) | ⟨e₂, he₂, rfl⟩
          · exact Or.inl hF
          · exact Or.inr hm
          · exact Or.inr ⟨.mask e₂, List.mem_map.mpr ⟨e₂, he₂, rfl⟩, rfl⟩
      · intro e he hs
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        exact hPo.below e he (by simp [(ω.killSrcs_src_some hv).2])
    /- records: both branches keep every record off the pattern’s cells -/
    have hcell : ∀ (reg : FormalRV.QParamPPM.CReg) (n : Nat),
        (∀ x ∈ toffRecords pre x₁ us ns x₂ post, ¬ (reg = x.reg ∧ n = env.eval x.idx)) →
        (Fusion.fS preV x₁V Us x₂V postV Pz Px s i).records reg n = s.records reg n ∧
          (Fusion.fV n₁ Vs n₂ Pz s (toffPhi pre.isSome post.isSome i)).records reg n =
            s.records reg n := by
      intro reg n hn₀
      have hq : ∀ x : Quart, x.r₀ ∈ toffRecords pre x₁ us ns x₂ post →
          x.r₁ ∈ toffRecords pre x₁ us ns x₂ post →
          ∀ (hx : dc + vctx.eval x.a + 1 ≤ lw),
          (n, reg) ≠ (Fusion.quartV dc lw vctx x hx).ra ∧ (n, reg) ≠ (Fusion.quartV dc lw vctx x hx).rb := by
        intro x h0 h1 hx
        refine ⟨fun h ↦ hn₀ _ h0 ⟨?_, ?_⟩, fun h ↦ hn₀ _ h1 ⟨?_, ?_⟩⟩ <;>
          simp only [Fusion.quartV, Prod.mk.injEq] at h
        · exact h.2
        · rw [hre _ h0]; exact h.1
        · exact h.2
        · rw [hre _ h1]; exact h.1
      have hq₁ := hq x₁ (by simp [toffRecords, Quart.records]) (by simp [toffRecords, Quart.records])
        hfx₁
      have hq₂ := hq x₂ (by simp [toffRecords, Quart.records]) (by simp [toffRecords, Quart.records])
        hfx₂
      have hopt : ∀ (qo : Option Quart) (hqo : ∀ q₀ ∈ qo, dc + vctx.eval q₀.a + 1 ≤ lw),
          (∀ q₀ ∈ qo, q₀.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧
            q₀.r₁ ∈ toffRecords pre x₁ us ns x₂ post) →
          (n, reg) ∉ Fusion.optC (Fusion.optV dc lw vctx qo hqo) := by
        intro qo hqo hmem
        cases qo with
        | none => simp [Fusion.optV, Fusion.optC]
        | some q₀ =>
            obtain ⟨h0, h1⟩ := hmem q₀ rfl
            have := hq q₀ h0 h1 (hqo q₀ rfl)
            simp only [Fusion.optV, Fusion.optC, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact this
      have hneg : ∀ (x : Quart) (hx : dc + vctx.eval x.a + 1 ≤ lw) (qo : Option Quart),
          (n, reg) ≠ (Fusion.quartV dc lw vctx x hx).ra ∧ (n, reg) ≠ (Fusion.quartV dc lw vctx x hx).rb →
          (n, reg) ∉ Fusion.optC (Fusion.negV (Fusion.quartV dc lw vctx x hx) qo) := by
        intro x hx qo h
        cases qo with
        | some _ => simp [Fusion.negV, Fusion.optC]
        | none =>
            simp only [Fusion.negV, Fusion.optC, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact h
      have hUc : ∀ (Ws : List (Fusion.TUnitV lw)),
          (∀ U ∈ Ws, ∀ x ∈ U.cells, ∃ r ∈ cczRecords us ns, x = (vctx.eval r.idx, r.reg)) →
          ∀ U ∈ Ws, (n, reg) ∉ U.cells := by
        intro Ws hWs U hU hmem
        obtain ⟨r, hr, hxr⟩ := hWs U hU _ hmem
        simp only [Prod.mk.injEq] at hxr
        exact hn₀ r (hcczR r hr) ⟨hxr.2, by rw [hre r (hcczR r hr)]; exact hxr.1⟩
      have hpreM : ∀ q₀ ∈ pre, q₀.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧
          q₀.r₁ ∈ toffRecords pre x₁ us ns x₂ post := by
        intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀
        simp [toffRecords, optRecords, Quart.records]
      have hpostM : ∀ q₀ ∈ post, q₀.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧
          q₀.r₁ ∈ toffRecords pre x₁ us ns x₂ post := by
        intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀
        simp [toffRecords, optRecords, Quart.records]
      exact ⟨Fusion.fS_records _ _ _ _ _ _ _ _ _ _ _ ⟨hopt pre hfpre hpreM, hq₁.1, hq₁.2,
          hUc Us hUcells, hq₂.1, hq₂.2, hopt post hfpost hpostM⟩,
        Fusion.fV_records _ _ _ _ _ _ _ _ ⟨hneg x₁ hfx₁ pre hq₁, hUc Vs hVcells,
          hneg x₂ hfx₂ post hq₂⟩⟩
    refine ⟨⟨ω₂, toffPart pre.isSome post.isSome • R, hPo₂, ?_, ?_⟩, hr₂.seam, ?_, hr₂.fresh, ?_⟩
    · show toffPart pre.isSome post.isSome • tt₂.quantum = _
      rw [hqt, encoded_smul]
    · rw [hω₂, Wiring.clean_killSrcs, hstar₂, Wiring.clean_smul, ← Wiring.clean_killSrcs,
        Fusion.kill_view hsq PU, Wiring.view_smul]
    · show Holds env (Fusion.fS preV x₁V Us x₂V postV Pz Px s i).records tt₂.records
        (fun _ _ ↦ False) ((toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs)
      have h1 := holds_append env _ _ Γ.recs _ _ hr₂.holds
      have h2 := holds_frame env (env.recAt Γ₂.cur.records) _
        (Fusion.fS preV x₁V Us x₂V postV Pz Px s i).records tt₂.records tt₂.records
        (fun _ _ ↦ rfl) Γ.recs _ (fun reg n hn₀ ↦ by
          have hc := hcell reg n (fun x hx h ↦ hn₀ (Or.inr ⟨.barrier x,
            List.mem_map.mpr ⟨x, hx, rfl⟩, h.1, env, h.2⟩))
          rw [hc.1, hc.2]) (fresh_of_barriers env _ _ _ hr₂.fresh) h1
      refine holds_barriers env _ _ Γ.recs _ _ _ (fun reg n hrn ↦ ?_) h2
      rcases hrn with hF | ⟨e, he, hh⟩
      · exact Or.inl hF
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact Or.inr ⟨x, hx, hh⟩
    · intro r hrm
      show tt₂.source r = (Fusion.fS preV x₁V Us x₂V postV Pz Px s i).records r
      rw [hr₂.mirror r hrm]
      funext n
      have hrm₂ : r ∈ Γ.mirror := by rw [← lays_mirror hbody]; exact hrm
      have hc := hcell r n (fun x hx h ↦ hmir₁ x hx (by rw [← h.1]; exact hrm₂))
      rw [hc.1, hc.2]

/-! ## §5. The laid-out program’s obligations, from the leaf’s -/

theorem leavesOK_leavesV {N : PLayout} {dc lw : Nat} {callOK : VContext → String → List IdxExpr → IdxExpr → Prop}
    {vctx : VContext} : ∀ ls : List VLeaf, (∀ l ∈ ls, LeavesOK N dc lw callOK vctx (.leaf l)) →
      LeavesOK N dc lw callOK vctx (leavesV ls)
  | [], _ => trivial
  | l :: ls, h => ⟨h l (List.mem_cons_self ..),
      leavesOK_leavesV ls (fun l₂ hl₂ ↦ h l₂ (List.mem_cons_of_mem _ hl₂))⟩

/-- The leaves of a negative quarter on `Z_t` meet their obligations. -/
theorem leavesOK_neg {N : PLayout} {dc lw : Nat} {callOK : VContext → String → List IdxExpr → IdxExpr → Prop}
    {vctx : VContext} {t : LFactor} {wt : Word} (hvt : vWordL N dc lw vctx (.data t) = some wt)
    (x : Quart) (hx : dc + vctx.eval x.a + 1 ≤ lw) :
    ∀ l ∈ injectLeaves [.data t] x.a x.r₀ x.r₁ true, LeavesOK N dc lw callOK vctx (.leaf l) := by
  have hy : dc + vctx.eval x.a < lw := by omega
  have hwt : vWordsL N dc lw vctx [.data t] = some [wt] := vWordsL_one hvt
  have hz := vWordsL_port (N := N) vctx x.a .z hy
  have hxp := vWordsL_port (N := N) vctx x.a .x hy
  intro l hl
  simp only [injectLeaves, List.cons_append, List.nil_append, ite_true, List.mem_cons,
    List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · show dc + vctx.eval x.a + FormalRV.Compile.PreparationExecution.arity .yState ≤ lw
    exact hx
  · exact ⟨_, vWordsL_append vctx [.data t] [.port x.a .z] _ _ hwt hz⟩
  · exact ⟨_, hxp⟩
  · exact ⟨_, hwt⟩
  · exact ⟨_, hwt⟩
  · exact ⟨_, hwt⟩

/-- **The program `fuse-toffoli` lays out meets its obligations** when the leaf does. -/
theorem leavesOK_toffV {N : PLayout} {dc lw : Nat}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop} {vctx : VContext}
    {a b t : LFactor} {pre : Option Quart} {x₁ : Quart} {us : List TUnit} {ns : List Quart}
    {x₂ : Quart} {post : Option Quart} (hkt : t.lkind = .z)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.toffoli a b t pre x₁ us ns x₂ post))) :
    LeavesOK N dc lw callOK vctx (toffV a b t pre x₁ us ns x₂ post) := by
  obtain ⟨⟨wa, wb, wt, hwords, hab, hat, hbt⟩, hfit⟩ := hok
  obtain ⟨hvA, hvB, hvT⟩ := vWords_triple hwords
  obtain ⟨hwt, -, -⟩ := vWord_data hvT
  have hvT₂ : vWordL N dc lw vctx (.data t) = some (.z, wt.2) := by rw [hvT, hwt, hkt]
  have hvX := vWord_asX hvT₂
  refine leavesOK_leavesV _ (fun l hl ↦ ?_)
  simp only [toffVLeaves, List.mem_append, List.mem_singleton] at hl
  rcases hl with (hl | rfl) | hl
  · cases pre with
    | some _ => simp [negLeaves] at hl
    | none => exact leavesOK_neg hvT x₁ (hfit _ (by simp [toffPorts, Quart.ports])) l hl
  · refine ⟨⟨wa, wb, (.x, wt.2), vWordsL_three hvA hvB hvX, hab, ?_, ?_⟩,
      fun e he ↦ hfit e (by simp [toffPorts, he])⟩
    · exact hat
    · exact hbt
  · cases post with
    | some _ => simp [negLeaves] at hl
    | none => exact leavesOK_neg hvT x₂ (hfit _ (by simp [toffPorts, Quart.ports])) l hl

theorem leavesOK_readoutLeaf {N : PLayout} {dc lw : Nat}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop} {vctx : VContext}
    (rd : FormalRV.PPM.Prog.PKind → Bool) (L : List IdxExpr) (l : VLeaf)
    (h : LeavesOK N dc lw callOK vctx (.leaf l)) :
    LeavesOK N dc lw callOK vctx (.leaf (Readout.readoutLeaf rd L l)) := by
  rcases readoutLeaf_cases rd L l with h' | ⟨e, kind, d, rfl, h'⟩ <;> rw [h']
  · exact h
  · exact h

theorem leavesOK_readoutLeaves {N : PLayout} {dc lw : Nat}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop} {vctx : VContext}
    (rd : FormalRV.PPM.Prog.PKind → Bool) :
    ∀ (L : List IdxExpr) (ls : List VLeaf), (∀ l ∈ ls, LeavesOK N dc lw callOK vctx (.leaf l)) →
      LeavesOK N dc lw callOK vctx (leavesV (Readout.readoutLeaves rd L ls))
  | _, [], _ => trivial
  | L, l :: ls, h => ⟨leavesOK_readoutLeaf rd L l (h l (List.mem_cons_self ..)),
      leavesOK_readoutLeaves rd _ ls (fun l₂ hl₂ ↦ h l₂ (List.mem_cons_of_mem _ hl₂))⟩

theorem leavesOK_of_leavesV {N : PLayout} {dc lw : Nat}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop} {vctx : VContext} :
    ∀ (ls : List VLeaf), LeavesOK N dc lw callOK vctx (leavesV ls) →
      ∀ l ∈ ls, LeavesOK N dc lw callOK vctx (.leaf l)
  | [], _, _, hl => by simp at hl
  | l :: ls, h, l₂, hl₂ => by
      rcases List.mem_cons.mp hl₂ with rfl | hl₂
      · exact h.1
      · exact leavesOK_of_leavesV ls h.2 l₂ hl₂

/-- **The program `fuse-toffoli` lays out, its quarters read out, meets its obligations** when
the leaf does. -/
theorem leavesOK_toffVR {N : PLayout} {dc lw : Nat}
    {callOK : VContext → String → List IdxExpr → IdxExpr → Prop} {vctx : VContext}
    (rd : FormalRV.PPM.Prog.PKind → Bool)
    {a b t : LFactor} {pre : Option Quart} {x₁ : Quart} {us : List TUnit} {ns : List Quart}
    {x₂ : Quart} {post : Option Quart} (hkt : t.lkind = .z)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.toffoli a b t pre x₁ us ns x₂ post))) :
    LeavesOK N dc lw callOK vctx (Readout.toffVR rd a b t pre x₁ us ns x₂ post) :=
  leavesOK_readoutLeaves rd [] _ (leavesOK_of_leavesV _ (leavesOK_toffV hkt hok))

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_toffoli
open FormalRV.Compile.Passes.LayoutM in
#verify_clean leavesOK_toffV
open FormalRV.Compile.Passes.LayoutM in
#verify_clean leavesOK_toffVR
