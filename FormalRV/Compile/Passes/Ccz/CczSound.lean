import FormalRV.Compile.Passes.Ccz.CczPair

/-!
# `fuse-ccz` is sound (docs §8.12)

`simK_ccz`: the teleported `CCZ` (`cczPlan`) simulates ppmc's seven-injection pattern.

The source runs into the tuples of its seven units' outcomes (`Fusion.ccz_source`); each, the
ports' carriers killed, cleans to `w · CCZ (view R) CCZ†` (`Fusion.units_view`), `w` its weight.
The target runs into the branches of `cczJ` (`cczPlan_sim`), each viewed as
`w' · CCZ (view R) CCZ†`.  Each source branch is paired with the part `w / w'` of its target branch
`cczPhi` (`simR_reassign`); the parts of every target branch sum to one (`ccz_fibre`).  The records
of the pattern are hidden behind barriers, as for the other fusions.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame FusedGate Trio
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

theorem exists_seven {α : Type*} {l : List α} (h : l.length = 7) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇, l = [a₁, a₂, a₃, a₄, a₅, a₆, a₇] := by
  match l, h with
  | [a₁, a₂, a₃, a₄, a₅, a₆, a₇], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩

theorem exists_three {α : Type*} {l : List α} (h : l.length = 3) : ∃ a₁ a₂ a₃, l = [a₁, a₂, a₃] := by
  match l, h with
  | [a₁, a₂, a₃], _ => exact ⟨_, _, _, rfl⟩

theorem sdistinctAll_pairwise :
    ∀ {L : List CSite}, sdistinctAll L = true → L.Pairwise (fun x y ↦ sdistinct x y = true)
  | [], _ => .nil
  | r :: rest, h => by
      simp only [sdistinctAll, Bool.and_eq_true, List.all_eq_true] at h
      exact .cons h.1 (sdistinctAll_pairwise h.2)

/-- A unit's two records, and its guarded quarter's, and a trailing quarter's, are apart. -/
theorem units_apart {R : CSite → CSite → Prop} {us : List TUnit} {ns : List Quart}
    (h : (cczRecords us ns).Pairwise R) :
    (∀ u ∈ us, R u.r₀ u.r₁ ∧ R u.q₀ u.q₁) ∧ (∀ n ∈ ns, R n.r₀ n.r₁) := by
  simp only [cczRecords, List.pairwise_append, List.pairwise_flatMap] at h
  obtain ⟨⟨hu, -⟩, ⟨hn, -⟩, -⟩ := h
  refine ⟨fun u hu' ↦ ?_, fun n hn' ↦ ?_⟩
  · have h' := hu u hu'
    simp only [TUnit.records] at h'
    obtain _ | ⟨h1, h2⟩ := h'
    obtain _ | ⟨-, h4⟩ := h2
    obtain _ | ⟨h5, -⟩ := h4
    exact ⟨h1 _ (by simp), h5 _ (by simp)⟩
  · have h' := hn n hn'
    simp only [Quart.records] at h'
    obtain _ | ⟨h1, -⟩ := h'
    exact h1 _ (by simp)

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 16000000 in
/-- **A-Ccz is sound**: the teleported `CCZ` simulates ppmc's seven-injection pattern. -/
theorem simK_ccz (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) (hk : 0 < k) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {a b c : LFactor} {us : List TUnit} {ns : List Quart} {wx wz : Nat}
    (wd : LTarget → IdxExpr × IdxExpr)
    (ha : a.lfam = fam) (hb : b.lfam = fam) (hc : c.lfam = fam)
    (hfree : opsFree [.data a, .data b, .data c] = true)
    (hpfree : (cczPorts us ns).all srcFree = true)
    (hrec : (cczRecords us ns).all (fun r ↦ srcFree r.idx) = true)
    (hdist : sdistinctAll (cczRecords us ns) = true)
    (hkind : a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x))
    (hlen : us.length = 7 ∧ ns.length = 3)
    (hwidth : ∀ (t : LTarget) (env : Env),
      env.eval (wd t).1 = π.rounds * ((parentBlocks (env.target t)).length * nchecks))
    (hreserve : ∀ (t : LTarget) (env : Env), env.eval (wd t).1 ≤ env.eval (wd t).2)
    (hwx : π.readout .x = some wx) (hwz : π.readout .z = some wz) (hwx0 : 0 < wx)
    (hwz0 : 0 < wz)
    (hmir : (cczRecords us ns).all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.ccz a b c us ns)))
    (hq : QOK M qcallOK env (cczPlan π wd a b c Γ.cur Γ.blk wx wz).1) :
    ∃ K, SimK E env Γ (Γ.afterCcz π wd a b c wx wz (cczPorts us ns) (cczRecords us ns))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.ccz a b c us ns)))
      (runBody M qcall env (cczPlan π wd a b c Γ.cur Γ.blk wx wz).1) K := by
  /- §1. The data qubits. -/
  obtain ⟨⟨wa, wb, wc, hwords, hab', hac', hbc'⟩, hfit⟩ := hok
  obtain ⟨hvA, hvB, hvC⟩ := vWords_triple hwords
  obtain ⟨hwa, hal, had⟩ := vWord_data hvA
  obtain ⟨hwb, hbl, hbd⟩ := vWord_data hvB
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvC
  subst hwa hwb hwc
  obtain ⟨hka, hkb, hkc⟩ := hkind
  set ya : Fin lw := ⟨vctx.eval a.patch * k + vctx.eval a.logical, hal⟩ with hya
  set yb : Fin lw := ⟨vctx.eval b.patch * k + vctx.eval b.logical, hbl⟩ with hyb
  set yc : Fin lw := ⟨vctx.eval c.patch * k + vctx.eval c.logical, hcl⟩ with hyc
  have hab : ya ≠ yb := fun h ↦ hab' (congrArg Fin.val h)
  have hac : ya ≠ yc := fun h ↦ hac' (congrArg Fin.val h)
  have hbc : yb ≠ yc := fun h ↦ hbc' (congrArg Fin.val h)
  have hvA' : vWord dc lw k vctx (.data a) = some (a.lkind, ya.val) := hvA
  have hvB' : vWord dc lw k vctx (.data b) = some (b.lkind, yb.val) := hvB
  have hvC' : vWord dc lw k vctx (.data c) = some (c.lkind, yc.val) := hvC
  have hvA'' : vWord dc lw k vctx (.data a) = some (.z, ya.val) := by rw [hvA', hka]
  have hvB'' : vWord dc lw k vctx (.data b) = some (.z, yb.val) := by rw [hvB', hkb]
  /- §2. The pattern's units and records. -/
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, rfl⟩ := exists_seven hlen.1
  obtain ⟨n₄, n₅, n₆, rfl⟩ := exists_three hlen.2
  set us := [u₁, u₂, u₃, u₄, u₅, u₆, u₇] with hus
  set ns := [n₄, n₅, n₆] with hns
  have hpe : ∀ e ∈ cczPorts us ns, env.eval e = vctx.eval e :=
    fun e he ↦ hA.eval (List.all_eq_true.mp hpfree e he)
  have hre : ∀ x ∈ cczRecords us ns, env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  have hmir' : ∀ x ∈ cczRecords us ns, x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  have hpw := sdistinctAll_pairwise hdist
  have happ : (cczRecords us ns).Pairwise
      (fun x y ↦ ¬ (y.reg = x.reg ∧ vctx.eval y.idx = vctx.eval x.idx)) := by
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy hd ↦ ?_) hpw
    rintro ⟨h1, h2⟩
    exact sdistinct_sound env hd (Prod.ext h1.symm (by rw [hre x hx, hre y hy]; exact h2.symm))
  obtain ⟨hu, hn⟩ := units_apart happ
  /- §3. The target. -/
  obtain ⟨K, hK, hmixK⟩ := cczPlan_sim E qcall qcallOK hM hchecks hR hk hA Γ.cur Γ.blk wd ha hb hc
    hfree hvA' hvB' hvC' had hbd hcd hab hac hbc ⟨hka, hkb, hkc⟩ (fun t ↦ hwidth t env) hwx0 hwz0
    hq
  refine ⟨K, ⟨hK.2.2, hK.1, fun cf hcf p hp ↦ hK.2.1 cf hcf p hp⟩, fun s tt hr ↦ ?_⟩
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := tt
  have hq' : tq = encoded E Rx := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  obtain ⟨Ft, hmixF, hFj⟩ := hmixK Rx tr ty tsrc
  /- §4. The source. -/
  obtain ⟨Us, hUL, hUneg, hUgood, hUQ, hUrun, hUports, hUcells⟩ := Fusion.ccz_source vctx hkc hvA''
    hvB'' hvC' had hbd hcd hab hac hbc u₁ u₂ u₃ u₄ u₅ u₆ u₇ n₄ n₅ n₆ hfit
    (fun u hu' ↦ ⟨(hu u hu').1, (hu u hu').2⟩) hn
  set ys := Fusion.unitsPorts Us with hys
  set ω' := ω.killSrcs ys with hω'
  have hys' : ∀ y ∈ ys, ∃ e ∈ cczPorts us ns, y.val = dc + env.eval e := by
    intro y hy
    obtain ⟨e, he, hye⟩ := hUports y hy
    exact ⟨e, he, by rw [hpe e he]; exact hye⟩
  have hysdc : ∀ y ∈ ys, dc ≤ y.val := by
    intro y hy
    obtain ⟨e, -, hye⟩ := hys' y hy
    omega
  have hfix' : Fusion.DataFixed dc ω' := (show Fusion.DataFixed dc ω from hPo.data).killSrcs hysdc
  have hdead : ∀ w : Fin lw, ancWire dc k (env.frame.logical + env.eval Γ.cur.logical) 0 ≤ w.val →
      ω'.src w = none := by
    intro w hw
    have h0 : ω.src w = none := by
      cases h : ω.src w with
      | none => rfl
      | some v =>
          exfalso
          have := hPo.below w (by simp only [ancWire] at hw; omega) (by simp [h])
          omega
    rw [hω', Wiring.killSrcs_src, h0]
  have hlog : env.eval Γ.cur.logical ≤
      env.eval (cczPlan π wd a b c Γ.cur Γ.blk wx wz).2.logical := by
    simp only [cczPlan, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hrecs : env.recAt Γ.cur.records ≤
      env.recAt (cczPlan π wd a b c Γ.cur Γ.blk wx wz).2.records := by
    simp only [cczPlan, Env.recAt, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hPo' : PortsOK dc k env
      (Γ.afterCcz π wd a b c wx wz (cczPorts us ns) (cczRecords us ns)) ω' := by
    refine ⟨hPo.lfam, hfix', ?_, ?_⟩
    · show PHolds env dc k ω' (fun _ ↦ False) ((cczPorts us ns).map PEntry.mask ++ Γ.ports)
      refine pholds_prepend env dc k ω' Γ.ports _ _ (fun e he _ ↦ ?_) ?_
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
        trivial
      · refine pholds_weaken env dc k ω' Γ.ports _ _ (fun i hi ↦ ?_)
          (pholds_frame env dc k ω ω' (fun i ↦ ∃ a ∈ cczPorts us ns, i = env.eval a)
            (fun e v he hS ↦ ?_) Γ.ports _ hPo.holds)
        · rcases hi with hF | ⟨a, ha, h⟩
          · exact hF.elim
          · exact Or.inr ⟨.mask a, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩
        · rw [hω', Wiring.killSrcs_src, he]
          simp only
          rw [if_neg]
          intro hm
          apply hS
          obtain ⟨a, ha, hya⟩ := hys' _ hm
          exact ⟨a, ha, by omega⟩
    · show LiveBelow dc k ω'
        (env.frame.logical + env.eval (cczPlan π wd a b c Γ.cur Γ.blk wx wz).2.logical)
      refine LiveBelow.mono (c := env.frame.logical + env.eval Γ.cur.logical) (fun e he hs ↦ ?_)
        (by omega)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact hPo.below e he (by simp [(ω.killSrcs_src_some hv).2])
  /- §5. The source's records outside the pattern. -/
  have hSr : ∀ (bs : List Fusion.TBits) (reg : FormalRV.QParamPPM.CReg) (i : Nat),
      (∀ x ∈ cczRecords us ns, ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
      (Fusion.unitsOut Us bs s).records reg i = s.records reg i := by
    intro bs reg i hn'
    refine Fusion.units_records Us bs s reg i (fun U hU hmem ↦ ?_)
    obtain ⟨r, hr', hxr⟩ := hUcells U hU _ hmem
    simp only [Prod.mk.injEq] at hxr
    exact hn' r hr' ⟨hxr.2, by rw [hre r hr']; exact hxr.1⟩
  /- §6. The pairing. -/
  have hlifts : ω'.Lifts (Fusion.ccz3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.kW c.lkind yc))
      (Fusion.ccz3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.kW c.lkind yc)) :=
    lifts_diag3 (ω'.lifts_wireOp (hfix' ya.val ya.isLt had) _)
      (ω'.lifts_wireOp (hfix' yb.val yb.isLt hbd) _)
      (Fusion.lifts_kW c.lkind (hfix' yc.val yc.isLt hcd)) _
  have hIL : Fusion.unitsL Us = cczLs := hUL
  have hW : ∀ bs, Fusion.unitsWt Us bs = Layout.prodEval cczWs bs := by
    intro bs
    have e : Us.map (fun U ↦ Fusion.tbWt U.tn.isSome) = cczWs := by
      have := congrArg (List.map Fusion.tbWt) hUneg
      simpa [List.map_map, cczWs] using this
    simp only [Fusion.unitsWt, e]
  refine ⟨(prodL (Fusion.unitsL Us)).map fun bs ↦ Fusion.unitsOut Us bs s, by
    have h := hUrun [] s
    rw [List.append_nil] at h
    show Select.runGItems dc lw k vctx (Select.cczGItems a b c us ns) s = _
    rw [h]
    exact Fusion.collect_pureStep _, ?_⟩
  rw [hIL]
  refine simR_reassign (prodL cczLs) (fun bs ↦ Fusion.unitsOut Us bs s) cczJ cczJ_nodup Ft hmixF
    ?_ cczPhi (fun bs hbs ↦ cczPhi_mem hbs) cczPart (fun j hj ↦ ccz_fibre j hj) ?_
  · intro u hu'
    simp only [Kernel.apply, List.mem_map] at hu'
    obtain ⟨p, hp, rfl⟩ := hu'
    exact hK.2.1 _ rfl p hp
  · intro bs hbs
    obtain ⟨hFs, hFz, hFr, Rf, hRfq, hview⟩ := hFj (cczPhi bs) (cczPhi_mem hbs)
    have hlen7 : bs.length = Us.length := by
      rw [Fusion.mem_prodL_length _ _ hbs, ← hIL, Fusion.unitsL, List.length_map]
    refine ⟨⟨ω', cczPart bs • Rf, hPo', ?_, ?_⟩, hFs, ?_, ?_, ?_⟩
    · show cczPart bs • (Ft (cczPhi bs)).quantum = encoded E (cczPart bs • Rf)
      rw [hRfq, encoded_smul]
    · rw [Fusion.units_view Us hUgood ω s Rx hPo.data hsq bs hlen7, hUQ, Wiring.view_smul,
        ω'.lifts_conj hlifts (ω'.lifts_conjTranspose hlifts), Wiring.view_smul,
        hview ω' hfix' hdead, act, smul_smul, hW, ← cczPart_mul bs]
      rfl
    · show Holds env (Fusion.unitsOut Us bs s).records (Ft (cczPhi bs)).records (fun _ _ ↦ False)
        ((cczRecords us ns).map Entry.barrier ++ Γ.recs)
      refine holds_barriers env _ _ Γ.recs (cczRecords us ns) _
        (fun reg i ↦ ∃ x ∈ cczRecords us ns, reg = x.reg ∧ i = env.eval x.idx)
        (fun reg i hri ↦ Or.inr (by obtain ⟨x, hx, rfl, rfl⟩ := hri; exact ⟨x, hx, rfl, env, rfl⟩))
        ?_
      exact holds_frame env (env.recAt Γ.cur.records) s.records (Fusion.unitsOut Us bs s).records tr
        (Ft (cczPhi bs)).records hFr Γ.recs _
        (fun reg i hn' ↦ hSr bs reg i (fun x hx h ↦ hn' ⟨x, hx, h.1, h.2⟩)) hr.fresh
        (holds_weaken _ _ _ _ _ _ (fun _ _ h ↦ h.elim) hr.holds)
    · show Fresh env (env.recAt (cczPlan π wd a b c Γ.cur Γ.blk wx wz).2.records)
        ((cczRecords us ns).map Entry.barrier ++ Γ.recs)
      exact fresh_barriers env _ Γ.recs _ (fresh_mono env hrecs Γ.recs hr.fresh)
    · intro r hrm
      show (Ft (cczPhi bs)).source r = (Fusion.unitsOut Us bs s).records r
      rw [hFz]
      refine (hr.mirror r hrm).trans ?_
      funext i
      exact (hSr bs r i (fun x hx h ↦ hmir' x hx (by rw [← h.1]; exact hrm))).symm

end FormalRV.Compile.Passes.Layout
