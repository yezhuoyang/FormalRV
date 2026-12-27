import FormalRV.Compile.Passes.Layout.LayoutSoundFanM.FusedFanBlock

/-!
# The printed fan block and the rules `fanArm` and `fan`

`simK_fanBlock`: the printed block (`fanBlockM`, the merge carrying the family, the extraction its
range, the per-member frame loop) simulates the loop, from `simK_fan_all` through the link
`fanBlockM_sameOk`; the printed program's obligations (`QOK`) give the logicals, and the locality
law (`Model.Local.logical_eq_prod`) splits the merged product into the members' commuting logicals.
Then the rules `fanArm` and `fan` simulate (`simulates_fanArm`, `simulates_fan`).
-/

set_option autoImplicit false

/-! ## §4. The printed fan block simulates the loop

`simK_fanBlock`: the printed block (`fanBlockM`, the merge carrying the family, the extraction
its range, the per-member frame loop) simulates the loop, from `simK_fan_all` through the link
`fanBlockM_sameOk`. The printed program's obligations (`QOK`) give the logicals; the locality
law (`Model.Local.logical_eq_prod`) splits the merged product into the members' commuting
logicals, which is what the frame loop needs. -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred)
open FormalRV.Compile.Passes.Select (VProg Operand VContext vLeafL PLayout vevalBody VCallAlgebra)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.FanOut

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {π₁ π₂ : Protocol} {ck : String → Nat}

theorem prod_map_ite {α β : Type*} [Monoid β] (p : α → Bool) (q : α → β) :
    ∀ l : List α, (l.map fun a ↦ if p a then q a else 1).prod = ((l.filter p).map q).prod
  | [] => rfl
  | a :: l => by
      rw [List.map_cons, List.prod_cons, prod_map_ite p q l, List.filter_cons]
      cases p a <;> simp

open FormalRV.Compile.Passes.Select (rvDatabase) in
/-- A trip's literal target grounds as the family member at the trip's binder value. -/
theorem ground_litFactor {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {v : String}
    (hvd : v ≠ rvDatabase) (lo : IdxExpr) (i : Nat) {t : LFactor} (htp : srcFree t.patch = true)
    (htl : srcFree t.logical = true) :
    env.ground (litFactor (tripCtx vctx v lo i) t) =
      (env.bind v (vctx.eval lo + i)).ground t := by
  have hAi := agrees_bind_source hA hvd (vctx.eval lo + i)
  simp only [Env.ground, litFactor, Env.eval_lit, hAi.eval htp, hAi.eval htl]
  rfl

open FormalRV.Compile.Passes.Select (rvDatabase) in
/-- **The selected targets ground as the fan's selected members**, when the printed mask is the
loop's bracket. -/
theorem fanTargets_ground {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {v : String}
    (hvd : v ≠ rvDatabase) {lo hi mask : IdxExpr} {g : GPred} {t : LFactor}
    (hlo : srcFree lo = true) (hhi : srcFree hi = true) (hmf : srcFree mask = true)
    (htp : srcFree t.patch = true) (htl : srcFree t.logical = true)
    (hmask : ∀ σ aenv, mask.eval σ aenv = if g.eval σ aenv then 1 else 0) :
    env.target (fanTargets vctx v lo hi g t) = fanGround env (some ⟨v, lo, hi, mask, t⟩) := by
  simp only [fanGround, Fan.points, fanTargets, fanTrips, Env.target, List.map_map,
    List.filter_map, hA.eval hlo, hA.eval hhi]
  congr 1
  · funext i
    exact ground_litFactor hA hvd lo i htp htl
  · apply List.filter_congr
    intro i _
    have hAi := agrees_bind_source hA hvd (vctx.eval lo + i)
    have hm := hAi.eval hmf
    show g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv =
      ((env.bind v (vctx.eval lo + i)).eval mask != 0)
    rw [hm]
    simp only [VContext.eval, hmask, tripCtx]
    split <;> simp_all

open FormalRV.Compile.Passes.Select (rvDatabase) in
/-- The whole range's targets ground as the fan's range. -/
theorem fanAllTargets_ground {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {v : String}
    (hvd : v ≠ rvDatabase) {lo hi : IdxExpr} (mask : IdxExpr) {t : LFactor}
    (hlo : srcFree lo = true) (hhi : srcFree hi = true)
    (htp : srcFree t.patch = true) (htl : srcFree t.logical = true) :
    env.target (fanAllTargets vctx v lo hi t) = fanRange env (some ⟨v, lo, hi, mask, t⟩) := by
  simp only [fanRange, Fan.points, fanAllTargets, Env.target, List.map_map, hA.eval hlo,
    hA.eval hhi]
  apply List.map_congr_left
  intro i _
  exact ground_litFactor hA hvd lo i htp htl

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 4000000 in
/-- **The printed fan block simulates the loop it replaces**, for a mask that selects at least one
trip. Beyond `simK_fan_all`'s hypotheses: the selected and the whole range's targets ground as the
family does (`hts`, `hall`); the mask reads `0` or `1`; the guard variable `gname` and the frame
bands are fresh for the loop's binder; the extracted blocks lie on the layout (`hwire`) and are
blocks of the locality law `L` (`hvalid`). -/
theorem simK_fanBlock (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env) (Γ : LState) {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
    (mask : IdxExpr) (gname : String)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c] = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x)
    (hsel : fanTrips vctx v lo hi g ≠ [])
    (hcv : ∀ i, (tripCtx vctx v lo i).eval c.patch = vctx.eval c.patch ∧
      (tripCtx vctx v lo i).eval c.logical = vctx.eval c.logical)
    (hdist : ∀ i ∈ fanTrips vctx v lo hi g,
      ¬ (r₁.reg = r₀.reg ∧
          (tripCtx vctx v lo i).eval r₁.idx = (tripCtx vctx v lo i).eval r₀.idx) ∧
      ¬ (r₃.reg = r₂.reg ∧
          (tripCtx vctx v lo i).eval r₃.idx = (tripCtx vctx v lo i).eval r₂.idx) ∧
      ¬ (r₅.reg = r₄.reg ∧
          (tripCtx vctx v lo i).eval r₅.idx = (tripCtx vctx v lo i).eval r₄.idx))
    (hwidth₁ : ∀ env : Env, env.eval width₁ =
      π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : env.eval width₂ =
      π₂.rounds * cksum ck (parentBlocks
        (env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t))))
    (hts : env.target (fanTargets vctx v lo hi g t) = fanGround env (some ⟨v, lo, hi, mask, t⟩))
    (hall : env.target (fanAllTargets vctx v lo hi t) = fanRange env (some ⟨v, lo, hi, mask, t⟩))
    (hmask01 : ∀ j, (env.bind v (env.eval lo + j)).eval mask ≤ 1)
    (hgt : ∀ j, ((env.bind v (env.eval lo + j)).bind gname 0).ground t =
      (env.bind v (env.eval lo + j)).ground t)
    (hband : ∀ j (b : Band), b = Γ.cur.fused₁.selector π₁ ∨
        b = (Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w →
      ((env.bind v (env.eval lo + j)).bind gname 0).eval b.lo = env.eval b.lo ∧
      ((env.bind v (env.eval lo + j)).bind gname 0).eval b.hi = env.eval b.hi)
    (L : M.Local)
    (hvalid : ∀ a ∈ parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
      fanAllTargets vctx v lo hi t)), a ∈ L.valid)
    (hwire : ∀ f ∈ env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t),
      ∃ w, groundWord N dc lw k f = some w)
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
    (hq : QOK M qcallOK env (fanBlockM π₁ π₂ c ⟨v, lo, hi, mask, t⟩ gname Γ.cur Γ.blk
      width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ
      (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g [a₀, a₁, a₂])
        (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]))
      (vevalBody (vLeafL N dc lw) vcall vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
      (runBody M qcall env (fanBlockM π₁ π₂ c ⟨v, lo, hi, mask, t⟩ gname Γ.cur Γ.blk
        width₁ reserve₁ width₂ reserve₂ w)) K := by
  set fan : Fan := ⟨v, lo, hi, mask, t⟩ with hfan
  set x := ancillaFactor Γ.cur.logical .x with hx
  set ts := fanTargets vctx v lo hi g t with hts_def
  set all : LTarget := x :: fanAllTargets vctx v lo hi t with hall_def
  set c₂ := Γ.cur.fused₂ π₁ reserve₁ with hc₂
  set m : MergedBlock := { c₂.merged π₂ [x] (Γ.blk + 1) with fan := some fan } with hm
  set m' : MergedBlock := c₂.merged π₂ (x :: ts) (Γ.blk + 1) with hm'
  /- §1. The printed program's obligations. -/
  obtain ⟨⟨⟨⟨-, hqP⟩, hq₁, hq₂⟩, hqR⟩, hqc, -⟩ := hq
  have hqm : ∃ P, M.logical (env.target [x] ++ fanGround env (some fan)) = some P := by
    have h := hq₂.2.1.1.1.1
    simpa only [StmtOK, Option.bind_some, Env.mergedTarget] using! h
  have hqx : ∀ f ∈ fanRange env (some fan), ∃ P, M.logical [f] = some P := by
    have h := hq₂.2.1.1.1.2
    simpa only [StmtOK] using! h
  /- §2. The merged target, split: the ancilla's logical, the members', commuting. -/
  have hmt : env.target [x] ++ fanGround env (some fan) = env.target (x :: ts) := by
    show env.ground x :: fanGround env (some fan) = env.ground x :: env.target ts
    rw [hts]
  obtain ⟨P₂, hP₂⟩ := hqm
  rw [hmt] at hP₂
  have hsel' : fanGround env (some fan) ≠ [] := by
    rw [← hts]
    simpa [ts, Env.target, fanTargets] using! hsel
  obtain ⟨y₀, ys, hys⟩ := List.exists_cons_of_ne_nil hsel'
  obtain ⟨Ax, B, hAx, hB, -, -⟩ := L.logical_cons (env.ground x) (env.target ts) P₂ hP₂
  rw [hts, hys] at hB
  obtain ⟨hone, hBprod, hcomm₀⟩ := L.logical_eq_prod y₀ ys B hB
  rw [← hys] at hone hcomm₀ hBprod
  /- §3. The template's obligations. -/
  have hPt : M.logical (env.target ts) = some B := by rw [hts, hys]; exact hB
  have hq' : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁
      width₂ reserve₂ w) := by
    refine ⟨⟨⟨⟨trivial, hqP⟩, hq₁, ?_⟩, hqR⟩, ⟨hqc, ⟨B, hPt⟩⟩, ⟨B, hPt⟩⟩
    refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨⟨⟨?_, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
    show ∃ P, M.logical (env.mergedTarget (x :: ts) none) = some P
    rw [Env.mergedTarget_none]
    exact ⟨P₂, hP₂⟩
  have hmem : ∀ f ∈ env.target all,
      (∃ w, groundWord N dc lw k f = some w) ∧ ∃ P, M.logical [f] = some P := by
    intro f hf
    refine ⟨hwire f hf, ?_⟩
    simp only [hall_def, Env.target, List.map_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨Ax, hAx⟩
    · exact hqx f (by rw [← hall]; exact hf)
  /- §4. The template simulates the loop. -/
  obtain ⟨K, hK⟩ := simK_fan_all E vcall qcall callOK qcallOK hM hchecks hR₁ hR₂ hA Γ
    width₁ reserve₁ width₂ reserve₂ hc ht hfree hkind hsel hcv hdist hwidth₁ hwidth₂ L hvalid
    hmem hw0 hmir hok hq'
  /- §5. The two second surgeries are one step. -/
  have hsub := fan_sub vctx env Γ.cur.logical v lo hi g t
  have hout : env.eval m'.mout.hi - env.eval m'.mout.lo = 2 * π₂.rounds := by
    simp only [hm', Cursors.merged, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hhelper : env.eval m'.manc.hi = env.eval m'.manc.lo + 1 := by
    simp only [hm', Cursors.merged, Cursors.helper, Env.eval_add, Env.eval_lit]
  have hsyn : env.eval (c₂.syndrome width₂).hi - env.eval (c₂.syndrome width₂).lo =
      π₂.rounds * ((parentBlocks (env.target all)).flatMap M.checks).length := by
    rw [flatMap_checks_length hchecks]
    simp only [Cursors.syndrome, Env.eval_add, hwidth₂]
    omega
  have h₂ := (block_implements_over M env qcall (x :: ts) all m' (.lit π₂.rounds)
    (c₂.syndrome width₂) (c₂.parent π₂ width₂) P₂ hP₂ π₂.rounds hR₂ hout hhelper
    (Env.eval_lit _ _) hsub hsyn).1
  have h₁ : ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M qcall env (fanSurgery [x] m (.lit π₂.rounds) (c₂.syndrome width₂)
        (c₂.parent π₂ width₂)))
      (blockKernelOver M env (x :: ts) all m' P₂ π₂.rounds (c₂.syndrome width₂)) :=
    fanSurgery_implements M env qcall [x] (x :: ts) all m (.lit π₂.rounds) (c₂.syndrome width₂)
      (c₂.parent π₂ width₂) P₂ hP₂ π₂.rounds hR₂ hout hhelper (Env.eval_lit _ _)
      (by show env.target [x] ++ fanGround env (some fan) = _; exact hmt)
      (by show env.target [x] ++ fanRange env (some fan) = _; rw [← hall]; rfl) hsub hsyn
  have hS₂ := runBody_surgery_eq M qcall env [x] (x :: ts) all m m' rfl (.lit π₂.rounds)
    (c₂.syndrome width₂) (c₂.parent π₂ width₂) _ h₁ h₂
  /- §6. The frame loop is the two product frames. -/
  set n := env.eval hi - env.eval lo with hn
  set Q : Nat → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ := fun j ↦
    if j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0 then M.one ((env.bind v (env.eval lo + j)).ground t) else 1 with hQ
  have hmemsel : ∀ j, j < n → (env.bind v (env.eval lo + j)).eval mask ≠ 0 → (env.bind v (env.eval lo + j)).ground t ∈ fanGround env (some fan) :=
    fun j hj hm0 ↦ by
      simp only [fanGround, Fan.points, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨env.bind v (env.eval lo + j), ⟨⟨j, hj, rfl⟩, by simpa using! hm0⟩, rfl⟩
  have hloop := runBody_fanFrames M qcall env v gname lo hi mask (Γ.cur.fused₁.selector π₁)
    ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) [t] ts Q
    (fun j hj ↦ by
      by_cases h0 : (env.bind v (env.eval lo + j)).eval mask = 0
      · exact .inl ⟨h0, by simp [hQ, h0]⟩
      · refine .inr ⟨by have := hmask01 j; omega, ?_⟩
        simp only [hQ, Env.target, List.map_cons, List.map_nil, hgt j]
        rw [ite_eq_left (show j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0 from ⟨hj, h0⟩)]
        exact hone _ (hmemsel j hj h0))
    hband
    (fun i j ↦ by
      simp only [hQ]
      split_ifs with hi' hj'
      · exact hcomm₀ _ (hmemsel i hi'.1 hi'.2) _ (hmemsel j hj'.1 hj'.2)
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_right _)
    (by
      rw [hPt, hBprod]
      congr 1
      have h := prod_map_ite (fun j ↦ decide (j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0))
        (fun j ↦ M.one ((env.bind v (env.eval lo + j)).ground t)) (List.range n)
      simp only [decide_eq_true_eq] at h
      rw [show (List.range n).map Q = (List.range n).map fun j ↦
          if j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0 then M.one ((env.bind v (env.eval lo + j)).ground t) else 1 from rfl, h]
      simp only [fanGround, Fan.points, List.map_map, List.filter_map, Function.comp_def]
      congr 2
      apply List.filter_congr
      intro j hj
      have hjn : j < n := List.mem_range.mp hj
      simp only [hfan]
      by_cases h : (env.bind v (env.eval lo + j)).eval mask = 0 <;> simp [h, hjn])
  exact ⟨K, simKR_of_sameOk hK (fanBlockM_sameOk M qcall env π₁ π₂ c fan gname ts all Γ.cur Γ.blk
    width₁ reserve₁ width₂ reserve₂ w hS₂ hloop)⟩

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fanBlock

/-! ## §5. The rules `fanArm` and `fan` simulate -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (VProg Operand VContext vLeafL PLayout vevalBody VCallAlgebra
  rvDatabase vbelow vcalls vbinders)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density address)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.FanOut

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat}

/-- The concrete state after the fused fan block (the selected trips' records and ports, as
literals) is weakened to the rule's state (barriers over the loop's records and ports). -/
theorem rel_fanExit (E : Encoding M N dc lw k) {env : Env} {vctx : VContext} {Γ : LState}
    {π₁ π₂ : Protocol} {reserve₁ reserve₂ : IdxExpr} {w : Nat} {v : String} {lo hi : IdxExpr}
    {g : GPred} (ports : List IdxExpr) (recs : List CSite) {s : SState lw} {t : TState width}
    (hr : Rel E env (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g ports)
      (fanRecs vctx v lo hi g recs)) s t) :
    Rel E env (Γ.afterFanM π₁ π₂ reserve₁ reserve₂ w ports recs) s t := by
  refine rel_exit E (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w) (Γ.blk + 2)
    (Γ₁ := Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g ports)
      (fanRecs vctx v lo hi g recs))
    (recs := Γ.recs) (pre := (fanRecs vctx v lo hi g recs).map .barrier) (W := recs)
    (ports := Γ.ports) (ppre := (fanPorts vctx v lo hi g ports).map .mask) (Wp := ports) rfl ?_ EnvAgreeOn.rfl' (fresh_append env _ Γ.recs _ hr.fresh) le_rfl rfl ?_
    EnvAgreeOn.rfl' le_rfl rfl hr
  · intro e he r' i' hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
    obtain ⟨hreg, env', hi'⟩ := hc
    refine ⟨r, hr', hreg, Env.mk (tripCtx vctx v lo i).scope [] (tripCtx vctx v lo i).aenv {}
      "LogicalAncilla", ?_⟩
    rw [hi']
    show (tripCtx vctx v lo i).eval r.idx =
      r.idx.eval ((tripCtx vctx v lo i).scope ++ []) (tripCtx vctx v lo i).aenv
    rw [List.append_nil]
    rfl
  · intro e he i' hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hi' : i' = (tripCtx vctx v lo i).eval a := hc _ rfl
    refine ⟨a, ha, fun n hn ↦ ?_⟩
    subst hn
    rw [hi']
    rfl

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)
  (fcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 4000000 in
/-- **The `fanArm` rule simulates.** -/
theorem simulates_fanArm (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) {F : List Fact} {Γ : LState} {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
    (G mask : IdxExpr) (gname : String) (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c] = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x) (hvd : v ≠ rvDatabase)
    (hsrc : [lo, hi, mask, G, t.patch, t.logical].all srcFree = true)
    (hG : Fact.nz G ∈ F)
    (hselG : ∀ vctx : VContext, vctx.eval G ≠ 0 → fanTrips vctx v lo hi g ≠ [])
    (hmask : ∀ (σ : VarEnv) (aenv : ArrEnv), mask.eval σ aenv = if g.eval σ aenv then 1 else 0)
    (hcv : ∀ (vctx : VContext) (i : Nat), (tripCtx vctx v lo i).eval c.patch = vctx.eval c.patch ∧
      (tripCtx vctx v lo i).eval c.logical = vctx.eval c.logical)
    (hdist : ∀ vctx : VContext, ∀ i ∈ fanTrips vctx v lo hi g,
      ¬ (r₁.reg = r₀.reg ∧
          (tripCtx vctx v lo i).eval r₁.idx = (tripCtx vctx v lo i).eval r₀.idx) ∧
      ¬ (r₃.reg = r₂.reg ∧
          (tripCtx vctx v lo i).eval r₃.idx = (tripCtx vctx v lo i).eval r₂.idx) ∧
      ¬ (r₅.reg = r₄.reg ∧
          (tripCtx vctx v lo i).eval r₅.idx = (tripCtx vctx v lo i).eval r₄.idx))
    (hgt : ∀ (e : Env) (y : Nat), (e.bind gname y).ground t = e.ground t)
    (hband : ∀ (e : Env) (x y : Nat) (b : Band),
      b = Γ.cur.fused₁.selector (πm.at [c, ancillaFactor Γ.cur.logical .z]) ∨
        b = (Γ.cur.fused₃M (πm.at [c, ancillaFactor Γ.cur.logical .z])
          (πm.at [ancillaFactor Γ.cur.logical .x, t]) reserve₁ reserve₂).readoutBand w →
      ((e.bind v x).bind gname y).eval b.lo = e.eval b.lo ∧
        ((e.bind v x).bind gname y).eval b.hi = e.eval b.hi)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = (πm.at [c, ancillaFactor Γ.cur.logical .z]).rounds *
      cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = (πm.at [ancillaFactor Γ.cur.logical .x, t]).rounds *
      cksum ck (parentBlocks (env.extractParents [ancillaFactor Γ.cur.logical .x]
        (some ⟨v, lo, hi, mask, t⟩))))
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ
      (Γ.afterFanM (πm.at [c, ancillaFactor Γ.cur.logical .z])
        (πm.at [ancillaFactor Γ.cur.logical .x, t]) reserve₁ reserve₂ w [a₀, a₁, a₂]
        [r₀, r₁, r₂, r₃, r₄, r₅])
      (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)
      (fanBlockM (πm.at [c, ancillaFactor Γ.cur.logical .z])
        (πm.at [ancillaFactor Γ.cur.logical .x, t]) c ⟨v, lo, hi, mask, t⟩ gname Γ.cur Γ.blk
        width₁ reserve₁ width₂ reserve₂ w) := by
  intro vctx env hA _ _ _ hok hq hfan hF _
  have hs := List.all_eq_true.mp hsrc
  have hlo : srcFree lo = true := hs lo (by simp)
  have hhi : srcFree hi = true := hs hi (by simp)
  have hmf : srcFree mask = true := hs mask (by simp)
  have hGf : srcFree G = true := hs G (by simp)
  have htp : srcFree t.patch = true := hs t.patch (by simp)
  have htl : srcFree t.logical = true := hs t.logical (by simp)
  set x := ancillaFactor Γ.cur.logical .x with hx
  have hGv : vctx.eval G ≠ 0 := by rw [← hA.eval hGf]; exact hF _ hG
  have hts := fanTargets_ground hA hvd hlo hhi hmf htp htl hmask
  have hall := fanAllTargets_ground hA hvd mask hlo hhi htp htl (t := t)
  have hEP : env.extractParents [x] (some ⟨v, lo, hi, mask, t⟩) =
      env.target (x :: fanAllTargets vctx v lo hi t) := by
    show env.ground x :: fanRange env (some ⟨v, lo, hi, mask, t⟩) =
      env.ground x :: env.target (fanAllTargets vctx v lo hi t)
    rw [hall]
  obtain ⟨L, hL⟩ : ∃ L : M.Local, ∀ f ∈ env.extractParents [x] (some ⟨v, lo, hi, mask, t⟩),
      address f ∈ L.valid ∧ wireOf N dc lw k f := hfan.1.1.2.2.2.1.1.1.2
  rw [hEP] at hL
  have hvalid : ∀ a ∈ parentBlocks (env.target (x :: fanAllTargets vctx v lo hi t)),
      a ∈ L.valid := by
    intro a ha
    rw [parentBlocks, List.mem_eraseDups] at ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    exact (hL f hf).1
  obtain ⟨K, hK⟩ := simK_fanBlock E vcall qcall callOK qcallOK hM hchecks
    (πm.at_rounds_pos hR _) (πm.at_rounds_pos hR _) hA Γ mask gname width₁ reserve₁ width₂
    reserve₂ hc ht hfree hkind (hselG vctx hGv) (hcv vctx) (hdist vctx) hwidth₁
    (by rw [hwidth₂ env, hEP]) hts hall
    (fun j ↦ by simp only [Env.eval, hmask]; split <;> omega)
    (fun j ↦ hgt _ 0) (fun j b hb ↦ hband env _ 0 b hb) L hvalid (fun f hf ↦ (hL f hf).2)
    hw0 hmir hok hq
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ rel_fanExit E _ _ h)⟩

/-- **The `fan` rule simulates**: the loop is its guarded form, since where the guard fails no
trip is selected and the loop is the identity. -/
theorem simulates_fan {F : List Fact} {Γ Γ' : LState} {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {q : Prog} (p : GPred)
    (hp : ∀ vctx : VContext, p.eval vctx.scope vctx.aenv = false → fanTrips vctx v lo hi g = [])
    (ih : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ'
      (.ite p (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) .skip) q) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ'
      (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) q := by
  intro vctx env hA hvis hglob hbind hok hq hfan hF hC
  have hok' : LeavesOK N dc lw callOK vctx
      (.ite p (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) .skip) := by
    simp only [LeavesOK]
    split
    · exact hok
    · trivial
  obtain ⟨K, hK⟩ := ih vctx env hA (by simpa [vbelow, vcalls, fanV] using! hvis) hglob
    (by simp [vbinders, vbelow, vcalls, fanV]) hok' hq hfan hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s
  by_cases hpv : p.eval vctx.scope vctx.aenv = true
  · show _ = (if p.eval vctx.scope vctx.aenv then _ else _)
    rw [ite_eq_left hpv]
  · have hpf : p.eval vctx.scope vctx.aenv = false := by simpa using! hpv
    show _ = (if p.eval vctx.scope vctx.aenv then _ else _)
    rw [ite_eq_right hpv]
    have hnone := hp vctx hpf
    set body : Nat → FormalRV.QParamPPM.Instrument.Step (Density lw) := fun i ↦
      vevalBody (vLeafL N dc lw) vcall (tripCtx vctx v lo i)
        (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) with hbody
    have hrun : vevalBody (vLeafL N dc lw) vcall vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
        FormalRV.QParamPPM.Instrument.runIndices body (List.range (vctx.eval hi - vctx.eval lo)) :=
      funext fun _ ↦ rfl
    rw [hrun, Fusion.runIndices_filter body
      (fun i ↦ g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv) (fun i hg ↦ by
        funext s'
        show (if g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv then _ else _) = _
        rw [ite_eq_right (by simp [hg])]
        rfl)]
    have hf : (List.range (vctx.eval hi - vctx.eval lo)).filter
        (fun i ↦ g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv) = [] := hnone
    rw [hf]
    rfl

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simulates_fanArm
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simulates_fan
