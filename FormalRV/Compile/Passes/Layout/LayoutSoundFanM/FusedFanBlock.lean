import FormalRV.Compile.Passes.Layout.LayoutSoundFanM.FanTemplate

/-!
# The fused fan-out block simulates the loop

`simK_fusedCore_all`, the core of `simK_fusedCore` with the second surgery over `all`, and
`simK_fan_all`: the block simulates the loop `fanV` for a mask that selects at least one trip. The
loop's trips and the block's operands are given as literals (`litFactor`, `fanTargets`,
`fanPorts`, `fanRecs`, `fanAllTargets`); the locality law (`Model.Local.check_comm_logical`) gives
the commutation of the extra checks (`comm_of_local`), and `Encoding.logical` on one-factor targets
their codespace (`fix_of_members`).
-/

set_option autoImplicit false

/-! ## §3. The fused fan-out block simulates the loop -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (VProg VLeaf Operand VContext vWordL vWordsL vLeafL PLayout
  PFam FusedGate phiF phiO phiL vevalBody VCallAlgebra)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.FanOut
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {π π₁ π₂ : Protocol} {ck : String → Nat}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

theorem qok_surgeryOver {qcallOK : Env → String → List IdxExpr → Prop} {env : Env}
    {target all : LTarget} {m : MergedBlock} {rounds : IdxExpr} {syn par : Band}
    (h : QOK M qcallOK env (surgeryBlockOver target all m rounds syn par))
    (hfan : m.fan = none := by rfl) :
    ∃ P, M.logical (env.target target) = some P := by
  simp only [surgeryBlockOver, QOK] at h
  have h' := h.2.1.1.1.1
  simp only [StmtOK, Option.bind_some, hfan, Env.mergedTarget_none] at h'
  exact h'

/-- `block_mix` for the template over `all`, under the relaxed rule. The extra blocks are in the
code image (`hfix`) and their checks commute with the merged logical (`hcomm`). -/
theorem block_mix_over (hM : M.Laws)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.rounds) (env : Env)
    (target all : LTarget) (cur : Cursors) (blk : Nat) (wd : IdxExpr)
    (hwidth : env.eval wd = π.rounds * cksum ck (parentBlocks (env.target all)))
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical (env.target target) = some P)
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hPV : P * E.V = E.V * F)
    (hsub : parentBlocks (env.target target) ⊆ parentBlocks (env.target all))
    (hfix : ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * E.V = E.V)
    (hcomm : ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * P = P * S) :
    (ImplementsOn (fun c ↦ c.seam = .idle)
        (runBody M qcall env (surgeryBlockOver target all (cur.merged π target blk)
          (.lit π.rounds) (cur.syndrome wd) (cur.parent π wd)))
        (blockKernelOver M env target all (cur.merged π target blk) P π.rounds (cur.syndrome wd)) ∧
      Carries (blockKernelOver M env target all (cur.merged π target blk) P π.rounds
        (cur.syndrome wd)) (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle)) ∧
    ∀ (ρ : Density lw) (r y : Nat → Bool) (z : FormalRV.QParamPPM.CReg → Nat → Bool),
      ∃ y' : Nat → Bool,
      mix ((blockKernelOver M env target all (cur.merged π target blk) P π.rounds
          (cur.syndrome wd)).apply ⟨encodeDensity E.V ρ ⊗ₖ zeroState, r, y, .idle, z⟩) =
        mix ([false, true].map fun b ↦
          (⟨encodeDensity E.V (projHalf F b * ρ * projHalf F b) ⊗ₖ zeroState,
            mergedRecords r (env.recAt cur.records) b π.rounds, y', .idle, z⟩ : TState width)) := by
  set m := cur.merged π target blk
  set R := π.rounds
  have hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R := by
    simp only [m, Cursors.merged, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1 := by
    simp only [m, Cursors.merged, Cursors.helper, Env.eval_add, Env.eval_lit]
  have hsyn : env.eval (cur.syndrome wd).hi - env.eval (cur.syndrome wd).lo =
      R * ((parentBlocks (env.target all)).flatMap M.checks).length := by
    rw [flatMap_checks_length hchecks]
    simp only [Cursors.syndrome, Env.eval_add, hwidth]
    omega
  have hbi := block_implements_over M env qcall target all m (.lit R) (cur.syndrome wd)
    (cur.parent π wd) P hP R hR hout hhelper (Env.eval_lit env R) hsub hsyn
  refine ⟨hbi, fun ρ r y z ↦ ?_⟩
  have hmix := blockKernelOver_mix M env hM target all m (cur.syndrome wd) P hP R hR
    (encodeDensity E.V ρ) (encoded_codespace E hM _ hfix _) hcomm r y z
  refine ⟨clearedSyndrome y (env.synAt (cur.syndrome wd).lo)
    (R * ((parentBlocks (env.target all)).flatMap M.checks).length), ?_⟩
  rw [hmix]
  simp only [surgeryOutcome, measure_encoded E (hM.logical_hermitian _ P hP) hPV, List.map_cons,
    List.map_nil]
  rfl

set_option maxHeartbeats 8000000 in
/-- **The lattice-surgery gate simulates a source leaf that is its gate on the view** (the
target side of A-Fused and A-FusedH).  The gate on `c t` runs into eight branches; `m` equal
parts of each pair with the source's `8 m` branches.  The source obligation `hsrc`: from a state
that cleans to the view of `R`, the leaf runs into `8 m` branches that, the carriers `ys` of its
ports killed, clean to `1/(8m) · G (view R) G†`, `G = Π₊(Z_c) + Π₋(Z_c) P_t`, and keep every
record cell but those of `recs`. -/
theorem simK_fusedCore_all (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState) {c : LFactor} {ts all : LTarget} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (hts : ∀ f ∈ ts, f.lfam ∈ fams)
    (hfree : opsFree (.data c :: ts.map .data) = true)
    {yc : Fin lw} (hvc : vWordL N dc lw vctx (.data c) = some (c.lkind, yc.val)) (hcd : yc.val < dc)
    {tws : List Word} (hvts : vWordsL N dc lw vctx (ts.map .data) = some tws)
    (htws : Fusion.DataWords dc lw tws) (hyct : ∀ v ∈ tws, v.2 ≠ yc.val) (hkc : c.lkind = .z)
    (hBsq : product lw tws * product lw tws = 1) (hBh : (product lw tws)ᴴ = product lw tws)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target all)))
    (hsub : parentBlocks (env.target (ancillaFactor Γ.cur.logical .x :: ts)) ⊆
      parentBlocks (env.target all))
    (hfixAll : ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * E.V = E.V)
    (hloc : ∀ P, M.logical (env.target (ancillaFactor Γ.cur.logical .x :: ts)) = some P →
      ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * P = P * S)
    (hw0 : 0 < w) (ports : List IdxExpr) (recs : List CSite)
    (hmir : ∀ x ∈ recs, x.reg ∉ Γ.mirror) (m : Nat) (hm : 0 < m) (v : VProg)
    (hsrc : ∀ (s : SState lw) (ω : Wiring lw lw) (Rx : Density lw), Fusion.DataFixed dc ω →
      ω.clean s.quantum = ω.view Rx →
      ∃ (ys : List (Fin lw)) (S : List (SState lw)),
        (∀ y ∈ ys, ∃ a ∈ ports, y.val = dc + env.eval a) ∧
        vevalBody (vLeafL N dc lw) vcall vctx v s = .ok S ∧ S.length = 8 * m ∧
        (∀ s' ∈ S, (ω.killSrcs ys).clean s'.quantum = (1 / (8 * m : ℂ)) •
          ((Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
              Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) * product lw tws) *
            (ω.killSrcs ys).view Rx *
            (Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
              Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) * product lw tws)ᴴ)) ∧
        (∀ s' ∈ S, ∀ reg i, (∀ x ∈ recs, ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
          s'.records reg i = s.records reg i))
    (hq : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w ports recs)
      (vevalBody (vLeafL N dc lw) vcall vctx v)
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  /- §1. The premises. -/
  simp only [opsFree, Bool.and_eq_true] at hfree
  obtain ⟨⟨hcp, hcg⟩, hts_free⟩ := hfree
  /- §2. The data operators: `A = Z_c`, `B` the targets' product on the logical register. -/
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, yc.val)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  set B : Density lw := product lw tws with hBdef
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hAB : B * A = A * B :=
    (Fusion.offWire_product (fun v hv ↦ ⟨(htws v hv).2, hyct v hv⟩)
      (FormalRV.BQCode.Pauli.Z).toMatrix).symm
  set CX : Density lw := Fusion.eigP A + Fusion.eigM A * B with hCX
  have hport_c : ∀ y : Fin lw, dc ≤ y.val → yc ≠ y := fun y hy h ↦ by
    have := congrArg Fin.val h; omega
  have hoffA : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y A :=
    fun y hy ↦ WireView.offWire_wireOp (hport_c y hy) _
  have hoffB : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y B :=
    fun y hy ↦ Fusion.offWire_product_port htws hy
  /- §4. The target's statements and their representatives. -/
  obtain ⟨⟨⟨⟨-, hqP⟩, hq₁, hq₂⟩, hqR⟩, ⟨hqF₁, hqF₂⟩, hqF₃⟩ := hq
  obtain ⟨ch, hch⟩ := hqP
  obtain ⟨P₁, hP₁⟩ := qok_surgery hq₁
  obtain ⟨P₂, hP₂⟩ := qok_surgeryOver hq₂
  obtain ⟨Pz, hPz⟩ := qok_readout hqR
  obtain ⟨Pc, hPc⟩ := hqF₁
  obtain ⟨Pt, hPt⟩ := hqF₂
  obtain ⟨Pt', hPt'⟩ := hqF₃
  have hPtt : Pt = Pt' := by rw [hPt] at hPt'; exact Option.some.inj hPt'
  subst hPtt
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have hch' : M.deliver (.state .plus) ("LogicalAncilla", b, b + 1) = some ch := by
    have h := hch
    simp only [Env.eval_add, Env.eval_lit, hA.lfam] at h
    rw [← Nat.add_assoc] at h
    exact h
  obtain ⟨hb, hadd, hact⟩ := E.deliverPlus b ch hch'
  set xw : Fin lw := ⟨ancWire dc k b 0, hb⟩ with hxw
  have hxdc : dc ≤ xw.val := by simp only [hxw, ancWire]; omega
  have hgc := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA hc hcp hcg hvc
  have hgts := groundWords_vdata (dc := dc) (lw := lw) (k := k) hA hts hts_free hvts
  have hgts' : (ts.map env.ground).mapM (groundWord N dc lw k) = some tws := hgts
  have hgz : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .z hb
  have hgx : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .x hb
  obtain ⟨hPV₁, hfix₁⟩ := E.logical _ [(c.lkind, yc.val), (.z, xw.val)] P₁ (by simp [groundWords, Env.target, hgc, hgz]) hP₁
  obtain ⟨hPV₂, hfix₂⟩ := E.logical _ ((.x, xw.val) :: tws) P₂
    (by simp [groundWords, Env.target, hgx, hgts']) hP₂
  obtain ⟨hPzV, -⟩ := E.logical _ [(.z, xw.val)] Pz (by simp [groundWords, Env.target, hgz]) hPz
  obtain ⟨hPcV, -⟩ := E.logical _ [(c.lkind, yc.val)] Pc (by simp [groundWords, Env.target, hgc]) hPc
  obtain ⟨hPtV, -⟩ := E.logical _ tws Pt hgts hPt
  have hZx : product lw [(.z, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix :=
    Fusion.product_port .z xw
  have hXx : product lw [(.x, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix :=
    Fusion.product_port .x xw
  rw [Fusion.product_pair, hA_prod, hZx] at hPV₁
  rw [Fusion.product_cons, hXx, hoffB xw hxdc] at hPV₂
  rw [hZx] at hPzV
  rw [hA_prod] at hPcV
  /- §5. The target's kernel: the ancilla, two surgeries, the readout, three frames. -/
  have hwid : env.eval ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi -
      env.eval ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR₁ env [c, ancillaFactor Γ.cur.logical .z]
    Γ.cur.fused₁ Γ.blk width₁ (hwidth₁ env) hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix_over E qcall hM hchecks hR₂ env
    (ancillaFactor Γ.cur.logical .x :: ts) all (Γ.cur.fused₂ π₁ reserve₁) (Γ.blk + 1) width₂
    hwidth₂ hP₂ hPV₂ hsub hfixAll (hloc P₂ hP₂)
  have hRO := readout_implements qcall env (ancillaFactor Γ.cur.logical .z)
    ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) hPz (by rw [hwid]; exact hw0)
  rw [hwid] at hRO
  have hpreI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq
        (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩))
        (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩))))
      (Kernel.deliver ch) := by
    intro u hu
    rw [runBody_seq, runBody_stmt, stmt_alloc, follow_pure, runBody_stmt,
      stmt_prepState M env .plus _ hch u hu]
    rfl
  have hpreC : Carries (Kernel.deliver ch) (fun cf ↦ cf.seam = .idle)
      (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp; simp only [Kernel.deliver, List.mem_singleton] at hp; subst hp; exact hcf
  have hROC : Carries (Kernel.readout Pz
      (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w)
      (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  set Kf := ((Kernel.branch env ((Γ.cur.fused₂ π₁ reserve₁).selector π₂) (Kernel.conjBy Pc)
      (Kernel.relabel id)).andThen
    (Kernel.branch env (Γ.cur.fused₁.selector π₁) (Kernel.conjBy Pt) (Kernel.relabel id))).andThen
    (Kernel.branch env ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) (Kernel.conjBy Pt)
      (Kernel.relabel id)) with hKf
  have hKfC : Carries Kf (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (branch_conj_carries env _ Pc) (branch_conj_carries env _ Pt))
      (branch_conj_carries env _ Pt)
  have hKfadd : Kf.Additive :=
    Kernel.andThen_additive (Kernel.andThen_additive
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
  have hKfI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq (.seq
        (.stmt (.condFrame [.bits .cRec ((Γ.cur.fused₂ π₁ reserve₁).selector π₂) 0] [c]))
        (.stmt (.condFrame [.bits .cRec (Γ.cur.fused₁.selector π₁) 0] ts)))
        (.stmt (.condFrame [.bits .cRec ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) 0]
          ts)))) Kf :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (condFrame_implements M qcall env _ [c] hPc) (condFrame_implements M qcall env _ ts hPt)
      (branch_conj_carries env _ Pc)) (condFrame_implements M qcall env _ ts hPt)
      (carries_andThen (branch_conj_carries env _ Pc) (branch_conj_carries env _ Pt))
  set K := (((Kernel.deliver ch).andThen
    ((blockKernel M env [c, ancillaFactor Γ.cur.logical .z]
      (Γ.cur.fused₁.merged π₁ [c, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π₁.rounds
      (Γ.cur.fused₁.syndrome width₁)).andThen
    (blockKernelOver M env (ancillaFactor Γ.cur.logical .x :: ts) all
      ((Γ.cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor Γ.cur.logical .x :: ts) (Γ.blk + 1)) P₂
      π₂.rounds ((Γ.cur.fused₂ π₁ reserve₁).syndrome width₂)))).andThen
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w)).andThen
    Kf with hK
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (blockKernelOver_additive M env _ _ _ _ _ _)))
    (Kernel.readout_additive _ _ _)) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (implementsOn_seq M env qcall (hpreI) (implementsOn_seq M env qcall (hS₁.1) hS₂.1 hS₁.2) hpreC)
      (hRO) (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2))) (hKfI)
      (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
  refine ⟨K, ⟨hKadd, hKI, hKC⟩, fun s tt hr ↦ ?_⟩
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := tt
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  /- §6. The source run: `8 m` branches, each `1/(8m) · G (view R) G†` on the view. -/
  obtain ⟨ys, S, hys, hS, hSlen, hSq, hSr⟩ :=
    hsrc s ω Rx hPo.data hsq
  set ω' := ω.killSrcs ys with hω'
  /- §7. The target run, as a mixture of eight branches. -/
  have hdel : (Kernel.deliver ch).apply
      (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      [⟨encodeDensity E.V (prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx) ⊗ₖ zeroState, tr,
        ty, .idle, tsrc⟩] := by
    simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil, discardAncilla_tensor,
      zeroState_trace, one_smul, hact]
    rfl
  set R₀ := prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx with hR₀
  obtain ⟨y₁', hm₁⟩ := hmix₁ R₀ tr ty tsrc
  have h2 := fun a : Bool ↦ hmix₂
    (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
      projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a)
    (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds) y₁' tsrc
  choose y₂' hm₂ using h2
  set G2 : Bool → List (TState width) := fun a ↦ [false, true].map fun β ↦
    (⟨encodeDensity E.V (projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β *
        (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
          projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
        projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β) ⊗ₖ zeroState,
      mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds)
        (env.recAt (Γ.cur.fused₂ π₁ reserve₁).records) β π₂.rounds, y₂' a, .idle, tsrc⟩ :
      TState width) with hG2
  have hchain := mix_bind_idx (blockKernelOver_additive M env _ _ _ _ _ _) [false, true] _ hm₁ G2
    (fun a _ ↦ hm₂ a)
  have hKapply : K.apply (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      (((List.flatMap (blockKernelOver M env (ancillaFactor Γ.cur.logical .x :: ts) all
          ((Γ.cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor Γ.cur.logical .x :: ts) (Γ.blk + 1)) P₂
          π₂.rounds ((Γ.cur.fused₂ π₁ reserve₁).syndrome width₂)).apply
        ((blockKernel M env [c, ancillaFactor Γ.cur.logical .z]
          (Γ.cur.fused₁.merged π₁ [c, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π₁.rounds
          (Γ.cur.fused₁.syndrome width₁)).apply
            ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩)).flatMap
        (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          w).apply)).flatMap Kf.apply := by
    rw [hK, Kernel.apply_andThen, Kernel.apply_andThen, Kernel.apply_andThen, hdel,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Kernel.apply_andThen]
  have hmixK := mix_flatMap_congr hKfadd (mix_flatMap_congr (Kernel.readout_additive Pz
    (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w) hchain)
  rw [← hKapply] at hmixK
  set T8 := (([false, true].flatMap G2).flatMap
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w).apply).flatMap
      Kf.apply with hT8
  /- §8. The wiring after the gate: the ports' carriers are dead. -/
  have hsrc_data : ∀ (v : Nat) (hv : v < lw), v < dc → ω'.src ⟨v, hv⟩ = some ⟨v, hv⟩ := by
    intro v hv hvd
    rw [hω', Wiring.killSrcs_src, hPo.data v hv hvd]
    simp only
    rw [ite_eq_right]
    intro hm
    obtain ⟨a, -, hya⟩ := hys _ hm
    simp only at hya
    omega
  have hPo' : PortsOK dc k env (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w ports recs) ω' := by
    refine ⟨hPo.lfam, hsrc_data, ?_, ?_⟩
    · show PHolds env dc k ω' (fun _ ↦ False) (ports.map PEntry.mask ++ Γ.ports)
      refine pholds_prepend env dc k ω' Γ.ports _ _ (fun e he _ ↦ ?_) ?_
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
        trivial
      · refine pholds_weaken env dc k ω' Γ.ports _ _ (fun i hi ↦ ?_)
          (pholds_frame env dc k ω ω' (fun i ↦ ∃ a ∈ ports, i = env.eval a)
            (fun e v he hS ↦ ?_) Γ.ports _ hPo.holds)
        · rcases hi with hF | ⟨a, ha, h⟩
          · exact hF.elim
          · exact Or.inr ⟨.mask a, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩
        · rw [hω', Wiring.killSrcs_src, he]
          simp only
          rw [ite_eq_right]
          intro hm
          apply hS
          obtain ⟨a, ha, hya⟩ := hys _ hm
          exact ⟨a, ha, by omega⟩
    · show LiveBelow dc k ω'
        (env.frame.logical + env.eval (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).logical)
      have hlog : env.eval (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).logical =
          env.eval Γ.cur.logical + 1 := by
        simp only [Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
          Env.eval_add, Env.eval_lit]
      rw [hlog]
      refine LiveBelow.mono (c := b) (fun e he hs ↦ ?_) (by omega)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact hPo.below e he (by simp [(ω.killSrcs_src_some hv).2])
  /- §9. Each of the eight target branches. -/
  have hxdead : ω'.src xw = none := by
    have h0 : ω.src xw = none := by
      cases h : ω.src xw with
      | none => rfl
      | some v =>
          exfalso
          have := hPo.below xw hxdc (by simp [h])
          exact lt_irrefl _ this
    rw [hω', Wiring.killSrcs_src, h0]
  have hliftA : ω'.Lifts A A := ω'.lifts_wireOp (hsrc_data yc.val yc.isLt hcd) _
  have hliftB : ω'.Lifts B B := Fusion.DataFixed.lifts (dc := dc) hsrc_data htws
  have hliftCX : ω'.Lifts CX CX :=
    ω'.lifts_add (Fusion.lifts_eigP hliftA) (ω'.lifts_mul (Fusion.lifts_eigM hliftA) hliftB)
  have hK3_apply : ∀ (ρ : Density lw) (v : TState width),
      v.quantum = encodeDensity E.V ρ ⊗ₖ zeroState →
      (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
        w).apply v =
        [false, true].map fun e ↦ ({ v.config with records := (readoutRecords v.records
          (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e * ρ *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) := by
    intro ρ v hv
    rw [readout_apply, hv]
    simp only [readout_encoded E (hM.logical_hermitian _ Pz hPz) hPzV]
  have hKf_apply : ∀ (v : TState width) (ρ : Density lw), v.quantum = encoded E ρ →
      Kf.apply v = [v.config.with (encoded E (Fusion.frameIf B
        (parity v.records (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi))
        (Fusion.frameIf B (parity v.records (env.recAt (Γ.cur.fused₁.selector π₁).lo)
            (env.recAt (Γ.cur.fused₁.selector π₁).hi))
          (Fusion.frameIf A (parity v.records (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).lo)
              (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).hi)) ρ))))] := by
    intro v ρ hv
    rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, branch_conj_apply]
    rw [hv, frame_encoded E hPcV, Config.with_quantum, Config.with_quantum,
      frame_encoded E hPtV, frame_encoded E hPtV]
    simp only [Config.with_config, Config.with_records, State.config_records]
    rfl
  have hO₂ : env.recAt (Γ.cur.fused₂ π₁ reserve₁).records =
      env.recAt Γ.cur.records + 2 * π₁.rounds := by
    simp only [Env.recAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo =
      env.recAt Γ.cur.records + 2 * π₁.rounds + 2 * π₂.rounds := by
    simp only [Env.recAt, Cursors.readoutBand, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₃h : env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi =
      env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hB₁ : env.recAt (Γ.cur.fused₁.selector π₁).lo = env.recAt Γ.cur.records + 2 * π₁.rounds - 2 ∧
      env.recAt (Γ.cur.fused₁.selector π₁).hi = env.recAt Γ.cur.records + 2 * π₁.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Cursors.fused₁, Env.eval_sub,
        Env.eval_add, Env.eval_lit] <;> omega
  have hB₂ : env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).lo =
        env.recAt (Γ.cur.fused₂ π₁ reserve₁).records + 2 * π₂.rounds - 2 ∧
      env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).hi =
        env.recAt (Γ.cur.fused₂ π₁ reserve₁).records + 2 * π₂.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  set r₃f : Bool → Bool → Bool → Nat → Bool := fun a β e ↦
    readoutRecords (mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds)
      (env.recAt (Γ.cur.fused₂ π₁ reserve₁).records) β π₂.rounds)
      (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e with hr₃f
  have hpar : ∀ a β e : Bool,
      parity (r₃f a β e) (env.recAt (Γ.cur.fused₁.selector π₁).lo)
          (env.recAt (Γ.cur.fused₁.selector π₁).hi) = a ∧
      parity (r₃f a β e) (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).lo)
          (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).hi) = β ∧
      parity (r₃f a β e) (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi) = e := by
    intro a β e
    refine ⟨?_, ?_, ?_⟩
    · rw [hB₁.1, hB₁.2]
      refine (parity_congr (mergedRecords tr (env.recAt Γ.cur.records) a π₁.rounds) (r₃f a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity tr _ a π₁.rounds hR₁)
      show readoutRecords (mergedRecords (mergedRecords tr _ a π₁.rounds) _ β π₂.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega)]
      rfl
    · rw [hB₂.1, hB₂.2]
      refine (parity_congr (mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a
        π₁.rounds) (env.recAt (Γ.cur.fused₂ π₁ reserve₁).records) β π₂.rounds) (r₃f a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity _ _ β π₂.rounds hR₂)
      show readoutRecords _ _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hO₂] at hj; omega)]
    · rw [hO₃h]
      exact readoutRecords_parity _ _ w e hw0
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hT8u : ∀ u ∈ T8, u.seam = .idle ∧ u.source = tsrc ∧
      (∀ j, j < env.recAt Γ.cur.records → u.records j = tr j) ∧
      ∃ Rf : Density lw, u.quantum = encoded E Rf ∧
        ω'.view ((1 / m : ℂ) • Rf) = (1 / (8 * m : ℂ)) • (CX * ω'.view Rx * CXᴴ) := by
    intro u hu
    rw [hT8] at hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v₂, hv₂, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨a, -, hv₂⟩ := List.mem_flatMap.mp hv₂
    simp only [hG2] at hv₂
    obtain ⟨β, -, hv₂⟩ := List.mem_map.mp hv₂
    rw [hK3_apply _ v₂ (by rw [← hv₂])] at hv
    obtain ⟨e, -, hv⟩ := List.mem_map.mp hv
    rw [hKf_apply v _ (by rw [← hv]; rfl)] at hu
    rw [List.mem_singleton] at hu
    have hvrec : v.records = r₃f a β e := by rw [← hv, ← hv₂]; rfl
    have hvseam : v.seam = .idle := by rw [← hv, ← hv₂]; rfl
    have hvsrc : v.source = tsrc := by rw [← hv, ← hv₂]; rfl
    subst hu
    obtain ⟨hp₁, hp₂, hp₃⟩ := hpar a β e
    refine ⟨hvseam, hvsrc, fun j hj ↦ ?_, _, rfl, ?_⟩
    · show v.records j = tr j
      rw [hvrec, hr₃f]
      dsimp only
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega),
        mergedRecords_below tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds j hj]
    · rw [hvrec, hp₁, hp₂, hp₃, hR₀,
        gate_density hAsq hBsq hAB hAh hBh (hoffA xw hxdc) (hoffB xw hxdc) (fun _ ↦ xw) rfl a β e Rx,
        smul_smul, Wiring.view_smul, ω'.lifts_conj hliftCX (ω'.lifts_conjTranspose hliftCX),
        Fusion.ecol, ω'.view_dead_col hxdead]
      have hcoef : ((if e then (0 : ℂ) else 1) * star (if e then (0 : ℂ) else 1) +
          (if e then (1 : ℂ) else 0) * star (if e then (1 : ℂ) else 0)) = 1 := by
        cases e <;> simp
      rw [hcoef, one_smul, one_div_mul_one_div, mul_comm (m : ℂ) 8]
  have hT8len : T8.length = 8 := by
    have hKf1 : ∀ v : TState width, (Kf.apply v).length = 1 := by
      intro v
      rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply]
      simp [branch_conj_apply]
    simp [hT8, hKf1, readout_apply, hG2]
  /- §10. Pairing: `m` equal parts of each target branch, one per source branch. -/
  set T' := T8.flatMap fun u ↦ List.replicate m (u.config.with ((1 / m : ℂ) • u.quantum)) with hT'
  have hT'len : T'.length = 8 * m := by
    rw [hT', List.length_flatMap]
    simp only [List.length_replicate, List.map_const', List.sum_replicate, hT8len, smul_eq_mul]
  /- §11. The relation, branch by branch. -/
  refine ⟨S, hS, fun u hu ↦ ?_, T', hmixK.trans (mix_split m hm T8).symm,
    forall₂_of_all (by rw [hSlen, hT'len]) fun s' hs' u' hu' ↦ ?_⟩
  · simp only [Kernel.apply, List.mem_map] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    exact hKC _ rfl p hp
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hu'
  have hu'eq := List.eq_of_mem_replicate hu'
  subst hu'eq
  obtain ⟨hseam, hsrcu, hrecs, Rf, hRfq, hview⟩ := hT8u u hu
  refine ⟨⟨ω', (1 / m : ℂ) • Rf, hPo', ?_, ?_⟩, hseam, ?_, ?_, ?_⟩
  · show (1 / m : ℂ) • u.quantum = encoded E ((1 / m : ℂ) • Rf)
    rw [hRfq, encoded_smul]
  · rw [hSq s' hs', hview]
  · show Holds env s'.records u.records (fun _ _ ↦ False) (recs.map Entry.barrier ++ Γ.recs)
    refine holds_barriers env _ _ Γ.recs recs _
      (fun reg i ↦ ∃ x ∈ recs, reg = x.reg ∧ i = env.eval x.idx)
      (fun reg i hri ↦ Or.inr (by obtain ⟨x, hx, rfl, rfl⟩ := hri; exact ⟨x, hx, rfl, env, rfl⟩))
      ?_
    exact holds_frame env (env.recAt Γ.cur.records) s.records s'.records tr u.records hrecs
      Γ.recs _ (fun reg i hn ↦ hSr s' hs' reg i (fun x hx h ↦ hn ⟨x, hx, h.1, h.2⟩)) hr.fresh
      (holds_weaken _ _ _ _ _ _ (fun _ _ h ↦ h.elim) hr.holds)
  · show Fresh env (env.recAt (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).records)
      (recs.map Entry.barrier ++ Γ.recs)
    exact fresh_barriers env _ Γ.recs _ (fresh_mono env (by
      simp only [Env.recAt, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
        Cursors.advance, Env.eval_add, Env.eval_lit]; omega) Γ.recs hr.fresh)
  · intro r hrm
    show u.source r = s'.records r
    rw [hsrcu]
    refine (hr.mirror r hrm).trans ?_
    funext i
    exact (hSr s' hs' r i (fun x hx h ↦ hmir x hx (by rw [← h.1]; exact hrm))).symm

/-! ## The loop, its trips and the block's operands -/

/-- A factor at a context, its block and logical index as literals. -/
def litFactor (ctx : VContext) (f : LFactor) : LFactor :=
  { f with patch := .lit (ctx.eval f.patch), logical := .lit (ctx.eval f.logical) }

/-- The targets of the selected trips, in trip order. -/
def fanTargets (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (t : LFactor) :
    LTarget :=
  (fanTrips vctx v lo hi g).map fun i ↦ litFactor (tripCtx vctx v lo i) t

/-- The ports of the selected trips' patterns. -/
def fanPorts (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (ports : List IdxExpr) :
    List IdxExpr :=
  (fanTrips vctx v lo hi g).flatMap fun i ↦
    ports.map fun a ↦ IdxExpr.lit ((tripCtx vctx v lo i).eval a)

/-- The record cells of the selected trips' patterns. -/
def fanRecs (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (recs : List CSite) :
    List CSite :=
  (fanTrips vctx v lo hi g).flatMap fun i ↦
    recs.map fun r ↦ ({ r with idx := IdxExpr.lit ((tripCtx vctx v lo i).eval r.idx) } : CSite)

theorem vWordL_lit (vctx ctx : VContext) (f : LFactor) :
    vWordL N dc lw vctx (.data (litFactor ctx f)) = vWordL N dc lw ctx (.data f) := rfl

theorem opsFree_lit (ctx : Nat → VContext) (t : LFactor) :
    ∀ l : List Nat, opsFree ((l.map fun i ↦ litFactor (ctx i) t).map Operand.data) = true
  | [] => rfl
  | i :: l => by
      have ih := opsFree_lit ctx t l
      simp only [List.map_cons, opsFree, Bool.and_eq_true]
      exact ⟨⟨rfl, rfl⟩, ih⟩

theorem vWordsL_lit (vctx : VContext) (ctx : Nat → VContext) (t : LFactor) (wire : Nat → Nat) :
    ∀ l : List Nat, (∀ i ∈ l, vWordL N dc lw (ctx i) (.data t) = some (t.lkind, wire i)) →
      vWordsL N dc lw vctx ((l.map fun i ↦ litFactor (ctx i) t).map Operand.data) =
        some (l.map fun i ↦ (t.lkind, wire i))
  | [], _ => rfl
  | i :: l, h => by
      have ih := vWordsL_lit vctx ctx t wire l (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
      have h0 := h i (List.mem_cons_self ..)
      simp only [vWordsL] at ih ⊢
      simp only [List.map_cons, List.mapM_cons, vWordL_lit, h0, ih]
      rfl

/-- The targets of every trip of the range, selected or not: the blocks the printed extraction
covers. -/
def fanAllTargets (vctx : VContext) (v : String) (lo hi : IdxExpr) (t : LFactor) : LTarget :=
  (List.range (vctx.eval hi - vctx.eval lo)).map fun i ↦ litFactor (tripCtx vctx v lo i) t

theorem parentBlocks_target_subset (env : Env) {l₁ l₂ : LTarget} (h : l₁ ⊆ l₂) :
    parentBlocks (env.target l₁) ⊆ parentBlocks (env.target l₂) := by
  intro b hb
  simp only [parentBlocks, List.mem_eraseDups, Env.target, List.map_map] at hb ⊢
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  exact List.mem_map.mpr ⟨f, h hf, rfl⟩

/-- **`hloc` from locality**: a check of a block of `all` commutes with the logical of `t`, whose
blocks are among `all`'s: inside `t` by the stabilizer laws, outside by `Model.Local`. -/
theorem comm_of_local (hM : M.Laws) (L : M.Local) {t all : List GroundFactor}
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical t = some P)
    (hsub : parentBlocks t ⊆ parentBlocks all) (hvalid : ∀ a ∈ parentBlocks all, a ∈ L.valid) :
    ∀ S ∈ (parentBlocks all).flatMap M.checks, S * P = P * S := by
  intro S hS
  obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
  by_cases hbt : b ∈ parentBlocks t
  · exact hM.check_commutes t P hP S (List.mem_flatMap.mpr ⟨b, hbt, hSb⟩)
  · exact L.check_comm_logical hSb hP hbt (hvalid b hb) (fun a ha ↦ hvalid a (hsub ha))

/-- **`hfixAll` from the encoding**: the checks of every block of `all` fix the code image, when
each member is on a wire of the layout and its logical is represented (`Encoding.logical` on the
one-factor target). -/
theorem fix_of_members (all : List GroundFactor)
    (hmem : ∀ f ∈ all, (∃ w, groundWord N dc lw k f = some w) ∧
      ∃ P, M.logical [f] = some P) :
    ∀ S ∈ (parentBlocks all).flatMap M.checks, S * E.V = E.V := by
  intro S hS
  obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
  rw [parentBlocks, List.mem_eraseDups] at hb
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  obtain ⟨⟨w, hw⟩, P, hP⟩ := hmem f hf
  exact (E.logical [f] [w] P (by simp [groundWords, hw]) hP).2 S
    (by simp [parentBlocks, List.eraseDups_cons, hSb])

/-- The selected targets' blocks are among the range's. -/
theorem fan_sub (vctx : VContext) (env : Env) (x : IdxExpr) (v : String) (lo hi : IdxExpr)
    (g : GPred) (t : LFactor) :
    parentBlocks (env.target (ancillaFactor x .x :: fanTargets vctx v lo hi g t)) ⊆
      parentBlocks (env.target (ancillaFactor x .x :: fanAllTargets vctx v lo hi t)) :=
  parentBlocks_target_subset env (List.cons_subset_cons _
    (List.map_subset _ fun _ hx ↦ (List.mem_filter.mp hx).1))


set_option maxHeartbeats 4000000 in
/-- **A-Fan is sound**: the lattice-surgery CNOT from `c` onto the product of the selected targets
simulates the loop of ppmc's `CX(c, t(v))` it replaces, for a mask that selects at least one trip.
The loop's `3k` injections run into `64^k` branches, each `64⁻ᵏ · G (view R) G†` with
`G = Π₊(Z_c) + Π₋(Z_c) ∏ X_t` (`Fusion.fan_revProd`); the block's eight outcome branches are
corrected to the same `G` by its frames (`simK_fusedCore`).

The hypotheses: the control is a `Z` factor whose index does not move with the trip (`hcv`), the
target an `X` factor; each selected trip's two records per injection are apart (`hdist`); the
loop's source obligations hold (`hok`: at every selected trip the control and the target are on
different wires, and the ports fit); the block's printed-program obligations hold (`hq`). -/
theorem simK_fan_all (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env) (Γ : LState) {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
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
    (L : M.Local)
    (hvalid : ∀ a ∈ parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
      fanAllTargets vctx v lo hi t)), a ∈ L.valid)
    (hmem : ∀ f ∈ env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t),
      (∃ w, groundWord N dc lw k f = some w) ∧ ∃ P, M.logical [f] = some P)
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
    (hq : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c (fanTargets vctx v lo hi g t)
      (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t) Γ.cur Γ.blk
      width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ
      (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g [a₀, a₁, a₂])
        (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]))
      (vevalBody (vLeafL N dc lw) vcall vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c (fanTargets vctx v lo hi g t)
        (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t) Γ.cur Γ.blk
        width₁ reserve₁ width₂ reserve₂ w)) K := by
  have hfixAll := fix_of_members E _ hmem
  have hloc : ∀ P, M.logical (env.target (ancillaFactor Γ.cur.logical .x ::
      fanTargets vctx v lo hi g t)) = some P →
      ∀ S ∈ (parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
        fanAllTargets vctx v lo hi t))).flatMap M.checks, S * P = P * S :=
    fun P hP ↦ comm_of_local hM L hP (fan_sub vctx env Γ.cur.logical v lo hi g t) hvalid
  obtain ⟨hkc, hkt⟩ := hkind
  /- §1. The trips. -/
  set ctx : Nat → VContext := tripCtx vctx v lo with hctx
  set trips : List Nat := fanTrips vctx v lo hi g with htrips
  have htrip : ∀ i ∈ trips, i < vctx.eval hi - vctx.eval lo ∧
      g.eval (ctx i).scope (ctx i).aenv = true := fun i hi' ↦ by
    have h := List.mem_filter.mp hi'
    exact ⟨List.mem_range.mp h.1, h.2⟩
  have hok' : ∀ i, i < vctx.eval hi - vctx.eval lo → LeavesOK N dc lw callOK (ctx i)
      (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) := hok
  have hokT : ∀ i ∈ trips, LeavesOK N dc lw callOK (ctx i)
      (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) := fun i hi' ↦ by
    obtain ⟨hlt, hg⟩ := htrip i hi'
    have h : (if g.eval (ctx i).scope (ctx i).aenv then
        LeavesOK N dc lw callOK (ctx i) (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
        else LeavesOK N dc lw callOK (ctx i) .skip) := hok' i hlt
    rw [ite_eq_left hg] at h
    exact h
  /- §2. The control: one wire at every trip. -/
  have hcw : ∀ i, dataWire N (ctx i) c = dataWire N vctx c := fun i ↦ by
    simp only [dataWire, (hcv i).1, (hcv i).2]
  have hcword : ∀ i, vWordL N dc lw (ctx i) (.data c) = vWordL N dc lw vctx (.data c) := fun i ↦ by
    simp only [vWordL, (hcv i).1, (hcv i).2]
  have hfacts : ∀ i ∈ trips,
      vWordL N dc lw vctx (.data c) = some (c.lkind, dataWire N vctx c) ∧
      dataWire N vctx c < lw ∧ dataWire N vctx c < dc ∧
      vWordL N dc lw (ctx i) (.data t) = some (t.lkind, dataWire N (ctx i) t) ∧
      dataWire N (ctx i) t < lw ∧ dataWire N (ctx i) t < dc ∧
      dataWire N vctx c ≠ dataWire N (ctx i) t ∧
      dc + (ctx i).eval a₀ + 1 ≤ lw ∧ dc + (ctx i).eval a₁ + 1 ≤ lw ∧
      dc + (ctx i).eval a₂ + 1 ≤ lw := fun i hi' ↦ by
    obtain ⟨⟨wc, wt, hwords, hne⟩, h₀, h₁, h₂⟩ := hokT i hi'
    obtain ⟨hvc, hvt⟩ := vWords_pair hwords
    obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
    obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
    subst hwc hwt
    rw [hcw i] at hcl hcd hne
    rw [hcword i, hcw i] at hvc
    exact ⟨hvc, hcl, hcd, hvt, htl, htd, hne, h₀, h₁, h₂⟩
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hsel
  obtain ⟨hvc, hcl, hcd, -⟩ := hfacts i₀ hi₀
  set yc : Fin lw := ⟨dataWire N vctx c, hcl⟩ with hyc
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, dataWire N vctx c)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  /- §3. The targets: `X` on a data wire off the control's, one per trip. -/
  set tw : Nat → Word := fun i ↦ (t.lkind, dataWire N (ctx i) t) with htw
  set Bw : Nat → Density lw := fun i ↦ product lw [tw i] with hBw
  set tws : List Word := trips.map tw with htws
  have hX : ∀ i ∈ trips, ∃ y : Fin lw, y.val = dataWire N (ctx i) t ∧ y ≠ yc ∧
      Bw i = wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix := fun i hi' ↦ by
    obtain ⟨-, -, -, -, htl, -, hne, -⟩ := hfacts i hi'
    refine ⟨⟨dataWire N (ctx i) t, htl⟩, rfl, fun h ↦ hne (congrArg Fin.val h).symm, ?_⟩
    show product lw [(t.lkind, dataWire N (ctx i) t)] = _
    rw [hkt]
    exact Fusion.product_port .x ⟨dataWire N (ctx i) t, htl⟩
  have hBA : ∀ i ∈ trips, Bw i * A = A * Bw i := fun i hi' ↦ by
    obtain ⟨y, -, hy, hB⟩ := hX i hi'
    rw [hB]
    exact WireView.wireOp_comm hy _ _
  have hBsq1 : ∀ i ∈ trips, Bw i * Bw i = 1 := fun i hi' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    rw [hB]
    exact Fusion.wireOp_pauliX_sq y
  have hBh1 : ∀ i ∈ trips, (Bw i)ᴴ = Bw i := fun i hi' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    rw [hB]
    exact Fusion.wireOp_pauliX_herm y
  have hBB : ∀ i ∈ trips, ∀ j ∈ trips, Bw i * Bw j = Bw j * Bw i := fun i hi' j hj' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    obtain ⟨y', -, -, hB'⟩ := hX j hj'
    rw [hB, hB']
    by_cases h : y = y'
    · rw [h]
    · exact WireView.wireOp_comm h _ _
  have hprod : product lw tws = (trips.map Bw).prod := by
    rw [Fusion.product_map, htws, List.map_map]
    rfl
  have hmem : ∀ {P : Density lw → Prop}, (∀ i ∈ trips, P (Bw i)) → ∀ a ∈ trips.map Bw, P a :=
    fun h a ha ↦ by
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
      exact h i hi'
  have hcomm : ∀ a ∈ trips.map Bw, ∀ b ∈ trips.map Bw, a * b = b * a := fun a ha b hb ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hb
    exact hBB i hi' j hj'
  have hBsq : product lw tws * product lw tws = 1 := by
    rw [hprod]
    exact Fusion.prod_sq_of_commute _ (hmem hBsq1) hcomm
  have hBh : (product lw tws)ᴴ = product lw tws := by
    rw [hprod]
    exact Fusion.prod_conjTranspose_of_commute _ (hmem hBh1) hcomm
  have hdw : Fusion.DataWords dc lw tws := fun x hx ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, -, -, htl, htd, -⟩ := hfacts i hi'
    exact ⟨htd, htl⟩
  have hyct : ∀ x ∈ tws, x.2 ≠ yc.val := fun x hx ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, -, -, -, -, hne, -⟩ := hfacts i hi'
    exact fun h ↦ hne h.symm
  have hvts : vWordsL N dc lw vctx ((fanTargets vctx v lo hi g t).map Operand.data) = some tws :=
    vWordsL_lit vctx ctx t (fun i ↦ dataWire N (ctx i) t) trips
      (fun i hi' ↦ (hfacts i hi').2.2.2.1)
  have hts : ∀ f ∈ fanTargets vctx v lo hi g t, f.lfam ∈ fams := fun f hf ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    exact ht
  have hfree' : opsFree (.data c :: (fanTargets vctx v lo hi g t).map Operand.data) = true := by
    simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree ⊢
    exact ⟨hfree, opsFree_lit ctx t trips⟩
  have hmir' : ∀ x ∈ fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅], x.reg ∉ Γ.mirror := by
    intro x hx hm
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := List.all_eq_true.mp hmir r hr
    simp [hm] at this
  /- §4. Each selected trip is the `CX` pattern's steps, in the trip's context. -/
  set steps : List Fusion.PStep :=
    Fusion.cxSteps (phiF N lw c) (phiF N lw t) a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ with hsteps
  set body : Nat → FormalRV.QParamPPM.Instrument.Step (Density lw) := fun i ↦
    vevalBody (vLeafL N dc lw) vcall (ctx i)
      (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) with hbody
  have hbody_sel : ∀ i, g.eval (ctx i).scope (ctx i).aenv = true →
      body i = Select.runBase dc lw 1 (ctx i) (Fusion.stepsLeaves steps) := fun i hg ↦ by
    funext s
    show (if g.eval (ctx i).scope (ctx i).aenv then
      vevalBody (vLeafL N dc lw) vcall (ctx i)
        (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) s
      else vevalBody (vLeafL N dc lw) vcall (ctx i) .skip s) = _
    rw [ite_eq_left hg, leafL_run, hsteps, ← Fusion.fusedLeaves_cx]
    rfl
  have hbody_skip : ∀ i, g.eval (ctx i).scope (ctx i).aenv = false →
      body i = FormalRV.QParamPPM.Instrument.pureStep := fun i hg ↦ by
    funext s
    show (if g.eval (ctx i).scope (ctx i).aenv then
      vevalBody (vLeafL N dc lw) vcall (ctx i)
        (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) s
      else vevalBody (vLeafL N dc lw) vcall (ctx i) .skip s) = _
    rw [ite_eq_right (by simp [hg])]
    rfl
  have hrun : vevalBody (vLeafL N dc lw) vcall vctx
      (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
      FormalRV.QParamPPM.Instrument.runIndices body trips := by
    have e : vevalBody (vLeafL N dc lw) vcall vctx
        (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
        FormalRV.QParamPPM.Instrument.runIndices body
          (List.range (vctx.eval hi - vctx.eval lo)) := funext fun s ↦ rfl
    rw [e, Fusion.runIndices_filter body
      (fun i ↦ g.eval (ctx i).scope (ctx i).aenv) hbody_skip]
    rfl
  have hstepOK : ∀ i ∈ trips, ∀ st ∈ steps, st.OK dc lw 1 (ctx i) := fun i hi' st hst ↦ by
    obtain ⟨-, -, hcd', hvt, htl, htd, -, h₀, h₁, h₂⟩ := hfacts i hi'
    have hvci : vWordL N dc lw (ctx i) (.data c) = some (c.lkind, dataWire N vctx c) := by
      rw [hcword i]; exact hvc
    obtain ⟨hd01, hd23, hd45⟩ := hdist i hi'
    have hABi : product lw [(c.lkind, dataWire N vctx c)] * Bw i *
        (product lw [(c.lkind, dataWire N vctx c)] * Bw i) = 1 := by
      rw [hA_prod, Matrix.mul_assoc, ← Matrix.mul_assoc (Bw i), hBA i hi', Matrix.mul_assoc,
        hBsq1 i hi', Matrix.mul_one, hAsq]
    have hABh : (product lw [(c.lkind, dataWire N vctx c)] * Bw i)ᴴ =
        product lw [(c.lkind, dataWire N vctx c)] * Bw i := by
      rw [hA_prod, Matrix.conjTranspose_mul, hAh, hBh1 i hi', hBA i hi']
    simp only [hsteps, Fusion.cxSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · refine ⟨_, vWords_two_phi hvci hvt, fun x hx ↦ ?_, ?_, ?_, h₀, hd01⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨htd, htl⟩
      · rw [Fusion.product_pair]; exact hABi
      · rw [Fusion.product_pair]; exact hABh
    · refine ⟨_, vWords_one_phi hvci, fun x hx ↦ ?_, ?_, ?_, h₁, hd23⟩
      · rw [List.mem_singleton.mp hx]; exact ⟨hcd, hcl⟩
      · rw [hA_prod]; exact hAsq
      · rw [hA_prod]; exact hAh
    · refine ⟨_, vWords_one_phi hvt, fun x hx ↦ ?_, hBsq1 i hi', hBh1 i hi', h₂, hd45⟩
      rw [List.mem_singleton.mp hx]; exact ⟨htd, htl⟩
  have hop : ∀ i ∈ trips, Fusion.stepsOp dc lw 1 (ctx i) steps =
      Fusion.eigP A + Fusion.eigM A * Bw i := fun i hi' ↦ by
    obtain ⟨-, -, -, hvt, -⟩ := hfacts i hi'
    have hvci : vWordL N dc lw (ctx i) (.data c) = some (c.lkind, dataWire N vctx c) := by
      rw [hcword i]; exact hvc
    have h := Fusion.cx_stepsOp (dc := dc) (lw := lw) (k := 1) (ctx := ctx i) a₀ a₁ a₂ r₀ r₁ r₂
      r₃ r₄ r₅ (vWord_phi_of hvci) (vWord_phi_of hvt) (by rw [hA_prod]; exact hAsq)
      (hBsq1 i hi') (by rw [hA_prod]; exact hBA i hi')
    rw [hA_prod] at h
    exact h
  have hacts1 : ∀ i ∈ trips, Fusion.Acts dc (body i) 64 (Fusion.eigP A + Fusion.eigM A * Bw i)
      (Fusion.stepsPorts dc lw (ctx i) steps) (steps.flatMap (Fusion.PStep.cells (ctx i))) :=
    fun i hi' ↦ by
      have h := Fusion.acts_steps (dc := dc) (lw := lw) (k := 1) (ctx i) steps (hstepOK i hi')
      rw [hop i hi', ← hbody_sel i (htrip i hi').2] at h
      have e : 4 ^ Fusion.injCount steps = 64 := by
        simp [hsteps, Fusion.cxSteps, Fusion.injCount, Fusion.PStep.injs]
      rw [e] at h
      exact h
  have hacts := Fusion.acts_runIndices (dc := dc) trips hacts1
  rw [Fusion.fan_revProd hAsq Bw trips hBA hBB, ← hprod] at hacts
  /- §5. The core, with `m = 8^(2k - 1)`: the block's eight branches against the loop's `64^k`. -/
  have hk : 0 < trips.length := List.length_pos_of_ne_nil hsel
  have h8m : 64 ^ trips.length = 8 * 8 ^ (2 * trips.length - 1) := by
    rw [show (64 : ℕ) = 8 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    congr 1
    omega
  refine simK_fusedCore_all E vcall qcall qcallOK hM hchecks hR₁ hR₂ hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree' (yc := yc) (tws := tws) hvc hcd hvts hdw hyct hkc hBsq hBh hwidth₁
    hwidth₂ (fan_sub vctx env Γ.cur.logical v lo hi g t) hfixAll hloc hw0 (fanPorts vctx v lo hi g [a₀, a₁, a₂])
    (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]) hmir' (8 ^ (2 * trips.length - 1))
    (by positivity) _ ?_ hq
  intro s ω Rx hfix hsq
  obtain ⟨S, hS, hlen, hview, hrec⟩ := hacts.2 ω s Rx hfix hsq
  have hfix' := hfix.killSrcs hacts.1
  have hlA : (ω.killSrcs (trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i) steps).reverse.flatten).Lifts
      A A := (ω.killSrcs _).lifts_wireOp (hfix' yc.val yc.isLt hcd) _
  have hG : (ω.killSrcs (trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i) steps).reverse.flatten).Lifts
      (Fusion.eigP A + Fusion.eigM A * product lw tws)
      (Fusion.eigP A + Fusion.eigM A * product lw tws) :=
    (ω.killSrcs _).lifts_add (Fusion.lifts_eigP hlA)
      ((ω.killSrcs _).lifts_mul (Fusion.lifts_eigM hlA) (hfix'.lifts hdw))
  refine ⟨(trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i) steps).reverse.flatten, S,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    obtain ⟨ops, a, ra, rb, u, hm, hya⟩ := Fusion.stepsPorts_mem (ctx i) steps y hyl
    have ha : a ∈ [a₀, a₁, a₂] := by
      simp only [hsteps, Fusion.cxSteps, List.mem_cons, List.not_mem_nil, or_false,
        Fusion.PStep.inj.injEq] at hm
      rcases hm with h | h | h
      · rw [h.2.1]; simp
      · rw [h.2.1]; simp
      · rw [h.2.1]; simp
    exact ⟨.lit ((ctx i).eval a),
      List.mem_flatMap.mpr ⟨i, hi', List.mem_map.mpr ⟨a, ha, rfl⟩⟩, by rw [hya]; rfl⟩
  · rw [hrun]; exact hS
  · rw [hlen, h8m]
  · intro s' hs'
    rw [hview s' hs', Wiring.view_smul,
      (ω.killSrcs _).lifts_conj hG ((ω.killSrcs _).lifts_conjTranspose hG), h8m]
    congr 1
    push_cast
    rfl
  · intro s' hs' reg j hj
    refine hrec s' hs' reg j (fun hcell ↦ ?_)
    obtain ⟨i, hi', hcell⟩ := List.mem_flatMap.mp hcell
    have key : ∀ r ∈ [r₀, r₁, r₂, r₃, r₄, r₅], (j, reg) = ((ctx i).eval r.idx, r.reg) → False :=
      fun r hr h ↦ hj ({ r with idx := IdxExpr.lit ((ctx i).eval r.idx) } : CSite)
        (List.mem_flatMap.mpr ⟨i, hi', List.mem_map.mpr ⟨r, hr, rfl⟩⟩)
        ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
    simp only [hsteps, Fusion.cxSteps, List.flatMap_cons, List.flatMap_nil, Fusion.PStep.cells,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcell
    rcases hcell with (h | h) | (h | h) | (h | h)
    · exact key r₀ (by simp) h
    · exact key r₁ (by simp) h
    · exact key r₂ (by simp) h
    · exact key r₃ (by simp) h
    · exact key r₄ (by simp) h
    · exact key r₅ (by simp) h

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fusedCore_all
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fan_all
