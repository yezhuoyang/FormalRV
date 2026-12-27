import FormalRV.Compile.Passes.Ccz.CczTarget
import FormalRV.Compile.Passes.Layout.LayoutSoundFusedM
import FormalRV.Compile.Passes.Fuse.FusionL
import FormalRV.Compile.Passes.Layout.LayoutSoundHadM
import FormalRV.Compile.Passes.Layout.LayoutSoundFusedBM
import FormalRV.Compile.Passes.Layout.LayoutSoundPairM

/-!
# L5 over a family table: the teleported CCZ on the target side (`fusedBlock_mix`, the stages, the views)

`fusedBlock_mix`: a fused block's eight branches, each `1/8 · G (|e⟩⟨e|_x ⊗ reset ρ) G†`; the
stages of the chain (`stage_block`, `stage_readout`, `stage_frame`, `stage_guard`, `stage_gframe`).
The kernel facts, the operator algebra and the views are those of `CczTarget`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL PLayout PFam FusedGate Trio phiF phiO phiL
  toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout} {dc lw k : Nat}
  {π π₁ π₂ π₃ : Protocol} {ck : String → Nat} {πm : ProtocolM}

variable (E : Encoding M N dc lw k) (qcall : CallAlgebra (Fin (2 ^ width)))
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §2. A fused block's branches -/

/-- The records a fused block writes: its surgeries' and its readout's. -/
def fbRecs (env : Env) (π₁ π₂ : Protocol) (cur : Cursors) (reserve₁ reserve₂ : IdxExpr) (w : Nat)
    (tr : Nat → Bool) (a β e : Bool) : Nat → Bool :=
  readoutRecords (mergedRecords (mergedRecords tr (env.recAt cur.fused₁.records) a π₁.rounds)
    (env.recAt (cur.fused₂ π₁ reserve₁).records) β π₂.rounds)
    (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e

theorem fbRecs_below (env : Env) (π₁ π₂ : Protocol) (cur : Cursors) (reserve₁ reserve₂ : IdxExpr)
    (w : Nat) (tr : Nat → Bool) (a β e : Bool) (j : Nat) (hj : j < env.recAt cur.records) :
    fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e j = tr j := by
  have hO₂ : env.recAt (cur.fused₂ π₁ reserve₁).records = env.recAt cur.records + 2 * π₁.rounds := by
    simp only [Env.recAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo =
      env.recAt cur.records + 2 * π₁.rounds + 2 * π₂.rounds := by
    simp only [Env.recAt, Cursors.readoutBand, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  simp only [fbRecs]
  rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
    mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega),
    mergedRecords_below tr (env.recAt cur.fused₁.records) a π₁.rounds j hj]

set_option maxHeartbeats 8000000 in
/-- **A fused block's branches**: on an encoded branch, its kernel has the mixture of eight
branches, one per outcome triple `a β e`, each the encoding of
`1/8 · G (|e⟩⟨e|_x ⊗ reset_x ρ) G†`, `G = Π₊(Z_c) + Π₋(Z_c) P_t` and `x` the block's ancilla. -/
theorem fusedBlock_mix (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (cur : Cursors) (blk : Nat) {c : LFactor} {ts : LTarget} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (hts : ∀ f ∈ ts, f.lfam ∈ fams)
    (hfree : opsFree (.data c :: ts.map .data) = true)
    {yc : Fin lw} (hvc : vWordL N dc lw vctx (.data c) = some (c.lkind, yc.val)) (hcd : yc.val < dc)
    {tws : List Word} (hvts : vWordsL N dc lw vctx (ts.map .data) = some tws)
    (htws : Fusion.DataWords dc lw tws) (hyct : ∀ v ∈ tws, v.2 ≠ yc.val) (hkc : c.lkind = .z)
    (hBsq : product lw tws * product lw tws = 1) (hBh : (product lw tws)ᴴ = product lw tws)
    (hwidth₁ : env.eval width₁ = π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor cur.logical .z])))
    (hwidth₂ : env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target (ancillaFactor cur.logical .x :: ts))))
    (hw0 : 0 < w)
    (hq : QOK M qcallOK env (fusedBlockM π₁ π₂ c ts cur blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ (K : Kernel (Fin (2 ^ width)))
      (hxb : ancWire dc k (env.frame.logical + env.eval cur.logical) 0 < lw),
      K.Additive ∧
      ImplementsOn (fun cf ↦ cf.seam = .idle)
        (runBody M qcall env (fusedBlockM π₁ π₂ c ts cur blk width₁ reserve₁ width₂ reserve₂ w)) K ∧
      Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) ∧
      ∀ (ρ : Density lw) (tr ty : Nat → Bool) (tsrc : FormalRV.QParamPPM.CReg → Nat → Bool),
        ∃ Y : Bool → Bool → Nat → Bool,
          mix (K.apply ⟨encoded E ρ, tr, ty, .idle, tsrc⟩) = mix (fb3.map fun o ↦
            (⟨encoded E ((1 / 8 : ℂ) •
              ((Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
                  Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) * product lw tws) *
                (wireOp lw ⟨_, hxb⟩ (Fusion.ecol o.2.2) * reset0 lw ⟨_, hxb⟩ ρ *
                  (wireOp lw ⟨_, hxb⟩ (Fusion.ecol o.2.2))ᴴ) *
                (Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
                  Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) *
                    product lw tws)ᴴ)),
              fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr o.1 o.2.1 o.2.2, Y o.1 o.2.1, .idle,
              tsrc⟩ : TState width)) := by
  /- The data operators: `A = Z_c`, `B` the targets' product. -/
  simp only [opsFree, Bool.and_eq_true] at hfree
  obtain ⟨⟨hcp, hcg⟩, hts_free⟩ := hfree
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, yc.val)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  set B : Density lw := product lw tws with hBdef
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hAB : B * A = A * B :=
    (Fusion.offWire_product (fun v hv ↦ ⟨(htws v hv).2, hyct v hv⟩)
      (FormalRV.BQCode.Pauli.Z).toMatrix).symm
  have hport_c : ∀ y : Fin lw, dc ≤ y.val → yc ≠ y := fun y hy h ↦ by
    have := congrArg Fin.val h; omega
  have hoffA : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y A :=
    fun y hy ↦ WireView.offWire_wireOp (hport_c y hy) _
  have hoffB : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y B :=
    fun y hy ↦ Fusion.offWire_product_port htws hy
  /- The statements and their representatives. -/
  obtain ⟨⟨⟨⟨-, hqP⟩, hq₁, hq₂⟩, hqR⟩, ⟨hqF₁, hqF₂⟩, hqF₃⟩ := hq
  obtain ⟨ch, hch⟩ := hqP
  obtain ⟨P₁, hP₁⟩ := qok_surgery hq₁
  obtain ⟨P₂, hP₂⟩ := qok_surgery hq₂
  obtain ⟨Pz, hPz⟩ := qok_readout hqR
  obtain ⟨Pc, hPc⟩ := hqF₁
  obtain ⟨Pt, hPt⟩ := hqF₂
  obtain ⟨Pt', hPt'⟩ := hqF₃
  have hPtt : Pt = Pt' := by rw [hPt] at hPt'; exact Option.some.inj hPt'
  subst hPtt
  set b := env.frame.logical + env.eval cur.logical with hbdef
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
  have hgz : groundWord N dc lw k (env.ground (ancillaFactor cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam cur.logical .z hb
  have hgx : groundWord N dc lw k (env.ground (ancillaFactor cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam cur.logical .x hb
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
  /- The kernel: the ancilla, two surgeries, the readout, three frames. -/
  have hwid : env.eval ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi -
      env.eval ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR₁ env [c, ancillaFactor cur.logical .z]
    cur.fused₁ blk width₁ hwidth₁ hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix E qcall hM hchecks hR₂ env (ancillaFactor cur.logical .x :: ts)
    (cur.fused₂ π₁ reserve₁) (blk + 1) width₂ hwidth₂ hP₂ hPV₂ hfix₂
  have hRO := readout_implements qcall env (ancillaFactor cur.logical .z)
    ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) hPz (by rw [hwid]; exact hw0)
  rw [hwid] at hRO
  have hpreI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq
        (.stmt (.alloc .logical ⟨cur.logical, .add cur.logical (.lit 1)⟩))
        (.stmt (.prepState .plus ⟨cur.logical, .add cur.logical (.lit 1)⟩))))
      (Kernel.deliver ch) := by
    intro u hu
    rw [runBody_seq, runBody_stmt, stmt_alloc, follow_pure, runBody_stmt,
      stmt_prepState M env .plus _ hch u hu]
    rfl
  have hpreC : Carries (Kernel.deliver ch) (fun cf ↦ cf.seam = .idle)
      (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp; simp only [Kernel.deliver, List.mem_singleton] at hp; subst hp; exact hcf
  have hROC : Carries (Kernel.readout Pz
      (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w)
      (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  set Kf := ((Kernel.branch env ((cur.fused₂ π₁ reserve₁).selector π₂) (Kernel.conjBy Pc)
      (Kernel.relabel id)).andThen
    (Kernel.branch env (cur.fused₁.selector π₁) (Kernel.conjBy Pt) (Kernel.relabel id))).andThen
    (Kernel.branch env ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) (Kernel.conjBy Pt)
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
        (.stmt (.condFrame [.bits .cRec ((cur.fused₂ π₁ reserve₁).selector π₂) 0] [c]))
        (.stmt (.condFrame [.bits .cRec (cur.fused₁.selector π₁) 0] ts)))
        (.stmt (.condFrame [.bits .cRec ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) 0]
          ts)))) Kf :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (condFrame_implements M qcall env _ [c] hPc) (condFrame_implements M qcall env _ ts hPt)
      (branch_conj_carries env _ Pc)) (condFrame_implements M qcall env _ ts hPt)
      (carries_andThen (branch_conj_carries env _ Pc) (branch_conj_carries env _ Pt))
  set K := (((Kernel.deliver ch).andThen
    ((blockKernel M env [c, ancillaFactor cur.logical .z]
      (cur.fused₁.merged π₁ [c, ancillaFactor cur.logical .z] blk) P₁ π₁.rounds
      (cur.fused₁.syndrome width₁)).andThen
    (blockKernel M env (ancillaFactor cur.logical .x :: ts)
      ((cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor cur.logical .x :: ts) (blk + 1)) P₂
      π₂.rounds ((cur.fused₂ π₁ reserve₁).syndrome width₂)))).andThen
    (Kernel.readout Pz (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w)).andThen
    Kf with hK
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (blockKernel_additive M env _ _ _ _ _)))
    (Kernel.readout_additive _ _ _)) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (fusedBlockM π₁ π₂ c ts cur blk width₁ reserve₁ width₂ reserve₂ w)) K :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (implementsOn_seq M env qcall hpreI (implementsOn_seq M env qcall hS₁.1 hS₂.1 hS₁.2) hpreC)
      hRO (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2))) hKfI
      (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
  refine ⟨K, hb, hKadd, hKI, hKC, fun Rx tr ty tsrc ↦ ?_⟩
  /- The run, as a mixture of eight branches. -/
  have hdel : (Kernel.deliver ch).apply
      (⟨encoded E Rx, tr, ty, .idle, tsrc⟩ : TState width) =
      [⟨encodeDensity E.V (prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx) ⊗ₖ zeroState, tr,
        ty, .idle, tsrc⟩] := by
    simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil, encoded,
      discardAncilla_tensor, zeroState_trace, one_smul, hact]
    rfl
  set R₀ := prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx with hR₀
  obtain ⟨y₁', hm₁⟩ := hmix₁ R₀ tr ty tsrc
  have h2 := fun a : Bool ↦ hmix₂
    (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
      projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a)
    (mergedRecords tr (env.recAt cur.fused₁.records) a π₁.rounds) y₁' tsrc
  choose y₂' hm₂ using h2
  set st : Bool → Bool → TState width := fun a β ↦
    (⟨encodeDensity E.V (projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β *
        (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
          projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
        projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β) ⊗ₖ zeroState,
      mergedRecords (mergedRecords tr (env.recAt cur.fused₁.records) a π₁.rounds)
        (env.recAt (cur.fused₂ π₁ reserve₁).records) β π₂.rounds, y₂' a, .idle, tsrc⟩ :
      TState width) with hst
  set G2 : Bool → List (TState width) := fun a ↦ [false, true].map (st a) with hG2
  have hchain := mix_bind_idx (blockKernel_additive M env _ _ _ _ _) [false, true] _ hm₁ G2
    (fun a _ ↦ hm₂ a)
  have hKapply : K.apply (⟨encoded E Rx, tr, ty, .idle, tsrc⟩ : TState width) =
      (((List.flatMap (blockKernel M env (ancillaFactor cur.logical .x :: ts)
          ((cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor cur.logical .x :: ts) (blk + 1)) P₂
          π₂.rounds ((cur.fused₂ π₁ reserve₁).syndrome width₂)).apply
        ((blockKernel M env [c, ancillaFactor cur.logical .z]
          (cur.fused₁.merged π₁ [c, ancillaFactor cur.logical .z] blk) P₁ π₁.rounds
          (cur.fused₁.syndrome width₁)).apply
            ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩)).flatMap
        (Kernel.readout Pz (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          w).apply)).flatMap Kf.apply := by
    rw [hK, Kernel.apply_andThen, Kernel.apply_andThen, Kernel.apply_andThen, hdel,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Kernel.apply_andThen]
  have hmixK := mix_flatMap_congr hKfadd (mix_flatMap_congr (Kernel.readout_additive Pz
    (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w) hchain)
  rw [← hKapply] at hmixK
  /- Each branch. -/
  have hK3_apply : ∀ (ρ : Density lw) (v : TState width),
      v.quantum = encodeDensity E.V ρ ⊗ₖ zeroState →
      (Kernel.readout Pz (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
        w).apply v =
        [false, true].map fun e ↦ ({ v.config with records := (readoutRecords v.records
          (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e * ρ *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) := by
    intro ρ v hv
    rw [readout_apply, hv]
    simp only [readout_encoded E (hM.logical_hermitian _ Pz hPz) hPzV]
  have hKf_apply : ∀ (v : TState width) (ρ : Density lw), v.quantum = encoded E ρ →
      Kf.apply v = [v.config.with (encoded E (Fusion.frameIf B
        (parity v.records (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi))
        (Fusion.frameIf B (parity v.records (env.recAt (cur.fused₁.selector π₁).lo)
            (env.recAt (cur.fused₁.selector π₁).hi))
          (Fusion.frameIf A (parity v.records (env.recAt ((cur.fused₂ π₁ reserve₁).selector π₂).lo)
              (env.recAt ((cur.fused₂ π₁ reserve₁).selector π₂).hi)) ρ))))] := by
    intro v ρ hv
    rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, branch_conj_apply]
    rw [hv, frame_encoded E hPcV, Config.with_quantum, Config.with_quantum,
      frame_encoded E hPtV, frame_encoded E hPtV]
    simp only [Config.with_config, Config.with_records, State.config_records]
    rfl
  have hO₂ : env.recAt (cur.fused₂ π₁ reserve₁).records =
      env.recAt cur.records + 2 * π₁.rounds := by
    simp only [Env.recAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo =
      env.recAt cur.records + 2 * π₁.rounds + 2 * π₂.rounds := by
    simp only [Env.recAt, Cursors.readoutBand, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₃h : env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi =
      env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hB₁ : env.recAt (cur.fused₁.selector π₁).lo = env.recAt cur.records + 2 * π₁.rounds - 2 ∧
      env.recAt (cur.fused₁.selector π₁).hi = env.recAt cur.records + 2 * π₁.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Cursors.fused₁, Env.eval_sub,
        Env.eval_add, Env.eval_lit] <;> omega
  have hB₂ : env.recAt ((cur.fused₂ π₁ reserve₁).selector π₂).lo =
        env.recAt (cur.fused₂ π₁ reserve₁).records + 2 * π₂.rounds - 2 ∧
      env.recAt ((cur.fused₂ π₁ reserve₁).selector π₂).hi =
        env.recAt (cur.fused₂ π₁ reserve₁).records + 2 * π₂.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  have hpar : ∀ a β e : Bool,
      parity (fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e) (env.recAt (cur.fused₁.selector π₁).lo)
          (env.recAt (cur.fused₁.selector π₁).hi) = a ∧
      parity (fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e)
          (env.recAt ((cur.fused₂ π₁ reserve₁).selector π₂).lo)
          (env.recAt ((cur.fused₂ π₁ reserve₁).selector π₂).hi) = β ∧
      parity (fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e)
          (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi) = e := by
    intro a β e
    refine ⟨?_, ?_, ?_⟩
    · rw [hB₁.1, hB₁.2]
      refine (parity_congr (mergedRecords tr (env.recAt cur.records) a π₁.rounds)
        (fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity tr _ a π₁.rounds hR₁)
      show readoutRecords (mergedRecords (mergedRecords tr _ a π₁.rounds) _ β π₂.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega)]
      rfl
    · rw [hB₂.1, hB₂.2]
      refine (parity_congr (mergedRecords (mergedRecords tr (env.recAt cur.fused₁.records) a
        π₁.rounds) (env.recAt (cur.fused₂ π₁ reserve₁).records) β π₂.rounds)
        (fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity _ _ β π₂.rounds hR₂)
      show readoutRecords _ _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hO₂] at hj; omega)]
    · rw [hO₃h]
      exact readoutRecords_parity _ _ w e hw0
  have hone : ∀ a β e : Bool, ∀ v : TState width,
      v = ({ (st a β).config with records := (readoutRecords (st a β).records
          (env.recAt ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e *
            (projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β *
              (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
                projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
              projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β) *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) →
      Kf.apply v = [(⟨encoded E ((1 / 8 : ℂ) •
          ((Fusion.eigP A + Fusion.eigM A * B) *
            (wireOp lw xw (Fusion.ecol e) * reset0 lw xw Rx * (wireOp lw xw (Fusion.ecol e))ᴴ) *
            (Fusion.eigP A + Fusion.eigM A * B)ᴴ)),
          fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e, y₂' a, .idle, tsrc⟩ : TState width)] := by
    intro a β e v hv
    have hvrec : v.records = fbRecs env π₁ π₂ cur reserve₁ reserve₂ w tr a β e := by rw [hv]; rfl
    rw [hKf_apply v _ (by rw [hv]; rfl)]
    obtain ⟨hp₁, hp₂, hp₃⟩ := hpar a β e
    rw [hvrec, hp₁, hp₂, hp₃, hR₀,
      gate_density hAsq hBsq hAB hAh hBh (hoffA xw hxdc) (hoffB xw hxdc) (fun _ ↦ xw) rfl a β e Rx]
    rw [hv]
    rfl
  refine ⟨fun a _ ↦ y₂' a, hmixK.trans (congrArg mix ?_)⟩
  rw [List.flatMap_assoc, List.flatMap_assoc]
  simp only [fb3, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun a _ ↦ ?_
  simp only [hG2, List.flatMap_map]
  refine List.flatMap_congr fun β _ ↦ ?_
  rw [hK3_apply _ (st a β) rfl, List.flatMap_map]
  exact flatMap_singleton_eq _ _ _ fun e _ ↦ hone a β e _ rfl

/-! ## §3. Stages of an encoded run

A branch `u` is the encoding of `ρ` with records `r`, an idle seam and source register `z`:
`Enc`.  Each stage below takes a list whose mixture is that of indexed encoded branches to the
same form, one index level deeper for a measurement. -/

/-- The branch is the encoding of `ρ`, with records `r`, idle, and source register `z`. -/
def Enc (u : TState width) (ρ : Density lw) (r : Nat → Bool)
    (z : FormalRV.QParamPPM.CReg → Nat → Bool) : Prop :=
  u.quantum = encoded E ρ ∧ u.records = r ∧ u.seam = .idle ∧ u.source = z

theorem Enc.eta {u : TState width} {ρ : Density lw} {r : Nat → Bool}
    {z : FormalRV.QParamPPM.CReg → Nat → Bool} (h : Enc E u ρ r z) :
    u = ⟨encodeDensity E.V ρ ⊗ₖ zeroState, r, u.syndrome, .idle, z⟩ := by
  obtain ⟨hq, hr, hs, hz⟩ := h
  obtain ⟨q, r', y, se, src⟩ := u
  simp only at hq hr hs hz
  subst hr hs hz
  rw [hq]
  rfl

/-- **A surgery stage**: one index level per outcome. -/
theorem stage_block {K : Kernel (Fin (2 ^ width))} (hK : K.Additive) (F : Density lw) (o R : Nat)
    (hmix : ∀ (ρ : Density lw) (r y : Nat → Bool) (z : FormalRV.QParamPPM.CReg → Nat → Bool),
      ∃ y' : Nat → Bool,
        mix (K.apply ⟨encodeDensity E.V ρ ⊗ₖ zeroState, r, y, .idle, z⟩) =
          mix ([false, true].map fun b ↦
            (⟨encodeDensity E.V (projHalf F b * ρ * projHalf F b) ⊗ₖ zeroState,
              mergedRecords r o b R, y', .idle, z⟩ : TState width)))
    {L : List (TState width)} {ι : Type} (xs : List ι) (f : ι → TState width)
    (h : mix L = mix (xs.map f)) (ρf : ι → Density lw) (rf : ι → Nat → Bool)
    (z : FormalRV.QParamPPM.CReg → Nat → Bool) (hf : ∀ i ∈ xs, Enc E (f i) (ρf i) (rf i) z) :
    ∃ f' : ι × Bool → TState width,
      mix (L.flatMap K.apply) =
        mix ((xs.flatMap fun i ↦ [false, true].map (Prod.mk i)).map f') ∧
      ∀ p ∈ xs.flatMap (fun i ↦ [false, true].map (Prod.mk i)),
        Enc E (f' p) (projHalf F p.2 * ρf p.1 * projHalf F p.2) (mergedRecords (rf p.1) o p.2 R) z := by
  choose Y hY using hmix
  set f' : ι × Bool → TState width := fun p ↦
    ⟨encodeDensity E.V (projHalf F p.2 * ρf p.1 * projHalf F p.2) ⊗ₖ zeroState,
      mergedRecords (rf p.1) o p.2 R, Y (ρf p.1) (rf p.1) (f p.1).syndrome z, .idle, z⟩ with hf'
  refine ⟨f', mix_bind_dep hK xs f h (fun _ ↦ [false, true]) (fun i b ↦ f' (i, b))
    (fun i hi ↦ ?_), fun p _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [(hf i hi).eta E, hY]

/-- **A readout stage.** -/
theorem stage_readout (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (F : Density lw)
    (hP : P.conjTranspose = P) (hPV : P * E.V = E.V * F) (lo w : Nat)
    {L : List (TState width)} {ι : Type} (xs : List ι) (f : ι → TState width)
    (h : mix L = mix (xs.map f)) (ρf : ι → Density lw) (rf : ι → Nat → Bool)
    (z : FormalRV.QParamPPM.CReg → Nat → Bool) (hf : ∀ i ∈ xs, Enc E (f i) (ρf i) (rf i) z) :
    ∃ f' : ι × Bool → TState width,
      mix (L.flatMap (Kernel.readout P lo w).apply) =
        mix ((xs.flatMap fun i ↦ [false, true].map (Prod.mk i)).map f') ∧
      ∀ p ∈ xs.flatMap (fun i ↦ [false, true].map (Prod.mk i)),
        Enc E (f' p) (projHalf F p.2 * ρf p.1 * projHalf F p.2) (readoutRecords (rf p.1) lo w p.2)
          z := by
  set f' : ι × Bool → TState width := fun p ↦
    ⟨encodeDensity E.V (projHalf F p.2 * ρf p.1 * projHalf F p.2) ⊗ₖ zeroState,
      readoutRecords (rf p.1) lo w p.2, (f p.1).syndrome, .idle, z⟩ with hf'
  refine ⟨f', mix_bind_dep (Kernel.readout_additive P lo w) xs f h (fun _ ↦ [false, true])
      (fun i b ↦ f' (i, b)) (fun i hi ↦ ?_), fun p _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [(hf i hi).eta E, readout_apply]
  simp only [readout_encoded E hP hPV]
  rfl

/-- **A frame stage**: the frame on the band, whose parity is `β`. -/
theorem stage_frame (env : Env) (band : Band) (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (F : Density lw) (hPV : P * E.V = E.V * F)
    {L : List (TState width)} {ι : Type} (xs : List ι) (f : ι → TState width)
    (h : mix L = mix (xs.map f)) (ρf : ι → Density lw) (rf : ι → Nat → Bool)
    (z : FormalRV.QParamPPM.CReg → Nat → Bool) (hf : ∀ i ∈ xs, Enc E (f i) (ρf i) (rf i) z)
    (β : ι → Bool) (hβ : ∀ i ∈ xs, parity (rf i) (env.recAt band.lo) (env.recAt band.hi) = β i) :
    ∃ f' : ι → TState width,
      mix (L.flatMap (Kernel.branch env band (Kernel.conjBy P) (Kernel.relabel id)).apply) =
        mix (xs.map f') ∧
      ∀ i ∈ xs, Enc E (f' i) (Fusion.frameIf F (β i) (ρf i)) (rf i) z := by
  refine ⟨fun i ↦ ⟨encodeDensity E.V (Fusion.frameIf F (β i) (ρf i)) ⊗ₖ zeroState, rf i,
      (f i).syndrome, .idle, z⟩,
    mix_map_step (Kernel.branch_additive env band (Kernel.conjBy_additive P)
      (Kernel.relabel_additive _)) xs f h _ (fun i hi ↦ ?_), fun i _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [(hf i hi).eta E, branch_conj_apply]
  simp only [Config.with_config, Config.with_quantum, Config.with_records, State.config_records]
  have hb := hβ i hi
  simp only [State.config] at hb ⊢
  rw [hb, show encodeDensity E.V (ρf i) ⊗ₖ zeroState = encoded E (ρf i) from rfl,
    frame_encoded E hPV]
  rfl

/-- **A guarded block stage**: the block's branches when the band's parity `β` is set, the
branch itself otherwise. -/
theorem stage_guard {Kb : Kernel (Fin (2 ^ width))} (hKb : Kb.Additive) (env : Env) (band : Band)
    (Gq : Density lw → Bool × Bool × Bool → Density lw)
    (Gr : (Nat → Bool) → Bool × Bool × Bool → Nat → Bool)
    (hFB : ∀ (ρ : Density lw) (tr ty : Nat → Bool) (tsrc : FormalRV.QParamPPM.CReg → Nat → Bool),
      ∃ Y : Bool → Bool → Nat → Bool,
        mix (Kb.apply ⟨encoded E ρ, tr, ty, .idle, tsrc⟩) =
          mix (fb3.map fun o ↦ (⟨encoded E (Gq ρ o), Gr tr o, Y o.1 o.2.1, .idle, tsrc⟩ :
            TState width)))
    {L : List (TState width)} {ι : Type} (xs : List ι) (f : ι → TState width)
    (h : mix L = mix (xs.map f)) (ρf : ι → Density lw) (rf : ι → Nat → Bool)
    (z : FormalRV.QParamPPM.CReg → Nat → Bool) (hf : ∀ i ∈ xs, Enc E (f i) (ρf i) (rf i) z)
    (β : ι → Bool) (hβ : ∀ i ∈ xs, parity (rf i) (env.recAt band.lo) (env.recAt band.hi) = β i) :
    ∃ f' : ι × (Bool × Bool × Bool) → TState width,
      mix (L.flatMap (Kernel.branch env band Kb (Kernel.relabel id)).apply) =
        mix ((xs.flatMap fun i ↦ (if β i then fb3 else [(false, false, false)]).map
          (Prod.mk i)).map f') ∧
      ∀ p ∈ xs.flatMap (fun i ↦ (if β i then fb3 else [(false, false, false)]).map (Prod.mk i)),
        Enc E (f' p) (if β p.1 then Gq (ρf p.1) p.2 else ρf p.1)
          (if β p.1 then Gr (rf p.1) p.2 else rf p.1) z := by
  choose Y hY using hFB
  set f' : ι × (Bool × Bool × Bool) → TState width := fun p ↦
    if β p.1 then ⟨encoded E (Gq (ρf p.1) p.2), Gr (rf p.1) p.2,
      Y (ρf p.1) (rf p.1) (f p.1).syndrome z p.2.1 p.2.2.1, .idle, z⟩ else f p.1 with hf'
  refine ⟨f', mix_bind_dep (Kernel.branch_additive env band hKb (Kernel.relabel_additive _)) xs f h
      (fun i ↦ if β i then fb3 else [(false, false, false)]) (fun i o ↦ f' (i, o))
      (fun i hi ↦ ?_), fun p hp ↦ ?_⟩
  · rw [branch_apply]
    have hb := hβ i hi
    have hrec : (f i).records = rf i := (hf i hi).2.1
    rw [hrec, hb]
    cases hβi : β i
    · simp only [Bool.false_eq_true, ite_false, relabel_apply, List.map_cons, List.map_nil, hf',
        hβi]
    · simp only [ite_true, hf', hβi]
      rw [(hf i hi).eta E]
      erw [hY]
  · obtain ⟨hp1, -⟩ := mem_dep hp
    cases hβp : β p.1
    · simp only [hf', hβp, Bool.false_eq_true, ite_false]
      exact hf p.1 hp1
    · simp only [hf', hβp, ite_true]
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A guarded frame stage**: the frame when both bands' parities are set. -/
theorem stage_gframe (env : Env) (band₁ band₂ : Band)
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (F : Density lw) (hPV : P * E.V = E.V * F)
    {L : List (TState width)} {ι : Type} (xs : List ι) (f : ι → TState width)
    (h : mix L = mix (xs.map f)) (ρf : ι → Density lw) (rf : ι → Nat → Bool)
    (z : FormalRV.QParamPPM.CReg → Nat → Bool) (hf : ∀ i ∈ xs, Enc E (f i) (ρf i) (rf i) z)
    (β₁ β₂ : ι → Bool)
    (hβ₁ : ∀ i ∈ xs, parity (rf i) (env.recAt band₁.lo) (env.recAt band₁.hi) = β₁ i)
    (hβ₂ : ∀ i ∈ xs, parity (rf i) (env.recAt band₂.lo) (env.recAt band₂.hi) = β₂ i) :
    ∃ f' : ι → TState width,
      mix (L.flatMap (Kernel.branch env band₁
        (Kernel.branch env band₂ (Kernel.conjBy P) (Kernel.relabel id)) (Kernel.relabel id)).apply) =
        mix (xs.map f') ∧
      ∀ i ∈ xs, Enc E (f' i) (Fusion.frameIf F (β₁ i && β₂ i) (ρf i)) (rf i) z := by
  refine ⟨fun i ↦ ⟨encodeDensity E.V (Fusion.frameIf F (β₁ i && β₂ i) (ρf i)) ⊗ₖ zeroState, rf i,
      (f i).syndrome, .idle, z⟩,
    mix_map_step (Kernel.branch_additive env band₁ (Kernel.branch_additive env band₂
      (Kernel.conjBy_additive P) (Kernel.relabel_additive _)) (Kernel.relabel_additive _)) xs f h _
      (fun i hi ↦ ?_), fun i _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [branch_apply]
  have hrec : (f i).records = rf i := (hf i hi).2.1
  rw [hrec, hβ₁ i hi]
  cases hb₁ : β₁ i
  · simp only [Bool.false_eq_true, ite_false, relabel_apply, Bool.false_and]
    rw [(hf i hi).eta E]
    simp [Fusion.frameIf]
  · simp only [ite_true, Bool.true_and]
    rw [(hf i hi).eta E, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, Config.with_records, State.config_records]
    have hb := hβ₂ i hi
    simp only [State.config] at hb ⊢
    rw [hb, show encodeDensity E.V (ρf i) ⊗ₖ zeroState = encoded E (ρf i) from rfl,
      frame_encoded E hPV]
    rfl

/-! ## §4. The views of the teleported `CCZ`'s branches

Through a wiring that carries the data wires and none of the ancillas, every stage of a branch
acts on the view by a weighted conjugation (`act`): the teleportation leaves
`1/64 · S (view R) S†`, `S` the shifted `CCZ` (`view_tele`), a fired fix-up conjugates by its `CZ`
at weight `1/8` (`view_fix`), a frame by its Pauli (`view_frameIf`).  The fix-ups undo the shift
(`Fusion.fixups_shift`), so the branch is `w · CCZ (view R) CCZ†` (`act_chain`). -/

section views

variable {n : Nat}

end views

section views2

variable {lw : Nat}

end views2

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean fusedBlock_mix
