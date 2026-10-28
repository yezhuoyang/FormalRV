import FormalRV.Compile.Passes.Layout.LayoutSoundFusedM
import FormalRV.Compile.Passes.Select.SelectLayoutBridge
import FormalRV.Compile.Passes.Fuse.FusionL

/-!
# L5 over a family table: the fused gates

The multi-family form of the fused-gate section of `FormalRV/Compile/Passes/Layout/LayoutSound.lean`: the same lemmas over a family table.

The leaf lemmas (`simK_measure`, `simK_rotate`, …) keep a plain `Protocol` `π`: the main theorem
instantiates it with the surgery's own protocol `πm.at target`.  The control lemmas take the
body's derivation over `LayoutM.Lays fams πm ck`.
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
  {π π₁ π₂ π₃ : Protocol} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 8000000 in
/-- **A-Had is sound**: the `H` gadget simulates ppmc's `H`.  The source's sixty-four branches
each clean to `1/128 · √2H (view R) √2H†` (`hadBranches_view`); the gadget's sixteen to
`1/32 · √2H (view R) √2H†` (`had_gate_density`, the ancilla dead); four equal parts of each
target branch pair with the source branches. -/
theorem simK_had (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) (hR₃ : 0 < π₃.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState) {q : LFactor} {xFirst : Bool} {h : Trio} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
    (hq : q.lfam ∈ fams) (hfree : opsFree [.data q] = true)
    (hpfree : h.ports.all srcFree = true)
    (hrec : h.records.all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
    (hports : (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
    (hkind : q.lkind = .z)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π₁.rounds * cksum ck (parentBlocks (env.target [q.asX, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target [q])))
    (hwidth₃ : ∀ env : Env, env.eval width₃ = π₃.rounds * cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, q.asX])))
    (hw0 : 0 < w)
    (hmir : h.records.all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.hadamard q xFirst h)))
    (hqok : QOK M qcallOK env
      (hadBlockM π₁ π₂ π₃ q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) :
    ∃ K, SimK E env Γ (Γ.afterHadM π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ w h.ports h.records)
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.hadamard q xFirst h)))
      (runBody M qcall env
        (hadBlockM π₁ π₂ π₃ q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) K := by
  /- §1. The premises. -/
  obtain ⟨⟨words, hwords⟩, hfit⟩ := hok
  obtain ⟨wq, hvq⟩ : ∃ wq, vWordL N dc lw vctx (.data q) = some wq := by
    simp only [vWordsL, List.mapM_cons, List.mapM_nil] at hwords
    cases h' : vWordL N dc lw vctx (.data q) with
    | none => simp [h'] at hwords
    | some wq => exact ⟨wq, rfl⟩
  obtain ⟨hwq, hql, hqd⟩ := vWord_data hvq
  subst hwq
  have hfree' := hfree
  simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree'
  obtain ⟨hqp, hqg⟩ := hfree'
  set yq : Fin lw := ⟨dataWire N vctx q, hql⟩ with hyq
  have hvx : vWordL N dc lw vctx (.data q.asX) =
      some (.x, dataWire N vctx q) := by
    simp only [vWordL, FormalRV.QParamQEC.Syntax.LFactor.asX] at hvq ⊢
    cases hN : N.lookup q.lfam with
    | none => rw [hN] at hvq; cases hvq
    | some nf =>
        rw [hN] at hvq
        simp only at hvq ⊢
        split_ifs at hvq with hh
        · rw [if_pos hh]; simp [dataWire, hN]
        all_goals first | done | (cases hvq)
  have hmir' : ∀ x ∈ h.records, x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  /- §2. The data operators `Z_q`, `X_q`. -/
  set Zq : Density lw := wireOp lw yq (FormalRV.BQCode.Pauli.Z).toMatrix with hZqdef
  set Xq : Density lw := wireOp lw yq (FormalRV.BQCode.Pauli.X).toMatrix with hXqdef
  have hZq_prod : product lw [(q.lkind, dataWire N vctx q)] = Zq := by
    rw [hkind]; exact Fusion.product_port .z yq
  have hXq_prod : product lw [((FormalRV.PPM.Prog.PKind.x),
      dataWire N vctx q)] = Xq := Fusion.product_port .x yq
  have hport_q : ∀ y : Fin lw, dc ≤ y.val → yq ≠ y := fun y hy h ↦ by
    have := congrArg Fin.val h; simp only [hyq] at this; omega
  /- §3. The source ports and records. -/
  have hmemP : ∀ a, a = h.a₀ ∨ a = h.a₁ ∨ a = h.a₂ → a ∈ h.ports := by
    intro a ha; rcases ha with rfl | rfl | rfl <;> simp [Trio.ports]
  have hmemR : ∀ x, x = h.r₀ ∨ x = h.r₁ ∨ x = h.r₂ ∨ x = h.r₃ ∨ x = h.r₄ ∨ x = h.r₅ →
      x ∈ h.records := by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Trio.records]
  have hpe : ∀ a ∈ h.ports, env.eval a = vctx.eval a :=
    fun a ha ↦ hA.eval (List.all_eq_true.mp hpfree a ha)
  have hre : ∀ x ∈ h.records, env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  have hf : Fusion.Trio.Fits dc lw vctx h :=
    ⟨hfit _ (hmemP _ (Or.inl rfl)), hfit _ (hmemP _ (Or.inr (Or.inl rfl))),
      hfit _ (hmemP _ (Or.inr (Or.inr rfl)))⟩
  simp only [Bool.and_eq_true] at hdist hports
  obtain ⟨⟨hd01, hd23⟩, hd45⟩ := hdist
  obtain ⟨⟨hp01, hp02⟩, hp12⟩ := hports
  have happ : Fusion.Trio.Apart vctx h := by
    refine ⟨fun ⟨h1, h2⟩ ↦ sdistinct_sound env hd01 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env hd23 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env hd45 (Prod.ext h1.symm ?_)⟩
    · rw [hre _ (hmemR _ (Or.inl rfl)), hre _ (hmemR _ (Or.inr (Or.inl rfl)))]; exact h2.symm
    · rw [hre _ (hmemR _ (Or.inr (Or.inr (Or.inl rfl)))),
        hre _ (hmemR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact h2.symm
    · rw [hre _ (hmemR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        hre _ (hmemR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]; exact h2.symm
  set y₀ : Fin lw := ⟨dc + vctx.eval h.a₀, by have := hf.1; omega⟩ with hy₀
  set y₁ : Fin lw := ⟨dc + vctx.eval h.a₁, by have := hf.2.1; omega⟩ with hy₁
  set y₂ : Fin lw := ⟨dc + vctx.eval h.a₂, by have := hf.2.2; omega⟩ with hy₂
  have he₀ := hpe _ (hmemP _ (Or.inl rfl))
  have he₁ := hpe _ (hmemP _ (Or.inr (Or.inl rfl)))
  have he₂ := hpe _ (hmemP _ (Or.inr (Or.inr rfl)))
  have hy01 : y₀ ≠ y₁ := fun hh ↦ pdistinct_sound env hp01 (by
    rw [he₀, he₁]; have := congrArg Fin.val hh; simp only [hy₀, hy₁] at this; omega)
  have hy02 : y₀ ≠ y₂ := fun hh ↦ pdistinct_sound env hp02 (by
    rw [he₀, he₂]; have := congrArg Fin.val hh; simp only [hy₀, hy₂] at this; omega)
  have hy12 : y₁ ≠ y₂ := fun hh ↦ pdistinct_sound env hp12 (by
    rw [he₁, he₂]; have := congrArg Fin.val hh; simp only [hy₁, hy₂] at this; omega)
  have hys : ∀ y ∈ [y₀, y₁, y₂], ∃ a ∈ h.ports, y.val = dc + env.eval a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨h.a₀, hmemP _ (Or.inl rfl), by simp only [hy₀]; rw [he₀]⟩
    · exact ⟨h.a₁, hmemP _ (Or.inr (Or.inl rfl)), by simp only [hy₁]; rw [he₁]⟩
    · exact ⟨h.a₂, hmemP _ (Or.inr (Or.inr rfl)), by simp only [hy₂]; rw [he₂]⟩
  /- §4. The target's statements and their representatives. -/
  obtain ⟨⟨⟨⟨-, hqP⟩, hq₁, hq₂, hqM⟩, hq₃, hqR⟩, ⟨hqF₁, hqF₄⟩, hqF₂, hqF₃⟩ := hqok
  obtain ⟨ch, hch⟩ := hqP
  obtain ⟨P₁, hP₁⟩ := qok_surgery hq₁
  obtain ⟨P₂, hP₂⟩ := qok_surgery hq₂
  obtain ⟨P₃, hP₃⟩ := qok_surgery hq₃
  obtain ⟨Pz, hPz⟩ := qok_readout hqR
  obtain ⟨Pm, hPm⟩ := hqM
  obtain ⟨Pm₁, hPm₁⟩ := hqF₁
  obtain ⟨Pm₄, hPm₄⟩ := hqF₄
  obtain ⟨Pq, hPq⟩ := hqF₂
  obtain ⟨Pq₃, hPq₃⟩ := hqF₃
  have e₁ : Pm = Pm₁ := by rw [hPm] at hPm₁; exact Option.some.inj hPm₁
  have e₄ : Pm = Pm₄ := by rw [hPm] at hPm₄; exact Option.some.inj hPm₄
  have e₃ : Pq = Pq₃ := by rw [hPq] at hPq₃; exact Option.some.inj hPq₃
  subst e₁ e₄ e₃
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have hch' : M.deliver (.state .plus) ("LogicalAncilla", b, b + 1) = some ch := by
    have hh := hch
    simp only [Env.eval_add, Env.eval_lit, hA.lfam] at hh
    rw [← Nat.add_assoc] at hh
    exact hh
  obtain ⟨hb, hadd, hact⟩ := E.deliverPlus b ch hch'
  set xw : Fin lw := ⟨ancWire dc k b 0, hb⟩ with hxw
  have hxdc : dc ≤ xw.val := by simp only [hxw, ancWire]; omega
  have hqx : yq ≠ xw := hport_q xw hxdc
  have hgq := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA hq hqp hqg hvq
  have hgqx := groundWord_vdata (dc := dc) (lw := lw) (k := k) (f := q.asX) hA hq hqp hqg hvx
  have hgz : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .z hb
  have hgx : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .x hb
  have hqX : q.asX.lfam ∈ fams := hq
  obtain ⟨hPV₁, hfix₁⟩ := E.logical _ [(.x, yq.val), (.z, xw.val)] P₁ (by simp [groundWords, Env.target, hgqx, hgz, hyq]) hP₁
  obtain ⟨hPV₂, hfix₂⟩ := E.logical _ [(q.lkind, yq.val)] P₂ (by simp [groundWords, Env.target, hgq, hyq]) hP₂
  obtain ⟨hPV₃, hfix₃⟩ := E.logical _ [(.x, xw.val), (.x, yq.val)] P₃ (by simp [groundWords, Env.target, hgqx, hgx, hyq]) hP₃
  obtain ⟨hPzV, -⟩ := E.logical _ [(.z, xw.val)] Pz (by simp [groundWords, Env.target, hgz]) hPz
  obtain ⟨hPmV, -⟩ := E.logical _ [(.x, yq.val)] Pm (by simp [groundWords, Env.target, hgqx, hyq]) hPm
  obtain ⟨hPqV, -⟩ := E.logical _ [(q.lkind, yq.val)] Pq (by simp [groundWords, Env.target, hgq, hyq]) hPq
  have hZx : product lw [(.z, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix :=
    Fusion.product_port .z xw
  have hXx : product lw [(.x, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix :=
    Fusion.product_port .x xw
  rw [Fusion.product_pair, hXq_prod, hZx] at hPV₁
  rw [hZq_prod] at hPV₂
  rw [Fusion.product_pair, hXx, hXq_prod] at hPV₃
  rw [hZx] at hPzV
  rw [hXq_prod] at hPmV
  rw [hZq_prod] at hPqV
  /- §5. The target's kernel. -/
  set c₁ := Γ.cur.fused₁ with hc₁
  set c₂ := Γ.cur.had₂ π₁ reserve₁ with hc₂
  set c₃ := Γ.cur.had₃M π₁ π₂ reserve₁ reserve₂ with hc₃
  set c₄ := Γ.cur.had₄M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ with hc₄
  have hwid : env.eval (c₄.readoutBand w).hi - env.eval (c₄.readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR₁ env
    [q.asX, ancillaFactor Γ.cur.logical .z] c₁ Γ.blk width₁ (hwidth₁ env) hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix E qcall hM hchecks hR₂ env [q] c₂ (Γ.blk + 1) width₂
    (hwidth₂ env) hP₂ hPV₂ hfix₂
  obtain ⟨hS₃, hmix₃⟩ := block_mix E qcall hM hchecks hR₃ env
    [ancillaFactor Γ.cur.logical .x, q.asX] c₃ (Γ.blk + 2) width₃ (hwidth₃ env) hP₃ hPV₃ hfix₃
  have hRO := readout_implements qcall env (ancillaFactor Γ.cur.logical .z)
    (c₄.readoutBand w) hPz (by rw [hwid]; exact hw0)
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
  have hROC : Carries (Kernel.readout Pz (env.recAt (c₄.readoutBand w).lo) w)
      (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  set Kmid := Kernel.branch env (c₂.selector π₂) (Kernel.conjBy Pm) (Kernel.relabel id) with hKmid
  have hmidI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.stmt (.condFrame [.bits .cRec (c₂.selector π₂) 0] [q.asX]))) Kmid :=
    condFrame_implements M qcall env _ [q.asX] hPm
  have hmidC := branch_conj_carries env (c₂.selector π₂) Pm
  have hmidAdd : Kmid.Additive :=
    Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)
  set Kf := ((Kernel.branch env (c₁.selector π₁) (Kernel.conjBy Pm) (Kernel.relabel id)).andThen
      (Kernel.branch env (c₄.readoutBand w) (Kernel.conjBy Pm) (Kernel.relabel id))).andThen
    ((Kernel.branch env (c₂.selector π₂) (Kernel.conjBy Pq) (Kernel.relabel id)).andThen
      (Kernel.branch env (c₃.selector π₃) (Kernel.conjBy Pq) (Kernel.relabel id))) with hKf
  have hKfC : Carries Kf (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (branch_conj_carries env _ Pm) (branch_conj_carries env _ Pm))
      (carries_andThen (branch_conj_carries env _ Pq) (branch_conj_carries env _ Pq))
  have hKfadd : Kf.Additive :=
    Kernel.andThen_additive (Kernel.andThen_additive
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)))
      (Kernel.andThen_additive
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)))
  have hKfI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq (.seq
          (.stmt (.condFrame [.bits .cRec (c₁.selector π₁) 0] [q.asX]))
          (.stmt (.condFrame [.bits .cRec (c₄.readoutBand w) 0] [q.asX])))
        (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π₂) 0] [q]))
          (.stmt (.condFrame [.bits .cRec (c₃.selector π₃) 0] [q]))))) Kf :=
    implementsOn_seq M env qcall
      (implementsOn_seq M env qcall (condFrame_implements M qcall env _ [q.asX] hPm)
        (condFrame_implements M qcall env _ [q.asX] hPm) (branch_conj_carries env _ Pm))
      (implementsOn_seq M env qcall (condFrame_implements M qcall env _ [q] hPq)
        (condFrame_implements M qcall env _ [q] hPq) (branch_conj_carries env _ Pq))
      (carries_andThen (branch_conj_carries env _ Pm) (branch_conj_carries env _ Pm))
  set B₁ := blockKernel M env [q.asX, ancillaFactor Γ.cur.logical .z]
    (c₁.merged π₁ [q.asX, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π₁.rounds (c₁.syndrome width₁)
    with hB₁
  set B₂ := blockKernel M env [q] (c₂.merged π₂ [q] (Γ.blk + 1)) P₂ π₂.rounds (c₂.syndrome width₂)
    with hB₂
  set B₃ := blockKernel M env [ancillaFactor Γ.cur.logical .x, q.asX]
    (c₃.merged π₃ [ancillaFactor Γ.cur.logical .x, q.asX] (Γ.blk + 2)) P₃ π₃.rounds
    (c₃.syndrome width₃) with hB₃
  set RO := Kernel.readout Pz (env.recAt (c₄.readoutBand w).lo) w with hRO'
  set K := (((Kernel.deliver ch).andThen (B₁.andThen (B₂.andThen Kmid))).andThen
    (B₃.andThen RO)).andThen Kf with hK
  have hC₁₂ : Carries (B₁.andThen (B₂.andThen Kmid)) (fun cf ↦ cf.seam = .idle)
      (fun cf ↦ cf.seam = .idle) :=
    carries_andThen hS₁.2 (carries_andThen hS₂.2 hmidC)
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC hC₁₂) (carries_andThen hS₃.2 hROC))
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (Kernel.andThen_additive
        (blockKernel_additive M env _ _ _ _ _) hmidAdd)))
    (Kernel.andThen_additive (blockKernel_additive M env _ _ _ _ _)
      (Kernel.readout_additive _ _ _))) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env
        (hadBlockM π₁ π₂ π₃ q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) K :=
    implementsOn_seq M env qcall
      (implementsOn_seq M env qcall
        (implementsOn_seq M env qcall hpreI
          (implementsOn_seq M env qcall hS₁.1
            (implementsOn_seq M env qcall hS₂.1 hmidI hS₂.2) hS₁.2) hpreC)
        (implementsOn_seq M env qcall hS₃.1 hRO hS₃.2) (carries_andThen hpreC hC₁₂))
      hKfI (carries_andThen (carries_andThen hpreC hC₁₂) (carries_andThen hS₃.2 hROC))
  refine ⟨K, ⟨hKadd, hKI, hKC⟩, fun s tt hr ↦ ?_⟩
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := tt
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  /- §6. The source run: sixty-four branches, each `1/128 · √2H (view R) √2H†` on the view. -/
  set ω' := ω.killSrcs [y₀, y₁, y₂] with hω'
  have hax : product lw [if xFirst then ((FormalRV.PPM.Prog.PKind.x),
      dataWire N vctx q) else (q.lkind,
        dataWire N vctx q)] = wireOp lw yq (Fusion.hAxisM xFirst) := by
    cases xFirst
    · simpa [Fusion.hAxisM] using hZq_prod
    · simpa [Fusion.hAxisM] using hXq_prod
  have hax' : product lw [if xFirst then (q.lkind, dataWire N vctx q)
      else ((FormalRV.PPM.Prog.PKind.x), dataWire N vctx q)] =
      wireOp lw yq (Fusion.hAxisM' xFirst) := by
    cases xFirst
    · simpa [Fusion.hAxisM'] using hXq_prod
    · simpa [Fusion.hAxisM'] using hZq_prod
  have hrun := Fusion.runBase_had (k := 1) vctx (phiF N lw q) xFirst h (vWord_phi_of hvq) (vWord_phi_asX hvx) hf happ s
  rw [hax, hax'] at hrun
  obtain ⟨S, hS, hSlen, hSq, hSr⟩ : ∃ S : List (SState lw),
      vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.hadamard q xFirst h)) s = .ok S ∧
        S.length = 64 ∧
      (∀ s' ∈ S, ω'.clean s'.quantum =
        (1 / 128 : ℂ) • (wireOp lw yq Fusion.hMat * ω'.view Rx * (wireOp lw yq Fusion.hMat)ᴴ)) ∧
      (∀ s' ∈ S, ∀ reg i, (∀ x ∈ h.records, ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
        s'.records reg i = s.records reg i) := by
    refine ⟨_, (leafL_run N dc lw vcall vctx _ s).trans hrun, Fusion.trioBranches_length .., fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦ ?_⟩
    · exact Fusion.hadBranches_view xFirst hy01 hy02 hy12
        (fun v hv ↦ hport_q v (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> exact Nat.le_add_right _ _))
        (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) _ (hPo.data yq.val yq.isLt hqd) hsq s' hs'
    · exact Fusion.trioBranches_records _ _ _ _ _ _ _ h _ s reg i
        (fun x hx hh ↦ hi x hx ⟨hh.1, by rw [hre x hx]; exact hh.2⟩) s' hs'
  /- §7. The target run, as a mixture of sixteen branches. -/
  have hdel : (Kernel.deliver ch).apply
      (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      [⟨encodeDensity E.V (prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx) ⊗ₖ zeroState, tr,
        ty, .idle, tsrc⟩] := by
    simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil, discardAncilla_tensor,
      zeroState_trace, one_smul, hact]
    rfl
  set R₀ := prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx with hR₀
  set P1F : Density lw := Xq * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix with hP1F
  set P3F : Density lw := wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix * Xq with hP3F
  set rec1 : Bool → Nat → Bool := fun a ↦ mergedRecords tr (env.recAt c₁.records) a π₁.rounds
    with hrec1
  set rec2 : Bool → Bool → Nat → Bool := fun a β ↦
    mergedRecords (rec1 a) (env.recAt c₂.records) β π₂.rounds with hrec2
  set Q2 : Bool → Bool → Density lw := fun a β ↦
    projHalf Zq β * (projHalf P1F a * R₀ * projHalf P1F a) * projHalf Zq β with hQ2
  obtain ⟨y₁', hm₁⟩ := hmix₁ R₀ tr ty tsrc
  have h2 := fun a : Bool ↦ hmix₂ (projHalf P1F a * R₀ * projHalf P1F a) (rec1 a) y₁' tsrc
  choose y₂' hm₂ using h2
  set G2 : Bool → List (TState width) := fun a ↦ [false, true].map fun β ↦
    (⟨encodeDensity E.V (Q2 a β) ⊗ₖ zeroState, rec2 a β, y₂' a, .idle, tsrc⟩ : TState width)
    with hG2
  have hchain2 := mix_bind_idx (blockKernel_additive M env _ _ _ _ _) [false, true] _ hm₁ G2
    (fun a _ ↦ hm₂ a)
  -- the middle frame
  have hO₂ : env.recAt c₂.records = env.recAt Γ.cur.records + 2 * π₁.rounds := by
    simp only [hc₂, Env.recAt, Cursors.had₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt c₃.records = env.recAt Γ.cur.records + 2 * π₁.rounds + 2 * π₂.rounds := by
    simp only [hc₃, Env.recAt, Cursors.had₃M, Cursors.had₂, Cursors.fused₁, Cursors.advance,
      Env.eval_add, Env.eval_lit]
    omega
  have hO₄ : env.recAt (c₄.readoutBand w).lo = env.recAt Γ.cur.records + 2 * π₁.rounds + 2 * π₂.rounds + 2 * π₃.rounds := by
    simp only [hc₄, Env.recAt, Cursors.readoutBand, Cursors.had₄M, Cursors.had₃M, Cursors.had₂,
      Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₄h : env.recAt (c₄.readoutBand w).hi = env.recAt (c₄.readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hsel : ∀ (π' : Protocol), 0 < π'.rounds → ∀ (c : Cursors), env.recAt (c.selector π').lo = env.recAt c.records + 2 * π'.rounds - 2 ∧
      env.recAt (c.selector π').hi = env.recAt c.records + 2 * π'.rounds := by
    intro π' hπ' c
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  have hc₁r : env.recAt c₁.records = env.recAt Γ.cur.records := by
    simp only [hc₁, Env.recAt, Cursors.fused₁]
  have hpar2 : ∀ a β : Bool,
      parity (rec2 a β) (env.recAt (c₂.selector π₂).lo) (env.recAt (c₂.selector π₂).hi) = β := by
    intro a β
    rw [(hsel π₂ hR₂ c₂).1, (hsel π₂ hR₂ c₂).2]
    exact final_pair_parity _ _ β π₂.rounds hR₂
  set st2m : Bool → Bool → TState width := fun a β ↦
    ⟨encodeDensity E.V (Fusion.frameIf Xq β (Q2 a β)) ⊗ₖ zeroState, rec2 a β, y₂' a, .idle, tsrc⟩
    with hst2m
  have hmidApply : ∀ a β, Kmid.apply
      (⟨encodeDensity E.V (Q2 a β) ⊗ₖ zeroState, rec2 a β, y₂' a, .idle, tsrc⟩ : TState width) =
      [st2m a β] := by
    intro a β
    rw [hKmid, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, State.config_records]
    show [_] = [_]
    rw [show (rec2 a β) = (rec2 a β) from rfl, hpar2 a β]
    rw [show encodeDensity E.V (Q2 a β) ⊗ₖ zeroState = encoded E (Q2 a β) from rfl,
      frame_encoded E hPmV β]
    rfl
  set idx : List (Bool × Bool) := [false, true].flatMap fun a ↦ [false, true].map fun β ↦ (a, β)
    with hidx
  have hchainM : mix ((((B₁.apply ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩).flatMap
      B₂.apply).flatMap Kmid.apply)) = mix (idx.map fun p ↦ st2m p.1 p.2) := by
    rw [mix_flatMap_congr hmidAdd hchain2]
    congr 1
    simp only [hG2, hidx, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append, hmidApply]
  have h3 := fun p : Bool × Bool ↦ hmix₃ (Fusion.frameIf Xq p.2 (Q2 p.1 p.2)) (rec2 p.1 p.2)
    (y₂' p.1) tsrc
  choose y₃' hm₃ using h3
  set rec3 : Bool × Bool → Bool → Nat → Bool := fun p γ ↦
    mergedRecords (rec2 p.1 p.2) (env.recAt c₃.records) γ π₃.rounds with hrec3
  set Q3 : Bool × Bool → Bool → Density lw := fun p γ ↦
    projHalf P3F γ * Fusion.frameIf Xq p.2 (Q2 p.1 p.2) * projHalf P3F γ with hQ3
  set G3 : Bool × Bool → List (TState width) := fun p ↦ [false, true].map fun γ ↦
    (⟨encodeDensity E.V (Q3 p γ) ⊗ₖ zeroState, rec3 p γ, y₃' p, .idle, tsrc⟩ : TState width)
    with hG3
  have hchain3 := mix_bind_idx (blockKernel_additive M env _ _ _ _ _) idx
    (fun p ↦ st2m p.1 p.2) hchainM G3 (fun p _ ↦ hm₃ p)
  have hKapply : K.apply (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      (((((B₁.apply ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩).flatMap
        B₂.apply).flatMap Kmid.apply).flatMap B₃.apply).flatMap RO.apply).flatMap Kf.apply := by
    have f23 : (B₂.andThen Kmid).apply = fun u ↦ (B₂.apply u).flatMap Kmid.apply :=
      funext fun u ↦ Kernel.apply_andThen _ _ u
    have f3R : (B₃.andThen RO).apply = fun u ↦ (B₃.apply u).flatMap RO.apply :=
      funext fun u ↦ Kernel.apply_andThen _ _ u
    rw [hK, Kernel.apply_andThen, Kernel.apply_andThen, Kernel.apply_andThen, hdel,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Kernel.apply_andThen, f23, f3R,
      ← List.flatMap_assoc, ← List.flatMap_assoc]
  have hmixK := mix_flatMap_congr hKfadd (mix_flatMap_congr (Kernel.readout_additive Pz
    (env.recAt (c₄.readoutBand w).lo) w) hchain3)
  rw [← hKapply] at hmixK
  set T16 := ((idx.flatMap G3).flatMap RO.apply).flatMap Kf.apply with hT16
  /- §8. The wiring after the gate: the three ports are dead. -/
  have hsrc_data : ∀ (v : Nat) (hv : v < lw), v < dc → ω'.src ⟨v, hv⟩ = some ⟨v, hv⟩ := by
    intro v hv hvd
    rw [hω', Wiring.killSrcs_src, hPo.data v hv hvd]
    simp only
    rw [if_neg]
    intro hm
    obtain ⟨a, -, hya⟩ := hys _ hm
    simp only at hya
    omega
  have hPo' : PortsOK dc k env (Γ.afterHadM π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ w h.ports h.records) ω' := by
    refine ⟨hPo.lfam, hsrc_data, ?_, ?_⟩
    · show PHolds env dc k ω' (fun _ ↦ False) (h.ports.map PEntry.mask ++ Γ.ports)
      refine pholds_prepend env dc k ω' Γ.ports _ _ (fun e he _ ↦ ?_) ?_
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
        trivial
      · refine pholds_weaken env dc k ω' Γ.ports _ _ (fun i hi ↦ ?_)
          (pholds_frame env dc k ω ω' (fun i ↦ ∃ a ∈ h.ports, i = env.eval a)
            (fun e v he hS ↦ ?_) Γ.ports _ hPo.holds)
        · rcases hi with hF | ⟨a, ha, hh⟩
          · exact hF.elim
          · exact Or.inr ⟨.mask a, List.mem_map.mpr ⟨a, ha, rfl⟩, hh⟩
        · rw [hω', Wiring.killSrcs_src, he]
          simp only
          rw [if_neg]
          intro hm
          apply hS
          obtain ⟨a, ha, hya⟩ := hys _ hm
          exact ⟨a, ha, by omega⟩
    · show LiveBelow dc k ω'
        (env.frame.logical + env.eval (Γ.cur.had₅M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ w).logical)
      have hlog : env.eval (Γ.cur.had₅M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ w).logical =
          env.eval Γ.cur.logical + 1 := by
        simp only [Cursors.had₅M, Cursors.had₄M, Cursors.had₃M, Cursors.had₂, Cursors.fused₁,
          Cursors.advance, Env.eval_add, Env.eval_lit]
      rw [hlog]
      refine LiveBelow.mono (c := b) (fun e he hs ↦ ?_) (by omega)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact hPo.below e he (by simp [(ω.killSrcs_src_some hv).2])
  /- §9. Each of the sixteen target branches. -/
  have hxdead : ω'.src xw = none := by
    have h0 : ω.src xw = none := by
      cases hh : ω.src xw with
      | none => rfl
      | some v =>
          exfalso
          have := hPo.below xw hxdc (by simp [hh])
          exact lt_irrefl _ this
    rw [hω', Wiring.killSrcs_src, h0]
  have hliftH : ω'.Lifts (wireOp lw yq Fusion.hMat) (wireOp lw yq Fusion.hMat) :=
    ω'.lifts_wireOp (hsrc_data yq.val yq.isLt hqd) _
  have hK3_apply : ∀ (ρ : Density lw) (v : TState width),
      v.quantum = encodeDensity E.V ρ ⊗ₖ zeroState →
      RO.apply v =
        [false, true].map fun e ↦ ({ v.config with records := (readoutRecords v.records
          (env.recAt (c₄.readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e * ρ *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) := by
    intro ρ v hv
    rw [hRO', readout_apply, hv]
    simp only [readout_encoded E (hM.logical_hermitian _ Pz hPz) hPzV]
  have hKf_apply : ∀ (v : TState width) (ρ : Density lw), v.quantum = encoded E ρ →
      Kf.apply v = [v.config.with (encoded E (Fusion.frameIf Zq
        (parity v.records (env.recAt (c₃.selector π₃).lo) (env.recAt (c₃.selector π₃).hi))
        (Fusion.frameIf Zq
          (parity v.records (env.recAt (c₂.selector π₂).lo) (env.recAt (c₂.selector π₂).hi))
          (Fusion.frameIf Xq
            (parity v.records (env.recAt (c₄.readoutBand w).lo) (env.recAt (c₄.readoutBand w).hi))
            (Fusion.frameIf Xq
              (parity v.records (env.recAt (c₁.selector π₁).lo) (env.recAt (c₁.selector π₁).hi))
              ρ)))))] := by
    intro v ρ hv
    rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, Config.with_records, State.config_records]
    rw [hv, frame_encoded E hPmV, frame_encoded E hPmV, frame_encoded E hPqV,
      frame_encoded E hPqV]
  set r4f : Bool × Bool → Bool → Bool → Nat → Bool := fun p γ e ↦
    readoutRecords (rec3 p γ) (env.recAt (c₄.readoutBand w).lo) w e with hr4f
  have hpar : ∀ (p : Bool × Bool) (γ e : Bool),
      parity (r4f p γ e) (env.recAt (c₁.selector π₁).lo) (env.recAt (c₁.selector π₁).hi) = p.1 ∧
      parity (r4f p γ e) (env.recAt (c₂.selector π₂).lo) (env.recAt (c₂.selector π₂).hi) = p.2 ∧
      parity (r4f p γ e) (env.recAt (c₃.selector π₃).lo) (env.recAt (c₃.selector π₃).hi) = γ ∧
      parity (r4f p γ e) (env.recAt (c₄.readoutBand w).lo) (env.recAt (c₄.readoutBand w).hi) =
        e := by
    intro p γ e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hsel π₁ hR₁ c₁).1, (hsel π₁ hR₁ c₁).2]
      refine (parity_congr (rec1 p.1) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity tr _ p.1 π₁.rounds hR₁)
      show readoutRecords (mergedRecords (mergedRecords (rec1 p.1) _ p.2 π₂.rounds) _ γ π₃.rounds)
        _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hc₁r] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hc₁r] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; rw [hc₁r] at hj; omega)]
    · rw [(hsel π₂ hR₂ c₂).1, (hsel π₂ hR₂ c₂).2]
      refine (parity_congr (rec2 p.1 p.2) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity _ _ p.2 π₂.rounds hR₂)
      show readoutRecords (mergedRecords (rec2 p.1 p.2) _ γ π₃.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hO₂] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hO₂] at hj; omega)]
    · rw [(hsel π₃ hR₃ c₃).1, (hsel π₃ hR₃ c₃).2]
      refine (parity_congr (rec3 p γ) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity _ _ γ π₃.rounds hR₃)
      show readoutRecords _ _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hO₃] at hj; omega)]
    · rw [hO₄h]
      exact readoutRecords_parity _ _ w e hw0
  have hT16u : ∀ u ∈ T16, u.seam = .idle ∧ u.source = tsrc ∧
      (∀ j, j < env.recAt Γ.cur.records → u.records j = tr j) ∧
      ∃ Rf : Density lw, u.quantum = encoded E Rf ∧
        ω'.view ((1 / 4 : ℂ) • Rf) =
          (1 / 128 : ℂ) • (wireOp lw yq Fusion.hMat * ω'.view Rx * (wireOp lw yq Fusion.hMat)ᴴ) := by
    intro u hu
    rw [hT16] at hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v₃, hv₃, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨p, -, hv₃⟩ := List.mem_flatMap.mp hv₃
    simp only [hG3] at hv₃
    obtain ⟨γ, -, hv₃⟩ := List.mem_map.mp hv₃
    rw [hK3_apply _ v₃ (by rw [← hv₃])] at hv
    obtain ⟨e, -, hv⟩ := List.mem_map.mp hv
    rw [hKf_apply v _ (by rw [← hv]; rfl)] at hu
    rw [List.mem_singleton] at hu
    have hvrec : v.records = r4f p γ e := by rw [← hv, ← hv₃]; rfl
    have hvseam : v.seam = .idle := by rw [← hv, ← hv₃]; rfl
    have hvsrc : v.source = tsrc := by rw [← hv, ← hv₃]; rfl
    subst hu
    obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hpar p γ e
    refine ⟨hvseam, hvsrc, fun j hj ↦ ?_, _, rfl, ?_⟩
    · show v.records j = tr j
      rw [hvrec]
      simp only [hr4f, hrec3, hrec2, hrec1]
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega),
        mergedRecords_below tr (env.recAt c₁.records) p.1 π₁.rounds j (by rw [hc₁r]; exact hj)]
    · rw [hvrec, hp₁, hp₂, hp₃, hp₄]
      simp only [hQ3, hQ2, hP1F, hP3F, hR₀]
      rw [Fusion.had_gate_density hqx (fun _ ↦ xw) rfl p.1 p.2 γ e Rx, smul_smul,
        Wiring.view_smul, ω'.lifts_conj hliftH (ω'.lifts_conjTranspose hliftH),
        Fusion.ecol, ω'.view_dead_col hxdead]
      have hcoef : ((if e then (0 : ℂ) else 1) * star (if e then (0 : ℂ) else 1) +
          (if e then (1 : ℂ) else 0) * star (if e then (1 : ℂ) else 0)) = 1 := by
        cases e <;> simp
      rw [hcoef, one_smul]
      norm_num
  have hT16len : T16.length = 16 := by
    have hKf1 : ∀ v : TState width, (Kf.apply v).length = 1 := by
      intro v
      rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply]
      simp [branch_conj_apply, Kernel.apply_andThen]
    simp [hT16, hKf1, hRO', readout_apply, hG3, hidx]
  /- §10. Pairing: four equal parts of each target branch, one per source branch. -/
  set T' := T16.flatMap fun u ↦ List.replicate 4 (u.config.with ((1 / 4 : ℂ) • u.quantum))
    with hT'
  have hT'len : T'.length = 64 := by
    rw [hT', List.length_flatMap]
    simp only [List.length_replicate, List.map_const', List.sum_replicate, hT16len, smul_eq_mul]
  /- §11. The relation, branch by branch. -/
  have hsplit := mix_split 4 (by norm_num) T16
  simp only [Nat.cast_ofNat] at hsplit
  refine ⟨S, hS, fun u hu ↦ ?_, T', hmixK.trans hsplit.symm,
    forall₂_of_all (by rw [hSlen, hT'len]) fun s' hs' u' hu' ↦ ?_⟩
  · simp only [Kernel.apply, List.mem_map] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    exact hKC _ rfl p hp
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hu'
  have hu'eq := List.eq_of_mem_replicate hu'
  subst hu'eq
  obtain ⟨hseam, hsrcu, hrecs, Rf, hRfq, hview⟩ := hT16u u hu
  refine ⟨⟨ω', (1 / 4 : ℂ) • Rf, hPo', ?_, ?_⟩, hseam, ?_, ?_, ?_⟩
  · show (1 / 4 : ℂ) • u.quantum = encoded E ((1 / 4 : ℂ) • Rf)
    rw [hRfq, encoded_smul]
  · rw [hSq s' hs', hview]
  · show Holds env s'.records u.records (fun _ _ ↦ False)
      (h.records.map Entry.barrier ++ Γ.recs)
    refine holds_barriers env _ _ Γ.recs h.records _
      (fun reg i ↦ ∃ x ∈ h.records, reg = x.reg ∧ i = env.eval x.idx)
      (fun reg i hri ↦ Or.inr (by obtain ⟨x, hx, rfl, rfl⟩ := hri; exact ⟨x, hx, rfl, env, rfl⟩))
      ?_
    exact holds_frame env (env.recAt Γ.cur.records) s.records s'.records tr u.records hrecs
      Γ.recs _ (fun reg i hn ↦ hSr s' hs' reg i (fun x hx hh ↦ hn ⟨x, hx, hh.1, hh.2⟩)) hr.fresh
      (holds_weaken _ _ _ _ _ _ (fun _ _ hh ↦ hh.elim) hr.holds)
  · show Fresh env (env.recAt (Γ.cur.had₅M π₁ π₂ π₃ reserve₁ reserve₂ reserve₃ w).records)
      (h.records.map Entry.barrier ++ Γ.recs)
    exact fresh_barriers env _ Γ.recs _ (fresh_mono env (by
      simp only [Env.recAt, Cursors.had₅M, Cursors.had₄M, Cursors.had₃M, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]; omega) Γ.recs hr.fresh)
  · intro r hrm
    show u.source r = s'.records r
    rw [hsrcu]
    refine (hr.mirror r hrm).trans ?_
    funext i
    exact (hSr s' hs' r i (fun x hx hh ↦ hmir' x hx (by rw [← hh.1]; exact hrm))).symm

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_had
