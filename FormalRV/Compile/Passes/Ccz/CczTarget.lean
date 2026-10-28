import FormalRV.Compile.Passes.Layout.LayoutSound
import FormalRV.Compile.Passes.Layout.LayoutConv
import FormalRV.Compile.Passes.Ccz.CczAlgebra
import FormalRV.Compile.Passes.Ccz.CczKind

/-!
# `fuse-ccz` on the target side (docs §8.12)

The teleported `CCZ` (`cczPlan`) runs as a chain of kernels: the delivery of `|CCZ⟩`, three
surgeries, three readouts and three frames (`teleport_mix`), three guarded fused `CZ` blocks
(`fusedBlock_mix`) and three guarded frames.  Its branches are indexed by the outcomes of the
surgeries, the readouts and the fired fix-ups (`mix_bind_dep`, `nodup_dep`).

* `fusedBlock_mix`: a fused block's eight branches, each `1/8 · G (|e⟩⟨e|_x ⊗ reset ρ) G†`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select (VContext vWord vWords)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

variable (E : Encoding M fam dc lw k) (qcall : CallAlgebra (Fin (2 ^ width)))
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §1. Chains of kernels, by the outcomes -/

/-- One more kernel, whose branches on the state of index `i` have the mixture of `ys i`. -/
theorem mix_bind_dep {K : Kernel (Fin (2 ^ width))} (hK : K.Additive) {L : List (TState width)}
    {ι β : Type} (xs : List ι) (f : ι → TState width) (h : mix L = mix (xs.map f))
    (ys : ι → List β) (g : ι → β → TState width)
    (hG : ∀ i ∈ xs, mix (K.apply (f i)) = mix ((ys i).map (g i))) :
    mix (L.flatMap K.apply) =
      mix ((xs.flatMap fun i ↦ (ys i).map (Prod.mk i)).map fun p ↦ g p.1 p.2) := by
  rw [mix_bind_idx hK xs f h _ hG, List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem flatMap_singleton_eq {α β : Type*} (l : List α) (g : α → List β) (h : α → β)
    (hg : ∀ x ∈ l, g x = [h x]) : l.flatMap g = l.map h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [List.flatMap_cons, hg x (List.mem_cons_self ..),
        ih (fun y hy ↦ hg y (List.mem_cons_of_mem _ hy))]
      rfl

/-- One more kernel with one branch per state. -/
theorem mix_map_step {K : Kernel (Fin (2 ^ width))} (hK : K.Additive) {L : List (TState width)}
    {ι : Type} (xs : List ι) (f : ι → TState width) (h : mix L = mix (xs.map f))
    (g : ι → TState width) (hG : ∀ i ∈ xs, K.apply (f i) = [g i]) :
    mix (L.flatMap K.apply) = mix (xs.map g) := by
  rw [mix_bind_idx hK xs f h (fun i ↦ [g i]) (fun i hi ↦ by rw [hG i hi]),
    flatMap_singleton_eq xs _ g (fun _ _ ↦ rfl)]

theorem nodup_dep {ι β : Type*} {xs : List ι} (hxs : xs.Nodup) {ys : ι → List β}
    (hys : ∀ i, (ys i).Nodup) : (xs.flatMap fun i ↦ (ys i).map (Prod.mk i)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (hys i).map (fun a b h ↦ (Prod.mk.inj h).2), hxs.imp fun {i j} hij ↦ ?_⟩
  intro p hp hq
  simp only [List.mem_map] at hp hq
  obtain ⟨a, -, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hq
  exact hij (Prod.mk.inj hb).1.symm

theorem relabel_apply (u : TState width) : (Kernel.relabel id).apply u = [u] := rfl

theorem branch_apply (env : Env) (band : Band) (K J : Kernel (Fin (2 ^ width))) (u : TState width) :
    (Kernel.branch env band K J).apply u =
      if parity u.records (env.recAt band.lo) (env.recAt band.hi) then K.apply u
      else J.apply u := by
  by_cases h : parity u.records (env.recAt band.lo) (env.recAt band.hi) = true
  · simp only [h, if_true]; simp [Kernel.apply, Kernel.branch, State.config, h]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, if_false]; simp [Kernel.apply, Kernel.branch, State.config, h]

variable (M) in
/-- A guard runs as the branch on its selector. -/
theorem guard_implements (env : Env) (band : Band) (q : Prog) {Kb : Kernel (Fin (2 ^ width))}
    (hib : ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env q) Kb) :
    ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env (.guard [.bits .cRec band 0] q))
      (Kernel.branch env band Kb (Kernel.relabel id)) := by
  intro t ht
  simp only [runBody, selectors_one]
  by_cases hbit : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
  · simp only [hbit]
    rw [hib t ht]
    simp only [Kernel.apply, Kernel.branch, State.config, hbit, if_true]
  · simp only [Bool.not_eq_true] at hbit
    simp only [hbit]
    simp only [Kernel.apply, Kernel.branch, State.config, hbit, Kernel.relabel]; rfl

/-- A program's statements in sequence, split into two runs. -/
theorem seqList_append_sameOk (env : Env) :
    ∀ (L₁ L₂ : List Prog), L₁ ≠ [] → L₂ ≠ [] →
      Conv.SameOk (runBody M qcall env (seqList (L₁ ++ L₂)))
        (runBody M qcall env (.seq (seqList L₁) (seqList L₂)))
  | [], _, h, _ => absurd rfl h
  | [p], q :: L₂, _, _ => Conv.SameOk.refl _
  | [_], [], _, h => absurd rfl h
  | p :: p' :: L₁, L₂, _, h₂ => by
      have ih := seqList_append_sameOk env (p' :: L₁) L₂ (List.cons_ne_nil _ _) h₂
      have e : seqList (p :: p' :: L₁ ++ L₂) = .seq p (seqList (p' :: L₁ ++ L₂)) := by
        cases L₁ <;> cases L₂ <;> first | exact absurd rfl h₂ | rfl
      rw [e]
      refine (Conv.SameOk.follow (Conv.SameOk.refl (runBody M qcall env p)) ih).trans ?_
      exact (Conv.follow_assoc _ _ _).symm

theorem implementsOn_of_sameOk {f g : Step (Fin (2 ^ width))} {K : Kernel (Fin (2 ^ width))}
    {P : Config → Prop} (h : Conv.SameOk f g) (hg : ImplementsOn P g K) : ImplementsOn P f K :=
  fun s hs ↦ (h s _).mpr (hg s hs)

/-! ## §2. A fused block's branches -/

/-- The records a fused block writes: its surgeries' and its readout's. -/
def fbRecs (env : Env) (π : Protocol) (cur : Cursors) (reserve₁ reserve₂ : IdxExpr) (w : Nat)
    (tr : Nat → Bool) (a β e : Bool) : Nat → Bool :=
  readoutRecords (mergedRecords (mergedRecords tr (env.recAt cur.fused₁.records) a π.rounds)
    (env.recAt (cur.fused₂ π reserve₁).records) β π.rounds)
    (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w e

theorem fbRecs_below (env : Env) (π : Protocol) (cur : Cursors) (reserve₁ reserve₂ : IdxExpr)
    (w : Nat) (tr : Nat → Bool) (a β e : Bool) (j : Nat) (hj : j < env.recAt cur.records) :
    fbRecs env π cur reserve₁ reserve₂ w tr a β e j = tr j := by
  have hO₂ : env.recAt (cur.fused₂ π reserve₁).records = env.recAt cur.records + 2 * π.rounds := by
    simp only [Env.recAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo =
      env.recAt cur.records + 4 * π.rounds := by
    simp only [Env.recAt, Cursors.readoutBand, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  simp only [fbRecs]
  rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
    mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega),
    mergedRecords_below tr (env.recAt cur.fused₁.records) a π.rounds j hj]

/-- A fused block's outcomes `a β e`, in the order its kernel lists them. -/
def fb3 : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a ↦ [false, true].flatMap fun β ↦ [false, true].map fun e ↦ (a, β, e)

theorem fb3_nodup : fb3.Nodup := by decide

set_option maxHeartbeats 8000000 in
/-- **A fused block's branches**: on an encoded branch, its kernel has the mixture of eight
branches, one per outcome triple `a β e`, each the encoding of
`1/8 · G (|e⟩⟨e|_x ⊗ reset_x ρ) G†`, `G = Π₊(Z_c) + Π₋(Z_c) P_t` and `x` the block's ancilla. -/
theorem fusedBlock_mix (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (cur : Cursors) (blk : Nat) {c : LFactor} {ts : LTarget} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (hts : ∀ f ∈ ts, f.lfam = fam)
    (hfree : opsFree (.data c :: ts.map .data) = true)
    {yc : Fin lw} (hvc : vWord dc lw k vctx (.data c) = some (c.lkind, yc.val)) (hcd : yc.val < dc)
    {tws : List Word} (hvts : vWords dc lw k vctx (ts.map .data) = some tws)
    (htws : Fusion.DataWords dc lw tws) (hyct : ∀ v ∈ tws, v.2 ≠ yc.val) (hkc : c.lkind = .z)
    (hBsq : product lw tws * product lw tws = 1) (hBh : (product lw tws)ᴴ = product lw tws)
    (hwidth₁ : env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor cur.logical .z])).length * nchecks))
    (hwidth₂ : env.eval width₂ = π.rounds *
      ((parentBlocks (env.target (ancillaFactor cur.logical .x :: ts))).length * nchecks))
    (hw0 : 0 < w)
    (hq : QOK M qcallOK env (fusedBlock π c ts cur blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ (K : Kernel (Fin (2 ^ width)))
      (hxb : ancWire dc k (env.frame.logical + env.eval cur.logical) 0 < lw),
      K.Additive ∧
      ImplementsOn (fun cf ↦ cf.seam = .idle)
        (runBody M qcall env (fusedBlock π c ts cur blk width₁ reserve₁ width₂ reserve₂ w)) K ∧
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
              fbRecs env π cur reserve₁ reserve₂ w tr o.1 o.2.1 o.2.2, Y o.1 o.2.1, .idle,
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
  have hgts' : (ts.map env.ground).mapM (groundWord dc lw k) = some tws := hgts
  have hgz : groundWord dc lw k (env.ground (ancillaFactor cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam cur.logical .z hb
  have hgx : groundWord dc lw k (env.ground (ancillaFactor cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam cur.logical .x hb
  have hfam : ∀ (l : LTarget), (∀ f ∈ l, f.lfam = fam ∨ f.lfam = "LogicalAncilla") →
      ∀ f ∈ env.target l, f.1 = fam ∨ f.1 = "LogicalAncilla" := by
    intro l hl f hf
    simp only [Env.target, List.mem_map] at hf
    obtain ⟨f', hf', rfl⟩ := hf
    exact hl f' hf'
  obtain ⟨hPV₁, hfix₁⟩ := E.logical _ [(c.lkind, yc.val), (.z, xw.val)] P₁
    (hfam _ (by simp [ancillaFactor, hc])) (by simp [groundWords, Env.target, hgc, hgz]) hP₁
  obtain ⟨hPV₂, hfix₂⟩ := E.logical _ ((.x, xw.val) :: tws) P₂
    (hfam _ (fun f hf ↦ by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inr rfl
      · exact Or.inl (hts f hf)))
    (by simp [groundWords, Env.target, hgx, hgts']) hP₂
  obtain ⟨hPzV, -⟩ := E.logical _ [(.z, xw.val)] Pz
    (hfam _ (by simp [ancillaFactor])) (by simp [groundWords, Env.target, hgz]) hPz
  obtain ⟨hPcV, -⟩ := E.logical _ [(c.lkind, yc.val)] Pc
    (hfam _ (by simp [hc])) (by simp [groundWords, Env.target, hgc]) hPc
  obtain ⟨hPtV, -⟩ := E.logical _ tws Pt (hfam _ (fun f hf ↦ Or.inl (hts f hf))) hgts hPt
  have hZx : product lw [(.z, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix :=
    Fusion.product_port .z xw
  have hXx : product lw [(.x, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix :=
    Fusion.product_port .x xw
  rw [Fusion.product_pair, hA_prod, hZx] at hPV₁
  rw [Fusion.product_cons, hXx, hoffB xw hxdc] at hPV₂
  rw [hZx] at hPzV
  rw [hA_prod] at hPcV
  /- The kernel: the ancilla, two surgeries, the readout, three frames. -/
  have hwid : env.eval ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi -
      env.eval ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR env [c, ancillaFactor cur.logical .z]
    cur.fused₁ blk width₁ hwidth₁ hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix E qcall hM hchecks hR env (ancillaFactor cur.logical .x :: ts)
    (cur.fused₂ π reserve₁) (blk + 1) width₂ hwidth₂ hP₂ hPV₂ hfix₂
  have hRO := readout_implements qcall env (ancillaFactor cur.logical .z)
    ((cur.fused₃ π reserve₁ reserve₂).readoutBand w) hPz (by rw [hwid]; exact hw0)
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
      (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w)
      (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  set Kf := ((Kernel.branch env ((cur.fused₂ π reserve₁).selector π) (Kernel.conjBy Pc)
      (Kernel.relabel id)).andThen
    (Kernel.branch env (cur.fused₁.selector π) (Kernel.conjBy Pt) (Kernel.relabel id))).andThen
    (Kernel.branch env ((cur.fused₃ π reserve₁ reserve₂).readoutBand w) (Kernel.conjBy Pt)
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
        (.stmt (.condFrame [.bits .cRec ((cur.fused₂ π reserve₁).selector π) 0] [c]))
        (.stmt (.condFrame [.bits .cRec (cur.fused₁.selector π) 0] ts)))
        (.stmt (.condFrame [.bits .cRec ((cur.fused₃ π reserve₁ reserve₂).readoutBand w) 0]
          ts)))) Kf :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (condFrame_implements M qcall env _ [c] hPc) (condFrame_implements M qcall env _ ts hPt)
      (branch_conj_carries env _ Pc)) (condFrame_implements M qcall env _ ts hPt)
      (carries_andThen (branch_conj_carries env _ Pc) (branch_conj_carries env _ Pt))
  set K := (((Kernel.deliver ch).andThen
    ((blockKernel M env [c, ancillaFactor cur.logical .z]
      (cur.fused₁.merged π [c, ancillaFactor cur.logical .z] blk) P₁ π.rounds
      (cur.fused₁.syndrome width₁)).andThen
    (blockKernel M env (ancillaFactor cur.logical .x :: ts)
      ((cur.fused₂ π reserve₁).merged π (ancillaFactor cur.logical .x :: ts) (blk + 1)) P₂
      π.rounds ((cur.fused₂ π reserve₁).syndrome width₂)))).andThen
    (Kernel.readout Pz (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w)).andThen
    Kf with hK
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (blockKernel_additive M env _ _ _ _ _)))
    (Kernel.readout_additive _ _ _)) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (fusedBlock π c ts cur blk width₁ reserve₁ width₂ reserve₂ w)) K :=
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
    (mergedRecords tr (env.recAt cur.fused₁.records) a π.rounds) y₁' tsrc
  choose y₂' hm₂ using h2
  set st : Bool → Bool → TState width := fun a β ↦
    (⟨encodeDensity E.V (projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β *
        (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
          projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
        projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β) ⊗ₖ zeroState,
      mergedRecords (mergedRecords tr (env.recAt cur.fused₁.records) a π.rounds)
        (env.recAt (cur.fused₂ π reserve₁).records) β π.rounds, y₂' a, .idle, tsrc⟩ :
      TState width) with hst
  set G2 : Bool → List (TState width) := fun a ↦ [false, true].map (st a) with hG2
  have hchain := mix_bind_idx (blockKernel_additive M env _ _ _ _ _) [false, true] _ hm₁ G2
    (fun a _ ↦ hm₂ a)
  have hKapply : K.apply (⟨encoded E Rx, tr, ty, .idle, tsrc⟩ : TState width) =
      (((List.flatMap (blockKernel M env (ancillaFactor cur.logical .x :: ts)
          ((cur.fused₂ π reserve₁).merged π (ancillaFactor cur.logical .x :: ts) (blk + 1)) P₂
          π.rounds ((cur.fused₂ π reserve₁).syndrome width₂)).apply
        ((blockKernel M env [c, ancillaFactor cur.logical .z]
          (cur.fused₁.merged π [c, ancillaFactor cur.logical .z] blk) P₁ π.rounds
          (cur.fused₁.syndrome width₁)).apply
            ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩)).flatMap
        (Kernel.readout Pz (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
          w).apply)).flatMap Kf.apply := by
    rw [hK, Kernel.apply_andThen, Kernel.apply_andThen, Kernel.apply_andThen, hdel,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Kernel.apply_andThen]
  have hmixK := mix_flatMap_congr hKfadd (mix_flatMap_congr (Kernel.readout_additive Pz
    (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w) hchain)
  rw [← hKapply] at hmixK
  /- Each branch. -/
  have hK3_apply : ∀ (ρ : Density lw) (v : TState width),
      v.quantum = encodeDensity E.V ρ ⊗ₖ zeroState →
      (Kernel.readout Pz (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
        w).apply v =
        [false, true].map fun e ↦ ({ v.config with records := (readoutRecords v.records
          (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e * ρ *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) := by
    intro ρ v hv
    rw [readout_apply, hv]
    simp only [readout_encoded E (hM.logical_hermitian _ Pz hPz) hPzV]
  have hKf_apply : ∀ (v : TState width) (ρ : Density lw), v.quantum = encoded E ρ →
      Kf.apply v = [v.config.with (encoded E (Fusion.frameIf B
        (parity v.records (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi))
        (Fusion.frameIf B (parity v.records (env.recAt (cur.fused₁.selector π).lo)
            (env.recAt (cur.fused₁.selector π).hi))
          (Fusion.frameIf A (parity v.records (env.recAt ((cur.fused₂ π reserve₁).selector π).lo)
              (env.recAt ((cur.fused₂ π reserve₁).selector π).hi)) ρ))))] := by
    intro v ρ hv
    rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, Config.with_records, State.config_records]
    rw [hv, frame_encoded E hPcV, frame_encoded E hPtV, frame_encoded E hPtV]
  have hO₂ : env.recAt (cur.fused₂ π reserve₁).records =
      env.recAt cur.records + 2 * π.rounds := by
    simp only [Env.recAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo =
      env.recAt cur.records + 4 * π.rounds := by
    simp only [Env.recAt, Cursors.readoutBand, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₃h : env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi =
      env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hB₁ : env.recAt (cur.fused₁.selector π).lo = env.recAt cur.records + 2 * π.rounds - 2 ∧
      env.recAt (cur.fused₁.selector π).hi = env.recAt cur.records + 2 * π.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Cursors.fused₁, Env.eval_sub,
        Env.eval_add, Env.eval_lit] <;> omega
  have hB₂ : env.recAt ((cur.fused₂ π reserve₁).selector π).lo =
        env.recAt (cur.fused₂ π reserve₁).records + 2 * π.rounds - 2 ∧
      env.recAt ((cur.fused₂ π reserve₁).selector π).hi =
        env.recAt (cur.fused₂ π reserve₁).records + 2 * π.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  have hpar : ∀ a β e : Bool,
      parity (fbRecs env π cur reserve₁ reserve₂ w tr a β e) (env.recAt (cur.fused₁.selector π).lo)
          (env.recAt (cur.fused₁.selector π).hi) = a ∧
      parity (fbRecs env π cur reserve₁ reserve₂ w tr a β e)
          (env.recAt ((cur.fused₂ π reserve₁).selector π).lo)
          (env.recAt ((cur.fused₂ π reserve₁).selector π).hi) = β ∧
      parity (fbRecs env π cur reserve₁ reserve₂ w tr a β e)
          (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi) = e := by
    intro a β e
    refine ⟨?_, ?_, ?_⟩
    · rw [hB₁.1, hB₁.2]
      refine (parity_congr (mergedRecords tr (env.recAt cur.records) a π.rounds)
        (fbRecs env π cur reserve₁ reserve₂ w tr a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity tr _ a π.rounds hR)
      show readoutRecords (mergedRecords (mergedRecords tr _ a π.rounds) _ β π.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega)]
      rfl
    · rw [hB₂.1, hB₂.2]
      refine (parity_congr (mergedRecords (mergedRecords tr (env.recAt cur.fused₁.records) a
        π.rounds) (env.recAt (cur.fused₂ π reserve₁).records) β π.rounds)
        (fbRecs env π cur reserve₁ reserve₂ w tr a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity _ _ β π.rounds hR)
      show readoutRecords _ _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hO₂] at hj; omega)]
    · rw [hO₃h]
      exact readoutRecords_parity _ _ w e hw0
  have hone : ∀ a β e : Bool, ∀ v : TState width,
      v = ({ (st a β).config with records := (readoutRecords (st a β).records
          (env.recAt ((cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w e) } : Config).with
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
          fbRecs env π cur reserve₁ reserve₂ w tr a β e, y₂' a, .idle, tsrc⟩ : TState width)] := by
    intro a β e v hv
    have hvrec : v.records = fbRecs env π cur reserve₁ reserve₂ w tr a β e := by rw [hv]; rfl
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

theorem mem_dep {ι β : Type*} {xs : List ι} {ys : ι → List β} {p : ι × β}
    (h : p ∈ xs.flatMap fun i ↦ (ys i).map (Prod.mk i)) : p.1 ∈ xs ∧ p.2 ∈ ys p.1 := by
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, hi, b, hb, rfl⟩ := h
  exact ⟨hi, hb⟩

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
    · simp only [Bool.false_eq_true, if_false, relabel_apply, List.map_cons, List.map_nil, hf',
        hβi]
    · simp only [if_true, hf', hβi]
      rw [(hf i hi).eta E]
      erw [hY]
  · obtain ⟨hp1, -⟩ := mem_dep hp
    cases hβp : β p.1
    · simp only [hf', hβp, Bool.false_eq_true, if_false]
      exact hf p.1 hp1
    · simp only [hf', hβp, if_true]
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
  · simp only [Bool.false_eq_true, if_false, relabel_apply, Bool.false_and]
    rw [(hf i hi).eta E]
    simp [Fusion.frameIf]
  · simp only [if_true, Bool.true_and]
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

/-- A weighted conjugation. -/
noncomputable def act (c : ℂ) (O X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := c • (O * X * Oᴴ)

theorem act_act (c c' : ℂ) (O O' X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    act c O (act c' O' X) = act (c * c') (O * O') X := by
  simp only [act, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem frameIf_act (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (β : Bool)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Fusion.frameIf P β X = act 1 (if β then P else 1) X := by
  rw [frameIf_eq, act, one_smul]

theorem act_sign (s : ℂ) (hs : s * star s = 1) (c : ℂ)
    (O X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : act c (s • O) X = act c O X := by
  simp only [act, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [mul_comm (star s) s, hs, mul_one]

/-- The weight of a teleported `CCZ`'s branch: `2⁻⁶`, and `1/8` per fired fix-up. -/
noncomputable def cczWt (ma mb mc : Bool) : ℂ :=
  1 / 64 * (if ma then 1 / 8 else 1) * (if mb then 1 / 8 else 1) * (if mc then 1 / 8 else 1)

/-- **The fix-ups undo the shift**, on weighted conjugations: the teleportation's
`1/64 · S X S†`, then the fired `CZ`s at `1/8` each and the guarded frames, is
`w · CCZ X CCZ†`. -/
theorem act_chain {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : Fusion.Tri A B C)
    (ma mb mc : Bool) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    act 1 (if mb && mc then A else 1) (act 1 (if ma && mc then B else 1)
      (act 1 (if ma && mb then C else 1)
        (act (if mc then (1 / 8 : ℂ) else 1) (if mc then Fusion.eigP A + Fusion.eigM A * B else 1)
          (act (if mb then (1 / 8 : ℂ) else 1)
            (if mb then Fusion.eigP A + Fusion.eigM A * C else 1)
            (act (if ma then (1 / 8 : ℂ) else 1)
              (if ma then Fusion.eigP B + Fusion.eigM B * C else 1)
              (act (1 / 64) (Fusion.diag3 A B C (fun p q r ↦
                FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc))) X)))))) =
      act (cczWt ma mb mc) (Fusion.ccz3 A B C) X := by
  simp only [act_act]
  rw [Fusion.fixups_shift h ma mb mc,
    act_sign _ (by cases ma <;> cases mb <;> cases mc <;> simp)]
  congr 1
  cases ma <;> cases mb <;> cases mc <;> simp [cczWt] <;> norm_num

end views

section views2

variable {lw : Nat}

theorem lifts_eproj {ω : Wiring lw lw} {P : Density lw} (h : ω.Lifts P P) (b : Bool) :
    ω.Lifts (Fusion.eproj P b) (Fusion.eproj P b) := by
  unfold Fusion.eproj
  split
  · exact Fusion.lifts_eigM h
  · exact Fusion.lifts_eigP h

theorem lifts_diag3 {ω : Wiring lw lw} {A B C : Density lw} (hA : ω.Lifts A A)
    (hB : ω.Lifts B B) (hC : ω.Lifts C C) (f : Bool → Bool → Bool → ℂ) :
    ω.Lifts (Fusion.diag3 A B C f) (Fusion.diag3 A B C f) := by
  unfold Fusion.diag3 Fusion.E3
  refine ω.lifts_sum _ fun p _ ↦ ω.lifts_sum _ fun q _ ↦ ω.lifts_sum _ fun r _ ↦ ?_
  exact ω.lifts_smul _ (ω.lifts_mul (ω.lifts_mul (lifts_eproj hA p) (lifts_eproj hB q))
    (lifts_eproj hC r))

theorem lifts_cz {ω : Wiring lw lw} {A B : Density lw} (hA : ω.Lifts A A) (hB : ω.Lifts B B) :
    ω.Lifts (Fusion.eigP A + Fusion.eigM A * B) (Fusion.eigP A + Fusion.eigM A * B) :=
  ω.lifts_add (Fusion.lifts_eigP hA) (ω.lifts_mul (Fusion.lifts_eigM hA) hB)

theorem lifts_ite {ω : Wiring lw lw} {O : Density lw} (hl : ω.Lifts O O) (β : Bool) :
    ω.Lifts (if β then O else 1) (if β then O else 1) := by
  cases β
  · exact ω.lifts_one
  · exact hl

theorem view_act {ω : Wiring lw lw} {O : Density lw} (hl : ω.Lifts O O) (c : ℂ) (X : Density lw) :
    ω.view (act c O X) = act c O (ω.view X) := by
  rw [act, Wiring.view_smul, ω.lifts_conj hl (ω.lifts_conjTranspose hl), act]

theorem view_frameIf {ω : Wiring lw lw} {P : Density lw} (hl : ω.Lifts P P) (β : Bool)
    (σ : Density lw) : ω.view (Fusion.frameIf P β σ) = act 1 (if β then P else 1) (ω.view σ) := by
  rw [frameIf_act, view_act (lifts_ite hl β)]

/-- A fired fix-up: its `CZ` at weight `1/8`, its ancilla traced out. -/
theorem view_fix {ω : Wiring lw lw} {G : Density lw} (hl : ω.Lifts G G) {x : Fin lw}
    (hx : ω.src x = none) (β e : Bool) (σ : Density lw) :
    ω.view (if β then (1 / 8 : ℂ) • (G * (wireOp lw x (Fusion.ecol e) * reset0 lw x σ *
        (wireOp lw x (Fusion.ecol e))ᴴ) * Gᴴ) else σ) =
      act (if β then (1 / 8 : ℂ) else 1) (if β then G else 1) (ω.view σ) := by
  cases β
  · simp [act]
  · simp only [if_true, Wiring.view_smul, act]
    rw [ω.lifts_conj hl (ω.lifts_conjTranspose hl), Fusion.ecol, ω.view_dead_col hx]
    have hcoef : ((if e then (0 : ℂ) else 1) * star (if e then (0 : ℂ) else 1) +
        (if e then (1 : ℂ) else 0) * star (if e then (1 : ℂ) else 0)) = 1 := by
      cases e <;> simp
    rw [hcoef, one_smul]

/-- A read-out ancilla, traced out. -/
theorem view_xD {ω : Wiring lw lw} {x : Fin lw} (hx : ω.src x = none) (s : Bool)
    (Y : Density lw) : ω.view (Fusion.xD x s * reset0 lw x Y * (Fusion.xD x s)ᴴ) =
      (2 : ℂ) • ω.view Y := by
  rw [ω.view_dead_col hx]
  congr 1
  cases s <;> norm_num

/-- The three read-out ancillas of the `CCZ` state, traced out. -/
theorem view_dead3 {ω : Wiring lw lw} {x y z : Fin lw} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hdx : ω.src x = none) (hdy : ω.src y = none) (hdz : ω.src z = none)
    (sx sy sz : Bool) (R : Density lw) :
    ω.view ((Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz)) *
        reset0 lw x (reset0 lw y (reset0 lw z R)) *
        (Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz))ᴴ) = (8 : ℂ) • ω.view R := by
  have hyx : OffWire lw x (Fusion.xD y sy * Fusion.xD z sz) :=
    OffWire.mul (WireView.offWire_wireOp hxy.symm _) (WireView.offWire_wireOp hxz.symm _)
  have hzy : OffWire lw y (Fusion.xD z sz) := WireView.offWire_wireOp hyz.symm _
  have e1 : (Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz)) *
      reset0 lw x (reset0 lw y (reset0 lw z R)) *
      (Fusion.xD x sx * (Fusion.xD y sy * Fusion.xD z sz))ᴴ =
      Fusion.xD x sx * reset0 lw x ((Fusion.xD y sy * Fusion.xD z sz) *
        reset0 lw y (reset0 lw z R) * (Fusion.xD y sy * Fusion.xD z sz)ᴴ) * (Fusion.xD x sx)ᴴ := by
    rw [WireView.reset0_conj hyx hyx.conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e2 : (Fusion.xD y sy * Fusion.xD z sz) * reset0 lw y (reset0 lw z R) *
      (Fusion.xD y sy * Fusion.xD z sz)ᴴ =
      Fusion.xD y sy * reset0 lw y (Fusion.xD z sz * reset0 lw z R * (Fusion.xD z sz)ᴴ) *
        (Fusion.xD y sy)ᴴ := by
    rw [WireView.reset0_conj hzy hzy.conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, view_xD hdx, e2, view_xD hdy, view_xD hdz, smul_smul, smul_smul]
  norm_num

theorem zzR_herm {d w : Fin lw} (hdw : d ≠ w) (m : Bool) :
    (Fusion.zzR d w m)ᴴ = Fusion.zzR d w m :=
  Fusion.projHalf_conjTranspose (by
    rw [Matrix.conjTranspose_mul, Fusion.wireOp_pauliZ_herm, Fusion.wireOp_pauliZ_herm]
    exact WireView.wireOp_comm hdw.symm _ _) m

theorem xR_herm (x : Fin lw) (s : Bool) : (Fusion.xR x s)ᴴ = Fusion.xR x s :=
  Fusion.projHalf_conjTranspose (Fusion.wireOp_pauliX_herm x) s

theorem sqrt8_norm : ((Real.sqrt 8 : ℂ))⁻¹ * star ((Real.sqrt 8 : ℂ))⁻¹ = 1 / 8 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem kap_norm (s m : Bool) : Fusion.kap s m * star (Fusion.kap s m) = 1 / 4 := by
  cases s <;> cases m <;> simp [Fusion.kap] <;> norm_num

/-- **The teleportation's branches, viewed**: `1/64 · S (view R) S†`, `S` the `CCZ` shifted by the
surgeries' outcomes. -/
theorem view_tele {ω : Wiring lw lw} {ya yb yc xa xb xc : Fin lw}
    (hab : ya ≠ yb) (hac : ya ≠ yc) (hbc : yb ≠ yc)
    (hax : ya ≠ xa) (hay : ya ≠ xb) (haz : ya ≠ xc) (hbx : yb ≠ xa) (hby : yb ≠ xb)
    (hbz : yb ≠ xc) (hcx : yc ≠ xa) (hcy : yc ≠ xb) (hcz : yc ≠ xc) (hxy : xa ≠ xb)
    (hxz : xa ≠ xc) (hyz : xb ≠ xc) {W : Fin 3 → Fin lw} (hW : Function.Injective W)
    (hW0 : W 0 = xa) (hW1 : W 1 = xb) (hW2 : W 2 = xc)
    (hdx : ω.src xa = none) (hdy : ω.src xb = none) (hdz : ω.src xc = none)
    (hla : ω.Lifts (Fusion.zW ya) (Fusion.zW ya)) (hlb : ω.Lifts (Fusion.zW yb) (Fusion.zW yb))
    (hlc : ω.Lifts (Fusion.zW yc) (Fusion.zW yc)) (ma mb mc sx sy sz : Bool) (Rx : Density lw) :
    ω.view (Fusion.frameIf (Fusion.zW yc) sz (Fusion.frameIf (Fusion.zW yb) sy
      (Fusion.frameIf (Fusion.zW ya) sx
        (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc *
          (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma *
            prepW lw W (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p))
              Rx * Fusion.zzR ya xa ma) *
            Fusion.zzR yb xb mb) * Fusion.zzR yc xc mc) * Fusion.xR xa sx) * Fusion.xR xb sy) *
          Fusion.xR xc sz)))) =
      act (1 / 64) (Fusion.diag3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.zW yc)
        (fun p q r ↦ FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc)))
        (ω.view Rx) := by
  set Sh := Fusion.diag3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.zW yc)
    (fun p q r ↦ FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc))
    with hSh
  set I := WireView.insertOp lw W
    (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p)) with hI
  set σ := WireView.resets lw (List.ofFn W) Rx with hσ
  set X3 := Fusion.xD xa sx * (Fusion.xD xb sy * Fusion.xD xc sz) with hX3
  set κ : ℂ := ((Real.sqrt 8 : ℂ))⁻¹ *
    (Fusion.kap sx ma * Fusion.kap sy mb * Fusion.kap sz mc) with hκ
  have hT := Fusion.ccz_teleport ya yb yc xa xb xc hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz
    hxy hxz hyz hW hW0 hW1 hW2 ma mb mc sx sy sz
  have hinner : Fusion.frameIf (Fusion.zW yc) sz (Fusion.frameIf (Fusion.zW yb) sy
      (Fusion.frameIf (Fusion.zW ya) sx
        (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc *
          (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma *
            prepW lw W (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p))
              Rx * Fusion.zzR ya xa ma) *
            Fusion.zzR yb xb mb) * Fusion.zzR yc xc mc) * Fusion.xR xa sx) * Fusion.xR xb sy) *
          Fusion.xR xc sz))) =
      ((Fusion.zIf yc sz * (Fusion.zIf yb sy * Fusion.zIf ya sx)) * (Fusion.xR xc sz *
        (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc * (Fusion.zzR yb xb mb *
          (Fusion.zzR ya xa ma * I))))))) * σ *
      ((Fusion.zIf yc sz * (Fusion.zIf yb sy * Fusion.zIf ya sx)) * (Fusion.xR xc sz *
        (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc * (Fusion.zzR yb xb mb *
          (Fusion.zzR ya xa ma * I)))))))ᴴ := by
    rw [frameIf_eq, frameIf_eq, frameIf_eq, prepW]
    simp only [Matrix.conjTranspose_mul, zzR_herm hax, zzR_herm hby, zzR_herm hcz, xR_herm,
      Matrix.mul_assoc]
    rfl
  rw [hinner, hT]
  have hlS : ω.Lifts Sh Sh := lifts_diag3 hla hlb hlc _
  have hσ' : σ = reset0 lw xa (reset0 lw xb (reset0 lw xc Rx)) := by
    rw [hσ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [WireView.resets, List.foldr_cons, List.foldr_nil]
    rw [← hW0, ← hW1, ← hW2]
    rfl
  have hsplit : (κ • (Sh * X3)) * σ * (κ • (Sh * X3))ᴴ =
      (κ * star κ) • (Sh * (X3 * σ * X3ᴴ) * Shᴴ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [mul_comm (star κ) κ]
  rw [hsplit, Wiring.view_smul, ω.lifts_conj hlS (ω.lifts_conjTranspose hlS), hσ',
    view_dead3 hxy hxz hyz hdx hdy hdz, act]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  have hk : κ * star κ = 1 / 8 * (1 / 4 * (1 / 4 * (1 / 4))) := by
    rw [hκ, StarMul.star_mul, StarMul.star_mul, StarMul.star_mul]
    have h1 := sqrt8_norm
    have h2 := kap_norm sx ma
    have h3 := kap_norm sy mb
    have h4 := kap_norm sz mc
    calc _ = (((Real.sqrt 8 : ℂ))⁻¹ * star ((Real.sqrt 8 : ℂ))⁻¹) *
          ((Fusion.kap sx ma * star (Fusion.kap sx ma)) *
            ((Fusion.kap sy mb * star (Fusion.kap sy mb)) *
              (Fusion.kap sz mc * star (Fusion.kap sz mc)))) := by ring
      _ = _ := by rw [h1, h2, h3, h4]
  rw [hk]
  norm_num

theorem hc_act (w : Fin lw) (c : ℂ) (O X : Density lw) :
    Fusion.hc w (act c O X) = act c (Fusion.hc w O) (Fusion.hc w X) := by
  simp only [act, Fusion.hc_smul, Fusion.hc_mul, Fusion.hc_conjTranspose]

/-- **The teleportation's branches, viewed, for a third factor `Z` or `X`** (`fuse-toffoli`
couples the target through `X_t`): `1/64 · S (view R) S†`, `S` diagonal in `Z_a`, `Z_b` and the
third factor's word.  For `X` it is the `Z` case conjugated by `H` on the third data wire. -/
theorem view_tele_kW {κ : FormalRV.PPM.Prog.PKind} (hκ : κ = .z ∨ κ = .x) {ω : Wiring lw lw}
    {ya yb yc xa xb xc : Fin lw}
    (hab : ya ≠ yb) (hac : ya ≠ yc) (hbc : yb ≠ yc)
    (hax : ya ≠ xa) (hay : ya ≠ xb) (haz : ya ≠ xc) (hbx : yb ≠ xa) (hby : yb ≠ xb)
    (hbz : yb ≠ xc) (hcx : yc ≠ xa) (hcy : yc ≠ xb) (hcz : yc ≠ xc) (hxy : xa ≠ xb)
    (hxz : xa ≠ xc) (hyz : xb ≠ xc) {W : Fin 3 → Fin lw} (hW : Function.Injective W)
    (hW0 : W 0 = xa) (hW1 : W 1 = xb) (hW2 : W 2 = xc)
    (hdx : ω.src xa = none) (hdy : ω.src xb = none) (hdz : ω.src xc = none)
    (hsa : ω.src ya = some ya) (hsb : ω.src yb = some yb) (hsc : ω.src yc = some yc)
    (ma mb mc sx sy sz : Bool) (Rx : Density lw) :
    ω.view (Fusion.frameIf (Fusion.kW κ yc) sz (Fusion.frameIf (Fusion.zW yb) sy
      (Fusion.frameIf (Fusion.zW ya) sx
        (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx *
          (projHalf (Fusion.kW κ yc * Fusion.zW xc) mc *
          (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma *
            prepW lw W (fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p))
              Rx * Fusion.zzR ya xa ma) *
            Fusion.zzR yb xb mb) * projHalf (Fusion.kW κ yc * Fusion.zW xc) mc) *
            Fusion.xR xa sx) * Fusion.xR xb sy) * Fusion.xR xc sz)))) =
      act (1 / 64) (Fusion.diag3 (Fusion.zW ya) (Fusion.zW yb) (Fusion.kW κ yc)
        (fun p q r ↦ FormalRV.Framework.EightTToCCZ.cczPhase (xor p ma) (xor q mb) (xor r mc)))
        (ω.view Rx) := by
  have hla : ω.Lifts (Fusion.zW ya) (Fusion.zW ya) := ω.lifts_wireOp hsa _
  have hlb : ω.Lifts (Fusion.zW yb) (Fusion.zW yb) := ω.lifts_wireOp hsb _
  have hlc : ω.Lifts (Fusion.zW yc) (Fusion.zW yc) := ω.lifts_wireOp hsc _
  have hZ := fun Y ↦ view_tele hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz hW
    hW0 hW1 hW2 hdx hdy hdz hla hlb hlc ma mb mc sx sy sz Y
  rcases hκ with rfl | rfl
  · rw [Fusion.kW_z]; exact hZ Rx
  · set ψ : WireView.Bits 3 → ℂ :=
      fun p ↦ FormalRV.Compile.PreparationExecution.ket .cczState (bits.symm p) with hψ
    have hWc : ∀ t, W t ≠ yc := by
      intro t
      fin_cases t
      · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, hW0]; exact Ne.symm hcx
      · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, hW1]; exact Ne.symm hcy
      · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, hW2]; exact Ne.symm hcz
    have e1 : Fusion.hc yc (Fusion.zW yb) = Fusion.zW yb :=
      Fusion.hc_off yc (WireView.offWire_wireOp hbc _)
    have e2 : Fusion.hc yc (Fusion.zW ya) = Fusion.zW ya :=
      Fusion.hc_off yc (WireView.offWire_wireOp hac _)
    have e3 : ∀ s, Fusion.hc yc (Fusion.xR xa s) = Fusion.xR xa s :=
      fun s ↦ Fusion.hc_off yc (Fusion.offWire_xR (Ne.symm hcx) s)
    have e4 : ∀ s, Fusion.hc yc (Fusion.xR xb s) = Fusion.xR xb s :=
      fun s ↦ Fusion.hc_off yc (Fusion.offWire_xR (Ne.symm hcy) s)
    have e5 : ∀ s, Fusion.hc yc (Fusion.xR xc s) = Fusion.xR xc s :=
      fun s ↦ Fusion.hc_off yc (Fusion.offWire_xR (Ne.symm hcz) s)
    have e6 : ∀ m, Fusion.hc yc (Fusion.zzR ya xa m) = Fusion.zzR ya xa m :=
      fun m ↦ Fusion.hc_off yc (Fusion.offWire_zzR hac (Ne.symm hcx) m)
    have e7 : ∀ m, Fusion.hc yc (Fusion.zzR yb xb m) = Fusion.zzR yb xb m :=
      fun m ↦ Fusion.hc_off yc (Fusion.offWire_zzR hbc (Ne.symm hcy) m)
    have e8 : Fusion.hc yc (Fusion.zW xc) = Fusion.zW xc :=
      Fusion.hc_off yc (WireView.offWire_wireOp (Ne.symm hcz) _)
    have e9 : Fusion.hc yc (Fusion.zW yc) = Fusion.kW .x yc := by
      rw [Fusion.hc_zW, Fusion.kW_x]
    have e10 : ∀ Y, Fusion.hc yc (prepW lw W ψ Y) = prepW lw W ψ (Fusion.hc yc Y) :=
      fun Y ↦ Fusion.hc_prepW yc hWc ψ Y
    have e11 : ∀ m, Fusion.hc yc (Fusion.zzR yc xc m) = projHalf (Fusion.kW .x yc * Fusion.zW xc) m := by
      intro m
      show Fusion.hc yc (projHalf (Fusion.zW yc * Fusion.zW xc) m) = _
      rw [Fusion.hc_projHalf, Fusion.hc_mul, e9, e8]
    have key : Fusion.hc yc (Fusion.frameIf (Fusion.zW yc) sz (Fusion.frameIf (Fusion.zW yb) sy
        (Fusion.frameIf (Fusion.zW ya) sx
          (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx * (Fusion.zzR yc xc mc *
            (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma * prepW lw W ψ (Fusion.hc yc Rx) *
              Fusion.zzR ya xa ma) * Fusion.zzR yb xb mb) * Fusion.zzR yc xc mc) *
              Fusion.xR xa sx) * Fusion.xR xb sy) * Fusion.xR xc sz)))) =
        Fusion.frameIf (Fusion.kW .x yc) sz (Fusion.frameIf (Fusion.zW yb) sy
          (Fusion.frameIf (Fusion.zW ya) sx
            (Fusion.xR xc sz * (Fusion.xR xb sy * (Fusion.xR xa sx *
              (projHalf (Fusion.kW .x yc * Fusion.zW xc) mc *
              (Fusion.zzR yb xb mb * (Fusion.zzR ya xa ma * prepW lw W ψ Rx * Fusion.zzR ya xa ma) *
                Fusion.zzR yb xb mb) * projHalf (Fusion.kW .x yc * Fusion.zW xc) mc) *
                Fusion.xR xa sx) * Fusion.xR xb sy) * Fusion.xR xc sz))) := by
      rw [Fusion.hc_frameIf, Fusion.hc_frameIf, Fusion.hc_frameIf, e9, e1, e2]
      simp only [Fusion.hc_mul, e3, e4, e5, e6, e7, e11, e10, Fusion.hc_hc]
    rw [← key, Fusion.view_hc yc hsc, hZ, Fusion.view_hc yc hsc, hc_act, Fusion.hc_hc,
      Fusion.hc_diag3, e1, e2, e9]

end views2

end FormalRV.Compile.Passes.Layout
