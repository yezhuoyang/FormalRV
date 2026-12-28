import FormalRV.Compile.Passes.Layout.LayoutSoundFanM.FanTemplate
import FormalRV.Compile.Passes.Select.SelectLayoutBridge
import FormalRV.Compile.Passes.Fuse.FusionL

/-!
# L5 over a family table: the fused gates

Simulation lemmas of the fused gates over a family table, built on the gate algebra of
`LayoutSound/FusedCore`. The general core `simK_fusedCore_all` lets the second surgery extract any
parents `all` that contain its own; the plain gate `simK_fusedCore` is the case of its own parents,
and the fan-out (`LayoutSoundFanM/FusedFanBlock`) the case of a family range.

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
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL
  PLayout PFam FusedGate Trio phiF phiO phiL toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.FanOut
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
    {dc lw k : Nat}
  {π π₁ π₂ π₃ : Protocol} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §6b. The fused gates (docs §8.11)

The lattice-surgery gate (`fusedBlockM`: `|+⟩` on a fresh logical-ancilla block `x`, the
surgeries of `Z_c Z_x` and `X_x P_t`, the readout of `Z_x`, the frames `Z_c^b`, `P_t^a`,
`P_t^e`) simulates ppmc's seventeen leaves.  The source runs to sixty-four branches, each
`1/64 · CX (view R) CX†` once the three ports are reset (`FuseSource`); the target to eight
outcome branches, each `1/8 · CX (|e⟩⟨e|_x ⊗ R) CX†` (`gate_density`), whose view is
`1/8 · CX (view R) CX†` since no source wire is carried by `x` (`view_dead_col`).  Eight
equal parts of every target branch pair with the sixty-four source branches. -/

/-! ### The gate's operator algebra -/

section algebra

variable {n : Nat}

end algebra

/-! ### Operands -/

theorem vWords_pair {vctx : VContext} {o₁ o₂ : Operand} {w₁ w₂ : Word}
    (h : vWordsL N dc lw vctx [o₁, o₂] = some [w₁, w₂]) :
    vWordL N dc lw vctx o₁ = some w₁ ∧ vWordL N dc lw vctx o₂ = some w₂ := by
  simp only [vWordsL, List.mapM_cons, List.mapM_nil] at h
  cases h₁ : vWordL N dc lw vctx o₁ <;> cases h₂ : vWordL N dc lw vctx o₂ <;> simp_all

/-- The logical wire of a data factor at the point: `LO_F + b·k_F + l`. -/
def dataWire (N : PLayout) (vctx : VContext) (f : LFactor) : Nat :=
  (N.lookup f.lfam).elim 0 fun nf ↦ nf.lo + vctx.eval f.patch * nf.k + vctx.eval f.logical

theorem vWord_data {vctx : VContext} {f : LFactor} {w : Word}
    (h : vWordL N dc lw vctx (.data f) = some w) :
    w = (f.lkind, dataWire N vctx f) ∧ dataWire N vctx f < lw ∧ dataWire N vctx f < dc := by
  simp only [vWordL] at h
  cases hN : N.lookup f.lfam with
  | none => rw [hN] at h; cases h
  | some nf =>
      rw [hN] at h
      simp only at h
      split_ifs at h with hh
      cases h
      have e : dataWire N vctx f = nf.lo + vctx.eval f.patch * nf.k + vctx.eval f.logical := by
        simp [dataWire, hN]
      rw [e]
      exact ⟨rfl, hh.2.1, hh.2.2⟩

theorem groundWord_vdata {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {f : LFactor}
    (hf : f.lfam ∈ fams) (hp : srcFree f.patch = true) (hl : srcFree f.logical = true) {w : Word}
    (hw : vWordL N dc lw vctx (.data f) = some w) : groundWord N dc lw k (env.ground f) =
    some w := by
  have hne : ¬ f.lfam = env.logicalFamily := fun h ↦ hA.family f.lfam hf h
  have hne' : ¬ f.lfam = "LogicalAncilla" := by rw [← hA.lfam]; exact hne
  simp only [vWordL] at hw
  simp only [groundWord, Env.ground, ite_eq_right hne, ite_eq_right hne', Nat.zero_add, hA.eval hp,
    hA.eval hl]
  exact hw

theorem groundWord_anc {env : Env} (hl : env.logicalFamily = "LogicalAncilla") (blk : IdxExpr)
    (kind : FormalRV.PPM.Prog.PKind)
    (hb : ancWire dc k (env.frame.logical + env.eval blk) 0 < lw) :
    groundWord N dc lw k (env.ground (ancillaFactor blk kind)) =
      some (kind, ancWire dc k (env.frame.logical + env.eval blk) 0) := by
  simp [groundWord, Env.ground, ancillaFactor, hl, Env.eval_lit, hb]

theorem groundWords_vdata {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) :
    ∀ {ts : LTarget} {tws : List Word}, (∀ f ∈ ts, f.lfam ∈ fams) → opsFree (ts.map .data) = true →
      vWordsL N dc lw vctx (ts.map .data) = some tws → groundWords N dc lw k (env.target ts) =
      some tws
  | [], tws, _, _, h => by
      simp only [vWordsL, List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      rfl
  | f :: fs, tws, hts, hfree, h => by
      simp only [opsFree, List.map_cons, Bool.and_eq_true] at hfree
      simp only [vWordsL, List.map_cons, List.mapM_cons] at h
      cases hf : vWordL N dc lw vctx (.data f) with
      | none => simp [hf] at h
      | some w =>
        cases hfs : (fs.map Operand.data).mapM (vWordL N dc lw vctx) with
        | none => simp [hf, hfs] at h
        | some ws =>
          simp only [hf, hfs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          subst h
          have hg := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA
            (hts f (List.mem_cons_self ..)) hfree.1.1 hfree.1.2 hf
          have ih := groundWords_vdata hA (fun g hg' ↦ hts g (List.mem_cons_of_mem _ hg'))
            hfree.2 hfs
          simp only [groundWords, Env.target] at ih
          simp [groundWords, Env.target, hg, ih]

theorem vWords_triple {vctx : VContext} {o₁ o₂ o₃ : Operand} {w₁ w₂ w₃ : Word}
    (h : vWordsL N dc lw vctx [o₁, o₂, o₃] = some [w₁, w₂, w₃]) :
    vWordL N dc lw vctx o₁ = some w₁ ∧ vWordL N dc lw vctx o₂ = some w₂ ∧
      vWordL N dc lw vctx o₃ = some w₃ := by
  simp only [vWordsL, List.mapM_cons, List.mapM_nil] at h
  cases h₁ : vWordL N dc lw vctx o₁ <;> cases h₂ : vWordL N dc lw vctx o₂ <;>
    cases h₃ : vWordL N dc lw vctx o₃ <;> simp_all

/-! ### The target's statements -/

theorem encoded_smul (c : ℂ) (ρ : Density lw) : encoded E (c • ρ) = c • encoded E ρ := by
  simp only [encoded, encodeDensity, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker]

theorem frame_encoded {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hPV : P * E.V = E.V * F) (β : Bool)
    (ρ : Density lw) :
    (if β then (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * encoded E ρ *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose else encoded E ρ) =
      encoded E (Fusion.frameIf F β ρ) := by
  cases β <;> simp [Fusion.frameIf, conj_encoded E hPV]

theorem readout_encoded {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hP : P.conjTranspose = P)
    (hPV : P * E.V = E.V * F) (ρ : Density lw) (e : Bool) :
    (projHalf P e * discardAncilla (encodeDensity E.V ρ ⊗ₖ zeroState) * projHalf P e) ⊗ₖ
        zeroState = encoded E (projHalf F e * ρ * projHalf F e) := by
  have hme := measure_encoded E hP hPV ρ e
  simp only [sourceBranch] at hme
  simp only [encoded, discardAncilla_tensor, zeroState_trace, one_smul, hme]

/-- An admissible template over `all` has a logical operator for its merge target. -/
theorem qok_surgeryOver {qcallOK : Env → String → List IdxExpr → Prop} {env : Env}
    {target all : LTarget} {m : MergedBlock} {rounds : IdxExpr} {syn par : Band}
    (h : QOK M qcallOK env (surgeryBlockOver target all m rounds syn par))
    (hfan : m.fan = none := by rfl) :
    ∃ P, M.logical (env.target target) = some P := by
  simp only [surgeryBlockOver, QOK] at h
  have h' := h.2.1.1.1.1
  simp only [StmtOK, Option.bind_some, hfan, Env.mergedTarget_none] at h'
  exact h'

/-- **One surgery block whose extraction covers the parents `all`, on an encoded branch**: its
kernel, and the mixture of its two logical outcomes. The parents are in the code image (`hfix`) and
their checks commute with the merged logical (`hcomm`). -/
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

/-- **One surgery block on an encoded branch**: `block_mix_over` with the extraction over its own
target. -/
theorem block_mix (hM : M.Laws)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.rounds) (env : Env)
    (target : LTarget) (cur : Cursors) (blk : Nat) (wd : IdxExpr)
    (hwidth : env.eval wd = π.rounds * cksum ck (parentBlocks (env.target target)))
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical (env.target target) = some P)
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hPV : P * E.V = E.V * F)
    (hfix : ∀ S ∈ (parentBlocks (env.target target)).flatMap M.checks, S * E.V = E.V) :
    (ImplementsOn (fun c ↦ c.seam = .idle)
        (runBody M qcall env (surgeryBlock target (cur.merged π target blk) (.lit π.rounds)
          (cur.syndrome wd) (cur.parent π wd)))
        (blockKernel M env target (cur.merged π target blk) P π.rounds (cur.syndrome wd)) ∧
      Carries (blockKernel M env target (cur.merged π target blk) P π.rounds (cur.syndrome wd))
        (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle)) ∧
    ∀ (ρ : Density lw) (r y : Nat → Bool) (z : FormalRV.QParamPPM.CReg → Nat → Bool),
      ∃ y' : Nat → Bool,
      mix ((blockKernel M env target (cur.merged π target blk) P π.rounds (cur.syndrome wd)).apply
          ⟨encodeDensity E.V ρ ⊗ₖ zeroState, r, y, .idle, z⟩) =
        mix ([false, true].map fun b ↦
          (⟨encodeDensity E.V (projHalf F b * ρ * projHalf F b) ⊗ₖ zeroState,
            mergedRecords r (env.recAt cur.records) b π.rounds, y', .idle, z⟩ : TState width)) :=
  block_mix_over E qcall hM hchecks hR env target target cur blk wd hwidth hP hPV
    (List.Subset.refl _) hfix (hM.check_commutes _ _ hP)

/-- **The lattice-surgery gate simulates a source leaf that is its gate on the view** (the
target side of A-Fused and A-FusedH).  The gate on `c t` runs into eight branches; `m` equal
parts of each pair with the source's `8 m` branches.  The source obligation `hsrc`: from a state
that cleans to the view of `R`, the leaf runs into `8 m` branches that, the carriers `ys` of its
ports killed, clean to `1/(8m) · G (view R) G†`, `G = Π₊(Z_c) + Π₋(Z_c) P_t`, and keep every
record cell but those of `recs`.

The second surgery extracts the parents `all`, which contain the parents of its merge target `x ts`:
they are in the code image (`hfixAll`) and their checks commute with the merged logical (`hloc`). -/
theorem simK_fusedCore_all (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env)
    (Γ : LState) {c : LFactor} {ts all : LTarget} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (hc : c.lfam ∈ fams) (hts : ∀ f ∈ ts, f.lfam ∈ fams)
    (hfree : opsFree (.data c :: ts.map .data) = true)
    {yc : Fin lw} (hvc : vWordL N dc lw vctx (.data c) = some (c.lkind, yc.val)) (hcd : yc.val < dc)
    {tws : List Word} (hvts : vWordsL N dc lw vctx (ts.map .data) = some tws)
    (htws : Fusion.DataWords dc lw tws) (hyct : ∀ v ∈ tws, v.2 ≠ yc.val) (hkc : c.lkind = .z)
    (hBsq : product lw tws * product lw tws = 1) (hBh : (product lw tws)ᴴ = product lw tws)
    (hwidth₁ : ∀ env : Env, env.eval width₁ =
    π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target all)))
    (hsub : parentBlocks (env.target (ancillaFactor Γ.cur.logical .x :: ts)) ⊆
      parentBlocks (env.target all))
    (hfixAll : (∀ S ∈ (parentBlocks (env.target (ancillaFactor Γ.cur.logical .x :: ts))).flatMap
    M.checks, S * E.V = E.V) →
      ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * E.V = E.V)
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
    (hq : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂
    reserve₂ w)) : ∃ K, SimK E env Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w ports recs)
      (vevalBody (vLeafL N dc lw) vcall vctx v)
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂
      reserve₂ w)) K := by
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
  have hgz : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .z)) =
    some (.z, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .z hb
  have hgx : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .x)) =
    some (.x, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .x hb
  obtain ⟨hPV₁, hfix₁⟩ := E.logical _ [(c.lkind, yc.val), (.z, xw.val)] P₁
    (by simp [groundWords, Env.target, hgc, hgz]) hP₁
  obtain ⟨hPV₂, hfix₂⟩ := E.logical _ ((.x, xw.val) :: tws) P₂
    (by simp [groundWords, Env.target, hgx, hgts']) hP₂
  obtain ⟨hPzV, -⟩ := E.logical _ [(.z, xw.val)] Pz (by simp [groundWords, Env.target, hgz]) hPz
  obtain ⟨hPcV, -⟩ := E.logical _ [(c.lkind, yc.val)] Pc
    (by simp [groundWords, Env.target, hgc]) hPc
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
    hwidth₂ hP₂ hPV₂ hsub (hfixAll hfix₂) (hloc P₂ hP₂)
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
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
      w)).andThen
    Kf with hK
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (blockKernelOver_additive M env _ _ _ _ _ _)))
    (Kernel.readout_additive _ _ _)) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂
      reserve₂ w)) K :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (implementsOn_seq M env qcall (hpreI) (implementsOn_seq M env qcall (hS₁.1) hS₂.1 hS₁.2)
      hpreC) (hRO) (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2))) (hKfI)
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
          ((Γ.cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor Γ.cur.logical .x :: ts) (Γ.blk + 1))
          P₂ π₂.rounds ((Γ.cur.fused₂ π₁ reserve₁).syndrome width₂)).apply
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
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
    w).apply).flatMap Kf.apply with hT8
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
        simp only [Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
          Cursors.advance, Env.eval_add, Env.eval_lit]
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
          (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e) } :
          Config).with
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
          (Fusion.frameIf A (parity v.records
            (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).lo)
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
        gate_density hAsq hBsq hAB hAh hBh (hoffA xw hxdc) (hoffB xw hxdc) (fun _ ↦ xw) rfl
        a β e Rx,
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

/-- **The lattice-surgery gate simulates a source leaf that is its gate on the view**:
`simK_fusedCore_all` with the second surgery's extraction over its own target. -/
theorem simK_fusedCore (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env)
    (Γ : LState) {c : LFactor} {ts : LTarget} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (hts : ∀ f ∈ ts, f.lfam ∈ fams)
    (hfree : opsFree (.data c :: ts.map .data) = true)
    {yc : Fin lw} (hvc : vWordL N dc lw vctx (.data c) = some (c.lkind, yc.val)) (hcd : yc.val < dc)
    {tws : List Word} (hvts : vWordsL N dc lw vctx (ts.map .data) = some tws)
    (htws : Fusion.DataWords dc lw tws) (hyct : ∀ v ∈ tws, v.2 ≠ yc.val) (hkc : c.lkind = .z)
    (hBsq : product lw tws * product lw tws = 1) (hBh : (product lw tws)ᴴ = product lw tws)
    (hwidth₁ : ∀ env : Env, env.eval width₁ =
    π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : ∀ env : Env, env.eval width₂ =
    π₂.rounds * cksum ck (parentBlocks (env.target (ancillaFactor Γ.cur.logical .x :: ts))))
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
    (hq : QOK M qcallOK env (fusedBlockM π₁ π₂ c ts Γ.cur Γ.blk width₁ reserve₁ width₂
    reserve₂ w)) : ∃ K, SimK E env Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w ports recs)
      (vevalBody (vLeafL N dc lw) vcall vctx v)
      (runBody M qcall env (fusedBlockM π₁ π₂ c ts Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w))
      K :=
  simK_fusedCore_all E vcall qcall qcallOK hM hchecks hR₁ hR₂ hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts
    hfree hvc hcd hvts htws hyct hkc hBsq hBh hwidth₁ (hwidth₂ env) (List.Subset.refl _) id
    (fun _ hP ↦ hM.check_commutes _ _ hP) hw0 ports recs hmir m hm v hsrc hq

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean block_mix
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fusedCore_all
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fusedCore
