import FormalRV.Compile.Passes.Layout.LayoutSound.Loops

/-!
# L5 soundness: the fused lattice-surgery gate, its algebra and core simulation

The lattice-surgery gate (`fusedBlock`) and what its simulation needs: the gate's operator
algebra, lists of branches, operands and target statements, the gate on densities
(`gate_density`), and `simK_fusedCore`, the target side of A-Fused and A-FusedH: the gate
simulates a source leaf that is its gate on the view.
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
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}
variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §6b. The fused gates (docs §8.11)

The lattice-surgery gate (`fusedBlock`: `|+⟩` on a fresh logical-ancilla block `x`, the
surgeries of `Z_c Z_x` and `X_x P_t`, the readout of `Z_x`, the frames `Z_c^b`, `P_t^a`,
`P_t^e`) simulates ppmc's seventeen leaves.  The source runs to sixty-four branches, each
`1/64 · CX (view R) CX†` once the three ports are reset (`FuseSource`); the target to eight
outcome branches, each `1/8 · CX (|e⟩⟨e|_x ⊗ R) CX†` (`gate_density`), whose view is
`1/8 · CX (view R) CX†` since no source wire is carried by `x` (`view_dead_col`).  Eight
equal parts of every target branch pair with the sixty-four source branches. -/

/-! ### The gate's operator algebra -/

section algebra

variable {n : Nat}

theorem frameIf_eq (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (β : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Fusion.frameIf P β ρ = (if β then P else 1) * ρ * (if β then P else 1)ᴴ := by
  cases β <;> simp [Fusion.frameIf]

/-- The gate's three frames, `A^b` then `B^a` then `B^e`, are one conjugation by
`A^b B^(a ⊕ e)`. -/
theorem frames_surgery {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hB : B * B = 1)
    (hAB : B * A = A * B) (a b e : Bool) (Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Fusion.frameIf B e (Fusion.frameIf B a (Fusion.frameIf A b Y)) =
      ((if b then A else 1) * (if xor a e then B else 1)) * Y *
        ((if b then A else 1) * (if xor a e then B else 1))ᴴ := by
  have hmul : (if e then B else 1) * ((if a then B else 1) * (if b then A else 1)) =
      (if b then A else 1) * (if xor a e then B else 1) := by
    cases a <;> cases b <;> cases e <;> simp <;>
      first | exact hAB | exact hB | rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  rw [frameIf_eq, frameIf_eq, frameIf_eq, ← hmul]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conj_three {X Y Z ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hZ : Zᴴ = Z) :
    X * (Y * (Z * ρ * Z) * Y) * X = (X * (Y * Z)) * ρ * (X * (Y * Z))ᴴ := by
  simp only [Matrix.conjTranspose_mul, hX, hY, hZ, Matrix.mul_assoc]

end algebra

/-! ### Lists of branches -/

theorem forall₂_of_all {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (∀ a ∈ l₁, ∀ b ∈ l₂, R a b) →
      List.Forall₂ R l₁ l₂
  | [], [], _, _ => .nil
  | a :: l₁, b :: l₂, hl, h => .cons (h a (List.mem_cons_self ..) b (List.mem_cons_self ..))
      (forall₂_of_all (by simpa using hl) fun x hx y hy ↦
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))


@[simp] theorem Config.with_records (c : Config) (q : Q (Fin (2 ^ width))) :
    (c.with q).records = c.records := rfl

@[simp] theorem State.config_records (s : TState width) : s.config.records = s.records := rfl

/-- `m` equal parts of every branch have its mixture. -/
theorem mix_split (m : Nat) (hm : 0 < m) (L : List (TState width)) :
    mix (L.flatMap fun u ↦ List.replicate m (u.config.with ((1 / m : ℂ) • u.quantum))) = mix L := by
  funext c
  induction L with
  | nil => rfl
  | cons u L ih =>
      rw [List.flatMap_cons, mix_append, ih, mix_cons]
      congr 1
      simp only [mix, List.map_replicate, List.sum_replicate, Config.with_config, Config.with_quantum]
      split
      · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
      · simp


/-! ### Operands -/

theorem vWords_pair {vctx : VContext} {o₁ o₂ : Operand} {w₁ w₂ : Word}
    (h : vWords dc lw k vctx [o₁, o₂] = some [w₁, w₂]) :
    vWord dc lw k vctx o₁ = some w₁ ∧ vWord dc lw k vctx o₂ = some w₂ := by
  simp only [vWords, List.mapM_cons, List.mapM_nil] at h
  cases h₁ : vWord dc lw k vctx o₁ <;> cases h₂ : vWord dc lw k vctx o₂ <;> simp_all

theorem vWord_data {vctx : VContext} {f : LFactor} {w : Word}
    (h : vWord dc lw k vctx (.data f) = some w) :
    w = (f.lkind, vctx.eval f.patch * k + vctx.eval f.logical) ∧
      vctx.eval f.patch * k + vctx.eval f.logical < lw ∧
      vctx.eval f.patch * k + vctx.eval f.logical < dc := by
  simp only [vWord] at h
  split_ifs at h with hh
  cases h
  exact ⟨rfl, hh.1, hh.2⟩

theorem vWords_single {vctx : VContext} {o : Operand} {w : Word}
    (h : vWord dc lw k vctx o = some w) : vWords dc lw k vctx [o] = some [w] := by
  simp [vWords, h]

theorem groundWord_vdata {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) {f : LFactor}
    (hf : f.lfam = fam) (hp : srcFree f.patch = true) (hl : srcFree f.logical = true) {w : Word}
    (hw : vWord dc lw k vctx (.data f) = some w) : groundWord dc lw k (env.ground f) = some w := by
  have hne : ¬ f.lfam = env.logicalFamily := by rw [hf]; exact hA.family
  have hne' : ¬ f.lfam = "LogicalAncilla" := by rw [← hA.lfam]; exact hne
  simp only [vWord] at hw
  simp only [groundWord, Env.ground, if_neg hne, if_neg hne', Nat.zero_add, hA.eval hp, hA.eval hl]
  exact hw

theorem groundWord_anc {env : Env} (hl : env.logicalFamily = "LogicalAncilla") (blk : IdxExpr)
    (kind : FormalRV.PPM.Prog.PKind)
    (hb : ancWire dc k (env.frame.logical + env.eval blk) 0 < lw) :
    groundWord dc lw k (env.ground (ancillaFactor blk kind)) =
      some (kind, ancWire dc k (env.frame.logical + env.eval blk) 0) := by
  simp [groundWord, Env.ground, ancillaFactor, hl, Env.eval_lit, hb]

theorem groundWords_vdata {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) :
    ∀ {ts : LTarget} {tws : List Word}, (∀ f ∈ ts, f.lfam = fam) → opsFree (ts.map .data) = true →
      vWords dc lw k vctx (ts.map .data) = some tws → groundWords dc lw k (env.target ts) = some tws
  | [], tws, _, _, h => by
      simp only [vWords, List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      rfl
  | f :: fs, tws, hts, hfree, h => by
      simp only [opsFree, List.map_cons, Bool.and_eq_true] at hfree
      simp only [vWords, List.map_cons, List.mapM_cons] at h
      cases hf : vWord dc lw k vctx (.data f) with
      | none => simp [hf] at h
      | some w =>
        cases hfs : (fs.map Operand.data).mapM (vWord dc lw k vctx) with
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
    (h : vWords dc lw k vctx [o₁, o₂, o₃] = some [w₁, w₂, w₃]) :
    vWord dc lw k vctx o₁ = some w₁ ∧ vWord dc lw k vctx o₂ = some w₂ ∧
      vWord dc lw k vctx o₃ = some w₃ := by
  simp only [vWords, List.mapM_cons, List.mapM_nil] at h
  cases h₁ : vWord dc lw k vctx o₁ <;> cases h₂ : vWord dc lw k vctx o₂ <;>
    cases h₃ : vWord dc lw k vctx o₃ <;> simp_all

/-! ### The target's statements -/

variable (M) in
theorem stmt_prepState (env : Env) (st : PrepState) (band : Band)
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (.state st) (env.logicalFamily, env.frame.logical + env.eval band.lo,
      env.frame.logical + env.eval band.hi) = some ch)
    (t : TState width) (ht : t.seam = .idle) :
    stmt M env (.prepState st band) t =
      pureStep { t with quantum := ch (discardAncilla t.quantum) ⊗ₖ zeroState } := by
  simp only [stmt]
  rw [ht, hch]

theorem branch_conj_apply (env : Env) (band : Band) (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (u : TState width) :
    (Kernel.branch env band (Kernel.conjBy P) (Kernel.relabel id)).apply u =
      [u.config.with (if parity u.records (env.recAt band.lo) (env.recAt band.hi) then
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * u.quantum *
          (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose else u.quantum)] := by
  by_cases h : parity u.records (env.recAt band.lo) (env.recAt band.hi) = true
  · simp [Kernel.apply, Kernel.branch, State.config, h, Kernel.conjBy]
  · simp [Kernel.apply, Kernel.branch, State.config, h, Kernel.relabel]

theorem readout_apply (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (lo w : Nat)
    (u : TState width) :
    (Kernel.readout P lo w).apply u = [false, true].map fun e ↦
      ({ u.config with records := readoutRecords u.records lo w e } : Config).with
        ((projHalf P e * discardAncilla u.quantum * projHalf P e) ⊗ₖ zeroState) := by
  simp only [Kernel.apply, Kernel.readout, List.map_cons, List.map_nil]
  rfl

variable (M) in
theorem condFrame_implements (env : Env) (band : Band)
    (target : LTarget) {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hP : M.logical (env.target target) = some P) :
    ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M qcall env (.stmt (.condFrame [.bits .cRec band 0] target)))
      (Kernel.branch env band (Kernel.conjBy P) (Kernel.relabel id)) := by
  intro t _
  simp only [runBody, stmt, selectors_one, Kernel.apply, Kernel.branch, State.config]
  by_cases hb : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
  · simp only [hb, logicalOf, hP, if_true]; rfl
  · simp only [Bool.not_eq_true] at hb
    simp only [hb]; rfl

theorem branch_conj_carries (env : Env) (band : Band)
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Carries (Kernel.branch env band (Kernel.conjBy P) (Kernel.relabel id))
      (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := by
  refine Kernel.branch_carries env band ?_ (carries_relabel_id _)
  intro c hc p hp; simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc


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

/-- **One surgery block on an encoded branch**: its kernel, and the mixture of its two
logical outcomes. -/
theorem block_mix (hM : M.Laws)
    (hchecks : ∀ b, (M.checks b).length = nchecks) (hR : 0 < π.rounds) (env : Env)
    (target : LTarget) (cur : Cursors) (blk : Nat) (wd : IdxExpr)
    (hwidth : env.eval wd = π.rounds * ((parentBlocks (env.target target)).length * nchecks))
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
            mergedRecords r (env.recAt cur.records) b π.rounds, y', .idle, z⟩ : TState width)) := by
  set m := cur.merged π target blk
  set R := π.rounds
  have hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R := by
    simp only [m, Cursors.merged, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1 := by
    simp only [m, Cursors.merged, Cursors.helper, Env.eval_add, Env.eval_lit]
  have hrounds : env.eval (.lit R) = R := Env.eval_lit env R
  have hsyn : env.eval (cur.syndrome wd).hi - env.eval (cur.syndrome wd).lo =
      R * ((parentBlocks (env.target target)).flatMap M.checks).length := by
    rw [flatMap_checks_length hchecks]
    simp only [Cursors.syndrome, Env.eval_add, hwidth]
    omega
  have hbi := block_implements M env qcall target m (.lit R) (cur.syndrome wd)
    (cur.parent π wd) P hP R hR hout hhelper hrounds hsyn
  refine ⟨hbi, fun ρ r y z ↦ ?_⟩
  obtain ⟨L, hL, hmix⟩ := surgeryBlock_measures M env hM qcall target m (.lit R)
    (cur.syndrome wd) (cur.parent π wd) P hP R hR hout hhelper hrounds hsyn
    (encodeDensity E.V ρ) (encoded_codespace E hM _ hfix _) r y z
  have hKL : (blockKernel M env target m P R (cur.syndrome wd)).apply
      ⟨encodeDensity E.V ρ ⊗ₖ zeroState, r, y, .idle, z⟩ = L := by
    have := hbi.1 ⟨encodeDensity E.V ρ ⊗ₖ zeroState, r, y, .idle, z⟩ rfl
    rw [hL] at this
    exact (Except.ok.inj this).symm
  refine ⟨clearedSyndrome y (env.synAt (cur.syndrome wd).lo)
    (R * ((parentBlocks (env.target target)).flatMap M.checks).length), ?_⟩
  rw [hKL, hmix]
  simp only [surgeryOutcome, measure_encoded E (hM.logical_hermitian _ P hP) hPV, List.map_cons,
    List.map_nil]
  rfl


/-! ### The gate on densities, and the mixture chain -/

section gate

variable {n : Nat}

/-- **The target's gate on one branch**: `|+⟩` on `x`, the measurements of `A Z_x`, `B X_x`,
`Z_x` with outcomes `a b e`, and the frames `A^b`, `B^a`, `B^e`, are `1/8 · CX (|e⟩⟨e|_x ⊗
reset ρ) CX†`. -/
theorem gate_density {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A * A = 1)
    (hB : B * B = 1) (hAB : B * A = A * B) (hAh : Aᴴ = A) (hBh : Bᴴ = B) {x : Fin n}
    (hAx : OffWire n x A) (hBx : OffWire n x B) (W : Fin 1 → Fin n) (hW : W 0 = x)
    (a b e : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Fusion.frameIf B e (Fusion.frameIf B a (Fusion.frameIf A b
      (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
        (projHalf (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix) b *
          (projHalf (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a *
            prepW n W WireView.plusKet ρ *
            projHalf (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
          projHalf (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix) b) *
        projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e))) =
    (1 / 8 : ℂ) • ((Fusion.eigP A + Fusion.eigM A * B) *
      (wireOp n x (Fusion.ecol e) * reset0 n x ρ * (wireOp n x (Fusion.ecol e))ᴴ) *
      (Fusion.eigP A + Fusion.eigM A * B)ᴴ) := by
  have hZ := Fusion.wireOp_pauliZ_herm (n := n) x
  have hX := Fusion.wireOp_pauliX_herm (n := n) x
  have hAZ : (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
      A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [Matrix.conjTranspose_mul, hZ, hAh, hAx]
  have hBX : (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ =
      B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix := by
    rw [Matrix.conjTranspose_mul, hX, hBh, hBx]
  rw [conj_three (Fusion.projHalf_conjTranspose hZ e) (Fusion.projHalf_conjTranspose hBX b)
    (Fusion.projHalf_conjTranspose hAZ a), frames_surgery hB hAB a b e,
    ← Fusion.surgery_density x hA hB hAB hAx hBx W hW a b e ρ]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end gate

theorem mix_bind_idx {K : Kernel (Fin (2 ^ width))} (hK : K.Additive) {L : List (TState width)}
    {ι : Type} (xs : List ι) (f : ι → TState width) (h : mix L = mix (xs.map f))
    (G : ι → List (TState width)) (hG : ∀ i ∈ xs, mix (K.apply (f i)) = mix (G i)) :
    mix (L.flatMap K.apply) = mix (xs.flatMap G) := by
  rw [mix_flatMap_congr hK h, List.flatMap_map]
  clear h
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      funext cfg
      rw [List.flatMap_cons, List.flatMap_cons, mix_append, mix_append,
        congrFun (hG i (List.mem_cons_self ..)) cfg,
        congrFun (ih (fun j hj ↦ hG j (List.mem_cons_of_mem _ hj))) cfg]

set_option maxHeartbeats 8000000 in
/-- **The lattice-surgery gate simulates a source leaf that is its gate on the view** (the
target side of A-Fused and A-FusedH).  The gate on `c t` runs into eight branches; `m` equal
parts of each pair with the source's `8 m` branches.  The source obligation `hsrc`: from a state
that cleans to the view of `R`, the leaf runs into `8 m` branches that, the carriers `ys` of its
ports killed, clean to `1/(8m) · G (view R) G†`, `G = Π₊(Z_c) + Π₋(Z_c) P_t`, and keep every
record cell but those of `recs`. -/
theorem simK_fusedCore (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {c : LFactor} {ts : LTarget} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (hts : ∀ f ∈ ts, f.lfam = fam)
    (hfree : opsFree (.data c :: ts.map .data) = true)
    {yc : Fin lw} (hvc : vWord dc lw k vctx (.data c) = some (c.lkind, yc.val)) (hcd : yc.val < dc)
    {tws : List Word} (hvts : vWords dc lw k vctx (ts.map .data) = some tws)
    (htws : Fusion.DataWords dc lw tws) (hyct : ∀ v ∈ tws, v.2 ≠ yc.val) (hkc : c.lkind = .z)
    (hBsq : product lw tws * product lw tws = 1) (hBh : (product lw tws)ᴴ = product lw tws)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target (ancillaFactor Γ.cur.logical .x :: ts))).length * nchecks))
    (hw0 : 0 < w) (ports : List IdxExpr) (recs : List CSite)
    (hmir : ∀ x ∈ recs, x.reg ∉ Γ.mirror) (m : Nat) (hm : 0 < m) (v : VProg)
    (hsrc : ∀ (s : SState lw) (ω : Wiring lw lw) (Rx : Density lw), Fusion.DataFixed dc ω →
      ω.clean s.quantum = ω.view Rx →
      ∃ (ys : List (Fin lw)) (S : List (SState lw)),
        (∀ y ∈ ys, ∃ a ∈ ports, y.val = dc + env.eval a) ∧
        vevalBody (vLeaf dc lw k) vcall vctx v s = .ok S ∧ S.length = 8 * m ∧
        (∀ s' ∈ S, (ω.killSrcs ys).clean s'.quantum = (1 / (8 * m : ℂ)) •
          ((Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
              Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) * product lw tws) *
            (ω.killSrcs ys).view Rx *
            (Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
              Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) * product lw tws)ᴴ)) ∧
        (∀ s' ∈ S, ∀ reg i, (∀ x ∈ recs, ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
          s'.records reg i = s.records reg i))
    (hq : QOK M qcallOK env (fusedBlock π c ts Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFused π reserve₁ reserve₂ w ports recs)
      (vevalBody (vLeaf dc lw k) vcall vctx v)
      (runBody M qcall env (fusedBlock π c ts Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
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
  obtain ⟨P₂, hP₂⟩ := qok_surgery hq₂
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
  have hgts' : (ts.map env.ground).mapM (groundWord dc lw k) = some tws := hgts
  have hgz : groundWord dc lw k (env.ground (ancillaFactor Γ.cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .z hb
  have hgx : groundWord dc lw k (env.ground (ancillaFactor Γ.cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .x hb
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
  /- §5. The target's kernel: the ancilla, two surgeries, the readout, three frames. -/
  have hwid : env.eval ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi -
      env.eval ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR env [c, ancillaFactor Γ.cur.logical .z]
    Γ.cur.fused₁ Γ.blk width₁ (hwidth₁ env) hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix E qcall hM hchecks hR env (ancillaFactor Γ.cur.logical .x :: ts)
    (Γ.cur.fused₂ π reserve₁) (Γ.blk + 1) width₂ (hwidth₂ env) hP₂ hPV₂ hfix₂
  have hRO := readout_implements qcall env (ancillaFactor Γ.cur.logical .z)
    ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w) hPz (by rw [hwid]; exact hw0)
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
      (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w)
      (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  set Kf := ((Kernel.branch env ((Γ.cur.fused₂ π reserve₁).selector π) (Kernel.conjBy Pc)
      (Kernel.relabel id)).andThen
    (Kernel.branch env (Γ.cur.fused₁.selector π) (Kernel.conjBy Pt) (Kernel.relabel id))).andThen
    (Kernel.branch env ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w) (Kernel.conjBy Pt)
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
        (.stmt (.condFrame [.bits .cRec ((Γ.cur.fused₂ π reserve₁).selector π) 0] [c]))
        (.stmt (.condFrame [.bits .cRec (Γ.cur.fused₁.selector π) 0] ts)))
        (.stmt (.condFrame [.bits .cRec ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w) 0]
          ts)))) Kf :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (condFrame_implements M qcall env _ [c] hPc) (condFrame_implements M qcall env _ ts hPt)
      (branch_conj_carries env _ Pc)) (condFrame_implements M qcall env _ ts hPt)
      (carries_andThen (branch_conj_carries env _ Pc) (branch_conj_carries env _ Pt))
  set K := (((Kernel.deliver ch).andThen
    ((blockKernel M env [c, ancillaFactor Γ.cur.logical .z]
      (Γ.cur.fused₁.merged π [c, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π.rounds
      (Γ.cur.fused₁.syndrome width₁)).andThen
    (blockKernel M env (ancillaFactor Γ.cur.logical .x :: ts)
      ((Γ.cur.fused₂ π reserve₁).merged π (ancillaFactor Γ.cur.logical .x :: ts) (Γ.blk + 1)) P₂
      π.rounds ((Γ.cur.fused₂ π reserve₁).syndrome width₂)))).andThen
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w)).andThen
    Kf with hK
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (blockKernel_additive M env _ _ _ _ _)))
    (Kernel.readout_additive _ _ _)) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (fusedBlock π c ts Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (implementsOn_seq M env qcall hpreI (implementsOn_seq M env qcall hS₁.1 hS₂.1 hS₁.2) hpreC)
      hRO (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2))) hKfI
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
    (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π.rounds) y₁' tsrc
  choose y₂' hm₂ using h2
  set G2 : Bool → List (TState width) := fun a ↦ [false, true].map fun β ↦
    (⟨encodeDensity E.V (projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β *
        (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
          projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
        projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β) ⊗ₖ zeroState,
      mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π.rounds)
        (env.recAt (Γ.cur.fused₂ π reserve₁).records) β π.rounds, y₂' a, .idle, tsrc⟩ :
      TState width) with hG2
  have hchain := mix_bind_idx (blockKernel_additive M env _ _ _ _ _) [false, true] _ hm₁ G2
    (fun a _ ↦ hm₂ a)
  have hKapply : K.apply (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      (((List.flatMap (blockKernel M env (ancillaFactor Γ.cur.logical .x :: ts)
          ((Γ.cur.fused₂ π reserve₁).merged π (ancillaFactor Γ.cur.logical .x :: ts) (Γ.blk + 1)) P₂
          π.rounds ((Γ.cur.fused₂ π reserve₁).syndrome width₂)).apply
        ((blockKernel M env [c, ancillaFactor Γ.cur.logical .z]
          (Γ.cur.fused₁.merged π [c, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π.rounds
          (Γ.cur.fused₁.syndrome width₁)).apply
            ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩)).flatMap
        (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
          w).apply)).flatMap Kf.apply := by
    rw [hK, Kernel.apply_andThen, Kernel.apply_andThen, Kernel.apply_andThen, hdel,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Kernel.apply_andThen]
  have hmixK := mix_flatMap_congr hKfadd (mix_flatMap_congr (Kernel.readout_additive Pz
    (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w) hchain)
  rw [← hKapply] at hmixK
  set T8 := (([false, true].flatMap G2).flatMap
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w).apply).flatMap
      Kf.apply with hT8
  /- §8. The wiring after the gate: the ports' carriers are dead. -/
  have hsrc_data : ∀ (v : Nat) (hv : v < lw), v < dc → ω'.src ⟨v, hv⟩ = some ⟨v, hv⟩ := by
    intro v hv hvd
    rw [hω', Wiring.killSrcs_src, hPo.data v hv hvd]
    simp only
    rw [if_neg]
    intro hm
    obtain ⟨a, -, hya⟩ := hys _ hm
    simp only at hya
    omega
  have hPo' : PortsOK dc k env (Γ.afterFused π reserve₁ reserve₂ w ports recs) ω' := by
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
          rw [if_neg]
          intro hm
          apply hS
          obtain ⟨a, ha, hya⟩ := hys _ hm
          exact ⟨a, ha, by omega⟩
    · show LiveBelow dc k ω'
        (env.frame.logical + env.eval (Γ.cur.fused₄ π reserve₁ reserve₂ w).logical)
      have hlog : env.eval (Γ.cur.fused₄ π reserve₁ reserve₂ w).logical =
          env.eval Γ.cur.logical + 1 := by
        simp only [Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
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
      (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
        w).apply v =
        [false, true].map fun e ↦ ({ v.config with records := (readoutRecords v.records
          (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e * ρ *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) := by
    intro ρ v hv
    rw [readout_apply, hv]
    simp only [readout_encoded E (hM.logical_hermitian _ Pz hPz) hPzV]
  have hKf_apply : ∀ (v : TState width) (ρ : Density lw), v.quantum = encoded E ρ →
      Kf.apply v = [v.config.with (encoded E (Fusion.frameIf B
        (parity v.records (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi))
        (Fusion.frameIf B (parity v.records (env.recAt (Γ.cur.fused₁.selector π).lo)
            (env.recAt (Γ.cur.fused₁.selector π).hi))
          (Fusion.frameIf A (parity v.records (env.recAt ((Γ.cur.fused₂ π reserve₁).selector π).lo)
              (env.recAt ((Γ.cur.fused₂ π reserve₁).selector π).hi)) ρ))))] := by
    intro v ρ hv
    rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, Config.with_records, State.config_records]
    rw [hv, frame_encoded E hPcV, frame_encoded E hPtV, frame_encoded E hPtV]
  have hO₂ : env.recAt (Γ.cur.fused₂ π reserve₁).records =
      env.recAt Γ.cur.records + 2 * π.rounds := by
    simp only [Env.recAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo =
      env.recAt Γ.cur.records + 4 * π.rounds := by
    simp only [Env.recAt, Cursors.readoutBand, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₃h : env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi =
      env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hB₁ : env.recAt (Γ.cur.fused₁.selector π).lo = env.recAt Γ.cur.records + 2 * π.rounds - 2 ∧
      env.recAt (Γ.cur.fused₁.selector π).hi = env.recAt Γ.cur.records + 2 * π.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Cursors.fused₁, Env.eval_sub,
        Env.eval_add, Env.eval_lit] <;> omega
  have hB₂ : env.recAt ((Γ.cur.fused₂ π reserve₁).selector π).lo =
        env.recAt (Γ.cur.fused₂ π reserve₁).records + 2 * π.rounds - 2 ∧
      env.recAt ((Γ.cur.fused₂ π reserve₁).selector π).hi =
        env.recAt (Γ.cur.fused₂ π reserve₁).records + 2 * π.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  set r₃f : Bool → Bool → Bool → Nat → Bool := fun a β e ↦
    readoutRecords (mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π.rounds)
      (env.recAt (Γ.cur.fused₂ π reserve₁).records) β π.rounds)
      (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo) w e with hr₃f
  have hpar : ∀ a β e : Bool,
      parity (r₃f a β e) (env.recAt (Γ.cur.fused₁.selector π).lo)
          (env.recAt (Γ.cur.fused₁.selector π).hi) = a ∧
      parity (r₃f a β e) (env.recAt ((Γ.cur.fused₂ π reserve₁).selector π).lo)
          (env.recAt ((Γ.cur.fused₂ π reserve₁).selector π).hi) = β ∧
      parity (r₃f a β e) (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((Γ.cur.fused₃ π reserve₁ reserve₂).readoutBand w).hi) = e := by
    intro a β e
    refine ⟨?_, ?_, ?_⟩
    · rw [hB₁.1, hB₁.2]
      refine (parity_congr (mergedRecords tr (env.recAt Γ.cur.records) a π.rounds) (r₃f a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity tr _ a π.rounds hR)
      show readoutRecords (mergedRecords (mergedRecords tr _ a π.rounds) _ β π.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega)]
      rfl
    · rw [hB₂.1, hB₂.2]
      refine (parity_congr (mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a
        π.rounds) (env.recAt (Γ.cur.fused₂ π reserve₁).records) β π.rounds) (r₃f a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity _ _ β π.rounds hR)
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
        mergedRecords_below tr (env.recAt Γ.cur.fused₁.records) a π.rounds j hj]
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
  · show Fresh env (env.recAt (Γ.cur.fused₄ π reserve₁ reserve₂ w).records)
      (recs.map Entry.barrier ++ Γ.recs)
    exact fresh_barriers env _ Γ.recs _ (fresh_mono env (by
      simp only [Env.recAt, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
        Cursors.advance, Env.eval_add, Env.eval_lit]; omega) Γ.recs hr.fresh)
  · intro r hrm
    show u.source r = s'.records r
    rw [hsrcu]
    refine (hr.mirror r hrm).trans ?_
    funext i
    exact (hSr s' hs' r i (fun x hx h ↦ hmir x hx (by rw [← h.1]; exact hrm))).symm

end FormalRV.Compile.Passes.Layout
