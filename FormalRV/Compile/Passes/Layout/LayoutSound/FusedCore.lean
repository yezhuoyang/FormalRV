import FormalRV.Compile.Passes.Layout.LayoutSound.Loops

/-!
# L5 soundness: the fused lattice-surgery gate's algebra

What the simulation of the lattice-surgery gate (`fusedBlock`) needs: the gate's operator algebra
(`frames_surgery`, `conj_three`), lists of branches (`mix_split`, `mix_bind_idx`), the target
statements of its operands (`stmt_prepState`, `branch_conj_apply`, `readout_apply`,
`condFrame_implements`) and the gate on densities (`gate_density`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame
  FusedGate Trio toffPorts toffRecords toffV toffVLeaves toffGItems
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
      simp only [mix, List.map_replicate, List.sum_replicate]
      by_cases h : u.config = c
      · rw [ite_eq_left (show (u.config.with ((1 / m : ℂ) • u.quantum)).config = c from h),
          ite_eq_left h, Config.with_quantum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
      · rw [ite_eq_right (show ¬ (u.config.with ((1 / m : ℂ) • u.quantum)).config = c from h),
          ite_eq_right h, smul_zero]


/-! ### Operands -/

variable (M) in
theorem stmt_prepState (env : Env) (st : PrepState) (band : Band)
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (.state st) (env.logicalFamily, env.frame.logical + env.eval band.lo,
      env.frame.logical + env.eval band.hi) = some ch)
    (t : TState width) (ht : t.seam = .idle) :
    stmt M env (.prepState st band) t =
      pureStep { t with quantum := ch (discardAncilla t.quantum) ⊗ₖ zeroState } := by
  simp only [stmt]
  rw [ht, hch]

theorem branch_conj_apply (env : Env) (band : Band)
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (u : TState width) :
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
  · simp only [hb, logicalOf, hP, ite_true]; rfl
  · simp only [Bool.not_eq_true] at hb
    simp only [hb]; rfl

theorem branch_conj_carries (env : Env) (band : Band)
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Carries (Kernel.branch env band (Kernel.conjBy P) (Kernel.relabel id))
      (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := by
  refine Kernel.branch_carries env band ?_ (carries_relabel_id _)
  intro c hc p hp; simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc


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

end FormalRV.Compile.Passes.Layout
