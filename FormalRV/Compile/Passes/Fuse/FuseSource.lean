import FormalRV.Compile.Passes.Fuse.FusionAlgebra
import FormalRV.Compile.Passes.HadamardDensity
import FormalRV.Compile.Passes.Select.SelectSound

/-!
# The fused patterns on the source side

A fused leaf means ppmc's seventeen leaves (`SelectSound.vLeaf`, `Select.fusedLeaves`).  This
module runs them: one `|Y+⟩` injection (`runBase_inject`), then three, into sixty-four branches
(`runBase_three`), each of which, its three ports reset, is `1/64 · CX ρ' CX†` for the `CX`
pattern (`cxBranches_clean`) and `1/64 · CZ ρ' CZ†` for the `CZ` pattern
(`czBranches_clean`); under the branch relation's wiring, with the ports' carriers killed, it
cleans to the same operator on the view (`cxBranches_view`, `czBranches_view`), every record
cell but the six unchanged (`injBranches_records`).  The algebra is `FusionAlgebra`'s.

`fusedH`'s forty-seven leaves (`H_t`, the `CX` pattern, `H_t`) run into `64³` branches
(`runBase_fusedH`), each cleaning to `1/64³ · CZ (view R) CZ†` (`hcxhBranches_view`).
`hadamard`'s fifteen leaves run into sixty-four (`runBase_had`), each cleaning to
`1/128 · √2H (view R) √2H†` (`hadBranches_view`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.WireView
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.Compile.SignedPauliMatrix (pauliBQ)
open FormalRV.Compile.CodeInterpretation (kindPauli)
open FormalRV.QParamQEC.Syntax (LFactor)

variable (dc lw k : Nat)

theorem collect_map_ok {α : Type*} (f : Step α) (g : State α → List (State α))
    (hf : ∀ s, f s = .ok (g s)) : ∀ L : List (State α), collect f L = .ok (L.flatMap g)
  | [] => rfl
  | s :: L => by simp [collect, hf s, collect_map_ok f g hf L]

theorem collect_single {α : Type*} (f : Step α) (s : State α) : collect f [s] = f s := by
  simp only [collect]
  cases f s <;> simp

theorem collect_flatMap {α : Type*} (h : Step α) (F : State α → List (State α)) :
    ∀ L : List (State α), collect h (L.flatMap F) = collect (fun x ↦ collect h (F x)) L
  | [] => rfl
  | x :: L => by
      rw [List.flatMap_cons]
      have hA : ∀ (A B : List (State α)), collect h (A ++ B) =
          match collect h A with
          | .error e => .error e
          | .ok out => match collect h B with
            | .error e => .error e
            | .ok rest => .ok (out ++ rest) := by
        intro A B
        induction A with
        | nil => simp only [List.nil_append, collect]; cases collect h B <;> rfl
        | cons y A ih =>
            simp only [List.cons_append, collect, ih]
            cases h y <;> cases collect h A <;> cases collect h B <;> simp
      rw [hA, collect_flatMap h F L]
      rfl

variable {dc lw k}

theorem vWords_append (ctx : VContext) (ops ops' : List Operand) (w w' : List Word)
    (h : vWords dc lw k ctx ops = some w) (h' : vWords dc lw k ctx ops' = some w') :
    vWords dc lw k ctx (ops ++ ops') = some (w ++ w') := by
  simp only [vWords, List.mapM_append] at *
  rw [h, h']
  rfl

theorem vWords_port (ctx : VContext) (a : GExpr) (kind : PKind) (hy : dc + ctx.eval a < lw) :
    vWords dc lw k ctx [.port a kind] = some [(kind, dc + ctx.eval a)] := by
  simp [vWords, vWord, hy]

/-- A branch of an injection: outcomes `x` of `ops ⊗ Z_a` into `ra`, `z` of `X_a` into `rb`. -/
noncomputable def injOut (P : Density lw) (y : Fin lw)
    (W : Fin (FormalRV.Compile.PreparationExecution.arity .yState) → Fin lw) (ra rb : Nat × CReg)
    (u : Bool) (s : State (Density lw)) (x z : Bool) : State (Density lw) :=
  { (s.write ra.2 ra.1 x).write rb.2 rb.1 z with
    quantum := frameIf P u (frameIf P z (frameIf P x
      (projHalf (wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix) z *
        (projHalf (P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix) x *
          prepW lw W (fun p ↦ FormalRV.Compile.PreparationExecution.ket .yState (bits.symm p))
            s.quantum *
          projHalf (P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix) x) *
        projHalf (wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix) z))) }

theorem product_append (w w' : List Word) : product lw (w ++ w') = product lw w * product lw w' := by
  simp [product, List.prod_append]

theorem product_port (kind : PKind) (y : Fin lw) :
    product lw [(kind, (y : Nat))] = wireOp lw y (pauliBQ (kindPauli kind)).toMatrix := by
  simp [product, signedMatrix_logicalWord]


theorem follow_single {α : Type*} (s : State α) (f : Step α) : follow (.ok [s]) f = f s := by
  simp only [follow, collect_single]

theorem collect_map {α : Type*} (f : Step α) (g : Bool → State α) (L : List Bool) :
    collect f (L.map g) = collect (fun x ↦ f x) (L.map g) := rfl

theorem condFrame_step (ctx : VContext) (ops : List Operand) (words : List Word)
    (hops : vWords dc lw k ctx ops = some words) (r : CReg) (i : Nat) (s : State (Density lw)) :
    (if s.records r i = true then vFrame dc lw k ops ctx s else pureStep s) =
      .ok [{ s with quantum := frameIf (product lw words) (s.records r i) s.quantum }] := by
  cases h : s.records r i <;> simp [vFrame, hops, frameIf, pureStep]

theorem follow_ok_eq {α : Type*} (L : List (State α)) (g : Step α) :
    follow (.ok L) g = collect g L := rfl

theorem collect_comp {α : Type*} (h : Step α) (φ : State α → State α) :
    ∀ L : List (State α), collect (fun s ↦ h (φ s)) L = collect h (L.map φ)
  | [] => rfl
  | s :: L => by simp only [collect, List.map_cons, collect_comp h φ L]

theorem frame_step (ctx : VContext) (ops : List Operand) (words : List Word)
    (hops : vWords dc lw k ctx ops = some words) (s : State (Density lw)) :
    vFrame dc lw k ops ctx s = .ok [{ s with quantum := frameIf (product lw words) true s.quantum }] := by
  simp [vFrame, hops, frameIf]

/-- **One injection, run.**  Its leaves, followed by `ls`, run `ls` on the four branches. -/
theorem runBase_inject (ctx : VContext) (ops : List Operand) (words : List Word) (a : GExpr)
    (ra rb : CSite) (u : Bool) (ls : List VLeaf)
    (hops : vWords dc lw k ctx ops = some words) (hy : dc + ctx.eval a + 1 ≤ lw)
    (hab : ¬ (rb.reg = ra.reg ∧ ctx.eval rb.idx = ctx.eval ra.idx)) (s : State (Density lw)) :
    runBase dc lw k ctx (injectLeaves ops a ra rb u ++ ls) s =
      collect (runBase dc lw k ctx ls) ([false, true].flatMap fun x ↦ [false, true].map fun z ↦
        injOut (product lw words) ⟨dc + ctx.eval a, by omega⟩
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a)
            (FormalRV.Compile.PreparationExecution.arity .yState) hy)
          (ctx.eval ra.idx, ra.reg) (ctx.eval rb.idx, rb.reg) u s x z) := by
  have hy' : dc + ctx.eval a < lw := by omega
  have hw1 : vWords dc lw k ctx (ops ++ [.port a .z]) =
      some (words ++ [(.z, dc + ctx.eval a)]) :=
    vWords_append ctx ops _ words _ hops (vWords_port ctx a .z hy')
  have hw2 := vWords_port (k := k) ctx a .x hy'
  have hcar : FormalRV.Compile.CanonicalPreparation.carrier dc lw .yState (ctx.eval a) =
      some ⟨_, FormalRV.Compile.CanonicalPreparation.partition lw (dc + ctx.eval a)
        (FormalRV.Compile.PreparationExecution.arity .yState) hy⟩ := by
    unfold FormalRV.Compile.CanonicalPreparation.carrier
    rw [dite_eq_left (show dc + ctx.eval a + FormalRV.Compile.PreparationExecution.arity .yState ≤ lw
      from hy)]
  have hP1 : product lw (words ++ [(.z, dc + ctx.eval a)]) =
      product lw words * wireOp lw ⟨dc + ctx.eval a, hy'⟩ (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [product_append]
    exact congrArg _ (product_port (lw := lw) .z ⟨dc + ctx.eval a, hy'⟩)
  have hP2 : product lw [(.x, dc + ctx.eval a)] =
      wireOp lw ⟨dc + ctx.eval a, hy'⟩ (FormalRV.BQCode.Pauli.X).toMatrix := by
    exact product_port (lw := lw) .x ⟨dc + ctx.eval a, hy'⟩
  have hab' : ¬ (ra.reg = rb.reg ∧ ctx.eval ra.idx = ctx.eval rb.idx) :=
    fun h ↦ hab ⟨h.1.symm, h.2.symm⟩
  cases u <;>
  simp only [injectLeaves, List.cons_append, List.nil_append, runBase, vBase, hcar, hw1, hw2,
    carrier_channel dc lw .yState (ctx.eval a) hy, ite_true, ite_false, Bool.false_eq_true,
    follow_single, sourceMeasurement,
    sourcePlan, follow_ok_eq, hP1, hP2, condFrame_step ctx ops words hops] <;>
  simp only [frame_step ctx ops words hops, follow_single, collect_comp, ← collect_flatMap] <;>
  congr 1 <;>
  simp [measuredState, State.write, injOut, hab', not_and_or.mp hab', frameIf]
theorem runBase_nil (ctx : VContext) : runBase dc lw k ctx [] = pureStep := rfl

theorem collect_pureStep {α : Type*} : ∀ L : List (State α), collect pureStep L = .ok L
  | [] => rfl
  | s :: L => by simp [collect, pureStep, collect_pureStep L]

/-- The branches of three injections, on the axes `P₁ P₂ P₃` with unconditional frames
`u₁ u₂ u₃`. -/
noncomputable def injBranches (P₁ P₂ P₃ : Density lw) (u₁ u₂ u₃ : Bool) (y₀ y₁ y₂ : Fin lw)
    (W₀ W₁ W₂ : Fin (FormalRV.Compile.PreparationExecution.arity .yState) → Fin lw)
    (r : Fin 6 → Nat × CReg) (s : State (Density lw)) : List (State (Density lw)) :=
  ([false, true].flatMap fun x₀ ↦ [false, true].map fun z₀ ↦
      injOut P₁ y₀ W₀ (r 0) (r 1) u₁ s x₀ z₀).flatMap fun s₁ ↦
    ([false, true].flatMap fun x₁ ↦ [false, true].map fun z₁ ↦
      injOut P₂ y₁ W₁ (r 2) (r 3) u₂ s₁ x₁ z₁).flatMap fun s₂ ↦
    [false, true].flatMap fun x₂ ↦ [false, true].map fun z₂ ↦
      injOut P₃ y₂ W₂ (r 4) (r 5) u₃ s₂ x₂ z₂

/-- **Three injections, run**: their sixty-four branches. -/
theorem runBase_three (ctx : VContext) (ops₁ ops₂ ops₃ : List Operand) (u₁ u₂ u₃ : Bool)
    (a₀ a₁ a₂ : GExpr) (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) (w₁ w₂ w₃ : List Word)
    (h₁w : vWords dc lw k ctx ops₁ = some w₁) (h₂w : vWords dc lw k ctx ops₂ = some w₂)
    (h₃w : vWords dc lw k ctx ops₃ = some w₃)
    (h₀ : dc + ctx.eval a₀ + 1 ≤ lw) (h₁ : dc + ctx.eval a₁ + 1 ≤ lw)
    (h₂ : dc + ctx.eval a₂ + 1 ≤ lw)
    (h01 : ¬ (r₁.reg = r₀.reg ∧ ctx.eval r₁.idx = ctx.eval r₀.idx))
    (h23 : ¬ (r₃.reg = r₂.reg ∧ ctx.eval r₃.idx = ctx.eval r₂.idx))
    (h45 : ¬ (r₅.reg = r₄.reg ∧ ctx.eval r₅.idx = ctx.eval r₄.idx)) (s : State (Density lw)) :
    runBase dc lw k ctx (injectLeaves ops₁ a₀ r₀ r₁ u₁ ++
        (injectLeaves ops₂ a₁ r₂ r₃ u₂ ++ injectLeaves ops₃ a₂ r₄ r₅ u₃)) s =
      .ok (injBranches (product lw w₁) (product lw w₂) (product lw w₃) u₁ u₂ u₃
        ⟨dc + ctx.eval a₀, by omega⟩ ⟨dc + ctx.eval a₁, by omega⟩ ⟨dc + ctx.eval a₂, by omega⟩
        (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₀) _ h₀)
        (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₁) _ h₁)
        (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₂) _ h₂)
        ![(ctx.eval r₀.idx, r₀.reg), (ctx.eval r₁.idx, r₁.reg), (ctx.eval r₂.idx, r₂.reg),
          (ctx.eval r₃.idx, r₃.reg), (ctx.eval r₄.idx, r₄.reg), (ctx.eval r₅.idx, r₅.reg)] s) := by
  have e3 : ∀ s₂, runBase dc lw k ctx (injectLeaves ops₃ a₂ r₄ r₅ u₃) s₂ =
      .ok ([false, true].flatMap fun x₂ ↦ [false, true].map fun z₂ ↦
        injOut (product lw w₃) ⟨dc + ctx.eval a₂, by omega⟩
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₂) _ h₂)
          (ctx.eval r₄.idx, r₄.reg) (ctx.eval r₅.idx, r₅.reg) u₃ s₂ x₂ z₂) := fun s₂ ↦ by
    have := runBase_inject ctx ops₃ w₃ a₂ r₄ r₅ u₃ [] h₃w h₂ h45 s₂
    rw [List.append_nil] at this
    rw [this, runBase_nil, collect_pureStep]
  have e2 : ∀ s₁, runBase dc lw k ctx
      (injectLeaves ops₂ a₁ r₂ r₃ u₂ ++ injectLeaves ops₃ a₂ r₄ r₅ u₃) s₁ =
      collect (runBase dc lw k ctx (injectLeaves ops₃ a₂ r₄ r₅ u₃))
        ([false, true].flatMap fun x₁ ↦ [false, true].map fun z₁ ↦
          injOut (product lw w₂) ⟨dc + ctx.eval a₁, by omega⟩
            (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₁) _ h₁)
            (ctx.eval r₂.idx, r₂.reg) (ctx.eval r₃.idx, r₃.reg) u₂ s₁ x₁ z₁) := fun s₁ ↦
    runBase_inject ctx ops₂ w₂ a₁ r₂ r₃ u₂ _ h₂w h₁ h23 s₁
  rw [runBase_inject ctx ops₁ w₁ a₀ r₀ r₁ u₁ _ h₁w h₀ h01 s,
    show runBase dc lw k ctx
      (injectLeaves ops₂ a₁ r₂ r₃ u₂ ++ injectLeaves ops₃ a₂ r₄ r₅ u₃) = _
      from funext e2, ← collect_flatMap, collect_map_ok _ _ e3, injBranches, List.flatMap_assoc]
  rfl

theorem injOut_quantum {P : Density lw} {y : Fin lw} (hP : P * P = 1) (hPh : Pᴴ = P)
    (hPy : OffWire lw y P) (W : Fin (FormalRV.Compile.PreparationExecution.arity .yState) → Fin lw)
    (ra rb : Nat × CReg) (u : Bool) (s : State (Density lw)) (x z : Bool) :
    (injOut P y W ra rb u s x z).quantum = injStep P y (W : Fin 1 → Fin lw) x z u s.quantum := by
  simp only [injOut]
  rw [frames_injK hP hPh hPy]
  rfl

theorem injOut_records (P : Density lw) (y : Fin lw)
    (W : Fin (FormalRV.Compile.PreparationExecution.arity .yState) → Fin lw)
    (ra rb : Nat × CReg) (u : Bool) (s : State (Density lw)) (x z : Bool) (reg : CReg) (i : Nat)
    (h : (i, reg) ≠ ra ∧ (i, reg) ≠ rb) :
    (injOut P y W ra rb u s x z).records reg i = s.records reg i := by
  obtain ⟨ha, hb⟩ := h
  simp only [injOut, State.write]
  rw [ite_eq_right (fun h' ↦ hb (Prod.ext h'.2 h'.1)), ite_eq_right (fun h' ↦ ha (Prod.ext h'.2 h'.1))]

theorem mem_quad {α : Type*} (F : Bool → Bool → α) (a : α) :
    a ∈ ([false, true].flatMap fun x ↦ [false, true].map fun z ↦ F x z) ↔ ∃ x z, F x z = a := by
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, -, z, -, h⟩; exact ⟨x, z, h⟩
  · rintro ⟨x, z, h⟩
    exact ⟨x, by cases x <;> simp, z, by cases z <;> simp, h⟩

/-- **Every branch of the CX pattern, its ports reset, is `1/64 · CX ρ' CX†`.** -/
theorem cxBranches_clean {A B : Density lw} (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B)
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) {y₀ y₁ y₂ : Fin lw} (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂)
    (h12 : y₁ ≠ y₂) (hA0 : OffWire lw y₀ A) (hA1 : OffWire lw y₁ A) (hA2 : OffWire lw y₂ A)
    (hB0 : OffWire lw y₀ B) (hB1 : OffWire lw y₁ B) (hB2 : OffWire lw y₂ B)
    {W₀ W₁ W₂ : Fin 1 → Fin lw} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁) (hW₂ : W₂ 0 = y₂) (r : Fin 6 → Nat × CReg)
    (s : State (Density lw)) :
    ∀ s' ∈ injBranches (A * B) A B false true true y₀ y₁ y₂ W₀ W₁ W₂ r s,
      reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ s'.quantum)) =
        (1 / 64 : ℂ) • ((eigP A + eigM A * B) * reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ s.quantum)) *
          (eigP A + eigM A * B)ᴴ) := by
  have hABAB : A * B * (A * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hAB, Matrix.mul_assoc, hB, Matrix.mul_one, hA]
  have hABh : (A * B)ᴴ = A * B := by rw [Matrix.conjTranspose_mul, hAh, hBh, hAB]
  intro s' hs'
  unfold injBranches at hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨s₁, hs₁, hs'⟩ := hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨s₂, hs₂, hs'⟩ := hs'
  rw [mem_quad] at hs₁ hs₂ hs'
  obtain ⟨x₂, z₂, rfl⟩ := hs'
  obtain ⟨x₁, z₁, rfl⟩ := hs₂
  obtain ⟨x₀, z₀, rfl⟩ := hs₁
  rw [injOut_quantum hB hBh hB2 W₂, injOut_quantum hA hAh hA1 W₁, injOut_quantum hABAB hABh
    (OffWire.mul hA0 hB0) W₀]
  exact three_injections hA hB hAB h01 h02 h12 hA0 hA1 hA2 hB0 hB1 hB2 hW₀ hW₁ hW₂ x₀ z₀ x₁ z₁ x₂ z₂
    s.quantum

/-- **The CX pattern under the branch relation**: if the source state cleans to the view of `R`,
every branch, with the ports' carriers killed, cleans to `1/64 · CX (view R) CX†`. -/
theorem cxBranches_view {A B : Density lw} (hA : A * A = 1) (hB : B * B = 1)
    (hAB : B * A = A * B) (hAh : Aᴴ = A) (hBh : Bᴴ = B) {y₀ y₁ y₂ : Fin lw} (h01 : y₀ ≠ y₁)
    (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂) (hA0 : OffWire lw y₀ A) (hA1 : OffWire lw y₁ A)
    (hA2 : OffWire lw y₂ A) (hB0 : OffWire lw y₀ B) (hB1 : OffWire lw y₁ B)
    (hB2 : OffWire lw y₂ B) {W₀ W₁ W₂ : Fin 1 → Fin lw} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁)
    (hW₂ : W₂ 0 = y₂) (r : Fin 6 → Nat × CReg) {ω : Wiring lw lw}
    (hAd : ∀ w, ¬ ω.Live w → OffWire lw w A) (hBd : ∀ w, ¬ ω.Live w → OffWire lw w B)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) :
    ∀ s' ∈ injBranches (A * B) A B false true true y₀ y₁ y₂ W₀ W₁ W₂ r s,
      (ω.killSrcs [y₀, y₁, y₂]).clean s'.quantum =
        (1 / 64 : ℂ) • ((eigP A + eigM A * B) * (ω.killSrcs [y₀, y₁, y₂]).view R *
          (eigP A + eigM A * B)ᴴ) := by
  intro s' hs'
  have hCX : ∀ w, ¬ ω.Live w → OffWire lw w (eigP A + eigM A * B) := fun w hw ↦
    OffWire.add (offWire_eigP (hAd w hw)) (OffWire.mul (offWire_eigM (hAd w hw)) (hBd w hw))
  rw [Wiring.clean_killSrcs]
  change ω.clean (reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ s'.quantum))) = _
  rw [cxBranches_clean hA hB hAB hAh hBh h01 h02 h12 hA0 hA1 hA2 hB0 hB1 hB2 hW₀ hW₁ hW₂ r s s' hs',
    Wiring.clean_smul, ω.clean_conj hCX (fun w hw ↦ OffWire.conjTranspose (hCX w hw))]
  exact congrArg (fun X ↦ (1 / 64 : ℂ) • ((eigP A + eigM A * B) * X * (eigP A + eigM A * B)ᴴ))
    (ω.clean_resets_view [y₀, y₁, y₂] hq)

/-- **Every branch of the CZ pattern, its ports reset, is `1/64 · CX ρ' CX†`.** -/
theorem czBranches_clean {A B : Density lw} (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B)
    (hAh : Aᴴ = A) (hBh : Bᴴ = B) {y₀ y₁ y₂ : Fin lw} (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂)
    (h12 : y₁ ≠ y₂) (hA0 : OffWire lw y₀ A) (hA1 : OffWire lw y₁ A) (hA2 : OffWire lw y₂ A)
    (hB0 : OffWire lw y₀ B) (hB1 : OffWire lw y₁ B) (hB2 : OffWire lw y₂ B)
    {W₀ W₁ W₂ : Fin 1 → Fin lw} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁) (hW₂ : W₂ 0 = y₂) (r : Fin 6 → Nat × CReg)
    (s : State (Density lw)) :
    ∀ s' ∈ injBranches A B (A * B) true true false y₀ y₁ y₂ W₀ W₁ W₂ r s,
      reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ s'.quantum)) =
        (1 / 64 : ℂ) • ((eigP A + eigM A * B) * reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ s.quantum)) *
          (eigP A + eigM A * B)ᴴ) := by
  have hABAB : A * B * (A * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hAB, Matrix.mul_assoc, hB, Matrix.mul_one, hA]
  have hABh : (A * B)ᴴ = A * B := by rw [Matrix.conjTranspose_mul, hAh, hBh, hAB]
  intro s' hs'
  unfold injBranches at hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨s₁, hs₁, hs'⟩ := hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨s₂, hs₂, hs'⟩ := hs'
  rw [mem_quad] at hs₁ hs₂ hs'
  obtain ⟨x₂, z₂, rfl⟩ := hs'
  obtain ⟨x₁, z₁, rfl⟩ := hs₂
  obtain ⟨x₀, z₀, rfl⟩ := hs₁
  rw [injOut_quantum hABAB hABh (OffWire.mul hA2 hB2) W₂, injOut_quantum hB hBh hB1 W₁,
    injOut_quantum hA hAh hA0 W₀]
  exact three_injections_cz hA hB hAB h01 h02 h12 hA0 hA1 hA2 hB0 hB1 hB2 hW₀ hW₁ hW₂ x₀ z₀ x₁ z₁
    x₂ z₂ s.quantum

/-- **The CZ pattern under the branch relation**: if the source state cleans to the view of `R`,
every branch, with the ports' carriers killed, cleans to `1/64 · CX (view R) CX†`. -/
theorem czBranches_view {A B : Density lw} (hA : A * A = 1) (hB : B * B = 1)
    (hAB : B * A = A * B) (hAh : Aᴴ = A) (hBh : Bᴴ = B) {y₀ y₁ y₂ : Fin lw} (h01 : y₀ ≠ y₁)
    (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂) (hA0 : OffWire lw y₀ A) (hA1 : OffWire lw y₁ A)
    (hA2 : OffWire lw y₂ A) (hB0 : OffWire lw y₀ B) (hB1 : OffWire lw y₁ B)
    (hB2 : OffWire lw y₂ B) {W₀ W₁ W₂ : Fin 1 → Fin lw} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁)
    (hW₂ : W₂ 0 = y₂) (r : Fin 6 → Nat × CReg) {ω : Wiring lw lw}
    (hAd : ∀ w, ¬ ω.Live w → OffWire lw w A) (hBd : ∀ w, ¬ ω.Live w → OffWire lw w B)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) :
    ∀ s' ∈ injBranches A B (A * B) true true false y₀ y₁ y₂ W₀ W₁ W₂ r s,
      (ω.killSrcs [y₀, y₁, y₂]).clean s'.quantum =
        (1 / 64 : ℂ) • ((eigP A + eigM A * B) * (ω.killSrcs [y₀, y₁, y₂]).view R *
          (eigP A + eigM A * B)ᴴ) := by
  intro s' hs'
  have hCX : ∀ w, ¬ ω.Live w → OffWire lw w (eigP A + eigM A * B) := fun w hw ↦
    OffWire.add (offWire_eigP (hAd w hw)) (OffWire.mul (offWire_eigM (hAd w hw)) (hBd w hw))
  rw [Wiring.clean_killSrcs]
  change ω.clean (reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ s'.quantum))) = _
  rw [czBranches_clean hA hB hAB hAh hBh h01 h02 h12 hA0 hA1 hA2 hB0 hB1 hB2 hW₀ hW₁ hW₂ r s s' hs',
    Wiring.clean_smul, ω.clean_conj hCX (fun w hw ↦ OffWire.conjTranspose (hCX w hw))]
  exact congrArg (fun X ↦ (1 / 64 : ℂ) • ((eigP A + eigM A * B) * X * (eigP A + eigM A * B)ᴴ))
    (ω.clean_resets_view [y₀, y₁, y₂] hq)

theorem injBranches_length (P₁ P₂ P₃ : Density lw) (u₁ u₂ u₃ : Bool) (y₀ y₁ y₂ : Fin lw)
    (W₀ W₁ W₂ : Fin (FormalRV.Compile.PreparationExecution.arity .yState) → Fin lw)
    (r : Fin 6 → Nat × CReg) (s : State (Density lw)) :
    (injBranches P₁ P₂ P₃ u₁ u₂ u₃ y₀ y₁ y₂ W₀ W₁ W₂ r s).length = 64 := by
  simp [injBranches]

/-- Every record cell but the six keeps its value on every branch. -/
theorem injBranches_records (P₁ P₂ P₃ : Density lw) (u₁ u₂ u₃ : Bool) (y₀ y₁ y₂ : Fin lw)
    (W₀ W₁ W₂ : Fin (FormalRV.Compile.PreparationExecution.arity .yState) → Fin lw)
    (r : Fin 6 → Nat × CReg) (s : State (Density lw)) (reg : CReg) (i : Nat)
    (hi : ∀ j, (i, reg) ≠ r j) :
    ∀ s' ∈ injBranches P₁ P₂ P₃ u₁ u₂ u₃ y₀ y₁ y₂ W₀ W₁ W₂ r s,
      s'.records reg i = s.records reg i := by
  intro s' hs'
  rw [injBranches, List.mem_flatMap] at hs'
  obtain ⟨s₁, hs₁, hs'⟩ := hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨s₂, hs₂, hs'⟩ := hs'
  rw [mem_quad] at hs₁ hs₂ hs'
  obtain ⟨x₂, z₂, rfl⟩ := hs'
  obtain ⟨x₁, z₁, rfl⟩ := hs₂
  obtain ⟨x₀, z₀, rfl⟩ := hs₁
  rw [injOut_records _ _ _ _ _ _ _ _ _ _ _ ⟨hi 4, hi 5⟩, injOut_records _ _ _ _ _ _ _ _ _ _ _
    ⟨hi 2, hi 3⟩, injOut_records _ _ _ _ _ _ _ _ _ _ _ ⟨hi 0, hi 1⟩]

theorem product_pair (w w' : Word) : product lw [w, w'] = product lw [w] * product lw [w'] := by
  simp [product]

/-! ## `H CX H` (`fuse-hcxh`)

The fused leaf `fusedH c t h₁ p h₂` means forty-seven leaves: three injections on `Z_t`, `X_t`,
`Z_t` (ppmc's `H`), the `CX` pattern on `(c, X_t)`, the three again.  They run into
`64³` branches (`runBase_fusedH`); under the branch relation each block cleans to the view of
its phase operator's conjugation (`injBranches_view`), and the three together to
`1/64³ · CZ (view R) CZ†` (`hcxhBranches_view`): `FusionAlgebra.injections_h` and `h_cx_h`. -/

/-- **Three injections, then more leaves.** -/
theorem runBase_three_then (ctx : VContext) (ops₁ ops₂ ops₃ : List Operand) (u₁ u₂ u₃ : Bool)
    (a₀ a₁ a₂ : GExpr) (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) (w₁ w₂ w₃ : List Word)
    (h₁w : vWords dc lw k ctx ops₁ = some w₁) (h₂w : vWords dc lw k ctx ops₂ = some w₂)
    (h₃w : vWords dc lw k ctx ops₃ = some w₃)
    (h₀ : dc + ctx.eval a₀ + 1 ≤ lw) (h₁ : dc + ctx.eval a₁ + 1 ≤ lw)
    (h₂ : dc + ctx.eval a₂ + 1 ≤ lw)
    (h01 : ¬ (r₁.reg = r₀.reg ∧ ctx.eval r₁.idx = ctx.eval r₀.idx))
    (h23 : ¬ (r₃.reg = r₂.reg ∧ ctx.eval r₃.idx = ctx.eval r₂.idx))
    (h45 : ¬ (r₅.reg = r₄.reg ∧ ctx.eval r₅.idx = ctx.eval r₄.idx)) (ls : List VLeaf)
    (s : State (Density lw)) :
    runBase dc lw k ctx (injectLeaves ops₁ a₀ r₀ r₁ u₁ ++
        (injectLeaves ops₂ a₁ r₂ r₃ u₂ ++ (injectLeaves ops₃ a₂ r₄ r₅ u₃ ++ ls))) s =
      collect (runBase dc lw k ctx ls)
        (injBranches (product lw w₁) (product lw w₂) (product lw w₃) u₁ u₂ u₃
          ⟨dc + ctx.eval a₀, by omega⟩ ⟨dc + ctx.eval a₁, by omega⟩ ⟨dc + ctx.eval a₂, by omega⟩
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₀) _ h₀)
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₁) _ h₁)
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₂) _ h₂)
          ![(ctx.eval r₀.idx, r₀.reg), (ctx.eval r₁.idx, r₁.reg), (ctx.eval r₂.idx, r₂.reg),
            (ctx.eval r₃.idx, r₃.reg), (ctx.eval r₄.idx, r₄.reg), (ctx.eval r₅.idx, r₅.reg)] s) := by
  have e3 : ∀ s₂, runBase dc lw k ctx (injectLeaves ops₃ a₂ r₄ r₅ u₃ ++ ls) s₂ =
      collect (runBase dc lw k ctx ls) ([false, true].flatMap fun x₂ ↦ [false, true].map fun z₂ ↦
        injOut (product lw w₃) ⟨dc + ctx.eval a₂, by omega⟩
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₂) _ h₂)
          (ctx.eval r₄.idx, r₄.reg) (ctx.eval r₅.idx, r₅.reg) u₃ s₂ x₂ z₂) := fun s₂ ↦
    runBase_inject ctx ops₃ w₃ a₂ r₄ r₅ u₃ ls h₃w h₂ h45 s₂
  have e2 : ∀ s₁, runBase dc lw k ctx
      (injectLeaves ops₂ a₁ r₂ r₃ u₂ ++ (injectLeaves ops₃ a₂ r₄ r₅ u₃ ++ ls)) s₁ =
      collect (runBase dc lw k ctx (injectLeaves ops₃ a₂ r₄ r₅ u₃ ++ ls))
        ([false, true].flatMap fun x₁ ↦ [false, true].map fun z₁ ↦
          injOut (product lw w₂) ⟨dc + ctx.eval a₁, by omega⟩
            (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a₁) _ h₁)
            (ctx.eval r₂.idx, r₂.reg) (ctx.eval r₃.idx, r₃.reg) u₂ s₁ x₁ z₁) := fun s₁ ↦
    runBase_inject ctx ops₂ w₂ a₁ r₂ r₃ u₂ _ h₂w h₁ h23 s₁
  rw [runBase_inject ctx ops₁ w₁ a₀ r₀ r₁ u₁ _ h₁w h₀ h01 s,
    show runBase dc lw k ctx
      (injectLeaves ops₂ a₁ r₂ r₃ u₂ ++ (injectLeaves ops₃ a₂ r₄ r₅ u₃ ++ ls)) = _
      from funext e2, ← collect_flatMap,
    show runBase dc lw k ctx (injectLeaves ops₃ a₂ r₄ r₅ u₃ ++ ls) = _ from funext e3,
    ← collect_flatMap, injBranches, List.flatMap_assoc]
  rfl

theorem injBranches_mem {P₁ P₂ P₃ : Density lw} {u₁ u₂ u₃ : Bool} {y₀ y₁ y₂ : Fin lw}
    {W₀ W₁ W₂ : Fin (FormalRV.Compile.PreparationExecution.arity .yState) → Fin lw}
    {r : Fin 6 → Nat × CReg} {s s' : State (Density lw)}
    (h : s' ∈ injBranches P₁ P₂ P₃ u₁ u₂ u₃ y₀ y₁ y₂ W₀ W₁ W₂ r s) :
    ∃ x₀ z₀ x₁ z₁ x₂ z₂, s' = injOut P₃ y₂ W₂ (r 4) (r 5) u₃
      (injOut P₂ y₁ W₁ (r 2) (r 3) u₂ (injOut P₁ y₀ W₀ (r 0) (r 1) u₁ s x₀ z₀) x₁ z₁) x₂ z₂ := by
  rw [injBranches, List.mem_flatMap] at h
  obtain ⟨s₁, hs₁, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨s₂, hs₂, h⟩ := h
  rw [mem_quad] at hs₁ hs₂ h
  obtain ⟨x₂, z₂, rfl⟩ := h
  obtain ⟨x₁, z₁, rfl⟩ := hs₂
  obtain ⟨x₀, z₀, rfl⟩ := hs₁
  exact ⟨x₀, z₀, x₁, z₁, x₂, z₂, rfl⟩

/-- **Three injections under the branch relation**, on any three involutions off the ports: if
the source state cleans to the view of `R`, every branch, with the ports' carriers killed,
cleans to the view of `1/64 · Q R Q†`, `Q` the injections' phase operator, when `Q` passes
through the view. -/
theorem injBranches_view {P₁ P₂ P₃ : Density lw} (h₁ : P₁ * P₁ = 1) (h₂ : P₂ * P₂ = 1)
    (h₃ : P₃ * P₃ = 1) (h₁h : P₁ᴴ = P₁) (h₂h : P₂ᴴ = P₂) (h₃h : P₃ᴴ = P₃) {y₀ y₁ y₂ : Fin lw}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (hoff : ∀ y ∈ [y₀, y₁, y₂], OffWire lw y P₁ ∧ OffWire lw y P₂ ∧ OffWire lw y P₃)
    {W₀ W₁ W₂ : Fin 1 → Fin lw} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁) (hW₂ : W₂ 0 = y₂)
    (u₁ u₂ u₃ : Bool) (r : Fin 6 → Nat × CReg) {ω : Wiring lw lw}
    (hd : ∀ w, ¬ ω.Live w → OffWire lw w P₁ ∧ OffWire lw w P₂ ∧ OffWire lw w P₃)
    (hlift : (ω.killSrcs [y₀, y₁, y₂]).Lifts (injQ P₃ u₃ * (injQ P₂ u₂ * injQ P₁ u₁))
      (injQ P₃ u₃ * (injQ P₂ u₂ * injQ P₁ u₁)))
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) :
    ∀ s' ∈ injBranches P₁ P₂ P₃ u₁ u₂ u₃ y₀ y₁ y₂ W₀ W₁ W₂ r s,
      (ω.killSrcs [y₀, y₁, y₂]).clean s'.quantum = (ω.killSrcs [y₀, y₁, y₂]).view
        ((1 / 64 : ℂ) • ((injQ P₃ u₃ * (injQ P₂ u₂ * injQ P₁ u₁)) * R *
          (injQ P₃ u₃ * (injQ P₂ u₂ * injQ P₁ u₁))ᴴ)) := by
  intro s' hs'
  obtain ⟨x₀, z₀, x₁, z₁, x₂, z₂, rfl⟩ := injBranches_mem hs'
  obtain ⟨h₁0, h₂0, h₃0⟩ := hoff y₀ (by simp)
  obtain ⟨h₁1, h₂1, h₃1⟩ := hoff y₁ (by simp)
  obtain ⟨h₁2, h₂2, h₃2⟩ := hoff y₂ (by simp)
  have hQ : ∀ w, ¬ ω.Live w → OffWire lw w (injQ P₃ u₃ * (injQ P₂ u₂ * injQ P₁ u₁)) :=
    fun w hw ↦ OffWire.mul (offWire_Q w (hd w hw).2.2 _)
      (OffWire.mul (offWire_Q w (hd w hw).2.1 _) (offWire_Q w (hd w hw).1 _))
  rw [injOut_quantum h₃ h₃h h₃2 W₂, injOut_quantum h₂ h₂h h₂1 W₁, injOut_quantum h₁ h₁h h₁0 W₀,
    Wiring.clean_killSrcs]
  change ω.clean (reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ _))) = _
  rw [List.foldr_nil, three_injections_gen h₁ h₂ h₃ h01 h02 h12 h₁0 h₁1 h₁2 h₂0 h₂1 h₂2 h₃0 h₃1 h₃2 hW₀ hW₁ hW₂,
    Wiring.clean_smul, ω.clean_conj hQ (fun w hw ↦ OffWire.conjTranspose (hQ w hw)),
    show ω.clean (reset0 lw y₀ (reset0 lw y₁ (reset0 lw y₂ s.quantum))) = _
      from ω.clean_resets_view [y₀, y₁, y₂] hq,
    Wiring.view_smul, (ω.killSrcs _).lifts_conj hlift ((ω.killSrcs _).lifts_conjTranspose hlift)]

theorem _root_.FormalRV.Compile.Passes.WireView.Wiring.killSrcs_append {m m2 : Nat}
    (ω : Wiring m m2) (a b : List (Fin m)) :
    ω.killSrcs (a ++ b) = (ω.killSrcs b).killSrcs a := by
  simp only [Wiring.killSrcs, List.foldr_append]

theorem length_flatMap_const {α β : Type*} (L : List α) (F : α → List β) (n : Nat)
    (h : ∀ a ∈ L, (F a).length = n) : (L.flatMap F).length = L.length * n := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.flatMap_cons, List.length_append, h a (by simp),
        ih (fun b hb ↦ h b (by simp [hb])), List.length_cons]
      ring

theorem lifts_eigP {ω : Wiring lw lw} {A2 A : Density lw}
    (h : ω.Lifts A2 A) : ω.Lifts (eigP A2) (eigP A) := by
  unfold eigP
  exact ω.lifts_smul _ (ω.lifts_add ω.lifts_one h)

theorem lifts_eigM {ω : Wiring lw lw} {A2 A : Density lw}
    (h : ω.Lifts A2 A) : ω.Lifts (eigM A2) (eigM A) := by
  unfold eigM
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ A2, ← neg_one_smul ℂ A]
  exact ω.lifts_smul _ (ω.lifts_add ω.lifts_one (ω.lifts_smul _ h))

theorem hMat_herm : hMatᴴ = hMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hMat]

/-- ppmc's `H` on the wire `w`: its three quarters' phase operator. -/
noncomputable abbrev hQ (w : Fin lw) : Density lw :=
  injQ (wireOp lw w (FormalRV.BQCode.Pauli.Z).toMatrix) false *
    (injQ (wireOp lw w (FormalRV.BQCode.Pauli.X).toMatrix) false *
      injQ (wireOp lw w (FormalRV.BQCode.Pauli.Z).toMatrix) false)

/-- `Π₊(A) + Π₋(A) P_w`: the `CX` (`P = X`) or the `CZ` (`P = Z`) from `A` onto `w`. -/
noncomputable abbrev ctrlOp (A : Density lw) (w : Fin lw) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Density lw :=
  eigP A + eigM A * wireOp lw w U

/-- **`H CX H` on densities**: the three blocks' conjugations, `H`, the `CX`, `H`, each with its
`1/64`, are `1/64³ · CZ R CZ†`. -/
theorem hcxh_conj {A : Density lw} {w : Fin lw} (hA : OffWire lw w A) (R : Density lw) :
    (1 / 64 : ℂ) • (hQ w * ((1 / 64 : ℂ) • (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix *
        ((1 / 64 : ℂ) • (hQ w * R * (hQ w)ᴴ)) * (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ)) *
      (hQ w)ᴴ) =
    (1 / 262144 : ℂ) • (ctrlOp A w (FormalRV.BQCode.Pauli.Z).toMatrix * R *
      (ctrlOp A w (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ) := by
  have hH : (wireOp lw w hMat)ᴴ = wireOp lw w hMat := by
    rw [wireOp_conjTranspose, hMat_herm]
  have key : wireOp lw w hMat * (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix *
      (wireOp lw w hMat * R * wireOp lw w hMat) *
      (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ) * wireOp lw w hMat =
      (4 : ℂ) • (ctrlOp A w (FormalRV.BQCode.Pauli.Z).toMatrix * R *
        (ctrlOp A w (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ) := by
    have e : wireOp lw w hMat * (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix *
        (wireOp lw w hMat * R * wireOp lw w hMat) *
        (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ) * wireOp lw w hMat =
        (wireOp lw w hMat * (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix * wireOp lw w hMat)) *
          R * (wireOp lw w hMat *
            (ctrlOp A w (FormalRV.BQCode.Pauli.X).toMatrix * wireOp lw w hMat))ᴴ := by
      simp only [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]
    rw [e, h_cx_h hA, Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [hQ, injections_h]
  simp only [Matrix.conjTranspose_smul, hH, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [key, smul_smul]
  congr 1
  simp only [star_div₀, star_add, star_one, Complex.star_def, Complex.conj_I, Complex.conj_ofNat]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four]
  norm_num

set_option maxHeartbeats 1000000 in
/-- **`H CX H` under the branch relation**: after ppmc's `H_t`, the `CX` pattern on `(c, X_t)`
and `H_t` again, every branch, with the nine ports' carriers killed, cleans to
`1/64³ · CZ (view R) CZ†`, `CZ` being `Π₊(Z_c) + Π₋(Z_c) Z_t`. -/
theorem hcxhBranches_view {yc yt : Fin lw} (hct : yc ≠ yt)
    {y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ : Fin lw}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂) (h34 : y₃ ≠ y₄) (h35 : y₃ ≠ y₅)
    (h45 : y₄ ≠ y₅) (h67 : y₆ ≠ y₇) (h68 : y₆ ≠ y₈) (h78 : y₇ ≠ y₈)
    (hy : ∀ y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈], yc ≠ y ∧ yt ≠ y)
    {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ W₈ : Fin 1 → Fin lw} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁)
    (hW₂ : W₂ 0 = y₂) (hW₃ : W₃ 0 = y₃) (hW₄ : W₄ 0 = y₄) (hW₅ : W₅ 0 = y₅) (hW₆ : W₆ 0 = y₆)
    (hW₇ : W₇ 0 = y₇) (hW₈ : W₈ 0 = y₈) (r₁ r₂ r₃ : Fin 6 → Nat × CReg) {ω : Wiring lw lw}
    (hωc : ω.src yc = some yc) (hωt : ω.src yt = some yt)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) :
    ∀ s' ∈ (injBranches (wireOp lw yt (FormalRV.BQCode.Pauli.Z).toMatrix)
        (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix)
        (wireOp lw yt (FormalRV.BQCode.Pauli.Z).toMatrix)
        false false false y₀ y₁ y₂ W₀ W₁ W₂ r₁ s).flatMap fun s₁ ↦
      (injBranches (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
          wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix)
        (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix)
        (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix)
        false true true y₃ y₄ y₅ W₃ W₄ W₅ r₂ s₁).flatMap fun s₂ ↦
      injBranches (wireOp lw yt (FormalRV.BQCode.Pauli.Z).toMatrix)
        (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix)
        (wireOp lw yt (FormalRV.BQCode.Pauli.Z).toMatrix)
        false false false y₆ y₇ y₈ W₆ W₇ W₈ r₃ s₂,
      (ω.killSrcs [y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂]).clean s'.quantum =
        (1 / 262144 : ℂ) •
          (ctrlOp (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) yt
              (FormalRV.BQCode.Pauli.Z).toMatrix *
            (ω.killSrcs [y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂]).view R *
            (ctrlOp (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) yt
              (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ) := by
  intro s' hs'
  obtain ⟨s₁, hs₁, hs'⟩ := List.mem_flatMap.mp hs'
  obtain ⟨s₂, hs₂, hs₃⟩ := List.mem_flatMap.mp hs'
  have hZsq := wireOp_pauliZ_sq yt
  have hXsq := wireOp_pauliX_sq yt
  have hAsq := wireOp_pauliZ_sq yc
  have hZh := wireOp_pauliZ_herm yt
  have hXh := wireOp_pauliX_herm yt
  have hAh := wireOp_pauliZ_herm yc
  have hAX : wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix *
      wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix =
      wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
        wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix :=
    WireView.wireOp_comm (Ne.symm hct) _ _
  have hAXsq : wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
      wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix *
      (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
        wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wireOp lw yt _), hAX, Matrix.mul_assoc, hXsq,
      Matrix.mul_one, hAsq]
  have hAXh : (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
      wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ =
      wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
        wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix := by
    rw [Matrix.conjTranspose_mul, hAh, hXh, hAX]
  have hyc : ∀ y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈], yc ≠ y := fun y h ↦ (hy y h).1
  have hyt : ∀ y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈], yt ≠ y := fun y h ↦ (hy y h).2
  have hkeep : ∀ (ω' : Wiring lw lw) (ws : List (Fin lw)) (v : Fin lw), ω'.src v = some v →
      v ∉ ws → (ω'.killSrcs ws).src v = some v := by
    intro ω' ws v hv hn
    rw [Wiring.killSrcs_src, hv]
    simp [hn]
  have hnot : ∀ (v : Fin lw), (∀ y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈], v ≠ y) →
      v ∉ [y₀, y₁, y₂] ∧ v ∉ [y₃, y₄, y₅] ∧ v ∉ [y₆, y₇, y₈] := by
    intro v hv
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl | rfl <;> exact hv _ (by simp) rfl
  obtain ⟨hc1, hc2, hc3⟩ := hnot yc hyc
  obtain ⟨ht1, ht2, ht3⟩ := hnot yt hyt
  set ω₁ := ω.killSrcs [y₀, y₁, y₂] with hω₁
  set ω₂ := ω₁.killSrcs [y₃, y₄, y₅] with hω₂
  set ω₃ := ω₂.killSrcs [y₆, y₇, y₈] with hω₃
  have hω₁c := hkeep ω _ yc hωc hc1
  have hω₁t := hkeep ω _ yt hωt ht1
  have hω₂c := hkeep ω₁ _ yc hω₁c hc2
  have hω₂t := hkeep ω₁ _ yt hω₁t ht2
  have hω₃t := hkeep ω₂ _ yt hω₂t ht3
  have hω₃c := hkeep ω₂ _ yc hω₂c hc3
  have hall : ω.killSrcs [y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂] = ω₃ := by
    rw [show [y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂] = [y₆, y₇, y₈] ++ ([y₃, y₄, y₅] ++ [y₀, y₁, y₂])
      from rfl, Wiring.killSrcs_append, Wiring.killSrcs_append]
  rw [hall]
  have offT : ∀ (ω' : Wiring lw lw) (U : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin lw),
      ω'.src yt = some yt → ¬ ω'.Live w → OffWire lw w (wireOp lw yt U) :=
    fun ω' U w h hw ↦ WireView.offWire_wireOp (fun e ↦ hw (by rw [← e]; exact ⟨yt, h⟩)) U
  have offC : ∀ (ω' : Wiring lw lw) (U : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin lw),
      ω'.src yc = some yc → ¬ ω'.Live w → OffWire lw w (wireOp lw yc U) :=
    fun ω' U w h hw ↦ WireView.offWire_wireOp (fun e ↦ hw (by rw [← e]; exact ⟨yc, h⟩)) U
  have sub₁ : ∀ y ∈ [y₀, y₁, y₂], y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈] := by
    intro y hy'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl <;> simp
  have sub₂ : ∀ y ∈ [y₃, y₄, y₅], y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈] := by
    intro y hy'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl <;> simp
  have sub₃ : ∀ y ∈ [y₆, y₇, y₈], y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈] := by
    intro y hy'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl <;> simp
  have portT : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin lw),
      y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈] → OffWire lw y (wireOp lw yt U) :=
    fun U y hy' ↦ WireView.offWire_wireOp (hyt y hy') U
  have portC : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin lw),
      y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈] → OffWire lw y (wireOp lw yc U) :=
    fun U y hy' ↦ WireView.offWire_wireOp (hyc y hy') U
  have liftH : ∀ (ω' : Wiring lw lw), ω'.src yt = some yt → ω'.Lifts (hQ yt) (hQ yt) := by
    intro ω' h
    rw [hQ, injections_h]
    exact ω'.lifts_smul _ (ω'.lifts_wireOp h _)
  have liftCX : ω₂.Lifts
      (injQ (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) true *
        (injQ (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) true *
          injQ (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
            wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) false))
      (injQ (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) true *
        (injQ (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) true *
          injQ (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix *
            wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) false)) := by
    rw [injections_cx hAsq hXsq hAX]
    exact ω₂.lifts_add (lifts_eigP (ω₂.lifts_wireOp hω₂c _))
      (ω₂.lifts_mul (lifts_eigM (ω₂.lifts_wireOp hω₂c _)) (ω₂.lifts_wireOp hω₂t _))
  have h1 := injBranches_view hZsq hXsq hZsq hZh hXh hZh h01 h02 h12
    (fun y hy' ↦ ⟨portT _ y (sub₁ y hy'), portT _ y (sub₁ y hy'), portT _ y (sub₁ y hy')⟩)
    hW₀ hW₁ hW₂ false false false r₁
    (fun w hw ↦ ⟨offT ω _ w hωt hw, offT ω _ w hωt hw, offT ω _ w hωt hw⟩)
    (liftH ω₁ hω₁t) hq s₁ hs₁
  have h2 := injBranches_view hAXsq hAsq hXsq hAXh hAh hXh h34 h35 h45
    (fun y hy' ↦ ⟨OffWire.mul (portC _ y (sub₂ y hy')) (portT _ y (sub₂ y hy')),
      portC _ y (sub₂ y hy'), portT _ y (sub₂ y hy')⟩)
    hW₃ hW₄ hW₅ false true true r₂
    (fun w hw ↦ ⟨OffWire.mul (offC ω₁ _ w hω₁c hw) (offT ω₁ _ w hω₁t hw), offC ω₁ _ w hω₁c hw,
      offT ω₁ _ w hω₁t hw⟩)
    liftCX h1 s₂ hs₂
  have h3 := injBranches_view hZsq hXsq hZsq hZh hXh hZh h67 h68 h78
    (fun y hy' ↦ ⟨portT _ y (sub₃ y hy'), portT _ y (sub₃ y hy'), portT _ y (sub₃ y hy')⟩)
    hW₆ hW₇ hW₈ false false false r₃
    (fun w hw ↦ ⟨offT ω₂ _ w hω₂t hw, offT ω₂ _ w hω₂t hw, offT ω₂ _ w hω₂t hw⟩)
    (liftH ω₃ hω₃t) h2 s' hs₃
  have hCZ : ω₃.Lifts (ctrlOp (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) yt
      (FormalRV.BQCode.Pauli.Z).toMatrix) (ctrlOp (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) yt
      (FormalRV.BQCode.Pauli.Z).toMatrix) :=
    ω₃.lifts_add (lifts_eigP (ω₃.lifts_wireOp hω₃c _))
      (ω₃.lifts_mul (lifts_eigM (ω₃.lifts_wireOp hω₃c _)) (ω₃.lifts_wireOp hω₃t _))
  rw [h3, injections_cx hAsq hXsq hAX]
  erw [hcxh_conj (WireView.offWire_wireOp hct _)]
  rw [Wiring.view_smul, ω₃.lifts_conj hCZ (ω₃.lifts_conjTranspose hCZ)]


theorem vWords_one {ctx : VContext} {o : Operand} {w : Word}
    (h : vWord dc lw k ctx o = some w) : vWords dc lw k ctx [o] = some [w] := by
  simp [vWords, h]

theorem vWords_two {ctx : VContext} {o o' : Operand} {w w' : Word}
    (h : vWord dc lw k ctx o = some w) (h' : vWord dc lw k ctx o' = some w') :
    vWords dc lw k ctx [o, o'] = some [w, w'] := by
  simp [vWords, h, h']

variable (dc) in
/-- The ports of a `Trio` fit the register. -/
def Trio.Fits (lw : Nat) (ctx : VContext) (h : Trio) : Prop :=
  dc + ctx.eval h.a₀ + 1 ≤ lw ∧ dc + ctx.eval h.a₁ + 1 ≤ lw ∧ dc + ctx.eval h.a₂ + 1 ≤ lw

/-- The record cells of a `Trio`. -/
def trioCells (ctx : VContext) (h : Trio) : Fin 6 → Nat × CReg :=
  ![(ctx.eval h.r₀.idx, h.r₀.reg), (ctx.eval h.r₁.idx, h.r₁.reg), (ctx.eval h.r₂.idx, h.r₂.reg),
    (ctx.eval h.r₃.idx, h.r₃.reg), (ctx.eval h.r₄.idx, h.r₄.reg), (ctx.eval h.r₅.idx, h.r₅.reg)]

/-- Each quarter of a `Trio` writes two different cells. -/
def Trio.Apart (ctx : VContext) (h : Trio) : Prop :=
  ¬ (h.r₁.reg = h.r₀.reg ∧ ctx.eval h.r₁.idx = ctx.eval h.r₀.idx) ∧
    ¬ (h.r₃.reg = h.r₂.reg ∧ ctx.eval h.r₃.idx = ctx.eval h.r₂.idx) ∧
    ¬ (h.r₅.reg = h.r₄.reg ∧ ctx.eval h.r₅.idx = ctx.eval h.r₄.idx)

variable (dc) in
/-- The branches of three injections on a `Trio`'s ports and records. -/
noncomputable def trioBranches (P₁ P₂ P₃ : Density lw) (u₁ u₂ u₃ : Bool) (ctx : VContext)
    (h : Trio) (hf : Trio.Fits dc lw ctx h) (s : State (Density lw)) : List (State (Density lw)) :=
  injBranches P₁ P₂ P₃ u₁ u₂ u₃ ⟨dc + ctx.eval h.a₀, by have := hf.1; omega⟩
    ⟨dc + ctx.eval h.a₁, by have := hf.2.1; omega⟩ ⟨dc + ctx.eval h.a₂, by have := hf.2.2; omega⟩
    (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval h.a₀) _ hf.1)
    (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval h.a₁) _ hf.2.1)
    (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval h.a₂) _ hf.2.2)
    (trioCells ctx h) s

/-- **`H CX H`, run**: its forty-seven leaves run into the branches of three blocks of three
injections, `64³` in all. -/
theorem runBase_fusedH (ctx : VContext) (c t : LFactor) (h₁ p h₂ : Trio) {wc wt wx : Word}
    (hc : vWord dc lw k ctx (.data c) = some wc) (ht : vWord dc lw k ctx (.data t) = some wt)
    (hx : vWord dc lw k ctx (.data t.asX) = some wx)
    (hf₁ : Trio.Fits dc lw ctx h₁) (hfp : Trio.Fits dc lw ctx p) (hf₂ : Trio.Fits dc lw ctx h₂)
    (hd₁ : Trio.Apart ctx h₁) (hdp : Trio.Apart ctx p) (hd₂ : Trio.Apart ctx h₂)
    (s : State (Density lw)) :
    runBase dc lw k ctx (fusedHLeaves c t h₁ p h₂) s =
      .ok ((trioBranches dc (product lw [wt]) (product lw [wx]) (product lw [wt]) false false false
          ctx h₁ hf₁ s).flatMap fun s₁ ↦
        (trioBranches dc (product lw [wc, wx]) (product lw [wc]) (product lw [wx]) false true true
          ctx p hfp s₁).flatMap fun s₂ ↦
        trioBranches dc (product lw [wt]) (product lw [wx]) (product lw [wt]) false false false
          ctx h₂ hf₂ s₂) := by
  have e3 : ∀ s₂, runBase dc lw k ctx (hLeaves t h₂) s₂ =
      .ok (trioBranches dc (product lw [wt]) (product lw [wx]) (product lw [wt]) false false false
        ctx h₂ hf₂ s₂) := fun s₂ ↦
    runBase_three ctx [.data t] [.data t.asX] [.data t] false false false h₂.a₀ h₂.a₁ h₂.a₂
      h₂.r₀ h₂.r₁ h₂.r₂ h₂.r₃ h₂.r₄ h₂.r₅ [wt] [wx] [wt] (vWords_one ht) (vWords_one hx)
      (vWords_one ht) hf₂.1 hf₂.2.1 hf₂.2.2 hd₂.1 hd₂.2.1 hd₂.2.2 s₂
  have e2 : ∀ s₁, runBase dc lw k ctx (fusedLeaves .cx c t.asX p.a₀ p.a₁ p.a₂ p.r₀ p.r₁ p.r₂
      p.r₃ p.r₄ p.r₅ ++ hLeaves t h₂) s₁ =
      .ok ((trioBranches dc (product lw [wc, wx]) (product lw [wc]) (product lw [wx]) false true
        true ctx p hfp s₁).flatMap fun s₂ ↦
        trioBranches dc (product lw [wt]) (product lw [wx]) (product lw [wt]) false false false
          ctx h₂ hf₂ s₂) := by
    intro s₁
    rw [fusedLeaves, List.append_assoc, List.append_assoc,
      runBase_three_then ctx [.data c, .data t.asX] [.data c] [.data t.asX] false true true
        p.a₀ p.a₁ p.a₂ p.r₀ p.r₁ p.r₂ p.r₃ p.r₄ p.r₅ [wc, wx] [wc] [wx] (vWords_two hc hx)
        (vWords_one hc) (vWords_one hx) hfp.1 hfp.2.1 hfp.2.2 hdp.1 hdp.2.1 hdp.2.2 _ s₁,
      collect_map_ok _ _ e3]
    rfl
  rw [fusedHLeaves, hLeaves, List.append_assoc, List.append_assoc,
    runBase_three_then ctx [.data t] [.data t.asX] [.data t] false false false h₁.a₀ h₁.a₁ h₁.a₂
      h₁.r₀ h₁.r₁ h₁.r₂ h₁.r₃ h₁.r₄ h₁.r₅ [wt] [wx] [wt] (vWords_one ht) (vWords_one hx)
      (vWords_one ht) hf₁.1 hf₁.2.1 hf₁.2.2 hd₁.1 hd₁.2.1 hd₁.2.2 _ s,
    collect_map_ok _ _ e2]
  rfl

theorem trioBranches_length (P₁ P₂ P₃ : Density lw) (u₁ u₂ u₃ : Bool) (ctx : VContext) (h : Trio)
    (hf : Trio.Fits dc lw ctx h) (s : State (Density lw)) :
    (trioBranches dc P₁ P₂ P₃ u₁ u₂ u₃ ctx h hf s).length = 64 :=
  injBranches_length ..

/-- Every record cell but a `Trio`'s six keeps its value on every branch. -/
theorem trioBranches_records (P₁ P₂ P₃ : Density lw) (u₁ u₂ u₃ : Bool) (ctx : VContext) (h : Trio)
    (hf : Trio.Fits dc lw ctx h) (s : State (Density lw)) (reg : CReg) (i : Nat)
    (hi : ∀ x ∈ h.records, ¬ (reg = x.reg ∧ i = ctx.eval x.idx)) :
    ∀ s' ∈ trioBranches dc P₁ P₂ P₃ u₁ u₂ u₃ ctx h hf s, s'.records reg i = s.records reg i := by
  refine injBranches_records _ _ _ _ _ _ _ _ _ _ _ _ _ s reg i (fun j hj ↦ ?_)
  fin_cases j <;> simp [trioCells] at hj <;>
    first
    | exact hi h.r₀ (by simp [Trio.records]) ⟨hj.2, hj.1⟩
    | exact hi h.r₁ (by simp [Trio.records]) ⟨hj.2, hj.1⟩
    | exact hi h.r₂ (by simp [Trio.records]) ⟨hj.2, hj.1⟩
    | exact hi h.r₃ (by simp [Trio.records]) ⟨hj.2, hj.1⟩
    | exact hi h.r₄ (by simp [Trio.records]) ⟨hj.2, hj.1⟩
    | exact hi h.r₅ (by simp [Trio.records]) ⟨hj.2, hj.1⟩

/-! ## `H` (`fuse-h`) -/

/-- The outer axis of ppmc's `H` on the wire `y`: `Z`, or `X` when `xFirst`. -/
def hAxisM (xFirst : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if xFirst then (FormalRV.BQCode.Pauli.X).toMatrix else (FormalRV.BQCode.Pauli.Z).toMatrix

/-- The middle axis: the other one. -/
def hAxisM' (xFirst : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if xFirst then (FormalRV.BQCode.Pauli.Z).toMatrix else (FormalRV.BQCode.Pauli.X).toMatrix

theorem hAxis_sq (y : Fin lw) (xFirst : Bool) :
    wireOp lw y (hAxisM xFirst) * wireOp lw y (hAxisM xFirst) = 1 := by
  cases xFirst
  · exact wireOp_pauliZ_sq y
  · exact wireOp_pauliX_sq y

theorem hAxis'_sq (y : Fin lw) (xFirst : Bool) :
    wireOp lw y (hAxisM' xFirst) * wireOp lw y (hAxisM' xFirst) = 1 := by
  cases xFirst
  · exact wireOp_pauliX_sq y
  · exact wireOp_pauliZ_sq y

theorem hAxis_herm (y : Fin lw) (xFirst : Bool) :
    (wireOp lw y (hAxisM xFirst))ᴴ = wireOp lw y (hAxisM xFirst) := by
  cases xFirst
  · exact wireOp_pauliZ_herm y
  · exact wireOp_pauliX_herm y

theorem hAxis'_herm (y : Fin lw) (xFirst : Bool) :
    (wireOp lw y (hAxisM' xFirst))ᴴ = wireOp lw y (hAxisM' xFirst) := by
  cases xFirst
  · exact wireOp_pauliX_herm y
  · exact wireOp_pauliZ_herm y

theorem hAxis_quarters (y : Fin lw) (xFirst : Bool) :
    injQ (wireOp lw y (hAxisM xFirst)) false *
        (injQ (wireOp lw y (hAxisM' xFirst)) false * injQ (wireOp lw y (hAxisM xFirst)) false) =
      ((1 + Complex.I) / 2) • wireOp lw y hMat := by
  cases xFirst
  · exact injections_h y
  · exact injections_hX y

/-- **ppmc's `H` under the branch relation**: every branch of the three quarters, with their
ports' carriers killed, cleans to `1/128 · √2H (view R) √2H†`. -/
theorem hadBranches_view (xFirst : Bool) {y y₀ y₁ y₂ : Fin lw}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂) (hy : ∀ v ∈ [y₀, y₁, y₂], y ≠ v)
    {W₀ W₁ W₂ : Fin 1 → Fin lw} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁) (hW₂ : W₂ 0 = y₂)
    (r : Fin 6 → Nat × CReg) {ω : Wiring lw lw} (hωy : ω.src y = some y)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) :
    ∀ s' ∈ injBranches (wireOp lw y (hAxisM xFirst)) (wireOp lw y (hAxisM' xFirst))
        (wireOp lw y (hAxisM xFirst)) false false false y₀ y₁ y₂ W₀ W₁ W₂ r s,
      (ω.killSrcs [y₀, y₁, y₂]).clean s'.quantum =
        (1 / 128 : ℂ) • (wireOp lw y hMat * (ω.killSrcs [y₀, y₁, y₂]).view R *
          (wireOp lw y hMat)ᴴ) := by
  intro s' hs'
  have hkeep : (ω.killSrcs [y₀, y₁, y₂]).src y = some y := by
    rw [Wiring.killSrcs_src, hωy]
    simp only
    rw [ite_eq_right]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> exact hy _ (by simp [h]) h
  have hoff : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ), ∀ v ∈ [y₀, y₁, y₂], OffWire lw v (wireOp lw y U) :=
    fun U v hv ↦ WireView.offWire_wireOp (hy v hv) U
  have hdead : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin lw), ¬ ω.Live v →
      OffWire lw v (wireOp lw y U) :=
    fun U v hv ↦ WireView.offWire_wireOp (fun e ↦ hv (by rw [← e]; exact ⟨y, hωy⟩)) U
  have hlift : (ω.killSrcs [y₀, y₁, y₂]).Lifts
      (injQ (wireOp lw y (hAxisM xFirst)) false *
        (injQ (wireOp lw y (hAxisM' xFirst)) false * injQ (wireOp lw y (hAxisM xFirst)) false))
      (injQ (wireOp lw y (hAxisM xFirst)) false *
        (injQ (wireOp lw y (hAxisM' xFirst)) false * injQ (wireOp lw y (hAxisM xFirst)) false)) := by
    rw [hAxis_quarters]
    exact (ω.killSrcs _).lifts_smul _ ((ω.killSrcs _).lifts_wireOp hkeep _)
  have h := injBranches_view (hAxis_sq y xFirst) (hAxis'_sq y xFirst) (hAxis_sq y xFirst)
    (hAxis_herm y xFirst) (hAxis'_herm y xFirst) (hAxis_herm y xFirst) h01 h02 h12
    (fun v hv ↦ ⟨hoff _ v hv, hoff _ v hv, hoff _ v hv⟩) hW₀ hW₁ hW₂ false false false r
    (fun v hv ↦ ⟨hdead _ v hv, hdead _ v hv, hdead _ v hv⟩) hlift hq s' hs'
  have hH : (ω.killSrcs [y₀, y₁, y₂]).Lifts (wireOp lw y hMat) (wireOp lw y hMat) :=
    (ω.killSrcs _).lifts_wireOp hkeep _
  rw [h, hAxis_quarters]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Wiring.view_smul]
  rw [(ω.killSrcs _).lifts_conj hH ((ω.killSrcs _).lifts_conjTranspose hH)]
  congr 1
  simp only [star_div₀, star_add, star_one, Complex.star_def, Complex.conj_I, Complex.conj_ofNat]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

/-- **ppmc's `H`, run**: its fifteen leaves run into the sixty-four branches of three
injections. -/
theorem runBase_had (ctx : VContext) (q : LFactor) (xFirst : Bool) (h : Trio) {wz wx : Word}
    (hz : vWord dc lw k ctx (.data q) = some wz) (hx : vWord dc lw k ctx (.data q.asX) = some wx)
    (hf : Trio.Fits dc lw ctx h) (hd : Trio.Apart ctx h) (s : State (Density lw)) :
    runBase dc lw k ctx (hadLeaves q xFirst h) s =
      .ok (trioBranches dc (product lw [if xFirst then wx else wz])
        (product lw [if xFirst then wz else wx]) (product lw [if xFirst then wx else wz])
        false false false ctx h hf s) := by
  cases xFirst
  · exact runBase_three ctx [.data q] [.data q.asX] [.data q] false false false h.a₀ h.a₁ h.a₂
      h.r₀ h.r₁ h.r₂ h.r₃ h.r₄ h.r₅ [wz] [wx] [wz] (vWords_one hz) (vWords_one hx) (vWords_one hz)
      hf.1 hf.2.1 hf.2.2 hd.1 hd.2.1 hd.2.2 s
  · exact runBase_three ctx [.data q.asX] [.data q] [.data q.asX] false false false h.a₀ h.a₁
      h.a₂ h.r₀ h.r₁ h.r₂ h.r₃ h.r₄ h.r₅ [wx] [wz] [wx] (vWords_one hx) (vWords_one hz)
      (vWords_one hx) hf.1 hf.2.1 hf.2.2 hd.1 hd.2.1 hd.2.2 s

end FormalRV.Compile.Passes.Fusion
