import FormalRV.Compile.Passes.Layout.LayoutSound.Rules

/-!
# L5 soundness: measurement, readout and preparation

The records of a lattice-surgery measurement (`mergedRecords_below`, `final_pair_parity`) and of a
destructive readout (`readoutRecords_parity`, `readoutRecords_below`), the readout and delivery
kernels (`Kernel.readout`, `Kernel.deliver`) with their additivity, and the target statements of a
readout and a preparation (`readout_implements`, `stmt_prep`).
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
open FormalRV.PauliRotation (projHalf rotOf projHalf_hermitian)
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

/-! ## §4. Measurement, readout and preparation -/

theorem mergedRecords_below (r : Nat → Bool) (o : Nat) (b : Bool) :
    ∀ R j, j < o → mergedRecords r o b R j = r j
  | 0, _, _ => rfl
  | R + 1, j, hj => by
      simp only [mergedRecords]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact mergedRecords_below r o b R j hj

theorem final_pair_parity (r : Nat → Bool) (o : Nat) (b : Bool) (R : Nat) (hR : 0 < R) :
    parity (mergedRecords r o b R) (o + 2 * R - 2) (o + 2 * R) = b := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have h1 : o + 2 * (R' + 1) - 2 = o + 2 * R' := by omega
  have h2 : o + 2 * (R' + 1) - (o + 2 * R') = 2 := by omega
  obtain ⟨ha, hb⟩ := surgeryOutcome_final_pair r o b R'
  simp only [parity, h1, h2]
  simp [List.range_succ, ha, hb]

theorem foldl_xor_first (g : Nat → Bool) (b : Bool) :
    ∀ m, 0 < m → g 0 = b → (∀ j, 0 < j → j < m → g j = false) →
      (List.range m).foldl (fun acc j ↦ xor acc (g j)) false = b
  | 0, h, _, _ => absurd h (lt_irrefl 0)
  | 1, _, h0, _ => by simp [h0]
  | m + 2, _, h0, hz => by
      rw [List.range_succ, List.foldl_append,
        foldl_xor_first g b (m + 1) (by omega) h0 (fun j hj hj' ↦ hz j hj (by omega))]
      simp [hz (m + 1) (by omega) (by omega)]

/-- A readout band's parity is its outcome. -/
theorem readoutRecords_parity (r : Nat → Bool) (lo w : Nat) (b : Bool) (hw : 0 < w) :
    parity (readoutRecords r lo w b) lo (lo + w) = b := by
  simp only [parity, Nat.add_sub_cancel_left]
  apply foldl_xor_first _ b w hw
  · simp [readoutRecords]
  · intro j hj hjw
    simp only [readoutRecords]
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]

/-- Below the band, the records are unchanged. -/
theorem readoutRecords_below (r : Nat → Bool) (lo w : Nat) (b : Bool) (j : Nat) (hj : j < lo) :
    readoutRecords r lo w b j = r j := by
  simp only [readoutRecords]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The readout's kernel: one branch per outcome, the logical projection and the band. -/
noncomputable def Kernel.readout (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (lo w : Nat) :
    Kernel (Fin (2 ^ width)) := fun c ↦
  [false, true].map fun b ↦ ({ c with records := readoutRecords c.records lo w b },
    fun q ↦ (projHalf P b * discardAncilla q * projHalf P b) ⊗ₖ zeroState)

theorem Kernel.readout_additive (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (lo w : Nat) :
    (Kernel.readout P lo w).Additive := by
  intro c p hp x y
  simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl <;>
    simp only [discardAncilla_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_kronecker]

theorem qok_readout {qcallOK : Env → String → List IdxExpr → Prop} {env : Env} {f : LFactor}
    {band : Band} (h : QOK M qcallOK env (readoutBlock f band)) :
    ∃ P, M.logical (env.target [f]) = some P := by
  simp only [readoutBlock, QOK] at h
  exact h.1

/-- The readout block runs as its kernel on idle branches. -/
theorem readout_implements (env : Env) (f : LFactor) (band : Band)
    {Pm : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical (env.target [f]) = some Pm)
    (hw : 0 < env.eval band.hi - env.eval band.lo) :
    ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env (readoutBlock f band))
      (Kernel.readout Pm (env.recAt band.lo) (env.eval band.hi - env.eval band.lo)) := by
  intro t ht
  obtain ⟨q, r, y, seam, src⟩ := t
  simp only [State.config] at ht
  subst ht
  simp only [readoutBlock, runBody_seq, runBody_stmt, stmt, logicalOf, hP, ite_eq_left hw]
  rfl

/-- A delivered channel on the blocks, after the helper is discarded. -/
noncomputable def Kernel.deliver
    (ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) : Kernel (Fin (2 ^ width)) := fun c ↦
  [(c, fun q ↦ ch (discardAncilla q) ⊗ₖ zeroState)]

theorem Kernel.deliver_additive
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : ∀ x y, ch (x + y) = ch x + ch y) : (Kernel.deliver ch).Additive := by
  intro c p hp x y
  simp only [Kernel.deliver, List.mem_singleton] at hp
  subst hp
  simp only [discardAncilla_add, hch, Matrix.add_kronecker]

theorem stmtOK_prep (env : Env) (sp : FormalRV.QParamPPM.MagicSpecies) (band : Band) :
    StmtOK M env (prepStmt sp band) ↔ ∃ ch, M.deliver (deliveryOf sp) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi) = some ch := by
  cases sp <;> rfl

theorem stmt_prep (env : Env) (sp : FormalRV.QParamPPM.MagicSpecies) (band : Band)
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi) = some ch)
    (t : TState width) (ht : t.seam = .idle) :
    stmt M env (prepStmt sp band) t =
      pureStep { t with quantum := ch (discardAncilla t.quantum) ⊗ₖ zeroState } := by
  cases sp <;> simp only [prepStmt, stmt, deliveryOf] at hch ⊢ <;> rw [ht, hch]

end FormalRV.Compile.Passes.Layout
