import FormalRV.Compile.Passes.Layout.LayoutKernels
import FormalRV.Compile.Passes.CallScope
import FormalRV.Compile.Passes.Fuse.FuseSteps

/-!
# L5 is sound

`lays_simK`: for every derivation `Lays Γ v q Γ'`, running the emitted QEC program `q` under
the per-statement semantics simulates running the VQEC program `v`.  The two programs run in
agreeing environments (`Agrees`).  From related branches — the physical state is the encoded
logical state, the seam is idle, and every live record binding holds — the QEC run yields a
branch list with the same mixture as a list pointwise related to the VQEC run's branches, under
the final layout state `Γ'`.

Premises: the code model's stabilizer laws, an encoding in which the program's logical products
have intertwining representatives and whose deliveries prepare on encoded blocks, a fixed number
of stabilizers per block, at least one surgery round, operand lists and ports that address
logical wires at the parameter point (`LeavesOK`), and an emitted program whose operands the
model represents and whose deliveries it provides (`QOK`).

**Ports.**  The branch relation carries a wiring (`WireView`).  A request's product on the
extended register passes through the view as the source product (`request`); a preparation
rebinds the wiring and prepares both sides alike (`simK_prepare`).

**Control.**  A parameter branch runs exactly one of its two one-trip loops, in an environment
that also binds the loop's reserved name.  A loop is simulated trip by trip: between trips, the
bindings from before the loop hold except at the slots the body may write
(`simKR_runIndices`).  The loop pitch and the reservation widths are resource premises: the
ideal semantics never reads a band after its binding is dropped, so the proofs do not use them.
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

/-! ## §1. Environments and names -/

theorem EnvAgreeOn.rfl' {xs : List String} {env : Env} : EnvAgreeOn xs env env :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, rfl⟩

theorem EnvAgreeOn.trans {xs : List String} {env env' env'' : Env} (h₁ : EnvAgreeOn xs env env')
    (h₂ : EnvAgreeOn xs env' env'') : EnvAgreeOn xs env env'' :=
  ⟨h₂.arrays.trans h₁.arrays, h₂.frame.trans h₁.frame,
    fun x hx ↦ (h₂.scalars x hx).trans (h₁.scalars x hx), h₂.lfam.trans h₁.lfam⟩

theorem recs_mem_freeVars {Γ : LState} {x : String} (h : x ∈ Γ.recs.flatMap Entry.freeVars) :
    x ∈ Γ.freeVars := by
  simp only [LState.freeVars, List.mem_append]
  exact Or.inl (Or.inr h)

theorem ports_mem_freeVars {Γ : LState} {x : String} (h : x ∈ Γ.ports.flatMap PEntry.freeVars) :
    x ∈ Γ.freeVars := by
  simp only [LState.freeVars, List.mem_append]
  exact Or.inr h

theorem records_mem_freeVars {Γ : LState} {x : String} (h : x ∈ Γ.cur.records.freeVars []) :
    x ∈ Γ.freeVars := by
  simp only [LState.freeVars, Cursors.freeVars, List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

theorem logical_mem_freeVars {Γ : LState} {x : String} (h : x ∈ Γ.cur.logical.freeVars []) :
    x ∈ Γ.freeVars := by
  simp only [LState.freeVars, Cursors.freeVars, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

/-- A cursor shifted forward lies at or after the cursor, in the logical-ancilla namespace. -/
theorem logical_le_shift {env env' : Env} {c : Cursors} (n : IdxExpr) (W : Cursors)
    (h : env'.eval c.logical = env.eval c.logical) :
    env.eval c.logical ≤ env'.eval (c.shift n W).logical := by
  rw [← h]
  simp only [Cursors.shift, Env.eval_add]
  omega

/-- A cursor shifted forward lies at or after the cursor. -/
theorem recAt_le_shift {env env' : Env} {c : Cursors} (n : IdxExpr) (W : Cursors)
    (h : env'.recAt c.records = env.recAt c.records) :
    env.recAt c.records ≤ env'.recAt (c.shift n W).records := by
  rw [← h]
  simp only [Env.recAt, Cursors.shift, Env.eval_add]
  omega

theorem range_reverse (n : Nat) :
    (List.range n).reverse = (List.range n).map (fun j ↦ n - 1 - j) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ _
    simp only [List.length_reverse, List.length_range] at h₁
    simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]

/-- The QEC environment of a VQEC context at program level (no call frame): the program's
parameters are the globals every callee inherits; the data base is the one local. -/
def qenv (vctx : VContext) : Env :=
  { vars := [(rvDatabase, vctx.base)], globals := vctx.env, arrays := vctx.aenv }

theorem agrees_qenv {fam : String} (vctx : VContext) (hfam : fam ≠ "LogicalAncilla") :
    Agrees fam vctx (qenv vctx) :=
  ⟨rfl, hfam, rfl, fun x _ ↦ by simp [qenv, VContext.scope]⟩

/-! ## §2. Operands and the encoding -/

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

/-- Every operand list the run reaches addresses logical wires at its parameter point, and every
preparation's port fits the register.  A call's obligation is `callOK`: the callee's operands,
in the callee's context. -/
def LeavesOK (dc lw k : Nat) (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
    (vctx : VContext) : VProg → Prop
  | .leaf (.measure ops _) | .leaf (.frame ops) | .leaf (.condFrame _ ops) =>
      ∃ words, vWords dc lw k vctx ops = some words
  | .leaf (.rotate _ ops _ _ _ _ _ _) => ∃ words, vWords dc lw k vctx ops = some words
  | .leaf (.prepare sp slot) => dc + vctx.eval slot + arity sp ≤ lw
  | .leaf (.readout e kind _) => ∃ words, vWords dc lw k vctx [.port e kind] = some words
  | .leaf (.fused _ c t a₀ a₁ a₂ _ _ _ _ _ _) =>
      (∃ wc wt, vWords dc lw k vctx [.data c, .data t] = some [wc, wt] ∧ wc.2 ≠ wt.2) ∧
        dc + vctx.eval a₀ + 1 ≤ lw ∧ dc + vctx.eval a₁ + 1 ≤ lw ∧ dc + vctx.eval a₂ + 1 ≤ lw
  | .leaf (.fusedH c t h₁ p h₂) =>
      (∃ wc wt, vWords dc lw k vctx [.data c, .data t] = some [wc, wt] ∧ wc.2 ≠ wt.2) ∧
        ∀ a ∈ h₁.ports ++ p.ports ++ h₂.ports, dc + vctx.eval a + 1 ≤ lw
  | .leaf (.hadamard q _ h) =>
      (∃ words, vWords dc lw k vctx [.data q] = some words) ∧
        ∀ a ∈ h.ports, dc + vctx.eval a + 1 ≤ lw
  | .leaf (.fusedPair c t u p a₃ _ _) =>
      (∃ wc wt wu, vWords dc lw k vctx [.data c, .data t, .data u] = some [wc, wt, wu] ∧
        wc.2 ≠ wt.2 ∧ wc.2 ≠ wu.2 ∧ wt.2 ≠ wu.2) ∧
        ∀ a ∈ p.ports ++ [a₃], dc + vctx.eval a + 1 ≤ lw
  | .leaf (.ccz a b c us ns) =>
      (∃ wa wb wc, vWords dc lw k vctx [.data a, .data b, .data c] = some [wa, wb, wc] ∧
        wa.2 ≠ wb.2 ∧ wa.2 ≠ wc.2 ∧ wb.2 ≠ wc.2) ∧
        ∀ e ∈ cczPorts us ns, dc + vctx.eval e + 1 ≤ lw
  | .leaf (.toffoli a b t pre x₁ us ns x₂ post) =>
      (∃ wa wb wt, vWords dc lw k vctx [.data a, .data b, .data t] = some [wa, wb, wt] ∧
        wa.2 ≠ wb.2 ∧ wa.2 ≠ wt.2 ∧ wb.2 ≠ wt.2) ∧
        ∀ e ∈ toffPorts pre x₁ us ns x₂ post, dc + vctx.eval e + 1 ≤ lw
  | .seq a b => LeavesOK dc lw k callOK vctx a ∧ LeavesOK dc lw k callOK vctx b
  | .guard _ b => LeavesOK dc lw k callOK vctx b
  | .ite p a b => if p.eval vctx.scope vctx.aenv then LeavesOK dc lw k callOK vctx a
      else LeavesOK dc lw k callOK vctx b
  | .forRange v lo hi b => ∀ i, i < vctx.eval hi - vctx.eval lo →
      LeavesOK dc lw k callOK { vctx with env := (v, vctx.eval lo + i) :: vctx.env } b
  | .forDown v hi b => ∀ i, i < vctx.eval hi →
      LeavesOK dc lw k callOK { vctx with env := (v, i) :: vctx.env } b
  | .call g args δ => callOK vctx g args δ
  | _ => True

/-- The model obligations of one emitted statement at a parameter point: the logical products it
names are represented, and the resource states it asks for are delivered. -/
def StmtOK (M : Model (Fin (2 ^ width))) (env : Env) : Stmt → Prop
  | .frame t => ∃ P, M.logical (env.target t) = some P
  | .condFrame _ t => ∃ P, M.logical (env.target t) = some P
  -- a `fuse-fanout` merge measures its fixed factors and the fan's selected members
  | .mergeOp t m => ∃ P, M.logical (env.mergedTarget t (m.bind (·.fan))) = some P
  -- every member of an extracted fan range is represented (`ExtractSite.efan`)
  | .extract _ (some ⟨_, _, _, _, _, some fan⟩) =>
      ∀ f ∈ fanRange env (some fan), ∃ P, M.logical [f] = some P
  | .magic kind _ (some band) => ∃ ch, M.deliver (.magic kind) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi) = some ch
  | .prepState st band => ∃ ch, M.deliver (.state st) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi) = some ch
  | .ppmRot spec => ∃ P, M.logical (env.target spec.raxis) = some P
  | .measLogical f _ => ∃ P, M.logical (env.target [f]) = some P
  | _ => True

/-- Every statement the emitted run reaches meets its model obligations.  A call's obligation is
`qcallOK`: the callee body's, in the callee's environment. -/
def QOK (M : Model (Fin (2 ^ width))) (qcallOK : Env → String → List IdxExpr → Prop)
    (env : Env) : Prog → Prop
  | .skip => True
  | .stmt i => StmtOK M env i
  | .seq a b => QOK M qcallOK env a ∧ QOK M qcallOK env b
  | .forRange v lo hi b => ∀ j, j < env.eval hi - env.eval lo →
      QOK M qcallOK (env.bind v (env.eval lo + j)) b
  | .guard _ b => QOK M qcallOK env b
  | .call g args => qcallOK env g args

theorem qok_surgery {qcallOK : Env → String → List IdxExpr → Prop} {env : Env}
    {target : LTarget} {m : MergedBlock} {rounds : IdxExpr} {syn par : Band}
    (h : QOK M qcallOK env (surgeryBlock target m rounds syn par))
    (hfan : m.fan = none := by rfl) :
    ∃ P, M.logical (env.target target) = some P := by
  simp only [surgeryBlock, QOK] at h
  have h' := h.2.1.1.1.1
  simp only [StmtOK, Option.bind_some, hfan, Env.mergedTarget_none] at h'
  exact h'

/-- **The product of a request, both sides.**  In a branch's wiring, a represented target's
representative intertwines an extended product, which passes through the view as the source
product; the stabilizers of the target's blocks fix the code image. -/
theorem request (E : Encoding M fam dc lw k) {vctx : VContext} {env : Env}
    (hA : Agrees fam vctx env) {Γ : LState} {ω : Wiring lw lw} (hPo : PortsOK dc k env Γ ω)
    {ops : List Operand} {target : LTarget} (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true) {words : List Word} (hw : vWords dc lw k vctx ops = some words)
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hP : M.logical (env.target target) = some P) :
    ∃ F2 : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ, P * E.V = E.V * F2 ∧
      (∀ S ∈ (parentBlocks (env.target target)).flatMap M.checks, S * E.V = E.V) ∧
      ω.Lifts F2 (product lw words) ∧
      ∀ w, ¬ ω.Live w → WireView.OffWire lw w (product lw words) := by
  obtain ⟨words2, hg, hrel, hfam⟩ := portTarget_words hA hPo ops target words ht hfree hw
  have hfam' : ∀ f ∈ env.target target, f.1 = fam ∨ f.1 = "LogicalAncilla" := by
    intro f hf
    simp only [Env.target, List.mem_map] at hf
    obtain ⟨g, hg', rfl⟩ := hf
    exact hfam g hg'
  obtain ⟨hPV, hfix⟩ := E.logical _ words2 P hfam' hg hP
  exact ⟨product lw words2, hPV, hfix, ω.lifts_product hrel, ω.offWire_product hrel⟩

theorem lifts_projHalf {ω : Wiring lw lw} {A2 A : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ}
    (h : ω.Lifts A2 A) (b : Bool) : ω.Lifts (projHalf A2 b) (projHalf A b) := by
  unfold projHalf
  exact ω.lifts_smul _ (ω.lifts_add ω.lifts_one (ω.lifts_smul _ h))

theorem lifts_rotOf {ω : Wiring lw lw} {A2 A : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ}
    (h : ω.Lifts A2 A) (θ : ℝ) : ω.Lifts (rotOf θ A2) (rotOf θ A) := by
  unfold rotOf
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]
  exact ω.lifts_add (ω.lifts_smul _ ω.lifts_one) (ω.lifts_smul _ h)

theorem offWire_projHalf {w : Fin lw} {A : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ}
    (h : WireView.OffWire lw w A) (b : Bool) : WireView.OffWire lw w (projHalf A b) := by
  unfold projHalf
  exact WireView.OffWire.smul _ (WireView.OffWire.add WireView.OffWire.one
    (WireView.OffWire.smul _ h))

theorem offWire_rotOf {w : Fin lw} {A : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ}
    (h : WireView.OffWire lw w A) (θ : ℝ) : WireView.OffWire lw w (rotOf θ A) := by
  unfold rotOf
  rw [sub_eq_add_neg, ← neg_smul]
  exact WireView.OffWire.add (WireView.OffWire.smul _ WireView.OffWire.one)
    (WireView.OffWire.smul _ h)

theorem projHalf_hermitian {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.conjTranspose = A) (b : Bool) : (projHalf A b).conjTranspose = projHalf A b := by
  cases b <;> simp [projHalf, hA]

/-- The logical product is Hermitian when an Hermitian representative intertwines it. -/
theorem logical_hermitian_of (E : Encoding M fam dc lw k)
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {L : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hP : P.conjTranspose = P)
    (h : P * E.V = E.V * L) : L.conjTranspose = L := by
  have hL : L = E.V.conjTranspose * P * E.V := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, E.isometry, Matrix.one_mul]
  rw [hL, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hP, Matrix.mul_assoc]

theorem conj_encoded (E : Encoding M fam dc lw k)
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (h : P * E.V = E.V * F) (ρ : Density lw) :
    (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * encoded E ρ *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose =
      encoded E (F * ρ * F.conjTranspose) := by
  simp only [encoded, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [conjugation_transport E.V P F h ρ]

theorem selectors_one (env : Env) {d : Type*} (s : State d) (band : Band) :
    selectors env s [.bits .cRec band 0] =
      .ok (parity s.records (env.recAt band.lo) (env.recAt band.hi)) := by
  simp only [selectors, selector]
  cases parity s.records (env.recAt band.lo) (env.recAt band.hi) <;> rfl

theorem selectors_src (env : Env) {d : Type*} (s : State d) (r : FormalRV.QParamPPM.CReg)
    (i : IdxExpr) : selectors env s [.src r i] = .ok (s.source r (env.eval i)) := by
  simp only [selectors, selector]
  cases s.source r (env.eval i) <;> rfl

/-- The source-side twin of `follow_pureStep`. -/
theorem instrument_follow_pureStep :
    ∀ r : FormalRV.QParamPPM.Instrument.Result (Density lw),
      FormalRV.QParamPPM.Instrument.follow r FormalRV.QParamPPM.Instrument.pureStep = r
  | .error _ => rfl
  | .ok ss => by
      show FormalRV.QParamPPM.Instrument.collect FormalRV.QParamPPM.Instrument.pureStep ss = .ok ss
      induction ss with
      | nil => rfl
      | cons s ss ih =>
          simp only [FormalRV.QParamPPM.Instrument.collect, FormalRV.QParamPPM.Instrument.pureStep,
            ih, List.singleton_append]

/-! ## §3. Straight-line rules -/

theorem vbelow_append_left {R : String → List String} {a b : VProg} {x : String}
    (h : x ∈ vbelow R a) : x ∈ vbelow R (.seq a b) := by
  simp only [vbelow, vcalls, List.flatMap_append, List.mem_append] at h ⊢; exact .inl h

theorem vbelow_append_right {R : String → List String} {a b : VProg} {x : String}
    (h : x ∈ vbelow R b) : x ∈ vbelow R (.seq a b) := by
  simp only [vbelow, vcalls, List.flatMap_append, List.mem_append] at h ⊢; exact .inr h

theorem vbelow_ite_left {R : String → List String} {p : GPred} {a b : VProg} {x : String}
    (h : x ∈ vbelow R a) : x ∈ vbelow R (.ite p a b) := by
  simp only [vbelow, vcalls, List.flatMap_append, List.mem_append] at h ⊢; exact .inl h

theorem vbelow_ite_right {R : String → List String} {p : GPred} {a b : VProg} {x : String}
    (h : x ∈ vbelow R b) : x ∈ vbelow R (.ite p a b) := by
  simp only [vbelow, vcalls, List.flatMap_append, List.mem_append] at h ⊢; exact .inr h

variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-- The statement proved for every derivation: at every agreeing pair of environments where
the operands are valid and the emitted program meets its model obligations, the emitted program
simulates the VQEC program through some kernel.  The VQEC context still shows the program's
globals `P` at the names `v`'s calls read (`vbelow R v`), the QEC globals are `P`, and no loop
binder of `v` is read below.  The facts `F` hold, and the rank ceiling `C` is within the call
budget `bound`. -/
def Simulates (C : IdxExpr) (bound : Nat) (F : List Fact) (Γ Γ' : LState) (v : VProg)
    (q : Prog) : Prop :=
  ∀ vctx env, Agrees fam vctx env → Visible (vbelow R v) P vctx → env.globals = P →
    (∀ x ∈ vbinders v, x ∉ vbelow R v) → LeavesOK dc lw k callOK vctx v → QOK M qcallOK env q →
    FactsHold env F → env.eval C ≤ bound →
    ∃ K, SimK E env Γ Γ' (vevalBody (vLeaf dc lw k) vcall vctx v) (runBody M qcall env q) K

/-- Facts that do not mention `v` survive binding it. -/
theorem factsHold_bind {env : Env} {F : List Fact} {v : String} (hv : v ∉ factsFV F) (n : Nat)
    (h : FactsHold env F) : FactsHold (env.bind v n) F := by
  have hag := envAgreeOn_bind env hv n
  intro f hf
  have hsub : ∀ x ∈ f.freeVars, x ∈ factsFV F := fun x hx ↦ List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have hf' := h f hf
  cases f with
  | nz e =>
      simp only [Fact.Holds] at hf' ⊢
      rw [hag.eval (fun x hx ↦ hsub x (by simpa [Fact.freeVars] using hx))]
      exact hf'
  | range w lo hi =>
      simp only [Fact.Holds] at hf' ⊢
      rw [hag.eval (e := lo) (fun x hx ↦ hsub x (by simp [Fact.freeVars, hx])),
        hag.eval (e := hi) (fun x hx ↦ hsub x (by simp [Fact.freeVars, hx])),
        hag.eval (e := .var w) (fun x hx ↦ hsub x (by
          simp only [FormalRV.Symbolic.NExpr.freeVars, List.contains_nil, Bool.false_eq_true, if_false,
            List.mem_singleton] at hx
          simp [Fact.freeVars, hx]))]
      exact hf'

/-- A reserved name is not free in a reserved-free expression. -/
theorem not_mem_of_srcFree {e : IdxExpr} {x : String} (he : srcFree e = true)
    (hx : reserved x = true) : x ∉ e.freeVars [] := by
  intro hm
  have := List.all_eq_true.mp he x hm
  simp [hx] at this

theorem simK_skip (vctx : VContext) (env : Env) (Γ : LState) :
    SimK E env Γ Γ (vevalBody (vLeaf dc lw k) vcall vctx .skip) (runBody M qcall env .skip)
      (Kernel.relabel id) :=
  simKR_pure (fun _ _ hr ↦ hr.seam)

theorem simK_seq {vctx : VContext} {env : Env} {Γ Γ₁ Γ₂ : LState} {a b : VProg} {qa qb : Prog}
    {Ka Kb : Kernel (Fin (2 ^ width))}
    (ha : SimK E env Γ Γ₁ (vevalBody (vLeaf dc lw k) vcall vctx a) (runBody M qcall env qa) Ka)
    (hb : SimK E env Γ₁ Γ₂ (vevalBody (vLeaf dc lw k) vcall vctx b) (runBody M qcall env qb) Kb) :
    SimK E env Γ Γ₂ (vevalBody (vLeaf dc lw k) vcall vctx (.seq a b))
      (runBody M qcall env (.seq qa qb)) (Ka.andThen Kb) :=
  simKR_follow ha hb

noncomputable def Kernel.conjBy (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Kernel (Fin (2 ^ width)) := fun c ↦
  [(c, fun q ↦ (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * q *
    (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose)]

theorem Kernel.conjBy_additive (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    (Kernel.conjBy P).Additive := by
  intro c p hp x y
  simp only [Kernel.conjBy, List.mem_singleton] at hp
  subst hp
  simp only [Matrix.mul_add, Matrix.add_mul]

theorem simK_frame {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ops : List Operand} {target : LTarget} (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.frame ops)))
    (hq : QOK M qcallOK env (.stmt (.frame target))) :
    ∃ K, SimK E env Γ Γ (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.frame ops)))
      (runBody M qcall env (.stmt (.frame target))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  refine ⟨Kernel.conjBy P, ⟨Kernel.conjBy_additive P, fun s _ ↦ ?_, fun c hc p hp ↦ ?_⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, logicalOf, hP]; rfl
  · simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  · obtain ⟨ω, R, hPo, hqt, hs⟩ := hr.quantum
    obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
    refine ⟨[{ s with quantum := product lw words * s.quantum *
      (product lw words).conjTranspose }], ?_, ?_⟩
    · simp only [vevalBody, vLeaf, vFrame, hw]
    · refine ⟨fun u hu ↦ ?_, _, rfl, .cons ?_ .nil⟩
      · simp only [Kernel.apply, Kernel.conjBy, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu; exact hr.seam
      · refine ⟨⟨ω, F2 * R * F2.conjTranspose, hPo, ?_, ?_⟩, hr.seam, hr.holds, hr.fresh, hr.mirror⟩
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hPV R
        · show ω.clean (product lw words * s.quantum * (product lw words).conjTranspose) = _
          rw [ω.clean_conj hoff (fun w hw ↦ (hoff w hw).conjTranspose), hs]
          exact (ω.lifts_conj hlift (ω.lifts_conjTranspose hlift) R).symm

/-- **A-Rotate is sound**: the rotation about the represented axis, as the source rotation. -/
theorem simK_rotate {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ng : Bool} {ops : List Operand} {exp magic al ah cl ch : IdxExpr} {target : LTarget}
    (ht : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
    (hexp : srcFree exp = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.rotate ng ops exp magic al ah cl ch)))
    (hq : QOK M qcallOK env (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch)))) :
    ∃ K, SimK E env Γ (Γ.afterRot ah ch)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.rotate ng ops exp magic al ah cl ch)))
      (runBody M qcall env (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch)))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  have hP : M.logical (env.target target) = some P := hP
  set θ := FormalRV.Compile.RotationPrimitive.angle ng (env.eval exp)
  have hθ : θ = FormalRV.Compile.RotationPrimitive.angle ng (vctx.eval exp) := by
    simp only [θ, hA.eval hexp]
  refine ⟨Kernel.conjBy (rotOf θ P), ⟨Kernel.conjBy_additive _, fun s _ ↦ ?_,
    fun c hc p hp ↦ ?_⟩, fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, logicalOf, Cursors.rotSpec, hP]; rfl
  · simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  · obtain ⟨ω, R, hPo, hqt, hs⟩ := hr.quantum
    obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
    have hrot : rotOf θ P * E.V = E.V * rotOf θ F2 :=
      FormalRV.Compile.RotationPrimitive.intertwines E.V P F2 hPV θ
    have hlr := lifts_rotOf hlift θ
    refine ⟨[{ s with quantum := rotOf θ (product lw words) * s.quantum *
      (rotOf θ (product lw words)).conjTranspose }], ?_, ?_⟩
    · simp only [vevalBody, vLeaf, hw, hθ]
    · refine ⟨fun u hu ↦ ?_, _, rfl, .cons ?_ .nil⟩
      · simp only [Kernel.apply, Kernel.conjBy, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu; exact hr.seam
      · refine ⟨⟨ω, rotOf θ F2 * R * (rotOf θ F2).conjTranspose,
          ⟨hPo.lfam, hPo.data, hPo.holds, hPo.below⟩, ?_, ?_⟩, hr.seam, hr.holds, ?_, hr.mirror⟩
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hrot R
        · show ω.clean (rotOf θ (product lw words) * s.quantum *
            (rotOf θ (product lw words)).conjTranspose) = _
          rw [ω.clean_conj (fun w hw ↦ offWire_rotOf (hoff w hw) θ)
            (fun w hw ↦ (offWire_rotOf (hoff w hw) θ).conjTranspose), hs]
          exact (ω.lifts_conj hlr (ω.lifts_conjTranspose hlr) R).symm
        · show Fresh env (env.recAt (Γ.cur.records.add ch)) Γ.recs
          exact fresh_mono env (by simp only [Env.recAt, Env.eval_add]; omega) _ hr.fresh

/-- Branch on a selector's parity: the kernel of a guard or a conditional frame. -/
noncomputable def Kernel.branch (env : Env) (band : Band) (K J : Kernel (Fin (2 ^ width))) :
    Kernel (Fin (2 ^ width)) := fun c ↦
  if parity c.records (env.recAt band.lo) (env.recAt band.hi) then K c else J c

theorem Kernel.branch_additive (env : Env) (band : Band) {K J : Kernel (Fin (2 ^ width))}
    (hK : K.Additive) (hJ : J.Additive) : (Kernel.branch env band K J).Additive := by
  intro c p hp x y
  simp only [Kernel.branch] at hp
  split at hp
  · exact hK c p hp x y
  · exact hJ c p hp x y

theorem Kernel.branch_carries (env : Env) (band : Band) {K J : Kernel (Fin (2 ^ width))}
    {P Q : Config → Prop} (hK : Carries K P Q) (hJ : Carries J P Q) :
    Carries (Kernel.branch env band K J) P Q := by
  intro c hc p hp
  simp only [Kernel.branch] at hp
  split at hp
  · exact hK c hc p hp
  · exact hJ c hc p hp

/-- Branch on one cell of the source record register. -/
noncomputable def Kernel.branchSrc (env : Env) (r : FormalRV.QParamPPM.CReg) (i : IdxExpr)
    (K J : Kernel (Fin (2 ^ width))) : Kernel (Fin (2 ^ width)) := fun c ↦
  if c.source r (env.eval i) then K c else J c

theorem Kernel.branchSrc_additive (env : Env) (r : FormalRV.QParamPPM.CReg) (i : IdxExpr)
    {K J : Kernel (Fin (2 ^ width))} (hK : K.Additive) (hJ : J.Additive) :
    (Kernel.branchSrc env r i K J).Additive := by
  intro c p hp x y
  simp only [Kernel.branchSrc] at hp
  split at hp
  · exact hK c p hp x y
  · exact hJ c p hp x y

theorem Kernel.branchSrc_carries (env : Env) (r : FormalRV.QParamPPM.CReg) (i : IdxExpr)
    {K J : Kernel (Fin (2 ^ width))} {P Q : Config → Prop} (hK : Carries K P Q)
    (hJ : Carries J P Q) : Carries (Kernel.branchSrc env r i K J) P Q := by
  intro c hc p hp
  simp only [Kernel.branchSrc] at hp
  split at hp
  · exact hK c hc p hp
  · exact hJ c hc p hp

theorem simK_condFrame {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {site : CSite} {ops : List Operand} {target : LTarget} {band : Band}
    (ht : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
    (hs : srcFree site.idx = true) (hread : lookup F site Γ.recs = some band)
    (hF : FactsHold env F) (hok : LeavesOK dc lw k callOK vctx (.leaf (.condFrame site ops)))
    (hq : QOK M qcallOK env (.stmt (.condFrame [.bits .cRec band 0] target))) :
    ∃ K, SimK E env Γ Γ (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.condFrame site ops)))
      (runBody M qcall env (.stmt (.condFrame [.bits .cRec band 0] target))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  have hconjC : Carries (Kernel.conjBy P) (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := by
    intro c hc p hp; simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  refine ⟨Kernel.branch env band (Kernel.conjBy P) (Kernel.relabel id),
    ⟨Kernel.branch_additive env band (Kernel.conjBy_additive P) (Kernel.relabel_additive id),
      fun t _ ↦ ?_, Kernel.branch_carries env band hconjC (carries_relabel_id _)⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, selectors_one, Kernel.apply, Kernel.branch, State.config]
    by_cases hb : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · simp only [hb, logicalOf, hP, if_true]; rfl
    · simp only [Bool.not_eq_true] at hb
      simp only [hb]; rfl
  · have hbit := lookup_holds env s.records t.records hF site Γ.recs _ band hread not_false hr.holds
    rw [hA.eval hs] at hbit
    have hidle : ∀ u ∈ [t], u.seam = .idle := fun u hu ↦ by
      simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
    by_cases hb : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · obtain ⟨ω, R, hPo, hqt, hsq⟩ := hr.quantum
      obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
      refine ⟨[{ s with quantum := product lw words * s.quantum *
        (product lw words).conjTranspose }], ?_, ?_⟩
      · simp only [vevalBody, vLeaf, hbit, hb, if_true, vFrame, hw]
      · simp only [Kernel.apply, Kernel.branch, State.config, hb, if_true, Kernel.conjBy,
          List.map_cons, List.map_nil]
        refine ⟨fun u hu ↦ ?_, _, rfl,
          .cons ⟨⟨ω, F2 * R * F2.conjTranspose, hPo, ?_, ?_⟩, hr.seam, hr.holds, hr.fresh, hr.mirror⟩ .nil⟩
        · simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hPV R
        · show ω.clean (product lw words * s.quantum * (product lw words).conjTranspose) = _
          rw [ω.clean_conj hoff (fun w hw ↦ (hoff w hw).conjTranspose), hsq]
          exact (ω.lifts_conj hlift (ω.lifts_conjTranspose hlift) R).symm
    · simp only [Bool.not_eq_true] at hb
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, vLeaf, hbit, hb]; rfl
      · simp only [Kernel.apply, Kernel.branch, State.config, hb, Kernel.relabel, id]
        exact ⟨hidle, [t], rfl, .cons hr .nil⟩

/-- **A-CondFrameSrc is sound**: a kept register's cell is the source's record. -/
theorem simK_condFrameSrc {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {site : CSite} {ops : List Operand} {target : LTarget}
    (ht : portTarget fam Γ.ports ops = some target) (hfree : opsFree ops = true)
    (hs : srcFree site.idx = true) (hmir : site.reg ∈ Γ.mirror)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.condFrame site ops)))
    (hq : QOK M qcallOK env (.stmt (.condFrame [.src site.reg site.idx] target))) :
    ∃ K, SimK E env Γ Γ (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.condFrame site ops)))
      (runBody M qcall env (.stmt (.condFrame [.src site.reg site.idx] target))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := hq
  have hconjC : Carries (Kernel.conjBy P) (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := by
    intro c hc p hp; simp only [Kernel.conjBy, List.mem_singleton] at hp; subst hp; exact hc
  refine ⟨Kernel.branchSrc env site.reg site.idx (Kernel.conjBy P) (Kernel.relabel id),
    ⟨Kernel.branchSrc_additive env site.reg site.idx (Kernel.conjBy_additive P)
      (Kernel.relabel_additive id), fun t _ ↦ ?_,
      Kernel.branchSrc_carries env site.reg site.idx hconjC (carries_relabel_id _)⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, selectors_src, Kernel.apply, Kernel.branchSrc, State.config]
    by_cases hb : t.source site.reg (env.eval site.idx) = true
    · simp only [hb, logicalOf, hP, if_true]; rfl
    · simp only [Bool.not_eq_true] at hb
      simp only [hb]; rfl
  · have hbit : s.records site.reg (vctx.eval site.idx) = t.source site.reg (env.eval site.idx) := by
      rw [hr.mirror site.reg hmir, hA.eval hs]
    have hidle : ∀ u ∈ [t], u.seam = .idle := fun u hu ↦ by
      simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
    by_cases hb : t.source site.reg (env.eval site.idx) = true
    · obtain ⟨ω, R, hPo, hqt, hsq⟩ := hr.quantum
      obtain ⟨F2, hPV, _, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
      refine ⟨[{ s with quantum := product lw words * s.quantum *
        (product lw words).conjTranspose }], ?_, ?_⟩
      · simp only [vevalBody, vLeaf, hbit, hb, if_true, vFrame, hw]
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hb, if_true, Kernel.conjBy,
          List.map_cons, List.map_nil]
        refine ⟨fun u hu ↦ ?_, _, rfl,
          .cons ⟨⟨ω, F2 * R * F2.conjTranspose, hPo, ?_, ?_⟩, hr.seam, hr.holds, hr.fresh,
            hr.mirror⟩ .nil⟩
        · simp only [List.mem_singleton] at hu; subst hu; exact hr.seam
        · simp only [Config.with_quantum, hqt]
          exact conj_encoded E hPV R
        · show ω.clean (product lw words * s.quantum * (product lw words).conjTranspose) = _
          rw [ω.clean_conj hoff (fun w hw ↦ (hoff w hw).conjTranspose), hsq]
          exact (ω.lifts_conj hlift (ω.lifts_conjTranspose hlift) R).symm
    · simp only [Bool.not_eq_true] at hb
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, vLeaf, hbit, hb]; rfl
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hb, Kernel.relabel, id]
        exact ⟨hidle, [t], rfl, .cons hr .nil⟩

theorem simK_guard {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    {Γ Γ₁ : LState} {site : CSite} {b : VProg} {q : Prog} {band : Band}
    {Kb : Kernel (Fin (2 ^ width))} (hs : srcFree site.idx = true)
    (hread : lookup F site Γ.recs = some band) (hF : FactsHold env F)
    (hbody : Lays fam π nchecks sums C F Γ b q Γ₁)
    (hb : SimK E env Γ Γ₁ (vevalBody (vLeaf dc lw k) vcall vctx b) (runBody M qcall env q) Kb) :
    SimK E env Γ ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩
      (vevalBody (vLeaf dc lw k) vcall vctx (.guard site b))
      (runBody M qcall env (.guard [.bits .cRec band 0] q))
      (Kernel.branch env band Kb (Kernel.relabel id)) := by
  obtain ⟨⟨hKb, hib, hcb⟩, hpb⟩ := hb
  have hcb' : Carries Kb (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := hcb
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hbody
  have hexit : ∀ {s : SState lw} {t : TState width}, Fresh env (env.recAt Γ.cur.records) Γ.recs →
      Rel E env Γ₁ s t → Rel E env ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩ s t :=
    fun hf hr ↦ rel_exitM E Γ₁.cur Γ₁.blk hpre hslots EnvAgreeOn.rfl' hf (lays_recAt env hbody)
      hppre (pmasks_inert _ b) (hpslots env) EnvAgreeOn.rfl' le_rfl rfl hr
  refine ⟨⟨Kernel.branch_additive env band hKb (Kernel.relabel_additive id), fun t ht ↦ ?_,
    Kernel.branch_carries env band hcb' (carries_relabel_id _)⟩, fun s t hr ↦ ?_⟩
  · simp only [runBody, selectors_one]
    by_cases hbit : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · simp only [hbit]
      rw [hib t ht]
      simp only [Kernel.apply, Kernel.branch, State.config, hbit, if_true]
    · simp only [Bool.not_eq_true] at hbit
      simp only [hbit]
      simp only [Kernel.apply, Kernel.branch, State.config, hbit, Kernel.relabel]; rfl
  · have hsrc := lookup_holds env s.records t.records hF site Γ.recs _ band hread not_false hr.holds
    rw [hA.eval hs] at hsrc
    by_cases hbit : parity t.records (env.recAt band.lo) (env.recAt band.hi) = true
    · obtain ⟨S', hS', hsim⟩ := hpb s t hr
      refine ⟨S', ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit, if_true]; exact hS'
      · simp only [Kernel.apply, Kernel.branch, State.config, hbit, if_true]
        exact simR_mono (fun a c hac ↦ hexit hr.fresh hac) hsim
    · simp only [Bool.not_eq_true] at hbit
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit]; rfl
      · simp only [Kernel.apply, Kernel.branch, State.config, hbit, Kernel.relabel, id]
        refine ⟨fun u hu ↦ ?_, [t], rfl, .cons ?_ .nil⟩
        · simp at hu
          rw [hu]; exact hr.seam
        · exact rel_exitM E Γ₁.cur Γ₁.blk (Γ₁ := Γ) (pre := []) rfl (by simp [CoveredBy])
            EnvAgreeOn.rfl' hr.fresh (lays_recAt env hbody) (ppre := []) rfl
            (pmasks_inert _ b) (by simp) EnvAgreeOn.rfl' (lays_logical env hbody)
            (lays_mirror hbody).symm hr

/-- **A-GuardSrc is sound**: the guard branches on a kept register's cell, which is the source's
record. -/
theorem simK_guardSrc {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    {Γ Γ₁ : LState} {site : CSite} {b : VProg} {q : Prog}
    {Kb : Kernel (Fin (2 ^ width))} (hs : srcFree site.idx = true) (hmir : site.reg ∈ Γ.mirror)
    (hbody : Lays fam π nchecks sums C F Γ b q Γ₁)
    (hb : SimK E env Γ Γ₁ (vevalBody (vLeaf dc lw k) vcall vctx b) (runBody M qcall env q) Kb) :
    SimK E env Γ ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩
      (vevalBody (vLeaf dc lw k) vcall vctx (.guard site b))
      (runBody M qcall env (.guard [.src site.reg site.idx] q))
      (Kernel.branchSrc env site.reg site.idx Kb (Kernel.relabel id)) := by
  obtain ⟨⟨hKb, hib, hcb⟩, hpb⟩ := hb
  have hcb' : Carries Kb (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := hcb
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hbody
  have hexit : ∀ {s : SState lw} {t : TState width}, Fresh env (env.recAt Γ.cur.records) Γ.recs →
      Rel E env Γ₁ s t → Rel E env ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
        pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩ s t :=
    fun hf hr ↦ rel_exitM E Γ₁.cur Γ₁.blk hpre hslots EnvAgreeOn.rfl' hf (lays_recAt env hbody)
      hppre (pmasks_inert _ b) (hpslots env) EnvAgreeOn.rfl' le_rfl rfl hr
  refine ⟨⟨Kernel.branchSrc_additive env site.reg site.idx hKb (Kernel.relabel_additive id),
    fun t ht ↦ ?_, Kernel.branchSrc_carries env site.reg site.idx hcb' (carries_relabel_id _)⟩,
    fun s t hr ↦ ?_⟩
  · simp only [runBody, selectors_src]
    by_cases hbit : t.source site.reg (env.eval site.idx) = true
    · simp only [hbit]
      rw [hib t ht]
      simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, if_true]
    · simp only [Bool.not_eq_true] at hbit
      simp only [hbit]
      simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, Kernel.relabel]; rfl
  · have hsrc : s.records site.reg (vctx.eval site.idx) = t.source site.reg (env.eval site.idx) := by
      rw [hr.mirror site.reg hmir, hA.eval hs]
    by_cases hbit : t.source site.reg (env.eval site.idx) = true
    · obtain ⟨S', hS', hsim⟩ := hpb s t hr
      refine ⟨S', ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit, if_true]; exact hS'
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, if_true]
        exact simR_mono (fun a c hac ↦ hexit hr.fresh hac) hsim
    · simp only [Bool.not_eq_true] at hbit
      refine ⟨[s], ?_, ?_⟩
      · simp only [vevalBody, hsrc, hbit]; rfl
      · simp only [Kernel.apply, Kernel.branchSrc, State.config, hbit, Kernel.relabel, id]
        refine ⟨fun u hu ↦ ?_, [t], rfl, .cons ?_ .nil⟩
        · simp at hu
          rw [hu]; exact hr.seam
        · exact rel_exitM E Γ₁.cur Γ₁.blk (Γ₁ := Γ) (pre := []) rfl (by simp [CoveredBy])
            EnvAgreeOn.rfl' hr.fresh (lays_recAt env hbody) (ppre := []) rfl
            (pmasks_inert _ b) (by simp) EnvAgreeOn.rfl' (lays_logical env hbody)
            (lays_mirror hbody).symm hr

/-! ## §4. The measurement rule -/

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

theorem flatMap_checks_length (hchecks : ∀ b, (M.checks b).length = nchecks) :
    ∀ l : List (String × Nat), (l.flatMap M.checks).length = l.length * nchecks
  | [] => by simp
  | b :: l => by
      simp only [List.flatMap_cons, List.length_append, hchecks, flatMap_checks_length hchecks l,
        List.length_cons, Nat.succ_mul]
      omega

theorem encoded_codespace (hM : M.Laws) (blocks : List (String × Nat))
    (hfix : ∀ S ∈ blocks.flatMap M.checks, S * E.V = E.V) (ρ : Density lw) :
    M.InCodespace blocks (encodeDensity E.V ρ) := by
  intro b hb S hS
  have hSV := hfix S (List.mem_flatMap.mpr ⟨b, hb, hS⟩)
  have hSh := hM.check_hermitian b S hS
  have hVS : E.V.conjTranspose * S = E.V.conjTranspose := by
    have := congrArg Matrix.conjTranspose hSV
    rw [Matrix.conjTranspose_mul, hSh] at this
    exact this
  constructor
  · simp only [encodeDensity, ← Matrix.mul_assoc, hSV]
  · simp only [encodeDensity, Matrix.mul_assoc, hVS]

theorem measure_encoded {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hP : P.conjTranspose = P)
    (hPV : P * E.V = E.V * F) (ρ : Density lw) (b : Bool) :
    sourceBranch P (encodeDensity E.V ρ) b =
      encodeDensity E.V (projHalf F b * ρ * projHalf F b) := by
  have hF := logical_hermitian_of E hP hPV
  have h := measurement_transport E.V P F hPV b ρ
  rw [projHalf_hermitian P hP, projHalf_hermitian F hF] at h
  exact h

/-- The measurement block, into `RelAt`: every register cell but the measured slot's still reads
as the source's records. -/
theorem simK_measureAt (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * ((parentBlocks (env.target target)).length * nchecks))
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) :
    ∃ K, SimKR (Rel E env Γ)
      (RelAt E env
        { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
          ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } (dst.reg, env.eval dst.idx))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.measure ops dst)))
      (runBody M qcall env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨P, hP⟩ := qok_surgery hq
  set m := Γ.cur.merged π target Γ.blk
  set R := π.rounds
  have hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R := by
    simp only [m, Cursors.merged, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1 := by
    simp only [m, Cursors.merged, Cursors.helper, Env.eval_add, Env.eval_lit]
  have hrounds : env.eval (.lit R) = R := Env.eval_lit env R
  have hsyn : env.eval (Γ.cur.syndrome width).hi - env.eval (Γ.cur.syndrome width).lo =
      R * ((parentBlocks (env.target target)).flatMap M.checks).length := by
    have hw' := hwidth env
    rw [flatMap_checks_length hchecks]
    simp only [Cursors.syndrome, Env.eval_add, hw']
    omega
  obtain ⟨himp, hcarry⟩ := block_implements M env qcall target m (.lit R) (Γ.cur.syndrome width)
    (Γ.cur.parent π width) P hP R hR hout hhelper hrounds hsyn
  refine ⟨blockKernel M env target m P R (Γ.cur.syndrome width),
    ⟨blockKernel_additive M env target m P R _, himp, hcarry⟩, fun s t hr ↦ ?_⟩
  -- the branch's wiring, and the product on both sides
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  obtain ⟨F2, hPV, hfix, hlift, hoff⟩ := request E hA hPo ht hfree hw hP
  -- the target run, from the template theorem
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := t
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  obtain ⟨L, hL, hmix⟩ := surgeryBlock_measures M env hM qcall target m (.lit R)
    (Γ.cur.syndrome width) (Γ.cur.parent π width) P hP R hR hout hhelper hrounds hsyn
    (encodeDensity E.V Rx) (encoded_codespace E hM _ hfix _) tr ty tsrc
  have hKL : (blockKernel M env target m P R (Γ.cur.syndrome width)).apply
      ⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ = L := by
    have := himp ⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ rfl
    rw [hL] at this
    exact (Except.ok.inj this).symm
  -- the source run
  set F := product lw words
  set i := vctx.eval dst.idx
  have hidx : env.eval dst.idx = i := hA.eval hdst
  refine ⟨[false, true].map fun b ↦ FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
      (projHalf F b * s.quantum * projHalf F b), ?_, ?_⟩
  · simp only [vevalBody, vLeaf, hw]; rfl
  refine ⟨fun u hu ↦ ?_, _, hKL ▸ hmix, ?_⟩
  · simp only [Kernel.apply, List.mem_map] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    exact hcarry _ rfl p hp
  -- each measurement branch is related to its surgery outcome
  have hrecAt : env.recAt m.mout.lo = env.recAt Γ.cur.records := rfl
  have hsel_lo : env.recAt (Γ.cur.selector π).lo = env.recAt Γ.cur.records + 2 * R - 2 := by
    simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
      Env.eval_lit]
    omega
  have hsel_hi : env.recAt (Γ.cur.selector π).hi = env.recAt Γ.cur.records + 2 * R := by
    simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hadv : env.recAt (Γ.cur.advance π reserve).records = env.recAt Γ.cur.records + 2 * R := by
    simp only [Env.recAt, Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hrel : ∀ b, RelAt E env
      (⟨Γ.cur.advance π reserve, .bound dst (Γ.cur.selector π) :: Γ.recs, Γ.ports, Γ.blk + 1,
        Γ.mirror⟩ : LState) (dst.reg, env.eval dst.idx)
      (FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
        (projHalf F b * s.quantum * projHalf F b))
      (surgeryOutcome P (encodeDensity E.V Rx) tr ty tsrc (env.recAt m.mout.lo)
        (env.synAt (Γ.cur.syndrome width).lo) R
        (R * ((parentBlocks (env.target target)).flatMap M.checks).length) b) := by
    intro b
    refine ⟨⟨ω, projHalf F2 b * Rx * projHalf F2 b, ⟨hPo.lfam, hPo.data, hPo.holds, hPo.below⟩,
      ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
    · simp only [surgeryOutcome, Config.with_quantum, encoded]
      rw [measure_encoded E (hM.logical_hermitian _ P hP) hPV]
    · show ω.clean (projHalf F b * s.quantum * projHalf F b) = _
      rw [ω.clean_conj (fun w hw ↦ offWire_projHalf (hoff w hw) b)
        (fun w hw ↦ offWire_projHalf (hoff w hw) b), hsq]
      exact (ω.lifts_conj (lifts_projHalf hlift b) (lifts_projHalf hlift b) Rx).symm
    · refine ⟨fun _ ↦ ?_, ?_⟩
      · simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write, surgeryOutcome, Config.with, hidx,
          hrecAt, hsel_lo, hsel_hi]
        rw [if_pos ⟨trivial, trivial⟩]
        exact (final_pair_parity tr _ b R hR).symm
      · refine holds_frame env (env.recAt Γ.cur.records) s.records _ tr _
          (fun j hj ↦ mergedRecords_below tr _ b R j hj) Γ.recs _ (fun r j hrj ↦ ?_) hr.fresh
          (holds_weaken _ _ _ _ _ _ (fun _ _ h ↦ h.elim) hr.holds)
        simp only [Entry.hides, false_or, not_and] at hrj
        simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write]
        split_ifs with hc
        · exact absurd (hc.2.trans hidx.symm) (hrj hc.1)
        · rfl
    · refine ⟨by rw [hsel_hi, hadv], fresh_mono _ ?_ _ hr.fresh⟩
      rw [hadv]; exact Nat.le_add_right _ _
    · -- every cell but the measured slot's is unchanged on both sides
      intro r hr' j hj
      simp only [surgeryOutcome, Config.with, FormalRV.QParamPPM.Instrument.measuredState,
        FormalRV.QParamPPM.Instrument.State.write]
      split_ifs with hc
      · exact absurd (Prod.ext hc.1 (hc.2.trans hidx.symm)) hj
      · exact congrFun (hr.mirror r hr') j
  exact .cons (hrel false) (.cons (hrel true) .nil)

/-- **A-Measure is sound**, for a register the program does not keep in the source record
register. -/
theorem simK_measure (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * ((parentBlocks (env.target target)).length * nchecks))
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width)))
    (hmir : dst.reg ∉ Γ.mirror) :
    ∃ K, SimK E env Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.measure ops dst)))
      (runBody M qcall env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) K := by
  obtain ⟨K, hK⟩ := simK_measureAt E vcall qcall callOK qcallOK hM hchecks hR hA Γ width reserve
    ht hfree hdst hwidth hok hq
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ h.rel hmir)⟩

/-- The store after a measurement: the measured slot's cell takes the outcome its new binding
holds, and every other cell keeps its value. -/
theorem simKR_store {env : Env} {cur : Cursors} {recs : List Entry} {ports : List PEntry}
    {blk : Nat} {mir : List FormalRV.QParamPPM.CReg} {dst : CSite} {band : Band} :
    SimKR (RelAt E env ⟨cur, .bound dst band :: recs, ports, blk, mir⟩ (dst.reg, env.eval dst.idx))
      (Rel E env ⟨cur, .bound dst band :: recs, ports, blk, mir⟩)
      FormalRV.QParamPPM.Instrument.pureStep
      (runBody M qcall env (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec band 0))))
      (Kernel.relabel fun c ↦ { c with source := (writeSource c.source dst.reg (env.eval dst.idx)
        (parity c.records (env.recAt band.lo) (env.recAt band.hi))) }) := by
  refine ⟨⟨Kernel.relabel_additive _, fun t _ ↦ ?_, fun c hc p hp ↦ ?_⟩, fun s t hr ↦ ?_⟩
  · simp only [runBody, stmt, selector]; rfl
  · simp only [Kernel.relabel, List.mem_singleton] at hp; subst hp; exact hc
  · refine ⟨[s], rfl, fun u hu ↦ ?_, _, rfl, .cons ⟨hr.quantum, hr.seam, hr.holds, hr.fresh, ?_⟩ .nil⟩
    · simp only [Kernel.apply, Kernel.relabel, List.map_cons, List.map_nil,
        List.mem_singleton] at hu
      subst hu; exact hr.seam
    · intro r hr'
      funext j
      show writeSource t.source dst.reg (env.eval dst.idx)
          (parity t.records (env.recAt band.lo) (env.recAt band.hi)) r j = s.records r j
      unfold writeSource
      by_cases hrd : r = dst.reg
      · subst hrd
        rw [Function.update_self]
        by_cases hj : j = env.eval dst.idx
        · subst hj
          rw [Function.update_self]
          exact (hr.holds.1 not_false).symm
        · rw [Function.update_of_ne hj]
          exact hr.mirror _ hr' j (fun he ↦ hj (congrArg Prod.snd he))
      · rw [Function.update_of_ne hrd]
        exact hr.mirror r hr' j (fun he ↦ hrd (congrArg Prod.fst he))

/-- **A-MeasureStore is sound**: the measurement block, then the store, keep the relation. -/
theorem simK_measureStore (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env) (Γ : LState)
    {ops : List Operand} {dst : CSite} {target : LTarget}
    (width reserve : IdxExpr) (ht : portTarget fam Γ.ports ops = some target)
    (hfree : opsFree ops = true) (hdst : srcFree dst.idx = true)
    (hwidth : ∀ env : Env, env.eval width =
      π.rounds * ((parentBlocks (env.target target)).length * nchecks))
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.measure ops dst)))
    (hq : QOK M qcallOK env (surgeryBlock target (Γ.cur.merged π target Γ.blk)
        (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))) :
    ∃ K, SimK E env Γ
      { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
        ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror }
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.measure ops dst)))
      (runBody M qcall env (.seq (surgeryBlock target (Γ.cur.merged π target Γ.blk)
          (.lit π.rounds) (Γ.cur.syndrome width) (Γ.cur.parent π width))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0))))) K := by
  obtain ⟨K, hK⟩ := simK_measureAt E vcall qcall callOK qcallOK hM hchecks hR hA Γ width reserve
    ht hfree hdst hwidth hok hq
  refine ⟨_, simKR_congr (simKR_follow hK (simKR_store E qcall)) ?_ ?_⟩
  · funext s'; exact (instrument_follow_pureStep _).symm
  · funext t'; rfl

/-! ## §4a'. The destructive readout (docs §8.10) -/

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
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]

/-- Below the band, the records are unchanged. -/
theorem readoutRecords_below (r : Nat → Bool) (lo w : Nat) (b : Bool) (j : Nat) (hj : j < lo) :
    readoutRecords r lo w b j = r j := by
  simp only [readoutRecords]
  rw [if_neg (by omega), if_neg (by omega)]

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
  simp only [readoutBlock, runBody_seq, runBody_stmt, stmt, logicalOf, hP, if_pos hw]
  rfl

/-- The readout, into `RelAt`: every register cell but the measured slot's still reads as the
source's records. -/
theorem simK_readoutAt (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w))) :
    ∃ K, SimKR (Rel E env Γ) (RelAt E env (Γ.afterReadout dst e w) (dst.reg, env.eval dst.idx))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (readoutBlock f (Γ.cur.readoutBand w))) K := by
  obtain ⟨words, hw⟩ := hok
  obtain ⟨Pm, hP⟩ := qok_readout hq
  have hlo : env.recAt (Γ.cur.readoutBand w).lo = env.recAt Γ.cur.records := rfl
  have hhi : env.recAt (Γ.cur.readoutBand w).hi = env.recAt Γ.cur.records + w := by
    simp only [Cursors.readoutBand, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have hwid : env.eval (Γ.cur.readoutBand w).hi - env.eval (Γ.cur.readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  have hadv : env.recAt (Γ.afterReadout dst e w).cur.records = env.recAt Γ.cur.records + w := by
    simp only [LState.afterReadout, Env.recAt, Env.eval_add, Env.eval_lit]; omega
  have himp := readout_implements qcall env f (Γ.cur.readoutBand w) hP (by rw [hwid]; exact hw0)
  rw [hwid] at himp
  refine ⟨Kernel.readout Pm (env.recAt Γ.cur.records) w,
    ⟨Kernel.readout_additive Pm _ w, himp, fun c hc p hp ↦ ?_⟩, fun s t hr ↦ ?_⟩
  · simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hc
  -- the branch's wiring, and the product on both sides
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  have hfree' : opsFree [.port e kind] = true := by simp [opsFree, hfree]
  obtain ⟨F2, hPV, hfix, hlift, hoff⟩ := request E hA hPo ht hfree' hw hP
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := t
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  -- the source run
  set F := product lw words
  set i := vctx.eval dst.idx
  have hidx : env.eval dst.idx = i := hA.eval hdst
  refine ⟨[false, true].map fun b ↦ FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
      (projHalf F b * s.quantum * projHalf F b), ?_, ?_⟩
  · simp only [vevalBody, vLeaf, hw]; rfl
  refine ⟨fun u hu ↦ ?_, _, rfl, ?_⟩
  · simp only [Kernel.apply, Kernel.readout, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> rfl
  have hPo' : PortsOK dc k env (Γ.afterReadout dst e w) ω :=
    ⟨hPo.lfam, hPo.data, ⟨trivial, pholds_weaken env dc k ω Γ.ports _ _ (fun _ h ↦ h.elim)
      hPo.holds⟩, hPo.below⟩
  have hrel : ∀ b, RelAt E env (Γ.afterReadout dst e w) (dst.reg, env.eval dst.idx)
      (FormalRV.QParamPPM.Instrument.measuredState s dst.reg i b
        (projHalf F b * s.quantum * projHalf F b))
      (({ (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width).config with
          records := readoutRecords tr (env.recAt Γ.cur.records) w b } : Config).with
        ((projHalf Pm b * discardAncilla (encodeDensity E.V Rx ⊗ₖ zeroState) * projHalf Pm b) ⊗ₖ
          zeroState)) := by
    intro b
    refine ⟨⟨ω, projHalf F2 b * Rx * projHalf F2 b, hPo', ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
    · have hme := measure_encoded E (hM.logical_hermitian _ Pm hP) hPV Rx b
      simp only [sourceBranch] at hme
      simp only [Config.with_quantum, encoded, discardAncilla_tensor, zeroState_trace, one_smul,
        hme]
    · show ω.clean (projHalf F b * s.quantum * projHalf F b) = _
      rw [ω.clean_conj (fun w hw ↦ offWire_projHalf (hoff w hw) b)
        (fun w hw ↦ offWire_projHalf (hoff w hw) b), hsq]
      exact (ω.lifts_conj (lifts_projHalf hlift b) (lifts_projHalf hlift b) Rx).symm
    · refine ⟨fun _ ↦ ?_, ?_⟩
      · simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write, Config.with, State.config, hidx]
        rw [if_pos ⟨trivial, trivial⟩, hlo, hhi]
        exact (readoutRecords_parity tr _ w b hw0).symm
      · refine holds_frame env (env.recAt Γ.cur.records) s.records _ tr _
          (fun j hj ↦ readoutRecords_below tr _ w b j hj) Γ.recs _ (fun r j hrj ↦ ?_) hr.fresh
          (holds_weaken _ _ _ _ _ _ (fun _ _ h ↦ h.elim) hr.holds)
        simp only [Entry.hides, false_or, not_and] at hrj
        simp only [FormalRV.QParamPPM.Instrument.measuredState,
          FormalRV.QParamPPM.Instrument.State.write]
        split_ifs with hc
        · exact absurd (hc.2.trans hidx.symm) (hrj hc.1)
        · rfl
    · refine ⟨by rw [hhi, hadv], fresh_mono _ ?_ _ hr.fresh⟩
      rw [hadv]; exact Nat.le_add_right _ _
    · intro r hr' j hj
      simp only [Config.with, State.config, FormalRV.QParamPPM.Instrument.measuredState,
        FormalRV.QParamPPM.Instrument.State.write]
      split_ifs with hc
      · exact absurd (Prod.ext hc.1 (hc.2.trans hidx.symm)) hj
      · exact congrFun (hr.mirror r hr') j
  exact .cons (hrel false) (.cons (hrel true) .nil)

/-- **A-Readout is sound**, for a register the program does not keep. -/
theorem simK_readout (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w)))
    (hmir : dst.reg ∉ Γ.mirror) :
    ∃ K, SimK E env Γ (Γ.afterReadout dst e w)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (readoutBlock f (Γ.cur.readoutBand w))) K := by
  obtain ⟨K, hK⟩ := simK_readoutAt E vcall qcall callOK qcallOK hM hA Γ ht hfree hdst hw0 hok hq
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ h.rel hmir)⟩

/-- **A-ReadoutStore is sound**: the readout, then the store, keep the relation. -/
theorem simK_readoutStore (hM : M.Laws) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState)
    {e : IdxExpr} {kind : FormalRV.PPM.Prog.PKind} {dst : CSite} {f : LFactor} {w : Nat}
    (ht : portTarget fam Γ.ports [.port e kind] = some [f]) (hfree : srcFree e = true)
    (hdst : srcFree dst.idx = true) (hw0 : 0 < w)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.readout e kind dst)))
    (hq : QOK M qcallOK env (readoutBlock f (Γ.cur.readoutBand w))) :
    ∃ K, SimK E env Γ (Γ.afterReadout dst e w)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.readout e kind dst)))
      (runBody M qcall env (.seq (readoutBlock f (Γ.cur.readoutBand w))
        (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0))))) K := by
  obtain ⟨K, hK⟩ := simK_readoutAt E vcall qcall callOK qcallOK hM hA Γ ht hfree hdst hw0 hok hq
  refine ⟨_, simKR_congr (simKR_follow hK (simKR_store E qcall)) ?_ ?_⟩
  · funext s'; exact (instrument_follow_pureStep _).symm
  · funext t'; rfl

/-! ## §4b. The preparation rule -/

/-- A delivered channel on the blocks, after the helper is discarded. -/
noncomputable def Kernel.deliver
    (ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Kernel (Fin (2 ^ width)) := fun c ↦
  [(c, fun q ↦ ch (discardAncilla q) ⊗ₖ zeroState)]

theorem Kernel.deliver_additive
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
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
    {ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (hch : M.deliver (deliveryOf sp) (env.logicalFamily,
      env.frame.logical + env.eval band.lo, env.frame.logical + env.eval band.hi) = some ch)
    (t : TState width) (ht : t.seam = .idle) :
    stmt M env (prepStmt sp band) t =
      pureStep { t with quantum := ch (discardAncilla t.quantum) ⊗ₖ zeroState } := by
  cases sp <;> simp only [prepStmt, stmt, deliveryOf] at hch ⊢ <;> rw [ht, hch]

theorem simK_prepare (hk : 0 < k) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {sp : FormalRV.QParamPPM.MagicSpecies} {slot : IdxExpr}
    (hslot : srcFree slot = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.prepare sp slot)))
    (hq : QOK M qcallOK env (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
      (.stmt (prepStmt sp (Γ.cur.prepBand sp))))) :
    ∃ K, SimK E env Γ (Γ.afterPrep sp slot)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.prepare sp slot)))
      (runBody M qcall env (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
        (.stmt (prepStmt sp (Γ.cur.prepBand sp))))) K := by
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have htuple : (env.logicalFamily, env.frame.logical + env.eval (Γ.cur.prepBand sp).lo,
      env.frame.logical + env.eval (Γ.cur.prepBand sp).hi) = ("LogicalAncilla", b, b + arity sp) := by
    simp only [Cursors.prepBand, Env.eval_add, Env.eval_lit, hA.lfam, hbdef, Nat.add_assoc]
  obtain ⟨ch, hch⟩ := (stmtOK_prep env sp _).mp hq.2
  rw [htuple] at hch
  obtain ⟨hb, hadd, hact⟩ := E.deliver sp b ch hch
  have hch' : M.deliver (deliveryOf sp) (env.logicalFamily,
      env.frame.logical + env.eval (Γ.cur.prepBand sp).lo,
      env.frame.logical + env.eval (Γ.cur.prepBand sp).hi) = some ch := by
    rw [htuple]; exact hch
  refine ⟨Kernel.deliver ch, ⟨Kernel.deliver_additive hadd, fun t ht ↦ ?_, fun c hc p hp ↦ ?_⟩,
    fun s t hr ↦ ?_⟩
  · rw [runBody_seq, runBody_stmt, stmt, follow_pure, runBody_stmt, stmt_prep env sp _ hch' t ht]
    rfl
  · simp only [Kernel.deliver, List.mem_singleton] at hp; subst hp; exact hc
  · obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
    have hcap : dc + vctx.eval slot + arity sp ≤ lw := hok
    have hsv : env.eval slot = vctx.eval slot := hA.eval hslot
    set W := FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + vctx.eval slot)
      (arity sp) hcap
    set W2 : Fin (arity sp) → Fin lw := fun t ↦ ⟨ancWire dc k (b + t) 0, hb t⟩
    obtain ⟨i2, i1, hfresh, hPo'⟩ := portsOK_prep hk hPo sp slot W2 W (fun t ↦ rfl)
      (fun t ↦ by simp [W, FormalRV.Compile.CanonicalPreparationChart.boundedPorts, hsv,
        Nat.add_assoc])
    have hview := ω.view_prep i2 i1 hfresh (fun p ↦ ket sp (bits.symm p)) Rx
    refine ⟨[{ s with quantum := prepW lw W (fun p ↦ ket sp (bits.symm p)) s.quantum }], ?_, ?_⟩
    · simp only [vevalBody, vLeaf, CanonicalPreparation.carrier, dif_pos hcap,
        WireView.carrier_channel]
      rfl
    · refine ⟨fun u hu ↦ ?_, _, rfl, .cons ⟨⟨ω.rebind W2 W i1,
        prepW lw W2 (fun p ↦ ket sp (bits.symm p)) Rx, hPo', ?_, ?_⟩, hr.seam, hr.holds,
        hr.fresh, hr.mirror⟩ .nil⟩
      · simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu; exact hr.seam
      · simp only [Config.with_quantum, hqt, encoded, discardAncilla_tensor, zeroState_trace,
          one_smul, hact]
      · show (ω.rebind W2 W i1).clean (prepW lw W (fun p ↦ ket sp (bits.symm p)) s.quantum) = _
        rw [ω.clean_rebind i2 i1 hfresh, hsq, hview]

/-! ## §5. The parameter branch -/

theorem simulates_ite {Γ Γ₁ Γ₂ : LState} {p : GPred} {a b : VProg} {qa qb : Prog}
    {g : IdxExpr} {gv ev : String}
    (hg : ∀ (σ : VarEnv) (aenv : ArrEnv), g.eval σ aenv = if p.eval σ aenv then 1 else 0)
    (hgfree : srcFree g = true) (hgv : reserved gv = true) (hev : reserved ev = true)
    (hgvΓ : gv ∉ Γ.freeVars) (hevΓ : ev ∉ (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars)
    (hgvF : gv ∉ factsFV F) (hevF : ev ∉ factsFV F)
    (hgvC : gv ∉ C.freeVars []) (hevC : ev ∉ C.freeVars [])
    (ha : Lays fam π nchecks sums C (.nz g :: F) Γ a qa Γ₁)
    (hb : Lays fam π nchecks sums C (.nz (.sub (.lit 1) g) :: F) ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
      b qb Γ₂)
    (hgv₁' : gv ∉ Γ₁.cur.freeVars) (hev₂' : ev ∉ Γ₂.cur.freeVars)
    (iha : Simulates E vcall qcall R P callOK qcallOK C bound (.nz g :: F) Γ Γ₁ a qa)
    (ihb : Simulates E vcall qcall R P callOK qcallOK C bound (.nz (.sub (.lit 1) g) :: F)
      ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ Γ₂ b qb) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ
      { Γ₂ with recs := (written sums a ++ written sums b).map .barrier ++ Γ.recs
                ports := (pmasks sums a ++ pmasks sums b) ++ Γ.ports }
      (.ite p a b)
      (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  have hgv₁ : gv ∉ Γ₁.cur.logical.freeVars [] := fun h ↦ hgv₁' (by simp [Cursors.freeVars, h])
  have hev₂ : ev ∉ Γ₂.cur.logical.freeVars [] := fun h ↦ hev₂' (by simp [Cursors.freeVars, h])
  have hgeval : env.eval g = if p.eval vctx.scope vctx.aenv then 1 else 0 := by
    rw [hA.eval hgfree]; exact hg _ _
  have hcur : env.recAt Γ.cur.records ≤ env.recAt Γ₂.cur.records := by
    have h₁ := lays_recAt env ha
    have h₂ := lays_recAt env hb
    exact le_trans h₁ h₂
  have hlog₂ : env.eval Γ₁.cur.logical ≤ env.eval Γ₂.cur.logical := by
    have := lays_logical env hb; exact this
  by_cases hp : p.eval vctx.scope vctx.aenv = true
  · -- the first arm runs once, the second never
    rw [hp, if_pos rfl] at hgeval
    simp only [LeavesOK, hp, if_true] at hok
    have hqa : QOK M qcallOK (env.bind gv 0) qa := by
      have := hq.1 0 (by rw [hgeval]; simp)
      simpa using this
    have hag : EnvAgreeOn Γ.freeVars env (env.bind gv 0) := envAgreeOn_bind env hgvΓ 0
    have hgb : (env.bind gv 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hgv) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind gv 0).eval C = env.eval C :=
      (envAgreeOn_bind env hgvC 0).eval (fun x hx ↦ hx)
    obtain ⟨Ka, hKa⟩ := iha vctx (env.bind gv 0) (agrees_bind_reserved hA hgv 0)
      (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
      (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx')) hok hqa
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind gv 0).eval g ≠ 0
          rw [hgb, hgeval]; exact one_ne_zero
        · exact factsHold_bind hgvF 0 hF f hf)
      (by rw [hCb]; exact hC)
    have hqrun : runBody M qcall env
        (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) =
          runBody M qcall (env.bind gv 0) qa := by
      funext t
      rw [runBody_seq, runBody_forRange_one M env qcall gv (.lit 0) g qa
        (by rw [hgeval, Env.eval_lit]),
        runBody_forRange_zero M env qcall ev (.lit 0) (.sub (.lit 1) g) qb
          (by rw [Env.eval_sub, hgeval, Env.eval_lit, Env.eval_lit]), Env.eval_lit,
        follow_pureStep]
    have hv : vevalBody (vLeaf dc lw k) vcall vctx (.ite p a b) =
        vevalBody (vLeaf dc lw k) vcall vctx a := by
      funext s; simp only [vevalBody, hp, if_true]
    refine ⟨Ka, simKR_congr ⟨hKa.1, fun s t hr ↦ ?_⟩ hv hqrun⟩
    obtain ⟨pre, hpre, hslots⟩ := lays_recs ha
    obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks ha
    obtain ⟨S', hS', hsim⟩ := hKa.2 s t (rel_move E rfl rfl rfl
      (hag.mono (fun x hx ↦ recs_mem_freeVars hx))
      (hag.mono (fun x hx ↦ ports_mem_freeVars hx))
      (le_of_eq (hag.recAt (fun x hx ↦ records_mem_freeVars hx)).symm)
      (le_of_eq (hag.eval (fun x hx ↦ logical_mem_freeVars hx)).symm) hr)
    refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ?_) hsim⟩
    have hlog : (env.bind gv 0).eval Γ₁.cur.logical ≤ env.eval Γ₂.cur.logical := by
      rw [(envAgreeOn_bind env hgv₁ 0).eval (fun x hx ↦ hx)]; exact hlog₂
    refine rel_exitM E Γ₂.cur Γ₂.blk hpre (hslots.mono (fun w hw ↦ List.mem_append_left _ hw))
      (hag.mono (fun x hx ↦ recs_mem_freeVars hx)).symm hr.fresh hcur hppre
      (fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert _ a m) (pmasks_inert _ b m))
      (fun e he i hh ↦ ?_) (hag.mono (fun x hx ↦ ports_mem_freeVars hx)).symm hlog
      ((lays_mirror ha).trans (lays_mirror hb).symm) hr'
    obtain ⟨m, hm, hmh⟩ := hpslots (env.bind gv 0) e he i hh
    have hgm : gv ∉ m.freeVars := fun hx ↦ by
      have := pmasks_free _ a m hm gv hx
      rw [hgv] at this
      cases this
    rw [PEntry.hides_congr (envAgreeOn_bind env hgm 0)] at hmh
    exact ⟨m, List.mem_append_left _ hm, hmh⟩
  · -- the first arm never runs, the second once
    have hp' : p.eval vctx.scope vctx.aenv = false := by simpa using hp
    rw [hp'] at hgeval
    simp only [Bool.false_eq_true, if_false] at hgeval
    simp only [LeavesOK, hp', Bool.false_eq_true, if_false] at hok
    have hqb : QOK M qcallOK (env.bind ev 0) qb := by
      have := hq.2 0 (by rw [Env.eval_sub, hgeval]; simp)
      simpa using this
    have hag : EnvAgreeOn (⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars env
        (env.bind ev 0) :=
      envAgreeOn_bind env hevΓ 0
    have hgb : (env.bind ev 0).eval g = env.eval g :=
      (envAgreeOn_bind env (not_mem_of_srcFree hgfree hev) 0).eval (fun x hx ↦ hx)
    have hCb : (env.bind ev 0).eval C = env.eval C :=
      (envAgreeOn_bind env hevC 0).eval (fun x hx ↦ hx)
    obtain ⟨Kb, hKb⟩ := ihb vctx (env.bind ev 0) (agrees_bind_reserved hA hev 0)
      (hvis.mono fun x hx ↦ vbelow_ite_right hx) hglob
      (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx')) hok hqb
      (fun f hf ↦ by
        rcases List.mem_cons.mp hf with rfl | hf
        · show (env.bind ev 0).eval (.sub (.lit 1) g) ≠ 0
          rw [Env.eval_sub, hgb, hgeval, Env.eval_lit]; exact one_ne_zero
        · exact factsHold_bind hevF 0 hF f hf)
      (by rw [hCb]; exact hC)
    have hqrun : runBody M qcall env
        (.seq (.forRange gv (.lit 0) g qa) (.forRange ev (.lit 0) (.sub (.lit 1) g) qb)) =
          runBody M qcall (env.bind ev 0) qb := by
      funext t
      rw [runBody_seq, runBody_forRange_zero M env qcall gv (.lit 0) g qa
        (by rw [hgeval, Env.eval_lit]), follow_pure,
        runBody_forRange_one M env qcall ev (.lit 0) (.sub (.lit 1) g) qb
          (by rw [Env.eval_sub, hgeval, Env.eval_lit, Env.eval_lit]), Env.eval_lit]
    have hv : vevalBody (vLeaf dc lw k) vcall vctx (.ite p a b) =
        vevalBody (vLeaf dc lw k) vcall vctx b := by
      funext s; simp only [vevalBody, hp']; rfl
    refine ⟨Kb, simKR_congr ⟨hKb.1, fun s t hr ↦ ?_⟩ hv hqrun⟩
    obtain ⟨pre, hpre, hslots⟩ := lays_recs hb
    obtain ⟨ppre, hppre, hpslots⟩ := lays_pmasks hb
    have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) env (env.bind ev 0) :=
      hag.mono (fun x hx ↦ recs_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) env (env.bind ev 0) :=
      hag.mono (fun x hx ↦ ports_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hrec : (env.bind ev 0).recAt Γ₁.cur.records = env.recAt Γ₁.cur.records :=
      hag.recAt (fun x hx ↦ records_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have hlg : (env.bind ev 0).eval Γ₁.cur.logical = env.eval Γ₁.cur.logical :=
      hag.eval (fun x hx ↦ logical_mem_freeVars (Γ := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) hx)
    have henter : env.recAt Γ.cur.records ≤ (env.bind ev 0).recAt Γ₁.cur.records := by
      rw [hrec]; exact lays_recAt env ha
    have hlenter : env.eval Γ.cur.logical ≤ (env.bind ev 0).eval Γ₁.cur.logical := by
      rw [hlg]; exact lays_logical env ha
    obtain ⟨S', hS', hsim⟩ := hKb.2 s t
      (rel_move E (Γ := Γ) (Γ' := ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩) rfl rfl rfl hagr hagp henter
        hlenter hr)
    refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ?_) hsim⟩
    have hlog : (env.bind ev 0).eval Γ₂.cur.logical ≤ env.eval Γ₂.cur.logical :=
      le_of_eq ((envAgreeOn_bind env hev₂ 0).eval (fun x hx ↦ hx))
    refine rel_exitM E Γ₂.cur Γ₂.blk hpre (hslots.mono (fun w hw ↦ List.mem_append_right _ hw))
      hagr.symm hr.fresh hcur hppre
      (fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert _ a m) (pmasks_inert _ b m))
      (fun e he i hh ↦ ?_) hagp.symm hlog rfl hr'
    obtain ⟨m, hm, hmh⟩ := hpslots (env.bind ev 0) e he i hh
    have hem : ev ∉ m.freeVars := fun hx ↦ by
      have := pmasks_free _ b m hm ev hx
      rw [hev] at this
      cases this
    rw [PEntry.hides_congr (envAgreeOn_bind env hem 0)] at hmh
    exact ⟨m, List.mem_append_right _ hm, hmh⟩

theorem simulates_iteTrue {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qa : Prog}
    (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = true)
    (iha : Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ a qa) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ (.ite p a b) qa := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  have hpv := hp vctx.scope vctx.aenv
  simp only [LeavesOK, hpv, if_true] at hok
  obtain ⟨K, hK⟩ := iha vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_left hx) hglob
    (fun x hx hx' ↦ hbind x (List.mem_append_left _ hx) (vbelow_ite_left hx')) hok hq hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s; simp only [vevalBody, hpv, if_true]

theorem simulates_iteFalse {Γ Γ₁ : LState} {p : GPred} {a b : VProg} {qb : Prog}
    (hp : ∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = false)
    (ihb : Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ b qb) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ Γ₁ (.ite p a b) qb := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  have hpv := hp vctx.scope vctx.aenv
  simp only [LeavesOK, hpv, Bool.false_eq_true, if_false] at hok
  obtain ⟨K, hK⟩ := ihb vctx env hA (hvis.mono fun x hx ↦ vbelow_ite_right hx) hglob
    (fun x hx hx' ↦ hbind x (List.mem_append_right _ hx) (vbelow_ite_right hx')) hok hq hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s; simp only [vevalBody, hpv]; rfl

/-! ## §6. Loops -/

/-- The loop invariant before trip `j`: the bindings from before the loop, with the body's
slots barred, at the cursors `j` pitches past the loop's (a trip's preparations lie below the
next trip's cursor). -/
abbrev LoopInv (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (j : Nat) :
    SState lw → TState width → Prop :=
  Rel E env ⟨Γ.cur.shift (.lit j) W, (written sums b).map .barrier ++ Γ.recs,
    (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩

/-- The bindings `pre` a loop's last trip made, read in that trip's environment `env'`, hold
outright and lie below the record cursor `c`. -/
def LastHolds (env' : Env) (pre : List Entry) (c : Nat) (s : SState lw) (t : TState width) :
    Prop :=
  Holds env' s.records t.records (fun _ _ ↦ False) pre ∧ Fresh env' c pre

/-- What a trip that ends in relation with `stop` leaves: the bindings it added. -/
theorem lastHolds_of_rel {env' : Env} {start stop : LState} {pre : List Entry} {c : Nat}
    (hpre : stop.recs = pre ++ start.recs) (hc : env'.recAt stop.cur.records ≤ c)
    {s : SState lw} {t : TState width} (hr : Rel E env' stop s t) :
    LastHolds env' (tripAdds start stop) c s t := by
  rw [tripAdds_eq hpre]
  have hh := hr.holds
  have hf := hr.fresh
  rw [hpre] at hh hf
  exact ⟨holds_prefix env' _ _ start.recs pre _ hh,
    fresh_mono env' hc _ (fresh_prefix env' _ start.recs pre hf)⟩

theorem shift_lit_records (env : Env) (c W : Cursors) (j : Nat) :
    env.recAt (c.shift (.lit j) W).records = env.recAt c.records + j * env.eval W.records := by
  simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit]
  omega

theorem shift_lit_logical (env : Env) (c W : Cursors) (j : Nat) :
    env.eval (c.shift (.lit j) W).logical = env.eval c.logical + j * env.eval W.logical := by
  simp only [Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit]

theorem loopInv_enter {env : Env} {Γ : LState} {b : VProg} (W : Cursors) {s : SState lw}
    {t : TState width} (hr : Rel E env Γ s t) : LoopInv (sums := sums) E env Γ b W 0 s t :=
  rel_exit E (Γ.cur.shift (.lit 0) W) Γ.blk (Γ₁ := Γ) (pre := []) rfl (by simp [CoveredBy])
    EnvAgreeOn.rfl' hr.fresh (by rw [shift_lit_records]; omega) (ppre := []) rfl
    (by simp [PCoveredBy]) EnvAgreeOn.rfl' (by rw [shift_lit_logical]; omega) rfl hr

theorem loopInv_exit {env : Env} {Γ : LState} {b : VProg} (n : IdxExpr) (W : Cursors)
    (blk j : Nat) (hn : env.eval n = j) {s : SState lw} {t : TState width}
    (hr : LoopInv (sums := sums) E env Γ b W j s t) : Rel E env (Γ.afterLoop sums b n W blk) s t :=
  rel_move E (Γ := ⟨Γ.cur.shift (.lit j) W, (written sums b).map .barrier ++ Γ.recs,
      (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩)
    (Γ' := Γ.afterLoop sums b n W blk) rfl rfl rfl EnvAgreeOn.rfl' EnvAgreeOn.rfl'
    (by rw [shift_lit_records]; simp only [LState.afterLoop, shift_records, Env.recAt, hn]; omega)
    (by rw [shift_lit_logical]; simp only [LState.afterLoop, shift_logical, hn]; omega) hr

theorem pbarriers_freeVars (W : List IdxExpr) (ports : List PEntry) :
    (W.map PEntry.barrier ++ ports).flatMap PEntry.freeVars = ports.flatMap PEntry.freeVars := by
  induction W with
  | nil => rfl
  | cons w W ih => simp [PEntry.freeVars, ih]

/-- One trip takes the invariant before trip `j` to the one before trip `j + 1`, when the body
starts `j` pitches past the loop's cursors, in an environment agreeing with the loop's on the
loop state's and the pitch's names, and ends within one pitch. -/
theorem simKR_trip {env env' : Env} {Γ Γb : LState} {b : VProg} {qb : Prog} (off : IdxExpr)
    (W : Cursors) (j : Nat) (hbody : Lays fam π nchecks sums C F (Γ.trip sums b off W) b qb Γb)
    (hag : EnvAgreeOn Γ.freeVars env env') (hagW : EnvAgreeOn W.freeVars env env')
    (hoff : env'.eval off = j)
    (hpitch : Cursors.Within env' (Γ.trip sums b off W).cur Γb.cur W)
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (h : SimK E env' (Γ.trip sums b off W) Γb f g K) :
    SimKR (LoopInv (sums := sums) E env Γ b W j)
      (fun s t ↦ LoopInv (sums := sums) E env Γ b W (j + 1) s t ∧
        LastHolds env' (tripAdds (Γ.trip sums b off W) Γb)
          (env.recAt (Γ.cur.shift (.lit (j + 1)) W).records) s t) f g K := by
  have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) env env' :=
    hag.mono (fun x hx ↦ recs_mem_freeVars hx)
  have hagr' : EnvAgreeOn (((written sums b).map Entry.barrier ++ Γ.recs).flatMap Entry.freeVars)
      env env' := by
    rw [barriers_freeVars]; exact hagr
  have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) env env' :=
    hag.mono (fun x hx ↦ ports_mem_freeVars hx)
  have hagp' : EnvAgreeOn (((pwritten sums b).map PEntry.barrier ++ Γ.ports).flatMap PEntry.freeVars)
      env env' := by
    rw [pbarriers_freeVars]; exact hagp
  have hrec : env'.recAt Γ.cur.records = env.recAt Γ.cur.records :=
    hag.recAt (fun x hx ↦ records_mem_freeVars hx)
  have hlog : env'.eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hWr : env'.eval W.records = env.eval W.records :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : env'.eval W.logical = env.eval W.logical :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have htrip_rec : env'.recAt (Γ.trip sums b off W).cur.records =
      env.recAt (Γ.cur.shift (.lit j) W).records := by
    rw [shift_lit_records, ← hrec, ← hoff, ← hWr]
    simp only [LState.trip, Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul]
    omega
  have htrip_log : env'.eval (Γ.trip sums b off W).cur.logical =
      env.eval (Γ.cur.shift (.lit j) W).logical := by
    rw [shift_lit_logical, ← hlog, ← hoff, ← hWl]
    simp only [LState.trip, Cursors.shift, Env.eval_add, Env.eval_mul]
  refine ⟨h.1, fun s t hr ↦ ?_⟩
  obtain ⟨S', hS', hsim⟩ := h.2 s t (rel_move E
    (Γ := ⟨Γ.cur.shift (.lit j) W, (written sums b).map .barrier ++ Γ.recs,
      (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩) (Γ' := Γ.trip sums b off W) rfl rfl rfl
    hagr' hagp'
    (le_of_eq htrip_rec.symm) (le_of_eq htrip_log.symm) hr)
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_ports hbody
  have hnext : env'.recAt Γb.cur.records ≤ env.recAt (Γ.cur.shift (.lit (j + 1)) W).records := by
    have h1 := hpitch.2.2.2
    have h2 := htrip_rec
    rw [shift_lit_records] at h2
    rw [shift_lit_records]
    simp only [Env.recAt] at h2 ⊢
    rw [hWr] at h1
    have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
    omega
  refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ⟨?_, lastHolds_of_rel E hpre hnext hr'⟩) hsim⟩
  have hend : env'.eval Γb.cur.logical ≤ env.eval (Γ.cur.shift (.lit (j + 1)) W).logical := by
    have := hpitch.2.2.1
    rw [htrip_log, hWl, shift_lit_logical] at this
    rw [shift_lit_logical]
    have : (j + 1) * env.eval W.logical = j * env.eval W.logical + env.eval W.logical := by ring
    omega
  exact rel_exit E (Γ.cur.shift (.lit (j + 1)) W) Γ.blk (pre := pre ++ (written sums b).map .barrier)
    (by rw [hpre, List.append_assoc]; rfl) (hslots.append (coveredBy_barriers (written sums b)))
    hagr.symm (fresh_append _ _ _ _ hr.fresh)
    (by rw [shift_lit_records, shift_lit_records]
        have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
        omega)
    (ppre := ppre ++ (pwritten sums b).map .barrier) (by rw [hppre, List.append_assoc]; rfl)
    (hpslots.append (pcoveredBy_barriers (pwritten sums b))) hagp.symm hend (lays_mirror hbody) hr'

/-! ## §6b. Loop exports -/

theorem holds_split (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (pre : List Entry) (e : Entry) (rest : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop)
    (h : Holds env src tgt H (pre ++ e :: rest)) :
    e.Asserts env src tgt (fun r i ↦ H r i ∨ ∃ e' ∈ pre, e'.hides env r i) :=
  (holds_append env src tgt (e :: rest) pre H h).1

theorem fresh_of_each (env : Env) (c : Nat) :
    ∀ X : List Entry, (∀ e ∈ X, Fresh env c [e]) → Fresh env c X
  | [], _ => trivial
  | e :: X, h => fresh_append_intro env c X [e] (h e (List.mem_cons_self ..))
      (fresh_of_each env c X (fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')))


/-- Entries that each hold outright hold under any hiding. -/
theorem holds_of_asserts (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) :
    ∀ (X : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      (∀ e ∈ X, e.Asserts env src tgt (fun _ _ ↦ False)) → Holds env src tgt H X
  | [], _, _ => trivial
  | e :: X, _, h => ⟨asserts_mono (fun _ _ hf ↦ hf.elim) e (h e (List.mem_cons_self ..)),
      holds_of_asserts env src tgt X _ (fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))⟩

/-- Prepending entries that each hold outright, and are fresh, keeps the relation. -/
theorem rel_prepend {env : Env} {cur : Cursors} {recs X : List Entry} {ports : List PEntry}
    {blk : Nat} {mir : List FormalRV.QParamPPM.CReg} {s : SState lw} {t : TState width}
    (hr : Rel E env ⟨cur, recs, ports, blk, mir⟩ s t)
    (hX : ∀ e ∈ X, e.Asserts env s.records t.records (fun _ _ ↦ False))
    (hfX : Fresh env (env.recAt cur.records) X) :
    Rel E env ⟨cur, X ++ recs, ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hP.lfam, hP.data, hP.holds, hP.below⟩, hq, hs⟩, hr.seam, ?_,
    fresh_append_intro env _ recs X hfX hr.fresh, hr.mirror⟩
  exact holds_append_intro env _ _ recs X _ (holds_of_asserts env _ _ X _ hX)
    (holds_weaken env _ _ recs _ _ (fun _ _ h ↦ h.elim) hr.holds)

/-- Bindings inserted below the newest ones `X` shadow only older ones. -/
theorem holds_insert (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (L recs : List Entry) :
    ∀ (X : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds env src tgt H (X ++ recs) → Holds env src tgt (fun _ _ ↦ False) L →
        Holds env src tgt H (X ++ (L ++ recs))
  | [], H, h, hL => holds_append_intro env src tgt recs L H
      (holds_weaken env src tgt L _ _ (fun _ _ hf ↦ hf.elim) hL)
      (holds_weaken env src tgt recs _ _ (fun r i hri ↦ Or.inl hri) h)
  | _ :: X, _, ⟨h1, h2⟩, hL => ⟨h1, holds_insert env src tgt L recs X _ h2 hL⟩

/-- Inserting bindings that hold outright and are fresh below the newest ones keeps the
relation. -/
theorem rel_insert {env : Env} {cur : Cursors} {X L recs : List Entry} {ports : List PEntry}
    {blk : Nat} {mir : List FormalRV.QParamPPM.CReg} {s : SState lw} {t : TState width}
    (hr : Rel E env ⟨cur, X ++ recs, ports, blk, mir⟩ s t)
    (hL : Holds env s.records t.records (fun _ _ ↦ False) L)
    (hfL : Fresh env (env.recAt cur.records) L) :
    Rel E env ⟨cur, X ++ (L ++ recs), ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hP.lfam, hP.data, hP.holds, hP.below⟩, hq, hs⟩, hr.seam,
    holds_insert env _ _ L recs X _ hr.holds hL, ?_, hr.mirror⟩
  have hf := hr.fresh
  exact fresh_append_intro env _ _ X (fresh_prefix env _ recs X hf)
    (fresh_append_intro env _ recs L hfL (fresh_append env _ recs X hf))

theorem hides_reg {env : Env} {e : Entry} {r : FormalRV.QParamPPM.CReg} {i : Nat}
    (h : e.hides env r i) : r = e.slot.reg :=
  (hides_covers env h).1

/-- The first component of a fresh entry in a fresh list. -/
theorem fresh_split (env : Env) (c : Nat) (e : Entry) (rest : List Entry) (pre : List Entry)
    (h : Fresh env c (pre ++ e :: rest)) : Fresh env c [e] := by
  have h' := fresh_append env c (e :: rest) pre h
  cases e with
  | bound _ _ => exact ⟨h'.1, trivial⟩
  | barrier _ => trivial
  | family _ _ _ _ _ => exact ⟨h'.1, trivial⟩
  | frozen _ _ => exact ⟨h'.1, trivial⟩

/-- The loop invariant with exports before trip `j` of a loop over `v` whose low end is `l`:
read with `v` bound to `l + j`, so that the families cover exactly the trips before. -/
abbrev LoopInvX (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (v : String)
    (lo : IdxExpr) (ex : List Export) (l j : Nat) : SState lw → TState width → Prop :=
  Rel E (env.bind v (l + j)) ⟨Γ.cur.shift (.lit j) W,
    famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs),
    (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩

/-- The invariant with exports before trip `j`, with the bindings `pre` of trip `j - 1`, read
with `v` at that trip. -/
abbrev LoopInvL (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (v : String)
    (lo : IdxExpr) (ex : List Export) (pre : List Entry) (l j : Nat) :
    SState lw → TState width → Prop :=
  fun s t ↦ LoopInvX (sums := sums) E env Γ b W v lo ex l j s t ∧
    (0 < j → LastHolds (env.bind v (l + (j - 1))) pre
      ((env.bind v (l + j)).recAt (Γ.cur.shift (.lit j) W).records) s t)

/-- What `exportOK` gives. -/
structure ExportFacts (b : VProg) (v : String) (start stop : LState) (e : Export) : Prop where
  xv : e.x ≠ v
  site : v ∉ e.site.idx.freeVars []
  bandLo : v ∉ e.band.lo.freeVars []
  bandHi : v ∉ e.band.hi.freeVars []
  mono : posConst (.sub (e.site.idx.subst [(e.x, .add (.var e.x) (.lit 1))]) e.site.idx) = true
  found : ∃ band, lookup [] ⟨e.site.idx.subst [(e.x, .var v)], e.site.reg⟩ stop.recs = some band ∧
    FormalRV.Symbolic.norm (e.band.lo.subst [(e.x, .var v)]) = FormalRV.Symbolic.norm band.lo ∧
    FormalRV.Symbolic.norm (e.band.hi.subst [(e.x, .var v)]) = FormalRV.Symbolic.norm band.hi
  pre : ∀ en ∈ stop.recs.take (stop.recs.length - start.recs.length), en.slot.reg = e.site.reg →
    ∃ s band, en = .bound s band ∧
      FormalRV.Symbolic.norm s.idx = FormalRV.Symbolic.norm (e.site.idx.subst [(e.x, .var v)])

theorem exportOK_facts {b : VProg} {v : String} {start stop : LState} {e : Export}
    (h : exportOK sums b v start stop e = true) : ExportFacts b v start stop e := by
  unfold exportOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hxv⟩, hvs⟩, hvl⟩, hvh⟩, hmono⟩, hmatch⟩, hall⟩, _⟩ := h
  refine ⟨by simpa using hxv, by simpa using hvs, by simpa using hvl, by simpa using hvh, hmono,
    ?_, ?_⟩
  · split at hmatch
    · rename_i band hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      exact ⟨band, hb, hmatch.1, hmatch.2⟩
    · cases hmatch
  · intro en hen hreg
    have := List.all_eq_true.mp hall en hen
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with hne | hb
    · exact absurd hreg hne
    · cases en with
      | bound s band => exact ⟨s, band, rfl, by simpa using hb⟩
      | barrier _ => simp at hb
      | family _ _ _ _ _ => simp at hb
      | frozen _ _ => simp at hb

/-- A register not among the earlier exports' registers is hidden by none of their families. -/
theorem not_hides_other {env : Env} {lo hi : IdxExpr} {exA : List Export}
    {r : FormalRV.QParamPPM.CReg} (hr : r ∉ exA.map (·.site.reg)) {i : Nat} :
    ¬ ∃ e' ∈ exA.map (·.entry lo hi), e'.hides env r i := by
  rintro ⟨e', he', hh⟩
  obtain ⟨e'', he'', rfl⟩ := List.mem_map.mp he'
  exact hr (List.mem_map.mpr ⟨e'', he'', (hides_reg hh).symm⟩)

theorem reg_not_before {ex exA exB : List Export} {e : Export} (hsplit : ex = exA ++ e :: exB)
    (hexn : (ex.map (·.site.reg)).Nodup) : e.site.reg ∉ exA.map (·.site.reg) := by
  intro hm
  rw [hsplit, List.map_append, List.map_cons] at hexn
  exact List.disjoint_of_nodup_append hexn hm (List.mem_cons_self ..)

/-- **A trip folds into its loop's family.**  At the end of trip `j`, with `v` at `l + j`, the
family of export `e` holds with `v` at `l + j + 1`: the slots of the earlier trips are
untouched, since the trip rebinds only its own slot and the slot increases with the trip; the
trip's own slot holds the band `lookup` finds. -/
theorem export_fold {env : Env} {v : String} {lo : IdxExpr} {b : VProg} {start stop : LState}
    {ex exA exB : List Export} {e : Export} {rest : List Entry} {l j : Nat}
    (hsplit : ex = exA ++ e :: exB) (hexn : (ex.map (·.site.reg)).Nodup)
    (hok : ExportFacts b v start stop e)
    (hstart : start.recs = famTrip ex lo v ++ rest) {pre : List Entry}
    (hpre : stop.recs = pre ++ start.recs) (hvlo : v ∉ lo.freeVars []) (hl : env.eval lo = l)
    {src : FormalRV.QParamPPM.CReg → Nat → Bool} {tgt : Nat → Bool}
    (hholds : Holds (env.bind v (l + j)) src tgt (fun _ _ ↦ False) stop.recs) :
    (e.entry lo (.var v)).Asserts (env.bind v (l + (j + 1))) src tgt (fun _ _ ↦ False) := by
  obtain ⟨_, hvs, hvbl, hvbh, hmono, ⟨b', hb', hbl, hbh⟩, hpres⟩ := hok
  have htake : stop.recs.take (stop.recs.length - start.recs.length) = pre := by
    rw [hpre]; simp
  rw [htake] at hpres
  have hvj : (env.bind v (l + j)).eval (.var v) = l + j := Env.eval_bind_self _ _ _
  have hlo : ∀ a, (env.bind v a).eval lo = l := fun a ↦ by
    rw [(envAgreeOn_bind env hvlo a).eval (fun _ h ↦ h)]; exact hl
  simp only [Export.entry, Entry.Asserts]
  intro n hn1 hn2 _
  rw [hlo] at hn1
  rw [Env.eval_bind_self] at hn2
  show src e.site.reg (((env.bind v (l + (j + 1))).bind e.x n).eval e.site.idx) =
    parity tgt (((env.bind v (l + (j + 1))).bind e.x n).recAt e.band.lo)
      (((env.bind v (l + (j + 1))).bind e.x n).recAt e.band.hi)
  rw [Env.eval_bind_other env hvs, Env.recAt_bind_other env hvbl, Env.recAt_bind_other env hvbh]
  by_cases hn : n < l + j
  · have hrecs : stop.recs = (pre ++ exA.map (·.entry lo (.var v))) ++
        e.entry lo (.var v) :: (exB.map (·.entry lo (.var v)) ++ rest) := by
      rw [hpre, hstart, famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    rw [hrecs] at hholds
    have ha := holds_split (env.bind v (l + j)) src tgt _ _ _ _ hholds
    have := ha n (by rw [hlo]; exact hn1) (by rw [hvj]; exact hn) (by
      rintro (hF | ⟨e', he', hh⟩)
      · exact hF
      · rcases List.mem_append.mp he' with hp | ha'
        · have hreg := hides_reg hh
          obtain ⟨s, bb, rfl, hb⟩ := hpres e' hp hreg.symm
          obtain ⟨_, hi⟩ := hh
          have hs := FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hb
            ((env.bind v (l + j)).vars ++ (env.bind v (l + j)).globals) (env.bind v (l + j)).arrays
          have hs' : (env.bind v (l + j)).eval s.idx =
              ((env.bind v (l + j)).bind e.x (l + j)).eval e.site.idx := by
            have h2 := Env.eval_subst1 (env.bind v (l + j)) e.x (.var v) e.site.idx
            rw [hvj] at h2
            exact hs.trans h2
          rw [hs', Env.eval_bind_other env hvs, Env.eval_bind_other env hvs] at hi
          exact absurd hi (ne_of_lt (slot_strictMono env hmono hn))
        · exact not_hides_other (reg_not_before hsplit hexn) ⟨e', ha', hh⟩)
    rwa [Env.eval_bind_other env hvs, Env.recAt_bind_other env hvbl,
      Env.recAt_bind_other env hvbh] at this
  · have hnj : n = l + j := by omega
    subst hnj
    have hlk := lookup_holds (env.bind v (l + j)) src tgt (F := []) (fun _ h ↦ by cases h) _
      stop.recs _ b' hb' not_false hholds
    have e1 : (env.bind v (l + j)).recAt b'.lo =
        (env.bind v (l + j)).recAt (e.band.lo.subst [(e.x, .var v)]) := by
      simp only [Env.recAt]
      congr 1
      exact (FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hbl _ _).symm
    have e2 : (env.bind v (l + j)).recAt b'.hi =
        (env.bind v (l + j)).recAt (e.band.hi.subst [(e.x, .var v)]) := by
      simp only [Env.recAt]
      congr 1
      exact (FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hbh _ _).symm
    rw [e1, e2, Env.recAt_subst1, Env.recAt_subst1, hvj, Env.recAt_bind_other env hvbl,
      Env.recAt_bind_other env hvbh] at hlk
    show src e.site.reg ((env.bind e.x (l + j)).eval e.site.idx) = _
    rw [← hlk]
    congr 1
    rw [Env.eval_subst1, hvj, Env.eval_bind_other env hvs]

/-- The family of export `e` is fresh below the next trip's cursor. -/
theorem export_fold_fresh {env : Env} {v : String} {lo : IdxExpr} {b : VProg}
    {start stop : LState} {ex exA exB : List Export} {e : Export} {rest : List Entry} {l j c : Nat}
    (hsplit : ex = exA ++ e :: exB) (hok : ExportFacts b v start stop e)
    (hstart : start.recs = famTrip ex lo v ++ rest) {pre : List Entry}
    (hpre : stop.recs = pre ++ start.recs) (hvlo : v ∉ lo.freeVars []) (hl : env.eval lo = l)
    (hfresh : Fresh (env.bind v (l + j)) (env.bind v (l + j) |>.recAt stop.cur.records) stop.recs)
    (hc : (env.bind v (l + j)).recAt stop.cur.records ≤ c) :
    Fresh (env.bind v (l + (j + 1))) c [e.entry lo (.var v)] := by
  obtain ⟨_, hvs, hvbl, hvbh, hmono, ⟨b', hb', hbl, hbh⟩, hpres⟩ := hok
  have hvj : (env.bind v (l + j)).eval (.var v) = l + j := Env.eval_bind_self _ _ _
  have hlo : ∀ a, (env.bind v a).eval lo = l := fun a ↦ by
    rw [(envAgreeOn_bind env hvlo a).eval (fun _ h ↦ h)]; exact hl
  simp only [Export.entry, Fresh, and_true]
  intro n hn1 hn2
  rw [hlo] at hn1
  rw [Env.eval_bind_self] at hn2
  rw [Env.recAt_bind_other env hvbh]
  by_cases hn : n < l + j
  · have hrecs : stop.recs = (pre ++ exA.map (·.entry lo (.var v))) ++
        e.entry lo (.var v) :: (exB.map (·.entry lo (.var v)) ++ rest) := by
      rw [hpre, hstart, famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    rw [hrecs] at hfresh
    have hf := (fresh_split _ _ _ _ _ hfresh).1 n (by rw [hlo]; exact hn1) (by rw [hvj]; exact hn)
    rw [Env.recAt_bind_other env hvbh] at hf
    omega
  · have hnj : n = l + j := by omega
    subst hnj
    have hf := lookup_fresh (env.bind v (l + j)) (F := []) (fun _ h ↦ by cases h) _ _ stop.recs b'
      hb' hfresh
    have e2 : (env.bind v (l + j)).recAt b'.hi =
        (env.bind v (l + j)).recAt (e.band.hi.subst [(e.x, .var v)]) := by
      simp only [Env.recAt]
      congr 1
      exact (FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hbh _ _).symm
    rw [e2, Env.recAt_subst1, hvj, Env.recAt_bind_other env hvbh] at hf
    omega

/-- One trip takes the invariant with exports before trip `j` to the one before trip `j + 1`. -/
theorem simKR_tripX {env : Env} {Γ Γb : LState} {b : VProg} {qb : Prog} {v : String}
    {lo : IdxExpr} {ex : List Export} (W : Cursors) (l j : Nat)
    (hbody : Lays fam π nchecks sums C F (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) b qb Γb)
    (hex : ∀ e ∈ ex, exportOK sums b v (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb e = true)
    (hexn : (ex.map (·.site.reg)).Nodup) (hvΓ : v ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hvlo : v ∉ lo.freeVars []) (hl : env.eval lo = l)
    (hpitch : Cursors.Within (env.bind v (l + j)) (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))}
    (h : SimK E (env.bind v (l + j)) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb f g K) :
    SimKR (LoopInvX (sums := sums) E env Γ b W v lo ex l j)
      (fun s t ↦ LoopInvX (sums := sums) E env Γ b W v lo ex l (j + 1) s t ∧
        LastHolds (env.bind v (l + j)) (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb)
          ((env.bind v (l + (j + 1))).recAt (Γ.cur.shift (.lit (j + 1)) W).records) s t) f g K := by
  have hag1 : EnvAgreeOn Γ.freeVars env (env.bind v (l + j)) := envAgreeOn_bind env hvΓ _
  have hag2 : EnvAgreeOn Γ.freeVars env (env.bind v (l + (j + 1))) := envAgreeOn_bind env hvΓ _
  have hagW1 : EnvAgreeOn W.freeVars env (env.bind v (l + j)) := envAgreeOn_bind env hvW _
  have hagW2 : EnvAgreeOn W.freeVars env (env.bind v (l + (j + 1))) := envAgreeOn_bind env hvW _
  have hag : EnvAgreeOn Γ.freeVars (env.bind v (l + j)) (env.bind v (l + (j + 1))) :=
    hag1.symm.trans hag2
  have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) (env.bind v (l + j))
      (env.bind v (l + (j + 1))) := hag.mono (fun x hx ↦ recs_mem_freeVars hx)
  have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) (env.bind v (l + j))
      (env.bind v (l + (j + 1))) := hag.mono (fun x hx ↦ ports_mem_freeVars hx)
  have hc1 : (env.bind v (l + j)).eval Γ.cur.records = env.eval Γ.cur.records :=
    hag1.eval (fun x hx ↦ records_mem_freeVars hx)
  have hc2 : (env.bind v (l + (j + 1))).eval Γ.cur.records = env.eval Γ.cur.records :=
    hag2.eval (fun x hx ↦ records_mem_freeVars hx)
  have hlog1 : (env.bind v (l + j)).eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag1.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hlog2 : (env.bind v (l + (j + 1))).eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag2.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hWr1 : (env.bind v (l + j)).eval W.records = env.eval W.records :=
    hagW1.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWr2 : (env.bind v (l + (j + 1))).eval W.records = env.eval W.records :=
    hagW2.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl1 : (env.bind v (l + j)).eval W.logical = env.eval W.logical :=
    hagW1.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl2 : (env.bind v (l + (j + 1))).eval W.logical = env.eval W.logical :=
    hagW2.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hoff : (env.bind v (l + j)).eval (.sub (.var v) lo) = j := by
    rw [Env.eval_sub, Env.eval_bind_self, (envAgreeOn_bind env hvlo _).eval (fun _ h ↦ h), hl]
    omega
  have hfr1 : (env.bind v (l + j)).frame = env.frame := rfl
  have hfr2 : (env.bind v (l + (j + 1))).frame = env.frame := rfl
  have htrip_rec : (env.bind v (l + j)).recAt
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)).cur.records =
      (env.bind v (l + j)).recAt (Γ.cur.shift (.lit j) W).records := by
    simp only [LState.tripX, LState.trip, Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul,
      Env.eval_lit, hoff]
  have htrip_log : (env.bind v (l + j)).eval
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)).cur.logical =
      (env.bind v (l + j)).eval (Γ.cur.shift (.lit j) W).logical := by
    simp only [LState.tripX, LState.trip, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit,
      hoff]
  have hpr := hpitch.2.2.2
  have hpl := hpitch.2.2.1
  simp only [LState.trip, Cursors.shift, Env.eval_add, Env.eval_mul, hoff, hc1, hWr1, hlog1,
    hWl1] at hpr hpl
  refine ⟨h.1, fun s t hr ↦ ?_⟩
  obtain ⟨S', hS', hsim⟩ := h.2 s t (rel_move E
    (Γ := ⟨Γ.cur.shift (.lit j) W, famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs),
      (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩)
    (Γ' := Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) rfl rfl rfl EnvAgreeOn.rfl'
    EnvAgreeOn.rfl' (le_of_eq htrip_rec.symm) (le_of_eq htrip_log.symm) hr)
  obtain ⟨pre, hpre, hslots⟩ := lays_recs hbody
  obtain ⟨ppre, hppre, hpslots⟩ := lays_ports hbody
  have hnext_rec : (env.bind v (l + j)).recAt Γb.cur.records ≤
      (env.bind v (l + (j + 1))).recAt (Γ.cur.shift (.lit (j + 1)) W).records := by
    simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hfr1, hfr2, hc2,
      hWr2]
    have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
    omega
  refine ⟨S', hS', simR_mono (fun s' t' hr' ↦ ⟨?_, lastHolds_of_rel E hpre hnext_rec hr'⟩) hsim⟩
  have hend : (env.bind v (l + j)).eval Γb.cur.logical ≤
      (env.bind v (l + (j + 1))).eval (Γ.cur.shift (.lit (j + 1)) W).logical := by
    simp only [Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hlog2, hWl2]
    have : (j + 1) * env.eval W.logical = j * env.eval W.logical + env.eval W.logical := by ring
    omega
  have hfr : Fresh (env.bind v (l + j))
      ((env.bind v (l + j)).recAt (Γ.cur.shift (.lit j) W).records) Γ.recs :=
    fresh_append _ _ _ _ (fresh_append _ _ _ _ hr.fresh)
  have hbase := rel_exit E (Γ.cur.shift (.lit (j + 1)) W) Γ.blk
    (pre := pre ++ famTrip ex lo v ++ (written sums b).map .barrier) (recs := Γ.recs)
    (by rw [hpre]; simp only [LState.tripX, LState.trip, List.append_assoc])
    ((hslots.append (coveredBy_exports lo (.var v) hex)).append (coveredBy_barriers (written sums b)))
    hagr (fresh_congr _ _ hagr hfr)
    (by
      simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hfr1, hfr2,
        hc1, hc2, hWr1, hWr2]
      have : (j + 1) * env.eval W.records = j * env.eval W.records + env.eval W.records := by ring
      omega)
    (ppre := ppre ++ (pwritten sums b).map .barrier) (by rw [hppre, List.append_assoc]; rfl)
    (hpslots.append (pcoveredBy_barriers (pwritten sums b))) hagp hend (lays_mirror hbody) hr'
  refine rel_prepend E hbase (fun fe hfe ↦ ?_) (fresh_of_each _ _ _ (fun fe hfe ↦ ?_))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    exact export_fold hsplit hexn (exportOK_facts (hex e he)) rfl hpre hvlo hl hr'.holds
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    exact export_fold_fresh hsplit (exportOK_facts (hex e he)) rfl hpre hvlo hl hr'.fresh
      hnext_rec

/-- Entering a loop with exports: no trip is done, so every family is empty. -/
theorem loopInvX_enter {env : Env} {Γ : LState} {b : VProg} (W : Cursors) {v : String}
    {lo : IdxExpr} (ex : List Export) {l : Nat} (hl : env.eval lo = l) (hvΓ : v ∉ Γ.freeVars)
    (hvW : v ∉ W.freeVars) (hvlo : v ∉ lo.freeVars []) {s : SState lw} {t : TState width}
    (hr : Rel E env Γ s t) : LoopInvX (sums := sums) E env Γ b W v lo ex l 0 s t := by
  have h0 := loopInv_enter E (sums := sums) (b := b) W hr
  have hag : EnvAgreeOn Γ.freeVars env (env.bind v (l + 0)) := envAgreeOn_bind env hvΓ _
  have hagW : EnvAgreeOn W.freeVars env (env.bind v (l + 0)) := envAgreeOn_bind env hvW _
  have hc : (env.bind v (l + 0)).recAt Γ.cur.records = env.recAt Γ.cur.records :=
    hag.recAt (fun x hx ↦ records_mem_freeVars hx)
  have hlg : (env.bind v (l + 0)).eval Γ.cur.logical = env.eval Γ.cur.logical :=
    hag.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hmove : Rel E (env.bind v (l + 0)) ⟨Γ.cur.shift (.lit 0) W,
      (written sums b).map .barrier ++ Γ.recs, (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk,
      Γ.mirror⟩ s t :=
    rel_move E rfl rfl rfl
      (by rw [barriers_freeVars]; exact hag.mono (fun x hx ↦ recs_mem_freeVars hx))
      (by rw [pbarriers_freeVars]; exact hag.mono (fun x hx ↦ ports_mem_freeVars hx))
      (by rw [shift_lit_records, shift_lit_records, hc]; omega)
      (by rw [shift_lit_logical, shift_lit_logical, hlg]; omega) h0
  have hlo : (env.bind v (l + 0)).eval lo = l := by
    rw [(envAgreeOn_bind env hvlo _).eval (fun _ h ↦ h)]; exact hl
  refine rel_prepend E hmove (fun fe hfe ↦ ?_) (fresh_of_each _ _ _ (fun fe hfe ↦ ?_))
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hfe
    simp only [Export.entry, Entry.Asserts]
    intro n hn1 hn2 _
    rw [hlo] at hn1
    rw [Env.eval_bind_self] at hn2
    omega
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hfe
    simp only [Export.entry, Fresh, and_true]
    intro n hn1 hn2
    rw [hlo] at hn1
    rw [Env.eval_bind_self] at hn2
    omega

/-- Leaving a loop with exports after its `n` trips: each family covers `[lo, hi)`. -/
theorem loopInvX_exit {env : Env} {Γ : LState} {b : VProg} {v : String} {lo hi : IdxExpr}
    {ex : List Export} {start stop : LState} (W : Cursors) (blk l n : Nat) (hl : env.eval lo = l)
    (hn : env.eval hi - l = n) (hex : ∀ e ∈ ex, exportOK sums b v start stop e = true)
    (hexn : (ex.map (·.site.reg)).Nodup) (hvΓ : v ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hvlo : v ∉ lo.freeVars []) {s : SState lw} {t : TState width}
    (hr : LoopInvX (sums := sums) E env Γ b W v lo ex l n s t) :
    Rel E env (Γ.afterLoopX sums b (.sub hi lo) W blk (ex.map (·.entry lo hi))) s t := by
  have hag : EnvAgreeOn Γ.freeVars (env.bind v (l + n)) env :=
    (envAgreeOn_bind env hvΓ _).symm
  have hagW : EnvAgreeOn W.freeVars (env.bind v (l + n)) env := (envAgreeOn_bind env hvW _).symm
  have hagr : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) (env.bind v (l + n)) env :=
    hag.mono (fun x hx ↦ recs_mem_freeVars hx)
  have hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) (env.bind v (l + n)) env :=
    hag.mono (fun x hx ↦ ports_mem_freeVars hx)
  have hc : env.eval Γ.cur.records = (env.bind v (l + n)).eval Γ.cur.records :=
    hag.eval (fun x hx ↦ records_mem_freeVars hx)
  have hlg : env.eval Γ.cur.logical = (env.bind v (l + n)).eval Γ.cur.logical :=
    hag.eval (fun x hx ↦ logical_mem_freeVars hx)
  have hWr : env.eval W.records = (env.bind v (l + n)).eval W.records :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hWl : env.eval W.logical = (env.bind v (l + n)).eval W.logical :=
    hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
  have hsub : env.eval (.sub hi lo) = n := by rw [Env.eval_sub, hl]; exact hn
  have hcur : (env.bind v (l + n)).recAt (Γ.cur.shift (.lit n) W).records =
      env.recAt (Γ.cur.shift (.sub hi lo) W).records := by
    simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hsub, hc, hWr]
    rfl
  have hfr : Fresh (env.bind v (l + n))
      ((env.bind v (l + n)).recAt (Γ.cur.shift (.lit n) W).records) Γ.recs :=
    fresh_append _ _ _ _ (fresh_append _ _ _ _ hr.fresh)
  have hbase : Rel E env (Γ.afterLoop sums b (.sub hi lo) W blk) s t :=
    rel_exit E (Γ.cur.shift (.sub hi lo) W) blk
      (Γ₁ := ⟨Γ.cur.shift (.lit n) W, famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs),
        (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩)
      (pre := famTrip ex lo v ++ (written sums b).map .barrier) (recs := Γ.recs)
      (by simp only [List.append_assoc])
      ((coveredBy_exports lo (.var v) hex).append (coveredBy_barriers (written sums b)))
      hagr (fresh_congr _ _ hagr hfr) (le_of_eq hcur)
      (ppre := (pwritten sums b).map .barrier) rfl (pcoveredBy_barriers (pwritten sums b)) hagp
      (by simp only [Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hsub, hlg, hWl]; rfl)
      rfl hr
  have hvj : (env.bind v (l + n)).eval (.var v) = l + n := Env.eval_bind_self _ _ _
  have hlo : (env.bind v (l + n)).eval lo = l := by
    rw [(envAgreeOn_bind env hvlo _).eval (fun _ h ↦ h)]; exact hl
  refine rel_prepend E hbase (fun fe hfe ↦ ?_) (fresh_of_each _ _ _ (fun fe hfe ↦ ?_))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    obtain ⟨_, hvs, hvbl, hvbh, _, _, _⟩ := exportOK_facts (hex e he)
    have hrecs : famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs) =
        exA.map (·.entry lo (.var v)) ++ e.entry lo (.var v) ::
          (exB.map (·.entry lo (.var v)) ++ ((written sums b).map .barrier ++ Γ.recs)) := by
      rw [famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    have hh := hr.holds
    simp only at hh
    rw [hrecs] at hh
    have ha := holds_split _ _ _ _ _ _ _ hh
    simp only [Export.entry, Entry.Asserts] at ha ⊢
    intro m hm1 hm2 _
    rw [hl] at hm1
    have := ha m (by rw [hlo]; exact hm1) (by rw [hvj]; omega) (by
      rintro (hF | hh')
      · exact hF
      · exact not_hides_other (reg_not_before hsplit hexn) hh')
    rwa [Env.eval_bind_other env hvs, Env.recAt_bind_other env hvbl,
      Env.recAt_bind_other env hvbh] at this
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfe
    obtain ⟨exA, exB, hsplit⟩ := List.append_of_mem he
    obtain ⟨_, hvs, hvbl, hvbh, _, _, _⟩ := exportOK_facts (hex e he)
    have hrecs : famTrip ex lo v ++ ((written sums b).map .barrier ++ Γ.recs) =
        exA.map (·.entry lo (.var v)) ++ e.entry lo (.var v) ::
          (exB.map (·.entry lo (.var v)) ++ ((written sums b).map .barrier ++ Γ.recs)) := by
      rw [famTrip, hsplit]; simp [List.map_append, List.append_assoc]
    have hf := hr.fresh
    simp only at hf
    rw [hrecs] at hf
    have hf1 := fresh_split _ _ _ _ _ hf
    simp only [Export.entry, Fresh, and_true] at hf1 ⊢
    intro m hm1 hm2
    rw [hl] at hm1
    have := hf1 m (by rw [hlo]; exact hm1) (by rw [hvj]; omega)
    rw [Env.recAt_bind_other env hvbh, hcur] at this
    exact this

/-- Leaving a loop after its `n` trips: the families cover `[lo, hi)`, and when the loop ran
at least once the last trip's bindings hold, read at `v = hi - 1`. -/
theorem loopInvL_exit {env : Env} {Γ Γb start : LState} {b : VProg} {v : String}
    {lo hi : IdxExpr} {ex : List Export} (W : Cursors) (blk l n : Nat) (hl : env.eval lo = l)
    (hn : env.eval hi - l = n) (hex : ∀ e ∈ ex, exportOK sums b v start Γb e = true)
    (hexn : (ex.map (·.site.reg)).Nodup) (hvΓ : v ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hvlo : v ∉ lo.freeVars []) (last : Bool) (hlast : last = true → l < env.eval hi)
    {s : SState lw} {t : TState width}
    (hr : LoopInvL (sums := sums) E env Γ b W v lo ex (tripAdds start Γb) l n s t) :
    Rel E env (Γ.afterLoopX sums b (.sub hi lo) W blk
      (ex.map (·.entry lo hi) ++ lastIf last v (.sub hi (.lit 1)) start Γb)) s t := by
  have h0 := loopInvX_exit E W blk l n hl hn hex hexn hvΓ hvW hvlo hr.1
  cases last with
  | false => simpa [lastIf] using h0
  | true =>
    have hpos : 0 < n := by have := hlast rfl; omega
    obtain ⟨hh, hf⟩ := hr.2 hpos
    have ha : env.eval (.sub hi (.lit 1)) = l + (n - 1) := by
      rw [Env.eval_sub, Env.eval_lit]; omega
    have hag : EnvAgreeOn Γ.freeVars (env.bind v (l + n)) env :=
      (envAgreeOn_bind env hvΓ _).symm
    have hagW : EnvAgreeOn W.freeVars (env.bind v (l + n)) env := (envAgreeOn_bind env hvW _).symm
    have hc : env.eval Γ.cur.records = (env.bind v (l + n)).eval Γ.cur.records :=
      hag.eval (fun x hx ↦ records_mem_freeVars hx)
    have hWr : env.eval W.records = (env.bind v (l + n)).eval W.records :=
      hagW.eval (fun x hx ↦ by simp [Cursors.freeVars, hx])
    have hsub : env.eval (.sub hi lo) = n := by rw [Env.eval_sub, hl]; exact hn
    have hcur : (env.bind v (l + n)).recAt (Γ.cur.shift (.lit n) W).records =
        env.recAt (Γ.cur.shift (.sub hi lo) W).records := by
      simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hsub, hc, hWr]
      rfl
    have hh' : Holds env s.records t.records (fun _ _ ↦ False)
        (lastOf v (.sub hi (.lit 1)) start Γb) :=
      holds_last env v _ _ _ _ _ (by rw [ha]; exact hh)
    have hf' : Fresh env (env.recAt (Γ.cur.shift (.sub hi lo) W).records)
        (lastOf v (.sub hi (.lit 1)) start Γb) :=
      fresh_last env v _ _ _ (by rw [ha, ← hcur]; exact hf)
    have h1 := rel_insert E h0 hh' hf'
    show Rel E env ⟨_, (ex.map (·.entry lo hi) ++ lastOf v (.sub hi (.lit 1)) start Γb) ++ _, _, _, _⟩
      s t
    rw [List.append_assoc]
    exact h1

theorem simulates_forRange {Γ Γb : LState} {v : String} {lo hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} {ex : List Export} (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true)
    (hhi : srcFree hi = true) (hvΓ : v ∉ Γ.freeVars) (hvlo : v ∉ lo.freeVars [])
    (hvhi : v ∉ hi.freeVars []) (hvW : v ∉ W.freeVars) (hvF : v ∉ factsFV F)
    (hvC : v ∉ C.freeVars [])
    (hbody : Lays fam π nchecks sums C (.range v lo hi :: F)
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) b qb Γb)
    (hex : ∀ e ∈ ex, exportOK sums b v (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb e = true)
    (hexn : (ex.map (·.site.reg)).Nodup)
    (hpitch : ∀ env : Env, env.eval lo ≤ env.eval (.var v) → env.eval (.var v) < env.eval hi →
      Cursors.Within env (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur W)
    (last : Bool) (hlast : last = true → ∀ env : Env, env.eval lo < env.eval hi)
    (ih : Simulates E vcall qcall R P callOK qcallOK C bound (.range v lo hi :: F)
      (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb b qb) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ
      (Γ.afterLoopX sums b (.sub hi lo) W Γb.blk (ex.map (·.entry lo hi) ++
        lastIf last v (.sub hi (.lit 1)) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb))
      (.forRange v lo hi b) (.forRange v lo hi qb) := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  set n := vctx.eval hi - vctx.eval lo with hn
  have hlo' : env.eval lo = vctx.eval lo := hA.eval hlo
  have hhi' : env.eval hi = vctx.eval hi := hA.eval hhi
  have htrip : ∀ j, ∃ K, j < n → SimKR
      (LoopInvL (sums := sums) E env Γ b W v lo ex (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) j)
      (LoopInvL (sums := sums) E env Γ b W v lo ex (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) (j + 1))
      (vevalBody (vLeaf dc lw k) vcall { vctx with env := (v, vctx.eval lo + j) :: vctx.env } b)
      (runBody M qcall (env.bind v (vctx.eval lo + j)) qb) K := by
    intro j
    by_cases hj : j < n
    · have hqj : QOK M qcallOK (env.bind v (vctx.eval lo + j)) qb := by
        have := hq j (by rw [hhi', hlo']; exact hj)
        rwa [hlo'] at this
      have hlo'' : (env.bind v (vctx.eval lo + j)).eval lo = vctx.eval lo :=
        ((envAgreeOn_bind env hvlo _).eval (fun x hx ↦ hx)).trans hlo'
      have hhi'' : (env.bind v (vctx.eval lo + j)).eval hi = vctx.eval hi :=
        ((envAgreeOn_bind env hvhi _).eval (fun x hx ↦ hx)).trans hhi'
      obtain ⟨K, hK⟩ := ih _ _ (agrees_bind_source hA hvd _)
        (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
        (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx)) (hok j hj) hqj
        (fun f hf ↦ by
          rcases List.mem_cons.mp hf with rfl | hf
          · show _ ∧ _
            rw [Env.eval_bind_self, hlo'', hhi'']; omega
          · exact factsHold_bind hvF _ hF f hf)
        (by rw [(envAgreeOn_bind env hvC _).eval (fun x hx ↦ hx)]; exact hC)
      have hoff : (env.bind v (vctx.eval lo + j)).eval (.sub (.var v) lo) = j := by
        rw [Env.eval_sub, Env.eval_bind_self, hlo'']; omega
      have hpit := hpitch (env.bind v (vctx.eval lo + j))
        (by rw [Env.eval_bind_self, hlo'']; omega) (by rw [Env.eval_bind_self, hhi'']; omega)
      exact ⟨K, fun _ ↦ simKR_mono
        (simKR_tripX E W (vctx.eval lo) j hbody hex hexn hvΓ hvW hvlo hlo' hpit hK)
        (fun _ _ h ↦ h.1) (fun _ _ h ↦ ⟨h.1, fun _ ↦ by rw [Nat.add_sub_cancel]; exact h.2⟩)⟩
    · exact ⟨Kernel.relabel id, fun h ↦ absurd h hj⟩
  choose K hK using htrip
  refine ⟨chainK K (List.range n), ?_⟩
  have hpairs : List.Forall₂ (fun x y ↦ SimKR
      (LoopInvL (sums := sums) E env Γ b W v lo ex (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) y)
      (LoopInvL (sums := sums) E env Γ b W v lo ex (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) (y + 1))
      (vevalBody (vLeaf dc lw k) vcall { vctx with env := (v, vctx.eval lo + x) :: vctx.env } b)
      (runBody M qcall (env.bind v (vctx.eval lo + y)) qb) (K y)) (List.range n)
      (List.range' 0 n) := by
    rw [← List.range_eq_range']
    exact List.forall₂_same.mpr (fun j hj ↦ hK j (List.mem_range.mp hj))
  have hloop := simKR_runRange
    (I := fun j ↦ LoopInvL (sums := sums) E env Γ b W v lo ex (tripAdds (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb) (vctx.eval lo) j)
    (fun _ _ _ h ↦ h.1.seam)
    (F := fun j ↦ vevalBody (vLeaf dc lw k) vcall
      { vctx with env := (v, vctx.eval lo + j) :: vctx.env } b)
    (G := fun j ↦ runBody M qcall (env.bind v (vctx.eval lo + j)) qb) (K := K) n 0 _ hpairs
  rw [← List.range_eq_range', Nat.zero_add] at hloop
  have hqrun : runBody M qcall env (.forRange v lo hi qb) =
      runIndices (fun j ↦ runBody M qcall (env.bind v (vctx.eval lo + j)) qb) (List.range n) := by
    rw [runBody_forRange, hlo', hhi']
  have hv : vevalBody (vLeaf dc lw k) vcall vctx (.forRange v lo hi b) =
      FormalRV.QParamPPM.Instrument.runIndices (fun j ↦ vevalBody (vLeaf dc lw k) vcall
        { vctx with env := (v, vctx.eval lo + j) :: vctx.env } b) (List.range n) := by
    funext s; rfl
  exact simKR_mono (simKR_congr hloop hv hqrun)
    (fun s t hr ↦ ⟨loopInvX_enter E W ex hlo' hvΓ hvW hvlo hr, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩)
    (fun s t hr ↦ loopInvL_exit E W _ _ n hlo' (by rw [hhi']) hex hexn hvΓ hvW hvlo last
      (fun h ↦ by have := hlast h env; rw [hlo'] at this; exact this) hr)

/-- The descending loop's invariant before trip `j`, with the bindings `pre` of trip `j - 1`,
read in that trip's environment `envj (j - 1)`. -/
abbrev LoopInvD (env : Env) (Γ : LState) (b : VProg) (W : Cursors) (pre : List Entry)
    (envj : Nat → Env) (j : Nat) : SState lw → TState width → Prop :=
  fun s t ↦ LoopInv (sums := sums) E env Γ b W j s t ∧
    (0 < j → LastHolds (envj (j - 1)) pre (env.recAt (Γ.cur.shift (.lit j) W).records) s t)

/-- Leaving a descending loop after its `n` trips: when it ran at least once, the last trip's
bindings hold, read at `v = 0` and counter `hi - 1`. -/
theorem loopInvD_exit {env : Env} {Γ Γb start : LState} {b : VProg} {v kv : String}
    {hi : IdxExpr} (W : Cursors) (blk n : Nat) (hhi : env.eval hi = n) (last : Bool)
    (hlast : last = true → 0 < n) {s : SState lw} {t : TState width}
    (hr : LoopInvD (sums := sums) E env Γ b W (tripAdds start Γb)
      (fun j ↦ (env.bind kv j).bind v (n - 1 - j)) n s t) :
    Rel E env (Γ.afterLoopX sums b hi W blk
      ((lastIf last v (.lit 0) start Γb).map (Entry.last kv (.sub hi (.lit 1))))) s t := by
  have h0 := loopInv_exit E hi W blk n hhi hr.1
  cases last with
  | false => exact h0
  | true =>
    have hpos := hlast rfl
    obtain ⟨hh, hf⟩ := hr.2 hpos
    have hz : n - 1 - (n - 1) = 0 := Nat.sub_self _
    simp only [hz] at hh hf
    have ha : env.eval (.sub hi (.lit 1)) = n - 1 := by rw [Env.eval_sub, Env.eval_lit, hhi]
    have hh1 : Holds (env.bind kv (n - 1)) s.records t.records (fun _ _ ↦ False)
        ((tripAdds start Γb).map (Entry.last v (.lit 0))) :=
      holds_last (env.bind kv (n - 1)) v (.lit 0) _ _ _ _ hh
    have hh2 : Holds env s.records t.records (fun _ _ ↦ False)
        (((tripAdds start Γb).map (Entry.last v (.lit 0))).map
          (Entry.last kv (.sub hi (.lit 1)))) :=
      holds_last env kv _ _ _ _ _ (by rw [ha]; exact hh1)
    have hcur : env.recAt (Γ.cur.shift (.lit n) W).records =
        env.recAt (Γ.cur.shift hi W).records := by
      simp only [Env.recAt, Cursors.shift, Env.eval_add, Env.eval_mul, Env.eval_lit, hhi]
    have hf1 : Fresh (env.bind kv (n - 1)) (env.recAt (Γ.cur.shift (.lit n) W).records)
        ((tripAdds start Γb).map (Entry.last v (.lit 0))) :=
      fresh_last (env.bind kv (n - 1)) v (.lit 0) _ _ hf
    have hf2 : Fresh env (env.recAt (Γ.cur.shift hi W).records)
        (((tripAdds start Γb).map (Entry.last v (.lit 0))).map
          (Entry.last kv (.sub hi (.lit 1)))) := by
      rw [← hcur]
      exact fresh_last env kv _ _ _ (by rw [ha]; exact hf1)
    exact rel_insert E (X := []) h0 hh2 hf2

theorem simulates_forDown {Γ Γb : LState} {v kv : String} {hi : IdxExpr} {b : VProg}
    {qb : Prog} {W : Cursors} (hvd : v ≠ rvDatabase) (hk : reserved kv = true)
    (hhi : srcFree hi = true) (hkhi : kv ∉ hi.freeVars []) (hvhi : v ∉ hi.freeVars [])
    (hvk : v ≠ kv) (hvΓ : v ∉ Γ.freeVars) (hkΓ : kv ∉ Γ.freeVars) (hvW : v ∉ W.freeVars)
    (hkW : kv ∉ W.freeVars) (hvF : v ∉ factsFV F) (hkF : kv ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) (hkC : kv ∉ C.freeVars [])
    (hbody : Lays fam π nchecks sums C (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
      (Γ.trip sums b (.var kv) W) b qb Γb)
    (hpitch : ∀ env : Env, env.eval (.var kv) < env.eval hi →
      env.eval (.var v) + env.eval (.var kv) + 1 = env.eval hi →
      Cursors.Within env (Γ.trip sums b (.var kv) W).cur Γb.cur W)
    (last : Bool) (hlast : last = true → ∀ env : Env, 0 < env.eval hi)
    (ih : Simulates E vcall qcall R P callOK qcallOK C bound
      (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F) (Γ.trip sums b (.var kv) W) Γb b qb) :
    Simulates E vcall qcall R P callOK qcallOK C bound F Γ
      (Γ.afterLoopX sums b hi W Γb.blk
        ((lastIf last v (.lit 0) (Γ.trip sums b (.var kv) W) Γb).map
          (Entry.last kv (.sub hi (.lit 1))))) (.forDown v hi b)
      (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb)) := by
  intro vctx env hA hvis hglob hbind hok hq hF hC
  set n := vctx.eval hi with hn
  have hhi' : env.eval hi = n := hA.eval hhi
  -- trip `j` binds the counter to `j` and the source binder to `n - 1 - j`
  let envj : Nat → Env := fun j ↦ (env.bind kv j).bind v (n - 1 - j)
  have hagj : ∀ j, EnvAgreeOn Γ.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkΓ j).trans (envAgreeOn_bind _ hvΓ _)
  have hagWj : ∀ j, EnvAgreeOn W.freeVars env (envj j) := fun j ↦
    (envAgreeOn_bind env hkW j).trans (envAgreeOn_bind _ hvW _)
  have hhij : ∀ j, (env.bind kv j).eval hi = n := fun j ↦
    ((envAgreeOn_bind env hkhi j).eval (fun x hx ↦ hx)).trans hhi'
  have hhijj : ∀ j, (envj j).eval hi = n := fun j ↦
    ((envAgreeOn_bind (env.bind kv j) hvhi _).eval (fun x hx ↦ hx)).trans (hhij j)
  have hkv : ∀ j, (envj j).eval (.var kv) = j := by
    intro j
    have hne : v ≠ kv := hvk
    show ScalarEnv.get ((envj j).vars ++ (envj j).globals) kv = j
    simp only [envj]
    rw [Env.bind_scope, Select.get_cons, if_neg hne]
    exact Env.eval_bind_self env kv j
  -- the trips' model obligations
  have hqj : ∀ j, j < n → QOK M qcallOK (envj j) qb := by
    intro j hj
    have h1 := hq j (by rw [hhi', Env.eval_lit]; omega)
    simp only [Env.eval_lit, Nat.zero_add] at h1
    have h2 := h1 0 (by
      rw [Env.eval_add, Env.eval_lit]; omega)
    simpa [envj, Env.eval_sub, Env.eval_lit, hhij, Env.eval_bind_self] using h2
  have htrip : ∀ j, ∃ K, j < n → SimKR (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj j)
      (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj (j + 1))
      (vevalBody (vLeaf dc lw k) vcall { vctx with env := (v, n - 1 - j) :: vctx.env } b)
      (runBody M qcall (envj j) qb) K := by
    intro j
    by_cases hj : j < n
    · have hvj : (envj j).eval (.var v) = n - 1 - j := Env.eval_bind_self _ v _
      obtain ⟨K, hK⟩ := ih _ (envj j)
        (agrees_bind_source (agrees_bind_reserved hA hk j) hvd _)
        (visible_bind hvis (hbind v (List.mem_cons_self ..)) _) hglob
        (fun x hx ↦ hbind x (List.mem_cons_of_mem _ hx)) (hok _ (by omega)) (hqj j hj)
        (fun f hf ↦ by
          rcases List.mem_cons.mp hf with rfl | hf
          · show _ ∧ _
            rw [hkv, hhijj, Env.eval_lit]; omega
          rcases List.mem_cons.mp hf with rfl | hf
          · show _ ∧ _
            rw [hvj, hhijj, Env.eval_lit]; omega
          · exact factsHold_bind hvF _ (factsHold_bind hkF j hF) f hf)
        (by
          rw [(envAgreeOn_bind (env.bind kv j) hvC _).eval (fun x hx ↦ hx),
            (envAgreeOn_bind env hkC j).eval (fun x hx ↦ hx)]
          exact hC)
      have hpit := hpitch (envj j) (by rw [hkv, hhijj]; exact hj)
        (by rw [hkv, hhijj, Env.eval_bind_self]; omega)
      exact ⟨K, fun _ ↦ simKR_mono (simKR_trip E _ W j hbody (hagj j) (hagWj j) (hkv j) hpit hK)
        (fun _ _ h ↦ h.1) (fun _ _ h ↦ ⟨h.1, fun _ ↦ by rw [Nat.add_sub_cancel]; exact h.2⟩)⟩
    · exact ⟨Kernel.relabel id, fun h ↦ absurd h hj⟩
  choose K hK using htrip
  refine ⟨chainK K (List.range n), ?_⟩
  have hpairs : List.Forall₂ (fun x y ↦ SimKR (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj y)
      (LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj (y + 1))
      (vevalBody (vLeaf dc lw k) vcall { vctx with env := (v, x) :: vctx.env } b)
      (runBody M qcall (envj y) qb) (K y)) (List.range n).reverse (List.range' 0 n) := by
    rw [← List.range_eq_range', range_reverse, List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr (fun j hj ↦ hK j (List.mem_range.mp hj))
  have hloop := simKR_runRange (I := fun j ↦ LoopInvD (sums := sums) E env Γ b W (tripAdds (Γ.trip sums b (.var kv) W) Γb) envj j)
    (fun _ _ _ h ↦ h.1.seam)
    (F := fun x ↦ vevalBody (vLeaf dc lw k) vcall { vctx with env := (v, x) :: vctx.env } b)
    (G := fun j ↦ runBody M qcall (envj j) qb) (K := K) n 0 _ hpairs
  rw [← List.range_eq_range', Nat.zero_add] at hloop
  -- the inner one-trip loop binds the source binder
  have hinner : ∀ j, runBody M qcall (env.bind kv j)
      (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb) = runBody M qcall (envj j) qb := by
    intro j
    rw [runBody_forRange_one M _ qcall v _ _ qb (by rw [Env.eval_add, Env.eval_lit]; omega)]
    simp only [envj, Env.eval_sub, Env.eval_lit, hhij, Env.eval_bind_self]
  have hqrun : runBody M qcall env (.forRange kv (.lit 0) hi (.forRange v
      (.sub (.sub hi (.lit 1)) (.var kv)) (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb)) =
        runIndices (fun j ↦ runBody M qcall (envj j) qb) (List.range n) := by
    rw [runBody_forRange, hhi', Env.eval_lit, Nat.sub_zero]
    simp only [Nat.zero_add, hinner]
  have hv : vevalBody (vLeaf dc lw k) vcall vctx (.forDown v hi b) =
      FormalRV.QParamPPM.Instrument.runIndices (fun x ↦ vevalBody (vLeaf dc lw k) vcall
        { vctx with env := (v, x) :: vctx.env } b) (List.range n).reverse := by
    funext s; rfl
  exact simKR_mono (simKR_congr hloop hv hqrun)
    (fun s t hr ↦ ⟨loopInv_enter E W hr, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩)
    (fun s t hr ↦ loopInvD_exit E W _ n hhi' last
      (fun h ↦ by have := hlast h env; rw [hhi'] at this; exact this) hr)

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

set_option maxHeartbeats 4000000 in
/-- **A-Fused is sound**: the lattice-surgery gate simulates ppmc's seventeen-leaf pattern. -/
theorem simK_fused (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {g : FusedGate} {c t : LFactor} {a₀ a₁ a₂ : IdxExpr}
    {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (ht : t.lfam = fam)
    (hfree : opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] = true)
    (hrec : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) = true)
    (hports : (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) = true)
    (hkind : c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z))
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)))
    (hq : QOK M qcallOK env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFused π reserve₁ reserve₂ w [a₀, a₁, a₂] [r₀, r₁, r₂, r₃, r₄, r₅])
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)))
      (runBody M qcall env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  obtain ⟨⟨wc, wt, hwords, hne⟩, ha₀, ha₁, ha₂⟩ := hok
  obtain ⟨hvc, hvt⟩ := vWords_pair hwords
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
  subst hwc hwt
  have hfree₂ : opsFree [.data c, .data t] = true := by
    simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree ⊢
    exact ⟨hfree.1, hfree.2.1⟩
  simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree
  obtain ⟨-, -, hf₀, hf₁, hf₂⟩ := hfree
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hrec
  obtain ⟨hs₀, hs₁, hs₂, hs₃, hs₄, hs₅⟩ := hrec
  simp only [Bool.and_eq_true] at hdist hports
  obtain ⟨⟨hd01, hd23⟩, hd45⟩ := hdist
  obtain ⟨⟨hp01, hp02⟩, hp12⟩ := hports
  obtain ⟨hkc, hkt⟩ := hkind
  have hmir' : ∀ x ∈ [r₀, r₁, r₂, r₃, r₄, r₅], x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  set yc : Fin lw := ⟨vctx.eval c.patch * k + vctx.eval c.logical, hcl⟩ with hyc
  set yt : Fin lw := ⟨vctx.eval t.patch * k + vctx.eval t.logical, htl⟩ with hyt
  have hyct : yt ≠ yc := fun h ↦ hne (by have := congrArg Fin.val h; exact this.symm)
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, vctx.eval c.patch * k + vctx.eval c.logical)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  obtain ⟨U, hBU, hBsq, hBh⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      product lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] = wireOp lw yt U ∧
      wireOp lw yt U * wireOp lw yt U = 1 ∧ (wireOp lw yt U)ᴴ = wireOp lw yt U := by
    cases g
    · refine ⟨(FormalRV.BQCode.Pauli.X).toMatrix, ?_, Fusion.wireOp_pauliX_sq yt,
        Fusion.wireOp_pauliX_herm yt⟩
      rw [show t.lkind = .x from hkt]; exact Fusion.product_port .x yt
    · refine ⟨(FormalRV.BQCode.Pauli.Z).toMatrix, ?_, Fusion.wireOp_pauliZ_sq yt,
        Fusion.wireOp_pauliZ_herm yt⟩
      rw [show t.lkind = .z from hkt]; exact Fusion.product_port .z yt
  set B : Density lw := wireOp lw yt U with hBdef
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hAB : B * A = A * B := WireView.wireOp_comm hyct U _
  /- The source ports and records. -/
  have he₀ := hA.eval hf₀
  have he₁ := hA.eval hf₁
  have he₂ := hA.eval hf₂
  set y₀ : Fin lw := ⟨dc + vctx.eval a₀, by omega⟩ with hy₀
  set y₁ : Fin lw := ⟨dc + vctx.eval a₁, by omega⟩ with hy₁
  set y₂ : Fin lw := ⟨dc + vctx.eval a₂, by omega⟩ with hy₂
  have hy01 : y₀ ≠ y₁ := fun h ↦ pdistinct_sound env hp01 (by
    rw [he₀, he₁]; have := congrArg Fin.val h; simp only [hy₀, hy₁] at this; omega)
  have hy02 : y₀ ≠ y₂ := fun h ↦ pdistinct_sound env hp02 (by
    rw [he₀, he₂]; have := congrArg Fin.val h; simp only [hy₀, hy₂] at this; omega)
  have hy12 : y₁ ≠ y₂ := fun h ↦ pdistinct_sound env hp12 (by
    rw [he₁, he₂]; have := congrArg Fin.val h; simp only [hy₁, hy₂] at this; omega)
  have hoffA : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y A := fun y hy ↦
    WireView.offWire_wireOp (fun h ↦ by have := congrArg Fin.val h; simp only [hyc] at this; omega) _
  have hoffB : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y B := fun y hy ↦
    WireView.offWire_wireOp (fun h ↦ by have := congrArg Fin.val h; simp only [hyt] at this; omega) _
  have hdc₀ : dc ≤ y₀.val := by simp only [hy₀]; omega
  have hdc₁ : dc ≤ y₁.val := by simp only [hy₁]; omega
  have hdc₂ : dc ≤ y₂.val := by simp only [hy₂]; omega
  have hre₀ := hA.eval hs₀
  have hre₁ := hA.eval hs₁
  have hre₂ := hA.eval hs₂
  have hre₃ := hA.eval hs₃
  have hre₄ := hA.eval hs₄
  have hre₅ := hA.eval hs₅
  have h01r : ¬ (r₁.reg = r₀.reg ∧ vctx.eval r₁.idx = vctx.eval r₀.idx) := fun ⟨h1, h2⟩ ↦
    sdistinct_sound env hd01 (Prod.ext h1.symm (by rw [hre₀, hre₁]; exact h2.symm))
  have h23r : ¬ (r₃.reg = r₂.reg ∧ vctx.eval r₃.idx = vctx.eval r₂.idx) := fun ⟨h1, h2⟩ ↦
    sdistinct_sound env hd23 (Prod.ext h1.symm (by rw [hre₂, hre₃]; exact h2.symm))
  have h45r : ¬ (r₅.reg = r₄.reg ∧ vctx.eval r₅.idx = vctx.eval r₄.idx) := fun ⟨h1, h2⟩ ↦
    sdistinct_sound env hd45 (Prod.ext h1.symm (by rw [hre₄, hre₅]; exact h2.symm))
  set rr : Fin 6 → Nat × FormalRV.QParamPPM.CReg :=
    ![(vctx.eval r₀.idx, r₀.reg), (vctx.eval r₁.idx, r₁.reg), (vctx.eval r₂.idx, r₂.reg),
      (vctx.eval r₃.idx, r₃.reg), (vctx.eval r₄.idx, r₄.reg), (vctx.eval r₅.idx, r₅.reg)] with hrr
  have hcov : ∀ j : Fin 6, ∃ x ∈ [r₀, r₁, r₂, r₃, r₄, r₅], rr j = (env.eval x.idx, x.reg) := by
    intro j
    fin_cases j
    · exact ⟨r₀, by simp, by simp [hrr, hre₀]⟩
    · exact ⟨r₁, by simp, by simp [hrr, hre₁]⟩
    · exact ⟨r₂, by simp, by simp [hrr, hre₂]⟩
    · exact ⟨r₃, by simp, by simp [hrr, hre₃]⟩
    · exact ⟨r₄, by simp, by simp [hrr, hre₄]⟩
    · exact ⟨r₅, by simp, by simp [hrr, hre₅]⟩
  have hkeep : ∀ reg i, (∀ x ∈ [r₀, r₁, r₂, r₃, r₄, r₅], ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
      ∀ j, (i, reg) ≠ rr j := by
    intro reg i hi j hj
    obtain ⟨x, hx, hxe⟩ := hcov j
    rw [hxe] at hj
    exact hi x hx ⟨(Prod.mk.inj hj).2, (Prod.mk.inj hj).1⟩
  have hys : ∀ y ∈ [y₀, y₁, y₂], ∃ a ∈ [a₀, a₁, a₂], y.val = dc + env.eval a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨a₀, by simp, by simp only [hy₀]; rw [he₀]⟩
    · exact ⟨a₁, by simp, by simp only [hy₁]; rw [he₁]⟩
    · exact ⟨a₂, by simp, by simp only [hy₂]; rw [he₂]⟩
  have h64 : (1 / (8 * ((8 : ℕ) : ℂ)) : ℂ) = 1 / 64 := by norm_num
  have hts : ∀ f ∈ [t], f.lfam = fam := fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht
  have htws : Fusion.DataWords dc lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
  have hyct' : ∀ v ∈ [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)], v.2 ≠ yc.val :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact fun h ↦ hyct (Fin.ext h)
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree₂ (yc := yc) hvc hcd (vWords_single hvt) htws hyct' hkc
    (by rw [hBU]; exact hBsq) (by rw [hBU]; exact hBh) hwidth₁
    hwidth₂ hw0 [a₀, a₁, a₂] [r₀, r₁, r₂, r₃, r₄, r₅] hmir' 8 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hωc : ω.src yc = some yc := hfix yc.val yc.isLt hcd
  have hωt : ω.src yt = some yt := hfix yt.val yt.isLt htd
  rw [hBU]
  have hAd : ∀ v, ¬ ω.Live v → OffWire lw v A := fun v hv ↦
    WireView.offWire_wireOp (fun h ↦ hv (by rw [← h]; exact ⟨yc, hωc⟩)) _
  have hBd : ∀ v, ¬ ω.Live v → OffWire lw v B := fun v hv ↦
    WireView.offWire_wireOp (fun h ↦ hv (by rw [← h]; exact ⟨yt, hωt⟩)) _
  refine ⟨[y₀, y₁, y₂], ?_⟩
  cases g
  · have hrun := Fusion.runBase_three vctx [.data c, .data t] [.data c] [.data t] false true true
      a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ _ _ _ hwords (vWords_single hvc) (vWords_single hvt) ha₀ ha₁
      ha₂ h01r h23r h45r s
    rw [Fusion.product_pair, hA_prod, hBU] at hrun
    refine ⟨_, hys, hrun, (Fusion.injBranches_length ..).trans (by norm_num),
      fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦
        Fusion.injBranches_records _ _ _ _ _ _ _ _ _ _ _ _ _ _ reg i (hkeep reg i hi) s' hs'⟩
    rw [h64]
    exact Fusion.cxBranches_view hAsq hBsq hAB hAh hBh hy01 hy02 hy12 (hoffA _ hdc₀)
      (hoffA _ hdc₁) (hoffA _ hdc₂) (hoffB _ hdc₀) (hoffB _ hdc₁) (hoffB _ hdc₂) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) _ hAd hBd hsq s' hs'
  · have hrun := Fusion.runBase_three vctx [.data c] [.data t] [.data c, .data t] true true false
      a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ _ _ _ (vWords_single hvc) (vWords_single hvt) hwords ha₀ ha₁
      ha₂ h01r h23r h45r s
    rw [Fusion.product_pair, hA_prod, hBU] at hrun
    refine ⟨_, hys, hrun, (Fusion.injBranches_length ..).trans (by norm_num),
      fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦
        Fusion.injBranches_records _ _ _ _ _ _ _ _ _ _ _ _ _ _ reg i (hkeep reg i hi) s' hs'⟩
    rw [h64]
    exact Fusion.czBranches_view hAsq hBsq hAB hAh hBh hy01 hy02 hy12 (hoffA _ hdc₀)
      (hoffA _ hdc₁) (hoffA _ hdc₂) (hoffB _ hdc₀) (hoffB _ hdc₁) (hoffB _ hdc₂) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) _ hAd hBd hsq s' hs'

set_option maxHeartbeats 4000000 in
/-- **A-FusedH is sound**: the lattice-surgery `CZ` simulates ppmc's `H_t CX(c, t) H_t`. -/
theorem simK_fusedH (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {c t : LFactor} {h₁ p h₂ : Trio} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (ht : t.lfam = fam) (hfree : opsFree [.data c, .data t] = true)
    (hpfree : (h₁.ports ++ p.ports ++ h₂.ports).all srcFree = true)
    (hrec : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) = true)
    (hdist : [h₁, p, h₂].all (fun h ↦
      sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
    (hports : [h₁, p, h₂].all (fun h ↦
      pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
    (hkind : c.lkind = .z ∧ t.lkind = .z)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Γ.mirror.contains r.reg) =
      true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.fusedH c t h₁ p h₂)))
    (hq : QOK M qcallOK env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFused π reserve₁ reserve₂ w (h₁.ports ++ p.ports ++ h₂.ports)
        (h₁.records ++ p.records ++ h₂.records))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.fusedH c t h₁ p h₂)))
      (runBody M qcall env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  obtain ⟨⟨wc, wt, hwords, hne⟩, hfit⟩ := hok
  obtain ⟨hvc, hvt⟩ := vWords_pair hwords
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
  subst hwc hwt
  obtain ⟨hkc, hkt⟩ := hkind
  have hmir' : ∀ x ∈ h₁.records ++ p.records ++ h₂.records, x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  set yc : Fin lw := ⟨vctx.eval c.patch * k + vctx.eval c.logical, hcl⟩ with hyc
  set yt : Fin lw := ⟨vctx.eval t.patch * k + vctx.eval t.logical, htl⟩ with hyt
  have hyct : yt ≠ yc := fun h ↦ hne (by have := congrArg Fin.val h; exact this.symm)
  have hZc : product lw [(c.lkind, vctx.eval c.patch * k + vctx.eval c.logical)] =
      wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hZt : product lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] =
      wireOp lw yt (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [hkt]; exact Fusion.product_port .z yt
  have hXt : product lw [((FormalRV.PPM.Prog.PKind.x), vctx.eval t.patch * k + vctx.eval t.logical)] =
      wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix := Fusion.product_port .x yt
  have hvx : vWord dc lw k vctx (.data t.asX) =
      some (.x, vctx.eval t.patch * k + vctx.eval t.logical) := by
    simp only [vWord, FormalRV.QParamQEC.Syntax.LFactor.asX]
    rw [if_pos ⟨htl, htd⟩]
  /- The trios' ports and records. -/
  have memP : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ a ∈ q.ports,
      a ∈ h₁.ports ++ p.ports ++ h₂.ports := by
    intro q hq a ha
    rcases hq with rfl | rfl | rfl <;> simp [ha]
  have memR : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ x ∈ q.records,
      x ∈ h₁.records ++ p.records ++ h₂.records := by
    intro q hq x hx
    rcases hq with rfl | rfl | rfl <;> simp [hx]
  have memT : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → q ∈ [h₁, p, h₂] := by
    intro q hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hpe : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ a ∈ q.ports, env.eval a = vctx.eval a :=
    fun q hq a ha ↦ hA.eval (List.all_eq_true.mp hpfree a (memP q hq a ha))
  have hre : ∀ x ∈ h₁.records ++ p.records ++ h₂.records, env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  have fits : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → Fusion.Trio.Fits dc lw vctx q := fun q hq ↦
    ⟨hfit _ (memP q hq _ (by simp [Trio.ports])), hfit _ (memP q hq _ (by simp [Trio.ports])),
      hfit _ (memP q hq _ (by simp [Trio.ports]))⟩
  have apart : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → Fusion.Trio.Apart vctx q := by
    intro q hq
    have hd := List.all_eq_true.mp hdist q (memT q hq)
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨d01, d23⟩, d45⟩ := hd
    have e : ∀ x ∈ q.records, env.eval x.idx = vctx.eval x.idx := fun x hx ↦
      hre x (memR q hq x hx)
    refine ⟨fun ⟨h1, h2⟩ ↦ sdistinct_sound env d01 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env d23 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env d45 (Prod.ext h1.symm ?_)⟩
    · rw [e _ (by simp [Trio.records]), e _ (by simp [Trio.records])]; exact h2.symm
    · rw [e _ (by simp [Trio.records]), e _ (by simp [Trio.records])]; exact h2.symm
    · rw [e _ (by simp [Trio.records]), e _ (by simp [Trio.records])]; exact h2.symm
  have sep : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ →
      dc + vctx.eval q.a₀ ≠ dc + vctx.eval q.a₁ ∧ dc + vctx.eval q.a₀ ≠ dc + vctx.eval q.a₂ ∧
        dc + vctx.eval q.a₁ ≠ dc + vctx.eval q.a₂ := by
    intro q hq
    have hd := List.all_eq_true.mp hports q (memT q hq)
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨p01, p02⟩, p12⟩ := hd
    have e : ∀ a ∈ q.ports, env.eval a = vctx.eval a := hpe q hq
    refine ⟨fun h ↦ pdistinct_sound env p01 ?_, fun h ↦ pdistinct_sound env p02 ?_,
      fun h ↦ pdistinct_sound env p12 ?_⟩ <;>
      rw [e _ (by simp [Trio.ports]), e _ (by simp [Trio.ports])] <;> omega
  have hf₁ := fits h₁ (Or.inl rfl)
  have hfp := fits p (Or.inr (Or.inl rfl))
  have hf₂ := fits h₂ (Or.inr (Or.inr rfl))
  have hs₁ := sep h₁ (Or.inl rfl)
  have hsp := sep p (Or.inr (Or.inl rfl))
  have hs₂ := sep h₂ (Or.inr (Or.inr rfl))
  set y₀ : Fin lw := ⟨dc + vctx.eval h₁.a₀, by have := hf₁.1; omega⟩ with hy₀
  set y₁ : Fin lw := ⟨dc + vctx.eval h₁.a₁, by have := hf₁.2.1; omega⟩ with hy₁
  set y₂ : Fin lw := ⟨dc + vctx.eval h₁.a₂, by have := hf₁.2.2; omega⟩ with hy₂
  set y₃ : Fin lw := ⟨dc + vctx.eval p.a₀, by have := hfp.1; omega⟩ with hy₃
  set y₄ : Fin lw := ⟨dc + vctx.eval p.a₁, by have := hfp.2.1; omega⟩ with hy₄
  set y₅ : Fin lw := ⟨dc + vctx.eval p.a₂, by have := hfp.2.2; omega⟩ with hy₅
  set y₆ : Fin lw := ⟨dc + vctx.eval h₂.a₀, by have := hf₂.1; omega⟩ with hy₆
  set y₇ : Fin lw := ⟨dc + vctx.eval h₂.a₁, by have := hf₂.2.1; omega⟩ with hy₇
  set y₈ : Fin lw := ⟨dc + vctx.eval h₂.a₂, by have := hf₂.2.2; omega⟩ with hy₈
  have hys : ∀ y ∈ [y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂],
      ∃ a ∈ h₁.ports ++ p.ports ++ h₂.ports, y.val = dc + env.eval a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h₂.a₀, memP h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports]),
        by rw [hpe h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₂.a₁, memP h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports]),
        by rw [hpe h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₂.a₂, memP h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports]),
        by rw [hpe h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨p.a₀, memP p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports]),
        by rw [hpe p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨p.a₁, memP p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports]),
        by rw [hpe p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨p.a₂, memP p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports]),
        by rw [hpe p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₁.a₀, memP h₁ (Or.inl rfl) _ (by simp [Trio.ports]),
        by rw [hpe h₁ (Or.inl rfl) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₁.a₁, memP h₁ (Or.inl rfl) _ (by simp [Trio.ports]),
        by rw [hpe h₁ (Or.inl rfl) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₁.a₂, memP h₁ (Or.inl rfl) _ (by simp [Trio.ports]),
        by rw [hpe h₁ (Or.inl rfl) _ (by simp [Trio.ports])]⟩
  have hydc : ∀ y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈], yc ≠ y ∧ yt ≠ y := by
    intro y hy
    have hdy : dc ≤ y.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.le_add_right _ _
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp only [hyc] at this; omega,
      fun h ↦ by have := congrArg Fin.val h; simp only [hyt] at this; omega⟩
  have hbig : (1 / (8 * ((32768 : ℕ) : ℂ)) : ℂ) = 1 / 262144 := by norm_num
  have hts : ∀ f ∈ [t], f.lfam = fam := fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht
  have htws : Fusion.DataWords dc lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
  have hyct' : ∀ v ∈ [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)], v.2 ≠ yc.val :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact fun h ↦ hyct (Fin.ext h)
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree (yc := yc) hvc hcd (vWords_single hvt) htws hyct' hkc
    (by rw [hZt]; exact Fusion.wireOp_pauliZ_sq yt) (by rw [hZt]; exact Fusion.wireOp_pauliZ_herm yt)
    hwidth₁ hwidth₂ hw0 _ _ hmir' 32768 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hωc : ω.src yc = some yc := hfix yc.val yc.isLt hcd
  have hωt : ω.src yt = some yt := hfix yt.val yt.isLt htd
  rw [hZt]
  have hrun := Fusion.runBase_fusedH vctx c t h₁ p h₂ hvc hvt hvx hf₁ hfp hf₂
    (apart h₁ (Or.inl rfl)) (apart p (Or.inr (Or.inl rfl))) (apart h₂ (Or.inr (Or.inr rfl))) s
  rw [Fusion.product_pair, hZc, hZt, hXt] at hrun
  refine ⟨[y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂], _, hys, hrun, ?_, fun s' hs' ↦ ?_,
    fun s' hs' reg i hi ↦ ?_⟩
  · refine (Fusion.length_flatMap_const _ _ (64 * 64) (fun s₁ _ ↦ ?_)).trans ?_
    · refine (Fusion.length_flatMap_const _ _ 64 (fun s₂ _ ↦ Fusion.trioBranches_length ..)).trans ?_
      rw [Fusion.trioBranches_length]
    · rw [Fusion.trioBranches_length]
  · rw [hbig]
    exact Fusion.hcxhBranches_view hyct.symm (fun h ↦ hs₁.1 (congrArg Fin.val h))
      (fun h ↦ hs₁.2.1 (congrArg Fin.val h)) (fun h ↦ hs₁.2.2 (congrArg Fin.val h))
      (fun h ↦ hsp.1 (congrArg Fin.val h)) (fun h ↦ hsp.2.1 (congrArg Fin.val h))
      (fun h ↦ hsp.2.2 (congrArg Fin.val h)) (fun h ↦ hs₂.1 (congrArg Fin.val h))
      (fun h ↦ hs₂.2.1 (congrArg Fin.val h)) (fun h ↦ hs₂.2.2 (congrArg Fin.val h)) hydc
      (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) _ _ _ hωc hωt hsq s' hs'
  · have hi' : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ x ∈ q.records,
        ¬ (reg = x.reg ∧ i = vctx.eval x.idx) := fun q hq x hx h ↦
      hi x (memR q hq x hx) ⟨h.1, by rw [hre x (memR q hq x hx)]; exact h.2⟩
    obtain ⟨s₁, hs₁', hs'⟩ := List.mem_flatMap.mp hs'
    obtain ⟨s₂, hs₂', hs₃⟩ := List.mem_flatMap.mp hs'
    rw [Fusion.trioBranches_records _ _ _ _ _ _ _ h₂ _ s₂ reg i (hi' h₂ (Or.inr (Or.inr rfl))) s' hs₃,
      Fusion.trioBranches_records _ _ _ _ _ _ _ p _ s₁ reg i (hi' p (Or.inr (Or.inl rfl))) s₂ hs₂',
      Fusion.trioBranches_records _ _ _ _ _ _ _ h₁ _ s reg i (hi' h₁ (Or.inl rfl)) s₁ hs₁']


set_option maxHeartbeats 8000000 in
/-- **A-Had is sound**: the `H` gadget simulates ppmc's `H`.  The source's sixty-four branches
each clean to `1/128 · √2H (view R) √2H†` (`hadBranches_view`); the gadget's sixteen to
`1/32 · √2H (view R) √2H†` (`had_gate_density`, the ancilla dead); four equal parts of each
target branch pair with the source branches. -/
theorem simK_had (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {q : LFactor} {xFirst : Bool} {h : Trio} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
    (hq : q.lfam = fam) (hfree : opsFree [.data q] = true)
    (hpfree : h.ports.all srcFree = true)
    (hrec : h.records.all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
    (hports : (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
    (hkind : q.lkind = .z)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [q.asX, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [q])).length * nchecks))
    (hwidth₃ : ∀ env : Env, env.eval width₃ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, q.asX])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : h.records.all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.hadamard q xFirst h)))
    (hqok : QOK M qcallOK env
      (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) :
    ∃ K, SimK E env Γ (Γ.afterHad π reserve₁ reserve₂ reserve₃ w h.ports h.records)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.hadamard q xFirst h)))
      (runBody M qcall env
        (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) K := by
  /- §1. The premises. -/
  obtain ⟨⟨words, hwords⟩, hfit⟩ := hok
  obtain ⟨wq, hvq⟩ : ∃ wq, vWord dc lw k vctx (.data q) = some wq := by
    simp only [vWords, List.mapM_cons, List.mapM_nil] at hwords
    cases h' : vWord dc lw k vctx (.data q) with
    | none => simp [h'] at hwords
    | some wq => exact ⟨wq, rfl⟩
  obtain ⟨hwq, hql, hqd⟩ := vWord_data hvq
  subst hwq
  have hfree' := hfree
  simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree'
  obtain ⟨hqp, hqg⟩ := hfree'
  set yq : Fin lw := ⟨vctx.eval q.patch * k + vctx.eval q.logical, hql⟩ with hyq
  have hvx : vWord dc lw k vctx (.data q.asX) =
      some (.x, vctx.eval q.patch * k + vctx.eval q.logical) := by
    simp only [vWord, FormalRV.QParamQEC.Syntax.LFactor.asX]
    rw [if_pos ⟨hql, hqd⟩]
  have hmir' : ∀ x ∈ h.records, x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  /- §2. The data operators `Z_q`, `X_q`. -/
  set Zq : Density lw := wireOp lw yq (FormalRV.BQCode.Pauli.Z).toMatrix with hZqdef
  set Xq : Density lw := wireOp lw yq (FormalRV.BQCode.Pauli.X).toMatrix with hXqdef
  have hZq_prod : product lw [(q.lkind, vctx.eval q.patch * k + vctx.eval q.logical)] = Zq := by
    rw [hkind]; exact Fusion.product_port .z yq
  have hXq_prod : product lw [((FormalRV.PPM.Prog.PKind.x),
      vctx.eval q.patch * k + vctx.eval q.logical)] = Xq := Fusion.product_port .x yq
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
  have hgz : groundWord dc lw k (env.ground (ancillaFactor Γ.cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .z hb
  have hgx : groundWord dc lw k (env.ground (ancillaFactor Γ.cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .x hb
  have hfam : ∀ (l : LTarget), (∀ f ∈ l, f.lfam = fam ∨ f.lfam = "LogicalAncilla") →
      ∀ f ∈ env.target l, f.1 = fam ∨ f.1 = "LogicalAncilla" := by
    intro l hl f hf'
    simp only [Env.target, List.mem_map] at hf'
    obtain ⟨f', hf'', rfl⟩ := hf'
    exact hl f' hf''
  have hqX : q.asX.lfam = fam := hq
  obtain ⟨hPV₁, hfix₁⟩ := E.logical _ [(.x, yq.val), (.z, xw.val)] P₁
    (hfam _ (by simp [ancillaFactor, hqX])) (by simp [groundWords, Env.target, hgqx, hgz, hyq]) hP₁
  obtain ⟨hPV₂, hfix₂⟩ := E.logical _ [(q.lkind, yq.val)] P₂
    (hfam _ (by simp [hq])) (by simp [groundWords, Env.target, hgq, hyq]) hP₂
  obtain ⟨hPV₃, hfix₃⟩ := E.logical _ [(.x, xw.val), (.x, yq.val)] P₃
    (hfam _ (by simp [ancillaFactor, hqX])) (by simp [groundWords, Env.target, hgqx, hgx, hyq]) hP₃
  obtain ⟨hPzV, -⟩ := E.logical _ [(.z, xw.val)] Pz
    (hfam _ (by simp [ancillaFactor])) (by simp [groundWords, Env.target, hgz]) hPz
  obtain ⟨hPmV, -⟩ := E.logical _ [(.x, yq.val)] Pm
    (hfam _ (by simp [hqX])) (by simp [groundWords, Env.target, hgqx, hyq]) hPm
  obtain ⟨hPqV, -⟩ := E.logical _ [(q.lkind, yq.val)] Pq
    (hfam _ (by simp [hq])) (by simp [groundWords, Env.target, hgq, hyq]) hPq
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
  set c₂ := Γ.cur.had₂ π reserve₁ with hc₂
  set c₃ := Γ.cur.had₃ π reserve₁ reserve₂ with hc₃
  set c₄ := Γ.cur.had₄ π reserve₁ reserve₂ reserve₃ with hc₄
  have hwid : env.eval (c₄.readoutBand w).hi - env.eval (c₄.readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR env
    [q.asX, ancillaFactor Γ.cur.logical .z] c₁ Γ.blk width₁ (hwidth₁ env) hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix E qcall hM hchecks hR env [q] c₂ (Γ.blk + 1) width₂
    (hwidth₂ env) hP₂ hPV₂ hfix₂
  obtain ⟨hS₃, hmix₃⟩ := block_mix E qcall hM hchecks hR env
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
  set Kmid := Kernel.branch env (c₂.selector π) (Kernel.conjBy Pm) (Kernel.relabel id) with hKmid
  have hmidI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [q.asX]))) Kmid :=
    condFrame_implements M qcall env _ [q.asX] hPm
  have hmidC := branch_conj_carries env (c₂.selector π) Pm
  have hmidAdd : Kmid.Additive :=
    Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)
  set Kf := ((Kernel.branch env (c₁.selector π) (Kernel.conjBy Pm) (Kernel.relabel id)).andThen
      (Kernel.branch env (c₄.readoutBand w) (Kernel.conjBy Pm) (Kernel.relabel id))).andThen
    ((Kernel.branch env (c₂.selector π) (Kernel.conjBy Pq) (Kernel.relabel id)).andThen
      (Kernel.branch env (c₃.selector π) (Kernel.conjBy Pq) (Kernel.relabel id))) with hKf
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
          (.stmt (.condFrame [.bits .cRec (c₁.selector π) 0] [q.asX]))
          (.stmt (.condFrame [.bits .cRec (c₄.readoutBand w) 0] [q.asX])))
        (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [q]))
          (.stmt (.condFrame [.bits .cRec (c₃.selector π) 0] [q]))))) Kf :=
    implementsOn_seq M env qcall
      (implementsOn_seq M env qcall (condFrame_implements M qcall env _ [q.asX] hPm)
        (condFrame_implements M qcall env _ [q.asX] hPm) (branch_conj_carries env _ Pm))
      (implementsOn_seq M env qcall (condFrame_implements M qcall env _ [q] hPq)
        (condFrame_implements M qcall env _ [q] hPq) (branch_conj_carries env _ Pq))
      (carries_andThen (branch_conj_carries env _ Pm) (branch_conj_carries env _ Pm))
  set B₁ := blockKernel M env [q.asX, ancillaFactor Γ.cur.logical .z]
    (c₁.merged π [q.asX, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π.rounds (c₁.syndrome width₁)
    with hB₁
  set B₂ := blockKernel M env [q] (c₂.merged π [q] (Γ.blk + 1)) P₂ π.rounds (c₂.syndrome width₂)
    with hB₂
  set B₃ := blockKernel M env [ancillaFactor Γ.cur.logical .x, q.asX]
    (c₃.merged π [ancillaFactor Γ.cur.logical .x, q.asX] (Γ.blk + 2)) P₃ π.rounds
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
        (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) K :=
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
      vctx.eval q.patch * k + vctx.eval q.logical) else (q.lkind,
        vctx.eval q.patch * k + vctx.eval q.logical)] = wireOp lw yq (Fusion.hAxisM xFirst) := by
    cases xFirst
    · simpa [Fusion.hAxisM] using hZq_prod
    · simpa [Fusion.hAxisM] using hXq_prod
  have hax' : product lw [if xFirst then (q.lkind, vctx.eval q.patch * k + vctx.eval q.logical)
      else ((FormalRV.PPM.Prog.PKind.x), vctx.eval q.patch * k + vctx.eval q.logical)] =
      wireOp lw yq (Fusion.hAxisM' xFirst) := by
    cases xFirst
    · simpa [Fusion.hAxisM'] using hXq_prod
    · simpa [Fusion.hAxisM'] using hZq_prod
  have hrun := Fusion.runBase_had vctx q xFirst h hvq hvx hf happ s
  rw [hax, hax'] at hrun
  obtain ⟨S, hS, hSlen, hSq, hSr⟩ : ∃ S : List (SState lw),
      vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.hadamard q xFirst h)) s = .ok S ∧
        S.length = 64 ∧
      (∀ s' ∈ S, ω'.clean s'.quantum =
        (1 / 128 : ℂ) • (wireOp lw yq Fusion.hMat * ω'.view Rx * (wireOp lw yq Fusion.hMat)ᴴ)) ∧
      (∀ s' ∈ S, ∀ reg i, (∀ x ∈ h.records, ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
        s'.records reg i = s.records reg i) := by
    refine ⟨_, hrun, Fusion.trioBranches_length .., fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦ ?_⟩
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
  set rec1 : Bool → Nat → Bool := fun a ↦ mergedRecords tr (env.recAt c₁.records) a π.rounds
    with hrec1
  set rec2 : Bool → Bool → Nat → Bool := fun a β ↦
    mergedRecords (rec1 a) (env.recAt c₂.records) β π.rounds with hrec2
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
  have hO₂ : env.recAt c₂.records = env.recAt Γ.cur.records + 2 * π.rounds := by
    simp only [hc₂, Env.recAt, Cursors.had₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt c₃.records = env.recAt Γ.cur.records + 4 * π.rounds := by
    simp only [hc₃, Env.recAt, Cursors.had₃, Cursors.had₂, Cursors.fused₁, Cursors.advance,
      Env.eval_add, Env.eval_lit]
    omega
  have hO₄ : env.recAt (c₄.readoutBand w).lo = env.recAt Γ.cur.records + 6 * π.rounds := by
    simp only [hc₄, Env.recAt, Cursors.readoutBand, Cursors.had₄, Cursors.had₃, Cursors.had₂,
      Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₄h : env.recAt (c₄.readoutBand w).hi = env.recAt (c₄.readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hsel : ∀ c : Cursors, env.recAt (c.selector π).lo = env.recAt c.records + 2 * π.rounds - 2 ∧
      env.recAt (c.selector π).hi = env.recAt c.records + 2 * π.rounds := by
    intro c
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  have hc₁r : env.recAt c₁.records = env.recAt Γ.cur.records := by
    simp only [hc₁, Env.recAt, Cursors.fused₁]
  have hpar2 : ∀ a β : Bool,
      parity (rec2 a β) (env.recAt (c₂.selector π).lo) (env.recAt (c₂.selector π).hi) = β := by
    intro a β
    rw [(hsel c₂).1, (hsel c₂).2]
    exact final_pair_parity _ _ β π.rounds hR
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
    mergedRecords (rec2 p.1 p.2) (env.recAt c₃.records) γ π.rounds with hrec3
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
  have hPo' : PortsOK dc k env (Γ.afterHad π reserve₁ reserve₂ reserve₃ w h.ports h.records) ω' := by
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
        (env.frame.logical + env.eval (Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w).logical)
      have hlog : env.eval (Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w).logical =
          env.eval Γ.cur.logical + 1 := by
        simp only [Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂, Cursors.fused₁,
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
        (parity v.records (env.recAt (c₃.selector π).lo) (env.recAt (c₃.selector π).hi))
        (Fusion.frameIf Zq
          (parity v.records (env.recAt (c₂.selector π).lo) (env.recAt (c₂.selector π).hi))
          (Fusion.frameIf Xq
            (parity v.records (env.recAt (c₄.readoutBand w).lo) (env.recAt (c₄.readoutBand w).hi))
            (Fusion.frameIf Xq
              (parity v.records (env.recAt (c₁.selector π).lo) (env.recAt (c₁.selector π).hi))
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
      parity (r4f p γ e) (env.recAt (c₁.selector π).lo) (env.recAt (c₁.selector π).hi) = p.1 ∧
      parity (r4f p γ e) (env.recAt (c₂.selector π).lo) (env.recAt (c₂.selector π).hi) = p.2 ∧
      parity (r4f p γ e) (env.recAt (c₃.selector π).lo) (env.recAt (c₃.selector π).hi) = γ ∧
      parity (r4f p γ e) (env.recAt (c₄.readoutBand w).lo) (env.recAt (c₄.readoutBand w).hi) =
        e := by
    intro p γ e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hsel c₁).1, (hsel c₁).2]
      refine (parity_congr (rec1 p.1) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity tr _ p.1 π.rounds hR)
      show readoutRecords (mergedRecords (mergedRecords (rec1 p.1) _ p.2 π.rounds) _ γ π.rounds)
        _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hc₁r] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hc₁r] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; rw [hc₁r] at hj; omega)]
    · rw [(hsel c₂).1, (hsel c₂).2]
      refine (parity_congr (rec2 p.1 p.2) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity _ _ p.2 π.rounds hR)
      show readoutRecords (mergedRecords (rec2 p.1 p.2) _ γ π.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hO₂] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hO₂] at hj; omega)]
    · rw [(hsel c₃).1, (hsel c₃).2]
      refine (parity_congr (rec3 p γ) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity _ _ γ π.rounds hR)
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
        mergedRecords_below tr (env.recAt c₁.records) p.1 π.rounds j (by rw [hc₁r]; exact hj)]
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
  · show Fresh env (env.recAt (Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w).records)
      (h.records.map Entry.barrier ++ Γ.recs)
    exact fresh_barriers env _ Γ.recs _ (fresh_mono env (by
      simp only [Env.recAt, Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]; omega) Γ.recs hr.fresh)
  · intro r hrm
    show u.source r = s'.records r
    rw [hsrcu]
    refine (hr.mirror r hrm).trans ?_
    funext i
    exact (hSr s' hs' r i (fun x hx hh ↦ hmir' x hx (by rw [← hh.1]; exact hrm))).symm


set_option maxHeartbeats 4000000 in
/-- **A-FusedPair is sound**: the lattice-surgery CNOT from `c` onto `X_t X_u` simulates ppmc's
`CX(c,t) CX(c,u)` with its two `Z_c` quarters merged: its five steps run into `4⁴` branches
(`FuseSteps`), each `1/256 · G (view R) G†` with `G = Π₊(Z_c) + Π₋(Z_c) X_t X_u` (`pair_op`). -/
theorem simK_fusedPair (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {c t u : LFactor} {p : Trio} {a₃ : IdxExpr} {r₆ r₇ : CSite} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (ht : t.lfam = fam) (hu : u.lfam = fam)
    (hfree : opsFree [.data c, .data t, .data u] = true)
    (hpfree : (p.ports ++ [a₃]).all srcFree = true)
    (hrec : (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
      sdistinct r₆ r₇) = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t, u])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : (p.records ++ [r₆, r₇]).all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.fusedPair c t u p a₃ r₆ r₇)))
    (hq : QOK M qcallOK env
      (fusedBlock π c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFused π reserve₁ reserve₂ w (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.fusedPair c t u p a₃ r₆ r₇)))
      (runBody M qcall env
        (fusedBlock π c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  obtain ⟨⟨wc, wt, wu, hwords, hct, hcu, htu⟩, hfit⟩ := hok
  obtain ⟨hvc, hvt, hvu⟩ := vWords_triple hwords
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
  obtain ⟨hwu, hul, hud⟩ := vWord_data hvu
  subst hwc hwt hwu
  obtain ⟨hkc, hkt, hku⟩ := hkind
  have hmir' : ∀ x ∈ p.records ++ [r₆, r₇], x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  set yc : Fin lw := ⟨vctx.eval c.patch * k + vctx.eval c.logical, hcl⟩ with hyc
  set yt : Fin lw := ⟨vctx.eval t.patch * k + vctx.eval t.logical, htl⟩ with hyt
  set yu : Fin lw := ⟨vctx.eval u.patch * k + vctx.eval u.logical, hul⟩ with hyu
  have hct' : yc ≠ yt := fun h ↦ hct (congrArg Fin.val h)
  have hcu' : yc ≠ yu := fun h ↦ hcu (congrArg Fin.val h)
  have htu' : yt ≠ yu := fun h ↦ htu (congrArg Fin.val h)
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  set Xt : Density lw := wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix with hXtdef
  set Xu : Density lw := wireOp lw yu (FormalRV.BQCode.Pauli.X).toMatrix with hXudef
  have hA_prod : product lw [(c.lkind, vctx.eval c.patch * k + vctx.eval c.logical)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hXt_prod : product lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] = Xt := by
    rw [hkt]; exact Fusion.product_port .x yt
  have hXu_prod : product lw [(u.lkind, vctx.eval u.patch * k + vctx.eval u.logical)] = Xu := by
    rw [hku]; exact Fusion.product_port .x yu
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hXtsq : Xt * Xt = 1 := Fusion.wireOp_pauliX_sq yt
  have hXusq : Xu * Xu = 1 := Fusion.wireOp_pauliX_sq yu
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hXth : Xtᴴ = Xt := Fusion.wireOp_pauliX_herm yt
  have hXuh : Xuᴴ = Xu := Fusion.wireOp_pauliX_herm yu
  have hAXt : Xt * A = A * Xt := WireView.wireOp_comm (Ne.symm hct') _ _
  have hAXu : Xu * A = A * Xu := WireView.wireOp_comm (Ne.symm hcu') _ _
  have hXtXu : Xu * Xt = Xt * Xu := WireView.wireOp_comm (Ne.symm htu') _ _
  have hinv : ∀ {P Q : Density lw}, P * P = 1 → Q * Q = 1 → Q * P = P * Q →
      P * Q * (P * Q) = 1 := fun {P Q} hP hQ hPQ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Q, hPQ, Matrix.mul_assoc, hQ, Matrix.mul_one,
      hP]
  have hherm : ∀ {P Q : Density lw}, Pᴴ = P → Qᴴ = Q → Q * P = P * Q → (P * Q)ᴴ = P * Q :=
    fun {P Q} hP hQ hPQ ↦ by rw [Matrix.conjTranspose_mul, hP, hQ, hPQ]
  set tws : List Word := [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical),
    (u.lkind, vctx.eval u.patch * k + vctx.eval u.logical)] with htwsdef
  have hB : product lw tws = Xt * Xu := by rw [htwsdef, Fusion.product_pair, hXt_prod, hXu_prod]
  have hts : ∀ f ∈ [t, u], f.lfam = fam := fun f hf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ht
    · exact hu
  have htws : Fusion.DataWords dc lw tws := fun v hv ↦ by
    simp only [htwsdef, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨htd, htl⟩
    · exact ⟨hud, hul⟩
  have hyct' : ∀ v ∈ tws, v.2 ≠ yc.val := fun v hv ↦ by
    simp only [htwsdef, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact fun h ↦ hct h.symm
    · exact fun h ↦ hcu h.symm
  /- The source's five steps. -/
  have hpe : ∀ a ∈ p.ports ++ [a₃], env.eval a = vctx.eval a :=
    fun a ha ↦ hA.eval (List.all_eq_true.mp hpfree a ha)
  have hre : ∀ x ∈ p.records ++ [r₆, r₇], env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  simp only [Bool.and_eq_true] at hdist
  obtain ⟨⟨⟨hd01, hd23⟩, hd45⟩, hd67⟩ := hdist
  have hapart : ∀ (x y : CSite), x ∈ p.records ++ [r₆, r₇] → y ∈ p.records ++ [r₆, r₇] →
      sdistinct x y = true → ¬ (y.reg = x.reg ∧ vctx.eval y.idx = vctx.eval x.idx) :=
    fun x y hx hy hd ⟨h1, h2⟩ ↦ sdistinct_sound env hd (Prod.ext h1.symm (by
      rw [hre x hx, hre y hy]; exact h2.symm))
  have hmR : ∀ x, x = p.r₀ ∨ x = p.r₁ ∨ x = p.r₂ ∨ x = p.r₃ ∨ x = p.r₄ ∨ x = p.r₅ ∨ x = r₆ ∨
      x = r₇ → x ∈ p.records ++ [r₆, r₇] := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Trio.records]
  have hmP : ∀ a, a = p.a₀ ∨ a = p.a₁ ∨ a = p.a₂ ∨ a = a₃ → a ∈ p.ports ++ [a₃] := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [Trio.ports]
  have hsteps : ∀ st ∈ Fusion.pairSteps c t u p a₃ r₆ r₇, st.OK dc lw k vctx := by
    intro st hst
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, Fusion.vWords_two hvc hvt, fun v hv ↦ ?_, ?_, ?_, hfit _ (hmP _ (Or.inl rfl)),
        hapart _ _ (hmR _ (Or.inl rfl)) (hmR _ (Or.inr (Or.inl rfl))) hd01⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨htd, htl⟩
      · rw [Fusion.product_pair, hA_prod, hXt_prod]; exact hinv hAsq hXtsq hAXt
      · rw [Fusion.product_pair, hA_prod, hXt_prod]; exact hherm hAh hXth hAXt
    · refine ⟨_, Fusion.vWords_one hvc, fun v hv ↦ ?_⟩
      rw [List.mem_singleton.mp hv]; exact ⟨hcd, hcl⟩
    · refine ⟨_, Fusion.vWords_one hvt, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inl rfl))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inl rfl))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hd23⟩
      · rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
      · rw [hXt_prod]; exact hXtsq
      · rw [hXt_prod]; exact hXth
    · refine ⟨_, Fusion.vWords_two hvc hvu, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inr (Or.inl rfl)))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hd45⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨hud, hul⟩
      · rw [Fusion.product_pair, hA_prod, hXu_prod]; exact hinv hAsq hXusq hAXu
      · rw [Fusion.product_pair, hA_prod, hXu_prod]; exact hherm hAh hXuh hAXu
    · refine ⟨_, Fusion.vWords_one hvu, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inr (Or.inr rfl)))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) hd67⟩
      · rw [List.mem_singleton.mp hv]; exact ⟨hud, hul⟩
      · rw [hXu_prod]; exact hXusq
      · rw [hXu_prod]; exact hXuh
  have hop : Fusion.stepsOp dc lw k vctx (Fusion.pairSteps c t u p a₃ r₆ r₇) =
      Fusion.eigP A + Fusion.eigM A * product lw tws := by
    rw [hB, ← Fusion.pair_op hAsq hXtsq hXusq hAXt hAXu hXtXu]
    simp only [Fusion.stepsOp, Fusion.PStep.op, Fusion.pairSteps, Fusion.vWords_two hvc hvt,
      Fusion.vWords_one hvc, Fusion.vWords_one hvt, Fusion.vWords_two hvc hvu,
      Fusion.vWords_one hvu, Option.getD_some, Fusion.product_pair, hA_prod, hXt_prod, hXu_prod]
  /- The core, with `m = 32`: the gadget's eight branches against the source's `256`. -/
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree (yc := yc) (tws := tws) hvc hcd (Fusion.vWords_two hvt hvu) htws hyct'
    hkc (by rw [hB]; exact hinv hXtsq hXusq hXtXu) (by rw [hB]; exact hherm hXth hXuh hXtXu)
    hwidth₁ hwidth₂ hw0 (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]) hmir' 32 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hfix' := hfix.killSrcs
    (Fusion.stepsPorts_ge (dc := dc) (lw := lw) vctx (Fusion.pairSteps c t u p a₃ r₆ r₇))
  have hlA : (ω.killSrcs (Fusion.stepsPorts dc lw vctx (Fusion.pairSteps c t u p a₃ r₆ r₇))).Lifts
      A A := (ω.killSrcs _).lifts_wireOp (hfix' yc.val yc.isLt hcd) _
  have hG : (ω.killSrcs (Fusion.stepsPorts dc lw vctx (Fusion.pairSteps c t u p a₃ r₆ r₇))).Lifts
      (Fusion.eigP A + Fusion.eigM A * product lw tws)
      (Fusion.eigP A + Fusion.eigM A * product lw tws) :=
    (ω.killSrcs _).lifts_add (Fusion.lifts_eigP hlA)
      ((ω.killSrcs _).lifts_mul (Fusion.lifts_eigM hlA) (hfix'.lifts htws))
  refine ⟨Fusion.stepsPorts dc lw vctx (Fusion.pairSteps c t u p a₃ r₆ r₇),
    Fusion.stepsBranches dc lw k vctx (Fusion.pairSteps c t u p a₃ r₆ r₇) s, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨ops, a, ra, rb, u', hm, hya⟩ := Fusion.stepsPorts_mem vctx _ y hy
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hm
    have ha : a ∈ p.ports ++ [a₃] := by
      rcases hm with h | h | h | h | h <;>
        simp only [Fusion.PStep.inj.injEq, reduceCtorEq] at h
      · exact hmP _ (Or.inl h.2.1)
      · exact hmP _ (Or.inr (Or.inl h.2.1))
      · exact hmP _ (Or.inr (Or.inr (Or.inl h.2.1)))
      · exact hmP _ (Or.inr (Or.inr (Or.inr h.2.1)))
    exact ⟨a, ha, by rw [hya, hpe a ha]⟩
  · exact Fusion.steps_run vctx _ hsteps s
  · rw [Fusion.stepsBranches_length vctx _ hsteps s]
    simp [Fusion.injCount, Fusion.pairSteps, Fusion.PStep.injs]
  · intro s' hs'
    rw [Fusion.stepsBranches_view vctx _ hsteps ω s Rx hfix hsq s' hs', hop, Wiring.view_smul,
      (ω.killSrcs _).lifts_conj hG ((ω.killSrcs _).lifts_conjTranspose hG)]
    congr 1
    simp only [Fusion.injCount, Fusion.pairSteps, Fusion.PStep.injs]
    norm_num
  · intro s' hs' reg i hi
    refine Fusion.stepsBranches_records vctx _ s reg i (fun st hst hc' ↦ ?_) s' hs'
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    have key : ∀ x ∈ p.records ++ [r₆, r₇], (i, reg) = (vctx.eval x.idx, x.reg) → False :=
      fun x hx h ↦ hi x hx ⟨(Prod.mk.inj h).2, by rw [hre x hx]; exact (Prod.mk.inj h).1⟩
    rcases hst with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fusion.PStep.cells, List.mem_cons, List.not_mem_nil, or_false] at hc'
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inl rfl)) h
      · exact key _ (hmR _ (Or.inr (Or.inl rfl))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inl rfl)))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) h

end FormalRV.Compile.Passes.Layout
