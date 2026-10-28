import FormalRV.Compile.Passes.Layout.LayoutKernels
import FormalRV.Compile.Passes.CallScope
import FormalRV.Compile.Passes.Fuse.FuseSteps

/-!
# L5 soundness: environments, the encoding and the straight-line rules

The QEC environment of a VQEC context (`qenv`), the operand and program conditions `LeavesOK`,
`StmtOK` and `QOK`, the simulation relation `Simulates`, and the straight-line rules: `simK_skip`,
`simK_seq`, `simK_frame`, `simK_rotate`, the conditional frames and the guards.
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

end FormalRV.Compile.Passes.Layout
