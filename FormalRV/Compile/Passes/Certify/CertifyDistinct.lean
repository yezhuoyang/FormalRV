import FormalRV.Compile.Passes.Certify.Certify
import FormalRV.Compile.Register.AddressedActionComplete

/-!
# The declared code represents every compatible target

`compile_sound_certified` decides the model obligation of the printed program with
`codeLogicalB`: at the parameter point, every target is interpreted in the declared code and its
signed-support certificate (`quantumCheck`) is computed.  This module proves, once for every code
that `checkCode` accepts, that a syntactic test on the target suffices.

* `codeLogicalB_of_layout`: under a placement that lays the target's blocks out injectively and
  within the register (`VirtualLayout.Valid`), a target whose logical indices are `< k` and whose
  factors pairwise commute by the symplectic table (`factorsCommute`: equal kinds, or distinct
  logical qubits) is represented.  Factors on distinct blocks have disjoint supports; factors on
  one block commute as the table `checkCode` certifies says, `Ȳ = i X̄ Z̄` included; every
  declared check centralizes every selected logical; every phase is `±1`.
* `distinctB`: the test for the multi-block placement `famPlacement`: every factor's physical
  block is in range and its logical index `< k`; distinct addresses occupy distinct physical
  blocks; two factors on one logical qubit have the same kind.  It reads the target, `k` and
  the block counts, never an operator of the code.  `distinctB_sound`.
* `qokB_mono`: `qokB` is monotone in its two tests.
* `compile_sound_certified_distinct`, `compile_sound_certified_distinct_hygienic`: the end-to-end
  theorems with model obligation `qokB (distinctB k cd (cd + ca))`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State GroundFactor Delivery codeModel
  codeModel_laws enter)
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog Stmt)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.AddressedPauliMatrix (Address Density Placement address addresses
  interpret quantumCheck)
open FormalRV.Compile.CodeInterpretation (checkCode)
open FormalRV.Compile.TranslationValidation (factorsCommute)

/-! ## §1. Monotonicity of the decided obligations -/

section Mono

variable {lb₁ lb₂ : List GroundFactor → Bool} {db₁ db₂ : Delivery → String × Nat × Nat → Bool}

theorem stmtB_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true) (env : Env) :
    ∀ i : Stmt, stmtB lb₁ db₁ env i = true → stmtB lb₂ db₂ env i = true
  | .frame _, h => hl _ h
  | .condFrame _ _, h => hl _ h
  | .mergeOp _ _, h => hl _ h
  | .magic _ _ (some _), h => hd _ _ h
  | .magic _ _ none, _ => rfl
  | .prepState _ _, h => hd _ _ h
  | .alloc _ _, _ => rfl
  | .prepPlus _, _ => rfl
  | .request _, _ => rfl
  | .condMerge _ _ _, _ => rfl
  | .mergeBatch _, _ => rfl
  | .extract _ none, _ => rfl
  | .extract _ (some ⟨_, _, _, _, _, none⟩), _ => rfl
  | .extract _ (some ⟨_, _, _, _, _, some _⟩), h => by
      simp only [stmtB, List.all_eq_true] at h ⊢
      exact fun f hf ↦ hl _ (h f hf)
  | .split _, _ => rfl
  | .release, _ => rfl
  | .decode _ _, _ => rfl
  | .measLogical _ _, h => hl _ h
  | .ppmRot _, h => hl _ h
  | .storeSrc _ _ _, _ => rfl
  | .transversal _ _, _ => rfl

theorem qokBody_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true)
    {qcb₁ qcb₂ : Env → String → List IdxExpr → Bool}
    (hcall : ∀ env g args, qcb₁ env g args = true → qcb₂ env g args = true) :
    ∀ (q : Prog) (env : Env), qokBody lb₁ db₁ qcb₁ env q = true →
      qokBody lb₂ db₂ qcb₂ env q = true
  | .skip, _, _ => rfl
  | .stmt i, env, h => stmtB_mono hl hd env i h
  | .seq a b, env, h => by
      simp only [qokBody, Bool.and_eq_true] at h ⊢
      exact ⟨qokBody_mono hl hd hcall a env h.1, qokBody_mono hl hd hcall b env h.2⟩
  | .forRange v lo hi b, env, h => by
      simp only [qokBody, List.all_eq_true, List.mem_range] at h ⊢
      exact fun j hj ↦ qokBody_mono hl hd hcall b _ (h j hj)
  | .guard _ b, env, h => qokBody_mono hl hd hcall b env h
  | .call g args, env, h => hcall env g args h

theorem qcallB_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true) (qgs : List Gadget) :
    ∀ (n : Nat) (env : Env) (g : String) (args : List IdxExpr),
      qcallB lb₁ db₁ qgs n env g args = true → qcallB lb₂ db₂ qgs n env g args = true
  | 0, _, _, _, _ => rfl
  | n + 1, env, g, args, h => by
      cases hf : qgs.find? (fun h ↦ h.gname == g) with
      | none => simp only [qcallB, hf]
      | some qg =>
          cases he : enter env qg args with
          | none => simp only [qcallB, hf, he]
          | some callee =>
              simp only [qcallB, hf, he] at h ⊢
              exact qokBody_mono hl hd (qcallB_mono hl hd qgs n) qg.gbody callee h

/-- **`qokB` is monotone in its tests**: a program whose obligations the stronger tests accept
has them accepted by the weaker ones. -/
theorem qokB_mono (hl : ∀ t, lb₁ t = true → lb₂ t = true)
    (hd : ∀ d b, db₁ d b = true → db₂ d b = true) {qgs : List Gadget} {fuel : Nat} {env : Env}
    {body : Prog} (h : qokB lb₁ db₁ qgs fuel env body = true) :
    qokB lb₂ db₂ qgs fuel env body = true :=
  qokBody_mono hl hd (qcallB_mono hl hd qgs fuel) body env h

end Mono

/-! ## §2. Compatible targets are represented, for every placement -/

/-- **The declared code represents every compatible target.**  For a code that `checkCode`
accepts and a placement laying the target's blocks out injectively within `width` wires, a target
whose logical indices are `< k` and whose factors pairwise commute by the symplectic table
passes the signed-support certificate. -/
theorem codeLogicalB_of_layout {code : CodeBlock} (hc : checkCode code = true) {width : Nat}
    {place : Placement} {t : List GroundFactor}
    (layout : VirtualLayout.Valid width code.n place t)
    (logical : ∀ f ∈ t, f.2.2.1 < code.k) (compatible : t.Pairwise factorsCommute) :
    codeLogicalB code width place t = true := by
  have h := AddressedActionComplete.checked code hc layout t logical (fun _ ha ↦ ha) compatible
  have hi := AddressedActionComplete.interpreted (width := width) (place := place) code hc t
    logical
  simp only [AddressedExecution.checkAction, hi, Bool.and_eq_true] at h
  simp only [codeLogicalB, hi]
  exact h.2

/-! ## §3. The multi-block placement -/

/-- The physical block of an address under `famPlacement n cd`: logical-ancilla block `b` is
block `cd + b`; block `b` of every other family is block `b`. -/
def physBlock (cd : Nat) (a : Address) : Nat :=
  if a.1 = "LogicalAncilla" then cd + a.2 else a.2

theorem famPlacement_eq (n cd : Nat) (a : Address) (i : Nat) :
    famPlacement n cd a i = n * physBlock cd a + i := rfl

theorem mem_addresses {t : List GroundFactor} {a : Address} (ha : a ∈ addresses t) :
    ∃ f ∈ t, address f = a := by
  simpa only [addresses, List.mem_eraseDups, List.mem_map] using ha

/-- Distinct addresses of the target occupy distinct physical blocks. -/
def Separated (cd : Nat) (f g : GroundFactor) : Prop :=
  address f = address g ∨ physBlock cd (address f) ≠ physBlock cd (address g)

instance (cd : Nat) (f g : GroundFactor) : Decidable (Separated cd f g) :=
  inferInstanceAs (Decidable (address f = address g ∨
    physBlock cd (address f) ≠ physBlock cd (address g)))

theorem separated_symm (cd : Nat) : Symmetric (Separated cd) :=
  fun _ _ h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun e ↦ Or.inr (Ne.symm e))

/-- A target whose physical blocks are `< blocks` and pairwise separated is laid out validly by
`famPlacement` on `n * blocks` wires. -/
theorem famPlacement_valid {n cd blocks : Nat} {t : List GroundFactor}
    (bounded : ∀ f ∈ t, physBlock cd (address f) < blocks)
    (separated : t.Pairwise (Separated cd)) :
    VirtualLayout.Valid (n * blocks) n (famPlacement n cd) t where
  bounded := by
    intro a ha i hi
    obtain ⟨f, hf, rfl⟩ := mem_addresses ha
    rw [famPlacement_eq]
    calc n * physBlock cd (address f) + i < n * (physBlock cd (address f) + 1) := by
          rw [Nat.mul_succ]; omega
      _ ≤ n * blocks := Nat.mul_le_mul_left n (bounded f hf)
  injective := by
    intro a ha b hb i hi j hj heq
    rw [famPlacement_eq, famPlacement_eq] at heq
    have hpos : 0 < n := by omega
    have hblk : physBlock cd a = physBlock cd b := by
      have hd := congrArg (· / n) heq
      simpa only [Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
        Nat.add_zero] using hd
    rw [hblk] at heq
    refine ⟨?_, by omega⟩
    obtain ⟨f, hf, rfl⟩ := mem_addresses ha
    obtain ⟨g, hg, rfl⟩ := mem_addresses hb
    by_cases hfg : f = g
    · rw [hfg]
    · exact (separated.forall (separated_symm cd) hf hg hfg).resolve_right (· hblk)

/-- **The syntactic test for `famPlacement`.**  Every factor has logical index `< k` and physical
block `< blocks`; two factors of the target sit on one address or on distinct physical blocks,
and commute by the symplectic table: the same kind, or distinct logical qubits. -/
def distinctB (k cd blocks : Nat) (t : List GroundFactor) : Bool :=
  t.all (fun f ↦ decide (f.2.2.1 < k ∧ physBlock cd (address f) < blocks)) &&
    decide (t.Pairwise fun f g ↦ Separated cd f g ∧ factorsCommute f g)

/-- **`distinctB` decides the declared code's model, for every certified code.**  For a code
that `checkCode` accepts, laid out on `cd` data and `ca` logical-ancilla blocks, every target
`distinctB` accepts is represented by the stabilizer model. -/
theorem distinctB_sound {code : CodeBlock} (hc : checkCode code = true) (cd ca : Nat)
    (t : List GroundFactor) (h : distinctB code.k cd (cd + ca) t = true) :
    codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd) t = true := by
  simp only [distinctB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact codeLogicalB_of_layout hc
    (famPlacement_valid (fun f hf ↦ (h.1 f hf).2) (h.2.imp fun hfg ↦ hfg.1))
    (fun f hf ↦ (h.1 f hf).1) (h.2.imp fun hfg ↦ hfg.2)

/-! ## §4. Certified by a syntactic model test -/

/-- **A validated program on certified code blocks implements its source**, with the model
obligation decided syntactically: as `compile_sound_certified`, where the printed body's targets
need only pass `distinctB` instead of the declared code's signed-support certificate. -/
theorem compile_sound_certified_distinct {code : CodeBlock}
    (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) (cd ca : Nat) {fam : String}
    (hfam : fam ≠ "LogicalAncilla") {π : Protocol} (hR : 0 < π.rounds)
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List Gadget} {body : Prog}
    (hvalid : validateProgram fam π code.stabs.length code.k gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fam π code.stabs.length code.k gs p env aenv ≤ fuel)
    (hops : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam gs p env aenv fuel
      π.eligible = true)
    (hq : qokB (distinctB code.k cd (cd + ca))
      (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (R : Density (code.k * (cd + ca))) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (code.k * cd) (code.k * (cd + ca))) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (code.k * cd) (code.k * (cd + ca))).view R, src⟩ = .ok S ∧
      run (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
            (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k))
          qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiBlock c cd ca fam) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiBlock c cd ca fam) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_certified c hk cd ca hfam hR hvalid fuel env aenv hfuel hops
    (qokB_mono (fun t h ↦ distinctB_sound c.checked cd ca t h) (fun _ _ h ↦ h) hq) R src r y

/-- **Certified end to end through R1's hygiene, by a syntactic model test**: as
`compile_sound_certified_hygienic`, with the model obligation decided by `distinctB`. -/
theorem compile_sound_certified_distinct_hygienic {code : CodeBlock}
    (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) (cd ca : Nat) {fam : String}
    (hfam : fam ≠ "LogicalAncilla") {π : Protocol} (hR : 0 < π.rounds) {h : Hygiene.Header}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List Gadget} {body : Prog}
    (hvalid : validateHygienic fam π code.stabs.length code.k h gs p qgs body = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fam π code.stabs.length code.k (hygienic h gs p).1 (hygienic h gs p).2 env
      aenv ≤ fuel)
    (hops : operandsB (code.k * cd) (code.k * (cd + ca)) code.k fam (hygienic h gs p).1
      (hygienic h gs p).2 env aenv fuel π.eligible = true)
    (hq : qokB (distinctB code.k cd (cd + ca))
      (encDeliverB (code.k * (cd + ca)) (code.k * cd) code.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (R : Density (code.k * (cd + ca))) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (code.k * cd) (code.k * (cd + ca))) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (code.k * cd) (code.k * (cd + ca))).view R, src⟩ = .ok S ∧
      run (codeModel code (code.n * (cd + ca)) (famPlacement code.n cd)
            (encDeliver (BlockRegister.certificate c.block (cd + ca)).matrix (code.k * cd) code.k))
          qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiBlock c cd ca fam) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiBlock c cd ca fam) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_certified_hygienic c hk cd ca hfam hR hvalid fuel env aenv hfuel hops
    (qokB_mono (fun t h ↦ distinctB_sound c.checked cd ca t h) (fun _ _ h ↦ h) hq) R src r y

#verify_clean qokB_mono
#verify_clean codeLogicalB_of_layout
#verify_clean famPlacement_valid
#verify_clean distinctB_sound
#verify_clean compile_sound_certified_distinct
#verify_clean compile_sound_certified_distinct_hygienic

end FormalRV.Compile.Passes
