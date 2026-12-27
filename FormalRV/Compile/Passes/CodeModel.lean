import FormalRV.Compile.Passes.SurgeryTemplate
import FormalRV.Compile.Code.AddressedPauliMatrix

/-!
# The declared code, in the stabilizer formalism, as a `Model`

`codeModel code width place` interprets the `.qec` file's own `codes:` declaration on a register
of `width` physical qubits in which block `(family, index)` occupies the wires `place (family,
index) 0 … place (family, index) (n-1)`:

* a logical factor `family[block][j] K` is the code's signed logical representative for `K̄_j`
  (`Y = i·X̄Z̄`) placed on that block, and a logical product is the product of its factors;
* a block's checks are the code's signed stabilizer rows placed on that block.

The interpretation is the existing `AddressedPauliMatrix.interpret`, and a product is accepted
only when its finite signed-support certificate `quantumCheck` passes (fail-closed: otherwise
the product has no representative and the `merge` statement errors).  `codeModel_laws` derives
every law the surgery template needs from that certificate; nothing is assumed.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.QecSemantics

open FormalRV.QParamQEC.Syntax FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.CodeInterpretation
open FormalRV.QParamPPM.Instrument (SurgeryPlan)
open FormalRV.QEC.Parametric (IdxExpr)
open scoped Kronecker

/-- The stabilizer-formalism model of a declared code. -/
noncomputable def codeModel (code : CodeBlock) (width : Nat) (place : Placement)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :
    Model (Fin (2 ^ width)) where
  logical t := match interpret code width place t with
    | some I => if quantumCheck width I then some (observable width I) else none
    | none => none
  checks b := code.stabs.map fun g ↦ signedMatrix width (ambient width code.n (place b)
    (denseOper code.n g))
  deliver := deliver

/-- **A check phase is a property of a code, not of a PPM.**  The model of a declared code reads
its checks and logical representatives only; the declared phases (which checks are extracted at
which cadence) do not enter it. -/
theorem codeModel_phases_irrelevant (code : CodeBlock) (phases : List CodePhase) (width : Nat)
    (place : Placement)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :
    codeModel { code with phases := phases } width place deliver =
      codeModel code width place deliver := rfl

theorem codeModel_logical {code : CodeBlock} {width : Nat} {place : Placement}
    {deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)}
    {t : List GroundFactor} {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ}
    (h : (codeModel code width place deliver).logical t = some P) :
    ∃ I, interpret code width place t = some I ∧ quantumCheck width I = true ∧
      P = observable width I := by
  simp only [codeModel] at h
  split at h
  · rename_i I hI
    split at h
    · exact ⟨I, hI, by assumption, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- **The stabilizer formalism supplies every law of the template.** -/
theorem codeModel_laws (code : CodeBlock) (width : Nat) (place : Placement)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :
    (codeModel code width place deliver).Laws := by
  -- the plan certificate at the zero state yields the state-independent facts
  have valid : ∀ I, quantumCheck width I = true →
      (⟨observable width I, AddressedPauliMatrix.parentMatrices width I, 0, 0⟩ :
        SurgeryPlan (Fin (2 ^ width))).ValidFor 0 := fun I hI ↦
    quantumCheck_plan_valid width I 0 0 0 hI (fun _ _ ↦ by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t P h
    obtain ⟨I, _, hI, rfl⟩ := codeModel_logical h
    exact (valid I hI).1
  · intro t P h
    obtain ⟨I, _, hI, rfl⟩ := codeModel_logical h
    exact (valid I hI).2.1
  · intro b S hS
    simp only [codeModel, List.mem_map] at hS
    obtain ⟨g, _, rfl⟩ := hS
    exact signedMatrix_hermitian width _ (by rw [ambient_phase]; exact denseOper_real code.n g)
  · intro t P h S hS
    obtain ⟨I, hIt, hI, rfl⟩ := codeModel_logical h
    have hparents := interpreted_parents code width place t I hIt
    apply ((valid I hI).2.2 S ?_).2.2.2
    simp only [codeModel, List.mem_flatMap, List.mem_map] at hS
    obtain ⟨b, hb, g, hg, rfl⟩ := hS
    show _ ∈ (I.parents).map (signedMatrix width)
    rw [hparents]
    apply List.mem_map.mpr
    refine ⟨ambient width code.n (place b) (denseOper code.n g), ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨g, hg, rfl⟩⟩

/-- **The surgery template, against the declared code.**  For a code that passes the signed
stabilizer check on the addressed blocks, the eight emitted statements measure the product of
the code's logical representatives, projectively, on every state in the parent codespace. -/
theorem surgeryBlock_measures_code (code : CodeBlock) (width : Nat) (place : Placement)
    (deliver : Delivery → String × Nat × Nat →
      Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
        Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ))
    (call : CallAlgebra (Fin (2 ^ width))) (env : Env)
    (target : LTarget) (m : MergedBlock) (rounds : IdxExpr) (syndrome parent : Band)
    (I : Interpretation) (hI : interpret code width place (env.target target) = some I)
    (hcheck : quantumCheck width I = true)
    (R : Nat) (hRpos : 0 < R)
    (hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R)
    (hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1)
    (hrounds : env.eval rounds = R)
    (hsyn : env.eval syndrome.hi - env.eval syndrome.lo =
      R * ((parentBlocks (env.target target)).flatMap
        (codeModel code width place deliver).checks).length)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (hcode : (codeModel code width place deliver).InCodespace (parentBlocks (env.target target)) ρ)
    (r y : Nat → Bool) (z : FormalRV.QParamPPM.CReg → Nat → Bool)
    (hfan : m.fan = none := by rfl) :
    ∃ L, runBody (codeModel code width place deliver) call env
        (surgeryBlock target m rounds syndrome parent) ⟨ρ ⊗ₖ zeroState, r, y, .idle, z⟩ = .ok L ∧
      mix L = mix
        [surgeryOutcome (observable width I) ρ r y z (env.recAt m.mout.lo) (env.synAt syndrome.lo) R
          (R * ((parentBlocks (env.target target)).flatMap
            (codeModel code width place deliver).checks).length) false,
         surgeryOutcome (observable width I) ρ r y z (env.recAt m.mout.lo) (env.synAt syndrome.lo) R
          (R * ((parentBlocks (env.target target)).flatMap
            (codeModel code width place deliver).checks).length) true] := by
  have hP : (codeModel code width place deliver).logical (env.target target) =
      some (observable width I) := by
    simp only [codeModel, hI, hcheck, ite_true]
  exact surgeryBlock_measures _ env (codeModel_laws code width place deliver) call target m
    rounds syndrome parent _ hP R hRpos hout hhelper hrounds hsyn ρ hcode r y z hfan

/-! ## Non-vacuity: the certificate holds for a real code and a mixed two-block product -/

/-- Two Steane blocks, consecutive on fourteen wires. -/
def steanePlacement : Placement := fun a i ↦ a.2 * 7 + i

/-- `Y̅` on block 0 times `Z̅` on block 1 — a mixed-axis product across two blocks. -/
def steaneYZ : List GroundFactor := [("LogicData", 0, 0, .y), ("LogicData", 1, 0, .z)]

theorem steaneYZ_certified :
    ∃ I, interpret steane 14 steanePlacement steaneYZ = some I ∧ quantumCheck 14 I = true :=
  ⟨_, rfl, by decide⟩

end FormalRV.Compile.Passes.QecSemantics
