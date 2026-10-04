import FormalRV.Compile.System.Physical.SystemGuardAssembly

/-! Composition from the actual QEC control syntax to the actual SysProg interpreter.
Source effects and opaque calls are local interfaces. Source control never reads a target
schedule: its loops bind source indices, and its guards evaluate source parity groups once.
The relation requires exact source/target coverage at every constructor. Guard administration
uses the existing inferred plan, retaining selector traffic and the body's time fence.

This is a structural refinement rule, not an assertion that all OCaml lowering branches satisfy
its local premises. Merge-seam resolution and physical leaf semantics remain explicit inputs;
resource admission, ownership and SSA are independent canonical certificate obligations.
-/
namespace FormalRV.Compile.QecSystemControl

open FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.System.SysProg SystemInstrument
abbrev Source := FormalRV.QParamQEC.Syntax.Prog
abbrev Statement := FormalRV.QParamQEC.Syntax.Stmt
abbrev SourceLeaf (α : Type*) := Environment → Statement → Step α
abbrev SourceCalls (α : Type*) :=
  Environment → String → List FormalRV.QEC.Parametric.IdxExpr → Step α

/-- Timing belongs to the target schedule. The source retains family/scalar call arguments
for its independent call interface, rather than erasing them before binding their signature. -/
def run (leaf : SourceLeaf α) (calls : SourceCalls α) (seam : Option RecordBand)
    (env : Environment) : Source → Step α
  | .skip, state => pureStep state
  | .stmt instruction, state => leaf env instruction state
  | .seq first second, state => follow (run leaf calls seam env first state)
      (run leaf calls seam env second)
  | .guard selectors body, state =>
      match SystemSelectors.expectedGroups env seam selectors with
      | none => .error .unsupportedLeaf
      | some groups => if SystemSelectors.observed state.records groups then
          run leaf calls seam env body state else pureStep state
  | .forRange name lo hi body, state =>
      runIndices (fun j ↦ run leaf calls seam
        (SystemInstrument.bind env name (lo.eval env + j)) body)
        (List.range (hi.eval env - lo.eval env)) state
  | .call name args, state => calls env name args state

/-- Local contracts for executed loop indices suffice, including empty and descending ranges. -/
theorem indices_congr (left right : Nat → Step α) (indices : List Nat)
    (same : ∀ i ∈ indices, left i = right i) :
    runIndices left indices = runIndices right indices := by
  induction indices with
  | nil => rfl
  | cons head rest ih =>
    funext state
    simp only [runIndices, same head (List.mem_cons_self ..),
      ih (fun i member ↦ same i (List.mem_cons_of_mem head member))]

def prepend (before : List SysProg) (body : SysProg) : SysProg := before.foldr .seq body

theorem prepend_identity (targetLeaf : Leaf α) (targetCalls : Calls α)
    (services : ∀ env offset op, SystemGuardValidation.serviceCheck env op.reads op = true →
      ∀ state, targetLeaf env offset op state = .ok [state])
    (env : Environment) (offset : Nat) (before : List SysProg) (body : SysProg)
    (valid : ∀ p ∈ before, SystemGuardAssembly.prefixCheck env offset p = true) :
    SystemInstrument.run targetLeaf targetCalls env offset (prepend before body) =
      SystemInstrument.run targetLeaf targetCalls env offset body := by
  induction before with
  | nil => rfl
  | cons head rest ih =>
    funext state
    change follow (SystemInstrument.run targetLeaf targetCalls env offset head state) _ = _
    rw [SystemGuardAssembly.prefix_identity_of targetLeaf services env offset head
      (valid head (List.mem_cons_self ..)) targetCalls state]
    have tail := ih (fun p member ↦ valid p (List.mem_cons_of_mem head member))
    change follow (.ok [state])
      (SystemInstrument.run targetLeaf targetCalls env offset (prepend rest body)) = _
    rw [tail]
    simp only [follow, collect]
    cases SystemInstrument.run targetLeaf targetCalls env offset body state <;> simp

/-- A derivation contains one local semantic obligation per statement or opaque call. Loops
and guards reuse child derivations; they never assume success of the complete caller. -/
inductive Refines (sourceLeaf : SourceLeaf α) (sourceCalls : SourceCalls α)
    (targetLeaf : Leaf α) (targetCalls : Calls α) (seam : Option RecordBand)
    (timing : SysParams) : Environment → Nat → Source → SysProg → Prop
  | skip : Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing env offset .skip .skip
  | statement (instruction : Statement) (target : SysProg)
      (proved : sourceLeaf env instruction =
        SystemInstrument.run targetLeaf targetCalls env offset target) :
      Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing env offset
        (.stmt instruction) target
  | seq
      (first : Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing
        env offset a x)
      (second : Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing
        env offset b y) :
      Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing env offset
        (.seq a b) (.seq x y)
  | guard (plan : SystemGuardAssembly.Plan timing env offset seam selectors target)
      (body : Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing
        env offset sourceBody plan.view.body) :
      Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing env offset
        (.guard selectors sourceBody) target
  | loop (name : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr) (period : Time)
      (body : ∀ j ∈ List.range (hi.eval env - lo.eval env),
        Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing
          (SystemInstrument.bind env name (lo.eval env + j))
          (offset + j * period.toNs env) sourceBody targetBody) :
      Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing env offset
        (.forRange name lo hi sourceBody) (.forRange name lo hi period targetBody)
  | guardThen (before : List SysProg) (bands : List RecordBand)
      (valid : ∀ p ∈ before, SystemGuardAssembly.prefixCheck env offset p = true)
      (plan : SystemGuardAssembly.Plan timing env offset seam selectors
        (prepend before (.guard bands targetBody)))
      (shape : plan.view.body = targetBody ∧ plan.view.bands = bands)
      (body : Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing
        env offset sourceBody targetBody)
      (rest : Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing
        env offset sourceRest targetRest) :
      Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing env offset
        (.seq (.guard selectors sourceBody) sourceRest)
        (prepend before (.seq (.guard bands targetBody) targetRest))
  | call (name : String) (args : List FormalRV.QEC.Parametric.IdxExpr) (target : SysProg)
      (proved : sourceCalls env name args =
        SystemInstrument.run targetLeaf targetCalls env offset target) :
      Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing env offset
        (.call name args) target

/-- Whole-source refinement, including the exact branch outputs and every propagated error.
Only validated selector services may be erased from the quantum/control interpretation;
their resource demand is still present in the target and its separate resource certificate. -/
theorem Refines.sound
    {sourceLeaf : SourceLeaf α} {sourceCalls : SourceCalls α}
    {targetLeaf : Leaf α} {targetCalls : Calls α} {seam : Option RecordBand}
    {timing : SysParams} {env : Environment} {offset : Nat} {source : Source} {target : SysProg}
    (services : ∀ env offset op, SystemGuardValidation.serviceCheck env op.reads op = true →
      ∀ state, targetLeaf env offset op state = .ok [state])
    (derivation : Refines sourceLeaf sourceCalls targetLeaf targetCalls seam timing
      env offset source target) :
    run sourceLeaf sourceCalls seam env source =
      SystemInstrument.run targetLeaf targetCalls env offset target := by
  induction derivation with
  | skip => rfl
  | statement instruction target proved => exact proved
  | seq first second ihFirst ihSecond =>
    funext state
    simp only [run, SystemInstrument.run, ihFirst, ihSecond]
  | @guard env offset selectors target sourceBody plan body ih =>
    funext state
    rw [SystemGuardAssembly.read_execution_of targetLeaf services env offset target
      plan.view plan.assembled targetCalls state]
    have accepted := plan.accepted
    simp only [SystemGuardAssembly.check, Bool.and_eq_true] at accepted
    have groups := SystemSelectors.check_sound env seam selectors plan.view.bands
      accepted.1.1.1.1
    rw [SystemSelectors.checked_guard env seam selectors plan.view.bands _
      accepted.1.1.1.1 groups]
    simp only [run, groups, ih, pureStep]
  | @loop env offset sourceBody targetBody name lo hi period body ih =>
    exact indices_congr _ _ _ ih
  | @guardThen env offset selectors targetBody sourceBody sourceRest targetRest
      before bands valid plan shape body rest ihBody ihRest =>
    rw [prepend_identity targetLeaf targetCalls services env offset before _ valid]
    have accepted := plan.accepted
    simp only [SystemGuardAssembly.check, Bool.and_eq_true] at accepted
    have checked := accepted.1.1.1.1
    rw [shape.2] at checked
    have groups := SystemSelectors.check_sound env seam selectors bands checked
    funext state
    simp only [run, SystemInstrument.run, groups, ihBody, ihRest,
      SystemSelectors.checked_predicate env seam selectors bands _ checked groups, pureStep]
  | call name args target proved => exact proved

#verify_clean indices_congr
#verify_clean prepend_identity
#verify_clean Refines.sound
end FormalRV.Compile.QecSystemControl
