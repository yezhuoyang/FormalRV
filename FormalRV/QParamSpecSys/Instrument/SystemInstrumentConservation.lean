import FormalRV.QParamSpecSys.Instrument.SystemInstrument

/-! Non-vacuous branch conservation for the actual SysProg control structure. Every admitted
local step must produce an explicit successful branch list, preserve its invariant and conserve
the supplied additive weight. In particular, error equality cannot satisfy this contract.
The weight can be quantum trace; positivity can be included in the invariant. -/

namespace FormalRV.QParamSpecSys.SystemInstrumentConservation

open FormalRV.QParamPPM.Instrument FormalRV.System.SysProg SystemInstrument

variable {α M : Type*} [AddCommMonoid M]

def Conserves (inv : State α → Prop) (weight : State α → M) (step : Step α) : Prop :=
  ∀ state, inv state → ∃ outputs, step state = .ok outputs ∧
    (∀ next ∈ outputs, inv next) ∧ (outputs.map weight).sum = weight state

theorem pure_conserves (inv : State α → Prop) (weight : State α → M) :
    Conserves inv weight pureStep := by
  intro state valid
  exact ⟨[state], rfl, by simpa using valid, by simp⟩

theorem collect_conserves (inv : State α → Prop) (weight : State α → M) (step : Step α)
    (localProof : Conserves inv weight step) (states : List (State α))
    (valid : ∀ state ∈ states, inv state) :
    ∃ outputs, collect step states = .ok outputs ∧
      (∀ next ∈ outputs, inv next) ∧ (outputs.map weight).sum = (states.map weight).sum := by
  induction states with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons state states ih =>
    obtain ⟨head, first, headValid, headWeight⟩ := localProof state (valid state (by simp))
    obtain ⟨tail, rest, tailValid, tailWeight⟩ := ih (fun s h ↦ valid s (by simp [h]))
    refine ⟨head ++ tail, ?_, ?_, ?_⟩
    · simp only [collect, first, rest]
    · intro next member
      rcases List.mem_append.mp member with h | h
      · exact headValid next h
      · exact tailValid next h
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        headWeight, tailWeight]

theorem follow_conserves (inv : State α → Prop) (weight : State α → M) (left right : Step α)
    (first : Conserves inv weight left) (second : Conserves inv weight right) :
    Conserves inv weight (fun state ↦ follow (left state) right) := by
  intro state valid
  obtain ⟨middle, started, admissible, firstWeight⟩ := first state valid
  obtain ⟨outputs, finished, finalValid, secondWeight⟩ :=
    collect_conserves inv weight right second middle admissible
  exact ⟨outputs, by simpa only [follow, started] using finished,
    finalValid, secondWeight.trans firstWeight⟩

theorem indices_conserve (inv : State α → Prop) (weight : State α → M) (body : Nat → Step α)
    (localProof : ∀ i, Conserves inv weight (body i)) (indices : List Nat) :
    Conserves inv weight (runIndices body indices) := by
  induction indices with
  | nil => exact pure_conserves inv weight
  | cons i indices ih => exact follow_conserves inv weight _ _ (localProof i) ih

/-- One shared rule covers sequencing, runtime guards, arbitrary loop lengths and opaque calls. -/
theorem run_conserves (inv : State α → Prop) (weight : State α → M)
    (leaf : Leaf α) (calls : Calls α)
    (leaves : ∀ env offset op, Conserves inv weight (leaf env offset op))
    (callees : ∀ name args offset, Conserves inv weight (calls name args offset))
    (env : Environment) (offset : Nat) (program : SysProg) :
    Conserves inv weight (run leaf calls env offset program) := by
  induction program generalizing env offset with
  | skip => exact pure_conserves inv weight
  | op op => exact leaves env offset op
  | seq first second ihFirst ihSecond =>
    exact follow_conserves inv weight _ _ (ihFirst env offset) (ihSecond env offset)
  | guard bands body ih =>
    intro state valid
    simp only [run]
    split
    · exact ih env offset state valid
    · exact pure_conserves inv weight state valid
  | forRange name lo hi period body ih =>
    exact indices_conserve inv weight _
      (fun j ↦ ih (bind env name (lo.eval env + j)) (offset + j * period.toNs env)) _
  | call name args startAt => exact callees name _ _

/-- A failed leaf cannot be admitted merely because its failure matches another execution. -/
theorem error_not_conservative (inv : State α → Prop) (weight : State α → M)
    (reason : Error) (state : State α) (valid : inv state) :
    ¬ Conserves inv weight (fun _ ↦ .error reason) := by
  intro accepted
  obtain ⟨outputs, impossible, _⟩ := accepted state valid
  cases impossible

/-- Obligations for actual occurrences only. In particular, a caller need not prove contracts
for every possible gadget name, argument list, loop index or unsupported primitive. Guards
conservatively require their whole body; this is a sufficient compositional admission rule. -/
def Requirements (inv : State α → Prop) (weight : State α → M)
    (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat) : SysProg → Prop
  | .skip => True
  | .op op => Conserves inv weight (leaf env offset op)
  | .seq first second =>
      Requirements inv weight leaf calls env offset first ∧
      Requirements inv weight leaf calls env offset second
  | .guard _ body => Requirements inv weight leaf calls env offset body
  | .forRange name lo hi period body =>
      ∀ j ∈ List.range (hi.eval env - lo.eval env),
        Requirements inv weight leaf calls (bind env name (lo.eval env + j))
          (offset + j * period.toNs env) body
  | .call name args startAt =>
      Conserves inv weight (calls name (args.map (fun arg ↦ arg.eval env))
        (offset + startAt.toNs env))

theorem indices_conserve_on (inv : State α → Prop) (weight : State α → M)
    (body : Nat → Step α) (indices : List Nat)
    (localProof : ∀ i ∈ indices, Conserves inv weight (body i)) :
    Conserves inv weight (runIndices body indices) := by
  induction indices with
  | nil => exact pure_conserves inv weight
  | cons i indices ih =>
    exact follow_conserves inv weight _ _ (localProof i (by simp))
      (ih (fun j member ↦ localProof j (by simp [member])))

/-- Compositional admission consumes local contracts without expanding callee internals. -/
theorem run_conserves_scoped (inv : State α → Prop) (weight : State α → M)
    (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat) (program : SysProg)
    (contracts : Requirements inv weight leaf calls env offset program) :
    Conserves inv weight (run leaf calls env offset program) := by
  induction program generalizing env offset with
  | skip => exact pure_conserves inv weight
  | op op => exact contracts
  | seq first second ihFirst ihSecond =>
    exact follow_conserves inv weight _ _
      (ihFirst env offset contracts.1) (ihSecond env offset contracts.2)
  | guard bands body ih =>
    intro state valid
    simp only [run]
    split
    · exact ih env offset contracts state valid
    · exact pure_conserves inv weight state valid
  | forRange name lo hi period body ih =>
    exact indices_conserve_on inv weight _ _
      (fun j member ↦ ih _ _ (contracts j member))
  | call name args startAt => exact contracts

/-- An opaque gadget entry is the existing executable call dispatcher, with evaluated actuals.
This gives caller proofs a single body-independent interface, including lookup and fuel errors. -/
def dispatch (leaf : Leaf α) (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (fuel : Nat) : Calls α := fun name args offset ↦
  execute leaf gadgets globals fuel (fun _ ↦ 0) offset
    (.call name (args.map FormalRV.QEC.Parametric.IdxExpr.lit) ⟨.lit 0, .ns⟩)

theorem execute_eq_run_dispatch (leaf : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) :
    execute leaf gadgets globals fuel env offset program =
      run leaf (dispatch leaf gadgets globals fuel) env offset program := by
  cases fuel <;> simp only [execute] <;> congr 1 <;> funext name args start state <;>
    simp [dispatch, execute, run, FormalRV.System.SysProg.Time.toNs,
      nexpr_eval, List.map_map, Function.comp_def]

/-- The actual gadget body may be proved once and exported as an opaque call contract. -/
theorem dispatch_conserves (inv : State α → Prop) (weight : State α → M)
    (leaf : Leaf α) (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (fuel : Nat) (name : String) (args : List Nat) (offset : Nat) (gadget : SysGadget)
    (found : gadgets.find? (fun candidate ↦ candidate.name == name) = some gadget)
    (arity : args.length = gadget.formals.length)
    (child : Conserves inv weight (execute leaf gadgets globals fuel
      (Materialize.envOf (gadget.formals.zip args ++ globals)) offset gadget.body)) :
    Conserves inv weight (dispatch leaf gadgets globals (fuel + 1) name args offset) := by
  simpa [dispatch, execute, run, FormalRV.System.SysProg.Time.toNs,
    nexpr_eval, List.map_map, Function.comp_def, found, arity] using child

theorem execute_conserves_scoped (inv : State α → Prop) (weight : State α → M)
    (leaf : Leaf α) (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg)
    (contracts : Requirements inv weight leaf (dispatch leaf gadgets globals fuel)
      env offset program) :
    Conserves inv weight (execute leaf gadgets globals fuel env offset program) := by
  rw [execute_eq_run_dispatch]
  exact run_conserves_scoped inv weight leaf _ env offset program contracts

#verify_clean pure_conserves
#verify_clean collect_conserves
#verify_clean follow_conserves
#verify_clean indices_conserve
#verify_clean run_conserves
#verify_clean error_not_conservative
#verify_clean indices_conserve_on
#verify_clean run_conserves_scoped
#verify_clean execute_eq_run_dispatch
#verify_clean dispatch_conserves
#verify_clean execute_conserves_scoped

end FormalRV.QParamSpecSys.SystemInstrumentConservation
