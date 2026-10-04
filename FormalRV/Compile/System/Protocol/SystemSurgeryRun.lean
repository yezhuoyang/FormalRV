import FormalRV.Compile.System.Protocol.SystemSurgeryQuantum
import FormalRV.Compile.System.Protocol.SystemSurgeryTensor
import FormalRV.Compile.System.Protocol.SystemSurgeryTransport
import FormalRV.Compile.System.Protocol.SystemSurgeryLift

/-!
Compose the ideal instruments of the actual retained system words in their emitted order.
The surgery carrier is initialized once and retained across rounds. Earlier seam results,
parent syndromes and the split result are internal; the final pair alone supplies the XOR.
This reuses CanonicalSurgery throughout. It remains conditional on the physical instruction
interpretation documented by SystemSurgeryQuantum and on the separate exact-spine/resource proof.
-/

namespace FormalRV.Compile.SystemSurgeryRun

open Matrix FormalRV.PauliRotation FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryQuantum
open FormalRV.Compile.SystemSurgeryTensor FormalRV.Compile.SystemSurgeryTransport
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Framework.PauliSem
open scoped Kronecker

abbrev State (n : Nat) := Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ

noncomputable def toDense (n : Nat) (σ : State n) : Density (n + 1) :=
  Matrix.reindex (surgeryIndex n) (surgeryIndex n) σ

noncomputable def toTensor (n : Nat) (σ : Density (n + 1)) : State n :=
  Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm σ

theorem tensor_dense (n : Nat) (σ : State n) : toTensor n (toDense n σ) = σ := by
  ext i j
  simp [toTensor, toDense, Matrix.reindex_apply]

/-- Reindex both input and output of the existing actual-word instrument. -/
noncomputable def step (n : Nat) (layout : Layout) (check : Check) (σ : State n) (b : Bool) :
    Option (State n) :=
  (checkBranch check n layout true (toDense n σ) b).map (toTensor n)

theorem step_observable (n : Nat) (layout : Layout) (check : Check) (p : PauliString)
    (accepted : check.observable n layout true = some p)
    (real : p.phase = .plus ∨ p.phase = .minus) (σ : State n) (b : Bool) :
    step n layout check σ b =
      some (extractCheck (toTensor n (signedMatrix (n + 1) p)) σ b) := by
  rw [step, checkBranch_eq_extractCheck check n layout true p accepted real]
  apply congrArg some
  have transport := reindex_extractCheck (surgeryIndex n).symm _ (toDense n σ)
    (signedMatrix_hermitian (n + 1) p real) b
  change toTensor n (extractCheck (signedMatrix (n + 1) p) (toDense n σ) b) =
    extractCheck (toTensor n (signedMatrix (n + 1) p)) (toTensor n (toDense n σ)) b at transport
  rw [tensor_dense] at transport
  exact transport

/-- A failed word never becomes a successful branch when internal outcomes are forgotten. -/
noncomputable def sumBool {α : Type*} [Add α] (f : Bool → Option α) : Option α := do
  return (← f true) + (← f false)

theorem sumBool_some {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    sumBool (fun b => some (f b)) = some (∑ b : Bool, f b) := by
  simp [sumBool]

abbrev Pair := Check × Check

noncomputable def pairStep (n : Nat) (layout : Layout) (pair : Pair)
    (σ : State n) (connection bare : Bool) : Option (State n) := do
  let next ← step n layout pair.1 σ connection
  step n layout pair.2 next bare

/-- The premise is an equality of complete branch maps, not just measured observables. -/
def PairAgrees (n : Nat) (layout : Layout) (P : Density n) (pair : Pair) : Prop :=
  ∀ σ c b, pairStep n layout pair σ c b = some (extractMergedChecks P σ c b)

/-- Exact signed source observables determine both complete instruments in a seam pair. -/
theorem pair_agrees_observable (n : Nat) (layout : Layout) (pair : Pair) (p : PauliString)
    (width : p.ops.length = n) (real : p.phase = .plus ∨ p.phase = .minus)
    (hconnection : pair.1.observable n layout true = some (connection p))
    (hbare : pair.2.observable n layout true = some (bare n)) :
    PairAgrees n layout (signedMatrix n p) pair := by
  intro σ c b
  have first := step_observable n layout pair.1 (connection p) hconnection real σ c
  have second := fun σ => step_observable n layout pair.2 (bare n) hbare (Or.inl rfl) σ b
  simp only [toTensor, signedMatrix_connection n p width] at first
  simp only [toTensor, signedMatrix_bare] at second
  simp [pairStep, first, second, extractMergedChecks]

noncomputable def forgetPairs (n : Nat) (layout : Layout) :
    List Pair → State n → Option (State n)
  | [], σ => some σ
  | pair :: pairs, σ => do
      let next ← sumBool fun c => sumBool fun b => pairStep n layout pair σ c b
      forgetPairs n layout pairs next

theorem forgottenRounds_input (n : Nat) (P : Density n) (k : Nat) (σ : State n) :
    forgottenMergedRounds [] P k (forgetMergedRound [] P σ) =
      forgottenMergedRounds [] P (k + 1) σ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [forgottenMergedRounds]; rw [ih]; rfl

theorem forgetPairs_eq (n : Nat) (layout : Layout) (P : Density n) (pairs : List Pair)
    (accepted : ∀ pair ∈ pairs, PairAgrees n layout P pair) (σ : State n) :
    forgetPairs n layout pairs σ =
      some (forgottenMergedRounds [] P pairs.length σ) := by
  induction pairs generalizing σ with
  | nil => rfl
  | cons pair pairs ih =>
      have head := accepted pair List.mem_cons_self
      unfold PairAgrees at head
      simp only [forgetPairs, head, sumBool_some]
      change forgetPairs n layout pairs (forgetMergedRound [] P σ) = _
      rw [ih (fun next member => accepted next (List.mem_cons_of_mem pair member))]
      congr 1
      exact forgottenRounds_input n P pairs.length σ

noncomputable def parentSteps (n : Nat) (layout : Layout) :
    List Check → State n → Option (State n)
  | [], σ => some σ
  | check :: checks, σ => do
      let next ← sumBool fun b => step n layout check σ b
      parentSteps n layout checks next

def ParentAgrees (n : Nat) (layout : Layout) (check : Check) (P : Density n) : Prop :=
  ∀ σ b, step n layout check σ b =
    some (extractCheck (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) σ b)

/-- Lift each actual parent word while keeping the same live surgery carrier. -/
theorem parent_agrees_observable (n : Nat) (layout : Layout) (check : Check)
    (p : PauliString) (width : p.ops.length = n)
    (real : p.phase = .plus ∨ p.phase = .minus)
    (accepted : check.observable n layout false = some p) :
    ParentAgrees n layout check (signedMatrix n p) := by
  intro σ b
  have lifted := SystemSurgeryLift.check_observable_lift check n layout p accepted
  have branch := step_observable n layout check _ lifted real σ b
  simpa only [toTensor, signedMatrix_parent n p width] using branch

theorem parentSteps_eq (n : Nat) (layout : Layout) (checks : List Check)
    (parents : List (Density n))
    (accepted : List.Forall₂ (ParentAgrees n layout) checks parents) (σ : State n) :
    parentSteps n layout checks σ = some (extractParents parents σ) := by
  induction accepted generalizing σ with
  | nil => rfl
  | @cons check P checks parents head tail ih =>
      unfold ParentAgrees at head
      simp only [parentSteps, head, sumBool_some, Fintype.sum_bool]
      rw [add_comm]
      exact ih _

/-- A retained plan is independently tied to every check in the recognized source spine. -/
structure Plan where
  preceding : List Pair
  finalPair : Pair
  parents : List Check
  deriving DecidableEq, Repr

def Plan.mergeChecks (plan : Plan) : List Check :=
  plan.preceding.flatMap (fun pair => [pair.1, pair.2]) ++
    [plan.finalPair.1, plan.finalPair.2]

def Plan.matchesView (plan : Plan) (view : View) : Bool :=
  decide (plan.mergeChecks = view.mergeChecks ∧ plan.parents = view.parentChecks)

private def readPairs : List Check → Option (List Pair)
  | [] => some []
  | connection :: bare :: rest => do return (connection, bare) :: (← readPairs rest)
  | _ => none

def Plan.read (view : View) : Option Plan := do
  let pairs ← readPairs view.mergeChecks
  match pairs.reverse with
  | [] => none
  | finalPair :: rest =>
      let plan := ⟨rest.reverse, finalPair, view.parentChecks⟩
      if plan.matchesView view then some plan else none

theorem Plan.read_sound {view : View} {plan : Plan} (accepted : Plan.read view = some plan) :
    plan.mergeChecks = view.mergeChecks ∧ plan.parents = view.parentChecks := by
  unfold Plan.read at accepted
  obtain ⟨pairs, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · contradiction
  · dsimp only at accepted
    split at accepted
    next agrees =>
      cases Option.some.inj accepted
      unfold Plan.matchesView at agrees
      exact of_decide_eq_true agrees
    · contradiction

/-- The carrier is prepared once. All internal outcomes are summed inside their actual scopes. -/
noncomputable def run (n : Nat) (layout : Layout) (plan : Plan)
    (ρ : Density n) (b : Bool) : Option (Density n) := do
  let prepared := ρ ⊗ₖ plusState
  let preceding ← forgetPairs n layout plan.preceding prepared
  sumBool fun bare => do
    let merged ← pairStep n layout plan.finalPair preceding (xor b bare) bare
    let checked ← parentSteps n layout plan.parents merged
    sumBool fun z => some (splitBranch z checked)

/-- Reusing the canonical theorem requires exact branch alignment for every actual check. -/
theorem run_eq_canonical (n : Nat) (layout : Layout) (plan : Plan)
    (P ρ : Density n) (parents : List (Density n)) (b : Bool)
    (hprior : ∀ pair ∈ plan.preceding, PairAgrees n layout P pair)
    (hfinal : PairAgrees n layout P plan.finalPair)
    (hparents : List.Forall₂ (ParentAgrees n layout) plan.parents parents) :
    run n layout plan ρ b =
      some (runRepeatedThenParents parents plan.preceding.length P ρ b) := by
  unfold PairAgrees at hfinal
  simp [run, forgetPairs_eq n layout P plan.preceding hprior, hfinal,
    parentSteps_eq n layout plan.parents parents hparents, sumBool_some,
    Option.bind_some, runRepeatedThenParents]

#verify_clean tensor_dense
#verify_clean step_observable
#verify_clean pair_agrees_observable
#verify_clean parent_agrees_observable
#verify_clean sumBool_some
#verify_clean forgottenRounds_input
#verify_clean forgetPairs_eq
#verify_clean parentSteps_eq
#verify_clean Plan.read_sound
#verify_clean run_eq_canonical

end FormalRV.Compile.SystemSurgeryRun
