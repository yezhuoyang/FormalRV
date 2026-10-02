import FormalRV.Examples.ResourceComposition.Table
import FormalRV.Compile.PrimitiveSyntaxComparison
import FormalRV.Compile.NativeResourceAudit
import FormalRV.QParamQEC.TableMax

/-! The actual table-dependent rotation loop is admitted for arbitrary synthesis tables.
Workspace uses a finite maximum; magic demand is the sum of the decoded requests, not the
static syntax census. No monotonicity, bounded-table hypothesis or sampled environment is used. -/
namespace FormalRV.Examples.ResourceComposition.TableFile
open FormalRV.Compile TranslationValidation FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedTargetExecution (Action atoms)
open ReservationTraversal (Bases Ordered Window Derivation)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable def spec : PpmRotSpec := (match Table.target.body with
  | .forRange _ _ _ (.stmt (.ppmRot s)) => some s | _ => none).get (by decide +kernel)

def count (env : Environment) : Nat := env.eval (.var "n")
def pitch (env : Environment) (name : String) : Nat :=
  env.eval (.tableMax name (.add (.sub (.var "n") (.lit 1)) (.lit 1)))
def demand (env : Environment) (name : String) (i : Nat) : Nat := env.eval (.arr name (.lit i))
def iteration (env : Environment) (i : Nat) : Environment := EnvironmentTransport.bind env "i" i
def cursor (env : Environment) (i : Nat) : Bases :=
  ⟨i * pitch env "synthAnc", i * pitch env "synthBits", 0, 0⟩

noncomputable def bodyTree (env : Environment) (i : Nat) : Action :=
  .seq (.atom ((PrimitiveSyntaxComparison.Data.rotation spec).action
    { environment := iteration env i })) .skip
noncomputable def tree (env : Environment) : Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (count env)).map (bodyTree env))) .skip

theorem demand_bound (env : Environment) (name : String) (i : Nat) (inside : i < count env) :
    demand env name i ≤ pitch env name := by
  apply FormalRV.QParamQEC.TableMax.entry_le
  change i < count env - 1 + 1
  omega

theorem file_spine : Table.target.body.spine =
    [.forRange "i" (.lit 0) (.var "n") (.stmt (.ppmRot spec))] := by decide +kernel

theorem decoded (env : Environment) (fuel : Nat) :
    GuardedTargetExecution.expand Table.target.gadgets 3 fuel { environment := env }
      Table.target.body.spine = .ok (tree env) := by
  rw [file_spine]
  apply TargetComposition.Derivation.expands
  refine TargetComposition.Derivation.range (bodyTree env) ?_ .nil
  intro i _
  simpa only [iteration, EnvironmentTransport.bind, Environment.eval, nexpr_eval,
    Nat.zero_add, bodyTree] using
      TargetComposition.Derivation.primitive (gadgets := Table.target.gadgets)
        (fuel := fuel) (.rotation spec)
        ((PrimitiveSyntaxComparison.Data.rotation spec).decoded
          { environment := iteration env i }) (TargetComposition.Derivation.nil (budget := 0))

theorem body_resources (env : Environment) (i : Nat) (inside : i < count env) :
    Derivation (cursor env i) (bodyTree env i) (cursor env (i + 1)) := by
  have ancillary := demand_bound env "synthAnc" i inside
  have records := demand_bound env "synthBits" i inside
  refine .seq (.atom ⟨?_, ?_, ?_, ?_, ?_⟩) (.skip _)
  all_goals
    simp [Ordered, Window, cursor, pitch, demand, count,
      DynamicFileScope.collect, PrimitiveSyntaxComparison.Data.action, spec, Table.target,
      ValidationTraversal.offsetBand, Band.at, iteration, EnvironmentTransport.bind,
      Environment.eval, nexpr_eval, List.lookup, disjoint, Nat.add_mul] at * <;> omega

theorem file_resources (env : Environment) :
    Derivation {} (tree env) (cursor env (count env)) := by
  have result := ReservationTraversal.sequence (cursor env) (bodyTree env) (count env)
    (body_resources env)
  simpa only [cursor, Nat.zero_mul] using Derivation.seq result (.skip _)

def parameters (n : Nat) (tables : IdxExpr.IdxArrEnv) : Environment :=
  { vars := [("n", n)], arrays := tables }

def code : CodeBlock := Table.target.codes[0]'(by decide +kernel)

theorem header_checked (n : Nat) (tables : IdxExpr.IdxArrEnv) :
    ValidationTraversal.validateHeader Table.source Table.target (parameters n tables) =
      .ok ⟨code, Table.source.progBody.get (by decide +kernel), 1, 0⟩ := by
  have namespaceChecked : ValidationTraversal.sourceNamespaceValid Table.source = true := by
    decide +kernel
  have selectionChecked : ValidationTraversal.codeSelectionMatches "surface" 3 code = true := by
    decide +kernel
  simp only [ValidationTraversal.validateHeader, namespaceChecked]
  simp [parameters, Table.source, Table.target, code, Environment.eval, selectionChecked,
    nexpr_eval, List.lookup,
    Except.bind, Bind.bind, Except.pure, Pure.pure] at *
  rfl

theorem capacity (env : Environment) :
    Ordered (cursor env (count env))
      ⟨env.eval (Table.target.progAnc.get (by decide +kernel)),
        env.eval (Table.target.progC.get (by decide +kernel)),
        env.eval (Table.target.progC.get (by decide +kernel)), 0⟩ := by
  simp [Ordered, cursor, count, pitch, Table.target, Environment.eval, nexpr_eval]

/-- All finite loop lengths and all synthesis tables satisfy the emitted allocation bound. -/
theorem accepted (n : Nat) (tables : IdxExpr.IdxArrEnv) (fuel : Nat) :
    (NativeResourceAudit.certify Table.source Table.target (parameters n tables) 3 fuel).isOk =
      true :=
  NativeResourceAudit.complete (header_checked n tables) rfl rfl (decoded _ _) (file_resources _)
    (capacity _)

noncomputable def certificate (n : Nat) (tables : IdxExpr.IdxArrEnv) (fuel : Nat) :
    NativeResourceAudit.ArtifactCertificate Table.actualSource Table.actualTarget
      Table.source Table.target Table.plans (parameters n tables) 3 fuel :=
  ⟨Table.data_files_checked, NativeResourceAudit.ofAccepted (accepted n tables fuel)⟩

def tStates (a : TargetExecution.Action) : Nat := match a with
  | .rotation request => request.magic
  | .preparation .tState _ _ => 1
  | _ => 0

theorem atoms_sequence (bodies : List Action) :
    atoms (GuardedTargetExecution.sequence bodies) = bodies.flatMap atoms := by
  induction bodies with
  | nil => rfl
  | cons head tail ih => simp [GuardedTargetExecution.sequence, atoms, ih]

/-- The actual decoded requests preserve the complete symbolic T-state demand. -/
theorem magic_demand (env : Environment) :
    ((atoms (tree env)).map tStates).sum =
      ((List.range (count env)).map (demand env "tSynth")).sum := by
  simp [tree, atoms, atoms_sequence, bodyTree, List.flatMap_map, List.map_flatMap,
    tStates, PrimitiveSyntaxComparison.Data.action, spec, Table.target,
    iteration, EnvironmentTransport.bind, Environment.eval, nexpr_eval, List.lookup]
  change ((List.range (count env)).flatMap (fun i ↦ [demand env "tSynth" i])).sum = _
  congr 1
  exact List.flatMap_pure_eq_map (demand env "tSynth") _

def spikeTables : IdxExpr.IdxArrEnv :=
  [("synthAnc", fun i ↦ if i = 1 then 9 else 1),
   ("synthBits", fun i ↦ if i = 1 then 7 else 1),
   ("tSynth", fun i ↦ if i = 1 then 19 else 2)]

theorem spike_demand : ((atoms (tree (parameters 3 spikeTables))).map tStates).sum = 23 := by
  decide +kernel

theorem last_entry_is_not_a_bound :
    (NativeResourceAudit.certify Table.source { Table.target with progAnc := some (.lit 3) }
      (parameters 3 spikeTables) 3 0).isOk = false := by decide +kernel

#verify_clean demand_bound
#verify_clean file_spine
#verify_clean decoded
#verify_clean body_resources
#verify_clean file_resources
#verify_clean header_checked
#verify_clean capacity
#verify_clean accepted
#verify_clean certificate
#verify_clean atoms_sequence
#verify_clean magic_demand
#verify_clean spike_demand
#verify_clean last_entry_is_not_a_bound
end FormalRV.Examples.ResourceComposition.TableFile
