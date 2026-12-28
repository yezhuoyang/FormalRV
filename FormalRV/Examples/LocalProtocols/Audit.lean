import FormalRV.Compile.NativePlan.NativeLocalContracts
import FormalRV.Examples.LocalProtocols.Collision
import FormalRV.Examples.LocalProtocols.LP2
import FormalRV.Examples.EmittedExtraction.Nested

/-!
# D2 local protocol contracts of native artifacts

This module checks D2 local protocol contracts on actual native artifacts: `collision_contract`,
`lp2_contract` and `steane_contract`. Mutations are deliberate negative tests (changed signs and
supports, wrong merged bases, wrong preparation species, basis and width), except the merged-type
collision: `undisambiguated_selection_misses_collision` shows that declarations without the merged
type
(`undisambiguatedDeclarations`) miss it, and `collision_refused` and `ambiguous_merged_type_refused`
refuse it.
-/

namespace FormalRV.Examples.LocalProtocols.Audit
open FormalRV.Compile FormalRV.QParamQEC.Syntax NativeLoweringPlan
noncomputable section

theorem collision_contract : NativeLocalContracts.Contract
    Collision.source Collision.source Collision.target Collision.plans :=
  Collision.data_files_checked.local_contracts

theorem lp2_contract : NativeLocalContracts.Contract
    LP2.source LP2.source LP2.target LP2.plans := LP2.data_files_checked.local_contracts

theorem steane_contract : NativeLocalContracts.Contract EmittedExtraction.Nested.source
    EmittedExtraction.Nested.source EmittedExtraction.Nested.target
    EmittedExtraction.Nested.plans := EmittedExtraction.Nested.data_files_checked.local_contracts

def undisambiguatedDeclarations : File :=
  { Collision.target with mergedDecls := [("merged1", "merged1", 1)] }

theorem undisambiguated_selection_misses_collision :
    (CodeSelection.resolve Collision.source).any (fun code ↦ undisambiguatedDeclarations.codes ==
      [code]) =
      true := by decide +kernel

theorem collision_refused : CodeSelection.check Collision.source undisambiguatedDeclarations =
    false := by
  decide +kernel

theorem ambiguous_merged_type_refused : CodeSelection.check Collision.source
    { Collision.target with mergedDecls := Collision.target.mergedDecls ++
      Collision.target.mergedDecls } = false := by decide +kernel

theorem wrong_merged_base_refused : CodeSelection.check Collision.source
    { Collision.target with mergedDecls := [("merged1_surgery", "unrelated", 1)] } = false := by
  decide +kernel

def changeCode (f : CodeBlock → CodeBlock) : File :=
  { EmittedExtraction.Nested.target with codes := EmittedExtraction.Nested.target.codes.map f }

theorem changed_sign_refused : CodeSelection.check EmittedExtraction.Nested.source
    (changeCode fun code ↦ { code with stabs := code.stabs.map fun row ↦
      { row with negative := !row.negative } }) = false := by decide +kernel

theorem changed_support_refused : CodeSelection.check EmittedExtraction.Nested.source
    (changeCode fun code ↦ { code with stabs := code.stabs.map fun row ↦
      { row with sites := [] } }) = false := by decide +kernel

def alter (f : Stmt → Stmt) : Prog → Prog
  | .stmt s => .stmt (f s)
  | .seq a b => .seq (alter f a) (alter f b)
  | .forRange v lo hi b => .forRange v lo hi (alter f b)
  | .guard selectors b => .guard selectors (alter f b)
  | p => p

def preparation (species : FormalRV.QParamPPM.MagicSpecies) : Plan :=
  ((NativePlanCoverage.nodes Collision.plans[0].2).find? fun p ↦
    match p.step.source with | .prepMagic actual _ => actual == species | _ => false).getD
      Collision.plans[0].2

def change (p : Plan) (f : Stmt → Stmt) : Plan :=
  .node { p.step with target := alter f p.step.target } p.children

def wrongSpecies := change (preparation .cczState) fun s ↦ match s with
  | .magic _ n b => .magic .tState n b | s => s

def wrongWidth := change (preparation .cczState) fun s ↦ match s with
  | .alloc .logical b => .alloc .logical { b with hi := .add b.lo (.lit 1) }
  | .magic species n (some b) => .magic species n (some { b with hi := .add b.lo (.lit 1) })
  | s => s

def wrongBasis := change (preparation .yState) fun s ↦ match s with
  | .prepState _ b => .prepPlus b | s => s

theorem actual_preparations : [.tState, .yState, .cczState].all (fun species ↦
    NativePlanCoverage.check (preparation species) &&
      NativePlanReservations.check (preparation species)) = true := by decide +kernel

theorem wrong_species_refused : NativePlanCoverage.check wrongSpecies = false := by decide +kernel

theorem wrong_basis_refused : NativePlanCoverage.check wrongBasis = false := by decide +kernel

theorem width_shape_alone_insufficient : NativePlanCoverage.check wrongWidth = true := by
  decide +kernel

theorem wrong_width_refused : NativePlanReservations.check wrongWidth = false := by decide +kernel

#verify_clean collision_contract
#verify_clean lp2_contract
#verify_clean steane_contract
#verify_clean undisambiguated_selection_misses_collision
#verify_clean collision_refused
#verify_clean ambiguous_merged_type_refused
#verify_clean wrong_merged_base_refused
#verify_clean changed_sign_refused
#verify_clean changed_support_refused
#verify_clean actual_preparations
#verify_clean wrong_species_refused
#verify_clean wrong_basis_refused
#verify_clean width_shape_alone_insufficient
#verify_clean wrong_width_refused
end
end FormalRV.Examples.LocalProtocols.Audit
