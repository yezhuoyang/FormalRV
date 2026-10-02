import FormalRV.Examples.CompilerExport.ReservationLoopPlanFixture

/-! Mutate actual native emission while preserving the previous structural check. -/
namespace FormalRV.CompilerExportTests.NativePlanReservationControls
open FormalRV.Compile NativeLoweringPlan
open FormalRV.QParamQEC.Syntax
open NativePlanReservations
open ReservationLoopPlanFixture (normalizedSource target plans)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def root : Plan := plans[0].2

noncomputable def loop : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .forRange _ _ _ _ => true | _ => false).getD root

noncomputable def ccz : Plan := ((NativePlanCoverage.nodes root).find? fun p ↦
  match p.step.source with | .prepMagic .cczState _ => true | _ => false).getD root

noncomputable def unplaced : Plan := .node { loop.step with target :=
  match loop.step.target, loop.children with
  | .forRange v lo hi _, [child] => .forRange v lo hi child.step.target
  | p, _ => p } loop.children

-- Recompute both emission and reported totals with a corrupt pitch. This prevents the
-- test from succeeding merely because two copies of the same wrong number disagree.
noncomputable def shrink (coordinate : Nat) : Plan :=
  let s := loop.step
  let pitch := s.loopPitch.getD zero
  let pitch := match coordinate with
    | 0 => { pitch with syndrome := .lit 0 }
    | 1 => { pitch with physical := .lit 0 }
    | 2 => { pitch with logical := .lit 0 }
    | _ => { pitch with records := .lit 0 }
  match s.target, loop.children with
  | .forRange v lo hi _, [child] =>
    let finish := { s.after with resources := advance s.before.resources pitch (.sub hi lo) }
    let body := .forRange v lo hi (ProgramRelocation.program
        (offsets (advance s.before.resources pitch (.sub (.var v) lo)))
        s.before.depth child.step.target)
    .node { s with loopPitch := some pitch, after := finish, target := body } loop.children
  | _, _ => loop

noncomputable def shortCCZ : Plan :=
  let s := ccz.step
  let band : Band := ⟨s.before.resources.logical,
    ArtifactSurface.foldIndex (.add s.before.resources.logical (.lit 1))⟩
  .node { s with
    target := .seq (.stmt (.alloc .logical band)) (.stmt (.magic .cczState (.lit 1) (some band)))
    after := { s.after with resources := { s.before.resources with logical := band.hi } } } []

noncomputable def mutations : List Plan := [unplaced, shortCCZ] ++ (List.range 4).map shrink

theorem actual_reservations : checkFile normalizedSource target plans = true := by decide +kernel

theorem structure_misses_allocation_errors :
    ∀ p ∈ mutations, NativePlanCoverage.check p = true := by decide +kernel

theorem allocation_errors_refused : ∀ p ∈ mutations, check p = false := by decide +kernel

#verify_clean actual_reservations
#verify_clean structure_misses_allocation_errors
#verify_clean allocation_errors_refused
end FormalRV.CompilerExportTests.NativePlanReservationControls
