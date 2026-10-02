import FormalRV.Examples.Grover.CCXNamedRows
import FormalRV.Examples.Grover.ProgramSites

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.Grover.CCXNamedSyntax

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation

/-! Materialize only the eight extracted local blocks as data. The following kernel
theorem separately proves each snapshot equals the actual parsed scoped artifact.
This prevents every local record lookup from repeatedly reducing the entire program. -/
open Lean Lean.Elab Lean.Elab.Command in
syntax (name := materializeCCX) "materialize_ccx_blocks" : command

open Lean Lean.Elab Lean.Elab.Command in
@[command_elab materializeCCX]
def elabMaterializeCCX : CommandElab := fun _ => do
  for diffusion in [false,true] do
    for which in List.finRange 4 do
      let name := (← getCurrNamespace) ++ Name.mkSimple
        ("snapshot_" ++ (if diffusion then "t" else "f") ++ toString which.val)
      let value := CCXLayout.block diffusion which
      liftTermElabM do
        Lean.addAndCompile (.defnDecl {
          name := name, levelParams := [], type := mkConst ``QParamPPMAST,
          value := toExpr value, hints := .abbrev, safety := .safe })
        Lean.enableRealizationsForConst name

materialize_ccx_blocks

def snapshot (diffusion : Bool) (which : Fin 4) : QParamPPMAST :=
  if diffusion then match which.val with
    | 0 => snapshot_t0 | 1 => snapshot_t1 | 2 => snapshot_t2 | _ => snapshot_t3
  else match which.val with
    | 0 => snapshot_f0 | 1 => snapshot_f1 | 2 => snapshot_f2 | _ => snapshot_f3

theorem snapshot_pin (diffusion : Bool) (which : Fin 4) :
    CCXLayout.block diffusion which = snapshot diffusion which := by
  cases diffusion <;> fin_cases which <;> rfl

#verify_clean snapshot_pin

theorem artifact_pin (diffusion : Bool) (which : Fin 4) :
    CZLayout.pieces (CCXLayout.block diffusion which) =
      instructions (CCXLayout.site diffusion which) (CCXLayout.record diffusion which)
        (CCXLayout.controlA which) (CCXLayout.controlB which) (CCXLayout.target which) := by
  unfold CCXLayout.site CCXLayout.record
  rw [snapshot_pin]
  cases diffusion <;> fin_cases which <;> rfl

theorem record_width (diffusion : Bool) (which : Fin 4) (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth (CCXLayout.block diffusion which)).eval env ae = 63 :=
  ProgramSites.ccx_width diffusion which env ae

#verify_clean FormalRV.Examples.Grover.CCXNamedSyntax.artifact_pin
#verify_clean FormalRV.Examples.Grover.CCXNamedSyntax.record_width

end FormalRV.Examples.Grover.CCXNamedSyntax
