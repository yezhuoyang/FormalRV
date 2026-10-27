import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.QParamSpec.Hoare.Readout.Outcomes
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.QParamSpec.Hoare.Readout.Readout
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport

/-! Actual program stages and their density-semantic composition. Each stage below is
extracted from the checked source binding. The equality pin fixes all eight statements,
including the record-base resolution performed by the parser. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.CainXu2026.HoareProgram

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Hoare
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.QParamSpec.BasisReadout
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.CallFrame

/-- The eight sequential statements of the checked program. -/
structure Stages where
  cosetFirst : Circ
  cosetSecond : Circ
  hadamards : Circ
  controlInit : Circ
  modExp : Circ
  iqft : Circ
  expMeasure : Circ
  workReadout : Circ

def stages : Stages :=
  match cxProgC with
  | .seq a (.seq b (.seq c (.seq d (.seq e (.seq f (.seq g h)))))) =>
      ⟨a, b, c, d, e, f, g, h⟩
  | _ => ⟨.skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip⟩

end FormalRV.Audit.CainXu2026.HoareProgram
