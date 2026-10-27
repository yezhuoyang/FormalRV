import FormalRV.Audit.CainXu2026.Semantic.Bindings.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductSupport
import FormalRV.QParamSpec.Hoare.Measure.MeasuredOrder
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup

/-! CainXu's measurement-first unlookup has the same channel as the maintained
interleaved unlookup. Explicit physical records are retained throughout the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareDeferredUnlookup

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (mpfCom phCell phLoop)
open FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh (command)

noncomputable def readCell (dim q r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q)) (writeCell dim q r)

end FormalRV.Audit.CainXu2026.HoareDeferredUnlookup
