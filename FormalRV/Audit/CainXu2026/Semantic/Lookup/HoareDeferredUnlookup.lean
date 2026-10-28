import FormalRV.Audit.CainXu2026.Semantic.Bindings.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductSupport
import FormalRV.QParamSpec.Hoare.Measure.MeasuredOrder
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup

/-!
# Cain–Xu measurement-first unlookup: the read cell

This module defines `readCell`, one read of Cain–Xu's measurement-first unlookup: a Hadamard on the position
wire, then a measurement into its record (`writeCell`), with the physical record retained. The unlookup is
to have the same channel as the maintained interleaved unlookup; that equality is not stated in this module.
`HoareDeferredLowering` builds on it.
-/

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
