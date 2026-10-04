import FormalRV.QParamSpecPPM.CertifiedPacket
import FormalRV.QParamSpecPPM.CitedContractiveMeasurement
import FormalRV.QParamSpecPPM.CertifiedFrontend

/-! Printed measurements and corrected readout keep unit amplification. The single-Z target
uses the established clean-ancilla rule; no all-input equivalence with a direct measurement
is asserted. Actual scope and allocation results are part of each certificate. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedPrintedMeasurement

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation CitedCallSemantics ScopedCalls ToCirc
open ProductionDraft (Context)

noncomputable def measure (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off q r : GExpr)
    (scope : inlineAt ctx.pgs tf s0.next s0.names (SingleZMeasurement.target q r) =
      some (SingleZMeasurement.target q r, s1.next, s1.names)) :
    CertifiedPacket.Certificate ctx (sf + 1) tf s0 r0 off (.measure q r)
      (SingleZMeasurement.target q r) where
  packet := CitedContractiveMeasurement.draft ctx sf tf s0 s1 r0 off q r scope
  out := SingleZMeasurement.target q r
  circ := measPCirc ctx.ab off ctx.mb ctx.ma [⟨q, .z, .q⟩] ⟨r, .c⟩
  width := .lit 0
  scope_eq := scope
  allocated := rfl
  width_eq := rfl

noncomputable def readout (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off q r : GExpr)
    (scope : inlineAt ctx.pgs tf s0.next s0.names
      (ContractiveMeasurementPacket.readoutTarget q r) =
      some (ContractiveMeasurementPacket.readoutTarget q r, s1.next, s1.names)) :
    CertifiedPacket.Certificate ctx (sf + 3) tf s0 r0 off (Circ.mzInto q r)
      (ContractiveMeasurementPacket.readoutTarget q r) where
  packet := CitedContractiveMeasurement.readout ctx sf tf s0 s1 r0 off q r scope
  out := ContractiveMeasurementPacket.readoutTarget q r
  circ := .seq (measPCirc ctx.ab off ctx.mb ctx.ma [⟨q, .z, .q⟩] ⟨r, .c⟩)
    (.cif r (frameCirc ctx.ab off [⟨q, .x, .q⟩]))
  width := .add (.lit 0) (.lit 0)
  scope_eq := scope
  allocated := rfl
  width_eq := rfl

noncomputable def leaf (ctx : Context) : CertifiedFrontend.Local ctx
  | sf + 1, tf, s0, r0, off, .measure q r, target =>
    if ht : target = SingleZMeasurement.target q r then
      match hs : inlineAt ctx.pgs tf s0.next s0.names target with
      | none => none
      | some (out, next, names) =>
        if ho : out = SingleZMeasurement.target q r then
          some (ht ▸ measure ctx sf tf s0 ⟨next, names⟩ r0 off q r
            (by simpa only [ht, ho] using hs))
        else none
    else none
  | sf + 3, tf, s0, r0, off, .seq (.measure q r) correction, target =>
    if hc : correction = .cif r (.X q) then
      if ht : target = ContractiveMeasurementPacket.readoutTarget q r then
        match hs : inlineAt ctx.pgs tf s0.next s0.names target with
        | none => none
        | some (out, next, names) =>
          if ho : out = ContractiveMeasurementPacket.readoutTarget q r then
            some (hc ▸ ht ▸ readout ctx sf tf s0 ⟨next, names⟩ r0 off q r
              (by simpa only [ht, ho] using hs))
          else none
      else none
    else none
  | _, _, _, _, _, _, _ => none

#verify_clean measure
#verify_clean readout
#verify_clean leaf

end FormalRV.QParamSpecPPM.CertifiedPrintedMeasurement
