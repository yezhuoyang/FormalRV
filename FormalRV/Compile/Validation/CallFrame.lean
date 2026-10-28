import FormalRV.Compile.Validation.TranslationValidation

/-!
# Call frames for the QEC calling convention

The executable QEC calling convention gives each gadget local physical, logical-ancilla, syndrome, and
outcome bands. This module defines the `CallFrame` that embeds these four independent namespaces in its
caller, with `offsetBand` (`offsetBand_at`, `offsetBand_compose_at`) and the frame actions
`CallFrame.classical`, `CallFrame.factor`, `CallFrame.target`, `CallFrame.address` and
`CallFrame.protocol`. Data factors already contain the explicit `rv_database` argument and are not
shifted again (`CallFrame.data_factor_unchanged`), and records do not depend on the syndrome base
(`CallFrame.record_independent_of_syndrome`). Family identifiers are names, never scalar arguments
evaluated with a zero default.
-/

namespace FormalRV.Compile.ValidationTraversal

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.TranslationValidation

structure CallFrame where
  physical : Nat := 0
  logical : Nat := 0
  syndrome : Nat := 0
  record : Nat := 0
  deriving DecidableEq, Repr

def offsetBand (base : Nat) (band : Band) : Band :=
  ⟨.add (.lit base) band.lo, .add (.lit base) band.hi⟩

theorem offsetBand_at (base : Nat) (band : Band) (env : Environment) :
    (offsetBand base band).at env = (base + (band.at env).1, base + (band.at env).2) := rfl

theorem offsetBand_compose_at (outer inner : Nat) (band : Band) (env : Environment) :
    (offsetBand outer (offsetBand inner band)).at env =
      (offsetBand (outer + inner) band).at env := by
  simp only [offsetBand_at, Nat.add_assoc]

def CallFrame.classical (frame : CallFrame) : CReg → Nat
  | .cSyn => frame.syndrome
  | .cRec => frame.record

def CallFrame.factor (frame : CallFrame) (logicalFamily : String) (factor : LFactor) : LFactor :=
  if factor.lfam == logicalFamily then
    { factor with patch := .add (.lit frame.logical) factor.patch }
  else factor

def CallFrame.target (frame : CallFrame) (logicalFamily : String) (target : LTarget) : LTarget :=
  target.map (frame.factor logicalFamily)

def CallFrame.address (frame : CallFrame) (logicalFamily : String) (address : SAddr) : SAddr :=
  if address.fam == logicalFamily then
    { address with blk := .add (.lit frame.logical) address.blk }
  else address

def CallFrame.protocol (frame : CallFrame) (logicalFamily : String) (p : Protocol) : Protocol :=
  { p with
    allocatedData := offsetBand frame.physical p.allocatedData
    preparedData := offsetBand frame.physical p.preparedData
    allocatedChecks := offsetBand frame.physical p.allocatedChecks
    target := frame.target logicalFamily p.target
    merged := { p.merged with
      manc := offsetBand frame.physical p.merged.manc
      mcheckAnc := offsetBand frame.physical p.merged.mcheckAnc
      mout := offsetBand frame.record p.merged.mout }
    extraction := { p.extraction with
      eblk := frame.address logicalFamily p.extraction.eblk
      edst := offsetBand frame.syndrome p.extraction.edst
      eanc := p.extraction.eanc.map (offsetBand frame.physical)
      eparents := p.extraction.eparents.map (frame.target logicalFamily) }
    parentDecodeBand := offsetBand (frame.classical p.parentDecodeReg) p.parentDecodeBand
    outcomeDecodeBand := offsetBand (frame.classical p.outcomeDecodeReg) p.outcomeDecodeBand
    split := { p.split with yields := frame.target logicalFamily p.split.yields } }

theorem CallFrame.record_independent_of_syndrome (frame : CallFrame) (newSyndrome : Nat) :
    ({ frame with syndrome := newSyndrome }).classical .cRec = frame.record := rfl

theorem CallFrame.data_factor_unchanged (frame : CallFrame) (family : String) (f : LFactor)
    (h : f.lfam ≠ family) : frame.factor family f = f := by
  simp [CallFrame.factor, h]

#verify_clean offsetBand_at
#verify_clean offsetBand_compose_at
#verify_clean CallFrame.record_independent_of_syndrome
#verify_clean CallFrame.data_factor_unchanged

end FormalRV.Compile.ValidationTraversal
