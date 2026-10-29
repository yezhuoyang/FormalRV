import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4FramedSpec
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopCells

/-!
# Framed gLoop4 spec as loop-4 parent writers

This module spells the framed `gLoop4` spec (full-register spectator, upper frame kept): the parsed row's
syntax as the loop-4 parent writers, pinned by `rfl`. `loopEnd` is the end of the parent's record region,
`spectHighL` the spectator word above it, `familyL` the parent family, and `loop_framed_assumes` and
`loop_framed_ensures` pin the row's `assumes` and `ensures` to `loopInKet` and `loopOutKet`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open ResourceProof (gL4StepReq gL4Req)

open FormalRV.QParamSpec.QParamSpec
open ResourceProof (gL4Req)

/-- The parent's record region's end. -/
def loopEnd : SExpr := .add (.var "cb") (.mul (.var "W4") HoareLoop4Admission.sizeExpr)

/-- The spectator word above the parent's record region. -/
def spectHighL : Writer := .ketE (.shr (.var "z") loopEnd) (.range .q loopEnd (.var "dim"))

def ampL : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
  (.add (.var "res") (.mul (.pow (.lit 2) (.add (.var "ell") (.lit 1))) (.var "acc0"))))

def familyL (w : Writer) : Ket := .sum "z" (.pow (.lit 2) (.var "dim"))
  (.sum "res" (.pow (.lit 2) (.add (.var "ell") (.lit 1)))
    (.sum "acc0" (.var "trunc") (.smul (.amp "α" ampL) (.w w))))

def loopInKet : Ket := familyL (withLead spectAll HoareLoop4LoopCells.input)
def loopOutKet : Ket :=
  familyL (withLead (spectLow.tensor spectHighL) HoareLoop4LoopCells.output)

theorem loop_framed_assumes : gL4Req.assumes = some { ket := loopInKet } := rfl
theorem loop_framed_ensures : gL4Req.ensures = some { ket := loopOutKet } := rfl

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
