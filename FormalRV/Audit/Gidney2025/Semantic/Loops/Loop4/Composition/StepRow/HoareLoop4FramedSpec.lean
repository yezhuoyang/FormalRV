import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4Family

/-!
# Framed gLoop4Step spec as loop-4 writers

This module spells the framed `gLoop4Step` spec: the parsed row's syntax as the loop-4 writers, pinned by
`rfl`. `spectLow`, `spectHigh` and `bandEnd` are the spectator words around the record band, `withLead`
prefixes a writer, `familyAll` is the full-register coherent family, and `framed_assumes` and `framed_ensures`
pin the row's `assumes` and `ensures` to `inKet` and `outKet`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open ResourceProof (gL4StepReq gL4Req)

open FormalRV.QParamSpec.QParamSpec
open ResourceProof (gL4StepReq)

/-- The full-register spectator word. -/
def spectAll : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "dim"))

/-- The spectator word below the record band. -/
def spectLow : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "cb"))

/-- The record band's end. -/
def bandEnd : SExpr := .add (.var "cb") HoareLoop4Admission.sizeExpr

/-- The spectator word above the record band. -/
def spectHigh : Writer := .ketE (.shr (.var "z") bandEnd) (.range .q bandEnd (.var "dim"))

/-- Prefix a flat writer with a leading writer. This is syntax only. -/
def withLead (lead : Writer) : Writer → Writer
  | .tensor l r => (withLead lead l).tensor r
  | w => lead.tensor w

/-- The amplitude index over the full register. -/
def ampAll : SExpr := .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
  (.add (.var "res") (.mul (.pow (.lit 2) (.add (.var "ell") (.lit 1))) (.var "acc"))))

/-- The full-register coherent family of a writer. -/
def familyAll (w : Writer) : Ket := .sum "z" (.pow (.lit 2) (.var "dim"))
  (.sum "res" (.pow (.lit 2) (.add (.var "ell") (.lit 1)))
    (.sum "acc" (.var "trunc") (.smul (.amp "α" ampAll) (.w w))))

def inKet : Ket := familyAll (withLead spectAll HoareLoop4Window.input)
def outKet : Ket :=
  familyAll (withLead (spectLow.tensor spectHigh) HoareLoop4Family.outputTemplate)

theorem framed_assumes : gL4StepReq.assumes = some { ket := inKet } := rfl
theorem framed_ensures : gL4StepReq.ensures = some { ket := outKet } := rfl

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
