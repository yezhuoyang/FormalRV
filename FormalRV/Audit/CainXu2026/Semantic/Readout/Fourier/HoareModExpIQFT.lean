import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTAdmission
import FormalRV.Audit.CainXu2026.Semantic.Composition.FrameInEnsures
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTIsometry
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame

/-!
# Cain–Xu modexp postcondition into the IQFT row

This module feeds the modexp postcondition of the Cain–Xu program into the coherent IQFT row. `modCtx` is
the context of the renamed formals at program statement 5, including the physical record base, `modValues`
its numeric values, and `modCtx_values` relates the two. Old measurement records are retained in the real
run and forgotten only in the assertion's comparison.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 250000

namespace FormalRV.Audit.CainXu2026.HoareModExpIQFT

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (collectAmplitude)
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily
open HoareLayout HoareProof HoareIQFTContract SemanticProof

/-- Actual renamed formals at program statement 5, including the physical record base. -/
def modCtx (c : Ctx) (v : String → Nat) : Ctx :=
  let c₁ := (c.withVar "lg" (v "lgPiece" : ℂ)).withVar "anzBase" (v "ancZone" : ℂ)
  let c₂ := (c₁.withVar "eBase" (v "expWire" : ℂ)).withVar "ctrlIdx" (v "ctrlWire" : ℂ)
  c₂.withVar "cb" ((v "ctrlWire" + 1 : Nat) : ℂ)

def modValues (v : String → Nat) (name : String) : Nat :=
  if "cb" = name then v "ctrlWire" + 1 else
  if "ctrlIdx" = name then v "ctrlWire" else
  if "eBase" = name then v "expWire" else
  if "anzBase" = name then v "ancZone" else
  if "lg" = name then v "lgPiece" else v name

theorem modCtx_values (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    ∀ name, (modCtx c v).lookupVar name = (modValues v name : ℂ) := by
  intro name
  simp only [modCtx, modValues, CtxCongr.lookupVar_withVar]
  split_ifs <;> simp_all only [hv]

#verify_clean modCtx_values

end FormalRV.Audit.CainXu2026.HoareModExpIQFT
