import FormalRV.Compile.Injection.Canonical.CanonicalQuarterCorrect
import FormalRV.Examples.CompilerExport.FullInjectionCertificate

/-! The quarter corrections occurring in the actual T/Tdag source exports use the generic
canonical instrument theorem, on arbitrary six-wire inputs and external record stores. -/
namespace FormalRV.CompilerExportTests.QuarterCapsuleControls

open FormalRV.Compile FormalRV.QParamPPM FormalRV.Framework Instrument
open FormalRV.QParamSpecPPM.Junk

def destination (negative : Bool) : Nat := if negative then 2 else 1
def first (negative : Bool) : Nat := if negative then 4 else 2
def second (negative : Bool) : Nat := if negative then 5 else 3
def axis : List PFactorS := [⟨.lit 0, .z, .q⟩]

def capsule (negative : Bool) := quarterRot (.lit (destination negative))
  (first negative) (second negative) ⟨negative, .lit 2, axis⟩

def emitted (negative : Bool) := QParamPPMAST.seqAll <|
  [.prepMagic .tState (.lit 0),
   .measP (axis ++ [⟨.lit 0, .z, .anc⟩]) ⟨.lit 0, .m⟩,
   .measP [⟨.lit 0, .x, .anc⟩] ⟨.lit 1, .m⟩,
   .cond ⟨.lit 1, .m⟩ (.frameP axis),
   .cond ⟨.lit 0, .m⟩ (capsule false)] ++ if negative then [capsule true] else []

theorem actual_source (negative : Bool) :
    (FullInjectionCertificate.source negative).progBody = some (emitted negative) := by
  cases negative <;> decide +kernel

def carrier (negative : Bool) : ObservedPreparationExecution.LogicalCarrier (Fin (2 ^ 6)) .yState :=
  ⟨2 ^ (6 - (3 + destination negative) - 1) * 2 ^ (3 + destination negative),
    CanonicalPreparation.partition 6 (3 + destination negative) 1
      (by cases negative <;> decide)⟩

theorem carrier_found (negative : Bool) :
    CanonicalPreparation.carrier 3 6 .yState (destination negative) = some (carrier negative) := by
  cases negative <;> rfl

theorem quarter_correct (negative : Bool) (state : State (Density (Fin (2 ^ 6)))) :
    eval (CanonicalPreparation.sourceLeaf 3 6) [] 8 {} (capsule negative) state =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        CanonicalQuarterCorrect.output negative (CanonicalSourceExecution.product 6 [(.z, 0)])
          (pad_u 6 (6 - (3 + destination negative) - 1) σx) (first negative) (second negative)
          { state with quantum := (carrier negative).carrier.targetChannel state.quantum }
          a b) := by
  exact CanonicalQuarterCorrect.correct 3 6 {} (.lit (destination negative))
    (first negative) (second negative) (by cases negative <;> decide)
    ⟨negative, .lit 2, axis⟩ [(.z, 0)]
    (by change CanonicalSourceExecution.sourceWords 3 6 {} axis = some [(.z, 0)]; decide +kernel)
    (by simp) (by decide)
    (by cases negative <;>
      simp [destination, Context.index, nexpr_eval])
    (carrier negative) (carrier_found negative) [] 8 state

theorem negative_frame_matters :
    conjBy (GenericQuarterChannel.quarterOp (dim := 1) σz)
        ((1 / 2 : ℂ) • (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ)) ≠
      conjBy σz (conjBy (GenericQuarterChannel.quarterOp (dim := 1) σz)
        ((1 / 2 : ℂ) • (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ))) := by
  intro h
  have hs : GenericQuarterChannel.quarterOp (dim := 1) σz = sMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GenericQuarterChannel.quarterOp, σz, sMatrix] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  rw [hs] at h
  have frame (τ : Matrix (Fin 2) (Fin 2) ℂ) :
      (conjBy (dim := 1) σz τ) 0 1 = -τ 0 1 := by
    simp [conjBy, σz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct]
  have he := congrArg (fun M ↦ M 0 1) h
  beta_reduce at he
  rw [frame] at he
  have hi := congrArg Complex.im he
  norm_num [conjBy, sMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply] at hi

#verify_clean actual_source
#verify_clean carrier_found
#verify_clean quarter_correct
#verify_clean negative_frame_matters

end FormalRV.CompilerExportTests.QuarterCapsuleControls
