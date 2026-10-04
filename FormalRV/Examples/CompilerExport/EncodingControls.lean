import FormalRV.Compile.Code.FastCodeEncoder

/-! Concrete encoder receipts for the compiler's Steane and two-logical LP2 code declarations. -/

namespace FormalRV.Examples.CompilerExport.EncodingControls

open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.ExactCodeEncoder
open FormalRV.Compile.EncodingIsometry
open FormalRV.Compile.SignedPauliMatrix

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def steaneOrbit : Witness steane where
  orbitCount := 8
  address sl := ⟨(Nat.xor (![0, 120, 102, 30, 85, 45, 51, 75] sl.1)
      (if sl.2.val = 0 then 0 else 7)) % 128, Nat.mod_lt _ (by decide)⟩

def lp2Orbit : Witness lp2 where
  orbitCount := 4
  address sl := ⟨(Nat.xor (![0, 15, 60, 51] sl.1) (![0, 3, 22, 21] sl.2)) % 64,
    Nat.mod_lt _ (by decide)⟩

theorem steane_encoder_checked : steaneOrbit.check = true := by
  apply FormalRV.Compile.FastCodeEncoder.check_sound
  decide +kernel

#verify_clean steane_encoder_checked

theorem lp2_encoder_checked : lp2Orbit.check = true := by
  apply FormalRV.Compile.FastCodeEncoder.check_sound
  decide +kernel

#verify_clean lp2_encoder_checked
def steaneEncoder : Certificate steane := ⟨steaneOrbit, steane_encoder_checked⟩
def lp2Encoder : Certificate lp2 := ⟨lp2Orbit, lp2_encoder_checked⟩

/-- Explicit dimensions keep concrete matrix notation independent of reducibility hints. -/
noncomputable abbrev steaneMatrix : Matrix (Fin (2 ^ 7)) (Fin (2 ^ 1)) ℂ := steaneEncoder.matrix

theorem steane_isometry : steaneEncoder.matrix.conjTranspose * steaneEncoder.matrix = 1 :=
  steaneEncoder.isometry

theorem lp2_isometry : lp2Encoder.matrix.conjTranspose * lp2Encoder.matrix = 1 :=
  lp2Encoder.isometry

/-- The negative physical Y representative implements positive logical Y after encoding. -/
theorem steane_signed_y :
    signedMatrix 7 ⟨.minus, [.Y, .Y, .Y, .I, .I, .I, .I]⟩ * steaneMatrix =
      steaneMatrix * signedMatrix 1 (logicalWord 1 .y 0) :=
  steaneEncoder.logical .y ⟨0, by decide⟩ _ steane_logicalY_signed

theorem steane_y_measurement (outcome : Bool) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    FormalRV.PauliRotation.projHalf
        (signedMatrix 7 ⟨.minus, [.Y, .Y, .Y, .I, .I, .I, .I]⟩) outcome *
        encodeDensity steaneMatrix ρ *
        (FormalRV.PauliRotation.projHalf
          (signedMatrix 7 ⟨.minus, [.Y, .Y, .Y, .I, .I, .I, .I]⟩) outcome).conjTranspose =
      encodeDensity steaneMatrix
        (FormalRV.PauliRotation.projHalf (signedMatrix 1 (logicalWord 1 .y 0)) outcome * ρ *
          (FormalRV.PauliRotation.projHalf (signedMatrix 1 (logicalWord 1 .y 0)) outcome).conjTranspose) :=
  measurement_transport _ _ _ steane_signed_y outcome ρ

def aliasedOrbit : Witness steane := { steaneOrbit with address := fun _ ↦ 0 }
theorem aliased_encoder_refused : aliasedOrbit.check = false := by decide +kernel

def reversedLogicalOrbit : Witness steane :=
  { steaneOrbit with address := fun sl ↦ steaneOrbit.address (sl.1, ⟨1 - sl.2.val, by
      have hi : sl.2.val < 2 := sl.2.isLt
      change 1 - sl.2.val < 2
      omega⟩) }
theorem reversed_logical_encoder_refused : reversedLogicalOrbit.check = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hv := (Certificate.valid ⟨reversedLogicalOrbit, h⟩).2.2.2 ⟨0, by decide⟩ .z
  obtain ⟨p, hp, hm⟩ := hv
  have hp' : p = ⟨.plus, [.Z, .Z, .Z, .I, .I, .I, .I]⟩ := by
    have hx : selectedLogical steane .z 0 =
        some ⟨.plus, [.Z, .Z, .Z, .I, .I, .I, .I]⟩ := by decide
    exact Option.some.inj (hp.symm.trans hx)
  subst p
  rw [← physicalOrbit_correct, ← orbitLogical_correct] at hm
  have he := congrFun (congrFun hm ⟨7, by decide⟩) ⟨0, by decide⟩
  have hne : physicalOrbit (exactSigned 7 ⟨.plus, [.Z, .Z, .Z, .I, .I, .I, .I]⟩)
      reversedLogicalOrbit.address ⟨7, by decide⟩ ⟨0, by decide⟩ ≠
      orbitLogical reversedLogicalOrbit.address (exactSigned 1 (logicalWord 1 .z 0))
        ⟨7, by decide⟩ ⟨0, by decide⟩ := by decide +kernel
  exact hne he

#verify_clean steane_isometry
#verify_clean lp2_isometry
#verify_clean steane_signed_y
#verify_clean steane_y_measurement
#verify_clean aliased_encoder_refused
#verify_clean reversed_logical_encoder_refused

end FormalRV.Examples.CompilerExport.EncodingControls
