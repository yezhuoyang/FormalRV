import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.Semantic.Shared.Readout.Fourier.HoareIQFTFamily
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT

/-!
# Coherent preparation contracts of the GE2021 source

This module is organised around the coherent preparation contracts of the canonical GE2021 source for
`cosetPrepFromZero` and `hadamards`, whose rows keep arbitrary spectator amplitudes. It pins the
coefficient shape both rows share, `amplitudeOver` (`α(z) * (1/sqrt(2^v))`), and evaluates it as
`α(z) * (√2/2)^v` (`amplitudeOver_eval`). The sections for the families, the `requires` columns and
the rows themselves hold no declarations in this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetPrep (cosetCom)
open FormalRV.QParamSpec.BasisCosetReadout (write_bands_commute)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geDefs geGadgets giqft_sum_toVec giqftBg
  iqr_lookupVar_withVar_ne iqr_lookupVar_withVar_self iqr_writeBits_eq_bandOverW)

open FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily (f_to_vec_congr_below)
open Matrix

/-! ## §1 THE BINDINGS -/

/-! ## §2 `cosetPrepFromZero` -/

/-! ### §2a THE SYNTAX, PINNED -/

/-- `α(z) * (1/sqrt(2^v))` — the coefficient shape both rows share. -/
def amplitudeOver (v : String) : SExpr :=
  (SExpr.amp "α" (.var "z")).mul ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var v)).sqrt))

/-! ### §2b THE EIGHT PARAMETER LOOKUPS AND THE EVALUATORS -/

/-- `1/sqrt(2^v)` is `(√2/2)^v`, and the amplitude reads the binder `z`. -/
theorem amplitudeOver_eval (Fu : Nat) (cc : Ctx) (v : String) (m zv : Nat)
    (hm : cc.lookupVar v = ((m : Nat) : ℂ)) (hz : cc.lookupVar "z" = ((zv : Nat) : ℂ)) :
    SExpr.evalF geDefs Fu cc (amplitudeOver v)
      = cc.lookupAmp "α" zv * (Real.sqrt 2 / 2 : ℂ) ^ m := by
  have hpow : SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow (.var v)) = ((2 ^ m : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 m (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm)
  have hre : (((2 ^ m : Nat) : ℂ)).re = (2 : ℝ) ^ m := by
    rw [Complex.natCast_re]; push_cast; ring
  have hsq : SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow (.var v)).sqrt
      = ((Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hpow, hre]
  have hA : SExpr.evalF geDefs Fu cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var v)).sqrt)
      = (Real.sqrt 2 / 2 : ℂ) ^ m := by
    rw [show SExpr.evalF geDefs Fu cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var v)).sqrt)
          = SExpr.evalF geDefs Fu cc (SExpr.lit 1)
            / SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow (.var v)).sqrt from by
        conv_lhs => rw [SExpr.evalF]]
    rw [valN_lit, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow]
    norm_num
  have hamp : SExpr.evalF geDefs Fu cc (SExpr.amp "α" (.var "z"))
      = cc.lookupAmp "α" (toN (SExpr.evalF geDefs Fu cc (.var "z"))) := by
    simp only [SExpr.evalF]
  rw [amplitudeOver, evalF_mul_any, hamp, valN_toN (valN_var _ _ _ _ _ hz), hA]

/-! ### §2c THE SPECTATOR BACKGROUND -/

/-! ### §2d THE TWO FAMILIES -/

/-! ### §2e THE `requires` COLUMN, DECODED AND ENCODED -/

/-! ### §2f THE ROW -/

/-! ## §3 `hadamards` -/

/-! ### §3a THE SYNTAX, PINNED -/

/-! ### §3b THE LOOKUPS, THE BANDS, THE BACKGROUND -/

/-! ### §3c THE TWO FAMILIES -/

/-! ### §3d THE `requires` COLUMN -/

/-! ### §3e THE ROW -/

/-! ## §4 EVERY WIRE BELOW `dim` IS NAMED -/

end FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows

#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCoherentPrepRows.amplitudeOver_eval

