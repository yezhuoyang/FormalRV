import FormalRV.Audit.AliceBob.Semantic.Validation.PointRequires
import FormalRV.Audit.AliceBob.Semantic.Success.SuccessMass
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopNonvacuous

/-!
# The success mass of `alicebob` at the paper's RSA-2048 point

At the point of `PointTables` (`mx = 1152`, `my = 128`, `P = 22658`, `W4 = 4`, `f = 33`,
`maskBits = 28`, `gradBits = 25`) the premises of the success bound of `Success/SuccessMass` hold but
for the paper's Assumption 2:

* `uS`, `aenvS` and the facts `pctx_values`, `pctx_recBase`, `pctx_Tanf`, `pctx_Tbar`, `pctx_Pmod`,
  `pctx_Pm1`, `aenvS_Tbar`, `params_values`: the point's program values and arrays are the ones its
  context `pctx` carries, in the forms the theorems on the row of `alicebob` take them;
* `topFuel_ge`: the top row's fuel covers the fuel `F + 46000` of `PointRequires`;
* `point_requires_at_top_fuel`: the parsed `requires` holds at the point at the top row's fuel;
* `point_margin_13` and `point_margin` (`SuccessMargin uS`): with `N >> 2015 = 4753864465` and
  `accDelta = 140790`, `√(13/100) ≤ 0.3606`, the readout gap `2π·1280/2^25 ≤ 3.1·10⁻⁴`, the masked-state
  distance `√(2·140790/2^28) ≤ 0.03239`, and their sum `0.3933` is below
  `√((1 − 2^28/4753864465)/6) ≈ 0.39655`;
* `point_success_mass`: under the paper's Assumption 2 (`Assumption2 uS`) alone, the program's mass of
  the Ekerå–Håstad good pair at the point is at least `1/8`, the bound of the `outcomes` column of the
  row of `alicebob`; `point_success_mass_13`: it is at least `13/100`.

The hypothesis left is the paper's Assumption 2 on the instance's ideal masked state, which the paper
supports numerically and does not prove (`Gidney2025/Semantic/Composition/Success/TopAssumption2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Semantic.Validation

open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.PointContext (pointCtx_vars lookup_Tanf lookup_Tbar lookup_Pmod
  lookup_Pm1)
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_progMass_ge_eighth ab_progMass_ge_of_margin
  ab_readoutGap)

/-! ## §1  The point's program environments -/

/-- the point's values, read the way the program reads its environment -/
def uS (s : String) : Nat := (GExpr.var s).eval params []

/-- the point's program arrays -/
noncomputable def aenvS : ArrEnv :=
  [ ("Tanf", tanfR), ("Tbar", tbarR), ("Pmod", prR), ("Pm1", fun k => prR k - 1) ]

theorem uS_P : uS "P" = 22658 := rfl

/-- the context's variables are the point's program values -/
theorem pctx_values : ∀ s, pctx.lookupVar s = (uS s : ℂ) := by
  intro s
  show (((pctx.vars).find? (fun p => p.1 == s)).map (·.2)).getD 0 = _
  rw [show pctx.vars = FormalRV.QParamSpec.QParamSpec.Binding.natEnv params from pointCtx_vars,
    find_natEnv]
  rfl

/-- the context's record base is the program's `top` -/
theorem pctx_recBase : pctx.recBase = uS "top" := rfl

/-- the context's `Tanf` is the program array -/
theorem pctx_Tanf : ∀ n, pctx.lookupArr "Tanf" n = (arrAt aenvS "Tanf" n : ℂ) := fun n ↦ by
  rw [show pctx.lookupArr "Tanf" n = _ from lookup_Tanf n]; rfl

/-- the context's `Tbar` is the transposed table -/
theorem pctx_Tbar : ∀ n, pctx.lookupArr "Tbar" n = (tbarR n : ℂ) := lookup_Tbar

/-- the context's `Pmod` is the program array -/
theorem pctx_Pmod : ∀ n, pctx.lookupArr "Pmod" n = (arrAt aenvS "Pmod" n : ℂ) := fun n ↦ by
  rw [show pctx.lookupArr "Pmod" n = _ from lookup_Pmod n]; rfl

/-- the context's `Pm1` is the program array -/
theorem pctx_Pm1 : ∀ n, pctx.lookupArr "Pm1" n = (arrAt aenvS "Pm1" n : ℂ) := fun n ↦ by
  rw [show pctx.lookupArr "Pm1" n = _ from lookup_Pm1 n]; rfl

/-- the program arrays hold the transposed table under `Tbar` -/
theorem aenvS_Tbar : aenvS.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tbarR) := rfl

/-- a program variable evaluates to the point's value -/
theorem params_values : ∀ s, (GExpr.var s).eval params aenvS = uS s := fun _ ↦ rfl

/-! ## §2  The top row's fuel -/

/-- the top row's fuel covers the fuel of `point_satisfies_parsed_requires` -/
theorem topFuel_ge (F : Nat) : F + 46000 ≤ topFuel F uS := by
  unfold topFuel ApproxFramed.aFuel PrimesFramed.pFuel OnePrimeFramed.ovh OnePrimeFramed.o5
  have h0 : uA uS "P" = 22658 := rfl
  have h1 : uA uS "W3a" = 7 := rfl
  have h2 : uA uS "W3b" = 7 := rfl
  have h3 : uA uS "w3" = 3 := rfl
  have h4 : uA uS "ell" = 20 := rfl
  rw [h0, h1, h2, h3, h4]
  norm_num [AnfFold.anfFuel]
  omega

/-- **The parsed top `requires` of `alicebob` holds at the point at the top row's own fuel.** -/
theorem point_requires_at_top_fuel (F : Nat) :
    SProp'.holds gDefs (topFuel F uS) pctx abtrow.requires := by
  obtain ⟨G, hG⟩ : ∃ G, topFuel F uS = G + 46000 :=
    ⟨topFuel F uS - 46000, by have := topFuel_ge F; omega⟩
  rw [hG]
  exact point_satisfies_parsed_requires G

/-! ## §3  The success margin and the success mass at the point -/

set_option exponentiation.threshold 5000 in
/-- the truncated modulus at the point: `N >> 2015` -/
theorem tModN_uS : tModN uS = 4753864465 := by
  unfold tModN
  rw [show uS "modN" = FormalRV.Shor.Witness.RSA2048.N from rfl, show uS "shT" = 2015 from rfl]
  exact PaperPointTables.mtrunc_value

/-- the deviation budget at the point: `devDelta (22658·4) (N >> 2015) 33` -/
theorem accDelta_uS : accDelta uS = 140790 := by
  unfold accDelta
  rw [uS_P, show uS "W4" = 4 from rfl, show uS "trunc" = 4753864465 from rfl,
    show uS "f" = 33 from rfl]
  decide

/-- **The losses at the point, in numbers.** With `maskBits = 28`, `N >> 2015 = 4753864465`,
`accDelta = 140790`, `mx + my = 1280` and `gradBits = 25`: `√(13/100) ≤ 0.3606`, the readout gap
`2π·1280/2^25 ≤ 3.1·10⁻⁴`, the masked-state distance `√(2·140790/2^28) ≤ 0.03239`, and their sum
`0.3933` is below `√((1 − 2^28/4753864465)/6) ≈ 0.39655`. -/
theorem point_margin_13 :
    Real.sqrt (13 / 100) + readoutEta uS +
        Real.sqrt (2 * (accDelta uS : ℝ) / (2 : ℝ) ^ uS "maskBits") ≤
      Real.sqrt ((1 - maskShare uS) * (1 / 6)) := by
  have h1 : Real.sqrt (13 / 100) ≤ 3606 / 10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h2 : readoutEta uS ≤ 31 / 10 ^ 5 := by
    unfold readoutEta
    rw [show uS "mx" = 1152 from rfl, show uS "my" = 128 from rfl,
      show uS "gradBits" = 25 from rfl, div_le_iff₀ (by positivity)]
    have hpi := Real.pi_le_four
    push_cast
    nlinarith
  have h3 : Real.sqrt (2 * (accDelta uS : ℝ) / (2 : ℝ) ^ uS "maskBits") ≤ 3239 / 100000 := by
    rw [accDelta_uS, show uS "maskBits" = 28 from rfl, Real.sqrt_le_iff]
    norm_num
  have h4 : (3606 / 10000 + 31 / 10 ^ 5 + 3239 / 100000 : ℝ) ≤
      Real.sqrt ((1 - maskShare uS) * (1 / 6)) := by
    rw [Real.le_sqrt' (by norm_num)]
    unfold maskShare
    rw [tModN_uS, show uS "maskBits" = 28 from rfl]
    norm_num
  linarith

/-- **The instance's margin holds at the point.** -/
theorem point_margin : SuccessMargin uS := by
  have h := point_margin_13
  have h8 : Real.sqrt (1 / 8) ≤ Real.sqrt (13 / 100) := Real.sqrt_le_sqrt (by norm_num)
  unfold SuccessMargin
  linarith

/-- **The success mass of `alicebob` at the paper's RSA-2048 point.** Under the paper's Assumption 2
(`Assumption2 uS`) alone, the program's mass of the Ekerå–Håstad good pair at the point is at least
`1/8`, the bound of the `outcomes` column of the row of `alicebob`: the `requires` holds at the point
(`point_requires_at_top_fuel`), the readout gap is proved from it, and the instance's margin is
`point_margin`. -/
theorem point_success_mass (hA2 : Assumption2 uS) : (1 / 8 : ℝ) ≤ progMass TR uS :=
  ab_progMass_ge_eighth 0 pctx TR uS pctx_values pctx_recBase pctx_tables
    (point_requires_at_top_fuel 0) hA2 point_margin

/-- **The success mass at the point, in numbers.** Under the paper's Assumption 2 alone, the
program's good-pair mass at the point is at least `13/100`:
`(√((1 − S)/6) − 3.1·10⁻⁴ − 0.03239)² ≥ 0.3606² ≥ 0.13`, with `S = 2^28/4753864465`. -/
theorem point_success_mass_13 (hA2 : Assumption2 uS) : (13 / 100 : ℝ) ≤ progMass TR uS :=
  ab_progMass_ge_of_margin (topFuel 0 uS) pctx TR uS pctx_values pctx_recBase pctx_tables
    (point_requires_at_top_fuel 0) (residue_fuel_le (0 + 1) uS) hA2
    (ab_readoutGap (topFuel 0 uS) pctx uS pctx_values (point_requires_at_top_fuel 0)
      (le_trans (show 1 ≤ 2 * uS "P" + uS "W1" + uS "w1" + 14 by omega)
        (residue_fuel_le (0 + 1) uS))) (13 / 100)
    point_margin_13

#verify_clean pctx_values
#verify_clean topFuel_ge
#verify_clean point_requires_at_top_fuel
#verify_clean accDelta_uS
#verify_clean point_margin_13
#verify_clean point_margin
#verify_clean point_success_mass
#verify_clean point_success_mass_13

end FormalRV.Audit.AliceBob.Semantic.Validation
