import FormalRV.Audit.Gidney2025.Semantic.Compilation.RecoverSuccess
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopNonvacuous
import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointRequires

/-!
# Gidney2025Fixed: single-shot recovery at the `s = 1` point

At the point of `PointTables` (Ekerå–Håstad `s = 1`: `mx − my = 1023`, `ℓ = my = 1005`, `P = 50064`,
`f = 35`, `maskBits = 30`) a run is judged by recovery itself, the event `recPred A r₀` with the
phase cutoff `A = 2^1030` and the separation `r₀ = 2^1006` (as GidneyEkera2021's recovery):

* `point_requires_at_top_fuel`: the parsed `requires` holds at the point at the top row's fuel;
* `rec_margin_of` (at the point: `rec_margin_point`): the margin of `b = 0.887` at any program
  values that agree with the point's on the instance (`instNames`): `√0.887 ≤ 0.94181`, the
  readout gap `2π·3033/2^32 ≤ 5·10⁻⁶`, the masked-state distance `√(2·388853/2^30) ≤ 0.02692`,
  and their sum `0.968735` is below `√((1 − 2^30/19015457861)(1 − ehTail(1005, 1023, 2^1030, 2^1006))) ≈ 0.96968`;
* ★ `point_rec_mass`: under the paper's Assumption 2 for the recoverable event, the program recovers
  with probability at least `0.887`;
* ★★ `point_success_fault`: every realisation of the compiled artifact under independent stochastic
  faults of budget `Λ` recovers with probability at least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`.

The hypotheses left are the paper's Assumption 2 for the event, and the artifact-level facts every
point of the audit leaves to its instantiation (admission, the footprint fits its pool), as
`Gidney2025/Semantic/Validation/PaperPointEndToEnd` leaves them at the paper point.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025Fixed.PointSuccess

open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Audit.Gidney2025Fixed.PointTables (TR prR tanfR tbarR pctx params mtrunc_value)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx_vars pointCtx_tables lookup_Tanf lookup_Tbar
  lookup_Pmod lookup_Pm1)
open FormalRV.Audit.Gidney2025Fixed.PointRequires (point_satisfies_parsed_requires)
open FormalRV.Shor.EkeraHastad.Recover (ehTail)

/-! ## §1  The point's program environments -/

/-- the point's values, read the way the program reads its environment -/
def uS (s : String) : Nat := (GExpr.var s).eval params []

/-- the point's program arrays -/
noncomputable def aenvS : ArrEnv :=
  [ ("Tanf", tanfR), ("Tbar", tbarR), ("Pmod", prR), ("Pm1", fun k => prR k - 1) ]

theorem uS_recTop : uS "recTop" = 4251250732 := rfl
theorem uS_dim : uS "dim" = 36893488151670353965 := rfl
theorem uS_top : uS "top" = 3457 := rfl
theorem uS_P : uS "P" = 50064 := rfl
theorem uS_modN : uS "modN" = FormalRV.Shor.Witness.RSA2048.N := rfl

/-- The layout premises of the point's theorems are jointly satisfiable: the data region is
`[0, recTop)`, and above it a pool of `2^64` ancilla sites and then `2^64` record slots fit below
`dim`. -/
theorem point_layout_satisfiable :
    ∃ D Bmax Rmax ab mb ma : Nat, uS "recTop" ≤ D ∧ D ≤ ab ∧ ab + Bmax ≤ mb ∧ mb + Rmax ≤ ma ∧
      ma < uS "dim" ∧ Bmax = 2 ^ 64 ∧ Rmax = 2 ^ 64 :=
  ⟨uS "recTop", 2 ^ 64, 2 ^ 64, uS "recTop", uS "recTop" + 2 ^ 64, uS "recTop" + 2 ^ 64 + 2 ^ 64,
    le_rfl, le_rfl, le_rfl, le_rfl, by rw [uS_recTop, uS_dim]; norm_num, rfl, rfl⟩

theorem hu_S : ∀ s, pctx.lookupVar s = (uS s : ℂ) := by
  intro s
  show (((pctx.vars).find? (fun p => p.1 == s)).map (·.2)).getD 0 = _
  rw [show pctx.vars = FormalRV.QParamSpec.QParamSpec.Binding.natEnv params from pointCtx_vars,
    find_natEnv]
  rfl

theorem hrb_S : pctx.recBase = uS "top" := rfl

theorem ht_S : ∀ n, pctx.lookupArr "Tanf" n = (arrAt aenvS "Tanf" n : ℂ) := fun n ↦ by
  rw [show pctx.lookupArr "Tanf" n = _ from lookup_Tanf n]; rfl

theorem hb_S : ∀ n, pctx.lookupArr "Tbar" n = (tbarR n : ℂ) := lookup_Tbar

theorem hPmA_S : ∀ n, pctx.lookupArr "Pmod" n = (arrAt aenvS "Pmod" n : ℂ) := fun n ↦ by
  rw [show pctx.lookupArr "Pmod" n = _ from lookup_Pmod n]; rfl

theorem hPm1A_S : ∀ n, pctx.lookupArr "Pm1" n = (arrAt aenvS "Pm1" n : ℂ) := fun n ↦ by
  rw [show pctx.lookupArr "Pm1" n = _ from lookup_Pm1 n]; rfl

theorem hT_S : aenvS.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tbarR) := rfl

theorem hv_S : ∀ s, (GExpr.var s).eval params aenvS = uS s := fun _ ↦ rfl

/-- the program values of the instance that the top row's fuel and the recoverable margin read;
the lane program's point (`LanePointSuccess`) sets them as this point does -/
def instNames : List String :=
  ["P", "W4", "trunc", "f", "mx", "my", "gradBits", "maskBits", "modN", "shT", "W3a", "W3b", "w3",
    "ell"]

/-! ## §2  The top row's fuel -/

/-- the top row's fuel covers the requires' fuel at any program values that agree with the point's
on `instNames` -/
theorem topFuel_ge_of (F : Nat) (u : String → Nat) (h : ∀ s ∈ instNames, u s = uS s) :
    F + 101028 ≤ topFuel F u := by
  unfold topFuel ApproxFramed.aFuel PrimesFramed.pFuel OnePrimeFramed.ovh OnePrimeFramed.o5
  have hA (s : String) (hs : s ∈ instNames) (hc : s ≠ "cb") : uA u s = uS s := by
    rw [← h s hs]; simp [uA, HoareLoop4LawNumeric.bindValues, hc]
  rw [hA "P" (by decide) (by decide), hA "W3a" (by decide) (by decide),
    hA "W3b" (by decide) (by decide), hA "w3" (by decide) (by decide),
    hA "ell" (by decide) (by decide), uS_P, show uS "W3a" = 7 from rfl, show uS "W3b" = 7 from rfl,
    show uS "w3" = 3 from rfl, show uS "ell" = 21 from rfl]
  norm_num [AnfFold.anfFuel]
  omega

theorem topFuel_ge (F : Nat) : F + 101028 ≤ topFuel F uS := topFuel_ge_of F uS (fun _ _ ↦ rfl)

/-- ★ **The parsed top `requires` holds at the point at the top row's own fuel.** -/
theorem point_requires_at_top_fuel (F : Nat) :
    SProp'.holds gDefs (topFuel F uS) pctx trow.requires := by
  obtain ⟨G, hG⟩ : ∃ G, topFuel F uS = G + 101028 :=
    ⟨topFuel F uS - 101028, by have := topFuel_ge F; omega⟩
  have h := point_satisfies_parsed_requires G
  rw [WitnessPoint.gAdmDefs_is_gDefs, ← trow_is_gAdmTopReq] at h
  rw [hG]
  exact h

/-! ## §3  The recoverable margin at the point -/

/-- the truncated modulus at values that agree with the point's on `instNames`: `N >> 2013` -/
theorem tModN_of (u : String → Nat) (h : ∀ s ∈ instNames, u s = uS s) :
    tModN u = 19015457861 := by
  unfold tModN
  rw [h "modN" (by decide), h "shT" (by decide), uS_modN, show uS "shT" = 2013 from rfl]
  exact mtrunc_value

/-- the deviation budget at values that agree with the point's on `instNames`:
`devDelta (50064·5) (N >> 2013) 35` -/
theorem accDelta_of (u : String → Nat) (h : ∀ s ∈ instNames, u s = uS s) :
    accDelta u = 388853 := by
  unfold accDelta
  rw [h "P" (by decide), h "W4" (by decide), h "trunc" (by decide), h "f" (by decide), uS_P,
    show uS "W4" = 5 from rfl, show uS "trunc" = 19015457861 from rfl, show uS "f" = 35 from rfl]
  decide

set_option exponentiation.threshold 5000 in
/-- The recovery's failure bound at `ℓ = 1005`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006`. -/
theorem ehTail_point : ehTail 1005 1023 (2 ^ 1030) (2 ^ 1006) ≤ 3458 / 1000000 := by
  simp only [ehTail]
  norm_num

set_option exponentiation.threshold 5000 in
/-- ★★ **The recoverable margin of `b = 0.887`** at any program values that agree with the point's
on `instNames` (the point's own, and the lane program's at the same instance). -/
theorem rec_margin_of (u : String → Nat) (h : ∀ s ∈ instNames, u s = uS s) :
    RecMargin (2 ^ 1030) (2 ^ 1006) u (887 / 1000) := by
  have hmx : u "mx" = 2028 := h "mx" (by decide)
  have hmy : u "my" = 1005 := h "my" (by decide)
  have hmb : u "maskBits" = 30 := h "maskBits" (by decide)
  have h1 : Real.sqrt (887 / 1000) ≤ 94181 / 100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h2 : readoutEta u ≤ 5 / 10 ^ 6 := by
    unfold readoutEta
    rw [hmx, hmy, show u "gradBits" = 32 from h "gradBits" (by decide), div_le_iff₀ (by positivity)]
    have hpi := Real.pi_lt_d2
    push_cast
    nlinarith
  have h3 : Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤ 2692 / 100000 := by
    rw [accDelta_of u h, hmb, Real.sqrt_le_iff]
    norm_num
  have ht := ehTail_point
  have h4 : (94181 / 100000 + 5 / 10 ^ 6 + 2692 / 100000 : ℝ) ≤
      Real.sqrt ((1 - maskShare u) * (1 - ehTail (u "my") (u "mx" - u "my") (2 ^ 1030)
        (2 ^ 1006))) := by
    rw [hmy, hmx, show (2028 - 1005 : ℕ) = 1023 from rfl, Real.le_sqrt' (by norm_num)]
    unfold maskShare
    rw [tModN_of u h, hmb]
    have hS : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ 30 / ((19015457861 : ℕ) : ℝ) := by norm_num
    calc (94181 / 100000 + 5 / 10 ^ 6 + 2692 / 100000 : ℝ) ^ 2
        ≤ (1 - (2 : ℝ) ^ 30 / ((19015457861 : ℕ) : ℝ)) * (1 - 3458 / 1000000) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hS
  unfold RecMargin
  linarith

/-- ★★ **The recoverable margin of `b = 0.887` at the point.** -/
theorem rec_margin_point : RecMargin (2 ^ 1030) (2 ^ 1006) uS (887 / 1000) :=
  rec_margin_of uS (fun _ _ ↦ rfl)

/-! ## §4  The success of a run at the point -/

/-- ★★★ **The recoverable mass at the point.** Under the paper's Assumption 2 for the recoverable
event, the program recovers the logarithm with probability at least `0.887`. -/
theorem point_rec_mass (hA2 : Assumption2On (recEv (2 ^ 1030) (2 ^ 1006) uS) uS) :
    (887 / 1000 : ℝ) ≤ progMassOn (wordEv (recEv (2 ^ 1030) (2 ^ 1006) uS) uS) TR uS :=
  progMassOn_recEv_ge (topFuel 0 uS) pctx TR uS hu_S hrb_S (pointCtx_tables : TR.At pctx)
    (point_requires_at_top_fuel 0) (2 ^ 1030) (2 ^ 1006) (by decide) (by positivity)
    (by positivity)
    (by rw [show uS "mx" = 2028 from rfl, show uS "my" = 1005 from rfl]
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (by rw [show uS "my" = 1005 from rfl, show uS "mx" = 2028 from rfl]
        exact ehTail_point.trans (by norm_num))
    (residue_fuel_le (0 + 1) uS) hA2 (887 / 1000) rec_margin_point

/-- ★★★★ **A run of `Gidney2025Fixed.qppm` at the point, under independent stochastic faults.**
Every realisation `N` of the artifact with stochastic faults at rates `qs` below one and budget
`Σ q/(1 − q) ≤ Λ` recovers the logarithm with probability at least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`,
from every admitted input, under the paper's Assumption 2 for the recoverable event. -/
theorem point_success_fault
    (hA2 : Assumption2On (recEv (2 ^ 1030) (2 ^ 1006) uS) uS)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenvS
      (admitCallB g25SourceGadgets D aenvS (synthOKB D aenvS) n) (synthOKB D aenvS) params 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) g25Artifact.gadgets f F' aenvS ab mb ma params
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) g25Artifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (887 / 1000 - 2 / 10 ^ 9 * 32) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ)
        (recPred (2 ^ 1030) (2 ^ 1006))).re := by
  have h := rec_success_fault 0 pctx TR uS aenvS params tbarR hu_S hrb_S ht_S hb_S (pointCtx_tables : TR.At pctx)
    hPmA_S hPm1A_S hT_S hv_S (point_requires_at_top_fuel 0) (2 ^ 1030) (2 ^ 1006) (by decide)
    (by positivity) (by positivity)
    (by rw [show uS "mx" = 2028 from rfl, show uS "my" = 1005 from rfl]
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (by rw [show uS "my" = 1005 from rfl, show uS "mx" = 2028 from rfl]
        exact ehTail_point.trans (by norm_num))
    hA2 (.div (.lit 887) (.lit 1000)) (887 / 1000) (by simp only [SExpr.evalF]; norm_num)
    rec_margin_point D Bmax Rmax ab mb ma n hdata hD hA' hR hM hadm f F' sites r hfit hsites hrec
    N qs hN hlt Λ hΛ ρ hvρ ha hcl
  rwa [show uS "gradBits" = 32 from rfl] at h

#verify_clean point_layout_satisfiable
#verify_clean point_requires_at_top_fuel
#verify_clean topFuel_ge_of
#verify_clean accDelta_of
#verify_clean rec_margin_of
#verify_clean ehTail_point
#verify_clean rec_margin_point
#verify_clean point_rec_mass
#verify_clean point_success_fault

end FormalRV.Audit.Gidney2025Fixed.PointSuccess
