import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointTableLaws
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTopReq

/-!
# Context and table laws of the prime-lane program at the `s = 1` point

This module builds the context `pctxL` of the prime-lane program `Gidney2025FixedLanes` (`K = 16` lanes of
`Lp = 3129` primes) at Gidney2025Fixed's instance (`PointTables`: the residue system `RSA2048ResidueL16`,
`P = 50064`, and the tables `Tanf`/`Tbar`, whose blocks past `P` are the lanes'), and proves the lanes'
three table laws there (`cLF_holds`, `cLT_holds`, `cLZ_holds`).

## Section map

- §1 the lane layout (`paramsL`: `top = 8164`, `K`, `bufBase`, `dlogStride`, `restStride` and their record
  bases) and the context `pctxL`. It differs from Gidney2025Fixed's `pctx` only in the names of
  `layoutNames` (`ag_pctxL`), so every clause that reads none of them holds at `pctxL` exactly when it holds
  at `pctx` (`PrimesFramed.holds_agree`): the table laws of `PointTableLaws` and the instance clauses of
  `PointRequires` carry over unchanged.
- §2 the lanes' table laws, conjuncts 69-71 of the lane program's top `requires` (`Lanes.trowL`): the
  first-trip tables (`cLF_holds`), the tail tables (`cLT_holds`) and the last lane's `0` table
  (`cLZ_holds`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025Fixed.LanePointTables

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding (natEnv)
open FormalRV.QParamSpec.BasisRail (bitN toN_cast valN_mod valN_sub valN_mul valN_pow valN_lit
  valN_shr holds_eq holds_lt holds_le bit_value_gen)
open FormalRV.Audit.Gidney2025.WitnessPoint (leaf gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab anfFoldN_anfTab tbarOf tbarOf_bitN)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel lookupVal_value_at)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta lookup1_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogValues (dAtN dwAtP_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues
  (windowContribution windowContribution_le lookup4_app_value modInv_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_self lv_withVar_ne ev_pow
  natCast_sub_of_le sv sl eIPS eEll1 eF1 ePAt eW3x2 eP16 eT eB1 eB2 holds_allLt holds_and
  val_negmod val_subsubmod val_modsub val_compl g_inv_lookup cL1 cL3c cL3a cL4a cL4t cL4b cT3c
  cL3bK cPle cRd cTb cL3bK2 cL58 leaf57_eq leaf58_eq)
open FormalRV.Audit.Gidney2025.PointContext (GoodAt GoodAt.wv goodAt_pointCtx lookup3aInv_gval
  v3a v3inv f3c f3a f3b1 f3b v3a_lt f3b1_lt f3b_c0 f3b_c1 f3b1_lo f3b1_hi)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PointContext (pointCtx ag_pointCtx)
open FormalRV.Audit.Gidney2025Fixed.PointTables (TR tanfR tbarR fl tab_first tab_tail tab_zero lv_read
  lookup1_K fuelL1 params pctx)

/-! ## §1  The lane layout and its context -/

/-- every variable of the lane point: Gidney2025Fixed's instance (`PointTables.params`) with the
lanes' layout, the execution inputs `Gidney2025FixedLanes.inputs` and the specialization
`lanes.spec.args`. -/
def paramsL : List (String × Nat) :=
  [ ("P", 50064), ("m", 3033), ("mx", 2028), ("my", 1005), ("ell", 21), ("f", 35), ("w1", 6)
  , ("W1", 506), ("w3", 3), ("W3a", 7), ("W3b", 7), ("w4", 5), ("W4", 5), ("D", 33), ("cl", 21)
  , ("modN", FormalRV.Shor.Witness.RSA2048.N), ("baseG", 5)
  , ("baseH", FormalRV.Shor.Witness.RSA2048Residue.baseH)
  , ("ehLogD", FormalRV.Shor.Witness.RSA2048.ehD), ("shT", 2013), ("trunc", 19015457861)
  , ("maskBits", 30), ("gradBits", 32), ("gradBase", 3033), ("expBase", 0), ("dlogBase", 3033)
  , ("accBase", 4713), ("bufBase", 4824), ("resBase", 4836), ("helpBase", 4905)
  , ("addrBase", 4974), ("ppBase", 4980), ("top", 8164), ("K", 16), ("dlogStride", 105)
  , ("restStride", 208), ("offL1", 0), ("offL3c", 32384), ("offL3b", 35648)
  , ("offL3a", 50048), ("offL4", 50112), ("primeStride", 65536), ("cb", 4249297913)
  , ("recBase", 4249403071), ("recTop", 12485130275)
    -- dim = recTop + 2 * 2^64 + 1: room above the record register for the lowered artifact's pool
    -- (2^64 sites, then 2^64 records), as at the paper point.
  , ("dim", 36893488159904233508) ]

/-- THE LANE POINT'S CONTEXT: the lane point's variables, `PointTables`' tables, and the record
base at the lane program's declared width `q: top = 8164`. -/
noncomputable def pctxL : Ctx := pointCtx paramsL tanfR tbarR TR 8164

theorem pctxL_rbase : pctxL.recBase = 8164 := rfl

section vals
@[simp] theorem pvL_P : pctxL.lookupVar "P" = ((50064 : Nat) : ℂ) := rfl
@[simp] theorem pvL_m : pctxL.lookupVar "m" = ((3033 : Nat) : ℂ) := rfl
@[simp] theorem pvL_mx : pctxL.lookupVar "mx" = ((2028 : Nat) : ℂ) := rfl
@[simp] theorem pvL_my : pctxL.lookupVar "my" = ((1005 : Nat) : ℂ) := rfl
@[simp] theorem pvL_ell : pctxL.lookupVar "ell" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem pvL_f : pctxL.lookupVar "f" = ((35 : Nat) : ℂ) := rfl
@[simp] theorem pvL_w1 : pctxL.lookupVar "w1" = ((6 : Nat) : ℂ) := rfl
@[simp] theorem pvL_W1 : pctxL.lookupVar "W1" = ((506 : Nat) : ℂ) := rfl
@[simp] theorem pvL_w3 : pctxL.lookupVar "w3" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem pvL_W3a : pctxL.lookupVar "W3a" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pvL_W3b : pctxL.lookupVar "W3b" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pvL_w4 : pctxL.lookupVar "w4" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pvL_W4 : pctxL.lookupVar "W4" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pvL_D : pctxL.lookupVar "D" = ((33 : Nat) : ℂ) := rfl
@[simp] theorem pvL_cl : pctxL.lookupVar "cl" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem pvL_modN :
    pctxL.lookupVar "modN" = ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ) := rfl
@[simp] theorem pvL_baseG : pctxL.lookupVar "baseG" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pvL_baseH :
    pctxL.lookupVar "baseH" = ((FormalRV.Shor.Witness.RSA2048Residue.baseH : Nat) : ℂ) := rfl
@[simp] theorem pvL_ehLogD :
    pctxL.lookupVar "ehLogD" = ((FormalRV.Shor.Witness.RSA2048.ehD : Nat) : ℂ) := rfl
@[simp] theorem pvL_shT : pctxL.lookupVar "shT" = ((2013 : Nat) : ℂ) := rfl
@[simp] theorem pvL_trunc : pctxL.lookupVar "trunc" = ((19015457861 : Nat) : ℂ) := rfl
@[simp] theorem pvL_maskBits : pctxL.lookupVar "maskBits" = ((30 : Nat) : ℂ) := rfl
@[simp] theorem pvL_gradBits : pctxL.lookupVar "gradBits" = ((32 : Nat) : ℂ) := rfl
@[simp] theorem pvL_gradBase : pctxL.lookupVar "gradBase" = ((3033 : Nat) : ℂ) := rfl
@[simp] theorem pvL_expBase : pctxL.lookupVar "expBase" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pvL_dlogBase : pctxL.lookupVar "dlogBase" = ((3033 : Nat) : ℂ) := rfl
@[simp] theorem pvL_accBase : pctxL.lookupVar "accBase" = ((4713 : Nat) : ℂ) := rfl
@[simp] theorem pvL_resBase : pctxL.lookupVar "resBase" = ((4836 : Nat) : ℂ) := rfl
@[simp] theorem pvL_helpBase : pctxL.lookupVar "helpBase" = ((4905 : Nat) : ℂ) := rfl
@[simp] theorem pvL_addrBase : pctxL.lookupVar "addrBase" = ((4974 : Nat) : ℂ) := rfl
@[simp] theorem pvL_ppBase : pctxL.lookupVar "ppBase" = ((4980 : Nat) : ℂ) := rfl
@[simp] theorem pvL_top : pctxL.lookupVar "top" = ((8164 : Nat) : ℂ) := rfl
@[simp] theorem pvL_K : pctxL.lookupVar "K" = ((16 : Nat) : ℂ) := rfl
@[simp] theorem pvL_bufBase : pctxL.lookupVar "bufBase" = ((4824 : Nat) : ℂ) := rfl
@[simp] theorem pvL_dlogStride : pctxL.lookupVar "dlogStride" = ((105 : Nat) : ℂ) := rfl
@[simp] theorem pvL_restStride : pctxL.lookupVar "restStride" = ((208 : Nat) : ℂ) := rfl
@[simp] theorem pvL_offL1 : pctxL.lookupVar "offL1" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pvL_offL3c : pctxL.lookupVar "offL3c" = ((32384 : Nat) : ℂ) := rfl
@[simp] theorem pvL_offL3b : pctxL.lookupVar "offL3b" = ((35648 : Nat) : ℂ) := rfl
@[simp] theorem pvL_offL3a : pctxL.lookupVar "offL3a" = ((50048 : Nat) : ℂ) := rfl
@[simp] theorem pvL_offL4 : pctxL.lookupVar "offL4" = ((50112 : Nat) : ℂ) := rfl
@[simp] theorem pvL_primeStride : pctxL.lookupVar "primeStride" = ((65536 : Nat) : ℂ) := rfl
@[simp] theorem pvL_cb : pctxL.lookupVar "cb" = ((4249297913 : Nat) : ℂ) := rfl
@[simp] theorem pvL_recBase : pctxL.lookupVar "recBase" = ((4249403071 : Nat) : ℂ) := rfl
@[simp] theorem pvL_recTop : pctxL.lookupVar "recTop" = ((12485130275 : Nat) : ℂ) := rfl
@[simp] theorem pvL_dim : pctxL.lookupVar "dim" = ((36893488159904233508 : Nat) : ℂ) := rfl

end vals

/-- the names whose values the two programs' points set differently: the lanes' layout -/
def layoutNames : List String :=
  ["accBase", "bufBase", "resBase", "helpBase", "addrBase", "ppBase", "top", "K", "dlogStride",
    "restStride", "recBase", "recTop", "dim"]

set_option exponentiation.threshold 2048 in
/-- the lane point's context agrees with Gidney2025Fixed's off the lanes' layout -/
theorem ag_pctxL : OnePrimeFramed.Subst.Ag layoutNames pctx pctxL :=
  ag_pointCtx layoutNames (by decide)

/-- the lane point's context carries `PointTables`' tables -/
theorem goodL : GoodAt tanfR tbarR TR pctxL := goodAt_pointCtx paramsL tanfR tbarR TR 8164

/-! ## §2  The lanes' tables -/

/-- evaluate a fuel-free arithmetic `SExpr` in a context of the point to a natural number: every
subtraction is discharged as a natural one by `omega`, then the two sides compare in `ℕ`. -/
macro "evpL" : tactic => `(tactic| (simp (disch := first | omega | decide) only [evalF_add_any,
    evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any, ev_pow, evalF_fdiv_any,
    lv_withVar_self, lv_withVar_ne, sv, sl,
    pvL_P, pvL_W1, pvL_w1, pvL_D, pvL_w3, pvL_W3a, pvL_W3b, pvL_ell, pvL_w4, pvL_W4, pvL_f,
    pvL_trunc, pvL_primeStride, pvL_K, pvL_offL1, pvL_offL3b, pvL_offL3c, pvL_offL4, pvL_mx, pvL_my, pvL_cl,
    toI_natCast, zpow_natCast, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow, natCast_sub_of_le,
    Nat.cast_inj, Nat.cast_eq_zero, ← Int.ofNat_fdiv, Int.cast_natCast, eIPS, eEll1, eF1, eW3x2,
    eP16, eT, eB1, eB2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv,
    Nat.reducePow, Nat.reduceEqDiff, reduceIte] <;> omega))

/-- lane `k`'s first-trip tables at the point: block `P + K + 1 + k` reads back the window
logarithm of the lane's first prime `k·Lp` -/
theorem cLF_holds (F : Nat) :
    SProp'.holds gDefs (F + 101014) pctxL (OnePrimeFramed.conj 69 Lanes.trowL.requires) := by
  refine holds_allLt _ _ _ _ _ _ 16 (by evpL) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 506 (by evpL) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evpL) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((goodL.wv "k" (k : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (fl k j a % 2 ^ 33) (dAtN TR 50064 506 6 (k * 3129) j a % 2 ^ 33)
  · exact lv_read F _ hc.tanf 6 33 ((50081 + k) * 65536 + j * 64) a (fl k j) fuelL1
      (tab_first k j hk hj) (by simpa using ha) _ _ _ _ (fun f => by evpL) (fun f => by evpL)
      (fun f => by evpL) (fun f => by evpL)
  · rw [show F + 101014 = F + 101011 + 3 by omega]
    exact valN_mod _ _ _ _ _ _ _
      (dwAtP_app_value (F + 101011) _ _ _ _ _ _ 50064 6 (k * 3129) j a 506 TR hc.tab (by evpL)
        (by evpL) (by evpL) (by evpL) (by evpL) (by evpL)) (by evpL) (by positivity)
  · unfold fl; rw [Nat.mod_mod]

/-- lane `k`'s tail tables at the point, `k < K - 1`: block `P + 1 + k` reads back
`lookup1(P', mx, D, w1, P', j, ·)` at `P' = (k + 1)·Lp` -/
theorem cLT_holds (F : Nat) :
    SProp'.holds gDefs (F + 101014) pctxL (OnePrimeFramed.conj 70 Lanes.trowL.requires) := by
  refine holds_allLt _ _ _ _ _ _ 15 (by evpL) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 506 (by evpL) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evpL) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := ((goodL.wv "k" (k : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _
    (delta TR ((k + 1) * 3129) 506 33 6 ((k + 1) * 3129) j a % 2 ^ 33)
    (delta TR ((k + 1) * 3129) 506 33 6 ((k + 1) * 3129) j a % 2 ^ 33)
  · exact lv_read F _ hc.tanf 6 33 ((50065 + k) * 65536 + j * 64) a _ fuelL1
      (tab_tail k j hk hj) (by simpa using ha) _ _ _ _ (fun f => by evpL) (fun f => by evpL)
      (fun f => by evpL) (fun f => by evpL)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ ((k + 1) * 3129) 2028 506 33 ((k + 1) * 3129) j a rfl
      (fun f => by evpL) (fun f => by evpL) (fun f => by evpL) (fun f => by evpL)
      (fun f => by evpL) (fun f => by evpL) (fun f => by evpL)
  · rfl

/-- the last lane's tail table at the point: block `P + K` reads back `0` -/
theorem cLZ_holds (F : Nat) :
    SProp'.holds gDefs (F + 101014) pctxL (OnePrimeFramed.conj 71 Lanes.trowL.requires) := by
  refine holds_allLt _ _ _ _ _ _ 506 (by evpL) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evpL) (fun a ha => ?_)
  have hc : GoodAt tanfR tbarR TR _ := (goodL.wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ ((fun _ ↦ 0 : Nat → Nat) a % 2 ^ 33) 0
  · exact lv_read F _ hc.tanf 6 33 (50080 * 65536 + j * 64) a _ fuelL1
      (tab_zero j hj) (by simpa using ha) _ _ _ _ (fun f => by evpL) (fun f => by evpL)
      (fun f => by evpL) (fun f => by evpL)
  · exact evalF_lit_any _ _ _ _
  · rfl

#verify_clean ag_pctxL
#verify_clean cLF_holds
#verify_clean cLT_holds
#verify_clean cLZ_holds

end FormalRV.Audit.Gidney2025Fixed.LanePointTables
