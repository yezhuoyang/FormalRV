import FormalRV.Audit.Gidney2025.Semantic.Validation.PointContext
import FormalRV.Shor.Witness.RSA2048ResidueL16.Logs

/-!
# Instance, context and tables of the Gidney2025Fixed `s = 1` point

This module builds the Ekerå–Håstad `s = 1` RSA-2048 instance of Gidney2025Fixed, its instance tables `TR`
and the constructed lookup tables `Tanf`/`Tbar` (`tanfR`, `tbarR`), shared by the two programs run at it:
the generalized `Gidney2025.prog` (this module's context `pctx`) and the prime-lane program
`Gidney2025FixedLanes` (`LanePointTables.pctxL`, `K = 16` lanes of `Lp = 3129` primes). The table-law
conjuncts of the parsed top `requires` are proved at `pctx` in `PointTableLaws` (same namespace). The module
instantiates, at this instance, the construction `Gidney2025/Semantic/Validation/PaperPointTables` makes at
the paper's.

## Section map

- §1 the instance (`params`, the values of `Gidney2025Fixed/Resource/Inputs/Gidney2025Fixed.inputs` and of
  its specialization `spec.args`) and the instance tables `TR = ⟨primes, gens, dwT⟩` of the kernel-checked
  residue-system certificates `FormalRV.Shor.Witness.RSA2048ResidueL16` (`P = 50064` primes, a multiple of
  `K`).
- §2 the block functions and the tables: every block at base `t` holds `anfTab a W f` for its function `f`,
  so the `.prog`'s `lookupVal` reads back `f` (`WitnessTables.anfFoldN_anfTab`); `tbarR` is the transposed
  table `tbarOf` over `tanfR`. Then the context `pctx` and its values.

## Table regions

The regions inside block `i ≤ P`'s stride `i*65536` are, with `0` elsewhere:

    L1  [0, 32384)       a = 6, W = 33   loop-1 windows j < 506
    L3c [32384, 32448)   a = 6, W = 22   gpAt(i)^addr % pAt(i)
    L3a [33344, 35584)   a = 6, W = 22   negated loop-3 windows q = (u+2)*7 + k
    L3b [39232, 48192)   a = 6, W = 22   the coherent pair's blocks 2*idx + cube
    L4  [50112, 50432)   a = 5, W = 36   loop-4 contribution blocks 2*j + cube

Leaf 58's top table is block `P`'s L1 region. Past `P` are the lane program's tables, in the L1 region of

    block P + 1 + k, k < K - 1    lane k's tail table lookup1(P', mx, D, w1, P', j, ·),
                                  P' = (k+1)·Lp: the last word of lane k cleared
    block P + K                   lane K - 1's tail table: 0
    block P + K + 1 + k, k < K    lane k's first-trip table dwAtP(P, w1, k·Lp, j, ·) mod 2^D

and `0` elsewhere. `Gidney2025.prog` reads no block past `P` (its `Tanf` input is the prefix
`bound[P·65536 + 32384]`).

Every per-prime fact (`2 ≤ p`, `p ≤ 2^21`) is the certificate theorem `RSA2048ResidueL16.primes_bounds` at
the bound index `i < 50064`; nothing is enumerated, and `decide +kernel` evaluates `N / 2^2013` once.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025Fixed.PointTables

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding (natEnv)
open FormalRV.QParamSpec.BasisRail (bitN valN_mod valN_sub valN_pow valN_shr holds_eq holds_lt holds_le bit_value_gen)
open FormalRV.Audit.Gidney2025.WitnessPoint (leaf gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab anfFoldN_anfTab tbarOf tbarOf_bitN)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel lookupVal_value_at)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs pAt_app_value)
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta lookup1_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogValues (dAtN)
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues
  (windowContribution windowContribution_le lookup4_app_value modInv_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_ne natCast_sub_of_le sv sl eIPS eEll1 eF1 ePAt eW3x2 eP16 eT eB1 eB2 holds_allLt holds_and val_negmod val_subsubmod val_modsub val_compl g_inv_lookup cL1 cL3c cL3a cL4a cL4t cL4b cT3c cL3bK cPle cRd cTb cL3bK2 cL58 leaf57_eq leaf58_eq)
open FormalRV.Shor.Witness.RSA2048ResidueL16 (primes gens dwT primes_bounds)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx f3c f3a f3b)
open FormalRV.Audit.Gidney2025

/-! ## §1  The point and the instance tables -/

/-- the residue-system primes (`0` past index `50064`) -/
def prR (n : Nat) : Nat := primes.getD n 0

/-- their primitive roots -/
def grR (n : Nat) : Nat := gens.getD n 0

/-- the instance tables: `Pmod = primes`, `Gpr = gens`, `DLW = dwT` (one logarithm per prime,
loop-1 window and address) -/
noncomputable def TR : Tables := ⟨prR, grR, dwT⟩

/-- every variable of the `s = 1` point: the execution inputs `Gidney2025Fixed.inputs` (`P`,
`trunc = modN // 2^shT`, `shT = 2013`, `cb`, `recBase`, `recTop`, the table offsets) and the
specialization `spec.args`'s widths and bases; `modN = RSA2048.N`, `baseH = RSA2048Residue.baseH`,
`ehLogD = RSA2048.ehD` (the literals are `PaperPointRequires`'s `modN_value`, `baseH_value`,
`ehLogD_value`). -/
def params : List (String × Nat) :=
  [ ("P", 50064), ("m", 3033), ("mx", 2028), ("my", 1005), ("ell", 21), ("f", 35), ("w1", 6)
  , ("W1", 506), ("w3", 3), ("W3a", 7), ("W3b", 7), ("w4", 5), ("W4", 5), ("D", 33), ("cl", 21)
  , ("modN", FormalRV.Shor.Witness.RSA2048.N), ("baseG", 5)
  , ("baseH", FormalRV.Shor.Witness.RSA2048Residue.baseH)
  , ("ehLogD", FormalRV.Shor.Witness.RSA2048.ehD), ("shT", 2013), ("trunc", 19015457861)
  , ("maskBits", 30), ("gradBits", 32), ("gradBase", 3033), ("expBase", 0), ("dlogBase", 3033)
  , ("accBase", 3138), ("resBase", 3249), ("helpBase", 3318), ("addrBase", 3387)
  , ("ppBase", 3393), ("top", 3457), ("offL1", 0), ("offL3c", 32384), ("offL3b", 35648)
  , ("offL3a", 50048), ("offL4", 50112), ("primeStride", 65536), ("cb", 4249297913)
  , ("recBase", 4249398364), ("recTop", 4251250732)
    -- dim = recTop + 2 * 2^64 + 1: room above the record register for the lowered artifact's pool
    -- (2^64 sites, then 2^64 records), as at the paper point.
  , ("dim", 36893488151670353965) ]

theorem pr_bounds (i : Nat) (hi : i < 50064) :
    2 ≤ TR.pr i ∧ TR.pr i - 1 < 2 ^ 21 ∧ TR.pr i ≤ 2 ^ 21 := by
  show 2 ≤ prR i ∧ prR i - 1 < 2 ^ 21 ∧ prR i ≤ 2 ^ 21
  exact primes_bounds i hi

theorem pr_pos {i : Nat} (hi : i < 50064) : 0 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_one_lt {i : Nat} (hi : i < 50064) : 1 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_le22 {i : Nat} (hi : i < 50064) : TR.pr i ≤ 2 ^ 22 :=
  (pr_bounds i hi).2.2.trans (by norm_num)

theorem lt22 {x i : Nat} (hi : i < 50064) (h : x < TR.pr i) : x < 2 ^ 22 :=
  lt_of_lt_of_le h (pr_le22 hi)

/-- `modN // 2^shT` at the point: one kernel division of `N`. -/
theorem mtrunc_value : FormalRV.Shor.Witness.RSA2048.N / 2 ^ 2013 = 19015457861 := by
  decide +kernel

/-! ## §2  The block functions and the tables -/

/-- L1 block `j` of prime `i`: the `lookup1(P, mx, D, w1, i, j, ·)` entry, the window logarithm
of prime `i` minus that of prime `i - 1` -/
noncomputable def f1 (i j : Nat) : Nat → Nat := delta TR 50064 506 33 6 i j

/-- the `lookup4Val(w4, i, j, addr)` value at the point (`P = 50064`, `w4 = 5`, `shT = 2013`) -/
noncomputable def wc4 (i j a : Nat) : Nat :=
  windowContribution TR 50064 FormalRV.Shor.Witness.RSA2048.N 2013 5 i j a

theorem wc4_le (i j a : Nat) : wc4 i j a ≤ 19015457860 := by
  have h := windowContribution_le TR 50064 FormalRV.Shor.Witness.RSA2048.N 2013 5 i j a
  rw [mtrunc_value] at h
  unfold wc4; omega

/-- L4 block `q = 2*j + cube` of the truncated contribution `wc = lookup4Val(w4, i, j, addr)` -/
noncomputable def f4 (i q a : Nat) : Nat :=
  if q % 2 = 0 then
    (2 ^ 36 - (19015457861 - wc4 i (q / 2) a) % 19015457861) % 2 ^ 36
  else 2 ^ 36 - (19015457861 - (19015457861 - wc4 i (q / 2) a) % 19015457861)

/-- offset `r` of prime `i`'s stride: the ANF word of the block `r` falls in, or `0`. -/
noncomputable def tanfAt (i r : Nat) : Nat :=
  if r < 32384 then anfTab 6 33 (f1 i (r / 64)) (r % 64)
  else if 32384 ≤ r ∧ r < 32448 then anfTab 6 22 (f3c TR i) (r - 32384)
  else if 33344 ≤ r ∧ r < 35584 then anfTab 6 22 (f3a TR i ((r - 32448) / 64)) ((r - 32448) % 64)
  else if 39232 ≤ r ∧ r < 48192 then anfTab 6 22 (f3b TR i ((r - 35648) / 64)) ((r - 35648) % 64)
  else if 50112 ≤ r ∧ r < 50432 then anfTab 5 36 (f4 i ((r - 50112) / 32)) ((r - 50112) % 32)
  else 0

/-- lane `k`'s first-trip block `j`: `dwAtP(P, w1, k·Lp, j, ·) mod 2^D`, the window logarithm of the
lane's first prime -/
noncomputable def fl (k j : Nat) : Nat → Nat := fun a ↦ dAtN TR 50064 506 6 (k * 3129) j a % 2 ^ 33

/-- offset `r` of a lane block `i > P`: lane `i - P - 1`'s tail table (`lookup1` at
`P' = (i - P)·Lp`) below `P + K`, the table of `0` at `P + K`, lane `i - P - K - 1`'s first-trip table
above it, in the L1 region; `0` elsewhere. -/
noncomputable def laneAt (i r : Nat) : Nat :=
  if r < 32384 then
    (if i < 50080 then anfTab 6 33 (delta TR ((i - 50064) * 3129) 506 33 6 ((i - 50064) * 3129)
        (r / 64)) (r % 64)
     else if i = 50080 then anfTab 6 33 (fun _ ↦ 0) (r % 64)
     else if i < 50097 then anfTab 6 33 (fl (i - 50081) (r / 64)) (r % 64)
     else 0)
  else 0

/-- THE POINT'S `Tanf`: entry `x` is offset `x % 65536` of block `x / 65536`: a prime's stride
up to the tail block `P`, a lane block past it. -/
noncomputable def tanfR (x : Nat) : Nat :=
  if x / 65536 ≤ 50064 then tanfAt (x / 65536) (x % 65536) else laneAt (x / 65536) (x % 65536)

/-- the split width of a phase block: `w4 // 2 = 2` for the loop-4 bases, `w3 = 3` otherwise -/
def hOfR (base : Nat) : Nat := if 50112 ≤ base % 65536 then 2 else 3

/-- THE POINT'S `Tbar`: the transposed phase table over `tanfR`. -/
noncomputable def tbarR : Nat → Nat := tbarOf hOfR 8 tanfR

theorem tanfR_at (i r : Nat) (hi : i ≤ 50064) (hr : r < 65536) :
    tanfR (i * 65536 + r) = tanfAt i r := by
  unfold tanfR
  rw [show (i * 65536 + r) / 65536 = i by omega, show (i * 65536 + r) % 65536 = r by omega,
    ite_eq_left hi]

theorem tanfR_lane (i r : Nat) (hi : 50064 < i) (hr : r < 65536) :
    tanfR (i * 65536 + r) = laneAt i r := by
  unfold tanfR
  rw [show (i * 65536 + r) / 65536 = i by omega, show (i * 65536 + r) % 65536 = r by omega,
    ite_eq_right (by omega)]

/-- lane `k`'s tail table, `k < K - 1` -/
theorem tab_tail (k j : Nat) (hk : k < 15) (hj : j < 506) :
    ∀ s, s < 2 ^ 6 → tanfR ((50065 + k) * 65536 + j * 64 + s) =
      anfTab 6 33 (delta TR ((k + 1) * 3129) 506 33 6 ((k + 1) * 3129) j) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show (50065 + k) * 65536 + j * 64 + s = (50065 + k) * 65536 + (j * 64 + s) by ring,
    tanfR_lane _ _ (by omega) (by omega)]
  unfold laneAt
  rw [ite_eq_left (show j * 64 + s < 32384 by omega), ite_eq_left (show 50065 + k < 50080 by omega),
    show (50065 + k - 50064) = k + 1 by omega, show (j * 64 + s) / 64 = j by omega,
    show (j * 64 + s) % 64 = s by omega]

/-- the last lane's tail table: `0` -/
theorem tab_zero (j : Nat) (hj : j < 506) :
    ∀ s, s < 2 ^ 6 → tanfR (50080 * 65536 + j * 64 + s) = anfTab 6 33 (fun _ ↦ 0) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show 50080 * 65536 + j * 64 + s = 50080 * 65536 + (j * 64 + s) by ring,
    tanfR_lane _ _ (by omega) (by omega)]
  unfold laneAt
  rw [ite_eq_left (show j * 64 + s < 32384 by omega), ite_eq_right (by omega), ite_eq_left rfl,
    show (j * 64 + s) % 64 = s by omega]

/-- lane `k`'s first-trip table -/
theorem tab_first (k j : Nat) (hk : k < 16) (hj : j < 506) :
    ∀ s, s < 2 ^ 6 → tanfR ((50081 + k) * 65536 + j * 64 + s) = anfTab 6 33 (fl k j) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show (50081 + k) * 65536 + j * 64 + s = (50081 + k) * 65536 + (j * 64 + s) by ring,
    tanfR_lane _ _ (by omega) (by omega)]
  unfold laneAt
  rw [ite_eq_left (show j * 64 + s < 32384 by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (show 50081 + k < 50097 by omega), show 50081 + k - 50081 = k by omega,
    show (j * 64 + s) / 64 = j by omega, show (j * 64 + s) % 64 = s by omega]

theorem tab_L1 (i j : Nat) (hj : j < 506) (hi : i ≤ 50064) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 65536 + j * 64 + s) = anfTab 6 33 (f1 i j) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 65536 + j * 64 + s = i * 65536 + (j * 64 + s) by omega, tanfR_at i _ hi (by omega)]
  unfold tanfAt
  rw [ite_eq_left (show j * 64 + s < 32384 by omega), show (j * 64 + s) / 64 = j by omega,
    show (j * 64 + s) % 64 = s by omega]

theorem tab_L3c (i : Nat) (hi : i ≤ 50064) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 65536 + 32384 + s) = anfTab 6 22 (f3c TR i) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 65536 + 32384 + s = i * 65536 + (32384 + s) by omega, tanfR_at i _ hi (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (32384 + s < 32384) by omega),
    ite_eq_left (show 32384 ≤ 32384 + s ∧ 32384 + s < 32448 by omega),
    show 32384 + s - 32384 = s by omega]

theorem tab_L3a (i q : Nat) (h1 : 14 ≤ q) (h2 : q < 49) (hi : i ≤ 50064) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 65536 + 32448 + q * 64 + s) = anfTab 6 22 (f3a TR i q) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 65536 + 32448 + q * 64 + s = i * 65536 + (32448 + q * 64 + s) by omega,
    tanfR_at i _ hi (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (32448 + q * 64 + s < 32384) by omega),
    ite_eq_right (show ¬ (32384 ≤ 32448 + q * 64 + s ∧ 32448 + q * 64 + s < 32448) by omega),
    ite_eq_left (show 33344 ≤ 32448 + q * 64 + s ∧ 32448 + q * 64 + s < 35584 by omega),
    show (32448 + q * 64 + s - 32448) / 64 = q by omega,
    show (32448 + q * 64 + s - 32448) % 64 = s by omega]

theorem tab_L3b (i q : Nat) (h1 : 56 ≤ q) (h2 : q < 196) (hi : i ≤ 50064) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 65536 + 35648 + q * 64 + s) = anfTab 6 22 (f3b TR i q) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 65536 + 35648 + q * 64 + s = i * 65536 + (35648 + q * 64 + s) by omega,
    tanfR_at i _ hi (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (35648 + q * 64 + s < 32384) by omega),
    ite_eq_right (show ¬ (32384 ≤ 35648 + q * 64 + s ∧ 35648 + q * 64 + s < 32448) by omega),
    ite_eq_right (show ¬ (33344 ≤ 35648 + q * 64 + s ∧ 35648 + q * 64 + s < 35584) by omega),
    ite_eq_left (show 39232 ≤ 35648 + q * 64 + s ∧ 35648 + q * 64 + s < 48192 by omega),
    show (35648 + q * 64 + s - 35648) / 64 = q by omega,
    show (35648 + q * 64 + s - 35648) % 64 = s by omega]

theorem tab_L4 (i q : Nat) (h : q < 10) (hi : i ≤ 50064) :
    ∀ s, s < 2 ^ 5 → tanfR (i * 65536 + 50112 + q * 32 + s) = anfTab 5 36 (f4 i q) s := by
  intro s hs
  have hs' : s < 32 := by simpa using! hs
  rw [show i * 65536 + 50112 + q * 32 + s = i * 65536 + (50112 + q * 32 + s) by omega,
    tanfR_at i _ hi (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (50112 + q * 32 + s < 32384) by omega),
    ite_eq_right (show ¬ (32384 ≤ 50112 + q * 32 + s ∧ 50112 + q * 32 + s < 32448) by omega),
    ite_eq_right (show ¬ (33344 ≤ 50112 + q * 32 + s ∧ 50112 + q * 32 + s < 35584) by omega),
    ite_eq_right (show ¬ (39232 ≤ 50112 + q * 32 + s ∧ 50112 + q * 32 + s < 48192) by omega),
    ite_eq_left (show 50112 ≤ 50112 + q * 32 + s ∧ 50112 + q * 32 + s < 50432 by omega),
    show (50112 + q * 32 + s - 50112) / 32 = q by omega,
    show (50112 + q * 32 + s - 50112) % 32 = s by omega]

theorem hOfR_lo (base : Nat) (h : base % 65536 < 50112) : 2 ^ hOfR base = 8 := by
  unfold hOfR; rw [ite_eq_right (show ¬ (50112 ≤ base % 65536) by omega)]; rfl

theorem hOfR_hi (base : Nat) (h : 50112 ≤ base % 65536) : 2 ^ hOfR base = 4 := by
  unfold hOfR; rw [ite_eq_left h]; rfl

/-- THE POINT'S CONTEXT: the point's variables, the constructed tables, the instance arrays,
and the record base at the program's declared width `q: top = 3457`. -/
noncomputable def pctx : Ctx := pointCtx params tanfR tbarR TR 3457

theorem pctx_rbase : pctx.recBase = 3457 := rfl

section vals
@[simp] theorem pv_P : pctx.lookupVar "P" = ((50064 : Nat) : ℂ) := rfl
@[simp] theorem pv_m : pctx.lookupVar "m" = ((3033 : Nat) : ℂ) := rfl
@[simp] theorem pv_mx : pctx.lookupVar "mx" = ((2028 : Nat) : ℂ) := rfl
@[simp] theorem pv_my : pctx.lookupVar "my" = ((1005 : Nat) : ℂ) := rfl
@[simp] theorem pv_ell : pctx.lookupVar "ell" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem pv_f : pctx.lookupVar "f" = ((35 : Nat) : ℂ) := rfl
@[simp] theorem pv_w1 : pctx.lookupVar "w1" = ((6 : Nat) : ℂ) := rfl
@[simp] theorem pv_W1 : pctx.lookupVar "W1" = ((506 : Nat) : ℂ) := rfl
@[simp] theorem pv_w3 : pctx.lookupVar "w3" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem pv_W3a : pctx.lookupVar "W3a" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pv_W3b : pctx.lookupVar "W3b" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pv_w4 : pctx.lookupVar "w4" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pv_W4 : pctx.lookupVar "W4" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pv_D : pctx.lookupVar "D" = ((33 : Nat) : ℂ) := rfl
@[simp] theorem pv_cl : pctx.lookupVar "cl" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem pv_modN :
    pctx.lookupVar "modN" = ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ) := rfl
@[simp] theorem pv_baseG : pctx.lookupVar "baseG" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pv_baseH :
    pctx.lookupVar "baseH" = ((FormalRV.Shor.Witness.RSA2048Residue.baseH : Nat) : ℂ) := rfl
@[simp] theorem pv_ehLogD :
    pctx.lookupVar "ehLogD" = ((FormalRV.Shor.Witness.RSA2048.ehD : Nat) : ℂ) := rfl
@[simp] theorem pv_shT : pctx.lookupVar "shT" = ((2013 : Nat) : ℂ) := rfl
@[simp] theorem pv_trunc : pctx.lookupVar "trunc" = ((19015457861 : Nat) : ℂ) := rfl
@[simp] theorem pv_maskBits : pctx.lookupVar "maskBits" = ((30 : Nat) : ℂ) := rfl
@[simp] theorem pv_gradBits : pctx.lookupVar "gradBits" = ((32 : Nat) : ℂ) := rfl
@[simp] theorem pv_gradBase : pctx.lookupVar "gradBase" = ((3033 : Nat) : ℂ) := rfl
@[simp] theorem pv_expBase : pctx.lookupVar "expBase" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pv_dlogBase : pctx.lookupVar "dlogBase" = ((3033 : Nat) : ℂ) := rfl
@[simp] theorem pv_accBase : pctx.lookupVar "accBase" = ((3138 : Nat) : ℂ) := rfl
@[simp] theorem pv_resBase : pctx.lookupVar "resBase" = ((3249 : Nat) : ℂ) := rfl
@[simp] theorem pv_helpBase : pctx.lookupVar "helpBase" = ((3318 : Nat) : ℂ) := rfl
@[simp] theorem pv_addrBase : pctx.lookupVar "addrBase" = ((3387 : Nat) : ℂ) := rfl
@[simp] theorem pv_ppBase : pctx.lookupVar "ppBase" = ((3393 : Nat) : ℂ) := rfl
@[simp] theorem pv_top : pctx.lookupVar "top" = ((3457 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL1 : pctx.lookupVar "offL1" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3c : pctx.lookupVar "offL3c" = ((32384 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3b : pctx.lookupVar "offL3b" = ((35648 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3a : pctx.lookupVar "offL3a" = ((50048 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL4 : pctx.lookupVar "offL4" = ((50112 : Nat) : ℂ) := rfl
@[simp] theorem pv_primeStride : pctx.lookupVar "primeStride" = ((65536 : Nat) : ℂ) := rfl
@[simp] theorem pv_cb : pctx.lookupVar "cb" = ((4249297913 : Nat) : ℂ) := rfl
@[simp] theorem pv_recBase : pctx.lookupVar "recBase" = ((4249398364 : Nat) : ℂ) := rfl
@[simp] theorem pv_recTop : pctx.lookupVar "recTop" = ((4251250732 : Nat) : ℂ) := rfl
@[simp] theorem pv_dim : pctx.lookupVar "dim" = ((36893488151670353965 : Nat) : ℂ) := rfl

end vals

end FormalRV.Audit.Gidney2025Fixed.PointTables
