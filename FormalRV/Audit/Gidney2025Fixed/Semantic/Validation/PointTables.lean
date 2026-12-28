import FormalRV.Audit.Gidney2025.Semantic.Validation.BlockTableLaws
import FormalRV.Shor.Witness.RSA2048ResidueL16.Logs

/-!
# Instance, context and tables of the Gidney2025Fixed `s = 1` point

This module builds the Ekerå–Håstad `s = 1` RSA-2048 instance of Gidney2025Fixed, its instance
tables `TR` and the constructed lookup tables `Tanf`/`Tbar` (`tanfR`, `tbarR`), shared by the two
programs run at it: the generalized `Gidney2025.prog` (this module's context `pctx`) and the
prime-lane program `Gidney2025FixedLanes` (`LanePointTables.pctxL`, `K = 16` lanes of `Lp = 3129`
primes). The table-law conjuncts of the parsed top `requires` hold at `pctx` by
`Gidney2025/Semantic/Validation/BlockTableLaws`.

## Section map

- §1 the instance (`params`, the values of `Gidney2025Fixed/Resource/Inputs/Gidney2025Fixed.inputs`
  and of its specialization `spec.args`) and the instance tables `TR = ⟨primes, gens, dwT⟩` of the
  kernel-checked residue-system certificates `FormalRV.Shor.Witness.RSA2048ResidueL16` (`P = 50064`
  primes, a multiple of `K`).
- §2 the tables: `layout`, the numbers of the point, and `tanfR`, `tbarR`, the tables `BlockTables`
  lays out for them, followed by the tables of the lane program. Then the context `pctx` and its
  values.
- §3 the two table-law conjuncts at `pctx`.

## Table regions

The regions inside block `i ≤ P`'s stride `i*65536` are, with `0` elsewhere:

    L1  [0, 32384)       a = 6, W = 33   loop-1 windows j < 506
    L3c [32384, 32448)   a = 6, W = 22   gpAt(i)^addr % pAt(i)
    L3a [33344, 35584)   a = 6, W = 22   negated loop-3 windows q = (u+2)*7 + k
    L3b [39232, 48192)   a = 6, W = 22   the coherent pair's blocks 2*idx + cube
    L4  [50112, 50432)   a = 5, W = 36   loop-4 contribution blocks 2*j + cube

Leaf 58's top table is block `P`'s L1 region. Past `P` are the lane program's tables, in the L1
region of

    block P + 1 + k, k < K - 1    lane k's tail table lookup1(P', mx, D, w1, P', j, ·),
                                  P' = (k+1)·Lp: the last word of lane k cleared
    block P + K                   lane K - 1's tail table: 0
    block P + K + 1 + k, k < K    lane k's first-trip table dwAtP(P, w1, k·Lp, j, ·) mod 2^D

and `0` elsewhere. `Gidney2025.prog` reads no block past `P` (its `Tanf` input is the prefix
`bound[P·65536 + 32384]`).

Every per-prime fact (`2 ≤ p`, `p ≤ 2^21`) is the certificate theorem
`RSA2048ResidueL16.primes_bounds` at the bound index `i < 50064`; nothing is enumerated, and
`decide +kernel` evaluates `N / 2^2013` once.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025Fixed.PointTables

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.WitnessPoint (leaf gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx goodAt_pointCtx)
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta)
open FormalRV.Audit.Gidney2025.HoareDlogValues (dAtN)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (leaf57_eq leaf58_eq)
open FormalRV.Shor.Witness.RSA2048ResidueL16 (primes gens dwT primes_bounds)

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

/-- The primes have at most `21` bits (the certificate of the residue system). -/
theorem pr_bounds (i : Nat) (hi : i < 50064) :
    2 ≤ TR.pr i ∧ TR.pr i - 1 < 2 ^ 21 ∧ TR.pr i ≤ 2 ^ 21 := by
  show 2 ≤ prR i ∧ prR i - 1 < 2 ^ 21 ∧ prR i ≤ 2 ^ 21
  exact primes_bounds i hi

theorem pr_one_lt {i : Nat} (hi : i < 50064) : 1 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

/-- `modN // 2^shT` at the point: one kernel division of `N`. -/
theorem mtrunc_value : FormalRV.Shor.Witness.RSA2048.N / 2 ^ 2013 = 19015457861 := by
  decide +kernel

/-! ## §2  The tables and the context -/

/-- The numbers of the point. -/
def layout : BlockTables.Layout where
  P := 50064
  mx := 2028
  W1 := 506
  D := 33
  ell := 21
  f := 35
  W4 := 5
  shT := 2013
  trunc := 19015457861
  stride := 65536
  offL3c := 32384
  offL3b := 35648
  offL4 := 50112

theorem layout_fits : layout.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simpa only [layout] using mtrunc_value⟩ <;>
    norm_num [layout]

/-- lane `k`'s first-trip block `j`: `dwAtP(P, w1, k·Lp, j, ·) mod 2^D`, the window logarithm of the
lane's first prime -/
noncomputable def fl (k j : Nat) : Nat → Nat := fun a ↦ dAtN TR 50064 506 6 (k * 3129) j a % 2 ^ 33

/-- offset `r` of a lane block `i > P`: lane `i - P - 1`'s tail table (`lookup1` at
`P' = (i - P)·Lp`) below `P + K`, the table of `0` at `P + K`, lane `i - P - K - 1`'s first-trip
table above it, in the L1 region; `0` elsewhere. -/
noncomputable def laneAt (i r : Nat) : Nat :=
  if r < 32384 then
    (if i < 50080 then anfTab 6 33 (delta TR ((i - 50064) * 3129) 506 33 6 ((i - 50064) * 3129)
        (r / 64)) (r % 64)
     else if i = 50080 then anfTab 6 33 (fun _ ↦ 0) (r % 64)
     else if i < 50097 then anfTab 6 33 (fl (i - 50081) (r / 64)) (r % 64)
     else 0)
  else 0

/-- The point's `Tanf`: entry `x` is offset `x % 65536` of block `x / 65536`: a prime's stride
up to the tail block `P`, a lane block past it. -/
noncomputable def tanfR (x : Nat) : Nat :=
  if x / 65536 ≤ 50064 then layout.tanfAt TR (x / 65536) (x % 65536)
  else laneAt (x / 65536) (x % 65536)

/-- The point's `Tbar`: the transposed phase table over `tanfR`. -/
noncomputable def tbarR : Nat → Nat := layout.tbar tanfR

theorem tanfR_holds : layout.Holds TR tanfR := by
  intro i hi r hr
  have hi' : i ≤ 50064 := hi
  have hr' : r < 65536 := hr
  show tanfR (i * 65536 + r) = _
  unfold tanfR
  rw [show (i * 65536 + r) / 65536 = i by omega, show (i * 65536 + r) % 65536 = r by omega,
    ite_eq_left hi']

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
  have hs' : s < 64 := by simpa using hs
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
  have hs' : s < 64 := by simpa using hs
  rw [show 50080 * 65536 + j * 64 + s = 50080 * 65536 + (j * 64 + s) by ring,
    tanfR_lane _ _ (by omega) (by omega)]
  unfold laneAt
  rw [ite_eq_left (show j * 64 + s < 32384 by omega), ite_eq_right (by omega), ite_eq_left rfl,
    show (j * 64 + s) % 64 = s by omega]

/-- lane `k`'s first-trip table -/
theorem tab_first (k j : Nat) (hk : k < 16) (hj : j < 506) :
    ∀ s, s < 2 ^ 6 → tanfR ((50081 + k) * 65536 + j * 64 + s) = anfTab 6 33 (fl k j) s := by
  intro s hs
  have hs' : s < 64 := by simpa using hs
  rw [show (50081 + k) * 65536 + j * 64 + s = (50081 + k) * 65536 + (j * 64 + s) by ring,
    tanfR_lane _ _ (by omega) (by omega)]
  unfold laneAt
  rw [ite_eq_left (show j * 64 + s < 32384 by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    ite_eq_left (show 50081 + k < 50097 by omega), show 50081 + k - 50081 = k by omega,
    show (j * 64 + s) / 64 = j by omega, show (j * 64 + s) % 64 = s by omega]

/-- The point's context: the point's variables, the constructed tables, the instance arrays,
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

/-! ## §3  The two table-law conjuncts -/

theorem layout_vars : layout.Vars pctx := by constructor <;> rfl

/-- The context carries the point, at every fuel above `101014`. -/
theorem pctx_at (F : Nat) : layout.At TR tanfR pctx (F + 101014) where
  fits := layout_fits
  vars := layout_vars
  good := goodAt_pointCtx params tanfR tbarR TR 3457
  holds := tanfR_holds
  prime i hi := ⟨(pr_bounds i hi).1, (pr_bounds i hi).2.2⟩
  fuel1 := by norm_num [layout, AnfFold.anfFuel]
  fuel3 := by norm_num [layout, AnfFold.anfFuel]
  fuel4 := by norm_num [layout, AnfFold.anfFuel]

/-- **Leaf 57 holds at the point**: every per-prime table law of the parsed top `requires`, for all
`50064` primes, at every fuel above `101014`. -/
theorem leaf57_holds (F : Nat) : SProp'.holds gAdmDefs (F + 101014) pctx (leaf 57) := by
  rw [leaf57_eq, gAdmDefs_is_gDefs]
  exact BlockTables.Layout.prime_laws (pctx_at F)

/-- **Leaf 58 holds at the point**: the top table, block `P`, reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem leaf58_holds (F : Nat) : SProp'.holds gAdmDefs (F + 101014) pctx (leaf 58) := by
  rw [leaf58_eq, gAdmDefs_is_gDefs]
  exact BlockTables.Layout.top_law (pctx_at F)

#verify_clean leaf57_holds
#verify_clean leaf58_holds

end FormalRV.Audit.Gidney2025Fixed.PointTables
