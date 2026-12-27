import FormalRV.Audit.Gidney2025.Semantic.Validation.PointContext
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointTables
import FormalRV.Shor.Witness.RSA2048ResidueAB.Logs

/-!
# Instance, context and tables of the RSA-2048 point of `AliceBob.prog`

This module builds the paper's RSA-2048 point of `AliceBob.prog` (arXiv:2610.37839v1, Table
`tab:algo_parameter_value`: 22,658 primes of 20 bits, `n_e = 1280`, `w1 = 6`, `w3 = 3`, `w4 = 5`,
`κ = 33`): its context `pctx`, its instance tables `TR` and the constructed lookup tables `Tanf`/`Tbar`
(`tanfR`, `tbarR`). The table-law conjuncts of the parsed top `requires` are proved at `pctx` in
`PointTableLaws`, the whole `requires` in `PointRequires` (same namespace). The construction is the one
`Gidney2025/Semantic/Validation/PaperPointTables` makes at that audit's paper point, over the shared
`PointContext`.

## Section map

- §1 the instance (`params`, the values of `Resource/Inputs/Instance/rsa2048.inputs` and of its
  specialization `spec.args`) and the instance tables `TR = ⟨primes, gens, dwT⟩` of the kernel-checked
  residue-system certificates `FormalRV.Shor.Witness.RSA2048ResidueAB` (`P = 22658` primes in
  `(2^19, 2^20]`).
- §2 the block functions and the tables: every block at base `t` holds `anfTab a W f` for its function `f`,
  so the `.prog`'s `lookupVal` reads back `f` (`WitnessTables.anfFoldN_anfTab`); `tbarR` is the transposed
  table `tbarOf` over `tanfR`. Then the context `pctx` and its values.

## Table regions

The regions inside prime `i`'s stride `i*32768` are, with `0` elsewhere:

    L1  [0, 13696)       a = 6, W = 31   loop-1 windows j < 214
    L3c [13696, 13760)   a = 6, W = 21   gpAt(i)^addr % pAt(i)
    L3a [14656, 16896)   a = 6, W = 21   negated loop-3 windows q = (u+2)*7 + k
    L3b [20544, 29504)   a = 6, W = 21   the coherent pair's blocks 2*idx + cube
    L4  [29568, 29824)   a = 5, W = 34   loop-4 contribution blocks 2*j + cube

The word widths are the program's `D = 31`, `ell + 1 = 21` and `f + 1 = 34`. The loop-3 block functions
`f3c`, `v3a`, `v3inv` and `f3b1` are `PointContext`'s at `TR`; `f3a` and `f3b` are stated here at the
word width `21` (`PointContext`'s are at `22`, the width of Gidney2025's two points).

Clause 58's top table is prime index `P = 22658`'s L1 region. Every per-prime fact (`2 ≤ p`, `p ≤ 2^20`)
is the certificate theorem `RSA2048ResidueAB.primes_bounds` at the bound index `i < 22658`; nothing is
enumerated. The instance has the modulus, the generator, `h = g^-d` and `d` of Gidney2025's instance, and
its truncation `shT = 2015`: `N / 2^2015 = 4753864465` is that point's `PaperPointTables.mtrunc_value`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.AliceBob.Semantic.Validation

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025.WitnessTables (anfTab tbarOf)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta)
open FormalRV.Audit.Gidney2025.HoareContributionValues (windowContribution windowContribution_le)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Shor.Witness.RSA2048ResidueAB (primes gens dwT primes_bounds)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx v3a f3c f3b1)

/-! ## §1  The point and the instance tables -/

/-- the residue-system primes (`0` past index `22658`) -/
def prR (n : Nat) : Nat := primes.getD n 0

/-- their primitive roots -/
def grR (n : Nat) : Nat := gens.getD n 0

/-- the instance tables: `Pmod = primes`, `Gpr = gens`, `DLW = dwT` (one logarithm per prime,
loop-1 window and address) -/
noncomputable def TR : Tables := ⟨prR, grR, dwT⟩

/-- every variable of the point: the execution inputs `rsa2048.inputs` (`P`,
`trunc = modN // 2^shT`, `shT = 2015`, `cb`, `recBase`, `recTop`, the table offsets) and the
specialization `spec.args`'s widths and bases; `modN = RSA2048.N`, `baseH = RSA2048Residue.baseH`,
`ehLogD = RSA2048.ehD`, the witness of Gidney2025's instance, from which the exporter of this instance
reads them. -/
def params : List (String × Nat) :=
  [ ("P", 22658), ("m", 1280), ("mx", 1152), ("my", 128), ("ell", 20), ("f", 33), ("w1", 6)
  , ("W1", 214), ("w3", 3), ("W3a", 7), ("W3b", 7), ("w4", 5), ("W4", 4), ("D", 31), ("cl", 20)
  , ("modN", FormalRV.Shor.Witness.RSA2048.N), ("baseG", 5)
  , ("baseH", FormalRV.Shor.Witness.RSA2048Residue.baseH)
  , ("ehLogD", FormalRV.Shor.Witness.RSA2048.ehD), ("shT", 2015), ("trunc", 4753864465)
  , ("maskBits", 28), ("gradBits", 25), ("gradBase", 1280), ("expBase", 0), ("dlogBase", 1280)
  , ("accBase", 1379), ("resBase", 1484), ("helpBase", 1550), ("addrBase", 1616)
  , ("ppBase", 1622), ("top", 1686), ("offL1", 0), ("offL3c", 13696), ("offL3b", 16960)
  , ("offL3a", 29504), ("offL4", 29568), ("primeStride", 32768), ("cb", 1075987475)
  , ("recBase", 1076021113), ("recTop", 1076859459)
    -- dim = recTop + 2 * 2^64 + 1: room above the record register for a pool of 2^64 sites and
    -- 2^64 records, as at Gidney2025's points.
  , ("dim", 36893488148495962692) ]

theorem pr_bounds (i : Nat) (hi : i < 22658) :
    2 ≤ TR.pr i ∧ TR.pr i - 1 < 2 ^ 20 ∧ TR.pr i ≤ 2 ^ 20 := by
  show 2 ≤ prR i ∧ prR i - 1 < 2 ^ 20 ∧ prR i ≤ 2 ^ 20
  exact primes_bounds i hi

theorem pr_pos {i : Nat} (hi : i < 22658) : 0 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_one_lt {i : Nat} (hi : i < 22658) : 1 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_le21 {i : Nat} (hi : i < 22658) : TR.pr i ≤ 2 ^ 21 :=
  (pr_bounds i hi).2.2.trans (by norm_num)

theorem lt21 {x i : Nat} (hi : i < 22658) (h : x < TR.pr i) : x < 2 ^ 21 :=
  lt_of_lt_of_le h (pr_le21 hi)

/-! ## §2  The block functions and the tables -/

/-- L1 block `j` of prime `i`: the `lookup1(P, mx, D, w1, i, j, ·)` entry, the window logarithm
of prime `i` minus that of prime `i - 1` -/
noncomputable def f1 (i j : Nat) : Nat → Nat := delta TR 22658 214 31 6 i j

/-- the `lookup4Val(w4, i, j, addr)` value at the point (`P = 22658`, `w4 = 5`, `shT = 2015`) -/
noncomputable def wc4 (i j a : Nat) : Nat :=
  windowContribution TR 22658 FormalRV.Shor.Witness.RSA2048.N 2015 5 i j a

/-- a contribution is below the truncated modulus `N / 2^2015 = 4753864465` -/
theorem wc4_bound (i j a : Nat) : wc4 i j a ≤ 4753864464 := by
  have h := windowContribution_le TR 22658 FormalRV.Shor.Witness.RSA2048.N 2015 5 i j a
  rw [FormalRV.Audit.Gidney2025.PaperPointTables.mtrunc_value] at h
  unfold wc4; omega

/-- L3a block `q = j*7 + k`: the negated loop-3 window `(2^21 - (p - v) % p) % 2^21` -/
noncomputable def f3a (i q a : Nat) : Nat :=
  (2 ^ 21 - (TR.pr i - v3a TR i (q / 7) (q % 7) a) % TR.pr i) % 2 ^ 21

/-- L3b block `q = 2*idx + cube`: cube 1 is `f3b1`, cube 0 its complement `(2^21 - (p - ·))` -/
noncomputable def f3b (i q a : Nat) : Nat :=
  if q % 2 = 1 then f3b1 TR i (q / 2) a else (2 ^ 21 - (TR.pr i - f3b1 TR i (q / 2) a)) % 2 ^ 21

theorem f3b_c1 (i idx a : Nat) : f3b i (2 * idx + 1) a = f3b1 TR i idx a := by
  unfold f3b
  rw [ite_eq_left (show (2 * idx + 1) % 2 = 1 by omega), show (2 * idx + 1) / 2 = idx by omega]

theorem f3b_c0 (i idx a : Nat) :
    f3b i (2 * idx) a = (2 ^ 21 - (TR.pr i - f3b1 TR i idx a)) % 2 ^ 21 := by
  unfold f3b
  rw [ite_eq_right (show ¬ (2 * idx % 2 = 1) by omega), show 2 * idx / 2 = idx by omega]

/-- L4 block `q = 2*j + cube` of the truncated contribution `wc = lookup4Val(w4, i, j, addr)` -/
noncomputable def f4 (i q a : Nat) : Nat :=
  if q % 2 = 0 then
    (2 ^ 34 - (4753864465 - wc4 i (q / 2) a) % 4753864465) % 2 ^ 34
  else 2 ^ 34 - (4753864465 - (4753864465 - wc4 i (q / 2) a) % 4753864465)

/-- offset `r` of prime `i`'s stride: the ANF word of the block `r` falls in, or `0`. -/
noncomputable def tanfAt (i r : Nat) : Nat :=
  if r < 13696 then anfTab 6 31 (f1 i (r / 64)) (r % 64)
  else if 13696 ≤ r ∧ r < 13760 then anfTab 6 21 (f3c TR i) (r - 13696)
  else if 14656 ≤ r ∧ r < 16896 then anfTab 6 21 (f3a i ((r - 13760) / 64)) ((r - 13760) % 64)
  else if 20544 ≤ r ∧ r < 29504 then anfTab 6 21 (f3b i ((r - 16960) / 64)) ((r - 16960) % 64)
  else if 29568 ≤ r ∧ r < 29824 then anfTab 5 34 (f4 i ((r - 29568) / 32)) ((r - 29568) % 32)
  else 0

/-- The point's `Tanf`: entry `x` is offset `x % 32768` of prime `x / 32768`'s stride. -/
noncomputable def tanfR (x : Nat) : Nat := tanfAt (x / 32768) (x % 32768)

/-- the split width of a phase block: `w4 // 2 = 2` for the loop-4 bases, `w3 = 3` otherwise -/
def hOfR (base : Nat) : Nat := if 29568 ≤ base % 32768 then 2 else 3

/-- The point's `Tbar`: the transposed phase table over `tanfR`. -/
noncomputable def tbarR : Nat → Nat := tbarOf hOfR 8 tanfR

/-- offset `r` of prime `i`'s stride, as an entry of `tanfR` -/
theorem tanfR_stride (i r : Nat) (hr : r < 32768) : tanfR (i * 32768 + r) = tanfAt i r := by
  unfold tanfR
  rw [show (i * 32768 + r) / 32768 = i by omega, show (i * 32768 + r) % 32768 = r by omega]

theorem tab_L1 (i j : Nat) (hj : j < 214) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + j * 64 + s) = anfTab 6 31 (f1 i j) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 32768 + j * 64 + s = i * 32768 + (j * 64 + s) by omega, tanfR_stride i _ (by omega)]
  unfold tanfAt
  rw [ite_eq_left (show j * 64 + s < 13696 by omega), show (j * 64 + s) / 64 = j by omega,
    show (j * 64 + s) % 64 = s by omega]

theorem tab_L3c (i : Nat) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + 13696 + s) = anfTab 6 21 (f3c TR i) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 32768 + 13696 + s = i * 32768 + (13696 + s) by omega, tanfR_stride i _ (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (13696 + s < 13696) by omega),
    ite_eq_left (show 13696 ≤ 13696 + s ∧ 13696 + s < 13760 by omega),
    show 13696 + s - 13696 = s by omega]

theorem tab_L3a (i q : Nat) (h1 : 14 ≤ q) (h2 : q < 49) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + 13760 + q * 64 + s) = anfTab 6 21 (f3a i q) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 32768 + 13760 + q * 64 + s = i * 32768 + (13760 + q * 64 + s) by omega,
    tanfR_stride i _ (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (13760 + q * 64 + s < 13696) by omega),
    ite_eq_right (show ¬ (13696 ≤ 13760 + q * 64 + s ∧ 13760 + q * 64 + s < 13760) by omega),
    ite_eq_left (show 14656 ≤ 13760 + q * 64 + s ∧ 13760 + q * 64 + s < 16896 by omega),
    show (13760 + q * 64 + s - 13760) / 64 = q by omega,
    show (13760 + q * 64 + s - 13760) % 64 = s by omega]

theorem tab_L3b (i q : Nat) (h1 : 56 ≤ q) (h2 : q < 196) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + 16960 + q * 64 + s) = anfTab 6 21 (f3b i q) s := by
  intro s hs
  have hs' : s < 64 := by simpa using! hs
  rw [show i * 32768 + 16960 + q * 64 + s = i * 32768 + (16960 + q * 64 + s) by omega,
    tanfR_stride i _ (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (16960 + q * 64 + s < 13696) by omega),
    ite_eq_right (show ¬ (13696 ≤ 16960 + q * 64 + s ∧ 16960 + q * 64 + s < 13760) by omega),
    ite_eq_right (show ¬ (14656 ≤ 16960 + q * 64 + s ∧ 16960 + q * 64 + s < 16896) by omega),
    ite_eq_left (show 20544 ≤ 16960 + q * 64 + s ∧ 16960 + q * 64 + s < 29504 by omega),
    show (16960 + q * 64 + s - 16960) / 64 = q by omega,
    show (16960 + q * 64 + s - 16960) % 64 = s by omega]

theorem tab_L4 (i q : Nat) (h : q < 8) :
    ∀ s, s < 2 ^ 5 → tanfR (i * 32768 + 29568 + q * 32 + s) = anfTab 5 34 (f4 i q) s := by
  intro s hs
  have hs' : s < 32 := by simpa using! hs
  rw [show i * 32768 + 29568 + q * 32 + s = i * 32768 + (29568 + q * 32 + s) by omega,
    tanfR_stride i _ (by omega)]
  unfold tanfAt
  rw [ite_eq_right (show ¬ (29568 + q * 32 + s < 13696) by omega),
    ite_eq_right (show ¬ (13696 ≤ 29568 + q * 32 + s ∧ 29568 + q * 32 + s < 13760) by omega),
    ite_eq_right (show ¬ (14656 ≤ 29568 + q * 32 + s ∧ 29568 + q * 32 + s < 16896) by omega),
    ite_eq_right (show ¬ (20544 ≤ 29568 + q * 32 + s ∧ 29568 + q * 32 + s < 29504) by omega),
    ite_eq_left (show 29568 ≤ 29568 + q * 32 + s ∧ 29568 + q * 32 + s < 29824 by omega),
    show (29568 + q * 32 + s - 29568) / 32 = q by omega,
    show (29568 + q * 32 + s - 29568) % 32 = s by omega]

theorem hOfR_lo (base : Nat) (h : base % 32768 < 29568) : 2 ^ hOfR base = 8 := by
  unfold hOfR; rw [ite_eq_right (show ¬ (29568 ≤ base % 32768) by omega)]; rfl

theorem hOfR_hi (base : Nat) (h : 29568 ≤ base % 32768) : 2 ^ hOfR base = 4 := by
  unfold hOfR; rw [ite_eq_left h]; rfl

/-- The point's context: the point's variables, the constructed tables, the instance arrays,
and the record base at the program's declared width `q: top = 1686`. -/
noncomputable def pctx : Ctx := pointCtx params tanfR tbarR TR 1686

theorem pctx_rbase : pctx.recBase = 1686 := rfl

section vals
@[simp] theorem pv_P : pctx.lookupVar "P" = ((22658 : Nat) : ℂ) := rfl
@[simp] theorem pv_m : pctx.lookupVar "m" = ((1280 : Nat) : ℂ) := rfl
@[simp] theorem pv_mx : pctx.lookupVar "mx" = ((1152 : Nat) : ℂ) := rfl
@[simp] theorem pv_my : pctx.lookupVar "my" = ((128 : Nat) : ℂ) := rfl
@[simp] theorem pv_ell : pctx.lookupVar "ell" = ((20 : Nat) : ℂ) := rfl
@[simp] theorem pv_f : pctx.lookupVar "f" = ((33 : Nat) : ℂ) := rfl
@[simp] theorem pv_w1 : pctx.lookupVar "w1" = ((6 : Nat) : ℂ) := rfl
@[simp] theorem pv_W1 : pctx.lookupVar "W1" = ((214 : Nat) : ℂ) := rfl
@[simp] theorem pv_w3 : pctx.lookupVar "w3" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem pv_W3a : pctx.lookupVar "W3a" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pv_W3b : pctx.lookupVar "W3b" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pv_w4 : pctx.lookupVar "w4" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pv_W4 : pctx.lookupVar "W4" = ((4 : Nat) : ℂ) := rfl
@[simp] theorem pv_D : pctx.lookupVar "D" = ((31 : Nat) : ℂ) := rfl
@[simp] theorem pv_cl : pctx.lookupVar "cl" = ((20 : Nat) : ℂ) := rfl
@[simp] theorem pv_modN :
    pctx.lookupVar "modN" = ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ) := rfl
@[simp] theorem pv_baseG : pctx.lookupVar "baseG" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pv_baseH :
    pctx.lookupVar "baseH" = ((FormalRV.Shor.Witness.RSA2048Residue.baseH : Nat) : ℂ) := rfl
@[simp] theorem pv_ehLogD :
    pctx.lookupVar "ehLogD" = ((FormalRV.Shor.Witness.RSA2048.ehD : Nat) : ℂ) := rfl
@[simp] theorem pv_shT : pctx.lookupVar "shT" = ((2015 : Nat) : ℂ) := rfl
@[simp] theorem pv_trunc : pctx.lookupVar "trunc" = ((4753864465 : Nat) : ℂ) := rfl
@[simp] theorem pv_maskBits : pctx.lookupVar "maskBits" = ((28 : Nat) : ℂ) := rfl
@[simp] theorem pv_gradBits : pctx.lookupVar "gradBits" = ((25 : Nat) : ℂ) := rfl
@[simp] theorem pv_gradBase : pctx.lookupVar "gradBase" = ((1280 : Nat) : ℂ) := rfl
@[simp] theorem pv_expBase : pctx.lookupVar "expBase" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pv_dlogBase : pctx.lookupVar "dlogBase" = ((1280 : Nat) : ℂ) := rfl
@[simp] theorem pv_accBase : pctx.lookupVar "accBase" = ((1379 : Nat) : ℂ) := rfl
@[simp] theorem pv_resBase : pctx.lookupVar "resBase" = ((1484 : Nat) : ℂ) := rfl
@[simp] theorem pv_helpBase : pctx.lookupVar "helpBase" = ((1550 : Nat) : ℂ) := rfl
@[simp] theorem pv_addrBase : pctx.lookupVar "addrBase" = ((1616 : Nat) : ℂ) := rfl
@[simp] theorem pv_ppBase : pctx.lookupVar "ppBase" = ((1622 : Nat) : ℂ) := rfl
@[simp] theorem pv_top : pctx.lookupVar "top" = ((1686 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL1 : pctx.lookupVar "offL1" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3c : pctx.lookupVar "offL3c" = ((13696 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3b : pctx.lookupVar "offL3b" = ((16960 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3a : pctx.lookupVar "offL3a" = ((29504 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL4 : pctx.lookupVar "offL4" = ((29568 : Nat) : ℂ) := rfl
@[simp] theorem pv_primeStride : pctx.lookupVar "primeStride" = ((32768 : Nat) : ℂ) := rfl
@[simp] theorem pv_cb : pctx.lookupVar "cb" = ((1075987475 : Nat) : ℂ) := rfl
@[simp] theorem pv_recBase : pctx.lookupVar "recBase" = ((1076021113 : Nat) : ℂ) := rfl
@[simp] theorem pv_recTop : pctx.lookupVar "recTop" = ((1076859459 : Nat) : ℂ) := rfl
@[simp] theorem pv_dim : pctx.lookupVar "dim" = ((36893488148495962692 : Nat) : ℂ) := rfl

end vals

end FormalRV.Audit.AliceBob.Semantic.Validation
