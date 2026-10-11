/-
  FormalRV.Audit.Gidney2025.PaperPointTables — the RSA-2048 paper point of the generalized
  `Gidney2025.prog`: its context, its instance tables and the constructed lookup tables
  `Tanf`/`Tbar`.  The two table-law conjuncts (leaves 57 and 58) of the parsed top `requires` are
  proved at this context in `PaperPointTableLaws` (same namespace).

  §1  the point (`params`, the values of `Resource/Inputs/Instance/rsa2048.inputs` and of the
      specialization `Resource/Inputs/PaperMachine_q1M/spec.args` at `maskBits = 28`) and the
      instance tables `TR = ⟨primes, gens, dwT⟩` of the kernel-checked residue-system
      certificates `FormalRV.Shor.Witness.RSA2048Residue` (`dwT`: the window logarithms).
  §2  the block functions and the tables: every block at base `t` holds `anfTab a W f` for its
      function `f`, so the `.prog`'s `lookupVal` reads back `f` (`WitnessTables.anfFoldN_anfTab`);
      `tbarR` is the transposed table `tbarOf` over `tanfR`.  Regions inside prime `i`'s stride
      `i*32768`:
        L1  `[0, 13696)`      a = 6, W = 32   loop-1 windows `j < 214`
        L3c `[13696, 13760)`  a = 6, W = 22   `gpAt(i)^addr % pAt(i)`
        L3a `[14656, 16896)`  a = 6, W = 22   negated loop-3 windows `q = (u+2)*7 + k`
        L3b `[20544, 29504)`  a = 6, W = 22   the coherent pair's blocks `2*idx + cube`
        L4  `[31424, 31744)`  a = 5, W = 34   loop-4 contribution blocks `2*j + cube`
      and `0` elsewhere.  Leaf 58's top table is prime index `P = 21696`'s L1 region.  Then the
      context `pctx` and its values.

  Every per-prime fact (`2 ≤ p`, `p ≤ 2^21`) is the certificate theorem
  `RSA2048Residue.primes_bounds` at the bound index `i < 21696`; nothing is enumerated.  No `sorry`,
  no `axiom`, no `native_decide`; `decide +kernel` evaluates `N / 2^2015` once.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.WitnessTablesAt
import FormalRV.Shor.Witness.RSA2048Residue.Logs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.PaperPointTables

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
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues
  (windowContribution windowContribution_le lookup4_app_value modInv_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_self lv_withVar_ne ev_pow
  natCast_sub_of_le sv sl eIPS eEll1 eF1 ePAt eW3x2 eP16 eT eB1 eB2 holds_allLt holds_and
  val_negmod val_subsubmod val_modsub val_compl g_inv_lookup cL1 cL3c cL3a cL4a cL4t cL4b cT3c
  cL3bK cPle cRd cTb cL3bK2 cL58 leaf57_eq leaf58_eq)
open FormalRV.Shor.Witness.RSA2048Residue (primes gens dwT primes_bounds)

/-! ## §1  The point and the instance tables -/

/-- the residue-system primes (`0` past index `21696`) -/
def prR (n : Nat) : Nat := primes.getD n 0

/-- their primitive roots -/
def grR (n : Nat) : Nat := gens.getD n 0

/-- ★ the instance tables: `Pmod = primes`, `Gpr = gens`, `DLW = dwT` (one logarithm per prime,
loop-1 window and address) -/
noncomputable def TR : Tables := ⟨prR, grR, dwT⟩

/-- ★ every variable of the paper point: the instance `Resource/Inputs/Instance/rsa2048.inputs`
(`P`, `trunc = modN // 2^shT`, `shT = 2015`, `maskBits = 28`, `cb`, `recBase`, `recTop`, the table
offsets) and the specialization's widths and bases; `modN = RSA2048.N`,
`baseH = RSA2048Residue.baseH`, `ehLogD = RSA2048.ehD` (the literals are `PaperPointRequires`'s
`modN_value`, `baseH_value`, `ehLogD_value`). -/
def params : List (String × Nat) :=
  [ ("P", 21696), ("m", 1280), ("mx", 1152), ("my", 128), ("ell", 21), ("f", 33), ("w1", 6)
  , ("W1", 214), ("w3", 3), ("W3a", 7), ("W3b", 7), ("w4", 5), ("W4", 5), ("D", 32), ("cl", 21)
  , ("modN", FormalRV.Shor.Witness.RSA2048.N), ("baseG", 5)
  , ("baseH", FormalRV.Shor.Witness.RSA2048Residue.baseH)
  , ("ehLogD", FormalRV.Shor.Witness.RSA2048.ehD), ("shT", 2015), ("trunc", 4753864465)
  , ("maskBits", 28), ("gradBits", 32), ("gradBase", 1280), ("expBase", 0), ("dlogBase", 1280)
  , ("accBase", 1382), ("resBase", 1487), ("helpBase", 1556), ("addrBase", 1625)
  , ("ppBase", 1631), ("top", 1695), ("offL1", 0), ("offL3c", 13696), ("offL3b", 16960)
  , ("offL3a", 31360), ("offL4", 31424), ("primeStride", 32768), ("cb", 1055494466)
  , ("recBase", 1055537059), ("recTop", 1056339811)
    -- dim = recTop + 2 * 2^64 + 1: room above the record register for the lowered artifact's pool
    -- (2^64 sites, then 2^64 records; `PaperPointEndToEnd.paper_point_layout_satisfiable`). The
    -- parsed `requires` only bound `dim` from below; the resource inputs do not read it. With
    -- dim = recTop the layout premises of the paper-point theorems contradicted each other.
  , ("dim", 36893488148475443044) ]

theorem pr_bounds (i : Nat) (hi : i < 21696) :
    2 ≤ TR.pr i ∧ TR.pr i - 1 < 2 ^ 21 ∧ TR.pr i ≤ 2 ^ 21 := by
  show 2 ≤ prR i ∧ prR i - 1 < 2 ^ 21 ∧ prR i ≤ 2 ^ 21
  exact primes_bounds i hi

theorem pr_pos {i : Nat} (hi : i < 21696) : 0 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_one_lt {i : Nat} (hi : i < 21696) : 1 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_le22 {i : Nat} (hi : i < 21696) : TR.pr i ≤ 2 ^ 22 :=
  (pr_bounds i hi).2.2.trans (by norm_num)

theorem lt22 {x i : Nat} (hi : i < 21696) (h : x < TR.pr i) : x < 2 ^ 22 :=
  lt_of_lt_of_le h (pr_le22 hi)

/-- `modN // 2^shT` at the point: one kernel division of `N`. -/
theorem mtrunc_value : FormalRV.Shor.Witness.RSA2048.N / 2 ^ 2015 = 4753864465 := by
  decide +kernel

/-! ## §2  The block functions and the tables -/

/-- the `lookup3aVal(w3, i, j, k, addr)` value at `w3 = 3` -/
noncomputable def v3a (i j k a : Nat) : Nat :=
  ((a % 2 ^ 3 * 2 ^ (k * 3)) % TR.pr i * ((TR.gr i) ^ ((a / 2 ^ 3) * 2 ^ (j * 3)) % TR.pr i))
    % TR.pr i

/-- the `lookup3aInvVal(w3, i, j, k, addr)` value at `w3 = 3` -/
noncomputable def v3inv (i j k a : Nat) : Nat :=
  ((a % 2 ^ 3 * 2 ^ (k * 3)) % TR.pr i *
    (((TR.gr i) ^ (TR.pr i - 2) % TR.pr i) ^ ((a / 2 ^ 3) * 2 ^ (j * 3)) % TR.pr i)) % TR.pr i

/-- L1 block `j` of prime `i`: the `lookup1(P, mx, D, w1, i, j, ·)` entry, the window logarithm
of prime `i` minus that of prime `i - 1` -/
noncomputable def f1 (i j : Nat) : Nat → Nat := delta TR 21696 214 32 6 i j

/-- L3c block of prime `i`: `lookup3cVal(i, addr)` -/
noncomputable def f3c (i a : Nat) : Nat := TR.gr i ^ a % TR.pr i

/-- L3a block `q = j*7 + k`: the negated loop-3 window `(2^22 - (p - v) % p) % 2^22` -/
noncomputable def f3a (i q a : Nat) : Nat :=
  (2 ^ 22 - (TR.pr i - v3a i (q / 7) (q % 7) a) % TR.pr i) % 2 ^ 22

/-- the coherent pair's cube-1 word at `idx = t*14 + r`: the inverse window for `r < 7`, the
negated forward window `(p - v) % p` for `r ≥ 7` -/
noncomputable def f3b1 (i idx a : Nat) : Nat :=
  if idx % 14 < 7 then v3inv i (idx / 14) (idx % 14) a
  else (TR.pr i - v3a i (idx / 14) (idx % 14 - 7) a) % TR.pr i

/-- L3b block `q = 2*idx + cube`: cube 1 is `f3b1`, cube 0 its complement `(2^22 - (p - ·))` -/
noncomputable def f3b (i q a : Nat) : Nat :=
  if q % 2 = 1 then f3b1 i (q / 2) a else (2 ^ 22 - (TR.pr i - f3b1 i (q / 2) a)) % 2 ^ 22

/-- the `lookup4Val(w4, i, j, addr)` value at the point (`P = 21696`, `w4 = 5`, `shT = 2015`) -/
noncomputable def wc4 (i j a : Nat) : Nat :=
  windowContribution TR 21696 FormalRV.Shor.Witness.RSA2048.N 2015 5 i j a

theorem wc4_le (i j a : Nat) : wc4 i j a ≤ 4753864464 := by
  have h := windowContribution_le TR 21696 FormalRV.Shor.Witness.RSA2048.N 2015 5 i j a
  rw [mtrunc_value] at h
  unfold wc4; omega

/-- L4 block `q = 2*j + cube` of the truncated contribution `wc = lookup4Val(w4, i, j, addr)` -/
noncomputable def f4 (i q a : Nat) : Nat :=
  if q % 2 = 0 then
    (2 ^ 34 - (4753864465 - wc4 i (q / 2) a) % 4753864465) % 2 ^ 34
  else 2 ^ 34 - (4753864465 - (4753864465 - wc4 i (q / 2) a) % 4753864465)

theorem v3a_lt {i : Nat} (hi : i < 21696) (j k a : Nat) : v3a i j k a < TR.pr i :=
  Nat.mod_lt _ (pr_pos hi)

theorem v3inv_lt {i : Nat} (hi : i < 21696) (j k a : Nat) : v3inv i j k a < TR.pr i :=
  Nat.mod_lt _ (pr_pos hi)

theorem f3b1_lt {i : Nat} (hi : i < 21696) (idx a : Nat) : f3b1 i idx a < TR.pr i := by
  unfold f3b1
  split_ifs
  · exact v3inv_lt hi _ _ _
  · exact Nat.mod_lt _ (pr_pos hi)

theorem f3b_c1 (i idx a : Nat) : f3b i (2 * idx + 1) a = f3b1 i idx a := by
  unfold f3b
  rw [if_pos (show (2 * idx + 1) % 2 = 1 by omega), show (2 * idx + 1) / 2 = idx by omega]

theorem f3b_c0 (i idx a : Nat) :
    f3b i (2 * idx) a = (2 ^ 22 - (TR.pr i - f3b1 i idx a)) % 2 ^ 22 := by
  unfold f3b
  rw [if_neg (show ¬ (2 * idx % 2 = 1) by omega), show 2 * idx / 2 = idx by omega]

theorem f3b1_lo (i t r a : Nat) (hr : r < 7) : f3b1 i (t * 14 + r) a = v3inv i t r a := by
  unfold f3b1
  rw [if_pos (show (t * 14 + r) % 14 < 7 by omega), show (t * 14 + r) / 14 = t by omega,
    show (t * 14 + r) % 14 = r by omega]

theorem f3b1_hi (i t r a : Nat) (hr : r < 7) :
    f3b1 i (t * 14 + 7 + r) a = (TR.pr i - v3a i t r a) % TR.pr i := by
  unfold f3b1
  rw [if_neg (show ¬ ((t * 14 + 7 + r) % 14 < 7) by omega),
    show (t * 14 + 7 + r) / 14 = t by omega, show (t * 14 + 7 + r) % 14 - 7 = r by omega]

/-- ★ offset `r` of prime `i`'s stride: the ANF word of the block `r` falls in, or `0`. -/
noncomputable def tanfAt (i r : Nat) : Nat :=
  if r < 13696 then anfTab 6 32 (f1 i (r / 64)) (r % 64)
  else if 13696 ≤ r ∧ r < 13760 then anfTab 6 22 (f3c i) (r - 13696)
  else if 14656 ≤ r ∧ r < 16896 then anfTab 6 22 (f3a i ((r - 13760) / 64)) ((r - 13760) % 64)
  else if 20544 ≤ r ∧ r < 29504 then anfTab 6 22 (f3b i ((r - 16960) / 64)) ((r - 16960) % 64)
  else if 31424 ≤ r ∧ r < 31744 then anfTab 5 34 (f4 i ((r - 31424) / 32)) ((r - 31424) % 32)
  else 0

/-- ★ THE PAPER-POINT `Tanf`: entry `x` is offset `x % 32768` of prime `x / 32768`'s stride. -/
noncomputable def tanfR (x : Nat) : Nat := tanfAt (x / 32768) (x % 32768)

/-- the split width of a phase block: `w4 // 2 = 2` for the loop-4 bases, `w3 = 3` otherwise -/
def hOfR (base : Nat) : Nat := if 31424 ≤ base % 32768 then 2 else 3

/-- ★ THE PAPER-POINT `Tbar`: the transposed phase table over `tanfR`. -/
noncomputable def tbarR : Nat → Nat := tbarOf hOfR 8 tanfR

theorem tanfR_at (i r : Nat) (hr : r < 32768) : tanfR (i * 32768 + r) = tanfAt i r := by
  unfold tanfR
  rw [show (i * 32768 + r) / 32768 = i by omega, show (i * 32768 + r) % 32768 = r by omega]

theorem tab_L1 (i j : Nat) (hj : j < 214) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + j * 64 + s) = anfTab 6 32 (f1 i j) s := by
  intro s hs
  have hs' : s < 64 := by simpa using hs
  rw [show i * 32768 + j * 64 + s = i * 32768 + (j * 64 + s) by omega, tanfR_at i _ (by omega)]
  unfold tanfAt
  rw [if_pos (show j * 64 + s < 13696 by omega), show (j * 64 + s) / 64 = j by omega,
    show (j * 64 + s) % 64 = s by omega]

theorem tab_L3c (i : Nat) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + 13696 + s) = anfTab 6 22 (f3c i) s := by
  intro s hs
  have hs' : s < 64 := by simpa using hs
  rw [show i * 32768 + 13696 + s = i * 32768 + (13696 + s) by omega, tanfR_at i _ (by omega)]
  unfold tanfAt
  rw [if_neg (show ¬ (13696 + s < 13696) by omega),
    if_pos (show 13696 ≤ 13696 + s ∧ 13696 + s < 13760 by omega),
    show 13696 + s - 13696 = s by omega]

theorem tab_L3a (i q : Nat) (h1 : 14 ≤ q) (h2 : q < 49) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + 13760 + q * 64 + s) = anfTab 6 22 (f3a i q) s := by
  intro s hs
  have hs' : s < 64 := by simpa using hs
  rw [show i * 32768 + 13760 + q * 64 + s = i * 32768 + (13760 + q * 64 + s) by omega,
    tanfR_at i _ (by omega)]
  unfold tanfAt
  rw [if_neg (show ¬ (13760 + q * 64 + s < 13696) by omega),
    if_neg (show ¬ (13696 ≤ 13760 + q * 64 + s ∧ 13760 + q * 64 + s < 13760) by omega),
    if_pos (show 14656 ≤ 13760 + q * 64 + s ∧ 13760 + q * 64 + s < 16896 by omega),
    show (13760 + q * 64 + s - 13760) / 64 = q by omega,
    show (13760 + q * 64 + s - 13760) % 64 = s by omega]

theorem tab_L3b (i q : Nat) (h1 : 56 ≤ q) (h2 : q < 196) :
    ∀ s, s < 2 ^ 6 → tanfR (i * 32768 + 16960 + q * 64 + s) = anfTab 6 22 (f3b i q) s := by
  intro s hs
  have hs' : s < 64 := by simpa using hs
  rw [show i * 32768 + 16960 + q * 64 + s = i * 32768 + (16960 + q * 64 + s) by omega,
    tanfR_at i _ (by omega)]
  unfold tanfAt
  rw [if_neg (show ¬ (16960 + q * 64 + s < 13696) by omega),
    if_neg (show ¬ (13696 ≤ 16960 + q * 64 + s ∧ 16960 + q * 64 + s < 13760) by omega),
    if_neg (show ¬ (14656 ≤ 16960 + q * 64 + s ∧ 16960 + q * 64 + s < 16896) by omega),
    if_pos (show 20544 ≤ 16960 + q * 64 + s ∧ 16960 + q * 64 + s < 29504 by omega),
    show (16960 + q * 64 + s - 16960) / 64 = q by omega,
    show (16960 + q * 64 + s - 16960) % 64 = s by omega]

theorem tab_L4 (i q : Nat) (h : q < 10) :
    ∀ s, s < 2 ^ 5 → tanfR (i * 32768 + 31424 + q * 32 + s) = anfTab 5 34 (f4 i q) s := by
  intro s hs
  have hs' : s < 32 := by simpa using hs
  rw [show i * 32768 + 31424 + q * 32 + s = i * 32768 + (31424 + q * 32 + s) by omega,
    tanfR_at i _ (by omega)]
  unfold tanfAt
  rw [if_neg (show ¬ (31424 + q * 32 + s < 13696) by omega),
    if_neg (show ¬ (13696 ≤ 31424 + q * 32 + s ∧ 31424 + q * 32 + s < 13760) by omega),
    if_neg (show ¬ (14656 ≤ 31424 + q * 32 + s ∧ 31424 + q * 32 + s < 16896) by omega),
    if_neg (show ¬ (20544 ≤ 31424 + q * 32 + s ∧ 31424 + q * 32 + s < 29504) by omega),
    if_pos (show 31424 ≤ 31424 + q * 32 + s ∧ 31424 + q * 32 + s < 31744 by omega),
    show (31424 + q * 32 + s - 31424) / 32 = q by omega,
    show (31424 + q * 32 + s - 31424) % 32 = s by omega]

theorem hOfR_lo (base : Nat) (h : base % 32768 < 31424) : 2 ^ hOfR base = 8 := by
  unfold hOfR; rw [if_neg (show ¬ (31424 ≤ base % 32768) by omega)]; rfl

theorem hOfR_hi (base : Nat) (h : 31424 ≤ base % 32768) : 2 ^ hOfR base = 4 := by
  unfold hOfR; rw [if_pos h]; rfl

/-- ★ THE PAPER-POINT CONTEXT: the point's variables, the constructed tables, the instance
arrays, and the record base at the program's declared width `q: top = 1695`. -/
noncomputable def pctx : Ctx :=
  { vars := natEnv params
    arrs := [ ("Tanf", fun j => ((tanfR j : Nat) : ℂ)), ("Tbar", fun j => ((tbarR j : Nat) : ℂ))
            , ("Pmod", fun j => ((prR j : Nat) : ℂ)), ("Pm1", fun j => ((prR j - 1 : Nat) : ℂ))
            , ("Gpr", fun j => ((grR j : Nat) : ℂ)), ("DLW", fun j => ((dwT j : Nat) : ℂ)) ]
    rbase := 1695 }

theorem pctx_rbase : pctx.recBase = 1695 := rfl

section vals
@[simp] theorem pv_P : pctx.lookupVar "P" = ((21696 : Nat) : ℂ) := rfl
@[simp] theorem pv_m : pctx.lookupVar "m" = ((1280 : Nat) : ℂ) := rfl
@[simp] theorem pv_mx : pctx.lookupVar "mx" = ((1152 : Nat) : ℂ) := rfl
@[simp] theorem pv_my : pctx.lookupVar "my" = ((128 : Nat) : ℂ) := rfl
@[simp] theorem pv_ell : pctx.lookupVar "ell" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem pv_f : pctx.lookupVar "f" = ((33 : Nat) : ℂ) := rfl
@[simp] theorem pv_w1 : pctx.lookupVar "w1" = ((6 : Nat) : ℂ) := rfl
@[simp] theorem pv_W1 : pctx.lookupVar "W1" = ((214 : Nat) : ℂ) := rfl
@[simp] theorem pv_w3 : pctx.lookupVar "w3" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem pv_W3a : pctx.lookupVar "W3a" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pv_W3b : pctx.lookupVar "W3b" = ((7 : Nat) : ℂ) := rfl
@[simp] theorem pv_w4 : pctx.lookupVar "w4" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pv_W4 : pctx.lookupVar "W4" = ((5 : Nat) : ℂ) := rfl
@[simp] theorem pv_D : pctx.lookupVar "D" = ((32 : Nat) : ℂ) := rfl
@[simp] theorem pv_cl : pctx.lookupVar "cl" = ((21 : Nat) : ℂ) := rfl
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
@[simp] theorem pv_gradBits : pctx.lookupVar "gradBits" = ((32 : Nat) : ℂ) := rfl
@[simp] theorem pv_gradBase : pctx.lookupVar "gradBase" = ((1280 : Nat) : ℂ) := rfl
@[simp] theorem pv_expBase : pctx.lookupVar "expBase" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pv_dlogBase : pctx.lookupVar "dlogBase" = ((1280 : Nat) : ℂ) := rfl
@[simp] theorem pv_accBase : pctx.lookupVar "accBase" = ((1382 : Nat) : ℂ) := rfl
@[simp] theorem pv_resBase : pctx.lookupVar "resBase" = ((1487 : Nat) : ℂ) := rfl
@[simp] theorem pv_helpBase : pctx.lookupVar "helpBase" = ((1556 : Nat) : ℂ) := rfl
@[simp] theorem pv_addrBase : pctx.lookupVar "addrBase" = ((1625 : Nat) : ℂ) := rfl
@[simp] theorem pv_ppBase : pctx.lookupVar "ppBase" = ((1631 : Nat) : ℂ) := rfl
@[simp] theorem pv_top : pctx.lookupVar "top" = ((1695 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL1 : pctx.lookupVar "offL1" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3c : pctx.lookupVar "offL3c" = ((13696 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3b : pctx.lookupVar "offL3b" = ((16960 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL3a : pctx.lookupVar "offL3a" = ((31360 : Nat) : ℂ) := rfl
@[simp] theorem pv_offL4 : pctx.lookupVar "offL4" = ((31424 : Nat) : ℂ) := rfl
@[simp] theorem pv_primeStride : pctx.lookupVar "primeStride" = ((32768 : Nat) : ℂ) := rfl
@[simp] theorem pv_cb : pctx.lookupVar "cb" = ((1055494466 : Nat) : ℂ) := rfl
@[simp] theorem pv_recBase : pctx.lookupVar "recBase" = ((1055537059 : Nat) : ℂ) := rfl
@[simp] theorem pv_recTop : pctx.lookupVar "recTop" = ((1056339811 : Nat) : ℂ) := rfl
@[simp] theorem pv_dim : pctx.lookupVar "dim" = ((36893488148475443044 : Nat) : ℂ) := rfl

theorem pa_Tanf (j : Nat) : pctx.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx]
theorem pa_Tbar (j : Nat) : pctx.lookupArr "Tbar" j = ((tbarR j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx]
theorem pa_Pmod (j : Nat) : pctx.lookupArr "Pmod" j = ((TR.pr j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx, TR]
theorem pa_Pm1 (j : Nat) : pctx.lookupArr "Pm1" j = ((TR.pr j - 1 : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx, TR]
theorem pa_Gpr (j : Nat) : pctx.lookupArr "Gpr" j = ((TR.gr j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx, TR]
theorem pa_DLW (j : Nat) : pctx.lookupArr "DLW" j = ((TR.dw j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx, TR]

/-- ★ the paper-point context carries the instance tables `TR`
(`Pmod = primes`, `Gpr = gens`, `DLW = dwT`). -/
theorem tables_at : TR.At pctx := ⟨pa_Pmod, pa_Gpr, pa_DLW⟩
end vals

#verify_clean tables_at

end FormalRV.Audit.Gidney2025.PaperPointTables
