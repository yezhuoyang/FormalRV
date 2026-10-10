/-
  FormalRV.Audit.Gidney2025.PaperPointTables — the RSA-2048 paper point of the generalized
  `Gidney2025.prog`: its context, its instance tables, constructed lookup tables `Tanf`/`Tbar`,
  and the two table-law conjuncts (leaves 57 and 58) of the parsed top `requires` there.

  §1  the point (`params`, the values of `compiler/_scratch/g25-generalize-20261001/instance/
      point.json`) and the instance tables `TR = ⟨primes, gens, dgT, dhT⟩` of the kernel-checked
      residue-system certificates `FormalRV.Shor.Witness.RSA2048Residue`.
  §2  the block functions and the tables: every block at base `t` holds `anfTab a W f` for its
      function `f`, so the `.prog`'s `lookupVal` reads back `f` (`WitnessTables.anfFoldN_anfTab`);
      `tbarR` is the transposed table `tbarOf` over `tanfR`.  Regions inside prime `i`'s stride
      `i*32768`:
        L1  `[0, 13696)`      a = 6, W = 32   loop-1 windows `j < 214`
        L3c `[13696, 13760)`  a = 6, W = 22   `gpAt(i)^addr % pAt(i)`
        L3a `[14656, 16896)`  a = 6, W = 22   negated loop-3 windows `q = (u+2)*7 + k`
        L3b `[20544, 29504)`  a = 6, W = 22   the coherent pair's blocks `2*idx + cube`
        L4  `[31424, 31744)`  a = 5, W = 34   loop-4 contribution blocks `2*j + cube`
      and `0` elsewhere.  Leaf 58's top table is prime index `P = 21640`'s L1 region.
  §3  the evaluator `evp` and the value lemmas at fuel `F + 44000`.
  §4  one lemma per clause of leaf 57, symbolic in every bound variable; the two leaves.

  The clause shapes (`cL1`, …, `cL58`, `leaf57_eq`, `leaf58_eq`) are the parsed syntax, shared with
  `WitnessTablesAt`.  Every per-prime fact (`2 ≤ p`, `p ≤ 2^21`) is the certificate theorem
  `RSA2048Residue.primes_bounds` at the bound index `i < 21640`; nothing is enumerated.  No `sorry`,
  no `axiom`, no `native_decide`; `decide` only discharges string-literal name disequalities inside
  `evp`, and `decide +kernel` evaluates `N / 2^2032` once.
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
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (lookupSum lookup1_app_value)
open FormalRV.Audit.Gidney2025.HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open FormalRV.Audit.Gidney2025.HoareContributionValues
  (windowContribution windowContribution_le lookup4_app_value modInv_app_value)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (lv_withVar_self lv_withVar_ne ev_pow
  natCast_sub_of_le sv sl eIPS eEll1 eF1 ePAt eW3x2 eP16 eT eB1 eB2 holds_allLt holds_and
  val_negmod val_subsubmod val_modsub val_compl g_inv_lookup cL1 cL3c cL3a cL4a cL4t cL4b cT3c
  cL3bK cPle cRd cTb cL3bK2 cL58 leaf57_eq leaf58_eq)
open FormalRV.Shor.Witness.RSA2048Residue (primes gens dgT dhT primes_bounds)

/-! ## §1  The point and the instance tables -/

/-- the residue-system primes (`0` past index `21640`) -/
def prR (n : Nat) : Nat := primes.getD n 0

/-- their primitive roots -/
def grR (n : Nat) : Nat := gens.getD n 0

/-- ★ the instance tables: `Pmod = primes`, `Gpr = gens`, `DLG = dgT`, `DLH = dhT` -/
noncomputable def TR : Tables := ⟨prR, grR, dgT, dhT⟩

/-- ★ every variable of the paper point, `point.json` verbatim; `modN = RSA2048.N`,
`baseH = RSA2048Residue.baseH`, `ehLogD = RSA2048.ehD` (the literals are `PaperPointRequires`'s
`modN_value`, `baseH_value`, `ehLogD_value`). -/
def params : List (String × Nat) :=
  [ ("P", 21640), ("m", 1280), ("mx", 1152), ("my", 128), ("ell", 21), ("f", 33), ("w1", 6)
  , ("W1", 214), ("w3", 3), ("W3a", 7), ("W3b", 7), ("w4", 5), ("W4", 5), ("D", 32), ("cl", 21)
  , ("modN", FormalRV.Shor.Witness.RSA2048.N), ("baseG", 5)
  , ("baseH", FormalRV.Shor.Witness.RSA2048Residue.baseH)
  , ("ehLogD", FormalRV.Shor.Witness.RSA2048.ehD), ("shT", 2032), ("trunc", 8589934592)
  , ("maskBits", 26), ("gradBits", 32), ("gradBase", 1280), ("expBase", 0), ("dlogBase", 1280)
  , ("accBase", 1382), ("resBase", 1487), ("helpBase", 1556), ("addrBase", 1625)
  , ("ppBase", 1631), ("top", 1695), ("offL1", 0), ("offL3c", 13696), ("offL3b", 16960)
  , ("offL3a", 31360), ("offL4", 31424), ("primeStride", 32768), ("cb", 1052770178)
  , ("recBase", 1052812771), ("recTop", 1053613451)
    -- dim = recTop + 2 * 2^64 + 1: room above the record register for the lowered artifact's pool
    -- (2^64 sites, then 2^64 records; `PaperPointEndToEnd.paper_point_layout_satisfiable`). The
    -- parsed `requires` only bound `dim` from below; the resource inputs do not read it. With
    -- dim = recTop the layout premises of the paper-point theorems contradicted each other.
  , ("dim", 36893488148472716684) ]

theorem pr_bounds (i : Nat) (hi : i < 21640) :
    2 ≤ TR.pr i ∧ TR.pr i - 1 < 2 ^ 21 ∧ TR.pr i ≤ 2 ^ 21 := by
  show 2 ≤ prR i ∧ prR i - 1 < 2 ^ 21 ∧ prR i ≤ 2 ^ 21
  exact primes_bounds i hi

theorem pr_pos {i : Nat} (hi : i < 21640) : 0 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_one_lt {i : Nat} (hi : i < 21640) : 1 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

theorem pr_le22 {i : Nat} (hi : i < 21640) : TR.pr i ≤ 2 ^ 22 :=
  (pr_bounds i hi).2.2.trans (by norm_num)

theorem lt22 {x i : Nat} (hi : i < 21640) (h : x < TR.pr i) : x < 2 ^ 22 :=
  lt_of_lt_of_le h (pr_le22 hi)

/-- `modN // 2^shT` at the point: one kernel division of `N`. -/
theorem mtrunc_value : FormalRV.Shor.Witness.RSA2048.N / 2 ^ 2032 = 36269 := by decide +kernel

/-! ## §2  The block functions and the tables -/

/-- the `lookup3aVal(w3, i, j, k, addr)` value at `w3 = 3` -/
noncomputable def v3a (i j k a : Nat) : Nat :=
  ((a % 2 ^ 3 * 2 ^ (k * 3)) % TR.pr i * ((TR.gr i) ^ ((a / 2 ^ 3) * 2 ^ (j * 3)) % TR.pr i))
    % TR.pr i

/-- the `lookup3aInvVal(w3, i, j, k, addr)` value at `w3 = 3` -/
noncomputable def v3inv (i j k a : Nat) : Nat :=
  ((a % 2 ^ 3 * 2 ^ (k * 3)) % TR.pr i *
    (((TR.gr i) ^ (TR.pr i - 2) % TR.pr i) ^ ((a / 2 ^ 3) * 2 ^ (j * 3)) % TR.pr i)) % TR.pr i

/-- L1 block `j` of prime `i`: the `lookup1(P, mx, D, w1, i, j, ·)` sum -/
noncomputable def f1 (i j : Nat) : Nat → Nat := lookupSum TR 6 21640 1152 128 32 6 i j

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

/-- the `lookup4Val(w4, i, j, addr)` value at the point (`P = 21640`, `w4 = 5`, `shT = 2032`) -/
noncomputable def wc4 (i j a : Nat) : Nat :=
  windowContribution TR 21640 FormalRV.Shor.Witness.RSA2048.N 2032 5 i j a

theorem wc4_le (i j a : Nat) : wc4 i j a ≤ 36268 := by
  have h := windowContribution_le TR 21640 FormalRV.Shor.Witness.RSA2048.N 2032 5 i j a
  rw [mtrunc_value] at h
  unfold wc4; omega

/-- L4 block `q = 2*j + cube` of the truncated contribution `wc = lookup4Val(w4, i, j, addr)` -/
noncomputable def f4 (i q a : Nat) : Nat :=
  if q % 2 = 0 then
    (2 ^ 34 - (8589934592 - wc4 i (q / 2) a) % 8589934592) % 2 ^ 34
  else 2 ^ 34 - (8589934592 - (8589934592 - wc4 i (q / 2) a) % 8589934592)

theorem v3a_lt {i : Nat} (hi : i < 21640) (j k a : Nat) : v3a i j k a < TR.pr i :=
  Nat.mod_lt _ (pr_pos hi)

theorem v3inv_lt {i : Nat} (hi : i < 21640) (j k a : Nat) : v3inv i j k a < TR.pr i :=
  Nat.mod_lt _ (pr_pos hi)

theorem f3b1_lt {i : Nat} (hi : i < 21640) (idx a : Nat) : f3b1 i idx a < TR.pr i := by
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
            , ("Gpr", fun j => ((grR j : Nat) : ℂ)), ("DLG", fun j => ((dgT j : Nat) : ℂ))
            , ("DLH", fun j => ((dhT j : Nat) : ℂ)) ]
    rbase := 1695 }

theorem pctx_rbase : pctx.recBase = 1695 := rfl

section vals
@[simp] theorem pv_P : pctx.lookupVar "P" = ((21640 : Nat) : ℂ) := rfl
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
@[simp] theorem pv_shT : pctx.lookupVar "shT" = ((2032 : Nat) : ℂ) := rfl
@[simp] theorem pv_trunc : pctx.lookupVar "trunc" = ((8589934592 : Nat) : ℂ) := rfl
@[simp] theorem pv_maskBits : pctx.lookupVar "maskBits" = ((26 : Nat) : ℂ) := rfl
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
@[simp] theorem pv_cb : pctx.lookupVar "cb" = ((1052770178 : Nat) : ℂ) := rfl
@[simp] theorem pv_recBase : pctx.lookupVar "recBase" = ((1052812771 : Nat) : ℂ) := rfl
@[simp] theorem pv_recTop : pctx.lookupVar "recTop" = ((1053613451 : Nat) : ℂ) := rfl
@[simp] theorem pv_dim : pctx.lookupVar "dim" = ((36893488148472716684 : Nat) : ℂ) := rfl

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
theorem pa_DLG (j : Nat) : pctx.lookupArr "DLG" j = ((TR.dg j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx, TR]
theorem pa_DLH (j : Nat) : pctx.lookupArr "DLH" j = ((TR.dh j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, pctx, TR]

/-- ★ the paper-point context carries the instance tables `TR`
(`Pmod = primes`, `Gpr = gens`, `DLG = dgT`, `DLH = dhT`). -/
theorem tables_at : TR.At pctx := ⟨pa_Pmod, pa_Gpr, pa_DLG, pa_DLH⟩
end vals

/-! ## §3  The evaluator and the value lemmas at fuel `F + 44000` -/

/-- ★ evaluate a fuel-free arithmetic `SExpr` in a paper-point context to a natural number: every
subtraction is discharged as a natural one by `omega`, then the two sides compare in `ℕ`. -/
macro "evp" : tactic => `(tactic| (simp (disch := first | omega | decide) only [evalF_add_any,
    evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any, ev_pow, evalF_fdiv_any,
    lv_withVar_self, lv_withVar_ne, sv, sl,
    pv_P, pv_W1, pv_w1, pv_D, pv_w3, pv_W3a, pv_W3b, pv_ell, pv_w4, pv_W4, pv_f,
    pv_trunc, pv_primeStride, pv_offL1, pv_offL3b, pv_offL3c, pv_offL4, pv_mx, pv_my, pv_cl,
    toI_natCast, zpow_natCast, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow, natCast_sub_of_le,
    Nat.cast_inj, Nat.cast_eq_zero, ← Int.ofNat_fdiv, Int.cast_natCast, eIPS, eEll1, eF1, eW3x2,
    eP16, eT, eB1, eB2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv,
    Nat.reducePow, Nat.reduceEqDiff, reduceIte] <;> omega))

/-- the paper-point contexts carry the paper-point tables -/
structure Good (c : Ctx) : Prop where
  tanf : ∀ j, c.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ)
  tbar : ∀ j, c.lookupArr "Tbar" j = ((tbarR j : Nat) : ℂ)
  tab : TR.At c

theorem good0 : Good pctx := ⟨pa_Tanf, pa_Tbar, tables_at⟩

theorem Good.wv {c : Ctx} (h : Good c) (s : String) (x : ℂ) : Good (c.withVar s x) :=
  ⟨h.tanf, h.tbar, h.tab⟩

theorem fuelL1 : anfFuel 6 32 (2 ^ 6) + 2 ≤ 44000 := by unfold anfFuel; norm_num
theorem fuelL3 : anfFuel 6 22 (2 ^ 6) + 2 ≤ 44000 := by unfold anfFuel; norm_num
theorem fuelL4 : anfFuel 5 34 (2 ^ 5) + 2 ≤ 44000 := by unfold anfFuel; norm_num

/-- ★ a `lookupVal` over a block holding `anfTab a W g` reads back `g addr % 2^W`. -/
theorem lv_read (F : Nat) (c : Ctx) (harr : ∀ j, c.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ))
    (a W tOff addr : Nat) (g : Nat → Nat) (hF : anfFuel a W (2 ^ a) + 2 ≤ 44000)
    (htab : ∀ s, s < 2 ^ a → tanfR (tOff + s) = anfTab a W g s) (haddr : addr < 2 ^ a)
    (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = (a : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = (W : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = (tOff : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (addr : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((g addr % 2 ^ W : Nat) : ℂ) := by
  obtain ⟨G, hG⟩ : ∃ G, F + 44000 = G + anfFuel a W (2 ^ a) + 2 :=
    ⟨F + 44000 - (anfFuel a W (2 ^ a) + 2), by omega⟩
  rw [hG, lookupVal_value_at tanfR a W tOff addr G c harr Ae We Te ADe hA hW hT hAD,
    anfFoldN_anfTab tanfR a W tOff g htab addr haddr]

theorem pAt_K (F : Nat) (c : Ctx) (hc : Good c) (iE : SExpr) (i : Nat)
    (hi : ∀ f, SExpr.evalF gDefs f c iE = (i : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "pAt" [iE]) = ((TR.pr i : Nat) : ℂ) := by
  have h := pAt_app_value (F + 43998) c iE i (hi _) TR.pr hc.tab.1
  rwa [show F + 43998 + 2 = F + 44000 by omega] at h

theorem lookup1_K (F : Nat) (c : Ctx) (hc : Good c) (P M D W I J A : SExpr)
    (p mx my d i j a : Nat)
    (hmx : c.lookupVar "mx" = (mx : ℂ)) (hmy : c.lookupVar "my" = (my : ℂ))
    (hP : ∀ f, SExpr.evalF gDefs f c P = (p : ℂ)) (hM : ∀ f, SExpr.evalF gDefs f c M = (mx : ℂ))
    (hD : ∀ f, SExpr.evalF gDefs f c D = (d : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((6 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup1" [P, M, D, W, I, J, A])
      = ((lookupSum TR 6 p mx my d 6 i j a % 2 ^ d : Nat) : ℂ) := by
  have h := lookup1_app_value (F + 43987) c P M D W I J A p mx d 6 i j a TR hc.tab my
    hmx hmy (hP _) (hM _) (hD _) (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 43987 + 6 + 7 = F + 44000 by omega] at h

theorem lookup3c_K (F : Nat) (c : Ctx) (hc : Good c) (I A : SExpr) (i a : Nat)
    (hp : 1 < TR.pr i)
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup3cVal" [I, A]) = ((f3c i a : Nat) : ℂ) := by
  have h := lookup3c_app_value (F + 43996) c I A i a (hI _) (hA _) TR hc.tab hp
  rw [show F + 43996 + 4 = F + 44000 by omega] at h
  exact h

theorem lookup3a_K (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup3aVal" [W, I, J, K, A])
      = ((v3a i j k a : Nat) : ℂ) := by
  have h := lookup3a_app_value (F + 43996) c W I J K A 3 i j k a (hW _) (hI _) (hJ _) (hK _)
    (hA _) TR hc.tab hp
  rw [show F + 43996 + 4 = F + 44000 by omega] at h
  exact h

/-- `lookup3aInvVal` over `gDefs` (as `WitnessTablesAt.lookup3aInv_gval`, at the paper tables). -/
theorem lookup3aInv_gval (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (w i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hw : SExpr.evalF gDefs (F + 5) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + 5) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + 5) c J = (j : ℂ))
    (hk : SExpr.evalF gDefs (F + 5) c K = (k : ℂ))
    (ha : SExpr.evalF gDefs (F + 5) c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 6) c (.app "lookup3aInvVal" [W, I, J, K, A]) =
      (((a % 2 ^ w * 2 ^ (k * w)) % TR.pr i *
        (((TR.gr i) ^ (TR.pr i - 2) % TR.pr i) ^ ((a / 2 ^ w) * 2 ^ (j * w)) % TR.pr i)) %
          TR.pr i : Nat) := by
  rw [evalF_app_any gDefs (F + 5) c "lookup3aInvVal" "lookup3aInvVal" [W, I, J, K, A] _
    g_inv_lookup]
  simp only [List.map_cons, List.map_nil, hw, hi, hj, hk, ha]
  let cc : Ctx := { c with vars := [("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("k", (k : ℂ)), ("addr", (a : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 5) cc _ = _
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "pAt" [.var "i"]) =
      ((TR.pr i : Nat) : ℂ) := pAt_app_value f cc (.var "i") i (vi _) TR.pr hc.tab.1
  have vg (f : Nat) : SExpr.evalF gDefs (f + 2) cc (.app "gpAt" [.var "i"]) =
      ((TR.gr i : Nat) : ℂ) := gpAt_app_value f cc (.var "i") i (vi _) TR.gr hc.tab.2.1
  have vtw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.var "wW") 2 w
    (valN_lit _ _ _ _) (vw f)
  have vkw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "k") (.var "wW"))
    2 (k * w) (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _ (vk f) (vw f))
  have vjw (f : Nat) := valN_pow gDefs f cc (.lit 2) (.mul (.var "j") (.var "wW"))
    2 (j * w) (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _ (vj f) (vw f))
  have vinv := modInv_app_value (F + 2) cc _ _ (TR.gr i) (TR.pr i) (vg (F + 1)) (vp (F + 1)) hp
  have vsh : SExpr.evalF gDefs (F + 4) cc (.shr (.var "addr") (.var "wW")) =
      ((a / 2 ^ w : Nat) : ℂ) :=
    valN_shr gDefs (F + 4) cc _ _ _ _ (va _) (vw _)
  have vpow := powMod_app_value (F + 4) cc _ _ _ ((TR.gr i) ^ (TR.pr i - 2) % TR.pr i)
    ((a / 2 ^ w) * 2 ^ (j * w)) (TR.pr i) vinv
    (valN_mul _ _ _ _ _ _ _ vsh (vjw _)) (vp (F + 2)) hp
  exact valN_mod _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
    (valN_mul _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (va _) (vtw _) (Nat.two_pow_pos _))
      (vkw _)) (vp (F + 3)) (by omega)) vpow) (vp (F + 3)) (by omega)

theorem lookup3aInv_K (F : Nat) (c : Ctx) (hc : Good c) (W I J K A : SExpr) (i j k a : Nat)
    (hp : 1 < TR.pr i)
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((3 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hK : ∀ f, SExpr.evalF gDefs f c K = (k : ℂ)) (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup3aInvVal" [W, I, J, K, A])
      = ((v3inv i j k a : Nat) : ℂ) := by
  have h := lookup3aInv_gval (F + 43994) c hc W I J K A 3 i j k a hp (hW _) (hI _) (hJ _)
    (hK _) (hA _)
  rw [show F + 43994 + 6 = F + 44000 by omega] at h
  exact h

theorem lookup4_K (F : Nat) (c : Ctx) (hc : Good c) (W I J A : SExpr) (i j a : Nat)
    (hP : c.lookupVar "P" = ((21640 : Nat) : ℂ))
    (hN : c.lookupVar "modN" = ((FormalRV.Shor.Witness.RSA2048.N : Nat) : ℂ))
    (ht : c.lookupVar "shT" = ((2032 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c W = ((5 : Nat) : ℂ))
    (hI : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ)) (hJ : ∀ f, SExpr.evalF gDefs f c J = (j : ℂ))
    (hA : ∀ f, SExpr.evalF gDefs f c A = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookup4Val" [W, I, J, A])
      = ((wc4 i j a : Nat) : ℂ) := by
  have h := lookup4_app_value (F + 43990) c W I J A 5 i j a TR hc.tab 21640
    FormalRV.Shor.Witness.RSA2048.N 2032 hP hN ht (hW _) (hI _) (hJ _) (hA _)
  rwa [show F + 43990 + 5 + 5 = F + 44000 by omega] at h

/-- ★ the transposed-table bit law at a block `base` whose split multiplier is `m = 2^h`. -/
theorem bit_law (F : Nat) (c : Ctx) (hc : Good c) (TbE TaE bE mHE : SExpr)
    (base b mL mH m : Nat) (hm : 2 ^ hOfR base = m) (hmL : mL < m)
    (hr : b * m + mL < 4096) (hmH : mH < 8)
    (hTb : ∀ f, SExpr.evalF gDefs f c TbE = ((base * 4096 + b * m + mL : Nat) : ℂ))
    (hTa : ∀ f, SExpr.evalF gDefs f c TaE = ((base + mL + m * mH : Nat) : ℂ))
    (hb : ∀ f, SExpr.evalF gDefs f c bE = (b : ℂ))
    (hmHE : ∀ f, SExpr.evalF gDefs f c mHE = (mH : ℂ)) :
    SProp'.holds gDefs (F + 44000) c
      (.cmp .eq (.app "bit" [.idx "Tbar" TbE, mHE]) (.app "bit" [.idx "Tanf" TaE, bE])) := by
  have h1 : ∀ f, SExpr.evalF gDefs f c (.idx "Tbar" TbE)
      = ((tbarR (base * 4096 + b * m + mL) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTb, toN_cast]; exact hc.tbar _
  have h2 : ∀ f, SExpr.evalF gDefs f c (.idx "Tanf" TaE)
      = ((tanfR (base + mL + m * mH) : Nat) : ℂ) := by
    intro f; rw [evalF_idx_any, hTa, toN_cast]; exact hc.tanf _
  have hlaw := tbarOf_bitN hOfR 8 tanfR base b mL mH (by rw [hm]; exact hmL)
    (by rw [hm]; exact hr) hmH
  rw [hm] at hlaw
  apply holds_eq _ _ _ _ _ (bitN (tbarR (base * 4096 + b * m + mL)) mH)
    (bitN (tanfR (base + mL + m * mH)) b)
  · rw [show F + 44000 = F + 43999 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 43999) c _ _ _ _ (h1 _) (hmHE _)
  · rw [show F + 44000 = F + 43999 + 1 by omega]
    exact bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (F + 43999) c _ _ _ _ (h2 _) (hb _)
  · exact hlaw

/-! ## §4  The clauses, one lemma each, and the two leaves -/

theorem cL1_holds (F i : Nat) : SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL1 := by
  refine holds_allLt _ _ _ _ _ _ 214 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 i j a % 2 ^ 32)
    (lookupSum TR 6 21640 1152 128 32 6 i j a % 2 ^ 32)
  · exact lv_read F _ hc.tanf 6 32 (i * 32768 + j * 64) a (f1 i j) fuelL1 (tab_L1 i j hj)
      (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 21640 1152 128 32 i j a rfl rfl (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · rfl

theorem cL58_holds (F : Nat) : SProp'.holds gDefs (F + 44000) pctx cL58 := by
  refine holds_allLt _ _ _ _ _ _ 214 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ := (good0.wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f1 21640 j a % 2 ^ 32)
    (lookupSum TR 6 21640 1152 128 32 6 21640 j a % 2 ^ 32)
  · exact lv_read F _ hc.tanf 6 32 (21640 * 32768 + j * 64) a (f1 21640 j) fuelL1
      (tab_L1 21640 j hj) (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp)
      (fun f => by evp) (fun f => by evp)
  · exact lookup1_K F _ hc _ _ _ _ _ _ _ 21640 1152 128 32 21640 j a rfl rfl (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · rfl

theorem cL3c_holds (F i : Nat) (hi : i < 21640) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL3c := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ := (good0.wv "i" (i : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3c i a % 2 ^ 22) (f3c i a)
  · exact lv_read F _ hc.tanf 6 22 (i * 32768 + 13696) a (f3c i) fuelL3 (tab_L3c i)
      (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp)
      (fun f => by evp)
  · exact lookup3c_K F _ hc _ _ i a (pr_one_lt hi) (fun f => by evp) (fun f => by evp)
  · exact Nat.mod_eq_of_lt (lt22 hi (Nat.mod_lt _ (pr_pos hi)))

theorem cL3a_holds (F i : Nat) (hi : i < 21640) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL3a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun u hu => ?_)
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u" (u : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  apply holds_eq _ _ _ _ _ (f3a i ((u + 2) * 7 + k) a % 2 ^ 22)
    ((2 ^ 22 - (TR.pr i - v3a i (u + 2) k a) % TR.pr i) % 2 ^ 22)
  · exact lv_read F _ hc.tanf 6 22 (i * 32768 + 13760 + ((u + 2) * 7 + k) * 64) a
      (f3a i ((u + 2) * 7 + k)) fuelL3 (tab_L3a i _ (by omega) (by omega)) (by simpa using ha)
      _ _ _ _ (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
  · exact val_negmod _ _ _ _ _ 22 (TR.pr i) (v3a i (u + 2) k a) (by evp)
      (pAt_K F _ hc _ i (fun f => by evp))
      (lookup3a_K F _ hc _ _ _ _ _ i (u + 2) k a (pr_one_lt hi) (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp))
      (pr_pos hi) (pr_le22 hi) (v3a_lt hi _ _ _).le
  · unfold f3a
    rw [show ((u + 2) * 7 + k) / 7 = u + 2 by omega, show ((u + 2) * 7 + k) % 7 = k by omega,
      Nat.mod_mod]

theorem cL4a_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL4a := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evp) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 36268 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j) a % 2 ^ 34)
    ((2 ^ 34 - (8589934592 - wc4 i j a) % 8589934592) % 2 ^ 34)
  · exact lv_read F _ hc.tanf 5 34 (i * 32768 + 31424 + (2 * j) * 32) a (f4 i (2 * j)) fuelL4
      (tab_L4 i _ (by omega)) (by simpa using ha) _ _ _ _ (fun f => by evp) (fun f => by evp)
      (fun f => by evp) (fun f => by evp)
  · exact val_negmod _ _ _ _ _ 34 8589934592 (wc4 i j a) (by evp) (by evp)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evp) (fun f => by evp)
        (fun f => by evp) (fun f => by evp))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_pos (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega, Nat.mod_mod]

theorem cL4b_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL4b := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 32 (by evp) (fun a ha => ?_)
  have hc : Good _ := ((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "addr" (a : ℂ)
  have hw : wc4 i j a ≤ 36268 := wc4_le i j a
  apply holds_eq _ _ _ _ _ (f4 i (2 * j + 1) a % 2 ^ 34)
    (2 ^ 34 - (8589934592 - (8589934592 - wc4 i j a) % 8589934592))
  · exact lv_read F _ hc.tanf 5 34 (i * 32768 + 31424 + (2 * j + 1) * 32) a (f4 i (2 * j + 1))
      fuelL4 (tab_L4 i _ (by omega)) (by simpa using ha) _ _ _ _ (fun f => by evp)
      (fun f => by evp) (fun f => by evp) (fun f => by evp)
  · exact val_subsubmod _ _ _ _ _ 34 8589934592 (wc4 i j a) (by evp) (by evp)
      (lookup4_K F _ hc _ _ _ _ i j a rfl rfl rfl (fun f => by evp) (fun f => by evp)
        (fun f => by evp) (fun f => by evp))
      (by norm_num) (by norm_num) (by omega)
  · unfold f4
    rw [if_neg (show ¬ ((2 * j + 1) % 2 = 0) by omega), show (2 * j + 1) / 2 = j by omega]
    have hm : (8589934592 - wc4 i j a) % 8589934592 < 8589934592 :=
      Nat.mod_lt _ (by norm_num)
    apply Nat.mod_eq_of_lt
    rw [show (2 : Nat) ^ 34 = 17179869184 by norm_num]
    omega

theorem cL4t_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cL4t := by
  refine holds_allLt _ _ _ _ _ _ 5 (by evp) (fun j hj => ?_)
  refine holds_allLt _ _ _ _ _ _ 2 (by evp) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 34 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 4 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : Good _ := (((((good0.wv "i" (i : ℂ)).wv "j" (j : ℂ)).wv "cube" (cube : ℂ)).wv
    "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 31424 + j * 64 + cube * 32) b mL mH 4
    (hOfR_hi _ (by omega)) hmL (by omega) hmH (fun f => by evp) (fun f => by evp)
    (fun f => by evp) (fun f => by evp)

theorem cT3c_holds (F i : Nat) :
    SProp'.holds gDefs (F + 44000) (pctx.withVar "i" (i : ℂ)) cT3c := by
  refine holds_allLt _ _ _ _ _ _ 22 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 13696) b mL mH 8 (hOfR_lo _ (by omega)) hmL
    (by omega) hmH (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)

/-- the coherent pair's cube-1 block at `idx` reads back `f3b1`. -/
theorem read3b1 (F : Nat) (c : Ctx) (hc : Good c) (i idx a : Nat) (hi : i < 21640)
    (h1 : 28 ≤ idx) (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((22 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 32768 + 16960 + (2 * idx + 1) * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = ((f3b1 i idx a : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 22 _ a (f3b i (2 * idx + 1)) fuelL3
    (tab_L3b i _ (by omega) (by omega)) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c1, Nat.mod_eq_of_lt (lt22 hi (f3b1_lt hi idx a))] at h

/-- the coherent pair's cube-0 block at `idx` reads back the complement of `f3b1`. -/
theorem read3b0 (F : Nat) (c : Ctx) (hc : Good c) (i idx a : Nat) (h1 : 28 ≤ idx)
    (h2 : idx < 98) (ha : a < 64) (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = ((6 : Nat) : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = ((22 : Nat) : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = ((i * 32768 + 16960 + 2 * idx * 64 : Nat) : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (a : ℂ)) :
    SExpr.evalF gDefs (F + 44000) c (.app "lookupVal" [Ae, We, Te, ADe])
      = (((2 ^ 22 - (TR.pr i - f3b1 i idx a)) % 2 ^ 22 : Nat) : ℂ) := by
  have h := lv_read F c hc.tanf 6 22 _ a (f3b i (2 * idx)) fuelL3
    (tab_L3b i _ (by omega) (by omega)) (by simpa using ha) Ae We Te ADe hA hW hT hAD
  rwa [f3b_c0, Nat.mod_mod] at h

theorem cL3bK_holds (F i u2 : Nat) (hi : i < 21640) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 44000) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)) cL3bK := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k hk => ?_)
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k" (k : ℂ)).wv "addr" (a : ℂ)
  refine holds_and ?_ ?_
  · apply holds_eq _ _ _ _ _ (f3b1 i ((6 - u2) * 14 + k) a) (v3inv i (6 - u2) k a)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact lookup3aInv_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact f3b1_lo i _ k a hk
  · apply holds_eq _ _ _ _ _ (f3b1 i ((6 - u2) * 14 + 7 + k) a)
      ((TR.pr i - v3a i (6 - u2) k a) % TR.pr i)
    · exact read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (fun f => by evp) (fun f => by evp)
    · exact val_modsub _ _ _ _ (TR.pr i) (v3a i (6 - u2) k a)
        (pAt_K F _ hc _ i (fun f => by evp))
        (lookup3a_K F _ hc _ _ _ _ _ i (6 - u2) k a (pr_one_lt hi) (fun f => by evp)
          (fun f => by evp) (fun f => by evp) (fun f => by evp) (fun f => by evp))
        (pr_pos hi) (v3a_lt hi _ _ _).le
    · exact f3b1_hi i _ k a hk

theorem cRd_holds (F i u2 k2 r : Nat) (hi : i < 21640) (hu2 : u2 < 5) (hr : r < 14)
    (eB : SExpr)
    (hB : ∀ a f : Nat, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) eB = ((i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 44000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cRd eB) := by
  refine holds_allLt _ _ _ _ _ _ 64 (by evp) (fun a ha => ?_)
  have hc : Good _ :=
    (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv "addr" (a : ℂ)
  have hB64 : ∀ f, SExpr.evalF gDefs f
      ((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "addr" (a : ℂ)) (.add eB eP16)
      = ((i * 32768 + 16960 + (2 * ((6 - u2) * 14 + r) + 1) * 64 : Nat) : ℂ) := by
    intro f; rw [evalF_add_any, hB]; evp
  refine holds_and ?_ ?_
  · exact holds_lt _ _ _ _ _ _ _
      (read3b1 F _ hc i ((6 - u2) * 14 + r) a hi (by omega) (by omega) ha _ _ _ _
        (fun f => by evp) (fun f => by evp) hB64 (fun f => by evp))
      (pAt_K F _ hc _ i (fun f => by evp)) (f3b1_lt hi _ a)
  · exact holds_eq _ _ _ _ _ _ _
      (read3b0 F _ hc i _ a (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
        (fun f => by evp) (hB a) (fun f => by evp))
      (val_compl _ _ _ _ _ 22 (TR.pr i) (f3b1 i ((6 - u2) * 14 + r) a) (by evp)
        (pAt_K F _ hc _ i (fun f => by evp))
        (read3b1 F _ hc i _ a hi (by omega) (by omega) ha _ _ _ _ (fun f => by evp)
          (fun f => by evp) hB64 (fun f => by evp))
        (pr_le22 hi) (f3b1_lt hi _ a).le) rfl

theorem cTb_holds (F i u2 k2 r : Nat) (hu2 : u2 < 5) (hr : r < 14) (eB : SExpr)
    (hB : ∀ cube b mL mH f : Nat, SExpr.evalF gDefs f
      (((((((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)).withVar
        "cube" (cube : ℂ)).withVar "b" (b : ℂ)).withVar "mL" (mL : ℂ)).withVar "mH" (mH : ℂ))
        eB = ((i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 : Nat) : ℂ)) :
    SProp'.holds gDefs (F + 44000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (cTb eB) := by
  refine holds_allLt _ _ _ _ _ _ 2 (by evp) (fun cube hcube => ?_)
  refine holds_allLt _ _ _ _ _ _ 22 (by evp) (fun b hb => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mL hmL => ?_)
  refine holds_allLt _ _ _ _ _ _ 8 (by evp) (fun mH hmH => ?_)
  have hc : Good _ := ((((((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)).wv
    "cube" (cube : ℂ)).wv "b" (b : ℂ)).wv "mL" (mL : ℂ)).wv "mH" (mH : ℂ)
  exact bit_law F _ hc _ _ _ _ (i * 32768 + 16960 + 2 * ((6 - u2) * 14 + r) * 64 + cube * 64)
    b mL mH 8 (hOfR_lo _ (by omega)) hmL (by omega) hmH
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evp)
    (fun f => by simp only [evalF_add_any, evalF_mul_any, hB]; evp)
    (fun f => by evp) (fun f => by evp)

theorem cL3bK2_holds (F i u2 : Nat) (hi : i < 21640) (hu2 : u2 < 5) :
    SProp'.holds gDefs (F + 44000) ((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ))
      cL3bK2 := by
  refine holds_allLt _ _ _ _ _ _ 7 (by evp) (fun k2 hk2 => ?_)
  have hle : SProp'.holds gDefs (F + 44000)
      (((pctx.withVar "i" (i : ℂ)).withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) cPle :=
    holds_le _ _ _ _ _ _ _
      (pAt_K F _ (((good0.wv "i" (i : ℂ)).wv "u2" (u2 : ℂ)).wv "k2" (k2 : ℂ)) _ i
        (fun f => by evp)) (by evp) (pr_bounds i hi).2.2
  exact holds_and hle (holds_and
    (cRd_holds F i u2 k2 (6 - k2) hi hu2 (by omega) eB1 (fun a f => by evp))
    (holds_and (cTb_holds F i u2 k2 (6 - k2) hu2 (by omega) eB1 (fun _ _ _ _ f => by evp))
      (holds_and hle (holds_and
        (cRd_holds F i u2 k2 (13 - k2) hi hu2 (by omega) eB2 (fun a f => by evp))
        (cTb_holds F i u2 k2 (13 - k2) hu2 (by omega) eB2 (fun _ _ _ _ f => by evp))))))

/-- ★★★ **LEAF 57 HOLDS AT THE PAPER POINT**: every per-prime table law of the parsed top
`requires` (loop-1, loop-3 forward/negated/coherent-pair, loop-4 blocks, and the transposed phase
tables), for all `21640` primes, at every fuel above `44000`. -/
theorem leaf57_holds (F : Nat) :
    SProp'.holds gAdmDefs (F + 44000) pctx (leaf 57) := by
  rw [leaf57_eq, gAdmDefs_is_gDefs]
  refine holds_allLt _ _ _ _ _ _ 21640 (by evp) (fun i hi => ?_)
  exact holds_and (cL1_holds F i) (holds_and (cL3c_holds F i hi) (holds_and (cL3a_holds F i hi)
    (holds_and (holds_and (cL4a_holds F i) (holds_and (cL4t_holds F i) (cL4b_holds F i)))
      (holds_and (cT3c_holds F i) (holds_allLt _ _ _ _ _ _ 5 (by evp)
        (fun u2 hu2 => holds_and (cL3bK_holds F i u2 hi hu2) (cL3bK2_holds F i u2 hi hu2)))))))

/-- ★★★ **LEAF 58 HOLDS AT THE PAPER POINT**: the top table (`i := P = 21640`) reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem leaf58_holds (F : Nat) :
    SProp'.holds gAdmDefs (F + 44000) pctx (leaf 58) := by
  rw [leaf58_eq, gAdmDefs_is_gDefs]
  exact cL58_holds F

#verify_clean tables_at
#verify_clean leaf57_holds
#verify_clean leaf58_holds

end FormalRV.Audit.Gidney2025.PaperPointTables
