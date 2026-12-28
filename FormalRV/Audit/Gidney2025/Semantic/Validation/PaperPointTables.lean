import FormalRV.Audit.Gidney2025.Semantic.Validation.BlockTableLaws
import FormalRV.Shor.Witness.RSA2048Residue.Logs

/-!
# Context and tables of the RSA-2048 paper point

This module builds the RSA-2048 paper point of the generalized `Gidney2025.prog`: its context
`pctx`, its instance tables `TR` and the constructed lookup tables `Tanf`/`Tbar` (`tanfR`, `tbarR`).
`tables_at` shows that the context carries the instance tables. The two table-law conjuncts (leaves
57 and 58) of the parsed top `requires` hold at this context by `BlockTableLaws`.

## Section map

- §1 the point (`params`, the values of `Resource/Inputs/Instance/rsa2048.inputs` and of the
  specialization `Resource/Inputs/PaperMachine_q1M/spec.args` at `maskBits = 28`) and the instance
  tables `TR = ⟨primes, gens, dwT⟩` of the kernel-checked residue-system certificates
  `FormalRV.Shor.Witness.RSA2048Residue` (`dwT`: the window logarithms).
- §2 the tables: `layout`, the numbers of the point, and `tanfR`, `tbarR`, the tables `BlockTables`
  lays out for them. Then the context `pctx` and its values.
- §3 the two table-law conjuncts at `pctx`.

## Table regions

The regions inside prime `i`'s stride `i*32768` are, with `0` elsewhere:

    L1  [0, 13696)       a = 6, W = 32   loop-1 windows j < 214
    L3c [13696, 13760)   a = 6, W = 22   gpAt(i)^addr % pAt(i)
    L3a [14656, 16896)   a = 6, W = 22   negated loop-3 windows q = (u+2)*7 + k
    L3b [20544, 29504)   a = 6, W = 22   the coherent pair's blocks 2*idx + cube
    L4  [31424, 31744)   a = 5, W = 34   loop-4 contribution blocks 2*j + cube

Leaf 58's top table is prime index `P = 20980`'s L1 region. Every per-prime fact (`2 ≤ p`,
`p ≤ 2^21`) is the certificate theorem `RSA2048Residue.primes_bounds` at the bound index
`i < 20980`; nothing is enumerated, and `decide +kernel` evaluates `N / 2^2015` once.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.PaperPointTables

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.WitnessPoint (leaf gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx goodAt_pointCtx)
open FormalRV.Audit.Gidney2025.WitnessTablesAt (leaf57_eq leaf58_eq)
open FormalRV.Shor.Witness.RSA2048Residue (primes gens dwT primes_bounds)

/-! ## §1  The point and the instance tables -/

/-- the residue-system primes (`0` past index `20980`) -/
def prR (n : Nat) : Nat := primes.getD n 0

/-- their primitive roots -/
def grR (n : Nat) : Nat := gens.getD n 0

/-- the instance tables: `Pmod = primes`, `Gpr = gens`, `DLW = dwT` (one logarithm per prime,
loop-1 window and address) -/
noncomputable def TR : Tables := ⟨prR, grR, dwT⟩

/-- every variable of the paper point: the instance `Resource/Inputs/Instance/rsa2048.inputs`
(`P`, `trunc = modN // 2^shT`, `shT = 2015`, `maskBits = 28`, `cb`, `recBase`, `recTop`, the table
offsets) and the specialization's widths and bases; `modN = RSA2048.N`,
`baseH = RSA2048Residue.baseH`, `ehLogD = RSA2048.ehD` (the literals are `PaperPointRequires`'s
`modN_value`, `baseH_value`, `ehLogD_value`). -/
def params : List (String × Nat) :=
  [ ("P", 20980), ("m", 1280), ("mx", 1152), ("my", 128), ("ell", 21), ("f", 33), ("w1", 6)
  , ("W1", 214), ("w3", 3), ("W3a", 7), ("W3b", 7), ("w4", 5), ("W4", 5), ("D", 32), ("cl", 21)
  , ("modN", FormalRV.Shor.Witness.RSA2048.N), ("baseG", 5)
  , ("baseH", FormalRV.Shor.Witness.RSA2048Residue.baseH)
  , ("ehLogD", FormalRV.Shor.Witness.RSA2048.ehD), ("shT", 2015), ("trunc", 4753864465)
  , ("maskBits", 28), ("gradBits", 32), ("gradBase", 1280), ("expBase", 0), ("dlogBase", 1280)
  , ("accBase", 1382), ("resBase", 1487), ("helpBase", 1556), ("addrBase", 1625)
  , ("ppBase", 1631), ("top", 1695), ("offL1", 0), ("offL3c", 13696), ("offL3b", 16960)
  , ("offL3a", 31360), ("offL4", 31424), ("primeStride", 32768), ("cb", 1020662498)
  , ("recBase", 1020705091), ("recTop", 1021481351)
    -- dim = recTop + 2 * 2^64 + 1: room above the record register for the lowered artifact's pool
    -- (2^64 sites, then 2^64 records; `PaperPointEndToEnd.paper_point_layout_satisfiable`). The
    -- parsed `requires` only bound `dim` from below; the resource inputs do not read it. With
    -- dim = recTop the layout premises of the paper-point theorems contradicted each other.
  , ("dim", 36893488148440584584) ]

/-- The primes have at most `21` bits (the certificate of the residue system). -/
theorem pr_bounds (i : Nat) (hi : i < 20980) :
    2 ≤ TR.pr i ∧ TR.pr i - 1 < 2 ^ 21 ∧ TR.pr i ≤ 2 ^ 21 := by
  show 2 ≤ prR i ∧ prR i - 1 < 2 ^ 21 ∧ prR i ≤ 2 ^ 21
  exact primes_bounds i hi

theorem pr_one_lt {i : Nat} (hi : i < 20980) : 1 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

/-- `modN // 2^shT` at the point: one kernel division of `N`. -/
theorem mtrunc_value : FormalRV.Shor.Witness.RSA2048.N / 2 ^ 2015 = 4753864465 := by
  decide +kernel

/-! ## §2  The tables and the context -/

/-- The numbers of the point. -/
def layout : BlockTables.Layout where
  P := 20980
  mx := 1152
  W1 := 214
  D := 32
  ell := 21
  f := 33
  W4 := 5
  shT := 2015
  trunc := 4753864465
  stride := 32768
  offL3c := 13696
  offL3b := 16960
  offL4 := 31424

theorem layout_fits : layout.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simpa only [layout] using mtrunc_value⟩ <;>
    norm_num [layout]

/-- The point's `Tanf`. -/
noncomputable def tanfR : Nat → Nat := layout.tanf TR

/-- The point's `Tbar`: the transposed phase table over `tanfR`. -/
noncomputable def tbarR : Nat → Nat := layout.tbar tanfR

/-- The paper-point context: the point's variables, the constructed tables, the instance
arrays, and the record base at the program's declared width `q: top = 1695`
(`PointContext.pointCtx`). -/
noncomputable def pctx : Ctx := PointContext.pointCtx params tanfR tbarR TR 1695

theorem pctx_rbase : pctx.recBase = 1695 := rfl

section vals
@[simp] theorem pv_P : pctx.lookupVar "P" = ((20980 : Nat) : ℂ) := rfl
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
@[simp] theorem pv_cb : pctx.lookupVar "cb" = ((1020662498 : Nat) : ℂ) := rfl
@[simp] theorem pv_recBase : pctx.lookupVar "recBase" = ((1020705091 : Nat) : ℂ) := rfl
@[simp] theorem pv_recTop : pctx.lookupVar "recTop" = ((1021481351 : Nat) : ℂ) := rfl
@[simp] theorem pv_dim : pctx.lookupVar "dim" = ((36893488148440584584 : Nat) : ℂ) := rfl

theorem pa_Tanf (j : Nat) : pctx.lookupArr "Tanf" j = ((tanfR j : Nat) : ℂ) :=
  PointContext.lookup_Tanf j
theorem pa_Tbar (j : Nat) : pctx.lookupArr "Tbar" j = ((tbarR j : Nat) : ℂ) :=
  PointContext.lookup_Tbar j
theorem pa_Pmod (j : Nat) : pctx.lookupArr "Pmod" j = ((TR.pr j : Nat) : ℂ) :=
  PointContext.lookup_Pmod j
theorem pa_Pm1 (j : Nat) : pctx.lookupArr "Pm1" j = ((TR.pr j - 1 : Nat) : ℂ) :=
  PointContext.lookup_Pm1 j
theorem pa_Gpr (j : Nat) : pctx.lookupArr "Gpr" j = ((TR.gr j : Nat) : ℂ) :=
  PointContext.lookup_Gpr j
theorem pa_DLW (j : Nat) : pctx.lookupArr "DLW" j = ((TR.dw j : Nat) : ℂ) :=
  PointContext.lookup_DLW j

/-- the paper-point context carries the instance tables `TR`
(`Pmod = primes`, `Gpr = gens`, `DLW = dwT`). -/
theorem tables_at : TR.At pctx := PointContext.pointCtx_tables
end vals

#verify_clean tables_at

/-! ## §3  The two table-law conjuncts -/

theorem layout_vars : layout.Vars pctx := by constructor <;> rfl

/-- The context carries the point, at every fuel above `43000`. -/
theorem pctx_at (F : Nat) : layout.At TR tanfR pctx (F + 43000) where
  fits := layout_fits
  vars := layout_vars
  good := goodAt_pointCtx params tanfR tbarR TR 1695
  holds := layout.tanf_holds TR
  prime i hi := ⟨(pr_bounds i hi).1, (pr_bounds i hi).2.2⟩
  fuel1 := by norm_num [layout, AnfFold.anfFuel]
  fuel3 := by norm_num [layout, AnfFold.anfFuel]
  fuel4 := by norm_num [layout, AnfFold.anfFuel]

/-- **Leaf 57 holds at the point**: every per-prime table law of the parsed top `requires`, for all
`20980` primes, at every fuel above `43000`. -/
theorem leaf57_holds (F : Nat) : SProp'.holds gAdmDefs (F + 43000) pctx (leaf 57) := by
  rw [leaf57_eq, gAdmDefs_is_gDefs]
  exact BlockTables.Layout.prime_laws (pctx_at F)

/-- **Leaf 58 holds at the point**: the top table, block `P`, reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem leaf58_holds (F : Nat) : SProp'.holds gAdmDefs (F + 43000) pctx (leaf 58) := by
  rw [leaf58_eq, gAdmDefs_is_gDefs]
  exact BlockTables.Layout.top_law (pctx_at F)

#verify_clean leaf57_holds
#verify_clean leaf58_holds

end FormalRV.Audit.Gidney2025.PaperPointTables
