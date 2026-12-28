import FormalRV.Audit.Gidney2025.Semantic.Validation.BlockTableLaws
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointTables
import FormalRV.Audit.AliceBob.Semantic.Top.TopRow
import FormalRV.Shor.Witness.RSA2048ResidueAB.Logs

/-!
# Instance, context and tables of the RSA-2048 point of `AliceBob.prog`

This module builds the paper's RSA-2048 point of `AliceBob.prog` (arXiv:2610.37839v1, Table
`tab:algo_parameter_value`: 22,658 primes of 20 bits, `n_e = 1280`, `w1 = 6`, `w3 = 3`, `w4 = 5`,
`κ = 33`): its context `pctx`, its instance tables `TR` and the constructed lookup tables
`Tanf`/`Tbar` (`tanfR`, `tbarR`). The table-law conjuncts of the parsed top `requires` hold at
`pctx` by `Gidney2025/Semantic/Validation/BlockTableLaws`; the whole `requires` is proved in
`PointRequires` (same namespace).

## Section map

- §1 the instance (`params`, the values of `Resource/Inputs/Instance/rsa2048.inputs` and of its
  specialization `spec.args`) and the instance tables `TR = ⟨primes, gens, dwT⟩` of the
  kernel-checked residue-system certificates `FormalRV.Shor.Witness.RSA2048ResidueAB` (`P = 22658`
  primes in `(2^19, 2^20]`).
- §2 the tables: `layout`, the numbers of the point, and `tanfR`, `tbarR`, the tables `BlockTables`
  lays out for them. Then the context `pctx` and its values.
- §3 the two table-law conjuncts at `pctx`.

## Table regions

The regions inside prime `i`'s stride `i*32768` are, with `0` elsewhere:

    L1  [0, 13696)       a = 6, W = 31   loop-1 windows j < 214
    L3c [13696, 13760)   a = 6, W = 21   gpAt(i)^addr % pAt(i)
    L3a [14656, 16896)   a = 6, W = 21   negated loop-3 windows q = (u+2)*7 + k
    L3b [20544, 29504)   a = 6, W = 21   the coherent pair's blocks 2*idx + cube
    L4  [29568, 29824)   a = 5, W = 34   loop-4 contribution blocks 2*j + cube

The word widths are the program's `D = 31`, `ell + 1 = 21` and `f + 1 = 34`.

Clause 58's top table is prime index `P = 22658`'s L1 region. Every per-prime fact (`2 ≤ p`,
`p ≤ 2^20`) is the certificate theorem `RSA2048ResidueAB.primes_bounds` at the bound index
`i < 22658`; nothing is enumerated. The instance has the modulus, the generator, `h = g^-d` and `d`
of Gidney2025's instance, and its truncation `shT = 2015`: `N / 2^2015 = 4753864465` is that point's
`PaperPointTables.mtrunc_value`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Validation

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx goodAt_pointCtx)
open FormalRV.Audit.Gidney2025.WitnessTablesAt
  (sv sl cL1 cL3c cL3a cL4a cL4t cL4b cT3c cL3bK cL3bK2)
open FormalRV.Audit.Gidney2025.OnePrimeFramed (conj)
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow)
open FormalRV.Shor.Witness.RSA2048ResidueAB (primes gens dwT primes_bounds)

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
`ehLogD = RSA2048.ehD`, the witness of Gidney2025's instance, from which the exporter of this
instance reads them. -/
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

/-- The primes have at most `20` bits (the certificate of the residue system). -/
theorem pr_bounds (i : Nat) (hi : i < 22658) :
    2 ≤ TR.pr i ∧ TR.pr i - 1 < 2 ^ 20 ∧ TR.pr i ≤ 2 ^ 20 := by
  show 2 ≤ prR i ∧ prR i - 1 < 2 ^ 20 ∧ prR i ≤ 2 ^ 20
  exact primes_bounds i hi

theorem pr_one_lt {i : Nat} (hi : i < 22658) : 1 < TR.pr i := by
  have := (pr_bounds i hi).1; omega

/-! ## §2  The tables and the context -/

/-- The numbers of the point. -/
def layout : BlockTables.Layout where
  P := 22658
  mx := 1152
  W1 := 214
  D := 31
  ell := 20
  f := 33
  W4 := 4
  shT := 2015
  trunc := 4753864465
  stride := 32768
  offL3c := 13696
  offL3b := 16960
  offL4 := 29568

theorem layout_fits : layout.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, by simpa only [layout] using PaperPointTables.mtrunc_value⟩ <;>
    norm_num [layout]

/-- The point's `Tanf`. -/
noncomputable def tanfR : Nat → Nat := layout.tanf TR

/-- The point's `Tbar`: the transposed phase table over `tanfR`. -/
noncomputable def tbarR : Nat → Nat := layout.tbar tanfR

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

/-! ## §3  The two table-law conjuncts -/

theorem layout_vars : layout.Vars pctx := by constructor <;> rfl

/-- The context carries the point, at every fuel above `3000`. -/
theorem pctx_at (F : Nat) : layout.At TR tanfR pctx (F + 3000) where
  fits := layout_fits
  vars := layout_vars
  good := goodAt_pointCtx params tanfR tbarR TR 1686
  holds := layout.tanf_holds TR
  prime i hi := ⟨(pr_bounds i hi).1, (pr_bounds i hi).2.2⟩
  fuel1 := by norm_num [layout, AnfFold.anfFuel]
  fuel3 := by norm_num [layout, AnfFold.anfFuel]
  fuel4 := by norm_num [layout, AnfFold.anfFuel]

/-- Conjunct 57 of the row's `requires`: the per-prime table laws, in the clause shapes of
Gidney2025's leaf 57. -/
theorem conj57_eq : conj 57 abtrow.requires =
    .allLt "i" (sv "P") (.and cL1 (.and cL3c (.and cL3a (.and (.and cL4a (.and cL4t cL4b))
      (.and cT3c (.allLt "u2" (.sub (sv "W3a") (sl 2)) (.and cL3bK cL3bK2))))))) := rfl

/-- **Conjunct 57 holds at the point**: every per-prime table law, for all `22658` primes. -/
theorem clause57_holds (F : Nat) :
    SProp'.holds gDefs (F + 3000) pctx (conj 57 abtrow.requires) := by
  rw [conj57_eq]
  exact BlockTables.Layout.prime_laws (pctx_at F)

/-- **Conjunct 58 holds at the point**: the top table, block `P`, reads back
`lookup1(P, mx, D, w1, P, j, addr)`. -/
theorem clause58_holds (F : Nat) : SProp'.holds gDefs (F + 3000) pctx (conj 58 abtrow.requires) :=
  BlockTables.Layout.top_law (pctx_at F)

#verify_clean clause57_holds
#verify_clean clause58_holds

end FormalRV.Audit.AliceBob.Semantic.Validation
