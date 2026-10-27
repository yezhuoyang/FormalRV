import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables

/-!
# Gidney 2025 admissibility witness point

This module fixes the point at which the parsed Gidney 2025 top `requires` is shown to hold. It re-binds the
top spec and define table and pins them to the resource lane's (`gAdmTopReq_is_gTopReq`,
`gAdmDefs_is_gDefs`), indexes the conjuncts of the parsed `requires` (`leaves`, `leaf`, `conjunct_count`),
and builds the witness: the layout names `admLayout`, the instance parameters `admParams` (the fixture's
modulus, shift and two bases), the stored logarithms `dwW`, the instance tables `admTables` and arrays
`admArrs`, and the witness context `admCtx`, with one value lemma per parameter (`adm_dim`, `adm_P`,
`adm_cl`, ...). `WitnessTablesAt` and `ResourceWitnessConjuncts` build on it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000

/-!
The Gidney2025 admissibility witness point: the parsed top `requires` (re-read from the `.prog`),
its conjuncts by position, and the witness context `admCtx tanf tbar` — the resource column's
context at `P = 6`, `D = 21`, `cl = 18`, `W3a = 9`, `w3 = 2` with disjoint table regions
(`offL3c = 1024`, `offL3b = 2048`, `offL4 = 7168`, `primeStride = 8192`) and the thirteen
layout names appended. The tables are parameters; `WitnessTablesAt` supplies them.

The instance is data of the context. The witness takes the 40-bit fixture as its instance:
`modN = 765770679491`, `shT = 20`, `baseG = 2`, `baseH = 478606674682 = baseG^(-ehLogD) mod modN`
(`admParams`), the prime/generator tables `Pmod = pAtN`, `Gpr = gpAtN`, and the window
discrete-logarithm table `DLW` holding the logarithms of the window products at the witness
indices `i < P = 6`, `j < W1 = 2`, `a < 2^w1 = 4` (`dwW`; `admArrs`). `admTables` packages them.
All six fixture primes are used (2026-10-10, finding S2): their product is at least `modN^W1`
and is within `modN / 2^f` of a multiple of `modN`, and `trunc = modN // 2^shT = 730295`.
-/

namespace FormalRV.Audit.Gidney2025.WitnessPoint

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Audit.Gidney2025.HoarePrimeArithmetic (gpAtN)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)

qparmspec_defs gAdmDefs from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
qparmspec_def gAdmTopReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gidney2025"

theorem gAdmTopReq_is_gTopReq : gAdmTopReq = gTopReq := rfl
theorem gAdmDefs_is_gDefs : gAdmDefs = gDefs := rfl

/-- leaves of the `∧` spine of a parsed proposition -/
def leaves : SProp' → List SProp'
  | .and l r => leaves l ++ leaves r
  | p => [p]

/-- the `k`-th conjunct of the parsed top `requires` -/
def leaf (k : Nat) : SProp' := (leaves gAdmTopReq.requires).getD k .tt

theorem conjunct_count : (leaves gAdmTopReq.requires).length = 65 := rfl

/-- the thirteen layout names the column context does not bind -/
def admLayout : List (String × ℂ) :=
  [ ("gradBase", ((16 : Nat) : ℂ)), ("expBase", ((12 : Nat) : ℂ))
  , ("dlogBase", ((16 : Nat) : ℂ)), ("accBase", ((85 : Nat) : ℂ))
  , ("resBase", ((163 : Nat) : ℂ)), ("helpBase", ((217 : Nat) : ℂ))
  , ("addrBase", ((271 : Nat) : ℂ)), ("ppBase", ((279 : Nat) : ℂ))
  , ("top", ((295 : Nat) : ℂ)), ("cb", ((103276 : Nat) : ℂ))
  , ("recBase", ((103581 : Nat) : ℂ)), ("recTop", ((103929 : Nat) : ℂ))
  , ("ehLogD", ((3 : Nat) : ℂ)) ]

/-- the four instance parameters: the fixture's modulus, shift and the two bases -/
def admParams : List (String × ℂ) :=
  [ ("modN", ((765770679491 : Nat) : ℂ)), ("shT", ((20 : Nat) : ℂ))
  , ("baseG", ((2 : Nat) : ℂ)), ("baseH", ((478606674682 : Nat) : ℂ)) ]

/-- `DLW[(i*W1 + j)*2^w1 + a]` at `W1 = 2`, `w1 = 2`: the logarithm of the window product
`winProd(w1, mx, j, a)` modulo `pAtN i` to the base `gpAtN i`, for `i < 6`, `j < 2`, `a < 4`
(checked in `ResourceWitnessAdmissible.dwW_law`); `0` elsewhere. The window products are
`1, 2, 4, 8` (window `0`) and `1, 16, baseH, 2` (window `1`). -/
def dwW (n : Nat) : Nat :=
  [ 0, 1, 2, 3, 0, 4, 1814, 1
  , 0, 12540, 25080, 37620, 0, 6090, 42372, 12540
  , 0, 36, 72, 108, 0, 144, 2152, 36
  , 0, 20686, 41372, 8340, 0, 29026, 34790, 20686
  , 0, 1, 2, 3, 0, 4, 39167, 1
  , 0, 1, 2, 3, 0, 4, 16201, 1 ].getD n 0

/-- the witness instance tables -/
def admTables : Tables := ⟨pAtN, gpAtN, dwW⟩

/-- the two instance arrays the column context does not bind -/
noncomputable def admArrs : List (String × (Nat → ℂ)) :=
  [ ("Gpr", fun j => ((gpAtN j : Nat) : ℂ)), ("DLW", fun j => ((dwW j : Nat) : ℂ)) ]

/-- THE WITNESS CONTEXT: the column context at the witness point, with the layout and the
instance parameters appended, the instance arrays appended, and the record base at the program's
declared width `q: top = 295` (the column context, which reads no record, leaves it `0`). -/
noncomputable def admCtx (tanf tbar : Nat → Nat) : Ctx :=
  { gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168 3 1 2
      tanf tbar with
    vars := (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168
      3 1 2 tanf tbar).vars ++ admLayout ++ admParams
    arrs := (gCtxTop 103929 4 1 6 2 2 21 18 2 9 8 15 2 9 23 730295 8192 0 1024 2048 1024 7168
      3 1 2 tanf tbar).arrs ++ admArrs
    rbase := 295 }

theorem adm_rbase (tanf tbar : Nat → Nat) : (admCtx tanf tbar).recBase = 295 := rfl

section vals
variable (tanf tbar : Nat → Nat)

@[simp] theorem adm_dim : (admCtx tanf tbar).lookupVar "dim" = ((103929 : Nat) : ℂ) := rfl
@[simp] theorem adm_m : (admCtx tanf tbar).lookupVar "m" = ((4 : Nat) : ℂ) := rfl
@[simp] theorem adm_maskBits : (admCtx tanf tbar).lookupVar "maskBits" = ((1 : Nat) : ℂ) := rfl
@[simp] theorem adm_P : (admCtx tanf tbar).lookupVar "P" = ((6 : Nat) : ℂ) := rfl
@[simp] theorem adm_W1 : (admCtx tanf tbar).lookupVar "W1" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem adm_w1 : (admCtx tanf tbar).lookupVar "w1" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem adm_D : (admCtx tanf tbar).lookupVar "D" = ((21 : Nat) : ℂ) := rfl
@[simp] theorem adm_cl : (admCtx tanf tbar).lookupVar "cl" = ((18 : Nat) : ℂ) := rfl
@[simp] theorem adm_w3 : (admCtx tanf tbar).lookupVar "w3" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem adm_W3a : (admCtx tanf tbar).lookupVar "W3a" = ((9 : Nat) : ℂ) := rfl
@[simp] theorem adm_W3b : (admCtx tanf tbar).lookupVar "W3b" = ((8 : Nat) : ℂ) := rfl
@[simp] theorem adm_ell : (admCtx tanf tbar).lookupVar "ell" = ((16 : Nat) : ℂ) := rfl
@[simp] theorem adm_w4 : (admCtx tanf tbar).lookupVar "w4" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem adm_W4 : (admCtx tanf tbar).lookupVar "W4" = ((9 : Nat) : ℂ) := rfl
@[simp] theorem adm_f : (admCtx tanf tbar).lookupVar "f" = ((24 : Nat) : ℂ) := rfl
@[simp] theorem adm_trunc :
    (admCtx tanf tbar).lookupVar "trunc" = ((730295 : Nat) : ℂ) := rfl
@[simp] theorem adm_primeStride :
    (admCtx tanf tbar).lookupVar "primeStride" = ((8192 : Nat) : ℂ) := rfl
@[simp] theorem adm_offL1 : (admCtx tanf tbar).lookupVar "offL1" = ((0 : Nat) : ℂ) := rfl
@[simp] theorem adm_offL3a : (admCtx tanf tbar).lookupVar "offL3a" = ((1024 : Nat) : ℂ) := rfl
@[simp] theorem adm_offL3b : (admCtx tanf tbar).lookupVar "offL3b" = ((2048 : Nat) : ℂ) := rfl
@[simp] theorem adm_offL3c : (admCtx tanf tbar).lookupVar "offL3c" = ((1024 : Nat) : ℂ) := rfl
@[simp] theorem adm_offL4 : (admCtx tanf tbar).lookupVar "offL4" = ((7168 : Nat) : ℂ) := rfl
@[simp] theorem adm_mx : (admCtx tanf tbar).lookupVar "mx" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem adm_my : (admCtx tanf tbar).lookupVar "my" = ((1 : Nat) : ℂ) := rfl
@[simp] theorem adm_gradBits : (admCtx tanf tbar).lookupVar "gradBits" = ((4 : Nat) : ℂ) := rfl
@[simp] theorem adm_gradBase : (admCtx tanf tbar).lookupVar "gradBase" = ((16 : Nat) : ℂ) := rfl
@[simp] theorem adm_expBase : (admCtx tanf tbar).lookupVar "expBase" = ((12 : Nat) : ℂ) := rfl
@[simp] theorem adm_dlogBase : (admCtx tanf tbar).lookupVar "dlogBase" = ((16 : Nat) : ℂ) := rfl
@[simp] theorem adm_accBase : (admCtx tanf tbar).lookupVar "accBase" = ((85 : Nat) : ℂ) := rfl
@[simp] theorem adm_resBase : (admCtx tanf tbar).lookupVar "resBase" = ((163 : Nat) : ℂ) := rfl
@[simp] theorem adm_helpBase : (admCtx tanf tbar).lookupVar "helpBase" = ((217 : Nat) : ℂ) := rfl
@[simp] theorem adm_addrBase : (admCtx tanf tbar).lookupVar "addrBase" = ((271 : Nat) : ℂ) := rfl
@[simp] theorem adm_ppBase : (admCtx tanf tbar).lookupVar "ppBase" = ((279 : Nat) : ℂ) := rfl
@[simp] theorem adm_top : (admCtx tanf tbar).lookupVar "top" = ((295 : Nat) : ℂ) := rfl
@[simp] theorem adm_cb : (admCtx tanf tbar).lookupVar "cb" = ((103276 : Nat) : ℂ) := rfl
@[simp] theorem adm_recBase : (admCtx tanf tbar).lookupVar "recBase" = ((103581 : Nat) : ℂ) := rfl
@[simp] theorem adm_recTop : (admCtx tanf tbar).lookupVar "recTop" = ((103929 : Nat) : ℂ) := rfl
@[simp] theorem adm_ehLogD : (admCtx tanf tbar).lookupVar "ehLogD" = ((3 : Nat) : ℂ) := rfl
@[simp] theorem adm_modN :
    (admCtx tanf tbar).lookupVar "modN" = ((765770679491 : Nat) : ℂ) := rfl
@[simp] theorem adm_shT : (admCtx tanf tbar).lookupVar "shT" = ((20 : Nat) : ℂ) := rfl
@[simp] theorem adm_baseG : (admCtx tanf tbar).lookupVar "baseG" = ((2 : Nat) : ℂ) := rfl
@[simp] theorem adm_baseH :
    (admCtx tanf tbar).lookupVar "baseH" = ((478606674682 : Nat) : ℂ) := rfl

theorem adm_Tanf (j : Nat) : (admCtx tanf tbar).lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, admCtx, gCtxTop]
theorem adm_Tbar (j : Nat) : (admCtx tanf tbar).lookupArr "Tbar" j = ((tbar j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, admCtx, gCtxTop]
theorem adm_Pmod (j : Nat) :
    (admCtx tanf tbar).lookupArr "Pmod" j = ((pAtN j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, admCtx, gCtxTop]
theorem adm_Pm1 (j : Nat) :
    (admCtx tanf tbar).lookupArr "Pm1" j = ((pAtN j - 1 : Nat) : ℂ) := by
  simp [Ctx.lookupArr, admCtx, gCtxTop]
theorem adm_Gpr (j : Nat) :
    (admCtx tanf tbar).lookupArr "Gpr" j = ((gpAtN j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, admCtx, gCtxTop, admArrs]
theorem adm_DLW (j : Nat) :
    (admCtx tanf tbar).lookupArr "DLW" j = ((dwW j : Nat) : ℂ) := by
  simp [Ctx.lookupArr, admCtx, gCtxTop, admArrs]

/-- the witness context carries the witness instance tables -/
theorem adm_tables : admTables.At (admCtx tanf tbar) :=
  ⟨adm_Pmod tanf tbar, adm_Gpr tanf tbar, adm_DLW tanf tbar⟩
end vals

end FormalRV.Audit.Gidney2025.WitnessPoint
