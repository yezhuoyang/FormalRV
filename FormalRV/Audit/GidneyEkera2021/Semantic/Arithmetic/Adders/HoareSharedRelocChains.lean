import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareSharedArithLeaves
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Adders.RelocUmaRow

/-!
# Cell actions and defines for GE2021's relocated MAJ and UMA chains

This module prepares GE2021's `relocMajChain` and `relocUmaChainRev` rows from its `cuccaroMAJ` and
`cuccaroUMA` rows. Each chain row is a coherent double Σ-ket over the accumulator and addend bands (plus the
carry wire), whose body is a loop over one cell call; the cell's classical action is read off the cell's row
at a Dirac amplitude (never off the cell's circuit), and the loop is the fold of that action. The module
gives the cells' specifications (`majSpec`, `umaSpec`, `maj_gate_spec`, `uma_gate_spec`), the loops' cell
wires and geometry (`majA`, `umaA`, `majCell_geom`, `umaCell_geom`), and the values of GE2021's defines
`geAdderCarry` and `geAdderMiddle` (`ge_carry_value`, `ge_middle_value`). The fold's arithmetic, the Cuccaro
carry recursion relocated, is the paper-neutral rail of `CainXu2026/Semantic/Arithmetic/Adders/RelocWords`
and `Arithmetic/Adder/RelocatedTransport`. The sections for the state between the halves (§3) and for the
two chain rows, their vectors, wires and parsed calls (§5-§7) are empty: this module does not prove the two
chain rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.GidneyEkera2021.SharedRelocChains

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.Framework.Boolean (majority)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geDefs geGadgets relocMajChain_lower
  relocUmaChainRev_lower)
open FormalRV.Audit.GidneyEkera2021.SharedLeafRows

open FormalRV.Audit.GidneyEkera2021.SharedArithLeaves
open FormalRV.Audit.CainXu2026.SemanticProof (boolN bitN_eq_boolN bitWord_eq_foldl)
open FormalRV.Audit.CainXu2026.QclaTreeWords (bitBody)
open FormalRV.Audit.CainXu2026.RelocWords
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout RCtx accBand addBand carryBand inWriter
  midWriter majRequires mWin gIn_cuccaro_MAJ majGate_gIn majGate_wellTyped testBit_bitN_zero)
open FormalRV.Audit.CainXu2026.RelocUmaRow (outWriter gIn_cuccaro_UMA umaGate_gIn
  umaGate_wellTyped umaGate_local encReloc_off not_mWin)

/-! ## §1 The cells' specifications, and the cells' actions FROM THEIR ROWS -/

/-- the MAJ cell's specification, as the row states it -/
def majSpec (a b cin : Nat) (f : BasisFn) : BasisFn :=
  update (update (update f a (xor (f a) (f cin))) b (xor (f b) (f cin))) cin
    (majority (f a) (f b) (f cin))

/-- the UMA cell's specification, as the row states it -/
def umaSpec (a b cin : Nat) (f : BasisFn) : BasisFn :=
  update (update (update f a (xor (f a) (xor (f cin) (f a && f b)))) b
    (xor (f b) (xor (f a) (xor (f cin) (f a && f b))))) cin (xor (f cin) (f a && f b))

/-- the cell circuit meets its specification (rail fact, used only by the fold arithmetic) -/
theorem maj_gate_spec (a b cin : Nat) (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin)
    (f : BasisFn) : Gate.applyNat (cuccaro_MAJ a b cin) f = majSpec a b cin f := by
  funext q
  by_cases hqa : q = a
  · rw [hqa, cuccaro_MAJ_at_a _ _ _ hab hac hbc]; simp [majSpec, update, hab, hac]
  · by_cases hqb : q = b
    · rw [hqb, cuccaro_MAJ_at_b _ _ _ hab hac hbc]; simp [majSpec, update, hbc]
    · by_cases hqc : q = cin
      · rw [hqc, cuccaro_MAJ_at_c _ _ _ hab hac hbc]; simp [majSpec, update]
      · rw [cuccaro_MAJ_at_other _ _ _ _ hqa hqb hqc]; simp [majSpec, update, hqa, hqb, hqc]

theorem uma_gate_spec (a b cin : Nat) (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin)
    (f : BasisFn) : Gate.applyNat (cuccaro_UMA a b cin) f = umaSpec a b cin f := by
  funext q
  by_cases hqa : q = a
  · rw [hqa, cuccaro_UMA_at_a _ _ _ hab hac hbc]; simp [umaSpec, update, hab, hac]
  · by_cases hqb : q = b
    · rw [hqb, cuccaro_UMA_at_b _ _ _ hab hac hbc]; simp [umaSpec, update, hbc]
    · by_cases hqc : q = cin
      · rw [hqc, cuccaro_UMA_at_c _ _ _ hab hac hbc]; simp [umaSpec, update]
      · rw [cuccaro_UMA_at_other _ _ _ _ hqa hqb hqc]; simp [umaSpec, update, hqa, hqb, hqc]

/-! ## §2 The loops as folds of the row-derived cell actions -/

/-- the MAJ cell's first wire at trip `k` (the `.prog`'s `if k = 0` split, `relocMajGt_eq`) -/
def majA (n addBase k : Nat) : Nat := if k = 0 then addBase + n else addBase + (k - 1)
/-- the UMA cell's first wire at trip `k` (the reversed index `n-1-k`, `relocUmaGt_eq`) -/
def umaA (n addBase k : Nat) : Nat :=
  if n - 1 - k = 0 then addBase + n else addBase + (n - 1 - k - 1)

/-- a context binding a cell row's parameters (any base context) -/
def ctxOf3 (c : Ctx) (dim a b cin : Nat) : Ctx :=
  { c with vars := [("dim", (dim : ℂ)), ("a", (a : ℂ)), ("b", (b : ℂ)), ("cin", (cin : ℂ))]
    ++ c.vars }

theorem ctxOf3_ctx (c : Ctx) (dim a b cin : Nat) : MCtx (ctxOf3 c dim a b cin) dim a b cin := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ctxOf3, Ctx.lookupVar]

theorem majCell_geom {dim n accBase addBase : Nat} (L : Layout dim n accBase addBase) (k : Nat)
    (hk : k < n) : MGeom dim (majA n addBase k) (accBase + k) (addBase + k) := by
  have := L.sep; have := L.fits; have := L.positive
  unfold majA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (split_ifs <;> omega)

theorem umaCell_geom {dim n accBase addBase : Nat} (L : Layout dim n accBase addBase) (k : Nat)
    (hk : k < n) :
    MGeom dim (umaA n addBase k) (accBase + (n - 1 - k)) (addBase + (n - 1 - k)) := by
  have := L.sep; have := L.fits; have := L.positive
  unfold umaA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (split_ifs <;> omega)

/-! ## §3 The state between the halves, and the halves' arithmetic (rail) -/

/-! ## §4 GE2021's defines `bit`, `geAdderCarry`, `geAdderMiddle` (the same text as CainXu's) -/

theorem ge_bit_lookup : geDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e", "k"], body := bitBody }) := rfl
theorem ge_carry_lookup : geDefs.find? (fun p => p.1 == "geAdderCarry")
    = some ("geAdderCarry", { params := ["k", "x", "y"], body := geAdderCarryBody }) := rfl
theorem ge_middle_lookup : geDefs.find? (fun p => p.1 == "geAdderMiddle")
    = some ("geAdderMiddle", { params := ["n", "x", "y"], body := geAdderMiddleBody }) := rfl

theorem ge_carry_unfold (F : Nat) (c : Ctx) (Ke Xe Ye : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "geAdderCarry" [Ke, Xe, Ye])
      = SExpr.evalF geDefs F
          { c with vars := [("k", SExpr.evalF geDefs F c Ke), ("x", SExpr.evalF geDefs F c Xe),
                            ("y", SExpr.evalF geDefs F c Ye)] ++ c.vars } geAdderCarryBody :=
  evalF_app_any geDefs F c "geAdderCarry" "geAdderCarry" _ _ ge_carry_lookup

theorem ge_middle_unfold (F : Nat) (c : Ctx) (Ne Xe Ye : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "geAdderMiddle" [Ne, Xe, Ye])
      = SExpr.evalF geDefs F
          { c with vars := [("n", SExpr.evalF geDefs F c Ne), ("x", SExpr.evalF geDefs F c Xe),
                            ("y", SExpr.evalF geDefs F c Ye)] ++ c.vars } geAdderMiddleBody :=
  evalF_app_any geDefs F c "geAdderMiddle" "geAdderMiddle" _ _ ge_middle_lookup

theorem ge_carry_value (F : Nat) (c : Ctx) (Ke Xe Ye : SExpr) (k x y : Nat)
    (hK : SExpr.evalF geDefs F c Ke = (k : ℂ)) (hX : SExpr.evalF geDefs F c Xe = (x : ℂ))
    (hY : SExpr.evalF geDefs F c Ye = (y : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "geAdderCarry" [Ke, Xe, Ye])
      = ((boolN (carryB k x y) : Nat) : ℂ) := by
  rw [ge_carry_unfold, hK, hX, hY]
  set c' : Ctx := { c with vars := [("k", (k : ℂ)), ("x", (x : ℂ)), ("y", (y : ℂ))] ++ c.vars }
    with hc'
  rw [← carry_div]
  refine valN_fdiv _ _ _ _ _ (x % 2 ^ k + y % 2 ^ k) (2 ^ k) ?_
    (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (Nat.two_pow_pos k)
  refine valN_add _ _ _ _ _ _ _ ?_ ?_
  · exact valN_mod _ _ _ _ _ x (2 ^ k) (valN_var _ _ _ _ _ rfl)
      (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (Nat.two_pow_pos k)
  · exact valN_mod _ _ _ _ _ y (2 ^ k) (valN_var _ _ _ _ _ rfl)
      (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (Nat.two_pow_pos k)

theorem ge_middle_value (F : Nat) (c : Ctx) (Ne Xe Ye : SExpr) (n x y : Nat)
    (hN : SExpr.evalF geDefs (F + 2) c Ne = (n : ℂ))
    (hX : SExpr.evalF geDefs (F + 2) c Xe = (x : ℂ))
    (hY : SExpr.evalF geDefs (F + 2) c Ye = (y : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "geAdderMiddle" [Ne, Xe, Ye])
      = ((middleN n x y : Nat) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl, ge_middle_unfold, hN, hX, hY]
  set c' : Ctx := { c with vars := [("n", (n : ℂ)), ("x", (x : ℂ)), ("y", (y : ℂ))] ++ c.vars }
    with hc'
  refine Eq.trans (valN_sum geDefs (F + 2) c' "j" _ _ n
    (fun j => boolN (xor (carryB (j + 1) x y) (Nat.testBit y (j + 1))) * 2 ^ j)
    (valN_var _ _ _ _ _ rfl) (fun j _ => ?_)) ?_
  · refine valN_mul _ _ _ _ _ _ _ ?_
      (valN_pow _ _ _ _ _ 2 j (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    rw [← boolN_xor, ← bitN_eq_boolN]
    refine valN_xor _ _ _ _ _ _ _ ?_ ?_
    · exact ge_carry_value (F + 1) _ _ _ _ (j + 1) x y
        (valN_add _ _ _ _ _ j 1 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _))
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    · exact bit_value_gen geDefs ge_bit_lookup (F + 1) _ _ _ y (j + 1) (valN_var _ _ _ _ _ rfl)
        (valN_add _ _ _ _ _ j 1 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _))
  · rw [middleN, bitWord_eq_foldl]

/-! ## §5 The two chain rows, pinned; context; bands; basis states -/

/-! ## §6 Vectors and wires -/

/-! ## §7 The two chain rows and their parsed calls -/

end FormalRV.Audit.GidneyEkera2021.SharedRelocChains
