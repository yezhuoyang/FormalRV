import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct

/-!
# Gidney 2025's `isSubmask` is Gidney–Ekerå 2021's `ppSpec`

This module bridges the first stage of `lookupPP`, whose body is
`powerProduct(a, addrBase, ppBase) ; <ANF table CX loop> ; powerProductRelease(…)`. The two programs
declare `powerProduct` identically, so the circuit half transports from Gidney–Ekerå 2021's
`PowerProduct` module; what does not transport is the `define`, which the two papers spell
differently:

  ge:   define ppSpec(k, a, S)      = Π j < k . (1 - bit(S,j) + bit(S,j)*bit(a,j))
  g25:  define isSubmask(0, s, a)   = 1
        define isSubmask(n+1, s, a) = isSubmask(n, s, a) * (1 - bit(s,n) * (1 - bit(a,n)))

§1 pins the parsed recursive `define` (`g_isSubmask_lookup`). §2 proves that the two factors agree
pointwise (`subFactor_eq_ppFactor`, `subProd_eq_ppProd`, `subProd_eq_indicator`), because a `bit` is
`≤ 1`: ℕ subtraction is monus, so `1 - b*(1-c)` and `1 - b + b*c` coincide on bits and differ off
them (`the_two_factors_differ_off_bits`). §4 evaluates `isSubmask` (`isSubmask_value_at`) and
concludes `isSubmask_is_the_power_product`. The argument order flips: `isSubmask(k, S, a)` is
`ppSpec(k, a, S)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SubmaskPP

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppFactor ppProd ppUpto)
open FormalRV.QParamSpec.BasisRail
  (bitN bit_value_gen valN_var valN_sub valN_iteCmp_eq)

/-! ## §1.  The parse pin — what the parser made of the recursive `define`.

A recursive `define` is compiled into one body guarded by `iteCmp .eq <recvar> 0`
(the shape `Loop2LoopValue.gPyLoop2At_lookup` records for `pyLoop2At`).  Pinning it here means a
re-spelling of the `.prog` breaks this file before it breaks a row. -/

theorem g_isSubmask_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "isSubmask") = some ("isSubmask", d)
      ∧ d.params = ["n", "s", "a"]
      ∧ d.body = SExpr.iteCmp CmpOp.eq (SExpr.var "n") (SExpr.lit 0) (SExpr.lit 1)
          ((SExpr.app "isSubmask"
              [(SExpr.var "n").sub (SExpr.lit 1), SExpr.var "s", SExpr.var "a"]).mul
            ((SExpr.lit 1).sub
              ((SExpr.app "bit" [SExpr.var "s", (SExpr.var "n").sub (SExpr.lit 1)]).mul
                ((SExpr.lit 1).sub
                  (SExpr.app "bit" [SExpr.var "a", (SExpr.var "n").sub (SExpr.lit 1)])))))
      := ⟨_, rfl, rfl, rfl⟩

/-! ## §2.  The arithmetic bridge — the two papers' factors are one function.

In ℕ, with truncated subtraction, `1 - b*(1-c)` (Gidney) and `1 - b + b*c` (GE2021) are equal for
`b ≤ 1` and `c ≤ 1`, and in general not otherwise: at `b = 2, c = 1` they are `1` and `2` (§2b). -/

/-- Gidney's factor, as a `Nat` function. -/
def subFactor (a S j : Nat) : Nat := 1 - bitN S j * (1 - bitN a j)

/-- **The two papers' factors agree.** -/
theorem subFactor_eq_ppFactor (a S j : Nat) : subFactor a S j = ppFactor a S j := by
  have hS := FormalRV.QParamSpec.BasisRail.bitN_lt_two S j
  have ha := FormalRV.QParamSpec.BasisRail.bitN_lt_two a j
  have hS' : bitN S j = 0 ∨ bitN S j = 1 := by omega
  have ha' : bitN a j = 0 ∨ bitN a j = 1 := by omega
  simp only [subFactor, ppFactor]
  -- Not `omega`: both spellings are nonlinear in the two bits, so the tactic sees
  --   `bitN S j * bitN a j` as an opaque atom.  Four cases, each a numeral.
  rcases hS' with h | h <;> rcases ha' with h' | h' <;> rw [h, h']

/-- …hence Gidney's whole submask predicate is GE2021's power product, at every prefix length.
The argument order flips: `isSubmask(m, S, a)` is `ppSpec(m, a, S)`. -/
def subProd (a S : Nat) : Nat → Nat
  | 0     => 1
  | m + 1 => subProd a S m * subFactor a S m

theorem subProd_eq_ppProd (a S : Nat) : ∀ m : Nat, subProd a S m = ppProd a S m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      show subProd a S m * subFactor a S m = ppProd a S m * ppFactor a S m
      rw [ih, subFactor_eq_ppFactor]

/-- …and therefore Gidney's submask predicate is GE2021's `ppUpto` indicator, which is the form
`ppFold_bands` states `powerProduct`'s cells in. -/
theorem subProd_eq_indicator (a S m : Nat) :
    subProd a S m = if ppUpto a S m then 1 else 0 := by
  rw [subProd_eq_ppProd]
  exact FormalRV.Audit.GidneyEkera2021.SemanticProof.ppProd_eq a S m

/-! ### §2b. The control — the two factors differ off bits

At `b = 2, c = 1` the two spellings differ, so `subFactor_eq_ppFactor` depends on `bitN` being at
most `1`. -/

theorem the_two_factors_differ_off_bits :
    (1 - 2 * (1 - 1)) ≠ (1 - 2 + 2 * 1) := by decide

/-! ## §4.  `isSubmask` as a value — the `evalF` half of the bridge.

§1/§2 pinned the parse and proved the arithmetic identical.  This is the step that makes it usable
in a row: the recursive `define`, evaluated through `SExpr.evalF`, is `subProd` — and therefore
(§2) is GE2021's `ppProd`, the form `SemanticProof.ppFold_bands` states `powerProduct`'s cells in.

The fuel is `F + (n+1)`, not a numeral, and it is in the statement.  Entering the call costs one
level; the recursive call and the two `bit` calls sit at the same depth below it, so the bound grows
by one per level — the same accounting `BasisRail.xorN_value_at` carries, for the same reason.  A
row citing `isSubmask(a, …)` at a fixed numeral fuel would be true only for `a` below it. -/

/-- the parsed body, as a term — so the unfold lemma can quote it. -/
def isSubmaskBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (SExpr.var "n") (SExpr.lit 0) (SExpr.lit 1)
    ((SExpr.app "isSubmask"
        [(SExpr.var "n").sub (SExpr.lit 1), SExpr.var "s", SExpr.var "a"]).mul
      ((SExpr.lit 1).sub
        ((SExpr.app "bit" [SExpr.var "s", (SExpr.var "n").sub (SExpr.lit 1)]).mul
          ((SExpr.lit 1).sub
            (SExpr.app "bit" [SExpr.var "a", (SExpr.var "n").sub (SExpr.lit 1)])))))

theorem g_isSubmask_lookup_at : gDefs.find? (fun p => p.1 == "isSubmask")
    = some ("isSubmask", { params := ["n","s","a"], body := isSubmaskBody }) := rfl

theorem g_bit_lookup_at : gDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (SExpr.var "e") (SExpr.var "k"))
                               (SExpr.lit 2) }) := rfl

theorem isSubmask_unfold (F : Nat) (c : Ctx) (N S A : SExpr) :
    SExpr.evalF gDefs (F+1) c (SExpr.app "isSubmask" [N, S, A])
      = SExpr.evalF gDefs F
          { c with vars := [("n", SExpr.evalF gDefs F c N),
                            ("s", SExpr.evalF gDefs F c S),
                            ("a", SExpr.evalF gDefs F c A)] ++ c.vars }
          isSubmaskBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [g_isSubmask_lookup_at]
  rfl

/-- **`isSubmask(n, s, a)` is `subProd a s n`**, at fuel `F + (n+1)`. -/
theorem isSubmask_value_at (mask addr : Nat) :
    ∀ (n F : Nat) (c : Ctx) (Ne Se Ae : SExpr),
      SExpr.evalF gDefs (F + n) c Ne = (n : ℂ) →
      SExpr.evalF gDefs (F + n) c Se = (mask : ℂ) →
      SExpr.evalF gDefs (F + n) c Ae = (addr : ℂ) →
      SExpr.evalF gDefs (F + (n+1)) c (SExpr.app "isSubmask" [Ne, Se, Ae])
        = ((subProd addr mask n : Nat) : ℂ) := by
  intro n
  induction n with
  | zero =>
      intro F c Ne Se Ae hN _ _
      simp only [Nat.add_zero] at hN
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, isSubmask_unfold F c Ne Se Ae, hN]
      refine valN_iteCmp_eq gDefs F _ _ _ _ _ 0 0 (subProd addr mask 0)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ne Se Ae hN hS hA
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, isSubmask_unfold (F + (K+1)) c Ne Se Ae, hN, hS, hA]
      set c' : Ctx := { c with vars := [("n", ((K+1:Nat):ℂ)), ("s", (mask:ℂ)), ("a", (addr:ℂ))]
                              ++ c.vars } with hc'
      have hvn : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "n") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvs : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "s") = ((mask:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hva : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "a") = ((addr:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF gDefs f c' ((SExpr.var "n").sub (SExpr.lit 1))
          = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub gDefs f c' (SExpr.var "n") (SExpr.lit 1) (K+1) 1 (hvn f)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF gDefs (F + (K+1)) c'
          (SExpr.app "isSubmask" [(SExpr.var "n").sub (SExpr.lit 1), SExpr.var "s", SExpr.var "a"])
          = ((subProd addr mask K : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvs _) (hva _)
      have hbs : SExpr.evalF gDefs (F + (K+1)) c'
          (SExpr.app "bit" [SExpr.var "s", (SExpr.var "n").sub (SExpr.lit 1)])
          = ((bitN mask K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen gDefs g_bit_lookup_at (F+K) c' _ _ mask K (hvs _) (hpred _)
      have hba : SExpr.evalF gDefs (F + (K+1)) c'
          (SExpr.app "bit" [SExpr.var "a", (SExpr.var "n").sub (SExpr.lit 1)])
          = ((bitN addr K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen gDefs g_bit_lookup_at (F+K) c' _ _ addr K (hva _) (hpred _)
      refine valN_iteCmp_eq gDefs (F + (K+1)) c' _ _ _ _ (K+1) 0 (subProd addr mask (K+1))
        (hvn _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        have hbA := FormalRV.QParamSpec.BasisRail.bitN_lt_two addr K
        have hbS := FormalRV.QParamSpec.BasisRail.bitN_lt_two mask K
        have hinner : SExpr.evalF gDefs (F + (K+1)) c'
            ((SExpr.lit 1).sub (SExpr.app "bit" [SExpr.var "a",
              (SExpr.var "n").sub (SExpr.lit 1)]))
            = (((1 - bitN addr K : Nat)) : ℂ) :=
          valN_sub _ _ _ _ _ 1 (bitN addr K) (evalF_lit_any _ _ _ _) hba (by omega)
        have hprod : SExpr.evalF gDefs (F + (K+1)) c'
            ((SExpr.app "bit" [SExpr.var "s", (SExpr.var "n").sub (SExpr.lit 1)]).mul
              ((SExpr.lit 1).sub (SExpr.app "bit" [SExpr.var "a",
                (SExpr.var "n").sub (SExpr.lit 1)])))
            = (((bitN mask K * (1 - bitN addr K) : Nat)) : ℂ) :=
          evalF_mul_nat _ _ _ _ _ _ _ hbs hinner
        have hle : bitN mask K * (1 - bitN addr K) <= 1 := by
          rcases (by omega : bitN mask K = 0 ∨ bitN mask K = 1) with h | h <;> rw [h] <;> omega
        have hfac : SExpr.evalF gDefs (F + (K+1)) c'
            ((SExpr.lit 1).sub
              ((SExpr.app "bit" [SExpr.var "s", (SExpr.var "n").sub (SExpr.lit 1)]).mul
                ((SExpr.lit 1).sub (SExpr.app "bit" [SExpr.var "a",
                  (SExpr.var "n").sub (SExpr.lit 1)]))))
            = ((subFactor addr mask K : Nat) : ℂ) := by
          simpa [subFactor] using
            valN_sub _ _ _ _ _ 1 (bitN mask K * (1 - bitN addr K))
              (evalF_lit_any _ _ _ _) hprod hle
        exact evalF_mul_nat _ _ _ _ _ (subProd addr mask K) (subFactor addr mask K) hrec hfac

/-- …and therefore, through §2, `isSubmask` evaluates to GE2021's power product — the exact
form `SemanticProof.ppFold_bands` gives `powerProduct`'s cells in.  This is the join. -/
theorem isSubmask_is_the_power_product (mask addr n F : Nat) (c : Ctx) (Ne Se Ae : SExpr)
    (hN : SExpr.evalF gDefs (F + n) c Ne = (n : ℂ))
    (hS : SExpr.evalF gDefs (F + n) c Se = (mask : ℂ))
    (hA : SExpr.evalF gDefs (F + n) c Ae = (addr : ℂ)) :
    SExpr.evalF gDefs (F + (n+1)) c (SExpr.app "isSubmask" [Ne, Se, Ae])
      = ((ppProd addr mask n : Nat) : ℂ) := by
  rw [isSubmask_value_at mask addr n F c Ne Se Ae hN hS hA, subProd_eq_ppProd]

/-! ## §3. Where the rest of `lookupPP` is

`anfFold` is evaluated in `AnfFoldValue`, the table loop is in `Lookup/LookupTableLoop.lean`,
`powerProductRelease` in `PPReleaseCell` and `PPReleaseLowering`, and the lowering of `lookupPP` in
`Lookup/LookupPPRow.lean`. `lookupPP`'s `ensures` cites `lookupVal`, which is the ANF fold itself,
so no Möbius step is needed. -/

#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.g_isSubmask_lookup
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.subFactor_eq_ppFactor
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.subProd_eq_ppProd
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.subProd_eq_indicator
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.the_two_factors_differ_off_bits
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.g_isSubmask_lookup_at
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.isSubmask_unfold
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.isSubmask_value_at
#verify_clean FormalRV.Audit.Gidney2025.SubmaskPP.isSubmask_is_the_power_product

end FormalRV.Audit.Gidney2025.SubmaskPP
