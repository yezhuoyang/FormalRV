/-
  FormalRV.Audit.Gidney2025.Semantic.SubmaskIsPowerProduct —
  ★★★★★★ **STEP 1 OF `lookupPP`: GIDNEY-2025's `isSubmask` IS GIDNEY–EKERÅ-2021's `ppSpec`.**

  `lookupPP` is the highest-leverage open row in `Gidney2025.prog` — it gates `gLoop1`,
  `gLoop3Step`, `gLoop4Step` and `gUnloop3Step`.  Its body is

      powerProduct(a, addrBase, ppBase) ; <ANF table CX loop> ; powerProductRelease(…)

  and **the first stage is already proved, in the other paper's lane.**
  `Audit/GidneyEkera2021/Semantic/PowerProduct.lean` proves `specTriple gePPReq`, with
  `ppWhole_basis` giving `powerProduct`'s whole basis action and `ppFold_bands` its per-cell value.
  The two `.prog`s declare the gadget BYTE FOR BYTE identically (`Gidney2025.prog:2087` vs
  `GE2021.prog:760`), so the circuit half transports.

  ⚠ **WHAT DOES NOT TRANSPORT IS THE `define`.**  The two papers spell the same function
  differently — GE2021 as a product, Gidney as a recursion:

      ge:   define ppSpec(k, a, S)     = Π j < k . (1 - bit(S,j) + bit(S,j)*bit(a,j))
      g25:  define isSubmask(0, s, a)  = 1
            define isSubmask(n+1, s, a)= isSubmask(n, s, a) * (1 - bit(s,n) * (1 - bit(a,n)))

  ★ They are the same function, and §2 is the proof at the arithmetic level: the two FACTORS agree
  pointwise, and they agree only because a `bit` is `≤ 1` — ℕ subtraction is MONUS, so
  `1 - b*(1-c)` and `1 - b + b*c` coincide exactly on bits and differ off them.

  ⚠ NOTE THE ARGUMENT ORDER FLIP: `isSubmask(k, S, a)` is `ppSpec(k, a, S)`.  Mask first in one,
  address first in the other.  That is exactly the kind of thing a "same gadget, copy the proof"
  move gets wrong, so it is pinned here rather than assumed.

  ── STATUS ───────────────────────────────────────────────────────────────────
  §1 the parse pin, §2 the arithmetic bridge.  The remaining `lookupPP` work is recorded at the
  bottom of this file so the next session starts from a list, not a re-derivation.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SubmaskPP

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppFactor ppProd ppUpto)
open FormalRV.QParamSpec.BasisRail
  (bitN bit_value_gen valN_var valN_lit valN_sub valN_mul valN_iteCmp_eq)

/-! ## §1.  THE PARSE PIN — what the parser made of the recursive `define`.

A recursive `define` is compiled into ONE body guarded by `iteCmp .eq <recvar> 0`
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

/-! ## §2.  THE ARITHMETIC BRIDGE — the two papers' factors are one function.

⚠ This is where ℕ-subtraction is spent.  `1 - b*(1-c)` (Gidney) and `1 - b + b*c` (GE2021) are
equal **on bits and nowhere else**: at `b = 2, c = 0` the first is `0` (monus) and the second is
`0` too, but at `b = 2, c = 1` they are `0` and `1`.  So the hypothesis `b ≤ 1` is load-bearing,
and §2b ships the witness that says so. -/

/-- Gidney's factor, as a `Nat` function. -/
def subFactor (a S j : Nat) : Nat := 1 - bitN S j * (1 - bitN a j)

/-- ★★★★★ **THE TWO PAPERS' FACTORS AGREE.** -/
theorem subFactor_eq_ppFactor (a S j : Nat) : subFactor a S j = ppFactor a S j := by
  have hS := FormalRV.QParamSpec.BasisRail.bitN_lt_two S j
  have ha := FormalRV.QParamSpec.BasisRail.bitN_lt_two a j
  have hS' : bitN S j = 0 ∨ bitN S j = 1 := by omega
  have ha' : bitN a j = 0 ∨ bitN a j = 1 := by omega
  simp only [subFactor, ppFactor]
  -- ⚠ NOT `omega`: both spellings are NONLINEAR in the two bits, so the tactic sees
  --   `bitN S j * bitN a j` as an opaque atom.  Four cases, each a numeral.
  rcases hS' with h | h <;> rcases ha' with h' | h' <;> rw [h, h']

/-- ★ …hence Gidney's whole submask predicate is GE2021's power product, at every prefix length.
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

/-- ★ …and therefore Gidney's submask predicate is GE2021's `ppUpto` indicator, which is the form
`ppFold_bands` states `powerProduct`'s cells in. -/
theorem subProd_eq_indicator (a S m : Nat) :
    subProd a S m = if ppUpto a S m then 1 else 0 := by
  rw [subProd_eq_ppProd]
  exact FormalRV.Audit.GidneyEkera2021.SemanticProof.ppProd_eq a S m

/-! ### §2b.  ⚠ THE CONTROL — `bit ≤ 1` IS LOAD-BEARING, NOT DECORATION.

Off bits the two spellings genuinely differ, so `subFactor_eq_ppFactor` is not an identity that
would have held for any operands.  This is the witness. -/

theorem the_two_factors_differ_off_bits :
    (1 - 2 * (1 - 1)) ≠ (1 - 2 + 2 * 1) := by decide

/-! ## §4.  ★★★★★★★ `isSubmask` AS A VALUE — the `evalF` half of the bridge.

§1/§2 pinned the parse and proved the ARITHMETIC identical.  This is the step that makes it usable
in a row: the recursive `define`, evaluated through `SExpr.evalF`, IS `subProd` — and therefore
(§2) is GE2021's `ppProd`, the form `SemanticProof.ppFold_bands` states `powerProduct`'s cells in.

⚠ THE FUEL IS `F + (n+1)`, NOT A NUMERAL, AND IT IS IN THE STATEMENT.  Entering the call costs one
level; the recursive call and the two `bit` calls sit at the same depth below it, so the bound grows
by ONE per level — the same accounting `BasisRail.xorN_value_at` carries, for the same reason.  A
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

/-- ★★★★★★★ **`isSubmask(n, s, a)` IS `subProd a s n`**, at fuel `F + (n+1)`. -/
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
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_lit _ _ _ _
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
          (valN_lit _ _ _ _) (by omega)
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
        (hvn _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        have hbA := FormalRV.QParamSpec.BasisRail.bitN_lt_two addr K
        have hbS := FormalRV.QParamSpec.BasisRail.bitN_lt_two mask K
        have hinner : SExpr.evalF gDefs (F + (K+1)) c'
            ((SExpr.lit 1).sub (SExpr.app "bit" [SExpr.var "a",
              (SExpr.var "n").sub (SExpr.lit 1)]))
            = (((1 - bitN addr K : Nat)) : ℂ) :=
          valN_sub _ _ _ _ _ 1 (bitN addr K) (valN_lit _ _ _ _) hba (by omega)
        have hprod : SExpr.evalF gDefs (F + (K+1)) c'
            ((SExpr.app "bit" [SExpr.var "s", (SExpr.var "n").sub (SExpr.lit 1)]).mul
              ((SExpr.lit 1).sub (SExpr.app "bit" [SExpr.var "a",
                (SExpr.var "n").sub (SExpr.lit 1)])))
            = (((bitN mask K * (1 - bitN addr K) : Nat)) : ℂ) :=
          valN_mul _ _ _ _ _ _ _ hbs hinner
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
              (valN_lit _ _ _ _) hprod hle
        exact valN_mul _ _ _ _ _ (subProd addr mask K) (subFactor addr mask K) hrec hfac

/-- ★★★ …and therefore, through §2, `isSubmask` evaluates to GE2021's power product — the exact
form `SemanticProof.ppFold_bands` gives `powerProduct`'s cells in.  This is the join. -/
theorem isSubmask_is_the_power_product (mask addr n F : Nat) (c : Ctx) (Ne Se Ae : SExpr)
    (hN : SExpr.evalF gDefs (F + n) c Ne = (n : ℂ))
    (hS : SExpr.evalF gDefs (F + n) c Se = (mask : ℂ))
    (hA : SExpr.evalF gDefs (F + n) c Ae = (addr : ℂ)) :
    SExpr.evalF gDefs (F + (n+1)) c (SExpr.app "isSubmask" [Ne, Se, Ae])
      = ((ppProd addr mask n : Nat) : ℂ) := by
  rw [isSubmask_value_at mask addr n F c Ne Se Ae hN hS hA, subProd_eq_ppProd]

/-! ## §3.  WHAT `lookupPP` STILL NEEDS — the list, so the next session does not re-derive it.

Done here: the `define` bridge (§1, §2).  Available already, in the OTHER paper's lane:
  * `SemanticProof.ppWhole_basis`  — `powerProduct`'s whole basis action
  * `PowerProduct.ppFold_bands`   — its per-cell value, as `ppUpto`
  * `PowerProduct.pp_lower`       — its lowering
  * `ANF.anf_eval_decodeReg`      — the Möbius identity, if a lane ever needs `lookupVal = T[addr]`
    (⚠ `lookupPP`'s own `ensures` does NOT: it cites `lookupVal`, which is DEFINED as the ANF fold,
     so the row matches the circuit's fold directly and needs no Möbius step)

Still open, in dependency order:
  1. `anfFold` evaluated — the recursive `define` at its fuel, mirroring `Loop2LoopValue` (⚠ cost
     is per-level and must be in the statement, never a numeral).
  2. the table loop `for S . for jOut . if bit(Tanf[tOff+S], jOut) = 1 : CX(ppBase+S, …)` as a
     `BasisFn` map — a doubly-nested `forRange` with a parameter `ite`, so `elab_forRange` twice
     and `Circ.ite` on a `GPred`.
  3. `powerProductRelease` — THE MEASURING HALF, and the real cost.  `H ; measure ; when c : CZ, X`
     per cell, so the row's driver is `specTriple_of_basis_mixture` and the ledger is an `MxLC`.
     GE2021 has NO row for it either (`GE2021.prog` declares the gadget with no `spec`), so this
     one is new in both lanes.
  4. assembly through `SpecTriple.seqWriter` (whose `hpres` is now probed —
     `Audit/CompositionRuleHasTeeth.seqWriter_hpres_has_teeth`).
-/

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
