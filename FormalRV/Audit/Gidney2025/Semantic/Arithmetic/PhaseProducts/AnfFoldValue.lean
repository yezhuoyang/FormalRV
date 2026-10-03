/-
  FormalRV.Audit.Gidney2025.Semantic.AnfFoldValue —
  ★★★★★★ **STEP 2 OF `lookupPP`: `anfFold` — the value its `ensures` cites — AS A NUMBER.**

  `lookupPP`'s `ensures` writes `bitXor(W, y, lookupVal(a, W, tOff, addr))`, and

      define lookupVal(a, W, tOff, addr) = anfFold(2^a, a, W, tOff, addr)
      define anfFold(0, …)               = 0
      define anfFold(s+1, a, W, tOff, addr)
        = bitXor(W, anfFold(s, a, W, tOff, addr), isSubmask(a, s, addr) * Tanf[tOff + s])

  ★ NO MÖBIUS STEP IS NEEDED.  `Arithmetic/PowerProductLookup/ANF.anf_eval_decodeReg` proves
  `⊕ ANF coefficients = T[decodeReg addr]`, but the `ensures` cites `lookupVal`, which IS the fold —
  so the row matches the circuit's own accumulation directly.

  ── §1 `bitXor`, §2 `anfFold`, §3 ⚠ THE FUEL, WHICH IS THE FINDING ──────────
  `bitXor` is character-for-character `BasisRail.xorN` with `k` renamed `n`, so §1 is that proof
  mirrored — it cannot be re-used directly, because the lookup hypothesis pins the NAME and the
  recursion VARIABLE into the body term.
-/
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.SubmaskIsPowerProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.AnfFold

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.QParamSpec.BasisRail
  (bitN xorNN bit_value_gen valN_var valN_lit valN_sub valN_add valN_mul valN_xor valN_pow
   valN_iteCmp_eq valN_toN)
open FormalRV.Audit.Gidney2025.SubmaskPP (subProd)
open FormalRV.Audit.Gidney2025.SubmaskPP (g_bit_lookup_at)

/-- `define bitXor(0,x,y) = 0` / `bitXor(n+1,x,y) = bitXor(n,x,y) + (bit(x,n) ⊕ bit(y,n))*2^n` -/
def bitXorBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (SExpr.var "n") (SExpr.lit 0) (SExpr.lit 0)
    (SExpr.add
      (SExpr.app "bitXor" [(SExpr.var "n").sub (SExpr.lit 1), SExpr.var "x", SExpr.var "y"])
      (SExpr.mul
        (SExpr.xor (SExpr.app "bit" [SExpr.var "x", (SExpr.var "n").sub (SExpr.lit 1)])
                   (SExpr.app "bit" [SExpr.var "y", (SExpr.var "n").sub (SExpr.lit 1)]))
        (SExpr.pow (SExpr.lit 2) ((SExpr.var "n").sub (SExpr.lit 1)))))

theorem g_bitXor_lookup : gDefs.find? (fun p => p.1 == "bitXor")
    = some ("bitXor", { params := ["n","x","y"], body := bitXorBody }) := rfl

/-- `define anfFold(0,…) = 0` /
    `anfFold(s+1,a,W,tOff,addr) = bitXor(W, anfFold(s,…), isSubmask(a,s,addr) * Tanf[tOff+s])` -/
def anfFoldBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (SExpr.var "s") (SExpr.lit 0) (SExpr.lit 0)
    (SExpr.app "bitXor"
      [ SExpr.var "W"
      , SExpr.app "anfFold"
          [(SExpr.var "s").sub (SExpr.lit 1), SExpr.var "a", SExpr.var "W",
           SExpr.var "tOff", SExpr.var "addr"]
      , SExpr.mul
          (SExpr.app "isSubmask"
            [SExpr.var "a", (SExpr.var "s").sub (SExpr.lit 1), SExpr.var "addr"])
          (SExpr.idx "Tanf" ((SExpr.var "tOff").add ((SExpr.var "s").sub (SExpr.lit 1)))) ])

theorem g_anfFold_lookup : gDefs.find? (fun p => p.1 == "anfFold")
    = some ("anfFold", { params := ["s","a","W","tOff","addr"], body := anfFoldBody }) := rfl


/-! ## §1.  `bitXor` AS A VALUE — `xorNN`, at fuel `F + (n+1)`.

⚠ A MIRROR OF `BasisRail.xorN_value_at`, NOT A REUSE OF IT.  The two bodies are identical up to
renaming `k` to `n`, but `xorN_value_at`'s hypothesis pins `("xorN", {params := ["k","x","y"],
body := xorNBody})` — the name and the recursion variable are INSIDE the term, so the lemma does not
apply to `bitXor`.  (A version generic over both would serve `xorN` ×5, `xorLow` ×2, `andN` ×2,
`bitAnd` and `bitXor` — 11 of the corpus's live Σ-fold defines. Worth extracting; not done here.) -/

theorem bitXor_unfold (F : Nat) (c : Ctx) (Ne Xe Ye : SExpr) :
    SExpr.evalF gDefs (F+1) c (SExpr.app "bitXor" [Ne, Xe, Ye])
      = SExpr.evalF gDefs F
          { c with vars := [("n", SExpr.evalF gDefs F c Ne),
                            ("x", SExpr.evalF gDefs F c Xe),
                            ("y", SExpr.evalF gDefs F c Ye)] ++ c.vars }
          bitXorBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [g_bitXor_lookup]
  rfl

/-- ★★★★★★ **`bitXor(n, x, y)` IS `xorNN n x y`**, at fuel `F + (n+1)`. -/
theorem bitXor_value_at (x y : Nat) :
    ∀ (n F : Nat) (c : Ctx) (Ne Xe Ye : SExpr),
      SExpr.evalF gDefs (F + n) c Ne = (n : ℂ) →
      SExpr.evalF gDefs (F + n) c Xe = (x : ℂ) →
      SExpr.evalF gDefs (F + n) c Ye = (y : ℂ) →
      SExpr.evalF gDefs (F + (n+1)) c (SExpr.app "bitXor" [Ne, Xe, Ye])
        = ((xorNN n x y : Nat) : ℂ) := by
  intro n
  induction n with
  | zero =>
      intro F c Ne Xe Ye hN _ _
      simp only [Nat.add_zero] at hN
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, bitXor_unfold F c Ne Xe Ye, hN]
      refine valN_iteCmp_eq gDefs F _ _ _ _ _ 0 0 (xorNN 0 x y)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_lit _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ne Xe Ye hN hX hY
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, bitXor_unfold (F + (K+1)) c Ne Xe Ye, hN, hX, hY]
      set c' : Ctx := { c with vars := [("n", ((K+1:Nat):ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))]
                              ++ c.vars } with hc'
      have hvn : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "n") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvy : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "y") = ((y:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF gDefs f c' ((SExpr.var "n").sub (SExpr.lit 1))
          = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub gDefs f c' (SExpr.var "n") (SExpr.lit 1) (K+1) 1 (hvn f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF gDefs (F + (K+1)) c'
          (SExpr.app "bitXor" [(SExpr.var "n").sub (SExpr.lit 1), SExpr.var "x", SExpr.var "y"])
          = ((xorNN K x y : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvx _) (hvy _)
      have hbx : SExpr.evalF gDefs (F + (K+1)) c'
          (SExpr.app "bit" [SExpr.var "x", (SExpr.var "n").sub (SExpr.lit 1)])
          = ((bitN x K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen gDefs g_bit_lookup_at (F+K) c' _ _ x K (hvx _) (hpred _)
      have hby : SExpr.evalF gDefs (F + (K+1)) c'
          (SExpr.app "bit" [SExpr.var "y", (SExpr.var "n").sub (SExpr.lit 1)])
          = ((bitN y K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen gDefs g_bit_lookup_at (F+K) c' _ _ y K (hvy _) (hpred _)
      refine valN_iteCmp_eq gDefs (F + (K+1)) c' _ _ _ _ (K+1) 0 (xorNN (K+1) x y)
        (hvn _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        exact valN_add _ _ _ _ _ (xorNN K x y) ((Nat.xor (bitN x K) (bitN y K)) * 2^K) hrec
          (valN_mul _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hbx hby)
            (valN_pow _ _ _ _ _ 2 K (valN_lit _ _ _ _) (hpred _)))


/-! ## §2.  `anfFold` AS A VALUE.

⚠⚠ **THE FUEL IS `s*(W+2) + a + 1`, AND THAT IS THE POINT OF THIS SECTION.**  Each level of the
recursion costs `W + 2` — one to enter `anfFold`, and `W + 1` for the `bitXor` call that combines
the accumulator with this monomial's contribution — plus a one-off `a + 1` for the `isSubmask` call
sitting under every level.  Read the cost off the body, never guess it. -/

/-- the Lean model of the fold.  ⚠ ARGUMENT ORDER: the `.prog` writes `isSubmask(a, s, addr)`,
whose formals are `(n, s, a) = (bound, mask, address)` — so it is `subProd addr s a`, address FIRST
in our spelling and the recursion bound LAST. -/
def anfFoldN (tanf : Nat → Nat) (a W tOff addr : Nat) : Nat → Nat
  | 0     => 0
  | s + 1 => xorNN W (anfFoldN tanf a W tOff addr s) (subProd addr s a * tanf (tOff + s))

/-- the fuel one level of `anfFold` needs, above `F`. -/
def anfFuel (a W s : Nat) : Nat := s * (W + 2) + a + 1

theorem anfFold_unfold (F : Nat) (c : Ctx) (Se Ae We Te ADe : SExpr) :
    SExpr.evalF gDefs (F+1) c (SExpr.app "anfFold" [Se, Ae, We, Te, ADe])
      = SExpr.evalF gDefs F
          { c with vars := [("s", SExpr.evalF gDefs F c Se),
                            ("a", SExpr.evalF gDefs F c Ae),
                            ("W", SExpr.evalF gDefs F c We),
                            ("tOff", SExpr.evalF gDefs F c Te),
                            ("addr", SExpr.evalF gDefs F c ADe)] ++ c.vars }
          anfFoldBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [g_anfFold_lookup]
  rfl

/-- ★★★★★★★ **`anfFold(s, a, W, tOff, addr)` IS `anfFoldN tanf a W tOff addr s`**, at fuel
`F + anfFuel a W s + 1`. -/
theorem anfFold_value_at (tanf : Nat → Nat) (a W tOff addr : Nat) :
    ∀ (s F : Nat) (c : Ctx) (Se Ae We Te ADe : SExpr),
      (∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ)) →
      SExpr.evalF gDefs (F + anfFuel a W s) c Se = (s : ℂ) →
      SExpr.evalF gDefs (F + anfFuel a W s) c Ae = (a : ℂ) →
      SExpr.evalF gDefs (F + anfFuel a W s) c We = (W : ℂ) →
      SExpr.evalF gDefs (F + anfFuel a W s) c Te = (tOff : ℂ) →
      SExpr.evalF gDefs (F + anfFuel a W s) c ADe = (addr : ℂ) →
      SExpr.evalF gDefs (F + anfFuel a W s + 1) c
          (SExpr.app "anfFold" [Se, Ae, We, Te, ADe])
        = ((anfFoldN tanf a W tOff addr s : Nat) : ℂ) := by
  intro s
  induction s with
  | zero =>
      intro F c Se Ae We Te ADe _ hS _ _ _ _
      rw [anfFold_unfold (F + anfFuel a W 0) c Se Ae We Te ADe, hS]
      refine valN_iteCmp_eq gDefs (F + anfFuel a W 0) _ _ _ _ _ 0 0
        (anfFoldN tanf a W tOff addr 0) (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_lit _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Se Ae We Te ADe harr hS hA hW hT hAD
      rw [anfFold_unfold (F + anfFuel a W (K+1)) c Se Ae We Te ADe, hS, hA, hW, hT, hAD]
      set c' : Ctx := { c with vars := [("s", ((K+1:Nat):ℂ)), ("a", ((a:Nat):ℂ)),
                                        ("W", ((W:Nat):ℂ)), ("tOff", ((tOff:Nat):ℂ)),
                                        ("addr", ((addr:Nat):ℂ))] ++ c.vars } with hc'
      have harr' : ∀ j, c'.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := harr
      have hvs : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "s") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hva : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "a") = ((a:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvw : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "W") = ((W:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvt : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "tOff") = ((tOff:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvad : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "addr") = ((addr:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF gDefs f c' ((SExpr.var "s").sub (SExpr.lit 1))
          = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub gDefs f c' (SExpr.var "s") (SExpr.lit 1) (K+1) 1 (hvs f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      -- ★ THE FUEL ALGEBRA, read off the body and checked here rather than guessed.
      --   Entering `anfFold` costs 1; the `bitXor` that combines the accumulator with this
      --   monomial costs `W + 1`.  So one level costs `W + 2`, and the base carries the `a + 1`
      --   the `isSubmask` under every level needs.
      have hFp : F + anfFuel a W (K+1) = (F + K*(W+2) + a + 2) + (W + 1) := by
        simp only [anfFuel]; ring_nf
      have hIH : F + W + anfFuel a W K + 1 = (F + K*(W+2) + a + 2) + W := by
        simp only [anfFuel]; ring_nf
      have hrec : SExpr.evalF gDefs ((F + K*(W+2) + a + 2) + W) c'
          (SExpr.app "anfFold" [(SExpr.var "s").sub (SExpr.lit 1), SExpr.var "a",
             SExpr.var "W", SExpr.var "tOff", SExpr.var "addr"])
          = ((anfFoldN tanf a W tOff addr K : Nat) : ℂ) := by
        rw [← hIH]
        exact ih (F + W) c' _ _ _ _ _ harr' (hpred _) (hva _) (hvw _) (hvt _) (hvad _)
      -- ★ the table entry — `.idx` reads `arrs`, which the extended context inherits.
      have hTanf : ∀ f, SExpr.evalF gDefs f c'
          (SExpr.idx "Tanf" ((SExpr.var "tOff").add ((SExpr.var "s").sub (SExpr.lit 1))))
          = ((tanf (tOff + K) : Nat) : ℂ) := by
        intro f
        have hidx : toN (SExpr.evalF gDefs f c'
            ((SExpr.var "tOff").add ((SExpr.var "s").sub (SExpr.lit 1)))) = tOff + K := by
          rw [valN_add gDefs f c' _ _ tOff K (hvt f) (hpred f)]
          simp only [toN, toI_natCast, Int.toNat_natCast]
        rw [evalF_idx_any gDefs f c' "Tanf" _, hidx]
        exact harr' (tOff + K)
      -- ★ the `isSubmask` factor, at the argument fuel `bitXor` demands
      have hsubFuel : (F + K*(W+2) + a + 2) + W = (F + K*(W+2) + W + 1) + (a + 1) := by omega
      have hsub : SExpr.evalF gDefs ((F + K*(W+2) + a + 2) + W) c'
          (SExpr.app "isSubmask" [SExpr.var "a", (SExpr.var "s").sub (SExpr.lit 1),
             SExpr.var "addr"])
          = ((subProd addr K a : Nat) : ℂ) := by
        rw [hsubFuel]
        exact FormalRV.Audit.Gidney2025.SubmaskPP.isSubmask_value_at K addr a
          (F + K*(W+2) + W + 1) c' _ _ _ (hva _) (hpred _) (hvad _)
      refine valN_iteCmp_eq gDefs (F + anfFuel a W (K+1)) c' _ _ _ _ (K+1) 0
        (anfFoldN tanf a W tOff addr (K+1)) (hvs _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        rw [hFp]
        exact bitXor_value_at (anfFoldN tanf a W tOff addr K)
          (subProd addr K a * tanf (tOff + K)) W (F + K*(W+2) + a + 2) c' _ _ _
          (hvw _) hrec
          (valN_mul _ _ _ _ _ (subProd addr K a) (tanf (tOff + K)) hsub (hTanf _))


/-! ## §3.  ⚠⚠⚠ `lookupVal` — AND ITS FUEL IS EXPONENTIAL IN `a`.

    define lookupVal(a, W, tOff, addr) = anfFold(2^a, a, W, tOff, addr)

`lookupPP`'s `ensures` cites `lookupVal`.  Substituting `s := 2^a` into §2's bound, the fuel it
needs is

        F + 2^a * (W + 2) + a + 2

— **exponential in the window size `a`**, because the ANF fold runs over all `2^a` monomials and
each trip costs a `bitXor` over `W` bits.

⚠⚠ **WHAT THAT MEANS FOR THE ROW, STATED PLAINLY.**  `SExpr.evalF` returns `0` for a `define` call
once the fuel runs out (`RecursiveDefinesAndFuel.app_at_zero_fuel_is_zero`).  So a consumer that
evaluates this block's `ensures` at a NUMERAL fuel — 64 is the tree's usual choice — gets the true
value only while `2^a * (W + 2) + a + 2 < 64`, i.e. for very small windows.  At `a = 4, W = 4`
that is `16 * 6 + 6 = 102 > 64`.

★ THIS IS NOT A DEFECT IN THE PROOF BELOW — the bound is IN the statement, which is exactly the
discipline (`a-rows-fuel-is-its-ensures-text-not-its-circuit`).  It is a constraint on how the
`lookupPP` row may be CONSUMED, and it is recorded here so the next lane does not discover it by
finding a green row that means `0 = 0`.

⇒ The fuel-flat respelling is available and is the fix if it is ever wanted:
`Σ s < 2^a . isSubmask(a, s, addr) * Tanf[tOff + s]` accumulated per output bit, which
`Audit/RecursiveDefinesAndFuel.xorNSigma_value` shows costs `F + 1` regardless of the bound. -/

def lookupValBody : SExpr :=
  SExpr.app "anfFold"
    [SExpr.pow (SExpr.lit 2) (SExpr.var "a"), SExpr.var "a", SExpr.var "W",
     SExpr.var "tOff", SExpr.var "addr"]

theorem g_lookupVal_lookup : gDefs.find? (fun p => p.1 == "lookupVal")
    = some ("lookupVal", { params := ["a","W","tOff","addr"], body := lookupValBody }) := rfl

/-- ★★★★★★★ **`lookupVal(a, W, tOff, addr)` IS THE ANF FOLD OVER ALL `2^a` MONOMIALS** — the value
`lookupPP`'s `ensures` writes into the output band.  ⚠ Fuel `F + anfFuel a W (2^a) + 2`, i.e.
`F + 2^a*(W+2) + a + 3`: EXPONENTIAL IN `a`, and in the statement where it belongs. -/
theorem lookupVal_value_at (tanf : Nat → Nat) (a W tOff addr F : Nat) (c : Ctx)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ))
    (Ae We Te ADe : SExpr)
    (hA : ∀ f, SExpr.evalF gDefs f c Ae = (a : ℂ))
    (hW : ∀ f, SExpr.evalF gDefs f c We = (W : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f c Te = (tOff : ℂ))
    (hAD : ∀ f, SExpr.evalF gDefs f c ADe = (addr : ℂ)) :
    SExpr.evalF gDefs (F + anfFuel a W (2^a) + 2) c
        (SExpr.app "lookupVal" [Ae, We, Te, ADe])
      = ((anfFoldN tanf a W tOff addr (2^a) : Nat) : ℂ) := by
  have hunf : SExpr.evalF gDefs (F + anfFuel a W (2^a) + 2) c
      (SExpr.app "lookupVal" [Ae, We, Te, ADe])
      = SExpr.evalF gDefs (F + anfFuel a W (2^a) + 1)
          { c with vars := [("a", SExpr.evalF gDefs (F + anfFuel a W (2^a) + 1) c Ae),
                            ("W", SExpr.evalF gDefs (F + anfFuel a W (2^a) + 1) c We),
                            ("tOff", SExpr.evalF gDefs (F + anfFuel a W (2^a) + 1) c Te),
                            ("addr", SExpr.evalF gDefs (F + anfFuel a W (2^a) + 1) c ADe)]
                           ++ c.vars }
          lookupValBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [g_lookupVal_lookup]
    rfl
  rw [hunf, hA, hW, hT, hAD]
  set c' : Ctx := { c with vars := [("a", ((a:Nat):ℂ)), ("W", ((W:Nat):ℂ)),
                                    ("tOff", ((tOff:Nat):ℂ)), ("addr", ((addr:Nat):ℂ))]
                           ++ c.vars } with hc'
  have harr' : ∀ j, c'.lookupArr "Tanf" j = ((tanf j : Nat) : ℂ) := harr
  have hva : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "a") = ((a:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvw : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "W") = ((W:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvt : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "tOff") = ((tOff:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvad : ∀ f, SExpr.evalF gDefs f c' (SExpr.var "addr") = ((addr:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpow : ∀ f, SExpr.evalF gDefs f c' (SExpr.pow (SExpr.lit 2) (SExpr.var "a"))
      = ((2^a : Nat) : ℂ) :=
    fun f => valN_pow _ _ _ _ _ 2 a (valN_lit _ _ _ _) (hva f)
  exact anfFold_value_at tanf a W tOff addr (2^a) F c' _ _ _ _ _ harr'
    (hpow _) (hva _) (hvw _) (hvt _) (hvad _)

/-! ## §4.  WHAT `lookupPP` STILL NEEDS.

DONE: the `powerProduct` stage (GE2021's lane, reused), the `isSubmask` bridge
(`SubmaskIsPowerProduct`), and now the whole VALUE side — `bitXor`, `anfFold`, `lookupVal`.

REMAINING, in order:
  1. the table loop `for S . for jOut . if bit(Tanf[tOff+S], jOut) = 1 : CX(ppBase+S, …)` as a
     `BasisFn` map — a doubly-nested `forRange` with a parameter `ite`.
  2. `powerProductRelease` — THE MEASURING HALF, and the real remaining cost.  `H ; measure ;
     when c : CZ, X` per cell ⇒ driver `specTriple_of_basis_mixture`, ledger an `MxLC`.
     ⚠ GE2021 has NO row for it either (its `.prog` declares the gadget with no `spec`), so
     nothing transports and it is new in both lanes.
  3. assembly through `SpecTriple.seqWriter` (its `hpres` is probed —
     `Audit/CompositionRuleHasTeeth.seqWriter_hpres_has_teeth`). -/

#verify_clean FormalRV.Audit.Gidney2025.AnfFold.g_bitXor_lookup
#verify_clean FormalRV.Audit.Gidney2025.AnfFold.g_anfFold_lookup
#verify_clean FormalRV.Audit.Gidney2025.AnfFold.g_lookupVal_lookup
#verify_clean FormalRV.Audit.Gidney2025.AnfFold.bitXor_value_at
#verify_clean FormalRV.Audit.Gidney2025.AnfFold.anfFold_value_at
#verify_clean FormalRV.Audit.Gidney2025.AnfFold.lookupVal_value_at

end FormalRV.Audit.Gidney2025.AnfFold
