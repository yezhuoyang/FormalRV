import FormalRV.Examples.Primer.Proof.BasisRows

/-!
# Primer rows: the kickbackCX and djOracle phase rows

This part proves the first two phase rows. `kickbackCX_correct` goes through Rail §14, since its
`ensures` is not a writer (`kickbackCX_ensures_is_not_a_writer`), and uses the sign identity
`neg_one_pow_eq_testBit`. `djOracle_correct` binds DJ's hand-written oracle as the corpus gadget
(`djOracle_defines_corpus`), shows the parsed `djF` is `maskParity` while the fuel lasts
(`djF_eq_maskParity`, `djF_eq_maskParity_needs_the_fuel`), and proves the row. Both rows have a
`*_row_is_satisfiable` witness.
-/

open FormalRV.QParamSpec.BasisZeroAt

namespace FormalRV.QParamSpec.CorpusPrimer

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §9 The first phase row — `kickbackCX`, through Rail §14

Every row above is a BASIS row: `assumes` and `ensures` are both computational-basis writers and
`specTriple_of_basis_relabel` carries them.  `kickbackCX` is the corpus's smallest row that is NOT —
its `assumes` carries a `|−⟩` and its `ensures` carries a `(-1)^v` — so it lands in `specTriple`'s
state-EQUALITY arm and needs Rail §14's `specTriple_of_phase_eigen` instead.

IT IS THE RIGHT FIRST ONE.  Its BODY is a single `CX`, already basis-reachable, so the CIRCUIT
half is free and the entire row is the phase argument.  The survey
(`scripts/surveys/survey_basis_rows.py`) marks it blocked on `NONBASIS-KET` alone, with no
`NONBASIS-GATE` — the only two blocks in the corpus with that signature are this one and
`djOracle`.

THE ROW OWES THREE THINGS, and none is matrix algebra:
  1. the parse pins — all `rfl`, so a drifting `.prog` moves them;
  2. the EIGENVECTOR fact — Rail §14b `cx_minus_eigen`, applied verbatim;
  3. the VALUE step — that the parsed scalar `(-1)^v` IS that eigenvalue.  This is where the
     block's `∀ v < 2` binder earns its keep: `(-1)^v = ±1` matches `Nat.testBit v 0` only
     because `v < 2`, and at `v = 2` the two genuinely diverge. -/

qparmspec_def kickbackCXReq from "FormalRV/Examples/Primer/primer.prog" for "kickbackCX"

/-- **`kickbackCX`'s BODY IS `CX(ctl, tgt)`** — from the FILE. -/
theorem kickbackCX_body :
    (primerGadgets.find? (fun d => d.name == "kickbackCX")).map GadgetDef.body
      = some (Circ.CX (.var "ctl") (.var "tgt")) := rfl

theorem kickbackCX_binders : kickbackCXReq.binders = [("v", some (.lit 2))] := rfl

/-- **`assumes` IS `|v⟩_q[ctl] ⊗ |−⟩_q[tgt]`** — and the right leaf is a `ketMinus`, which is
    precisely why `isBasisWriter` is false and the basis driver cannot reach this row. -/
theorem kickbackCX_assumes : kickbackCXReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                                (.ketMinus (.one .q (.var "tgt")))) } := rfl

/-- **`ensures` IS THE SAME WRITER, TIMES `(-1)^v`** — a `Ket.smul`, so `Assertion.asWriter`
    is `none` and `specTriple` takes the state-EQUALITY branch.  `(-1)^v` parses to
    `.pow (.neg (.lit 1)) (.var "v")`, and `SExpr.evalF`'s `.pow` arm is an INTEGER `zpow`
    (`QParamExpr.lean:394`), not a complex `cpow` — so there is no branch cut anywhere here. -/
theorem kickbackCX_ensures : kickbackCXReq.ensures
    = some { ket := .smul (.pow (.neg (.lit 1)) (.var "v"))
               (.w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                            (.ketMinus (.one .q (.var "tgt"))))) } := rfl

/-- …and therefore the `ensures` is NOT a writer, so the equality branch is the one that fires. -/
theorem kickbackCX_ensures_is_not_a_writer :
    (kickbackCXReq.ensures.bind
      FormalRV.QParamSpec.QParamSpec.Meaning.Assertion.asWriter).isSome = false := rfl

/-- **…AND IT LOWERS TO ONE CNOT.** -/
theorem kickbackCX_lower (dim C T off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("ctl",C),("tgt",T)]
        (Circ.call "kickbackCX" [GExpr.var "ctl", GExpr.var "tgt"] MapExpr.idM)).toBaseCom
          [] dim [("ctl",C),("tgt",T)] off
      = some (Com.embedU (BaseUCom.CNOT (off+C) (off+T))) := rfl

/-- **THE VALUE STEP — `(-1)^v` IS THE KICKBACK SIGN, and ONLY because `v < 2`.**

`cx_minus_eigen` hands back `if <control bit> then -1 else 1`; the corpus writes `(-1)^v`.  They
agree exactly on the binder's range.  At `v = 2` they diverge (`(-1)^2 = 1`, `testBit 2 0 =
false` — agreeing by luck) and at `v = 3` they agree again; the pattern is `v % 2`, so this is a
statement about the BINDER, not an identity. -/
theorem neg_one_pow_eq_testBit (jv : Nat) (h : jv < 2) :
    (-1 : ℂ) ^ (jv : ℤ) = if Nat.testBit jv 0 then (-1 : ℂ) else 1 := by
  interval_cases jv <;> norm_num

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **`kickbackCX` MEETS ITS SPEC — the corpus's first PHASE row, PROVED.**

`CX` into a `|−⟩` target does not entangle: it multiplies the state by `(-1)^{control}` and leaves
it otherwise alone.  Rail §14b `cx_minus_eigen` IS that fact on the parse, Rail §14
`specTriple_of_phase_eigen` turns an eigenvector into the triple, and the only work left in the row
is matching the parsed scalar to the parsed eigenvalue.

The hypotheses are exactly the block's own `requires` (`ctl < dim ∧ tgt < dim ∧ ctl ≠ tgt`);
`hC`/`hT` merely NAME what the context reads the two wire variables as, as `deferMz_correct`'s
do. -/
theorem kickbackCX_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim C T : Nat)
    (hC : ∀ z : ℂ, toN (SExpr.evalF de fuel (c.withVar "v" z) (SExpr.var "ctl")) = C)
    (hT : ∀ z : ℂ, toN (SExpr.evalF de fuel (c.withVar "v" z) (SExpr.var "tgt")) = T)
    (hCd : C < dim) (hTd : T < dim) (hne : C ≠ T) :
    specTriple kickbackCXReq de fuel c dim (Com.embedU (BaseUCom.CNOT C T)) := by
  refine specTriple_of_phase_eigen kickbackCXReq de fuel c dim _ _ _
    kickbackCX_assumes kickbackCX_ensures ?_
  rw [kickbackCX_binders]
  intro jv hjv
  rw [show toN (SExpr.evalF de fuel c (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hjv
  set cc := c.withVar "v" (jv : ℂ) with hcc
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have ri : ∀ n : Nat, toI ((n : ℂ)) = (n : ℤ) := by intro n; simp [toI]
  have hv : SExpr.evalF de fuel cc (SExpr.var "v") = (jv : ℂ) := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  -- the CONTROL's bit, as the parse writes it
  have hbas : basisOf de fuel cc (Writer.ketE (.var "v") (.one .q (.var "ctl")))
      (fun _ => false) C = Nat.testBit jv 0 := by
    have hw : Band.wires de fuel cc (Band.one Space.q (SExpr.var "ctl")) = [C] := by
      simp [Band.wires, hcc, hC]
    simp [basisOf, writeBits, hw, hv, rt, List.zipIdx, setAt]
  -- the EIGENVECTOR fact, from Rail §14b
  have heig := cx_minus_eigen de fuel cc dim
      (Writer.ketE (.var "v") (.one .q (.var "ctl"))) rfl (SExpr.var "tgt") C
      hCd (by rw [hT]; exact hTd) (by rw [hT]; exact hne)
  rw [hT] at heig
  -- the residual `underBinders … []` is DEFINITIONALLY the body, but `rw` is syntactic and
  -- cannot see through it.  `show` is what strips it.
  show uc_eval (BaseUCom.CNOT C T)
        * Ket.toVec de fuel cc dim (.w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                                                (.ketMinus (.one .q (.var "tgt")))))
      = SExpr.evalF de fuel cc ((SExpr.lit 1).neg.pow (SExpr.var "v"))
        • Ket.toVec de fuel cc dim (.w (.tensor (.ketE (.var "v") (.one .q (.var "ctl")))
                                                (.ketMinus (.one .q (.var "tgt")))))
  rw [heig, hbas]
  -- the VALUE step: the parsed `(-1)^v` IS that sign
  congr 1
  simp only [SExpr.evalF, hv, ri, Nat.cast_one]
  exact (neg_one_pow_eq_testBit jv hjv).symm

/-- **THE ANTI-VACUITY WITNESS.**  `kickbackCX_correct`'s five hypotheses are inhabited — at
    `dim = 2`, `ctl = 0`, `tgt = 1`, the smallest instance the gadget's own
    `[q: max(ctl, tgt) + 1]` width admits.  Without this the row could be a theorem about an empty
    hypothesis set (`unsatisfiable-hypothesis-passes-every-gate`). -/
theorem kickbackCX_row_is_satisfiable (de : DefEnv) (fuel : Nat) :
    specTriple kickbackCXReq de fuel
      { vars := [("ctl", (0 : ℂ)), ("tgt", (1 : ℂ))] } 2
      (Com.embedU (BaseUCom.CNOT 0 1)) :=
  kickbackCX_correct de fuel _ 2 0 1
    (fun z => by simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toN, toI])
    (fun z => by simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toN, toI])
    (by omega) (by omega) (by omega)


/-! ## §10 `djOracle` — the circuit half, and the parse is DJ's hand-written oracle

**MEASURED, NOT ASSUMED.**  `primer.prog`'s `djOracle` body is written

    for 0 ≤ i < n:
      if (a >> i) % 2 = 1:
        CX(i, n)

and the parser turns `(a >> i) % 2 = 1` into `GPred.testBit` — so the parse is

    forRange "i" 0 (var "n") (ite (testBit (var "a") (var "i")) (CX (var "i") (var "n")) skip)

which is CHARACTER-IDENTICAL to `FormalRV.Examples.DJ.Spec.djOracle_defines`' hand-written body.
The corpus gadget and the shipped DJ lane are the same circuit, and `djOracle_defines_corpus`
says so by `rfl` rather than by comment.

WHAT THIS BUYS.  `djOracle`'s row is one of only two blocks in the corpus blocked on
`NONBASIS-KET` alone (the other is `kickbackCX`, closed in §9), so its CIRCUIT obligation is the
whole non-mathematical half of the row.  It is discharged here; what remains is the EIGENVALUE, and
that is stated precisely at the end of this section.

The proof is `FormalRV.Examples.DJ.Spec.djOracle_lower_eq`'s, transplanted — NOT re-derived.  The only difference is the
gadget environment (`primerGadgets` vs `djGenv`); every step is the same. -/

qparmspec_def djOracleReq from "FormalRV/Examples/Primer/primer.prog" for "djOracle"

/-- **THE CORPUS'S `djOracle` IS DJ's `djOracle`** — same params, same body, by `rfl`. -/
theorem djOracle_defines_corpus :
    ∃ d : GadgetDef, GadgetEnv.find primerGadgets "djOracle" = some d
      ∧ d.params = ["n", "a"]
      ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.ite (GPred.testBit (.var "a") (.var "i"))
            (Circ.CX (.var "i") (.var "n")) Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **…AND IT LOWERS TO THE CNOT CASCADE**, one `CX(k, n)` exactly where bit `k` of the
    secret is set.  This is the row's CIRCUIT obligation, ∀ `dim`, ∀ `env`, ∀ `off`. -/
theorem djOracle_lower (dim : Nat) (env : VarEnv) (f : Nat) (nE aE : GExpr) (off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] (f + 4) env
        (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off
      = some ((List.range (nE.eval env [])).foldl
          (fun acc k => Com.useq acc
            (if (aE.eval env []).testBit (0 + k)
             then Com.embedU (BaseUCom.CNOT (off + (0 + k)) (off + nE.eval env []))
             else Com.cskip)) Com.cskip) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines_corpus
  show ((FormalRV.QParam.elabAt primerGadgets [] (f + 1 + 1 + 1 + 1) env
      (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_call_idM primerGadgets [] (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((FormalRV.QParam.elabAt primerGadgets [] (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (aE.eval env [])) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env []))) Circ.skip))).toBaseCom [] dim env off) = _
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.lower_unrollAsc_eq (fun k => by
    rw [FormalRV.QParam.elab_ite]
    by_cases hb : (aE.eval env []).testBit (0 + k)
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = true from by
        show Nat.testBit (aE.eval env []) (0 + k) = true
        exact hb]
      rw [if_pos rfl, if_pos hb, FormalRV.QParam.elab_CX]
      rfl
    · rw [show (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
            (("i", (GExpr.lit 0).eval env [] + k) :: env) [] = false from by
        show Nat.testBit (aE.eval env []) (0 + k) = false
        simpa using hb]
      rw [if_neg (by simp), if_neg hb, FormalRV.QParam.elab_skip]
      rfl) _

/-- the spec side, pinned.  `assumes`' LEFT leaf is a RANGE band `q[0,n)`, not the `.one`
    band `kickbackCX` had — `isBasisWriter` is still true of it, so Rail §14b `toVec_tensor_minus`
    applies unchanged and the `|−⟩` normalisation is already paid for. -/
theorem djOracle_assumes : djOracleReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "x") (.range .q (.lit 0) (.var "n")))
                                (.ketMinus (.one .q (.var "n")))) } := rfl

theorem djOracle_ensures : djOracleReq.ensures
    = some { ket := .smul (.pow (.neg (.lit 1)) (.app "djF" [.var "n", .var "a", .var "x"]))
               (.w (.tensor (.ketE (.var "x") (.range .q (.lit 0) (.var "n")))
                            (.ketMinus (.one .q (.var "n"))))) } := rfl

/-! ### §10b The value step — the parsed `djF` is `maskParity`, while the fuel lasts

**`djF` IS A RECURSIVE `define`, AND `.app` IS THE ONLY FUEL-CONSUMING ARM OF `SExpr.evalF`.**
`collectDefines` folds the corpus's two equations

    define djF(0, a, x)   = 0
    define djF(k+1, a, x) = (bit(a, k) * bit(x, k)) ⊕ djF(k, a, x)

into ONE `Defn` with `params = ["k","a","x"]` and body
`iteCmp .eq (var "k") (lit 0) (lit 0) (…)`, spending one fuel unit per level.  So a `∀ N` claim
about `djF(N,a,x)` is **FALSE past the fuel** — it silently bottoms out at `0`
(`recursive-defines-are-fuel-bounded`).

**THE BOUND IS THEREFORE IN THE STATEMENT, NOT IN A COMMENT.**  `N < F` is a hypothesis, and
`djF_eq_maskParity_needs_the_fuel` below is the REFUTATION at `N = F` — proof that the side
condition is doing work rather than decorating the theorem. -/

/-- **THE PARSED `djF` IS `BasisRail.maskParity`.**  Both sides are the same XOR-parity;
    this says the `.prog`'s recursion and the Lean function agree, so the row's `ensures` scalar is
    matched against the FILE and not against a remembered formula. -/
theorem primer_bit_lookup : primerDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem djF_lookup : primerDefs.find? (fun p => p.1 == "djF")
    = some ("djF", { params := ["k","a","x"],
                     body := SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
                       (SExpr.xor
                         (SExpr.mul (.app "bit" [.var "a", .sub (.var "k") (.lit 1)])
                                    (.app "bit" [.var "x", .sub (.var "k") (.lit 1)]))
                         (.app "djF" [.sub (.var "k") (.lit 1), .var "a", .var "x"])) }) := rfl

/-- the `djF` body, named once so the three places that mention it cannot drift apart. -/
private abbrev djFBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.xor
      (SExpr.mul (.app "bit" [.var "a", .sub (.var "k") (.lit 1)])
                 (.app "bit" [.var "x", .sub (.var "k") (.lit 1)]))
      (.app "djF" [.sub (.var "k") (.lit 1), .var "a", .var "x"]))

/-- one `djF` level, at the SAME shape as `maj3_unfold` — SExpr arguments, so the `rfl` that
    closes it is the one `maj3_unfold` already proved works. -/
theorem djF_unfold (F : Nat) (c : Ctx) (kE aE xE : SExpr) :
    SExpr.evalF primerDefs (F+1) c (SExpr.app "djF" [kE, aE, xE])
      = SExpr.evalF primerDefs F
          { c with vars := [("k", SExpr.evalF primerDefs F c kE),
                            ("a", SExpr.evalF primerDefs F c aE),
                            ("x", SExpr.evalF primerDefs F c xE)] ++ c.vars }
          djFBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [djF_lookup]
  rfl

/-- the three parameter lookups in the callee's context — `rfl`, as `majctx_*` are. -/
theorem djctx_k (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("k",p),("a",q),("x",r)] ++ c.vars } : Ctx).lookupVar "k" = p := rfl
theorem djctx_a (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("k",p),("a",q),("x",r)] ++ c.vars } : Ctx).lookupVar "a" = q := rfl
theorem djctx_x (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("k",p),("a",q),("x",r)] ++ c.vars } : Ctx).lookupVar "x" = r := rfl

theorem djF_eq_maskParity (A X : Nat) :
    ∀ N F, N < F → ∀ c : Ctx,
      SExpr.evalF primerDefs F c (SExpr.app "djF" [.lit N, .lit A, .lit X])
        = (((if BasisRail.maskParity A (fun k => Nat.testBit X k) N then 1 else 0 : Nat)) : ℂ) := by
  intro N
  induction N with
  | zero =>
      intro F hF c
      obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
      rw [djF_unfold, evalF_lit_any primerDefs f c 0]
      refine valN_iteCmp_eq primerDefs f _ _ _ _ _ 0 0 _
        (valN_var _ _ _ _ _ (djctx_k c _ _ _)) (evalF_lit_any _ _ _ _)
        (fun _ => evalF_lit_any _ _ _ _) (fun h => absurd rfl h)
  | succ N ih =>
      intro F hF c
      obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
      have hNf : N < f := by omega
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [djF_unfold, evalF_lit_any primerDefs (g+1) c (N+1), evalF_lit_any primerDefs (g+1) c A,
          evalF_lit_any primerDefs (g+1) c X]
      set c' : Ctx := { c with vars := [("k", ((N+1 : Nat) : ℂ)), ("a", ((A : Nat) : ℂ)),
                                        ("x", ((X : Nat) : ℂ))] ++ c.vars } with hc'
      -- the three parameters, at ANY fuel: `evalF` of a `var` never consumes fuel, and the
      --   recursive call below reads them one level DOWN.
      have hk : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "k") = ((N+1 : Nat) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ (djctx_k c _ _ _)
      have ha : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "a") = ((A : Nat) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ (djctx_a c _ _ _)
      have hx : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "x") = ((X : Nat) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ (djctx_x c _ _ _)
      have hkm : ∀ F', SExpr.evalF primerDefs F' c' ((SExpr.var "k").sub (SExpr.lit 1))
          = ((N : Nat) : ℂ) := by
        intro F'
        simpa using
          valN_sub primerDefs F' c' _ _ (N+1) 1 (hk F') (evalF_lit_any _ _ _ _) (by omega)
      refine valN_iteCmp_eq primerDefs (g+1) c' _ _ _ _ (N+1) 0 _ (hk _) (evalF_lit_any _ _ _ _)
        (fun h => absurd h (by omega)) (fun _ => ?_)
      -- the STEP branch: `(bit a (k-1) * bit x (k-1)) ⊕ djF (k-1) a x`
      have hbA : SExpr.evalF primerDefs (g+1) c'
            (.app "bit" [.var "a", (SExpr.var "k").sub (SExpr.lit 1)])
          = ((BasisRail.bitN A N : Nat) : ℂ) :=
        BasisRail.bit_value_gen primerDefs primer_bit_lookup g c' _ _ A N (ha g) (hkm g)
      have hbX : SExpr.evalF primerDefs (g+1) c'
            (.app "bit" [.var "x", (SExpr.var "k").sub (SExpr.lit 1)])
          = ((BasisRail.bitN X N : Nat) : ℂ) :=
        BasisRail.bit_value_gen primerDefs primer_bit_lookup g c' _ _ X N (hx g) (hkm g)
      -- THE FUEL IS SPENT HERE.  The recursive call runs at `g`, one below this level, which is
      --   exactly why the theorem carries `N < F` and cannot be stated without it.
      have hrec : SExpr.evalF primerDefs (g+1) c'
            (.app "djF" [(SExpr.var "k").sub (SExpr.lit 1), .var "a", .var "x"])
          = (((if BasisRail.maskParity A (fun k => Nat.testBit X k) N
                then 1 else 0 : Nat)) : ℂ) := by
        rw [djF_unfold, hkm g, ha g, hx g,
            ← evalF_lit_any primerDefs g c' N, ← evalF_lit_any primerDefs g c' A,
            ← evalF_lit_any primerDefs g c' X, ← djF_unfold]
        exact ih (g+1) hNf c'
      rw [valN_xor primerDefs (g+1) c' _ _ _ _
            (evalF_mul_nat primerDefs (g+1) c' _ _ _ _ hbA hbX) hrec]
      congr 1
      simp only [BasisRail.maskParity, BasisRail.bitN]
      by_cases h1 : Nat.testBit A N <;> by_cases h2 : Nat.testBit X N <;>
        by_cases h3 : BasisRail.maskParity A (fun k => Nat.testBit X k) N <;>
        simp [h1, h2, h3] <;> decide

/-- **THE FUEL SIDE CONDITION IS NOT DECORATION — HERE IS THE REFUTATION AT `N = F`.**

At `N = F = 1` the parsed `djF(1,1,1)` evaluates to `0` while the parity it is supposed to compute
is `1`: the recursive `.app` hits `| 0, _, .app _ _ => 0` and the whole thing silently bottoms out.
That is the `recursive-defines-are-fuel-bounded` failure, exhibited rather than asserted — without
`N < F` the theorem above would be FALSE, and false quietly. -/
theorem djF_eq_maskParity_needs_the_fuel (c : Ctx) :
    SExpr.evalF primerDefs 1 c (SExpr.app "djF" [.lit 1, .lit 1, .lit 1]) = 0
      ∧ BasisRail.maskParity 1 (fun k => Nat.testBit 1 k) 1 = true := by
  refine ⟨?_, by simp [BasisRail.maskParity]⟩
  rw [djF_unfold]
  norm_num [djFBody, SExpr.evalF, cmpHolds, Ctx.lookupVar, toN, toI]

/-! ### §10c `djOracle` meets its spec — the corpus's second phase row -/

theorem djOracle_binders :
    djOracleReq.binders = [("x", some (.pow (.lit 2) (.var "n")))] := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **THE DEUTSCH–JOZSA ORACLE MEETS ITS SPEC, ∀ `dim`, ∀ `n`, ∀ secret `a`.**

The oracle writes `(-1)^{a·x}` onto a basis input band with the target in `|−⟩`, and leaves the
state otherwise alone.  Three facts and no matrix algebra:

  * Rail §14c `cnotCascade_minusAt` — the CNOT cascade's EIGENVALUE, and the extracted unitary;
  * Rail §9 `basisOf_range_eval` — what the parsed `|x⟩_q[0,n)` writes on each wire;
  * §10b `djF_eq_maskParity` — the parsed scalar IS that eigenvalue.

`N < F` is the FUEL bound `djF` forces, and `djF_eq_maskParity_needs_the_fuel` refutes the
theorem at `N = F`.  It is a real hypothesis, not a formality.

`hn`/`ha` are stated at EVERY fuel because a `var` lookup consumes none — and the recursive `djF`
call reads them one level down, where a fuel-`F`-only hypothesis would not reach. -/
theorem djOracle_correct (F : Nat) (c : Ctx) (dim N A : Nat)
    (hF : N < F) (hNd : N + 1 ≤ dim)
    (hn : ∀ (F' : Nat) (z : ℂ),
      SExpr.evalF primerDefs F' (c.withVar "x" z) (SExpr.var "n") = (N : ℂ))
    (ha : ∀ (F' : Nat) (z : ℂ),
      SExpr.evalF primerDefs F' (c.withVar "x" z) (SExpr.var "a") = (A : ℂ)) :
    specTriple djOracleReq primerDefs F c dim
      ((List.range N).foldl (fun acc k => Com.useq acc
          (if A.testBit k then Com.embedU (BaseUCom.CNOT k N) else Com.cskip)) Com.cskip) := by
  have hNdim : N < dim := by omega
  have hd : 0 < dim := by omega
  have hcell : ∀ k, k < N → k < dim ∧ k ≠ N := fun k hk => ⟨by omega, by omega⟩
  obtain ⟨F0, rfl⟩ : ∃ F0, F = F0 + 1 := ⟨F - 1, by omega⟩
  -- the EXTRACTED unitary does not depend on the binder, so it is obtained once, outside.
  obtain ⟨u, hu, -⟩ :=
    BasisRail.cnotCascade_minusAt dim N A hd hNdim (fun _ => false) N hcell
  refine BasisRail.specTriple_of_phase_eigen_com djOracleReq primerDefs (F0+1) c dim hd _ u hu
    _ _ djOracle_assumes djOracle_ensures ?_
  rw [djOracle_binders]
  intro jx _
  set c' : Ctx := c.withVar "x" ((jx : Nat) : ℂ) with hc'
  have hxv : ∀ F', SExpr.evalF primerDefs F' c' (SExpr.var "x") = ((jx : Nat) : ℂ) := by
    intro F'; refine valN_var _ _ _ _ _ ?_; simp [hc', Ctx.withVar, Ctx.lookupVar]
  have hnN : toN (SExpr.evalF primerDefs (F0+1) c' (SExpr.var "n")) = N :=
    valN_toN (hn _ _)
  -- the ASSUMES state, through Rail §14b
  have hpre : Ket.toVec primerDefs (F0+1) c' dim
        (.w (.tensor (.ketE (.var "x") (.range .q (.lit 0) (.var "n")))
                     (.ketMinus (.one .q (.var "n")))))
      = FormalRV.QParamSpec.Basis.minusAt dim N
          (basisOf primerDefs (F0+1) c'
            (Writer.ketE (.var "x") (.range .q (.lit 0) (.var "n"))) (fun _ => false)) := by
    rw [BasisRail.toVec_tensor_minus primerDefs (F0+1) c' dim _ rfl (SExpr.var "n"), hnN]
  set g : BasisFn := basisOf primerDefs (F0+1) c'
      (Writer.ketE (.var "x") (.range .q (.lit 0) (.var "n"))) (fun _ => false) with hgdef
  -- what the parsed band writes, below the band
  have hgk : ∀ k, k < N → g k = Nat.testBit jx k := by
    intro k hk
    rw [hgdef, BasisRail.basisOf_range_eval primerDefs (F0+1) c' _ _ N jx k (hn _ _) (hxv _),
        if_pos hk]
  -- the CASCADE's eigenvalue
  obtain ⟨u', hu', hact⟩ := BasisRail.cnotCascade_minusAt dim N A hd hNdim g N hcell
  have huu : u' = u := Option.some_inj.mp (hu'.symm.trans hu)
  rw [huu] at hact
  -- the PARSED scalar is that eigenvalue
  have hdjf : SExpr.evalF primerDefs (F0+1) c'
        (SExpr.app "djF" [.var "n", .var "a", .var "x"])
      = (((if BasisRail.maskParity A (fun k => Nat.testBit jx k) N
            then 1 else 0 : Nat)) : ℂ) := by
    rw [djF_unfold, hn F0 _, ha F0 _, hxv F0,
        ← evalF_lit_any primerDefs F0 c' N, ← evalF_lit_any primerDefs F0 c' A,
        ← evalF_lit_any primerDefs F0 c' jx, ← djF_unfold]
    exact djF_eq_maskParity A jx N (F0+1) hF c'
  have hpar : BasisRail.maskParity A g N
      = BasisRail.maskParity A (fun k => Nat.testBit jx k) N :=
    BasisRail.maskParity_congr A g _ N hgk
  show uc_eval u * Ket.toVec primerDefs (F0+1) c' dim _
      = SExpr.evalF primerDefs (F0+1) c' _ • Ket.toVec primerDefs (F0+1) c' dim _
  rw [hpre, hact, hpar]
  congr 1
  symm
  rw [show SExpr.evalF primerDefs (F0+1) c'
          ((SExpr.lit 1).neg.pow (SExpr.app "djF" [.var "n", .var "a", .var "x"]))
        = (SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1).neg)
          ^ toI (SExpr.evalF primerDefs (F0+1) c'
              (SExpr.app "djF" [.var "n", .var "a", .var "x"]))
      from by conv_lhs => rw [SExpr.evalF]]
  rw [hdjf,
      show SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1).neg = (-1 : ℂ) from by
        rw [show SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1).neg
              = -(SExpr.evalF primerDefs (F0+1) c' (SExpr.lit 1))
            from by conv_lhs => rw [SExpr.evalF]]
        rw [evalF_lit_any]; norm_num,
      show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
  by_cases hp : BasisRail.maskParity A (fun k => Nat.testBit jx k) N <;> simp [hp]

/-- **THE ANTI-VACUITY WITNESS.**  `djOracle_correct`'s four hypotheses are inhabited — at
    `n = 1`, `a = 1`, `dim = 2`, `F = 2`.  The secret is `1`, not `0`: at `a = 0` the cascade is
    all-`cskip` and the row would hold for the trivial reason, exercising neither the eigenvalue
    nor the fuel. -/
theorem djOracle_row_is_satisfiable :
    specTriple djOracleReq primerDefs 2
      { vars := [("n", ((1 : Nat) : ℂ)), ("a", ((1 : Nat) : ℂ))] } 2
      ((List.range 1).foldl (fun acc k => Com.useq acc
          (if (1 : Nat).testBit k then Com.embedU (BaseUCom.CNOT k 1) else Com.cskip))
        Com.cskip) :=
  djOracle_correct 2 _ 2 1 1 (by omega) (by omega)
    (fun _ _ => by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
    (fun _ _ => by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])

end FormalRV.QParamSpec.CorpusPrimer
