/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceWindowed — ★★★★★★
  **`FormalRV/Arithmetic/Windowed/windowed.prog`, BOUND TO LEAN AND PRICED FOR THE FIRST TIME.**

  ⚠⚠ **NOTHING HAD EVER PRICED A ROW OF THIS FILE.**  Like `babbushqrom.prog`, it was recorded once
  as *"NO FILE EXISTS"* and once as *"every row surveyed AGREES"*.  It has 42 gadgets and parses,
  but it had no `prog_env` anywhere in the tree — so **a survey was all anyone had, and a survey is
  not a pricing.**

  ★ CLOSED HERE: the six non-Gray rows — `wdCopyWindow`, `wdLookupAddAt`, `wdWindowStep`,
  `wdWindowedMul`, `wdWindowedMulCircuit`, `wdComposedModExp`.  Measured through `Circ.cost?`
  FIRST, at `(w,W,bits,numWin,numMults) = (2,4,3,2,2)` over the table `[5,3,9,14,6,1,12,7]`:
  `(266,38,46)`, `(266,38,50)`, `(532,76,98)`, `(532,76,92)`, `(1064,152,184)`.  All agree with
  `windowed.prog`.  No `.prog` line was touched.

  ## ★★ THE WHOLE FILE RESTS ON TWO CROSS-`prog_env` TRANSPORTS, AND BOTH ARE `rfl`

  `windowed.prog` opens `use ../UnaryLookup/unarylookup.prog`, which itself opens
  `use ../Cuccaro/cuccaro.prog`.  `use` SPLICES TEXTUALLY, so:

    * `CorpusArithResourceSmall.ccAdder_cost` (stated over `runway.prog`'s env) and
    * `CorpusArithResourceUnaryLookupIter.ulMultiIteration_cost` (stated over `unarylookup.prog`'s)

  both transport to `wdG` **by `rfl`**, at symbolic width, base and fuel.  §1 is that transport and
  it is six lines.  ⚠ Neither is re-proved here and neither may be: re-deriving `ulMultiIteration`
  in this lane would be a second rail for a fact the tree proves once.

  ## ★ `readCliff` IS `ulMultiIteration`'s CLIFFORD, AND THE `.prog` SAYS SO IN SO MANY WORDS

  `windowed.prog` declares
  `define readCliff(w, W, tOff) = Σ v < 2^w . ((2 * (w − popc(w, v))) + popc(W, T[tOff + v]))`,
  which is **the same `SExpr` tree** as `ulMultiIteration`'s `clifford` line.  So the spec side
  needs no new Σ machinery — §2 peels the `define` and hands the body to
  `CorpusArithResourceUnaryLookupIter.v_mi_gen`, which was generalised over the `DefEnv` for
  exactly this.  ⚠ THE FUEL GOES UP BY ONE PER `define` ENTERED: `readCliff` calls `popc` which
  calls `bit`, so a row naming `readCliff` states at `F+3`, not `F+2`.

  ⚠⚠ THE TABLE IS ADDRESSED ABSOLUTELY.  Window `j` reads rows `tOff + j·2^w + v`, so both the
  circuit-side (`ArrEnv`) and spec-side (`Ctx.lookupArr`) hypotheses are stated at an ABSOLUTE
  index `TVa : Nat → Nat`.  A per-window relative table would have made `wdWindowedMul`'s Σ
  unstatable.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  Five of these six
  blocks declare EXACTLY those five, so (unlike every other Arithmetic lane) there is almost
  nothing here that dispatches to `True`.  `wdCopyWindow` is the exception and its two `trivial`s
  are on their own lines.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing `windowed.prog`,
  change THIS file or the `rfl`-pinned parses below keep the OLD text.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
import FormalRV.Arithmetic.Corpus.CorpusArithResourceGrayWalk
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceWindowed

open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (v_mi_gen list_range_map_sum)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq cost_unrollAsc_const)

/-! ## §1 ★★★★★★ THE FILE, AS A PARSE — and the two transports it rests on -/

prog_env wdG from "FormalRV/Arithmetic/Windowed/windowed.prog"
qparmspec_defs wdD from "FormalRV/Arithmetic/Windowed/windowed.prog"

/-- ⚠ ANTI-DRIFT: the file's gadget count, pinned. -/
theorem wdG_is_the_file : wdG.length = 42 := rfl

/-- ★★★★★ **`ccAdder` COSTS `2n`/`14n`/`4n` OVER `windowed.prog`'s OWN ENV.**  Cited verbatim from
    the runway lane through a two-step `use` chain; the transport is `rfl`. -/
theorem ccAdder_cost (N B F : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (elabAt wdG aenv (F+9) eenv
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccAdder_cost N B F eenv lenv aenv

/-- ★★★★★★ **`ulMultiIteration`'s WHOLE Σ COLUMN, OVER `windowed.prog`'s ENV.**  Same `rfl`. -/
theorem ulMultiIteration_cost (F W WD PB PS TO : Nat) (env : VarEnv) (aenv : ArrEnv)
    (TV : Nat → Nat)
    (hTa : ∀ (v : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit TO) (GExpr.lit v))) = TV v) :
    Circ.cost? env aenv (elabAt wdG aenv (F+14) env
        (Circ.call "ulMultiIteration"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM))
      = some { t := ∑ _k ∈ Finset.range (2^W), 14*W,
               toff := ∑ _k ∈ Finset.range (2^W), 2*W,
               cliff := ∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TV v) WD),
               rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter.ulMultiIteration_cost
    F W WD PB PS TO env aenv TV hTa

/-- `popc` and `bit` reach this file through the two-step `use` chain. -/
theorem wd_popc_lookup : wdD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem wd_bit_lookup : wdD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl


/-! ## §2 ★★★★★★ `readCliff` AS A VALUE — the `define` peel, then a rail that already exists -/

/-- the `readCliff` body, read out of the parse.  ★ It is `ulMultiIteration`'s `clifford` tree,
    character for character — which is why §2.3 is a citation and not a proof. -/
abbrev readCliffBody : SExpr :=
  SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
    (SExpr.add
      (SExpr.mul (SExpr.lit 2)
        (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
      (SExpr.app "popc" [SExpr.var "W",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))

/-- §2.1 the `define` IS this.  `rfl`, so it is the parse. -/
theorem wd_readCliff_lookup : wdD.find? (fun p => p.1 == "readCliff")
    = some ("readCliff", { params := ["w","W","tOff"], body := readCliffBody }) := rfl

/-- §2.2 the `.app` peel — one unit of fuel enters the `define`. -/
theorem readCliff_unfold (F : Nat) (c : Ctx) (We WWe Te : SExpr) :
    SExpr.evalF wdD (F+1) c (SExpr.app "readCliff" [We, WWe, Te])
      = SExpr.evalF wdD F
          { c with vars := [("w", SExpr.evalF wdD F c We), ("W", SExpr.evalF wdD F c WWe),
                            ("tOff", SExpr.evalF wdD F c Te)] ++ c.vars }
          readCliffBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [wd_readCliff_lookup]; rfl

/-- §2.3 ★★★★★★ **`readCliff(w, W, tOff)` EVALUATES TO `ulMultiIteration`'s Σ.**
    ⚠ THE FUEL IS `F+3`: one unit enters `readCliff`, one enters `popc`, one enters `bit`.  A row
    stated at `F+2` would bottom out inside the Σ and read `0` at every summand — a well-typed
    FALSE claim, silently. -/
theorem v_readCliff (F : Nat) (c : Ctx) (W WD TO : Nat) (TVa : Nat → Nat)
    (We WWe Te : SExpr)
    (hW : SExpr.evalF wdD (F+2) c We = ((W : ℕ) : ℂ))
    (hWD : SExpr.evalF wdD (F+2) c WWe = ((WD : ℕ) : ℂ))
    (hTO : SExpr.evalF wdD (F+2) c Te = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) c (SExpr.app "readCliff" [We, WWe, Te])
      = (((∑ v ∈ Finset.range (2^W),
            (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) : Nat) : ℂ) := by
  rw [readCliff_unfold (F+2) c We WWe Te, hW, hWD, hTO]
  exact v_mi_gen wdD wd_popc_lookup wd_bit_lookup F
    { c with vars := [("w", ((W : ℕ) : ℂ)), ("W", ((WD : ℕ) : ℂ)),
                      ("tOff", ((TO : ℕ) : ℂ))] ++ c.vars }
    W WD TO (fun v => TVa (TO + v)) rfl rfl rfl (fun j => hTc (TO + j))


/-! ## §3 `wdCopyWindow` — `w` CXs, the one row here with no table in it -/

qparmspec_def rCW from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdCopyWindow"

theorem wdCopyWindow_resource_is_the_parse :
    rCW.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.var "w"),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.var "w"),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "w"))] := rfl

theorem wdCopyWindow_resource_is_not_empty : rCW.resource ≠ [] := by
  rw [wdCopyWindow_resource_is_the_parse]; simp

/-- ★ a CONSTANT-cell loop: the cell is one `CX` whatever `i` is, so this is
    `cost_unrollAsc_const` and `hg` is `fun _ => rfl`. -/
theorem wdCopyWindow_cost_G (F : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (wE ybE jE : GExpr) :
    Circ.cost? lenv aenv (elabAt wdG aenv (F+4) env
        (Circ.call "wdCopyWindow" [wE, ybE, jE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := wE.eval env aenv, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt wdG aenv (F+2) (("i", 0+k) :: env)
        (Circ.CX (GExpr.add (GExpr.add (GExpr.lit (ybE.eval env aenv))
              (GExpr.mul (GExpr.lit (jE.eval env aenv)) (GExpr.lit (wE.eval env aenv))))
            (GExpr.var "i"))
          (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.var "i")))))
      (wE.eval env aenv)).costN? 0 lenv aenv = _
  rw [cost_unrollAsc_const lenv aenv 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (wE.eval env aenv)]
  simp

theorem wdCopyWindow_cost (F W YB J : Nat) (env lenv : VarEnv) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (elabAt wdG aenv (F+4) env
        (Circ.call "wdCopyWindow" [GExpr.lit W, GExpr.lit YB, GExpr.lit J] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := W, rot := 0, meas := 0 } :=
  wdCopyWindow_cost_G F env lenv aenv (GExpr.lit W) (GExpr.lit YB) (GExpr.lit J)

theorem wdCopyWindow_specCostOK (F : Nat) (c : Ctx) (W : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) :
    specCostOK rCW wdD F c { t := 0, toff := 0, cliff := W, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [wdCopyWindow_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := W) (valN_var _ _ _ _ _ hw)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

theorem wdCopyWindow_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ W) :
    ¬ specCostOK rCW wdD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "w") ∈ rCW.resource := by
    rw [wdCopyWindow_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF wdD F c (SExpr.var "w")) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := W) (valN_var _ _ _ _ _ hw)] at h2
  exact hk (by exact_mod_cast h2)

theorem wdCopyWindow_refutes_five_at_three (F : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK rCW wdD F c { cliff := 5 } :=
  wdCopyWindow_refutes_a_wrong_clifford F c 3 hw { cliff := 5 } (by decide)

#print axioms wdCopyWindow_cost_G
#print axioms wdCopyWindow_specCostOK
#print axioms wdCopyWindow_refutes_a_wrong_clifford


/-! ## §4 ★★★★★ `wdLookupAddAt` — `read ⨾ add ⨾ read`, and the read is the Σ

⚠ THE FUEL IS DOMINATED BY `ulMultiIteration`, which needs `F+14` because ITS `groundAfter`
certificate must be a numeral above the cell's call depth.  Two of them in a three-statement body
puts this row at `F+17`.  Nothing here is deep; the number just accumulates.

⚠ STATED IN A GENERAL `toE` — `wdWindowedMul` passes `tOff + j·2^w`, an EXPRESSION, and a
literal-only lemma could not be cited at the loop cell (the `isDefEq` blowup, one lane over). -/

qparmspec_def rLA from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdLookupAddAt"

theorem wdLookupAddAt_resource_is_the_parse :
    rLA.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 4) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 28) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))),
         (ResKey.clifford,
           SExpr.add
             (SExpr.mul (SExpr.lit 2)
               (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
             (SExpr.mul (SExpr.lit 4) (SExpr.var "bits"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdLookupAddAt_resource_is_not_empty : rLA.resource ≠ [] := by
  rw [wdLookupAddAt_resource_is_the_parse]; simp

theorem wdLookupAddAt_cost_G (F W WD BITS QS : Nat) (toE : GExpr) (TVa : Nat → Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    Circ.cost? env aenv (elabAt wdG aenv (F+17) env
        (Circ.call "wdLookupAddAt"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, GExpr.lit QS, toE] MapExpr.idM))
      = some { t := (∑ _k ∈ Finset.range (2^W), 14*W) + (14*BITS
                      + (∑ _k ∈ Finset.range (2^W), 14*W)),
               toff := (∑ _k ∈ Finset.range (2^W), 2*W) + (2*BITS
                      + (∑ _k ∈ Finset.range (2^W), 2*W)),
               cliff := (∑ v ∈ Finset.range (2^W),
                           (2*(W - popcN v W) + popcN (TVa ((toE.eval env aenv) + v)) WD))
                        + (4*BITS
                          + (∑ v ∈ Finset.range (2^W),
                              (2*(W - popcN v W) + popcN (TVa ((toE.eval env aenv) + v)) WD))),
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt wdG aenv (F+15) env (Circ.call "ulMultiIteration"
        [GExpr.lit W, GExpr.lit WD, GExpr.lit (QS + 2), GExpr.lit 2,
         GExpr.lit (toE.eval env aenv)] MapExpr.idM))
      (Circ.seq
        (elabAt wdG aenv (F+14) env (Circ.call "ccAdder"
          [GExpr.lit BITS, GExpr.lit QS] MapExpr.idM))
        (elabAt wdG aenv (F+14) env (Circ.call "ulMultiIteration"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit (QS + 2), GExpr.lit 2,
           GExpr.lit (toE.eval env aenv)] MapExpr.idM)))).costN? 0 env aenv = _
  refine Eq.trans (cost_seq
    (ulMultiIteration_cost (F+1) W WD (QS+2) 2 (toE.eval env aenv) env aenv
      (fun v => TVa ((toE.eval env aenv) + v)) (fun v e => hTa (toE.eval env aenv) v e))
    (cost_seq (ccAdder_cost BITS QS (F+5) env env aenv)
      (ulMultiIteration_cost F W WD (QS+2) 2 (toE.eval env aenv) env aenv
        (fun v => TVa ((toE.eval env aenv) + v))
        (fun v e => hTa (toE.eval env aenv) v e)))) ?_
  -- ★ the row is STATED in the shape `cost_seq` produces, so `cost_add_eq` alone closes it and
  --   no arithmetic normalisation is needed.  The `specCostOK` below is what tidies the sums.
  simp only [cost_add_eq]

/-- ★ the `clifford` line as a VALUE. -/
theorem v_la (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) c
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
          (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
      = (((2 * (∑ v ∈ Finset.range (2^W),
             (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS : Nat)) : ℂ) :=
  valN_add wdD (F+3) c _ _
    (2 * (∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TVa (TO + v)) WD))) (4*BITS)
    (valN_mul wdD (F+3) c _ _ 2 _ (valN_lit _ _ _ _)
      (v_readCliff F c W WD TO TVa _ _ _ (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hwd)
        (valN_var _ _ _ _ _ hto) hTc))
    (valN_mul wdD (F+3) c _ _ 4 BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))

/-- ★ the `toffoli`/`t` lines as values — `m·w·2^w + k·bits`. -/
theorem v_wpow (F : Nat) (c : Ctx) (W BITS m k : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) :
    SExpr.evalF wdD F c
        (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit m) (SExpr.var "w"))
          (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) (SExpr.mul (SExpr.lit k) (SExpr.var "bits")))
      = (((m*W*2^W + k*BITS : Nat)) : ℂ) :=
  valN_add wdD F c _ _ (m*W*2^W) (k*BITS)
    (valN_mul wdD F c _ _ (m*W) (2^W)
      (valN_mul wdD F c _ _ m W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
      (valN_pow wdD F c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw)))
    (valN_mul wdD F c _ _ k BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))

theorem wdLookupAddAt_specCostOK (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rLA wdD (F+3) c
      { t := 28*W*2^W + 14*BITS, toff := 4*W*2^W + 2*BITS,
        cliff := 2 * (∑ v ∈ Finset.range (2^W),
                   (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [wdLookupAddAt_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*W*2^W + 2*BITS) (v_wpow (F+3) c W BITS 4 2 hw hb)
  · exact toI_of_natCast_eq (m := 28*W*2^W + 14*BITS) (v_wpow (F+3) c W BITS 28 14 hw hb)
  · exact toI_of_natCast_eq
      (m := 2 * (∑ v ∈ Finset.range (2^W),
              (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS)
      (v_la F c W WD BITS TO TVa hw hwd hb hto hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem wdLookupAddAt_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD BITS TO : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ))
    (k : Cost)
    (hk : k.cliff ≠ 2 * (∑ v ∈ Finset.range (2^W),
             (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS) :
    ¬ specCostOK rLA wdD (F+3) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add
        (SExpr.mul (SExpr.lit 2)
          (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
        (SExpr.mul (SExpr.lit 4) (SExpr.var "bits"))) ∈ rLA.resource := by
    rw [wdLookupAddAt_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF wdD (F+3) c
      (SExpr.add
        (SExpr.mul (SExpr.lit 2)
          (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
        (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))) := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := 2 * (∑ v ∈ Finset.range (2^W),
                (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS)
        (v_la F c W WD BITS TO TVa hw hwd hb hto hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at the MEASURED point `(w,W,bits) = (2,4,3)`, table `[5,3,9,14]`, `tOff = 0`:
    the Σ is `17`, so the true `clifford` is `2·17 + 12 = 46` — the number `Circ.cost?` printed. -/
theorem wdLookupAddAt_refutes_five_at_the_measured_point (F : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((2 : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((4 : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((3 : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((0 : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((([5,3,9,14].getD i 0) : ℕ) : ℂ)) :
    ¬ specCostOK rLA wdD (F+3) c { cliff := 5 } :=
  wdLookupAddAt_refutes_a_wrong_clifford F c 2 4 3 0 (fun i => [5,3,9,14].getD i 0)
    hw hwd hb hto hTc { cliff := 5 } (by decide)

theorem the_measured_lookupAddAt_clifford :
    2 * (∑ v ∈ Finset.range (2^2),
      (2*(2 - popcN v 2) + popcN ([5,3,9,14].getD (0 + v) 0) 4)) + 4*3 = 46 := by decide

#print axioms wdLookupAddAt_cost_G
#print axioms wdLookupAddAt_specCostOK
#print axioms wdLookupAddAt_refutes_a_wrong_clifford


/-! ## §5 `wdWindowStep` — copy the window in, read-and-add, copy it back out

⚠ STATED IN GENERAL `jE` AND `toE`.  `wdWindowedMul` passes the loop binder for `j` and
`tOff + j·2^w` for the offset, both EXPRESSIONS; a literal-only lemma could not be cited at the
cell without forcing the `isDefEq` expansion. -/

qparmspec_def rWS from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdWindowStep"

theorem wdWindowStep_resource_is_the_parse :
    rWS.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 4) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 28) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.mul (SExpr.lit 2)
                 (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
               (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
             (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdWindowStep_resource_is_not_empty : rWS.resource ≠ [] := by
  rw [wdWindowStep_resource_is_the_parse]; simp

/-- ★ the priced parse, at a general window index and a general table offset. -/
theorem wdWindowStep_cost_G (F W WD BITS : Nat) (qsE ybE jE toE : GExpr) (TVa : Nat → Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    Circ.cost? env aenv (elabAt wdG aenv (F+20) env
        (Circ.call "wdWindowStep"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, qsE, ybE, jE, toE]
          MapExpr.idM))
      = some { t := 28*W*2^W + 14*BITS, toff := 4*W*2^W + 2*BITS,
               cliff := 2 * (∑ v ∈ Finset.range (2^W),
                          (2*(W - popcN v W) + popcN (TVa ((toE.eval env aenv) + v)) WD))
                        + 4*BITS + 2*W,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt wdG aenv (F+18) env (Circ.call "wdCopyWindow"
        [GExpr.lit W, GExpr.lit (ybE.eval env aenv), GExpr.lit (jE.eval env aenv)] MapExpr.idM))
      (Circ.seq
        (elabAt wdG aenv (F+17) env (Circ.call "wdLookupAddAt"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, GExpr.lit (qsE.eval env aenv),
           GExpr.lit (toE.eval env aenv)] MapExpr.idM))
        (elabAt wdG aenv (F+17) env (Circ.call "wdCopyWindow"
          [GExpr.lit W, GExpr.lit (ybE.eval env aenv), GExpr.lit (jE.eval env aenv)]
          MapExpr.idM)))).costN? 0 env aenv = _
  refine Eq.trans (cost_seq
    (wdCopyWindow_cost (F+14) W (ybE.eval env aenv) (jE.eval env aenv) env env aenv)
    (cost_seq
      (wdLookupAddAt_cost_G F W WD BITS (qsE.eval env aenv) (GExpr.lit (toE.eval env aenv))
        TVa env aenv hTa)
      (wdCopyWindow_cost (F+13) W (ybE.eval env aenv) (jE.eval env aenv) env env aenv))) ?_
  -- ⚠ `ring`, NOT `omega`: the `t`/`toff` keys carry `2^W * (14*W)` on one side and `28*W*2^W`
  --   on the other, and omega cannot multiply two variables — it returns a spurious
  --   counterexample rather than failing on the shape.
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  and_intros <;> first | trivial | ring | omega

/-- ★ the `clifford` line as a VALUE. -/
theorem v_ws (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) c
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))
      = (((2 * (∑ v ∈ Finset.range (2^W),
             (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS + 2*W : Nat)) : ℂ) :=
  valN_add wdD (F+3) c _ _
    (2 * (∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS)
    (2*W)
    (v_la F c W WD BITS TO TVa hw hwd hb hto hTc)
    (valN_mul wdD (F+3) c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))

theorem wdWindowStep_specCostOK (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rWS wdD (F+3) c
      { t := 28*W*2^W + 14*BITS, toff := 4*W*2^W + 2*BITS,
        cliff := 2 * (∑ v ∈ Finset.range (2^W),
                   (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS + 2*W,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [wdWindowStep_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*W*2^W + 2*BITS) (v_wpow (F+3) c W BITS 4 2 hw hb)
  · exact toI_of_natCast_eq (m := 28*W*2^W + 14*BITS) (v_wpow (F+3) c W BITS 28 14 hw hb)
  · exact toI_of_natCast_eq
      (m := 2 * (∑ v ∈ Finset.range (2^W),
              (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS + 2*W)
      (v_ws F c W WD BITS TO TVa hw hwd hb hto hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem wdWindowStep_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD BITS TO : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ))
    (k : Cost)
    (hk : k.cliff ≠ 2 * (∑ v ∈ Finset.range (2^W),
             (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS + 2*W) :
    ¬ specCostOK rWS wdD (F+3) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
          (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
        (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))) ∈ rWS.resource := by
    rw [wdWindowStep_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF wdD (F+3) c
      (SExpr.add
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
          (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
        (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))) := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := 2 * (∑ v ∈ Finset.range (2^W),
                (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS + 2*W)
        (v_ws F c W WD BITS TO TVa hw hwd hb hto hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at the MEASURED point: `2·17 + 12 + 4 = 50`, which is what `Circ.cost?` printed. -/
theorem wdWindowStep_refutes_five_at_the_measured_point (F : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((2 : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((4 : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((3 : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((0 : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((([5,3,9,14].getD i 0) : ℕ) : ℂ)) :
    ¬ specCostOK rWS wdD (F+3) c { cliff := 5 } :=
  wdWindowStep_refutes_a_wrong_clifford F c 2 4 3 0 (fun i => [5,3,9,14].getD i 0)
    hw hwd hb hto hTc { cliff := 5 } (by decide)

theorem the_measured_windowStep_clifford :
    2 * (∑ v ∈ Finset.range (2^2),
      (2*(2 - popcN v 2) + popcN ([5,3,9,14].getD (0 + v) 0) 4)) + 4*3 + 2*2 = 50 := by decide

#print axioms wdWindowStep_cost_G
#print axioms wdWindowStep_specCostOK
#print axioms wdWindowStep_refutes_a_wrong_clifford


/-! ## §6 ★★★★★★ `wdWindowedMul` — THE OUTER Σ, over windows

★ `for 0 ≤ j < numWin: wdWindowStep(…, tOff + j·2^w)`.  The cell's cost VARIES with `j` — through
the table offset, and only through it — so this is `cost_call_forRange_sum_env` again.

⚠⚠ THIS IS A Σ OF Σs.  Each window's `clifford` is itself `2·readCliff(…) + 4·bits + 2·w`, and
`readCliff` is a Σ over table rows.  The two layers never interact: the outer one is the loop rule,
the inner one is `v_readCliff`, and `evalF_sum_nat` composes them.

⚠ `fc = 24` — `groundAfter` must descend `wdWindowStep → wdLookupAddAt → ulMultiIteration →
ulIteration → …` to a primitive, and its fuel must be a NUMERAL. -/

qparmspec_def rWM from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdWindowedMul"

theorem wdWindowedMul_resource_is_the_parse :
    rWM.resource
      = [(ResKey.toffoli,
           SExpr.mul (SExpr.var "numWin")
             (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 4) (SExpr.var "w"))
               (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
               (SExpr.mul (SExpr.lit 2) (SExpr.var "bits")))),
         (ResKey.t,
           SExpr.mul (SExpr.var "numWin")
             (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 28) (SExpr.var "w"))
               (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
               (SExpr.mul (SExpr.lit 14) (SExpr.var "bits")))),
         (ResKey.clifford,
           SExpr.sum "j" (SExpr.var "numWin")
             (SExpr.add
               (SExpr.add
                 (SExpr.mul (SExpr.lit 2)
                   (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W",
                     SExpr.add (SExpr.var "tOff")
                       (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
                 (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
               (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdWindowedMul_resource_is_not_empty : rWM.resource ≠ [] := by
  rw [wdWindowedMul_resource_is_the_parse]; simp

/-- one window's clifford, as a function of the window index — the summand of both halves. -/
abbrev winCliff (W WD BITS : Nat) (TVa : Nat → Nat) (TO : Nat) (j : Nat) : Nat :=
  2 * (∑ v ∈ Finset.range (2^W),
    (2*(W - popcN v W) + popcN (TVa (TO + j * 2^W + v)) WD)) + 4*BITS + 2*W

theorem wdWindowedMul_cost (F W WD BITS NW TO : Nat) (qsE ybE : GExpr) (TVa : Nat → Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    Circ.cost? env aenv (elabAt wdG aenv (F+26) env
        (Circ.call "wdWindowedMul"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, qsE, ybE,
           GExpr.lit NW, GExpr.lit TO] MapExpr.idM))
      = some { t := ∑ _j ∈ Finset.range NW, (28*W*2^W + 14*BITS),
               toff := ∑ _j ∈ Finset.range NW, (4*W*2^W + 2*BITS),
               cliff := ∑ j ∈ Finset.range NW, winCliff W WD BITS TVa TO j,
               rot := 0, meas := 0 } := by
  have hstep := FormalRV.QParamSpec.CostCallLoop.cost_call_forRange_sum_env
    (genv := wdG) (aenv := aenv) env env (F+24) 24
    (name := "wdWindowedMul") rfl
    [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, qsE, ybE,
     GExpr.lit NW, GExpr.lit TO]
    (m := MapExpr.idM) rfl rfl
    (v := "j") (lo := GExpr.lit 0) (hi := GExpr.lit NW)
    (cell := Circ.call "wdWindowStep"
      [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, GExpr.lit (qsE.eval env aenv),
       GExpr.lit (ybE.eval env aenv), GExpr.var "j",
       GExpr.add (GExpr.lit TO)
         (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.lit W)))] MapExpr.idM)
    rfl (by omega) rfl
    (fun j => ({ t := 28*W*2^W + 14*BITS, toff := 4*W*2^W + 2*BITS,
                 cliff := 2 * (∑ v ∈ Finset.range (2^W),
                            (2*(W - popcN v W) + popcN (TVa (TO + (0+j) * 2^W + v)) WD))
                          + 4*BITS + 2*W,
                 rot := 0, meas := 0 } : Cost))
    (fun j => wdWindowStep_cost_G (F+4) W WD BITS
      (GExpr.lit (qsE.eval env aenv)) (GExpr.lit (ybE.eval env aenv)) (GExpr.var "j")
      (GExpr.add (GExpr.lit TO)
        (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.lit W))))
      TVa (("j", 0 + j) :: env) aenv hTa)
  refine Eq.trans hstep ?_
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, winCliff]

/-- ★ ONE WINDOW'S `clifford`, AS A VALUE, at an arbitrary binder value for `j`.
    ⚠ `WWe` is the `readCliff` WIDTH ARGUMENT and it is a PARAMETER here on purpose:
    `wdWindowedMul` passes `W` and `wdWindowedMulCircuit` passes `bits`.  Writing the lemma twice
    would have made that substitution invisible. -/
theorem v_winSummand (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat) (WWe : SExpr)
    (j : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hWWe : ∀ x : ℂ, SExpr.evalF wdD (F+2) (c.withVar "j" x) WWe = ((WD : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) (c.withVar "j" ((j : ℕ) : ℂ))
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", WWe,
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))
      = ((winCliff W WD BITS TVa TO j : Nat) : ℂ) := by
  have hw' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "w" = ((W : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hw
  have hb' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "bits" = ((BITS : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hb
  have hto' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TO : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hto
  have hj' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "j" = ((j : ℕ) : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hTc' : ∀ i, (c.withVar "j" ((j : ℕ) : ℂ)).lookupArr "T" i = ((TVa i : ℕ) : ℂ) := by
    intro i; simpa [Ctx.withVar] using hTc i
  have hoff : SExpr.evalF wdD (F+2) (c.withVar "j" ((j : ℕ) : ℂ))
      (SExpr.add (SExpr.var "tOff")
        (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))))
      = (((TO + j * 2^W : Nat)) : ℂ) :=
    valN_add wdD (F+2) _ _ _ TO (j * 2^W) (valN_var _ _ _ _ _ hto')
      (valN_mul wdD (F+2) _ _ _ j (2^W) (valN_var _ _ _ _ _ hj')
        (valN_pow wdD (F+2) _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw')))
  refine valN_add wdD (F+3) _ _ _ _ (2*W) ?_
    (valN_mul wdD (F+3) _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw'))
  refine valN_add wdD (F+3) _ _ _ _ (4*BITS) ?_
    (valN_mul wdD (F+3) _ _ _ 4 BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb'))
  refine valN_mul wdD (F+3) _ _ _ 2 _ (valN_lit _ _ _ _) ?_
  refine Eq.trans (v_readCliff F (c.withVar "j" ((j : ℕ) : ℂ)) W WD (TO + j * 2^W) TVa
    _ _ _ (valN_var _ _ _ _ _ hw') (hWWe _) hoff hTc') ?_
  norm_num [Nat.add_assoc]

theorem wdWindowedMul_specCostOK (F : Nat) (c : Ctx) (W WD BITS TO NW : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rWM wdD (F+3) c
      { t := NW * (28*W*2^W + 14*BITS), toff := NW * (4*W*2^W + 2*BITS),
        cliff := ∑ j ∈ Finset.range NW, winCliff W WD BITS TVa TO j,
        rot := 0, meas := 0 } := by
  have hsum : SExpr.evalF wdD (F+3) c
      (SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))
      = (((∑ j ∈ Finset.range NW, winCliff W WD BITS TVa TO j : Nat)) : ℂ) := by
    rw [evalF_sum_nat wdD (F+3) c "j" _ _ NW (fun j => winCliff W WD BITS TVa TO j)
      (valN_toN (valN_var _ _ _ _ _ hnw))
      (fun j _ => v_winSummand F c W WD BITS TO TVa (SExpr.var "W") j hw hb hto
        (fun x => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hwd)) hTc),
      list_range_map_sum]
  intro key val hmem
  rw [wdWindowedMul_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := NW * (4*W*2^W + 2*BITS))
      (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw) (v_wpow (F+3) c W BITS 4 2 hw hb))
  · exact toI_of_natCast_eq (m := NW * (28*W*2^W + 14*BITS))
      (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw) (v_wpow (F+3) c W BITS 28 14 hw hb))
  · exact toI_of_natCast_eq (m := ∑ j ∈ Finset.range NW, winCliff W WD BITS TVa TO j) hsum
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem wdWindowedMul_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD BITS TO NW : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ ∑ j ∈ Finset.range NW, winCliff W WD BITS TVa TO j) :
    ¬ specCostOK rWM wdD (F+3) c k := by
  intro h
  have hsum : SExpr.evalF wdD (F+3) c
      (SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))
      = (((∑ j ∈ Finset.range NW, winCliff W WD BITS TVa TO j : Nat)) : ℂ) := by
    rw [evalF_sum_nat wdD (F+3) c "j" _ _ NW (fun j => winCliff W WD BITS TVa TO j)
      (valN_toN (valN_var _ _ _ _ _ hnw))
      (fun j _ => v_winSummand F c W WD BITS TO TVa (SExpr.var "W") j hw hb hto
        (fun x => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hwd)) hTc),
      list_range_map_sum]
  have hmem : (ResKey.clifford,
      SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "W",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))) ∈ rWM.resource := by
    rw [wdWindowedMul_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq (m := ∑ j ∈ Finset.range NW, winCliff W WD BITS TVa TO j) hsum] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at the MEASURED point `(w,W,bits,numWin) = (2,4,3,2)` over `[5,3,9,14,6,1,12,7]`:
    window 0 costs `2·17+12+4 = 50`, window 1 costs `2·16+12+4 = 48`, total `98` — the number
    `Circ.cost?` printed. -/
theorem the_measured_windowedMul_clifford :
    (∑ j ∈ Finset.range 2,
      winCliff 2 4 3 (fun i => [5,3,9,14,6,1,12,7].getD i 0) 0 j) = 98 := by decide

#print axioms wdWindowedMul_cost
#print axioms wdWindowedMul_specCostOK
#print axioms wdWindowedMul_refutes_a_wrong_clifford


/-! ## §7 `wdWindowedMulCircuit` — the same loop at a FIXED wire layout, and `W := bits`

⚠⚠ THE WIDTH ARGUMENT CHANGES.  The body calls `wdWindowedMul(w, bits, bits, …)`, so the table's
word width is `bits`, not a free `W` — and the `resource` line says `readCliff(w, bits, …)`
accordingly.  §6's `v_winSummand` is parameterised by that argument for exactly this reason; a
copied lemma would have hidden the substitution.

⚠ The step is `elab_call_idM` and NOT a `show` through `Circ.cost?`: a body that is itself a CALL
makes `isDefEq` walk the whole callee expansion (the trap recorded at `ccSubConst_cost`). -/

qparmspec_def rWMC from "FormalRV/Arithmetic/Windowed/windowed.prog"
  for "wdWindowedMulCircuit"

theorem wdWindowedMulCircuit_resource_is_the_parse :
    rWMC.resource
      = [(ResKey.toffoli,
           SExpr.mul (SExpr.var "numWin")
             (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 4) (SExpr.var "w"))
               (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
               (SExpr.mul (SExpr.lit 2) (SExpr.var "bits")))),
         (ResKey.t,
           SExpr.mul (SExpr.var "numWin")
             (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 28) (SExpr.var "w"))
               (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
               (SExpr.mul (SExpr.lit 14) (SExpr.var "bits")))),
         (ResKey.clifford,
           SExpr.sum "j" (SExpr.var "numWin")
             (SExpr.add
               (SExpr.add
                 (SExpr.mul (SExpr.lit 2)
                   (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                     SExpr.add (SExpr.var "tOff")
                       (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
                 (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
               (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdWindowedMulCircuit_resource_is_not_empty : rWMC.resource ≠ [] := by
  rw [wdWindowedMulCircuit_resource_is_the_parse]; simp

theorem wdWindowedMulCircuit_cost (F W BITS NW TO : Nat) (TVa : Nat → Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    Circ.cost? env aenv (elabAt wdG aenv (F+27) env
        (Circ.call "wdWindowedMulCircuit"
          [GExpr.lit W, GExpr.lit BITS, GExpr.lit NW, GExpr.lit TO] MapExpr.idM))
      = some { t := ∑ _j ∈ Finset.range NW, (28*W*2^W + 14*BITS),
               toff := ∑ _j ∈ Finset.range NW, (4*W*2^W + 2*BITS),
               cliff := ∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j,
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := wdG) (aenv := aenv) (f := F+26) (env := env)
        (n := "wdWindowedMulCircuit") rfl
        [GExpr.lit W, GExpr.lit BITS, GExpr.lit NW, GExpr.lit TO] rfl]
  rw [show (Circ.substE _ _ : Circ)
        = Circ.call "wdWindowedMul"
            [GExpr.lit W, GExpr.lit BITS, GExpr.lit BITS,
             GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.lit W)),
             GExpr.add (GExpr.add (GExpr.add (GExpr.lit 1)
               (GExpr.mul (GExpr.lit 2) (GExpr.lit W)))
               (GExpr.mul (GExpr.lit 2) (GExpr.lit BITS))) (GExpr.lit 1),
             GExpr.lit NW, GExpr.lit TO] MapExpr.idM from rfl]
  exact wdWindowedMul_cost F W BITS BITS NW TO
    (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.lit W)))
    (GExpr.add (GExpr.add (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.lit W)))
      (GExpr.mul (GExpr.lit 2) (GExpr.lit BITS))) (GExpr.lit 1))
    TVa env aenv hTa

theorem wdWindowedMulCircuit_specCostOK (F : Nat) (c : Ctx) (W BITS TO NW : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rWMC wdD (F+3) c
      { t := NW * (28*W*2^W + 14*BITS), toff := NW * (4*W*2^W + 2*BITS),
        cliff := ∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j,
        rot := 0, meas := 0 } := by
  have hsum : SExpr.evalF wdD (F+3) c
      (SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))
      = (((∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j : Nat)) : ℂ) := by
    rw [evalF_sum_nat wdD (F+3) c "j" _ _ NW (fun j => winCliff W BITS BITS TVa TO j)
      (valN_toN (valN_var _ _ _ _ _ hnw))
      (fun j _ => v_winSummand F c W BITS BITS TO TVa (SExpr.var "bits") j hw hb hto
        (fun x => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hb)) hTc),
      list_range_map_sum]
  intro key val hmem
  rw [wdWindowedMulCircuit_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := NW * (4*W*2^W + 2*BITS))
      (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw) (v_wpow (F+3) c W BITS 4 2 hw hb))
  · exact toI_of_natCast_eq (m := NW * (28*W*2^W + 14*BITS))
      (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw) (v_wpow (F+3) c W BITS 28 14 hw hb))
  · exact toI_of_natCast_eq (m := ∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j) hsum
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem wdWindowedMulCircuit_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W BITS TO NW : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ ∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j) :
    ¬ specCostOK rWMC wdD (F+3) c k := by
  intro h
  have hsum : SExpr.evalF wdD (F+3) c
      (SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))
      = (((∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j : Nat)) : ℂ) := by
    rw [evalF_sum_nat wdD (F+3) c "j" _ _ NW (fun j => winCliff W BITS BITS TVa TO j)
      (valN_toN (valN_var _ _ _ _ _ hnw))
      (fun j _ => v_winSummand F c W BITS BITS TO TVa (SExpr.var "bits") j hw hb hto
        (fun x => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hb)) hTc),
      list_range_map_sum]
  have hmem : (ResKey.clifford,
      SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))) ∈ rWMC.resource := by
    rw [wdWindowedMulCircuit_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq
    (m := ∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j) hsum] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED, and at `W := bits = 3` the number MOVES: `readCliff(2,3,·)` is `15` at both
    window offsets, so the total is `2·(2·15+12+4) = 92`, not the `98` of §6.  That the two rows
    disagree is the whole point of the `W := bits` substitution being visible. -/
theorem the_measured_windowedMulCircuit_clifford :
    (∑ j ∈ Finset.range 2,
      winCliff 2 3 3 (fun i => [5,3,9,14,6,1,12,7].getD i 0) 0 j) = 92 := by decide

#print axioms wdWindowedMulCircuit_cost
#print axioms wdWindowedMulCircuit_specCostOK
#print axioms wdWindowedMulCircuit_refutes_a_wrong_clifford


/-! ## §8 `wdComposedModExp` — `numMults` copies of the same circuit

★ The cell does NOT depend on the loop index (`wdWindowedMulCircuit(w, bits, numWin, tOff)` has no
`k` in it), so this is the CONSTANT-cell rule and the answer is a product, not a Σ. -/

qparmspec_def rCME from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdComposedModExp"

theorem wdComposedModExp_resource_is_the_parse :
    rCME.resource
      = [(ResKey.toffoli,
           SExpr.mul (SExpr.var "numMults")
             (SExpr.mul (SExpr.var "numWin")
               (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 4) (SExpr.var "w"))
                 (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
                 (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))))),
         (ResKey.t,
           SExpr.mul (SExpr.var "numMults")
             (SExpr.mul (SExpr.var "numWin")
               (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 28) (SExpr.var "w"))
                 (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
                 (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))))),
         (ResKey.clifford,
           SExpr.mul (SExpr.var "numMults")
             (SExpr.sum "j" (SExpr.var "numWin")
               (SExpr.add
                 (SExpr.add
                   (SExpr.mul (SExpr.lit 2)
                     (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                       SExpr.add (SExpr.var "tOff")
                         (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
                   (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
                 (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdComposedModExp_resource_is_not_empty : rCME.resource ≠ [] := by
  rw [wdComposedModExp_resource_is_the_parse]; simp

theorem wdComposedModExp_cost (F NM W BITS NW TO : Nat) (TVa : Nat → Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    Circ.cost? env aenv (elabAt wdG aenv (F+31) env
        (Circ.call "wdComposedModExp"
          [GExpr.lit NM, GExpr.lit W, GExpr.lit BITS, GExpr.lit NW, GExpr.lit TO] MapExpr.idM))
      = some { t := NM * (∑ _j ∈ Finset.range NW, (28*W*2^W + 14*BITS)),
               toff := NM * (∑ _j ∈ Finset.range NW, (4*W*2^W + 2*BITS)),
               cliff := NM * (∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j),
               rot := 0, meas := 0 } := by
  have hstep := FormalRV.QParamSpec.CostCallLoop.cost_call_forRange_const_env
    (genv := wdG) (aenv := aenv) env env (F+29) 28
    (name := "wdComposedModExp") rfl
    [GExpr.lit NM, GExpr.lit W, GExpr.lit BITS, GExpr.lit NW, GExpr.lit TO]
    (m := MapExpr.idM) rfl rfl
    (v := "k") (lo := GExpr.lit 0) (hi := GExpr.lit NM)
    (cell := Circ.call "wdWindowedMulCircuit"
      [GExpr.lit W, GExpr.lit BITS, GExpr.lit NW, GExpr.lit TO] MapExpr.idM)
    rfl (by omega) rfl
    ({ t := ∑ _j ∈ Finset.range NW, (28*W*2^W + 14*BITS),
       toff := ∑ _j ∈ Finset.range NW, (4*W*2^W + 2*BITS),
       cliff := ∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j,
       rot := 0, meas := 0 } : Cost) NM rfl
    (fun k => wdWindowedMulCircuit_cost (F+2) W BITS NW TO TVa
      (("k", 0 + k) :: env) aenv hTa)
  exact hstep

theorem wdComposedModExp_specCostOK (F : Nat) (c : Ctx) (NM W BITS TO NW : Nat)
    (TVa : Nat → Nat)
    (hnm : c.lookupVar "numMults" = ((NM : ℕ) : ℂ))
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rCME wdD (F+3) c
      { t := NM * (NW * (28*W*2^W + 14*BITS)), toff := NM * (NW * (4*W*2^W + 2*BITS)),
        cliff := NM * (∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j),
        rot := 0, meas := 0 } := by
  have hsum : SExpr.evalF wdD (F+3) c
      (SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))
      = (((∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j : Nat)) : ℂ) := by
    rw [evalF_sum_nat wdD (F+3) c "j" _ _ NW (fun j => winCliff W BITS BITS TVa TO j)
      (valN_toN (valN_var _ _ _ _ _ hnw))
      (fun j _ => v_winSummand F c W BITS BITS TO TVa (SExpr.var "bits") j hw hb hto
        (fun x => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hb)) hTc),
      list_range_map_sum]
  intro key val hmem
  rw [wdComposedModExp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := NM * (NW * (4*W*2^W + 2*BITS)))
      (valN_mul wdD (F+3) c _ _ NM _ (valN_var _ _ _ _ _ hnm)
        (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw)
          (v_wpow (F+3) c W BITS 4 2 hw hb)))
  · exact toI_of_natCast_eq (m := NM * (NW * (28*W*2^W + 14*BITS)))
      (valN_mul wdD (F+3) c _ _ NM _ (valN_var _ _ _ _ _ hnm)
        (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw)
          (v_wpow (F+3) c W BITS 28 14 hw hb)))
  · exact toI_of_natCast_eq (m := NM * (∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j))
      (valN_mul wdD (F+3) c _ _ NM _ (valN_var _ _ _ _ _ hnm) hsum)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem wdComposedModExp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (NM W BITS TO NW : Nat)
    (TVa : Nat → Nat)
    (hnm : c.lookupVar "numMults" = ((NM : ℕ) : ℂ))
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ))
    (k : Cost)
    (hk : k.cliff ≠ NM * (∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j)) :
    ¬ specCostOK rCME wdD (F+3) c k := by
  intro h
  have hsum : SExpr.evalF wdD (F+3) c
      (SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))
      = (((∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j : Nat)) : ℂ) := by
    rw [evalF_sum_nat wdD (F+3) c "j" _ _ NW (fun j => winCliff W BITS BITS TVa TO j)
      (valN_toN (valN_var _ _ _ _ _ hnw))
      (fun j _ => v_winSummand F c W BITS BITS TO TVa (SExpr.var "bits") j hw hb hto
        (fun x => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hb)) hTc),
      list_range_map_sum]
  have hmem : (ResKey.clifford,
      SExpr.mul (SExpr.var "numMults")
        (SExpr.sum "j" (SExpr.var "numWin")
          (SExpr.add
            (SExpr.add
              (SExpr.mul (SExpr.lit 2)
                (SExpr.app "readCliff" [SExpr.var "w", SExpr.var "bits",
                  SExpr.add (SExpr.var "tOff")
                    (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
              (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
            (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))) ∈ rCME.resource := by
    rw [wdComposedModExp_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq (m := NM * (∑ j ∈ Finset.range NW, winCliff W BITS BITS TVa TO j))
    (valN_mul wdD (F+3) c _ _ NM _ (valN_var _ _ _ _ _ hnm) hsum)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `numMults = 2`: `2 · 92 = 184`, the number `Circ.cost?` printed. -/
theorem the_measured_composedModExp_clifford :
    2 * (∑ j ∈ Finset.range 2,
      winCliff 2 3 3 (fun i => [5,3,9,14,6,1,12,7].getD i 0) 0 j) = 184 := by decide

#print axioms wdComposedModExp_cost
#print axioms wdComposedModExp_specCostOK
#print axioms wdComposedModExp_refutes_a_wrong_clifford


/-! ## §9 ⚠ WHAT THIS FILE DOES **NOT** CLOSE

Three rows remain, and all three are behind the ONE structural hole this campaign has left:
`wdGrayLookupAddAt`, `wdGrayWindowStep`, `wdGrayWindowedMul` all reach `ulGrayRead`, which reaches
`ulGrayWalk`, which **CALLS ITSELF**.  See `CorpusArithResourceBabbushQROM` §5 for the measured
obstruction and why `groundAfter` cannot help there.  ⚠ DO NOT RE-SURVEY THEM. -/


/-! ## §7 ★★★★★★ THE GRAY ROWS — the SAME contract at a DIFFERENT cost

★ `grayLookupReadAt` is the paper's "position-compatible replacement" for the unary read: same
wires, same XOR, `2·(2^w − 1)` Toffolis instead of `2·w·2^w`.  `windowed.prog` states BOTH, so the
optimisation is a CHECKED claim and not a comment — and §7 is what checks it.

★ THE `define` IS THE SAME EXPRESSION AS `ulGrayRead`'s OWN `clifford` LINE:

    define grayCliff(w, W, tOff) = (3 * (2^w - 1)) + (Σ v < 2^w . popc(W, T[tOff + v]))

character for character, binder included.  So `grayCliffBody` is built FROM `gr1`/`grLeafE` — the
`ulGrayRead` abbrevs — and `wd_grayCliff_lookup : … := rfl` is what proves that claim rather than
asserting it.  The value side is then `v_grSum_gen` at `wdD`, with no new Σ reasoning at all. -/

open FormalRV.QParamSpec.CorpusArithResourceGrayWalk
  (gwHas grHas gwP gwS gr1 grLeafE scale_gwP v_grSum_gen ulGrayRead_cost)

/-- ★★★★★★ **THE TWO CROSSINGS, AND BOTH ARE `rfl`.**  `windowed.prog` reaches `ulGrayRead`
    through a two-step `use` chain; these are the whole environment dependency of §7. -/
theorem wd_has_gw : gwHas wdG := rfl

theorem wd_has_gr : grHas wdG := rfl

/-- one Gray read's clifford — `3·(2^w − 1)` for the walk, plus one popcount per table row. -/
abbrev grayRead (W WD : Nat) (TVa : Nat → Nat) (TO : Nat) : Nat :=
  3*(2^W - 1) + ∑ v ∈ Finset.range (2^W), popcN (TVa (TO + v)) WD

/-- the `grayCliff` body, read out of the parse — and BUILT from `ulGrayRead`'s own abbrevs. -/
abbrev grayCliffBody : SExpr :=
  SExpr.add (SExpr.mul (SExpr.lit 3) gr1)
    (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) grLeafE)

/-- §7.1 the `define` IS this.  `rfl`, so it is the parse — and so the two rows really do carry
    the same expression. -/
theorem wd_grayCliff_lookup : wdD.find? (fun p => p.1 == "grayCliff")
    = some ("grayCliff", { params := ["w","W","tOff"], body := grayCliffBody }) := rfl

/-- §7.2 the `.app` peel — one unit of fuel enters the `define`. -/
theorem grayCliff_unfold (F : Nat) (c : Ctx) (We WWe Te : SExpr) :
    SExpr.evalF wdD (F+1) c (SExpr.app "grayCliff" [We, WWe, Te])
      = SExpr.evalF wdD F
          { c with vars := [("w", SExpr.evalF wdD F c We), ("W", SExpr.evalF wdD F c WWe),
                            ("tOff", SExpr.evalF wdD F c Te)] ++ c.vars }
          grayCliffBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [wd_grayCliff_lookup]; rfl

/-- §7.3 ★★★★★★ **`grayCliff(w, W, tOff)` EVALUATES TO THE GRAY READ'S CLIFFORD.**
    ⚠ FUEL `F+3`, for the same reason `readCliff` needs it: one unit enters `grayCliff`, one enters
    `popc`, one enters `bit`.  A row stated at `F+2` bottoms out inside the Σ and reads `0` at
    every summand — a well-typed FALSE claim, silently. -/
theorem v_grayCliff (F : Nat) (c : Ctx) (W WD TO : Nat) (TVa : Nat → Nat)
    (We WWe Te : SExpr)
    (hW : SExpr.evalF wdD (F+2) c We = ((W : ℕ) : ℂ))
    (hWD : SExpr.evalF wdD (F+2) c WWe = ((WD : ℕ) : ℂ))
    (hTO : SExpr.evalF wdD (F+2) c Te = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) c (SExpr.app "grayCliff" [We, WWe, Te])
      = ((grayRead W WD TVa TO : Nat) : ℂ) := by
  rw [grayCliff_unfold (F+2) c We WWe Te, hW, hWD, hTO]
  refine valN_add wdD (F+2)
    { c with vars := [("w", ((W : ℕ) : ℂ)), ("W", ((WD : ℕ) : ℂ)),
                      ("tOff", ((TO : ℕ) : ℂ))] ++ c.vars }
    _ _ (3*(2^W - 1)) _ ?_ ?_
  · exact valN_mul wdD (F+2) _ _ _ 3 (2^W - 1) (valN_lit _ _ _ _)
      (valN_sub wdD (F+2) _ _ _ (2^W) 1
        (valN_pow wdD (F+2) _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
        (valN_lit _ _ _ _) Nat.one_le_two_pow)
  · exact v_grSum_gen wdD wd_popc_lookup wd_bit_lookup F
      { c with vars := [("w", ((W : ℕ) : ℂ)), ("W", ((WD : ℕ) : ℂ)),
                        ("tOff", ((TO : ℕ) : ℂ))] ++ c.vars }
      W WD TO TVa rfl rfl rfl (fun j => hTc j)


/-! ### §7a `wdGrayLookupAddAt` — read, add, un-read -/

qparmspec_def rGA from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdGrayLookupAddAt"

theorem wdGrayLookupAddAt_resource_is_the_parse :
    rGA.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.lit 4)
             (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)))
             (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.lit 28)
             (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)))
             (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))),
         (ResKey.clifford,
           SExpr.add
             (SExpr.mul (SExpr.lit 2)
               (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
             (SExpr.mul (SExpr.lit 4) (SExpr.var "bits"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdGrayLookupAddAt_resource_is_not_empty : rGA.resource ≠ [] := by
  rw [wdGrayLookupAddAt_resource_is_the_parse]; simp

/-- ⚠ THE FUEL IS NOT A CONSTANT HERE, AND THAT IS THE DIFFERENCE FROM THE UNARY TWIN.  The unary
    read is a LOOP, which elaborates at a fixed fuel whatever `2^w` is; the Gray read is a
    RECURSION of depth `w`, so every lemma above it carries `8·w + c ≤ f`. -/
theorem wdGrayLookupAddAt_cost_G (W WD BITS QS f : Nat) (toE : GExpr) (TVa : Nat → Nat)
    (env lenv : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (hf : 8*W + 15 ≤ f) :
    Circ.cost? lenv aenv (elabAt wdG aenv f env
        (Circ.call "wdGrayLookupAddAt"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, GExpr.lit QS, toE] MapExpr.idM))
      = some { t := 28*(2^W - 1) + 14*BITS, toff := 4*(2^W - 1) + 2*BITS,
               cliff := 2 * grayRead W WD TVa (toE.eval env aenv) + 4*BITS,
               rot := 0, meas := 0 } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 12 := ⟨f - 12, by omega⟩
  have hR1 := ulGrayRead_cost WD (QS+2) 2 (toE.eval env aenv) wdG aenv env lenv
    wd_has_gw wd_has_gr TVa hTa W (g+10) (by omega)
  have hR2 := ulGrayRead_cost WD (QS+2) 2 (toE.eval env aenv) wdG aenv env lenv
    wd_has_gw wd_has_gr TVa hTa W (g+9) (by omega)
  have hA := ccAdder_cost BITS QS g env lenv aenv
  show (Circ.seq
      (elabAt wdG aenv (g+10) env (Circ.call "ulGrayRead"
        [GExpr.lit W, GExpr.lit WD, GExpr.lit (QS + 2), GExpr.lit 2,
         GExpr.lit (toE.eval env aenv)] MapExpr.idM))
      (Circ.seq
        (elabAt wdG aenv (g+9) env (Circ.call "ccAdder"
          [GExpr.lit BITS, GExpr.lit QS] MapExpr.idM))
        (elabAt wdG aenv (g+9) env (Circ.call "ulGrayRead"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit (QS + 2), GExpr.lit 2,
           GExpr.lit (toE.eval env aenv)] MapExpr.idM)))).costN? 0 lenv aenv = _
  refine Eq.trans (cost_seq hR1 (cost_seq hA hR2)) ?_
  -- ⚠ `pow_zero`/`Nat.mul_one` are LOAD-BEARING: the walk's leaf index is `tOff + 0 + k·2^0` and
  --   this row's is `tOff + v`.  `k * 2^0` is `k * 1`, which does NOT reduce at a symbolic `k`.
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, scale_gwP, gwS, grayRead,
    Nat.add_zero, pow_zero, Nat.mul_one]
  and_intros <;> first | trivial | ring | omega

/-- ★ the `clifford` line as a VALUE. -/
theorem v_ga (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) c
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
          (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
      = (((2 * grayRead W WD TVa TO + 4*BITS : Nat)) : ℂ) :=
  valN_add wdD (F+3) c _ _ (2 * grayRead W WD TVa TO) (4*BITS)
    (valN_mul wdD (F+3) c _ _ 2 _ (valN_lit _ _ _ _)
      (v_grayCliff F c W WD TO TVa _ _ _ (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hwd)
        (valN_var _ _ _ _ _ hto) hTc))
    (valN_mul wdD (F+3) c _ _ 4 BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))

/-- ★ the `toffoli`/`t` lines as values — `m·(2^w − 1) + k·bits`. -/
theorem v_gpow (F : Nat) (c : Ctx) (W BITS m k : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) :
    SExpr.evalF wdD F c
        (SExpr.add (SExpr.mul (SExpr.lit m)
          (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)))
          (SExpr.mul (SExpr.lit k) (SExpr.var "bits")))
      = (((m*(2^W - 1) + k*BITS : Nat)) : ℂ) :=
  valN_add wdD F c _ _ (m*(2^W - 1)) (k*BITS)
    (valN_mul wdD F c _ _ m (2^W - 1) (valN_lit _ _ _ _)
      (valN_sub wdD F c _ _ (2^W) 1
        (valN_pow wdD F c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
        (valN_lit _ _ _ _) Nat.one_le_two_pow))
    (valN_mul wdD F c _ _ k BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))

theorem wdGrayLookupAddAt_specCostOK (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rGA wdD (F+3) c
      { t := 28*(2^W - 1) + 14*BITS, toff := 4*(2^W - 1) + 2*BITS,
        cliff := 2 * grayRead W WD TVa TO + 4*BITS, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [wdGrayLookupAddAt_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*(2^W - 1) + 2*BITS) (v_gpow (F+3) c W BITS 4 2 hw hb)
  · exact toI_of_natCast_eq (m := 28*(2^W - 1) + 14*BITS) (v_gpow (F+3) c W BITS 28 14 hw hb)
  · exact toI_of_natCast_eq (m := 2 * grayRead W WD TVa TO + 4*BITS)
      (v_ga F c W WD BITS TO TVa hw hwd hb hto hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem wdGrayLookupAddAt_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD BITS TO : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 2 * grayRead W WD TVa TO + 4*BITS) :
    ¬ specCostOK rGA wdD (F+3) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add
        (SExpr.mul (SExpr.lit 2)
          (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
        (SExpr.mul (SExpr.lit 4) (SExpr.var "bits"))) ∈ rGA.resource := by
    rw [wdGrayLookupAddAt_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF wdD (F+3) c
      (SExpr.add
        (SExpr.mul (SExpr.lit 2)
          (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
        (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2 * grayRead W WD TVa TO + 4*BITS)
        (v_ga F c W WD BITS TO TVa hw hwd hb hto hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠⚠ INHABITED, AND IT IS THE OPTIMISATION ITSELF.  At `(w,W,bits) = (2,4,3)` over `[5,3,9,14]`
    the Gray read costs `3·3 + (2+2+2+3) = 18`, so the row is `2·18 + 12 = 48` — while the UNARY
    twin at the same point is `2·17 + 12 = 46`.  ★★ SO THE GRAY ROW IS **NOT** CHEAPER ON EVERY
    KEY: it pays TWO EXTRA CLIFFORDS here and wins on TOFFOLI, `18` against `38`.  A control that
    asserted "gray ≤ unary" key by key would be FALSE, and the three numbers below are what say so.
    ⚠ My first draft of this control wrote the Gray toffoli as `12`, forgetting the `+2·bits` that
    the adder contributes to BOTH rows; `decide` refuted it. -/
theorem the_measured_grayLookupAddAt :
    2 * grayRead 2 4 (fun i => [5,3,9,14].getD i 0) 0 + 4*3 = 48
      ∧ 4*(2^2 - 1) + 2*3 = 18
      ∧ 4*2*2^2 + 2*3 = 38 := by decide

#print axioms wd_has_gw
#print axioms wdGrayLookupAddAt_cost_G
#print axioms wdGrayLookupAddAt_specCostOK
#print axioms wdGrayLookupAddAt_refutes_a_wrong_clifford


/-! ### §7b `wdGrayWindowStep` — copy the window in, Gray-read-and-add, copy it back out -/

qparmspec_def rGS from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdGrayWindowStep"

theorem wdGrayWindowStep_resource_is_the_parse :
    rGS.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.lit 4)
             (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)))
             (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.lit 28)
             (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)))
             (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.mul (SExpr.lit 2)
                 (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
               (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
             (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdGrayWindowStep_resource_is_not_empty : rGS.resource ≠ [] := by
  rw [wdGrayWindowStep_resource_is_the_parse]; simp

theorem wdGrayWindowStep_cost_G (W WD BITS f : Nat) (qsE ybE jE toE : GExpr) (TVa : Nat → Nat)
    (env lenv : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (hf : 8*W + 18 ≤ f) :
    Circ.cost? lenv aenv (elabAt wdG aenv f env
        (Circ.call "wdGrayWindowStep"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, qsE, ybE, jE, toE] MapExpr.idM))
      = some { t := 28*(2^W - 1) + 14*BITS, toff := 4*(2^W - 1) + 2*BITS,
               cliff := 2 * grayRead W WD TVa (toE.eval env aenv) + 4*BITS + 2*W,
               rot := 0, meas := 0 } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 15 := ⟨f - 15, by omega⟩
  show (Circ.seq
      (elabAt wdG aenv (g+13) env (Circ.call "wdCopyWindow"
        [GExpr.lit W, GExpr.lit (ybE.eval env aenv), GExpr.lit (jE.eval env aenv)] MapExpr.idM))
      (Circ.seq
        (elabAt wdG aenv (g+12) env (Circ.call "wdGrayLookupAddAt"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, GExpr.lit (qsE.eval env aenv),
           GExpr.lit (toE.eval env aenv)] MapExpr.idM))
        (elabAt wdG aenv (g+12) env (Circ.call "wdCopyWindow"
          [GExpr.lit W, GExpr.lit (ybE.eval env aenv), GExpr.lit (jE.eval env aenv)]
          MapExpr.idM)))).costN? 0 lenv aenv = _
  refine Eq.trans (cost_seq
    (wdCopyWindow_cost (g+9) W (ybE.eval env aenv) (jE.eval env aenv) env lenv aenv)
    (cost_seq
      (wdGrayLookupAddAt_cost_G W WD BITS (qsE.eval env aenv) (g+12)
        (GExpr.lit (toE.eval env aenv)) TVa env lenv aenv hTa (by omega))
      (wdCopyWindow_cost (g+8) W (ybE.eval env aenv) (jE.eval env aenv) env lenv aenv))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | ring | omega

/-- ★ the `clifford` line as a VALUE. -/
theorem v_gs (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) c
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))
      = (((2 * grayRead W WD TVa TO + 4*BITS + 2*W : Nat)) : ℂ) :=
  valN_add wdD (F+3) c _ _ (2 * grayRead W WD TVa TO + 4*BITS) (2*W)
    (v_ga F c W WD BITS TO TVa hw hwd hb hto hTc)
    (valN_mul wdD (F+3) c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))

theorem wdGrayWindowStep_specCostOK (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rGS wdD (F+3) c
      { t := 28*(2^W - 1) + 14*BITS, toff := 4*(2^W - 1) + 2*BITS,
        cliff := 2 * grayRead W WD TVa TO + 4*BITS + 2*W, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [wdGrayWindowStep_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*(2^W - 1) + 2*BITS) (v_gpow (F+3) c W BITS 4 2 hw hb)
  · exact toI_of_natCast_eq (m := 28*(2^W - 1) + 14*BITS) (v_gpow (F+3) c W BITS 28 14 hw hb)
  · exact toI_of_natCast_eq (m := 2 * grayRead W WD TVa TO + 4*BITS + 2*W)
      (v_gs F c W WD BITS TO TVa hw hwd hb hto hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem wdGrayWindowStep_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD BITS TO : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 2 * grayRead W WD TVa TO + 4*BITS + 2*W) :
    ¬ specCostOK rGS wdD (F+3) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
          (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
        (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))) ∈ rGS.resource := by
    rw [wdGrayWindowStep_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF wdD (F+3) c
      (SExpr.add
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W", SExpr.var "tOff"]))
          (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
        (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2 * grayRead W WD TVa TO + 4*BITS + 2*W)
        (v_gs F c W WD BITS TO TVa hw hwd hb hto hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at the MEASURED point: `2·18 + 12 + 4 = 52`. -/
theorem wdGrayWindowStep_refutes_five_at_the_measured_point (F : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((2 : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((4 : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((3 : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((0 : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((([5,3,9,14].getD i 0) : ℕ) : ℂ)) :
    ¬ specCostOK rGS wdD (F+3) c { cliff := 5 } :=
  wdGrayWindowStep_refutes_a_wrong_clifford F c 2 4 3 0 (fun i => [5,3,9,14].getD i 0)
    hw hwd hb hto hTc { cliff := 5 } (by decide)

theorem the_measured_grayWindowStep :
    2 * grayRead 2 4 (fun i => [5,3,9,14].getD i 0) 0 + 4*3 + 2*2 = 52 := by decide

#print axioms wdGrayWindowStep_cost_G
#print axioms wdGrayWindowStep_specCostOK
#print axioms wdGrayWindowStep_refutes_a_wrong_clifford

/-! ### §7c ★★★★★★ `wdGrayWindowedMul` — A LOOP OVER A SELF-RECURSION

⚠⚠⚠ **`cost_call_forRange_sum_env` CANNOT PRICE THIS CELL, AND THE REASON IS STRUCTURAL.**  That
rule needs `groundAfter genv fc cell = true` at a NUMERAL `fc`, and `groundAfter` can NEVER be true
above a self-recursion: it bottoms out at `isGround`, `isGround (.call …) = false` unconditionally
(`Elab.lean:470`), and it takes BOTH branches of an `ite` WITHOUT evaluating the predicate — so a
`d != 0` recursion never terminates syntactically.  No choice of `fc` helps.  Read from the
definition, not sampled.

★ **AND THE RULE IT WRAPS DOES NOT NEED IT.**  `groundAfter` is used ONLY by `cost_cell_transport`,
and ONLY to move the cell's price from the cell's own `VarEnv` to the caller's.  The raw
`Grover.cost_call_forRange_sum` asks for that price AT THE CALLER'S env directly — so the
obstruction dissolves once a `_cost` lemma stops writing the same env twice.  That is what `lenv`
is for, all the way down through `wdGrayWindowStep_cost_G → wdGrayLookupAddAt_cost_G →
ulGrayRead_cost → ulGrayWalk_cost → wcCell_cost`.  ⚠ NO NEW RAIL: the loop rule is the one that
was already there. -/

qparmspec_def rGM from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdGrayWindowedMul"

theorem wdGrayWindowedMul_resource_is_the_parse :
    rGM.resource
      = [(ResKey.toffoli,
           SExpr.mul (SExpr.var "numWin")
             (SExpr.add (SExpr.mul (SExpr.lit 4)
               (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)))
               (SExpr.mul (SExpr.lit 2) (SExpr.var "bits")))),
         (ResKey.t,
           SExpr.mul (SExpr.var "numWin")
             (SExpr.add (SExpr.mul (SExpr.lit 28)
               (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)))
               (SExpr.mul (SExpr.lit 14) (SExpr.var "bits")))),
         (ResKey.clifford,
           SExpr.sum "j" (SExpr.var "numWin")
             (SExpr.add
               (SExpr.add
                 (SExpr.mul (SExpr.lit 2)
                   (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W",
                     SExpr.add (SExpr.var "tOff")
                       (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
                 (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
               (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem wdGrayWindowedMul_resource_is_not_empty : rGM.resource ≠ [] := by
  rw [wdGrayWindowedMul_resource_is_the_parse]; simp

/-- one window's clifford under the Gray read — the summand of both halves. -/
abbrev grayWinCliff (W WD BITS : Nat) (TVa : Nat → Nat) (TO : Nat) (j : Nat) : Nat :=
  2 * grayRead W WD TVa (TO + j * 2^W) + 4*BITS + 2*W

/-- ★★★★★★ **THE PRICED PARSE** — the raw loop rule, at the cell's own environment. -/
theorem wdGrayWindowedMul_cost (W WD BITS NW TO f : Nat) (qsE ybE : GExpr) (TVa : Nat → Nat)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (hf : 8*W + 18 ≤ f) :
    Circ.cost? env aenv (elabAt wdG aenv (f+2) env
        (Circ.call "wdGrayWindowedMul"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, qsE, ybE,
           GExpr.lit NW, GExpr.lit TO] MapExpr.idM))
      = some { t := ∑ _j ∈ Finset.range NW, (28*(2^W - 1) + 14*BITS),
               toff := ∑ _j ∈ Finset.range NW, (4*(2^W - 1) + 2*BITS),
               cliff := ∑ j ∈ Finset.range NW, grayWinCliff W WD BITS TVa TO j,
               rot := 0, meas := 0 } := by
  have hstep := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := wdG) (aenv := aenv) env env f
    (name := "wdGrayWindowedMul") rfl
    [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, qsE, ybE, GExpr.lit NW, GExpr.lit TO]
    (m := MapExpr.idM) rfl rfl
    (v := "j") (lo := GExpr.lit 0) (hi := GExpr.lit NW)
    (cell := Circ.call "wdGrayWindowStep"
      [GExpr.lit W, GExpr.lit WD, GExpr.lit BITS, GExpr.lit (qsE.eval env aenv),
       GExpr.lit (ybE.eval env aenv), GExpr.var "j",
       GExpr.add (GExpr.lit TO)
         (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.lit W)))] MapExpr.idM)
    rfl
    (fun j => ({ t := 28*(2^W - 1) + 14*BITS, toff := 4*(2^W - 1) + 2*BITS,
                 cliff := 2 * grayRead W WD TVa (TO + (0+j) * 2^W) + 4*BITS + 2*W,
                 rot := 0, meas := 0 } : Cost))
    (fun j => wdGrayWindowStep_cost_G W WD BITS f
      (GExpr.lit (qsE.eval env aenv)) (GExpr.lit (ybE.eval env aenv)) (GExpr.var "j")
      (GExpr.add (GExpr.lit TO)
        (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.lit W))))
      TVa (("j", 0 + j) :: env) env aenv hTa hf)
  refine Eq.trans hstep ?_
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, grayWinCliff]

/-- ★ ONE WINDOW'S `clifford`, AS A VALUE, at an arbitrary binder value for `j`. -/
theorem v_grayWinSummand (F : Nat) (c : Ctx) (W WD BITS TO : Nat) (TVa : Nat → Nat) (j : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    SExpr.evalF wdD (F+3) (c.withVar "j" ((j : ℕ) : ℂ))
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))
      = ((grayWinCliff W WD BITS TVa TO j : Nat) : ℂ) := by
  have hw' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "w" = ((W : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hw
  have hwd' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "W" = ((WD : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hwd
  have hb' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "bits" = ((BITS : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hb
  have hto' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TO : ℕ) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hto
  have hj' : (c.withVar "j" ((j : ℕ) : ℂ)).lookupVar "j" = ((j : ℕ) : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hTc' : ∀ i, (c.withVar "j" ((j : ℕ) : ℂ)).lookupArr "T" i = ((TVa i : ℕ) : ℂ) := by
    intro i; simpa [Ctx.withVar] using hTc i
  have hoff : SExpr.evalF wdD (F+2) (c.withVar "j" ((j : ℕ) : ℂ))
      (SExpr.add (SExpr.var "tOff")
        (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))))
      = (((TO + j * 2^W : Nat)) : ℂ) :=
    valN_add wdD (F+2) _ _ _ TO (j * 2^W) (valN_var _ _ _ _ _ hto')
      (valN_mul wdD (F+2) _ _ _ j (2^W) (valN_var _ _ _ _ _ hj')
        (valN_pow wdD (F+2) _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw')))
  refine valN_add wdD (F+3) _ _ _ _ (2*W) ?_
    (valN_mul wdD (F+3) _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw'))
  refine valN_add wdD (F+3) _ _ _ _ (4*BITS) ?_
    (valN_mul wdD (F+3) _ _ _ 4 BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb'))
  refine valN_mul wdD (F+3) _ _ _ 2 _ (valN_lit _ _ _ _) ?_
  exact v_grayCliff F (c.withVar "j" ((j : ℕ) : ℂ)) W WD (TO + j * 2^W) TVa
    _ _ _ (valN_var _ _ _ _ _ hw') (valN_var _ _ _ _ _ hwd') hoff hTc'

/-- ★★★★★★ **THE COLUMN.** -/
theorem wdGrayWindowedMul_specCostOK (F : Nat) (c : Ctx) (W WD BITS TO NW : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) :
    specCostOK rGM wdD (F+3) c
      { t := NW * (28*(2^W - 1) + 14*BITS), toff := NW * (4*(2^W - 1) + 2*BITS),
        cliff := ∑ j ∈ Finset.range NW, grayWinCliff W WD BITS TVa TO j,
        rot := 0, meas := 0 } := by
  have hsum : SExpr.evalF wdD (F+3) c
      (SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))))
      = (((∑ j ∈ Finset.range NW, grayWinCliff W WD BITS TVa TO j : Nat)) : ℂ) := by
    rw [evalF_sum_nat wdD (F+3) c "j" _ _ NW (fun j => grayWinCliff W WD BITS TVa TO j)
      (valN_toN (valN_var _ _ _ _ _ hnw))
      (fun j _ => v_grayWinSummand F c W WD BITS TO TVa j hw hwd hb hto hTc),
      list_range_map_sum]
  intro key val hmem
  rw [wdGrayWindowedMul_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := NW * (4*(2^W - 1) + 2*BITS))
      (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw) (v_gpow (F+3) c W BITS 4 2 hw hb))
  · exact toI_of_natCast_eq (m := NW * (28*(2^W - 1) + 14*BITS))
      (valN_mul wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw) (v_gpow (F+3) c W BITS 28 14 hw hb))
  · exact toI_of_natCast_eq
      (m := ∑ j ∈ Finset.range NW, grayWinCliff W WD BITS TVa TO j) hsum
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

/-- ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem wdGrayWindowedMul_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD BITS TO NW : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hnw : c.lookupVar "numWin" = ((NW : ℕ) : ℂ))
    (hTc : ∀ i, c.lookupArr "T" i = ((TVa i : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ ∑ j ∈ Finset.range NW, grayWinCliff W WD BITS TVa TO j) :
    ¬ specCostOK rGM wdD (F+3) c k := by
  intro h
  have hc := wdGrayWindowedMul_specCostOK F c W WD BITS TO NW TVa hw hwd hb hto hnw hTc
  have hmem : (ResKey.clifford,
      SExpr.sum "j" (SExpr.var "numWin")
        (SExpr.add
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.app "grayCliff" [SExpr.var "w", SExpr.var "W",
                SExpr.add (SExpr.var "tOff")
                  (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))]))
            (SExpr.mul (SExpr.lit 4) (SExpr.var "bits")))
          (SExpr.mul (SExpr.lit 2) (SExpr.var "w")))) ∈ rGM.resource := by
    rw [wdGrayWindowedMul_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠⚠ INHABITED at `(w,W,bits,numWin,tOff) = (2,4,3,2,0)` over `[5,3,9,14,1,1,1,1]`, and the
    table is ASYMMETRIC ON PURPOSE.  Window 0 reads rows `0..3` — popcounts `2,2,2,3 = 9`, so
    `2·(9 + 9) + 12 + 4 = 52`; window 1 reads rows `4..7` — popcounts `1,1,1,1 = 4`, so
    `2·(9 + 4) + 12 + 4 = 42`.  Total `94`.
    ★ THE OFFSET IS WHAT THIS PINS: a row that had read BOTH windows at `tOff` would give
    `52 + 52 = 104`.  My first draft of this control asserted `52` — the value of ONE window — and
    `decide` refuted it. -/
theorem the_measured_grayWindowedMul :
    (∑ j ∈ Finset.range 2,
      grayWinCliff 2 4 3 (fun i => [5,3,9,14,1,1,1,1].getD i 0) 0 j) = 94 := by decide

/-- ⚠ and the CONTRAST — ignoring the window offset gives a DIFFERENT number, so the control above
    is not passing on an accident of the data. -/
theorem the_measured_grayWindowedMul_without_the_offset :
    2 * (grayWinCliff 2 4 3 (fun i => [5,3,9,14,1,1,1,1].getD i 0) 0 0) = 104 := by decide

#print axioms wdGrayWindowedMul_cost
#print axioms wdGrayWindowedMul_specCostOK
#print axioms wdGrayWindowedMul_refutes_a_wrong_clifford

end FormalRV.QParamSpec.CorpusArithResourceWindowed
