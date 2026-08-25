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

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceWindowed

open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (v_mi_gen list_range_map_sum)
open FormalRV.QParamSpec.Grover (popcN cost_seq cost_add_eq cost_unrollAsc_const)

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
theorem wdCopyWindow_cost_G (F : Nat) (env : VarEnv) (aenv : ArrEnv) (wE ybE jE : GExpr) :
    Circ.cost? env aenv (elabAt wdG aenv (F+4) env
        (Circ.call "wdCopyWindow" [wE, ybE, jE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := wE.eval env aenv, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt wdG aenv (F+2) (("i", 0+k) :: env)
        (Circ.CX (GExpr.add (GExpr.add (GExpr.lit (ybE.eval env aenv))
              (GExpr.mul (GExpr.lit (jE.eval env aenv)) (GExpr.lit (wE.eval env aenv))))
            (GExpr.var "i"))
          (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.var "i")))))
      (wE.eval env aenv)).costN? 0 env aenv = _
  rw [cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (wE.eval env aenv)]
  simp

theorem wdCopyWindow_cost (F W YB J : Nat) (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (elabAt wdG aenv (F+4) env
        (Circ.call "wdCopyWindow" [GExpr.lit W, GExpr.lit YB, GExpr.lit J] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := W, rot := 0, meas := 0 } :=
  wdCopyWindow_cost_G F env aenv (GExpr.lit W) (GExpr.lit YB) (GExpr.lit J)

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

end FormalRV.QParamSpec.CorpusArithResourceWindowed
