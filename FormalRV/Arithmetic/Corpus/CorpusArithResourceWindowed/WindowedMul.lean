import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
import FormalRV.Arithmetic.Corpus.CorpusArithResourceGrayWalk

/-!
# Resource rows of the windowed multiplication

The rows of `wdCopyWindow`, `wdLookupAddAt`, `wdWindowStep` and `wdWindowedMul`, a sum over
windows. `CorpusArithResourceWindowed` continues with the fixed wire layout, the composed modular
exponentiation and the Gray-code rows.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceWindowed

open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (v_mi_gen)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq cost_unrollAsc_const)

/-! ## §1 The file, as a parse — and the two transports it rests on -/

prog_env wdG from "FormalRV/Arithmetic/Windowed/windowed.prog"
qparmspec_defs wdD from "FormalRV/Arithmetic/Windowed/windowed.prog"

/-- Anti-drift: the file's gadget count, pinned. -/
theorem wdG_is_the_file : wdG.length = 42 := rfl

/-- **`ccAdder` costs `2n`/`14n`/`4n` over `windowed.prog`'s own env.**  Cited verbatim from
    the runway proofs through a two-step `use` chain; the transport is `rfl`. -/
theorem ccAdder_cost (N B F : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (elabAt wdG aenv (F+9) eenv
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccAdder_cost N B F eenv lenv aenv

/-- **`ulMultiIteration`'s whole Σ column, over `windowed.prog`'s env.**  Same `rfl`. -/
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

/-! ## §2 `readCliff` as a value — the `define` peel, then a rail that already exists -/

/-- the `readCliff` body, read out of the parse.  It is `ulMultiIteration`'s `clifford` tree,
    character for character — which is why §2.3 is a citation and not a proof. -/
abbrev readCliffBody : SExpr :=
  SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
    (SExpr.add
      (SExpr.mul (SExpr.lit 2)
        (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
      (SExpr.app "popc" [SExpr.var "W",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))

/-- §2.1 the `define` is this.  `rfl`, so it is the parse. -/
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

/-- §2.3 **`readCliff(w, W, tOff)` evaluates to `ulMultiIteration`'s Σ.**
    The fuel is `F+3`: one unit enters `readCliff`, one enters `popc`, one enters `bit`.  A row
    stated at `F+2` would bottom out inside the Σ and read `0` at every summand — a well-typed
    false claim, silently. -/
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

/-- a constant-cell loop: the cell is one `CX` whatever `i` is, so this is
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
  · trivial   -- `ops`    is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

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

/-! ## §4 `wdLookupAddAt` — `read ⨾ add ⨾ read`, and the read is the Σ

The fuel is dominated by `ulMultiIteration`, which needs `F+14` because its `groundAfter`
certificate must be a numeral above the cell's call depth.  Two of them in a three-statement body
puts this row at `F+17`.  Nothing here is deep; the number just accumulates.

Stated in a general `toE` — `wdWindowedMul` passes `tOff + j·2^w`, an expression, and a
literal-only lemma could not be cited at the loop cell (the `isDefEq` blowup, in another file). -/

qparmspec_def rLA from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdLookupAddAt"

theorem wdLookupAddAt_resource_is_the_parse :
    rLA.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 4) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
             (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 28) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
             (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))),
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
  -- the row is stated in the shape `cost_seq` produces, so `cost_add_eq` alone closes it and
  --   no arithmetic normalisation is needed.  The `specCostOK` below is what tidies the sums.
  simp only [cost_add_eq]

/-- the `clifford` line as a value. -/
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
  evalF_add_nat wdD (F+3) c _ _
    (2 * (∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TVa (TO + v)) WD))) (4*BITS)
    (evalF_mul_nat wdD (F+3) c _ _ 2 _ (evalF_lit_any _ _ _ _)
      (v_readCliff F c W WD TO TVa _ _ _ (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hwd)
        (valN_var _ _ _ _ _ hto) hTc))
    (evalF_mul_nat wdD (F+3) c _ _ 4 BITS (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb))

/-- the `toffoli`/`t` lines as values — `m·w·2^w + k·bits`. -/
theorem v_wpow (F : Nat) (c : Ctx) (W BITS m k : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ)) :
    SExpr.evalF wdD F c
        (SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit m) (SExpr.var "w"))
          (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) (SExpr.mul (SExpr.lit k) (SExpr.var "bits")))
      = (((m*W*2^W + k*BITS : Nat)) : ℂ) :=
  evalF_add_nat wdD F c _ _ (m*W*2^W) (k*BITS)
    (evalF_mul_nat wdD F c _ _ (m*W) (2^W)
      (evalF_mul_nat wdD F c _ _ m W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw))
      (valN_pow wdD F c _ _ 2 W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw)))
    (evalF_mul_nat wdD F c _ _ k BITS (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb))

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

/-- Inhabited at the measured point `(w,W,bits) = (2,4,3)`, table `[5,3,9,14]`, `tOff = 0`:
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

/-! ## §5 `wdWindowStep` — copy the window in, read-and-add, copy it back out

Stated in general `jE` and `toE`.  `wdWindowedMul` passes the loop binder for `j` and
`tOff + j·2^w` for the offset, both expressions; a literal-only lemma could not be cited at the
cell without forcing the `isDefEq` expansion. -/

qparmspec_def rWS from "FormalRV/Arithmetic/Windowed/windowed.prog" for "wdWindowStep"

theorem wdWindowStep_resource_is_the_parse :
    rWS.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 4) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
             (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.mul (SExpr.lit 28) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
             (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))),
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

/-- the priced parse, at a general window index and a general table offset. -/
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
  -- `ring`, not `omega`: the `t`/`toff` keys carry `2^W * (14*W)` on one side and `28*W*2^W`
  --   on the other, and omega cannot multiply two variables — it returns a spurious
  --   counterexample rather than failing on the shape.
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  and_intros <;> first | trivial | ring

/-- the `clifford` line as a value. -/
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
  evalF_add_nat wdD (F+3) c _ _
    (2 * (∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TVa (TO + v)) WD)) + 4*BITS)
    (2*W)
    (v_la F c W WD BITS TO TVa hw hwd hb hto hTc)
    (evalF_mul_nat wdD (F+3) c _ _ 2 W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw))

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

/-- Inhabited at the measured point: `2·17 + 12 + 4 = 50`, which is what `Circ.cost?` printed. -/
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

/-! ## §6 `wdWindowedMul` — the outer Σ, over windows

`for 0 ≤ j < numWin: wdWindowStep(…, tOff + j·2^w)`.  The cell's cost varies with `j` — through
the table offset, and only through it — so this is `cost_call_forRange_sum_env` again.

This is A Σ of Σs.  Each window's `clifford` is itself `2·readCliff(…) + 4·bits + 2·w`, and
`readCliff` is a Σ over table rows.  The two layers never interact: the outer one is the loop rule,
the inner one is `v_readCliff`, and `evalF_sum_nat` composes them.

`fc = 24` — `groundAfter` must descend `wdWindowStep → wdLookupAddAt → ulMultiIteration →
ulIteration → …` to a primitive, and its fuel must be a numeral. -/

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
  simp [nexpr_eval, winCliff]

/-- One window's `clifford`, as a value, at an arbitrary binder value for `j`.
    `WWe` is the `readCliff` width argument and it is a parameter here on purpose:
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
    intro i; simpa [Ctx.withVar] using! hTc i
  have hoff : SExpr.evalF wdD (F+2) (c.withVar "j" ((j : ℕ) : ℂ))
      (SExpr.add (SExpr.var "tOff")
        (SExpr.mul (SExpr.var "j") (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))))
      = (((TO + j * 2^W : Nat)) : ℂ) :=
    evalF_add_nat wdD (F+2) _ _ _ TO (j * 2^W) (valN_var _ _ _ _ _ hto')
      (evalF_mul_nat wdD (F+2) _ _ _ j (2^W) (valN_var _ _ _ _ _ hj')
        (valN_pow wdD (F+2) _ _ _ 2 W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw')))
  refine evalF_add_nat wdD (F+3) _ _ _ _ (2*W) ?_
    (evalF_mul_nat wdD (F+3) _ _ _ 2 W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw'))
  refine evalF_add_nat wdD (F+3) _ _ _ _ (4*BITS) ?_
    (evalF_mul_nat wdD (F+3) _ _ _ 4 BITS (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb'))
  refine evalF_mul_nat wdD (F+3) _ _ _ 2 _ (evalF_lit_any _ _ _ _) ?_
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
      sum_map_range_eq_finset_sum]
  intro key val hmem
  rw [wdWindowedMul_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := NW * (4*W*2^W + 2*BITS))
      (evalF_mul_nat wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw)
      (v_wpow (F+3) c W BITS 4 2 hw hb))
  · exact toI_of_natCast_eq (m := NW * (28*W*2^W + 14*BITS))
      (evalF_mul_nat wdD (F+3) c _ _ NW _ (valN_var _ _ _ _ _ hnw)
      (v_wpow (F+3) c W BITS 28 14 hw hb))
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
      sum_map_range_eq_finset_sum]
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

/-- Inhabited at the measured point `(w,W,bits,numWin) = (2,4,3,2)` over `[5,3,9,14,6,1,12,7]`:
    window 0 costs `2·17+12+4 = 50`, window 1 costs `2·16+12+4 = 48`, total `98` — the number
    `Circ.cost?` printed. -/
theorem the_measured_windowedMul_clifford :
    (∑ j ∈ Finset.range 2,
      winCliff 2 4 3 (fun i => [5,3,9,14,6,1,12,7].getD i 0) 0 j) = 98 := by decide

end FormalRV.QParamSpec.CorpusArithResourceWindowed
