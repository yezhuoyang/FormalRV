/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasSqrt — ★★★★★★

  **`measuredsqrt.prog`'s THREE ROWS — the measured unlookup, priced.**

  These were the last three rows in `FormalRV/Arithmetic/` recorded as blocked on self-recursion.
  They are not: the recursion is `phPhaseupSkeleton`'s and it was closed one lane over. What stood
  between was TWO SPECIALISATIONS, and both are removed rather than worked around.

  ⚠⚠⚠ **A. THE CALLEE'S `_cost` WAS PINNED TO ONE `prog_env`.** `phPhaseupSkeleton_cost` was stated
  at `phG`; this file elaborates at `msG` (40 gadgets against 37). `rfl` transport DOES NOT WORK —
  `elabAt` matches FUEL first, so at a symbolic fuel both sides are stuck before `GadgetEnv.find` is
  ever consulted. What transports is the LOOKUP: four names, four `rfl`s, below.

  ⚠⚠⚠ **B. A LOOP OVER A SELF-RECURSION.** `msuMeasWordUncompute` is a `for` whose cell reaches
  `ulGrayWalk`, and `cost_call_forRange_sum_env` needs `groundAfter genv fc cell = true` at a
  NUMERAL `fc` — which can never hold above a recursion (`groundAfter` bottoms out at `isGround`,
  and `isGround (.call _) = false` unconditionally). ★ But `groundAfter` is used ONLY to move the
  cell's price from the cell's env to the caller's, and the raw `Grover.cost_call_forRange_sum`
  asks for it at the caller's env directly. Every `_cost` lemma on the path now carries a `lenv`
  DECOUPLED from its elaboration env, so the raw rule applies with no transport at all.

  ★ THE ONE GENUINELY NEW SHAPE HERE IS `Circ.cif`. `costN? n (.cif _ b)` is `b.costN? 0` when
  `n = 0` — i.e. the WORST-CASE branch, which is what a `resource` line means (see
  [[resource-lines-are-worst-case-bounds-not-expectations]]). `msuMeasBitUncompute` is the first row
  in this tree whose price comes through a measurement-conditioned branch.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourcePhaseup
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceMeasSqrt

open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq)
open FormalRV.QParamSpec.CorpusArithResourceGrayWalk (gwHas)
open FormalRV.QParamSpec.CorpusArithResourcePhaseup
  (ohHas pwHas psHas ohSum ps1 ps2 v_ohSum_gen v_oh1_gen v_ps2_gen phPhaseupSkeleton_cost)

/-! ## §1 THE FILE, AND THE FOUR CROSSINGS -/

prog_env msG from "FormalRV/Arithmetic/MeasuredSqrtUnlookup/measuredsqrt.prog"
qparmspec_defs msD from "FormalRV/Arithmetic/MeasuredSqrtUnlookup/measuredsqrt.prog"

theorem msG_is_the_file : msG.length = 40 := rfl

/-- ★★★★★★ **THE CROSSINGS — four `rfl`s, and they are the WHOLE environment dependency.** -/
theorem msG_has_gw : gwHas msG := rfl
theorem msG_has_oh : ohHas msG := rfl
theorem msG_has_pw : pwHas msG := rfl
theorem msG_has_ps : psHas msG := rfl

/-- `popc`/`bit` reach `msD` through the same `use` chain. -/
theorem ms_popc_lookup : msD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"],
                      body := FormalRV.QParamSpec.CorpusArithResourceCuccaro.popcBody }) := rfl

theorem ms_bit_lookup : msD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- ★ `ccAdder` over this file's env — cited through the `use` chain. -/
theorem ccAdder_cost (N B F : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (elabAt msG aenv (F+9) eenv
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccAdder_cost N B F eenv lenv aenv

/-! ## §2 THE SKELETON'S TWO NUMBERS, NAMED — they are `skTof` and `skCliff` -/

/-- the skeleton's toffoli count — `skTof(w1, w2)`. -/
abbrev skT (W1 W2 : Nat) : Nat := 4*(2^W1 - 1) + 2*(2^W2 - 1)

/-- the skeleton's clifford count — `skCliff(w1, w2, tOff)`. -/
abbrev skC (W1 W2 : Nat) (TVa : Nat → Nat) (TO : Nat) : Nat :=
  6*(2^W1 - 1) + 3*(2^W2 - 1)
    + 2 * (∑ k ∈ Finset.range (2^W1), popcN (TVa (TO + k * 2^W2)) (2^W1))

/-! ## §3 ★★★★★★ `msuMeasBitUncompute` — H, MEASURE, and a CONDITIONED skeleton -/

qparmspec_def rMB from "FormalRV/Arithmetic/MeasuredSqrtUnlookup/measuredsqrt.prog"
  for "msuMeasBitUncompute"

theorem msuMeasBitUncompute_resource_is_the_parse :
    rMB.resource
      = [(ResKey.toffoli, SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"]),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"])),
         (ResKey.clifford,
           SExpr.add (SExpr.app "skCliff" [SExpr.var "w1", SExpr.var "w2", SExpr.var "tOff"])
             (SExpr.lit 2)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 1)] := rfl

theorem msuMeasBitUncompute_resource_is_not_empty : rMB.resource ≠ [] := by
  rw [msuMeasBitUncompute_resource_is_the_parse]; simp

/-- ★★★★★★ **THE PRICED PARSE.**  ⚠ `Circ.cif` costs its BODY: `costN? 0 (.cif _ b) = b.costN? 0`,
    the WORST-CASE branch, which is what a `resource` line means.  The `+2` Cliffords are the `H`
    outside the `when` and the `X` inside it — a row that had counted only one of them would be
    short by exactly `1` at every parameter, and no sampled point could tell which. -/
theorem msuMeasBitUncompute_cost (W1 W2 BASE TO f : Nat) (posE cbE : GExpr) (TVa : Nat → Nat)
    (env lenv : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (hf : 8*W1 + 8*W2 + 17 ≤ f) :
    Circ.cost? lenv aenv (elabAt msG aenv f env
        (Circ.call "msuMeasBitUncompute"
          [posE, GExpr.lit W1, GExpr.lit W2, GExpr.lit BASE, GExpr.lit TO, cbE] MapExpr.idM))
      = some { t := 7 * skT W1 W2, toff := skT W1 W2, cliff := skC W1 W2 TVa TO + 2,
               rot := 0, meas := 1 } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 6 := ⟨f - 6, by omega⟩
  have hSk : Circ.cost? lenv aenv (elabAt msG aenv (g+1) env
      (Circ.call "phPhaseupSkeleton"
        [GExpr.lit W1, GExpr.lit W2, GExpr.lit BASE, GExpr.lit TO] MapExpr.idM))
      = some { t := 28*(2^W1 - 1) + 14*(2^W2 - 1),
               toff := 4*(2^W1 - 1) + 2*(2^W2 - 1),
               cliff := 6*(2^W1 - 1) + 3*(2^W2 - 1)
                          + 2 * (∑ k ∈ Finset.range (2^W1),
                                   popcN (TVa (TO + k * 2^W2)) (2^W1)),
               rot := 0, meas := 0 } :=
    phPhaseupSkeleton_cost msG msG_has_gw msG_has_oh msG_has_pw msG_has_ps aenv env lenv TVa hTa
      W1 W2 BASE TO (g+1) (by omega)
  have hH : Circ.cost? lenv aenv
      (elabAt msG aenv (g+4) env (Circ.H (GExpr.lit (posE.eval env aenv))))
      = some ({ cliff := 1 } : Cost) := rfl
  have hM : Circ.cost? lenv aenv
      (elabAt msG aenv (g+3) env
        (Circ.measure (GExpr.lit (posE.eval env aenv)) (GExpr.lit (cbE.eval env aenv))))
      = some ({ meas := 1 } : Cost) := rfl
  have hX : Circ.cost? lenv aenv
      (elabAt msG aenv (g+1) env (Circ.X (GExpr.lit (posE.eval env aenv))))
      = some ({ cliff := 1 } : Cost) := rfl
  show (Circ.seq (elabAt msG aenv (g+4) env (Circ.H (GExpr.lit (posE.eval env aenv))))
        (Circ.seq (elabAt msG aenv (g+3) env
            (Circ.measure (GExpr.lit (posE.eval env aenv))
              (GExpr.lit (cbE.eval env aenv))))
          (Circ.cif (GExpr.lit (cbE.eval env aenv))
            (Circ.seq (elabAt msG aenv (g+1) env
                (Circ.call "phPhaseupSkeleton"
                  [GExpr.lit W1, GExpr.lit W2, GExpr.lit BASE, GExpr.lit TO] MapExpr.idM))
              (elabAt msG aenv (g+1) env
                (Circ.X (GExpr.lit (posE.eval env aenv)))))))).costN? 0 lenv aenv = _
  have hcif : Circ.cost? lenv aenv
      (Circ.cif (GExpr.lit (cbE.eval env aenv))
        (Circ.seq (elabAt msG aenv (g+1) env
            (Circ.call "phPhaseupSkeleton"
              [GExpr.lit W1, GExpr.lit W2, GExpr.lit BASE, GExpr.lit TO] MapExpr.idM))
          (elabAt msG aenv (g+1) env (Circ.X (GExpr.lit (posE.eval env aenv))))))
      = some ({ t := 28*(2^W1 - 1) + 14*(2^W2 - 1),
                toff := 4*(2^W1 - 1) + 2*(2^W2 - 1),
                cliff := 6*(2^W1 - 1) + 3*(2^W2 - 1)
                           + 2 * (∑ k ∈ Finset.range (2^W1),
                                    popcN (TVa (TO + k * 2^W2)) (2^W1)) + 1,
                rot := 0, meas := 0 } : Cost) := by
    -- ⚠ `.cif` at `n = 0` IS its body — the worst-case branch, and it is `rfl`.
    show Circ.cost? lenv aenv
        (Circ.seq (elabAt msG aenv (g+1) env
            (Circ.call "phPhaseupSkeleton"
              [GExpr.lit W1, GExpr.lit W2, GExpr.lit BASE, GExpr.lit TO] MapExpr.idM))
          (elabAt msG aenv (g+1) env (Circ.X (GExpr.lit (posE.eval env aenv))))) = _
    refine Eq.trans (cost_seq hSk hX) ?_
    simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | trivial | omega
  refine Eq.trans (cost_seq hH (cost_seq hM hcif)) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, skT, skC]
  and_intros <;> first | trivial | omega

/-! ### §3b THE `define`s AS VALUES — `skTof` and `skCliff` -/

abbrev skTofBody : SExpr := SExpr.add (SExpr.mul (SExpr.lit 4) ps1) (SExpr.mul (SExpr.lit 2) ps2)

abbrev skCliffBody : SExpr :=
  SExpr.add (SExpr.add (SExpr.mul (SExpr.lit 6) ps1) (SExpr.mul (SExpr.lit 3) ps2))
    (SExpr.mul (SExpr.lit 2) ohSum)

/-- ★ the two `define`s ARE `phPhaseupSkeleton`'s own `toffoli` and `clifford` lines, character for
    character — so this file owes no new Σ reasoning at all.  `rfl` is what proves that. -/
theorem ms_skTof_lookup : msD.find? (fun p => p.1 == "skTof")
    = some ("skTof", { params := ["w1","w2"], body := skTofBody }) := rfl

theorem ms_skCliff_lookup : msD.find? (fun p => p.1 == "skCliff")
    = some ("skCliff", { params := ["w1","w2","tOff"], body := skCliffBody }) := rfl

theorem skTof_unfold (F : Nat) (c : Ctx) (e1 e2 : SExpr) :
    SExpr.evalF msD (F+1) c (SExpr.app "skTof" [e1, e2])
      = SExpr.evalF msD F
          { c with vars := [("w1", SExpr.evalF msD F c e1),
                            ("w2", SExpr.evalF msD F c e2)] ++ c.vars }
          skTofBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [ms_skTof_lookup]; rfl

theorem skCliff_unfold (F : Nat) (c : Ctx) (e1 e2 e3 : SExpr) :
    SExpr.evalF msD (F+1) c (SExpr.app "skCliff" [e1, e2, e3])
      = SExpr.evalF msD F
          { c with vars := [("w1", SExpr.evalF msD F c e1),
                            ("w2", SExpr.evalF msD F c e2),
                            ("tOff", SExpr.evalF msD F c e3)] ++ c.vars }
          skCliffBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [ms_skCliff_lookup]; rfl

theorem v_skTof (F : Nat) (c : Ctx) (W1 W2 : Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ)) :
    SExpr.evalF msD (F+3) c (SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"])
      = ((skT W1 W2 : Nat) : ℂ) := by
  rw [skTof_unfold (F+2) c _ _, valN_var _ _ _ _ _ hw1, valN_var _ _ _ _ _ hw2]
  exact valN_add msD (F+2) _ _ _ (4*(2^W1 - 1)) (2*(2^W2 - 1))
    (v_oh1_gen msD (F+2) _ W1 4 rfl) (v_ps2_gen msD (F+2) _ W2 2 rfl)

theorem v_skCliff (F : Nat) (c : Ctx) (W1 W2 TO : Nat) (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF msD (F+3) c
        (SExpr.app "skCliff" [SExpr.var "w1", SExpr.var "w2", SExpr.var "tOff"])
      = ((skC W1 W2 TVa TO : Nat) : ℂ) := by
  rw [skCliff_unfold (F+2) c _ _ _, valN_var _ _ _ _ _ hw1, valN_var _ _ _ _ _ hw2,
    valN_var _ _ _ _ _ hto]
  exact valN_add msD (F+2) _ _ _ (6*(2^W1 - 1) + 3*(2^W2 - 1)) _
    (valN_add msD (F+2) _ _ _ (6*(2^W1 - 1)) (3*(2^W2 - 1))
      (v_oh1_gen msD (F+2) _ W1 6 rfl) (v_ps2_gen msD (F+2) _ W2 3 rfl))
    (valN_mul msD (F+2) _ _ _ 2 _ (valN_lit _ _ _ _)
      (v_ohSum_gen msD ms_popc_lookup ms_bit_lookup F _ W1 W2 TO TVa rfl rfl rfl
        (fun n => by simpa using hTc n)))

/-! ### §3c THE COLUMN -/

theorem msuMeasBitUncompute_specCostOK (F : Nat) (c : Ctx) (W1 W2 TO : Nat) (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rMB msD (F+3) c
      { t := 7 * skT W1 W2, toff := skT W1 W2, cliff := skC W1 W2 TVa TO + 2,
        rot := 0, meas := 1 } := by
  intro key val hmem
  rw [msuMeasBitUncompute_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := skT W1 W2) (v_skTof F c W1 W2 hw1 hw2)
  · exact toI_of_natCast_eq (m := 7 * skT W1 W2)
      (valN_mul msD (F+3) c _ _ 7 _ (valN_lit _ _ _ _) (v_skTof F c W1 W2 hw1 hw2))
  · exact toI_of_natCast_eq (m := skC W1 W2 TVa TO + 2)
      (valN_add msD (F+3) c _ _ _ 2 (v_skCliff F c W1 W2 TO TVa hw1 hw2 hto hTc)
        (valN_lit _ _ _ _))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)

theorem msuMeasBitUncompute_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W1 W2 TO : Nat)
    (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ skC W1 W2 TVa TO + 2) :
    ¬ specCostOK rMB msD (F+3) c k := by
  intro h
  have hc := msuMeasBitUncompute_specCostOK F c W1 W2 TO TVa hw1 hw2 hto hTc
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.app "skCliff" [SExpr.var "w1", SExpr.var "w2", SExpr.var "tOff"])
        (SExpr.lit 2)) ∈ rMB.resource := by
    rw [msuMeasBitUncompute_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

#print axioms msuMeasBitUncompute_cost
#print axioms msuMeasBitUncompute_specCostOK
#print axioms msuMeasBitUncompute_refutes_a_wrong_clifford


/-! ## §4 ★★★★★★ `msuMeasWordUncompute` — THE LOOP OVER THE SELF-RECURSION

⚠⚠⚠ This is the row the campaign called "⛔ self-recursion" for three passes.  It is a `for` whose
CELL reaches `ulGrayWalk`, and `cost_call_forRange_sum_env` cannot price it: that rule needs
`groundAfter genv fc cell = true` at a NUMERAL `fc`, and `groundAfter` bottoms out at `isGround`
with `isGround (.call _) = false` UNCONDITIONALLY, taking BOTH branches of an `ite` without
evaluating the predicate — so a `d != 0` recursion never terminates syntactically and no `fc` helps.

★ AND THE RULE IT WRAPS DOES NOT NEED IT.  `groundAfter` is used ONLY to move the cell's price from
the cell's `VarEnv` to the caller's; the raw `Grover.cost_call_forRange_sum` asks for it at the
caller's env directly.  `msuMeasBitUncompute_cost` carries a DECOUPLED `lenv`, so it applies as it
stands.  ⚠ NO NEW RAIL — the loop rule is the one that was already there. -/

qparmspec_def rMW from "FormalRV/Arithmetic/MeasuredSqrtUnlookup/measuredsqrt.prog"
  for "msuMeasWordUncompute"

theorem msuMeasWordUncompute_resource_is_the_parse :
    rMW.resource
      = [(ResKey.toffoli,
           SExpr.mul (SExpr.var "W") (SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"])),
         (ResKey.t,
           SExpr.mul (SExpr.mul (SExpr.lit 7) (SExpr.var "W"))
             (SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"])),
         (ResKey.clifford,
           SExpr.mul (SExpr.var "W")
             (SExpr.add (SExpr.app "skCliff" [SExpr.var "w1", SExpr.var "w2", SExpr.var "tOff"])
               (SExpr.lit 2))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "W")] := rfl

theorem msuMeasWordUncompute_resource_is_not_empty : rMW.resource ≠ [] := by
  rw [msuMeasWordUncompute_resource_is_the_parse]; simp

/-- ★★★★★★ **THE PRICED PARSE.**  ⚠ The cell's price does NOT move with `j`: the loop index reaches
    only the `pos` wire, and a wire index does not change a gate count.  So this is the CONSTANT
    cell case of the sum rule, and the `W` factor is `Finset.sum_const`. -/
theorem msuMeasWordUncompute_cost (WD PB PS W1 W2 BASE TO CB f : Nat) (TVa : Nat → Nat)
    (env lenv : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (hf : 8*W1 + 8*W2 + 17 ≤ f) :
    Circ.cost? lenv aenv (elabAt msG aenv (f+2) env
        (Circ.call "msuMeasWordUncompute"
          [GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit W1, GExpr.lit W2,
           GExpr.lit BASE, GExpr.lit TO, GExpr.lit CB] MapExpr.idM))
      = some { t := WD * (7 * skT W1 W2), toff := WD * skT W1 W2,
               cliff := WD * (skC W1 W2 TVa TO + 2), rot := 0, meas := WD } := by
  have hstep := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := msG) (aenv := aenv) env lenv f
    (name := "msuMeasWordUncompute") rfl
    [GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit W1, GExpr.lit W2,
     GExpr.lit BASE, GExpr.lit TO, GExpr.lit CB]
    (m := MapExpr.idM) rfl rfl
    (v := "j") (lo := GExpr.lit 0) (hi := GExpr.lit WD)
    (cell := Circ.call "msuMeasBitUncompute"
      [GExpr.add (GExpr.lit PB) (GExpr.mul (GExpr.lit PS) (GExpr.var "j")),
       GExpr.lit W1, GExpr.lit W2, GExpr.lit BASE, GExpr.lit TO,
       GExpr.add (GExpr.lit CB) (GExpr.var "j")] MapExpr.idM)
    rfl
    (fun _ => ({ t := 7 * skT W1 W2, toff := skT W1 W2, cliff := skC W1 W2 TVa TO + 2,
                 rot := 0, meas := 1 } : Cost))
    (fun k => msuMeasBitUncompute_cost W1 W2 BASE TO f
      (GExpr.add (GExpr.lit PB) (GExpr.mul (GExpr.lit PS) (GExpr.var "j")))
      (GExpr.add (GExpr.lit CB) (GExpr.var "j"))
      TVa (("j", 0 + k) :: env) lenv aenv hTa hf)
  refine Eq.trans hstep ?_
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.mul_comm]

theorem v_skW (F : Nat) (c : Ctx) (W1 W2 WDv m : Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ)) :
    SExpr.evalF msD (F+3) c
        (SExpr.mul (SExpr.mul (SExpr.lit m) (SExpr.var "W"))
          (SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"]))
      = (((m * WDv) * skT W1 W2 : Nat) : ℂ) :=
  valN_mul msD (F+3) c _ _ (m * WDv) _
    (valN_mul msD (F+3) c _ _ m WDv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hwd))
    (v_skTof F c W1 W2 hw1 hw2)

theorem msuMeasWordUncompute_specCostOK (F : Nat) (c : Ctx) (W1 W2 TO WDv : Nat)
    (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rMW msD (F+3) c
      { t := (7 * WDv) * skT W1 W2, toff := WDv * skT W1 W2,
        cliff := WDv * (skC W1 W2 TVa TO + 2), rot := 0, meas := WDv } := by
  intro key val hmem
  rw [msuMeasWordUncompute_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := WDv * skT W1 W2)
      (valN_mul msD (F+3) c _ _ WDv _ (valN_var _ _ _ _ _ hwd) (v_skTof F c W1 W2 hw1 hw2))
  · exact toI_of_natCast_eq (m := (7 * WDv) * skT W1 W2) (v_skW F c W1 W2 WDv 7 hw1 hw2 hwd)
  · exact toI_of_natCast_eq (m := WDv * (skC W1 W2 TVa TO + 2))
      (valN_mul msD (F+3) c _ _ WDv _ (valN_var _ _ _ _ _ hwd)
        (valN_add msD (F+3) c _ _ _ 2 (v_skCliff F c W1 W2 TO TVa hw1 hw2 hto hTc)
          (valN_lit _ _ _ _)))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := WDv) (valN_var _ _ _ _ _ hwd)

theorem msuMeasWordUncompute_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W1 W2 TO WDv : Nat)
    (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ WDv * (skC W1 W2 TVa TO + 2)) :
    ¬ specCostOK rMW msD (F+3) c k := by
  intro h
  have hc := msuMeasWordUncompute_specCostOK F c W1 W2 TO WDv TVa hw1 hw2 hto hwd hTc
  have hmem : (ResKey.clifford,
      SExpr.mul (SExpr.var "W")
        (SExpr.add (SExpr.app "skCliff" [SExpr.var "w1", SExpr.var "w2", SExpr.var "tOff"])
          (SExpr.lit 2))) ∈ rMW.resource := by
    rw [msuMeasWordUncompute_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

#print axioms msuMeasWordUncompute_cost
#print axioms msuMeasWordUncompute_specCostOK
#print axioms msuMeasWordUncompute_refutes_a_wrong_clifford

/-! ## §5 ★★★★★★ `msuAddThenUnlookup` — add, then the measured unlookup -/

qparmspec_def rMA from "FormalRV/Arithmetic/MeasuredSqrtUnlookup/measuredsqrt.prog"
  for "msuAddThenUnlookup"

theorem msuAddThenUnlookup_resource_is_the_parse :
    rMA.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))
             (SExpr.mul (SExpr.var "W") (SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"]))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))
             (SExpr.mul (SExpr.mul (SExpr.lit 7) (SExpr.var "W"))
               (SExpr.app "skTof" [SExpr.var "w1", SExpr.var "w2"]))),
         (ResKey.clifford,
           SExpr.add (SExpr.mul (SExpr.lit 4) (SExpr.var "bits"))
             (SExpr.mul (SExpr.var "W")
               (SExpr.add
                 (SExpr.app "skCliff" [SExpr.var "w1", SExpr.var "w2", SExpr.var "tOff"])
                 (SExpr.lit 2)))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "W")] := rfl

theorem msuAddThenUnlookup_resource_is_not_empty : rMA.resource ≠ [] := by
  rw [msuAddThenUnlookup_resource_is_the_parse]; simp

theorem msuAddThenUnlookup_cost (WD BITS QS W1 W2 BASE TO CB f : Nat) (TVa : Nat → Nat)
    (env lenv : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (hf : 8*W1 + 8*W2 + 21 ≤ f) :
    Circ.cost? lenv aenv (elabAt msG aenv f env
        (Circ.call "msuAddThenUnlookup"
          [GExpr.lit WD, GExpr.lit BITS, GExpr.lit QS, GExpr.lit W1, GExpr.lit W2,
           GExpr.lit BASE, GExpr.lit TO, GExpr.lit CB] MapExpr.idM))
      = some { t := 14*BITS + WD * (7 * skT W1 W2), toff := 2*BITS + WD * skT W1 W2,
               cliff := 4*BITS + WD * (skC W1 W2 TVa TO + 2), rot := 0, meas := WD } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 11 := ⟨f - 11, by omega⟩
  have hA := ccAdder_cost BITS QS g env lenv aenv
  have hW : Circ.cost? lenv aenv (elabAt msG aenv (g+9) env
      (Circ.call "msuMeasWordUncompute"
        [GExpr.lit WD, GExpr.lit (QS+2), GExpr.lit 2, GExpr.lit W1, GExpr.lit W2,
         GExpr.lit BASE, GExpr.lit TO, GExpr.lit CB] MapExpr.idM))
      = some { t := WD * (7 * skT W1 W2), toff := WD * skT W1 W2,
               cliff := WD * (skC W1 W2 TVa TO + 2), rot := 0, meas := WD } :=
    msuMeasWordUncompute_cost WD (QS+2) 2 W1 W2 BASE TO CB (g+7) TVa env lenv aenv hTa
      (by omega)
  show (Circ.seq
      (elabAt msG aenv (g+9) env
        (Circ.call "ccAdder" [GExpr.lit BITS, GExpr.lit QS] MapExpr.idM))
      (elabAt msG aenv (g+9) env
        (Circ.call "msuMeasWordUncompute"
          [GExpr.lit WD, GExpr.lit (QS+2), GExpr.lit 2, GExpr.lit W1, GExpr.lit W2,
           GExpr.lit BASE, GExpr.lit TO, GExpr.lit CB] MapExpr.idM))).costN? 0 lenv aenv = _
  refine Eq.trans (cost_seq hA hW) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem msuAddThenUnlookup_specCostOK (F : Nat) (c : Ctx) (W1 W2 TO WDv BITS : Nat)
    (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rMA msD (F+3) c
      { t := 14*BITS + (7 * WDv) * skT W1 W2, toff := 2*BITS + WDv * skT W1 W2,
        cliff := 4*BITS + WDv * (skC W1 W2 TVa TO + 2), rot := 0, meas := WDv } := by
  intro key val hmem
  rw [msuAddThenUnlookup_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*BITS + WDv * skT W1 W2)
      (valN_add msD (F+3) c _ _ (2*BITS) _
        (valN_mul msD (F+3) c _ _ 2 BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
        (valN_mul msD (F+3) c _ _ WDv _ (valN_var _ _ _ _ _ hwd) (v_skTof F c W1 W2 hw1 hw2)))
  · exact toI_of_natCast_eq (m := 14*BITS + (7 * WDv) * skT W1 W2)
      (valN_add msD (F+3) c _ _ (14*BITS) _
        (valN_mul msD (F+3) c _ _ 14 BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
        (v_skW F c W1 W2 WDv 7 hw1 hw2 hwd))
  · exact toI_of_natCast_eq (m := 4*BITS + WDv * (skC W1 W2 TVa TO + 2))
      (valN_add msD (F+3) c _ _ (4*BITS) _
        (valN_mul msD (F+3) c _ _ 4 BITS (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
        (valN_mul msD (F+3) c _ _ WDv _ (valN_var _ _ _ _ _ hwd)
          (valN_add msD (F+3) c _ _ _ 2 (v_skCliff F c W1 W2 TO TVa hw1 hw2 hto hTc)
            (valN_lit _ _ _ _))))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := WDv) (valN_var _ _ _ _ _ hwd)

theorem msuAddThenUnlookup_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W1 W2 TO WDv BITS : Nat)
    (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1 : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hb : c.lookupVar "bits" = ((BITS : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 4*BITS + WDv * (skC W1 W2 TVa TO + 2)) :
    ¬ specCostOK rMA msD (F+3) c k := by
  intro h
  have hc := msuAddThenUnlookup_specCostOK F c W1 W2 TO WDv BITS TVa hw1 hw2 hto hwd hb hTc
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.mul (SExpr.lit 4) (SExpr.var "bits"))
        (SExpr.mul (SExpr.var "W")
          (SExpr.add
            (SExpr.app "skCliff" [SExpr.var "w1", SExpr.var "w2", SExpr.var "tOff"])
            (SExpr.lit 2)))) ∈ rMA.resource := by
    rw [msuAddThenUnlookup_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠ INHABITED at `(w1,w2,tOff,W,bits) = (2,1,0,4,3)` over `[5,3,9,14,7,1,2,15]`:
    the skeleton's Clifford is `18 + 3 + 2·8 = 37`, so one measured bit costs `39`, the word costs
    `4·39 = 156`, and the row costs `12 + 156 = 168`.
    ★ THE `+2` PER BIT IS WHAT THIS PINS: a row that had counted only the `X` (or only the `H`)
    would give `4·38 + 12 = 164`. -/
theorem the_measured_addThenUnlookup :
    4*3 + 4 * (skC 2 1 (fun i => [5,3,9,14,7,1,2,15].getD i 0) 0 + 2) = 168
      ∧ 4*3 + 4 * (skC 2 1 (fun i => [5,3,9,14,7,1,2,15].getD i 0) 0 + 1) = 164 := by decide

#print axioms msuAddThenUnlookup_cost
#print axioms msuAddThenUnlookup_specCostOK
#print axioms msuAddThenUnlookup_refutes_a_wrong_clifford

end FormalRV.QParamSpec.CorpusArithResourceMeasSqrt
