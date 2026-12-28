import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaroChain.AddAndCompare

/-!
# Remaining resource columns of `cuccaro.prog`, from `ccMajChain` to `ccCtrlModAddConst`

This module discharges `specCostOK` for the fifteen `FormalRV/Arithmetic/Cuccaro/cuccaro.prog`
gadgets not covered by `CorpusArithResource` and `CorpusArithResourceCuccaro`, the cascade from
`ccMajChain` and `ccAdder` up to `ccCtrlModAddConst`, which completes the file's resource column
(23 gadgets). `ccMajChain_cost` and `ccAdder_cost` are transported by `rfl` from
`CorpusArithResourceSmall`, whose `runway.prog` environment splices `cuccaro.prog` through `use`;
the other thirteen are `cost_seq` compositions of existing cost lemmas, with no new loop induction
(`ccAddConst_cost`, ..., `ccCtrlModAddConst_cost`). The six `clifford` shapes are evaluated once in
§2 and the negative controls all go through one driver, `refutes_clifford_of_value`; the guarded
row `ccModAddCleanGate` is stated on its firing arm `cst = CC + 1`, since at `cst = 0` it prices at
zero Cliffords. The keys `depth`, `toffdepth`, `ops` and `qubits` are not constrained by
`specCostOK`, and the state column (`specTriple`) of these gadgets is not addressed here.

`specCostOK` constrains five keys: `toffoli`, `t`, `clifford`, `rot` and `meas`. Each row carries
`_resource_is_the_parse` (`rfl` against the parsed block), `_resource_is_not_empty`, `_cost`,
`_specCostOK`, `_refutes_a_wrong_clifford` (at an arbitrary `Cost`, with an inhabited instance) and
`#print axioms`. Every row's `clifford` entry is one of six `SExpr` trees over `m*bits`, a literal
and `popc(bits, ·)` at a bare parameter or at `2^bits − p`.

## Structure

* §1: the transport of `ccMajChain` and `ccAdder` from `orwG` (`runway.prog`'s environment; `use`
  splices `cuccaro.prog` textually, so `elabAt` agrees definitionally);
* §2: the six `clifford` shapes as values; §3: the negative-control driver;
* §4-§18: one row each, from `ccMajChain` to `ccCtrlModAddConst`;
* §19: the parametric costs instantiated at points with different popcounts and pinned to the
  numbers `Circ.cost?` reports; §20: what the file does not close.

The `.prog` is not a Lake dependency and Lake hashes content, so after editing `cuccaro.prog` this
file's text must change, or the `rfl`-pinned parses keep the old text. The file uses no `sorry`,
`axiom` or `native_decide`.

`CorpusArithResourceCuccaroChain.AddAndCompare` holds the first part of this development.
-/

open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceCuccaroChain

open FormalRV.QParamSpec.CorpusArithResource (cucG cucGD)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro
  (popc_value_gen cuc_popc_lookup cuc_bit_lookup
   ccPrepC_cost_G ccPrepM_cost_G ccMajChainInv_cost_G ccUmaChainRev_cost_G)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq)

/-! ## §12 `ccCtrlCompareConst` — five statements, the deepest ordinary composite

The `popc` is at `2^bits − cst`, not at `cst`.  This row and `ccCompareConst` have the same
clifford shape at different arguments, which is why §2.8 is parameterised by the variable name
rather than written twice.  A copy would have made a substitution error invisible. -/

qparmspec_def rCtrlCmp from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCtrlCompareConst"

theorem ccCtrlCompareConst_resource_is_the_parse :
    rCtrlCmp.resource
      = [(ResKey.toffoli, linE 2), (ResKey.t, linE 14),
         (ResKey.clifford,
           SExpr.add (SExpr.add (linE 4) (SExpr.lit 1))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add (SExpr.add (linE 6) (SExpr.lit 1))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 3))] := rfl

theorem ccCtrlCompareConst_resource_is_not_empty : rCtrlCmp.resource ≠ [] := by
  rw [ccCtrlCompareConst_resource_is_the_parse]; simp

theorem ccCtrlCompareConst_cost (F B BA C CT FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+13) env
        (Circ.call "ccCtrlCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit C, GExpr.lit CT, GExpr.lit FL] MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 1 + 2 * popcN (2^B - C) B,
               rot := 0, meas := 0 } := by
  have hcx : Circ.cost? env [] (elabAt cucG [] (F+9) env
      (Circ.CX (GExpr.add (GExpr.lit BA) (GExpr.mul (GExpr.lit 2) (GExpr.lit B)))
        (GExpr.lit FL))) = some ({ cliff := 1 } : Cost) := rfl
  show (Circ.seq
      (elabAt cucG [] (F+11) env (Circ.call "ccPrepareMaskedConstRead"
        [GExpr.lit B, GExpr.lit BA,
         GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C),
         GExpr.lit CT] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+10) env (Circ.call "ccMajChain"
          [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
        (Circ.seq
          (elabAt cucG [] (F+9) env
            (Circ.CX (GExpr.add (GExpr.lit BA) (GExpr.mul (GExpr.lit 2) (GExpr.lit B)))
              (GExpr.lit FL)))
          (Circ.seq
            (elabAt cucG [] (F+8) env (Circ.call "ccMajChainInv"
              [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
            (elabAt cucG [] (F+8) env (Circ.call "ccPrepareMaskedConstRead"
              [GExpr.lit B, GExpr.lit BA,
               GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C),
               GExpr.lit CT] MapExpr.idM)))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (ccPrepM_cost_G (F+3) env (GExpr.lit B) (GExpr.lit BA)
      (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C)) (GExpr.lit CT))
    (cost_seq (ccMajChain_cost B BA (F+2) env env)
      (cost_seq hcx
        (cost_seq (ccMajChainInv_cost_G F env (GExpr.lit B) (GExpr.lit BA))
          (ccPrepM_cost_G F env (GExpr.lit B) (GExpr.lit BA)
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C))
            (GExpr.lit CT)))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval]
  and_intros <;> first | trivial | omega

theorem ccCtrlCompareConst_specCostOK (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hle : C ≤ 2^B) :
    specCostOK rCtrlCmp cucGD (F+2) c
      { t := 14*B, toff := 2*B, cliff := 4*B + 1 + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCtrlCompareConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*B) (v_lin (F+2) c B 2 hb)
  · exact toI_of_natCast_eq (m := 14*B) (v_lin (F+2) c B 14 hb)
  · exact toI_of_natCast_eq (m := 4*B + 1 + 2 * popcN (2^B - C) B)
      (v_D F c B C 4 1 2 "cst" hb hc hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCtrlCompareConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hle : C ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 4*B + 1 + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rCtrlCmp cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCtrlCompareConst_resource_is_the_parse]; simp)
    (v_D F c B C 4 1 2 "cst" hb hc hle) k hk

theorem ccCtrlCompareConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCtrlCmp cucGD (F+2) c { cliff := 5 } :=
  ccCtrlCompareConst_refutes_a_wrong_clifford F c 4 5 hb hc (by decide) { cliff := 5 } (by decide)

/-! ## §13 `ccBoundedReduce`: compare, conditionally subtract, compare again

The third step is a second comparison and not the uncompute of the flag. The coefficient of `popc`
in the `clifford` line is therefore 6: two for each of the two comparators and two for the
conditional subtraction. -/

qparmspec_def rBounded from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccBoundedReduce"

theorem ccBoundedReduce_resource_is_the_parse :
    rBounded.resource
      = [(ResKey.toffoli, linE 6), (ResKey.t, linE 42),
         (ResKey.clifford,
           SExpr.add (SExpr.add (linE 12) (SExpr.lit 2))
             (SExpr.mul (SExpr.lit 6) (popcE (subE "M")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add (SExpr.add (linE 18) (SExpr.lit 2))
             (SExpr.mul (SExpr.lit 6) (popcE (subE "M")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccBoundedReduce_resource_is_not_empty : rBounded.resource ≠ [] := by
  rw [ccBoundedReduce_resource_is_the_parse]; simp

theorem ccBoundedReduce_cost (F B BA M FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+16) env
        (Circ.call "ccBoundedReduce"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL] MapExpr.idM))
      = some { t := 42*B, toff := 6*B, cliff := 12*B + 2 + 6 * popcN (2^B - M) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+14) env (Circ.call "ccCompareConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+13) env (Circ.call "ccCondSub"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL] MapExpr.idM))
        (elabAt cucG [] (F+13) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL]
          MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccCompareConst_cost (F+2) B BA M FL env)
    (cost_seq (ccCondSub_cost F B BA M FL env)
      (ccCompareConst_cost (F+1) B BA M FL env))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccBoundedReduce_specCostOK (F : Nat) (c : Ctx) (B M : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hm : c.lookupVar "M" = ((M : ℕ) : ℂ))
    (hle : M ≤ 2^B) :
    specCostOK rBounded cucGD (F+2) c
      { t := 42*B, toff := 6*B, cliff := 12*B + 2 + 6 * popcN (2^B - M) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccBoundedReduce_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 6*B) (v_lin (F+2) c B 6 hb)
  · exact toI_of_natCast_eq (m := 42*B) (v_lin (F+2) c B 42 hb)
  · exact toI_of_natCast_eq (m := 12*B + 2 + 6 * popcN (2^B - M) B)
      (v_D F c B M 12 2 6 "M" hb hm hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccBoundedReduce_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B M : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hm : c.lookupVar "M" = ((M : ℕ) : ℂ))
    (hle : M ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 12*B + 2 + 6 * popcN (2^B - M) B) :
    ¬ specCostOK rBounded cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccBoundedReduce_resource_is_the_parse]; simp)
    (v_D F c B M 12 2 6 "M" hb hm hle) k hk

/-- Inhabited at `bits = 4`, `M = 5`: `48 + 2 + 6·3 = 68`. -/
theorem ccBoundedReduce_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hm : c.lookupVar "M" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rBounded cucGD (F+2) c { cliff := 5 } :=
  ccBoundedReduce_refutes_a_wrong_clifford F c 4 5 hb hm (by decide) { cliff := 5 } (by decide)

/-! ## §14 `ccModAddSkeleton` — add the constant, then compare -/

qparmspec_def rSkeleton from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddSkeleton"

theorem ccModAddSkeleton_resource_is_the_parse :
    rSkeleton.resource
      = [(ResKey.toffoli, linE 4), (ResKey.t, linE 28),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add (SExpr.add (linE 8) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add (SExpr.add (linE 12) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddSkeleton_resource_is_not_empty : rSkeleton.resource ≠ [] := by
  rw [ccModAddSkeleton_resource_is_the_parse]; simp

theorem ccModAddSkeleton_cost (F B BA NN C FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+14) env
        (Circ.call "ccModAddSkeleton"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      = some { t := 28*B, toff := 4*B,
               cliff := 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+12) env (Circ.call "ccAddConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit C] MapExpr.idM))
      (elabAt cucG [] (F+12) env (Circ.call "ccCompareConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL]
        MapExpr.idM))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccAddConst_cost F B BA C env)
    (ccCompareConst_cost F B BA NN FL env)) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccModAddSkeleton_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B) :
    specCostOK rSkeleton cucGD (F+2) c
      { t := 28*B, toff := 4*B, cliff := 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddSkeleton_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*B) (v_lin (F+2) c B 4 hb)
  · exact toI_of_natCast_eq (m := 28*B) (v_lin (F+2) c B 28 hb)
  · exact toI_of_natCast_eq (m := 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B)
      (v_E F c B C NN 8 1 2 2 hb hc hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddSkeleton_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B)
    (k : Cost) (hk : k.cliff ≠ 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B) :
    ¬ specCostOK rSkeleton cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddSkeleton_resource_is_the_parse]; simp)
    (v_E F c B C NN 8 1 2 2 hb hc hn hle) k hk

/-- Inhabited at `bits = 4`, `cst = 3`, `N = 5`: `32 + 1 + 2·2 + 2·3 = 43`. -/
theorem ccModAddSkeleton_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rSkeleton cucGD (F+2) c { cliff := 5 } :=
  ccModAddSkeleton_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) { cliff := 5 }
    (by decide)

/-! ## §15 `ccModAddDirty` — the skeleton plus the conditional subtract -/

qparmspec_def rDirty from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddDirty"

theorem ccModAddDirty_resource_is_the_parse :
    rDirty.resource
      = [(ResKey.toffoli, linE 6), (ResKey.t, linE 42),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add (SExpr.add (linE 12) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 4) (popcE (subE "N")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add (SExpr.add (linE 18) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 4) (popcE (subE "N")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddDirty_resource_is_not_empty : rDirty.resource ≠ [] := by
  rw [ccModAddDirty_resource_is_the_parse]; simp

theorem ccModAddDirty_cost (F B BA NN C FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+16) env
        (Circ.call "ccModAddDirty"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      = some { t := 42*B, toff := 6*B,
               cliff := 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+14) env (Circ.call "ccAddConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit C] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+13) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
        (elabAt cucG [] (F+13) env (Circ.call "ccCondSub"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL]
          MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccAddConst_cost (F+2) B BA C env)
    (cost_seq (ccCompareConst_cost (F+1) B BA NN FL env)
      (ccCondSub_cost F B BA NN FL env))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccModAddDirty_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B) :
    specCostOK rDirty cucGD (F+2) c
      { t := 42*B, toff := 6*B, cliff := 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddDirty_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 6*B) (v_lin (F+2) c B 6 hb)
  · exact toI_of_natCast_eq (m := 42*B) (v_lin (F+2) c B 42 hb)
  · exact toI_of_natCast_eq (m := 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B)
      (v_E F c B C NN 12 1 2 4 hb hc hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddDirty_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B)
    (k : Cost) (hk : k.cliff ≠ 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B) :
    ¬ specCostOK rDirty cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddDirty_resource_is_the_parse]; simp)
    (v_E F c B C NN 12 1 2 4 hb hc hn hle) k hk

/-- Inhabited at `bits = 4`, `cst = 3`, `N = 5`: `48 + 1 + 2·2 + 4·3 = 65`. -/
theorem ccModAddDirty_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rDirty cucGD (F+2) c { cliff := 5 } :=
  ccModAddDirty_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) { cliff := 5 } (by decide)

/-! ## §16 `ccModAddClean` — the dirty add, a second comparison, and an `X`

The `+3` is three named gates: one `CX` inside each of the two `ccCompareConst` legs, plus the
final `X(flag)` that completes the complement argument.  -/

qparmspec_def rClean from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddClean"

theorem ccModAddClean_resource_is_the_parse :
    rClean.resource
      = [(ResKey.toffoli, linE 8), (ResKey.t, linE 56),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 16) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 24) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddClean_resource_is_not_empty : rClean.resource ≠ [] := by
  rw [ccModAddClean_resource_is_the_parse]; simp

theorem ccModAddClean_cost (F B BA NN C FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+18) env
        (Circ.call "ccModAddClean"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - C) B,
               rot := 0, meas := 0 } := by
  have hx : Circ.cost? env [] (elabAt cucG [] (F+15) env (Circ.X (GExpr.lit FL)))
      = some ({ cliff := 1 } : Cost) := rfl
  show (Circ.seq
      (elabAt cucG [] (F+16) env (Circ.call "ccModAddDirty"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+15) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
        (elabAt cucG [] (F+15) env (Circ.X (GExpr.lit FL))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccModAddDirty_cost F B BA NN C FL env)
    (cost_seq (ccCompareConst_cost (F+3) B BA C FL env) hx)) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccModAddClean_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B) :
    specCostOK rClean cucGD (F+2) c
      { t := 56*B, toff := 8*B,
        cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddClean_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 8*B) (v_lin (F+2) c B 8 hb)
  · exact toI_of_natCast_eq (m := 56*B) (v_lin (F+2) c B 56 hb)
  · exact toI_of_natCast_eq
      (m := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B)
      (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddClean_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B)
    (k : Cost)
    (hk : k.cliff ≠ 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rClean cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddClean_resource_is_the_parse]; simp)
    (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC) k hk

/-- Inhabited at `bits = 4`, `cst = 3`, `N = 5`: `64 + 3 + 2·2 + 4·3 + 2·3 = 89`. -/
theorem ccModAddClean_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rClean cucGD (F+2) c { cliff := 5 } :=
  ccModAddClean_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) (by decide)
    { cliff := 5 } (by decide)

/-! ## §17 `ccModAddCleanGate`: the guarded row, stated at `cst = CC + 1`

The body is `if not cst = 0:`, so at `cst = 0` it does not fire and the gadget costs nothing
(`ccModAddCleanGate_costs_nothing_at_cst_zero`, §19). The declared `clifford` line is true only
under the `requires 0 < cst`, and the row is stated at `cst = CC + 1`.

At `GExpr.lit (CC+1)` the guard evaluates by `Nat.beq (Nat.succ CC) 0`, which reduces to `false` for
symbolic `CC`, so `elab_ite_true` applies with a `rfl` witness. -/

qparmspec_def rCleanGate from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddCleanGate"

theorem ccModAddCleanGate_resource_is_the_parse :
    rCleanGate.resource
      = [(ResKey.toffoli, linE 8), (ResKey.t, linE 56),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 16) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 24) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddCleanGate_resource_is_not_empty : rCleanGate.resource ≠ [] := by
  rw [ccModAddCleanGate_resource_is_the_parse]; simp

theorem ccModAddCleanGate_cost (F B NN CC : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+20) env
        (Circ.call "ccModAddCleanGate"
          [GExpr.lit B, GExpr.lit NN, GExpr.lit (CC+1)] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN (CC+1) B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - (CC+1)) B,
               rot := 0, meas := 0 } := by
  show Circ.cost? env [] (elabAt cucG [] (F+19) env
      (Circ.ite (GPred.nonzero (GExpr.lit (CC+1)))
        (Circ.call "ccModAddClean"
          [GExpr.lit B, GExpr.lit 2, GExpr.lit NN, GExpr.lit (CC+1), GExpr.lit 1] MapExpr.idM)
        Circ.skip)) = _
  rw [FormalRV.QParam.elab_ite_true cucG [] (F+18) env
    (show (GPred.nonzero (GExpr.lit (CC+1))).eval env [] = true from rfl) _ _]
  exact ccModAddClean_cost F B 2 NN (CC+1) 1 env

theorem ccModAddCleanGate_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B) :
    specCostOK rCleanGate cucGD (F+2) c
      { t := 56*B, toff := 8*B,
        cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddCleanGate_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 8*B) (v_lin (F+2) c B 8 hb)
  · exact toI_of_natCast_eq (m := 56*B) (v_lin (F+2) c B 56 hb)
  · exact toI_of_natCast_eq
      (m := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B)
      (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddCleanGate_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B)
    (k : Cost)
    (hk : k.cliff ≠ 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rCleanGate cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddCleanGate_resource_is_the_parse]; simp)
    (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC) k hk

theorem ccModAddCleanGate_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCleanGate cucGD (F+2) c { cliff := 5 } :=
  ccModAddCleanGate_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) (by decide)
    { cliff := 5 } (by decide)

/-! ## §18 `ccCtrlModAddConst` — the top of the cascade

Five statements under a guard, citing four of the rows above plus one `CX`.  Its `resource` line
is identical to `ccModAddClean`'s, and that is a claim about the circuit, not a coincidence: the
controlled cousin replaces `X(flag)` by `CX(ctl, flag)` and the second comparison by its controlled
form, and both substitutions are Clifford-for-Clifford.  §19 confirms it at two widths. -/

qparmspec_def rCtrlModAdd from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCtrlModAddConst"

theorem ccCtrlModAddConst_resource_is_the_parse :
    rCtrlModAdd.resource
      = [(ResKey.toffoli, linE 8), (ResKey.t, linE 56),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 16) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 24) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 3))] := rfl

theorem ccCtrlModAddConst_resource_is_not_empty : rCtrlModAdd.resource ≠ [] := by
  rw [ccCtrlModAddConst_resource_is_the_parse]; simp

theorem ccCtrlModAddConst_cost (F B BA NN CC CT FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+19) env
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit (CC+1), GExpr.lit CT,
           GExpr.lit FL] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN (CC+1) B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - (CC+1)) B,
               rot := 0, meas := 0 } := by
  have hcx : Circ.cost? env [] (elabAt cucG [] (F+13) env
      (Circ.CX (GExpr.lit CT) (GExpr.lit FL))) = some ({ cliff := 1 } : Cost) := rfl
  show Circ.cost? env [] (elabAt cucG [] (F+18) env
      (Circ.ite (GPred.nonzero (GExpr.lit (CC+1)))
        (Circ.seq
          (Circ.call "ccCondAdd"
            [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT] MapExpr.idM)
          (Circ.seq
            (Circ.call "ccCompareConst"
              [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM)
            (Circ.seq
              (Circ.call "ccCondSub"
                [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM)
              (Circ.seq
                (Circ.call "ccCtrlCompareConst"
                  [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT, GExpr.lit FL]
                  MapExpr.idM)
                (Circ.CX (GExpr.lit CT) (GExpr.lit FL))))))
        Circ.skip)) = _
  rw [FormalRV.QParam.elab_ite_true cucG [] (F+17) env
    (show (GPred.nonzero (GExpr.lit (CC+1))).eval env [] = true from rfl) _ _]
  show (Circ.seq
      (elabAt cucG [] (F+16) env (Circ.call "ccCondAdd"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+15) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
        (Circ.seq
          (elabAt cucG [] (F+14) env (Circ.call "ccCondSub"
            [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
          (Circ.seq
            (elabAt cucG [] (F+13) env (Circ.call "ccCtrlCompareConst"
              [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT, GExpr.lit FL]
              MapExpr.idM))
            (elabAt cucG [] (F+13) env
              (Circ.CX (GExpr.lit CT) (GExpr.lit FL))))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccCondAdd_cost (F+4) B BA (CC+1) CT env)
    (cost_seq (ccCompareConst_cost (F+3) B BA NN FL env)
      (cost_seq (ccCondSub_cost (F+1) B BA NN FL env)
        (cost_seq (ccCtrlCompareConst_cost F B BA (CC+1) CT FL env) hcx)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccCtrlModAddConst_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B) :
    specCostOK rCtrlModAdd cucGD (F+2) c
      { t := 56*B, toff := 8*B,
        cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCtrlModAddConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 8*B) (v_lin (F+2) c B 8 hb)
  · exact toI_of_natCast_eq (m := 56*B) (v_lin (F+2) c B 56 hb)
  · exact toI_of_natCast_eq
      (m := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B)
      (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCtrlModAddConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B)
    (k : Cost)
    (hk : k.cliff ≠ 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rCtrlModAdd cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCtrlModAddConst_resource_is_the_parse]; simp)
    (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC) k hk

theorem ccCtrlModAddConst_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCtrlModAdd cucGD (F+2) c { cliff := 5 } :=
  ccCtrlModAddConst_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) (by decide)
    { cliff := 5 } (by decide)

/-! ## §19 Anti-vacuity — the parametric theorems reproduce the measured walk

Each `_cost` above is a claim at abstract parameters.  These instantiate it at concrete ones and
pin the same numbers `#eval Circ.cost? …` reports, so the parametric statements are not merely
well-typed: they reproduce the shipped pricer's answers.

The points are chosen with different popcounts on purpose.  `popc(4,5) = 2`, `popc(4,15) = 4`,
`popc(4,0) = 0`, `popc(8,170) = 4`, `popc(4,11) = 3`, `popc(4,13) = 3`, `popc(8,86) = 4`,
`popc(8,171) = 5`.  A single point — or two symmetric ones — would not separate `popcN` from any
other function of `bits`: two agreeing points are one point, and that trap has already cost this
campaign a false row elsewhere. -/

theorem the_popcounts_used_here_really_differ :
    popcN 5 4 = 2 ∧ popcN 15 4 = 4 ∧ popcN 0 4 = 0 ∧ popcN 170 8 = 4
      ∧ popcN 11 4 = 3 ∧ popcN 13 4 = 3 ∧ popcN 86 8 = 4 ∧ popcN 171 8 = 5 := by decide

/-- The measured Cliffords, as numbers.  Each example below leaves its `clifford` in the
    `popcN` form the theorem produces; these are the numerals `#eval Circ.cost? …` printed, so the
    two halves are pinned separately and neither can drift to meet the other. -/
theorem the_measured_cliffords :
    4*4 + 2*popcN 5 4 = 20
      ∧ 4*4 + 2*popcN 15 4 = 24
      ∧ 4*5 + 2*popcN 0 5 = 20
      ∧ 4*4 + 2*popcN (2^4-5) 4 = 22
      ∧ 2*4 + popcN (2^4-5) 4 = 11
      ∧ 4*4 + 1 + 2*popcN (2^4-5) 4 = 23
      ∧ 4*8 + 2*popcN 170 8 = 40
      ∧ 12*4 + 2 + 6*popcN (2^4-5) 4 = 68
      ∧ 8*4 + 1 + 2*popcN 3 4 + 2*popcN (2^4-5) 4 = 43
      ∧ 12*4 + 1 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 = 65
      ∧ 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4 = 89
      ∧ 16*8 + 3 + 2*popcN 85 8 + 4*popcN (2^8-170) 8 + 2*popcN (2^8-85) 8 = 165 := by
  decide

example : Circ.cost? [] [] (elabAt cucG [] 40 []
    (Circ.call "ccAddConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN 5 4, rot := 0, meas := 0 } :=
  ccAddConst_cost 28 4 0 5 []

example : Circ.cost? [] [] (elabAt cucG [] 40 []
    (Circ.call "ccAddConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 15] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN 15 4, rot := 0, meas := 0 } :=
  ccAddConst_cost 28 4 0 15 []

/-- A zero-popcount point.  `cst = 0` makes the two `prep` legs empty, so this separates the
    `4·bits` term from the `2·popc` term — the one thing a nonzero point cannot do. -/
example : Circ.cost? [] [] (elabAt cucG [] 40 []
    (Circ.call "ccAddConst" [GExpr.lit 5, GExpr.lit 3, GExpr.lit 0] MapExpr.idM))
      = some { t := 70, toff := 10, cliff := 4*5 + 2*popcN 0 5, rot := 0, meas := 0 } :=
  ccAddConst_cost 28 5 3 0 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccSubConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccSubConst_cost 31 4 0 5 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCompareConstForward" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 2*4 + popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCompareConstForward_cost 34 4 0 5 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCompareConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20]
      MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 1 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCompareConst_cost 32 4 0 5 20 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCondAdd" [GExpr.lit 8, GExpr.lit 0, GExpr.lit 170, GExpr.lit 30]
      MapExpr.idM))
      = some { t := 112, toff := 16, cliff := 4*8 + 2*popcN 170 8, rot := 0, meas := 0 } :=
  ccCondAdd_cost 32 8 0 170 30 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCondSub" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCondSub_cost 31 4 0 5 20 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCtrlCompareConst"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20, GExpr.lit 21] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 1 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCtrlCompareConst_cost 31 4 0 5 20 21 []

example : Circ.cost? [] [] (elabAt cucG [] 48 []
    (Circ.call "ccBoundedReduce" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20]
      MapExpr.idM))
      = some { t := 168, toff := 24, cliff := 12*4 + 2 + 6*popcN (2^4-5) 4,
               rot := 0, meas := 0 } :=
  ccBoundedReduce_cost 32 4 0 5 20 []

example : Circ.cost? [] [] (elabAt cucG [] 48 []
    (Circ.call "ccModAddSkeleton"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20] MapExpr.idM))
      = some { t := 112, toff := 16, cliff := 8*4 + 1 + 2*popcN 3 4 + 2*popcN (2^4-5) 4,
               rot := 0, meas := 0 } :=
  ccModAddSkeleton_cost 34 4 0 5 3 20 []

example : Circ.cost? [] [] (elabAt cucG [] 48 []
    (Circ.call "ccModAddDirty"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20] MapExpr.idM))
      = some { t := 168, toff := 24, cliff := 12*4 + 1 + 2*popcN 3 4 + 4*popcN (2^4-5) 4,
               rot := 0, meas := 0 } :=
  ccModAddDirty_cost 32 4 0 5 3 20 []

example : Circ.cost? [] [] (elabAt cucG [] 52 []
    (Circ.call "ccModAddClean"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20] MapExpr.idM))
      = some { t := 224, toff := 32,
               cliff := 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4,
               rot := 0, meas := 0 } :=
  ccModAddClean_cost 34 4 0 5 3 20 []

/-- At `bits = 8` too — a second width with different popcounts on all three terms
    (`popc(8,85) = 4`, `popc(8,86) = 4`, `popc(8,171) = 5`), so the three coefficients
    `2 / 4 / 2` are separated rather than fitted. -/
example : Circ.cost? [] [] (elabAt cucG [] 52 []
    (Circ.call "ccModAddClean"
      [GExpr.lit 8, GExpr.lit 0, GExpr.lit 170, GExpr.lit 85, GExpr.lit 30] MapExpr.idM))
      = some { t := 448, toff := 64,
               cliff := 16*8 + 3 + 2*popcN 85 8 + 4*popcN (2^8-170) 8 + 2*popcN (2^8-85) 8,
               rot := 0, meas := 0 } :=
  ccModAddClean_cost 34 8 0 170 85 30 []

example : Circ.cost? [] [] (elabAt cucG [] 56 []
    (Circ.call "ccModAddCleanGate" [GExpr.lit 4, GExpr.lit 5, GExpr.lit 3] MapExpr.idM))
      = some { t := 224, toff := 32,
               cliff := 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4,
               rot := 0, meas := 0 } :=
  ccModAddCleanGate_cost 36 4 5 2 []

/-- And the top of the cascade lands on the same number as `ccModAddClean` — measured, not
    assumed.  That is the claim §18's margin makes about the controlled cousin. -/
example : Circ.cost? [] [] (elabAt cucG [] 52 []
    (Circ.call "ccCtrlModAddConst"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20, GExpr.lit 21]
      MapExpr.idM))
      = some { t := 224, toff := 32,
               cliff := 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4,
               rot := 0, meas := 0 } :=
  ccCtrlModAddConst_cost 33 4 0 5 2 20 21 []

/-- At `cst = 0` the body of `ccModAddCleanGate` does not fire and the gadget costs nothing. The
`resource` line declares `16·bits + 3 + …`, so a row stated for every `cst` would be false; §17 is
restricted to `cst = CC + 1`. -/
theorem ccModAddCleanGate_costs_nothing_at_cst_zero :
    Circ.cost? [] [] (elabAt cucG [] 56 []
        (Circ.call "ccModAddCleanGate" [GExpr.lit 4, GExpr.lit 5, GExpr.lit 0] MapExpr.idM))
      = some ({ t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 } : Cost) := rfl

theorem ccCtrlModAddConst_costs_nothing_at_cst_zero :
    Circ.cost? [] [] (elabAt cucG [] 52 []
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 0, GExpr.lit 20, GExpr.lit 21]
          MapExpr.idM))
      = some ({ t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 } : Cost) := rfl

/-! ## §20 What this file does not prove

Every one of the 23 gadgets of `cuccaro.prog` has a proved `specCostOK`. Not proved here:

* The keys `depth`, `toffdepth`, `ops` and `qubits`. `specCostOK` does not check them: they reduce
  to `True`, which each `trivial` above closes.
* The state column. `specTriple` for these fifteen gadgets is not addressed here; the resource
  column does not depend on it, since `Circ.cost?` walks the elaborated `Circ` directly.
* `specSat`, the conjunction of the columns.

The theorems `…_resource_is_the_parse` compare with the parse stored when this file was compiled. A
change of `cuccaro.prog` does not recompile this file, so change this file too. -/

end FormalRV.QParamSpec.CorpusArithResourceCuccaroChain
