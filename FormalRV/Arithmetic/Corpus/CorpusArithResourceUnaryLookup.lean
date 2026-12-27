import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAddChain
import FormalRV.QParamSpec.Cost.CostCallLoop

/-!
# Resource rows for the prefix ladder of `unarylookup.prog`

This module binds `UnaryLookup/unarylookup.prog` (`prog_env ulG`, 33 gadgets including the spliced
`cuccaro.prog`, pinned by `ulG_is_the_file`) and prices four rows of its prefix ladder: the one-`CCX`
leaf `ulPrefixStep`, the loops `ulPrefixCascade` and `ulPrefixUncompute`, and their composite
`ulPrefixComputeUncompute`. The two loops have a gadget call as their cell and are priced by
`CostCallLoop.cost_call_forRange_const_env` from `ulStep_cost` (`ulCasc_cost`, `ulUnc_cost`), and
`ulCU_cost` composes them by `cost_seq`; all four rows are Toffoli-only with `clifford = 0`. Each row
has a `_specCostOK`, and `ulCasc_refutes_a_wrong_toffoli`, `ulCasc_refutes_a_nonzero_clifford` and
`ulCU_refutes_a_wrong_toffoli` are the negative controls. The file's other rows (`ulAddrFlips`,
`ulWordCnots`, `ulIteration`, `ulMultiIteration`, `ulGrayWalk`, `ulGrayRead`) are not priced here.

The rows have different shapes: a leaf (`ulPrefixStep`), loops whose cell is a call
(`ulPrefixCascade`, `ulPrefixUncompute`), a `seq` of calls (`ulPrefixComputeUncompute`), bitmask
loops with a primitive cell (`ulAddrFlips`, `ulWordCnots`), a `seq` of five calls (`ulIteration`),
a call loop reindexed at `2^w−1−k` (`ulMultiIteration`), and the self-recursive `ulGrayWalk` with
its wrapper `ulGrayRead`. The bitmask, five-call and reindexed rows are priced in
`CorpusArithResourceUnaryLookupIter`, the self-recursive ones in `CorpusArithResourceGrayWalk`.
`ulPrefixCascade`'s body `for 0 ≤ k < n: ulPrefixStep(k) @ id()` is priced by the same call-cell
loop rule used for `gidney_modadd.prog`, cited from `ulPrefixStep`'s cost lemma, with `hga`
discharged by `rfl` and `hfc` by `omega`.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithResourceUnaryLookup

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.QParamSpec.CostCallLoop (cost_call_forRange_const_env)

set_option maxHeartbeats 4000000

/-! ## §1 The file, as a parse — the first binding of `unarylookup.prog` in Lean -/

prog_env ulG from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog"
qparmspec_defs ulD from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog"

qparmspec_def ulStepR from
  "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulPrefixStep"
qparmspec_def ulCascR from
  "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulPrefixCascade"
qparmspec_def ulUncR from
  "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulPrefixUncompute"
qparmspec_def ulCUR from
  "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulPrefixComputeUncompute"

/-- Anti-vacuity on the binding itself: the env is the file, not an empty list.  `use` splices
    `cuccaro.prog` in, so `33` is this file's ten plus the adder library it cites. -/
theorem ulG_is_the_file : ulG.length = 33 := rfl

theorem ulStep_resource_is_the_parse :
    ulStepR.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 0), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.lit 1), (ResKey.qubits, SExpr.lit 3)] := rfl

theorem ulCasc_resource_is_the_parse :
    ulCascR.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.lit 0), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))] := rfl

/-- `ulPrefixUncompute` carries the same block as `ulPrefixCascade` — it is the same ladder walked
    downwards.  Pinned separately because they are separate blocks and a repair to one is not a
    repair to the other. -/
theorem ulUnc_resource_is_the_parse :
    ulUncR.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.lit 0), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))] := rfl

theorem ulCU_resource_is_the_parse :
    ulCUR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "n")),
         (ResKey.clifford, SExpr.lit 0), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))] := rfl

/-- `specCostOK` is `∀ (k,v) ∈ resource, …`; an empty list holds of every cost. -/
theorem ulStep_resource_is_not_empty : ulStepR.resource ≠ [] := by
  rw [ulStep_resource_is_the_parse]; simp
theorem ulCasc_resource_is_not_empty : ulCascR.resource ≠ [] := by
  rw [ulCasc_resource_is_the_parse]; simp
theorem ulUnc_resource_is_not_empty : ulUncR.resource ≠ [] := by
  rw [ulUnc_resource_is_the_parse]; simp
theorem ulCU_resource_is_not_empty : ulCUR.resource ≠ [] := by
  rw [ulCU_resource_is_the_parse]; simp

/-! ## §2 The priced parses

The whole ladder is Toffoli-only: `clifford = 0` at every row, which is a claim the columns below
carry and not a default — §4's refutations reject a nonzero `clifford` too. -/

/-- ### §2a the leaf — one `CCX`. -/
theorem ulStep_cost (F iv : Nat) (A : GExpr) (env : List (String × Nat)) (aenv : ArrEnv)
    (hA : A.eval env aenv = iv) :
    Circ.cost? env aenv (elabAt ulG aenv (F + 2) env
        (Circ.call "ulPrefixStep" [A] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := ulG) (aenv := aenv) (f := F + 1) (env := env)
        (n := "ulPrefixStep") rfl [A] rfl]
  simp only [List.map_cons, List.map_nil, hA]
  -- `show` reduces `Circ.substE`; `rfl` alone does not, and the fuel under the call must be a
  --   `_ + 1` for the `CCX` arm of `elabAt` to fire at all.
  show (elabAt ulG aenv (F + 1) env
      (Circ.CCX ((GExpr.lit 2).mul (GExpr.lit iv))
        (((GExpr.lit 2).mul (GExpr.lit iv)).add (GExpr.lit 1))
        (((GExpr.lit 2).mul (GExpr.lit iv)).add (GExpr.lit 2)))).costN? 0 env aenv = _
  rfl

/-- ### §2b the call-cell loop, in a second lane.

    `for 0 ≤ k < n: ulPrefixStep(k) @ id()`.  `hcell` is `ulStep_cost` cited verbatim; `hga` is
    `rfl` (the certificate descends through the call to the `CCX`); `hfc` is `omega`.  No loop
    induction, no unrolling, and the callee is cited. -/
theorem ulCasc_cost (F nv : Nat) (A : GExpr) (env : List (String × Nat)) (aenv : ArrEnv)
    (hA : A.eval env aenv = nv) :
    Circ.cost? env aenv (elabAt ulG aenv (F + 4) env
        (Circ.call "ulPrefixCascade" [A] MapExpr.idM))
      = some { t := nv * 7, toff := nv * 1, cliff := 0, rot := 0, meas := 0 } := by
  show (elabAt ulG aenv (F + 2 + 2) env
        (Circ.call "ulPrefixCascade" [A] MapExpr.idM)).costN? 0 env aenv = _
  rw [cost_call_forRange_const_env (genv := ulG) (aenv := aenv) env env (F+2) 2
        (name := "ulPrefixCascade") rfl [A] rfl rfl
        (by simp only [List.map_cons, List.map_nil, hA]; rfl)
        (by omega) rfl
        ({ t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } : Cost) nv
        (by simp [nexpr_eval, FormalRV.Symbolic.NExpr.subst, hA])
        (fun k => ulStep_cost F _ _ (("k", 0 + k) :: env) aenv rfl)]
  simp

/-- ### §2c the same ladder downwards — the cell index is `(n-1) - k`, and the cost does not move
    with it, so this is still the constant-cell rule and not the Σ one. -/
theorem ulUnc_cost (F nv : Nat) (A : GExpr) (env : List (String × Nat)) (aenv : ArrEnv)
    (hA : A.eval env aenv = nv) :
    Circ.cost? env aenv (elabAt ulG aenv (F + 4) env
        (Circ.call "ulPrefixUncompute" [A] MapExpr.idM))
      = some { t := nv * 7, toff := nv * 1, cliff := 0, rot := 0, meas := 0 } := by
  show (elabAt ulG aenv (F + 2 + 2) env
        (Circ.call "ulPrefixUncompute" [A] MapExpr.idM)).costN? 0 env aenv = _
  rw [cost_call_forRange_const_env (genv := ulG) (aenv := aenv) env env (F+2) 2
        (name := "ulPrefixUncompute") rfl [A] rfl rfl
        (by simp only [List.map_cons, List.map_nil, hA]; rfl)
        (by omega) rfl
        ({ t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } : Cost) nv
        (by simp [nexpr_eval, FormalRV.Symbolic.NExpr.subst, hA])
        (fun k => ulStep_cost F _ _ (("k", 0 + k) :: env) aenv rfl)]
  simp

/-- ### §2d compute-then-uncompute — `cost_seq` of the two above. -/
theorem ulCU_cost (F nv : Nat) (A : GExpr) (env : List (String × Nat)) (aenv : ArrEnv)
    (hA : A.eval env aenv = nv) :
    Circ.cost? env aenv (elabAt ulG aenv (F + 6) env
        (Circ.call "ulPrefixComputeUncompute" [A] MapExpr.idM))
      = some { t := nv * 7 + nv * 7, toff := nv * 1 + nv * 1, cliff := 0, rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := ulG) (aenv := aenv) (f := F + 5) (env := env)
        (n := "ulPrefixComputeUncompute") rfl [A] rfl]
  simp only [List.map_cons, List.map_nil, hA]
  rw [show (Circ.substE _ _ : Circ)
        = (Circ.call "ulPrefixCascade" [GExpr.lit nv] MapExpr.idM
            ⨾ Circ.call "ulPrefixUncompute" [GExpr.lit nv] MapExpr.idM) from rfl]
  rw [FormalRV.QParam.elab_seq]
  exact cost_seq (ulCasc_cost F nv (GExpr.lit nv) env aenv rfl)
    (ulUnc_cost F nv (GExpr.lit nv) env aenv rfl)

/-! ## §3 The four columns -/

theorem ulStep_specCostOK (F : Nat) (c : Ctx) :
    specCostOK ulStepR ulD F c { t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulStep_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ulCasc_specCostOK (F : Nat) (c : Ctx) (nv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) :
    specCostOK ulCascR ulD F c
      { t := nv * 7, toff := nv * 1, cliff := 0, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulCasc_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := nv * 1) ?_
    rw [show nv * 1 = nv from by omega, evalF_var_any]; exact hn
  · refine toI_of_natCast_eq (m := nv * 7) ?_
    rw [show nv * 7 = 7 * nv from by omega]
    exact evalF_mul_nat ulD F c _ _ 7 nv (evalF_lit_any _ _ _ 7)
      (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ulUnc_specCostOK (F : Nat) (c : Ctx) (nv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) :
    specCostOK ulUncR ulD F c
      { t := nv * 7, toff := nv * 1, cliff := 0, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulUnc_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := nv * 1) ?_
    rw [show nv * 1 = nv from by omega, evalF_var_any]; exact hn
  · refine toI_of_natCast_eq (m := nv * 7) ?_
    rw [show nv * 7 = 7 * nv from by omega]
    exact evalF_mul_nat ulD F c _ _ 7 nv (evalF_lit_any _ _ _ 7)
      (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ulCU_specCostOK (F : Nat) (c : Ctx) (nv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) :
    specCostOK ulCUR ulD F c
      { t := nv * 7 + nv * 7, toff := nv * 1 + nv * 1, cliff := 0, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulCU_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := nv * 1 + nv * 1) ?_
    rw [show nv * 1 + nv * 1 = 2 * nv from by omega]
    exact evalF_mul_nat ulD F c _ _ 2 nv (evalF_lit_any _ _ _ 2)
      (by rw [evalF_var_any]; exact hn)
  · refine toI_of_natCast_eq (m := nv * 7 + nv * 7) ?_
    rw [show nv * 7 + nv * 7 = 14 * nv from by omega]
    exact evalF_mul_nat ulD F c _ _ 14 nv (evalF_lit_any _ _ _ 14)
      (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

/-! ## §4 The negative controls — at an arbitrary `Cost`

Everything above shows the blocks are satisfied.  Only these show they can reject.
Two per row: one on `toffoli` (which moves with `n`) and one on `clifford` (which is `0` and is a
claim, not a default — a row whose only guard is on the moving key cannot catch a Clifford leak). -/

theorem ulCasc_refutes_a_wrong_toffoli (F : Nat) (c : Ctx) (nv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ))
    (k : Cost) (hk : k.toff ≠ nv) : ¬ specCostOK ulCascR ulD F c k := by
  intro h
  have hmem : (ResKey.toffoli, SExpr.var "n") ∈ ulCascR.resource := by
    rw [ulCasc_resource_is_the_parse]; simp
  have h2 : ((k.toff : ℕ) : ℤ) = toI (SExpr.evalF ulD F c (SExpr.var "n")) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := nv) (by rw [evalF_var_any]; exact hn)] at h2
  exact hk (by exact_mod_cast h2)

theorem ulCasc_refutes_a_nonzero_clifford (F : Nat) (c : Ctx)
    (k : Cost) (hk : k.cliff ≠ 0) : ¬ specCostOK ulCascR ulD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 0) ∈ ulCascR.resource := by
    rw [ulCasc_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF ulD F c (SExpr.lit 0)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)] at h2
  exact hk (by exact_mod_cast h2)

/-- Inhabited at `n = 5`: the ladder costs `5` Toffoli and `4` is refused. -/
theorem ulCasc_refutes_four_at_five (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK ulCascR ulD F c { toff := 4 } :=
  ulCasc_refutes_a_wrong_toffoli F c 5 hn { toff := 4 } (by decide)

theorem ulCU_refutes_a_wrong_toffoli (F : Nat) (c : Ctx) (nv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ))
    (k : Cost) (hk : k.toff ≠ 2 * nv) : ¬ specCostOK ulCUR ulD F c k := by
  intro h
  have hmem : (ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "n")) ∈ ulCUR.resource := by
    rw [ulCU_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2 * nv)
        (evalF_mul_nat ulD F c _ _ 2 nv (evalF_lit_any _ _ _ 2)
          (by rw [evalF_var_any]; exact hn))] at h2
  exact hk (by exact_mod_cast h2)

/-- **The composite is not the leaf.**  `ulPrefixComputeUncompute` costs `2n`, so the ladder's
    own `n` is refused there.  Without this, a copy-paste of the cascade's column into the
    composite's would have gone green at `n = 0` and nowhere else. -/
theorem ulCU_refutes_the_single_ladder (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK ulCUR ulD F c { toff := 5 } :=
  ulCU_refutes_a_wrong_toffoli F c 5 hn { toff := 5 } (by decide)

/-! ## §5 The axiom gate -/

#print axioms ulG_is_the_file
#print axioms ulStep_cost
#print axioms ulCasc_cost
#print axioms ulUnc_cost
#print axioms ulCU_cost
#print axioms ulStep_specCostOK
#print axioms ulCasc_specCostOK
#print axioms ulUnc_specCostOK
#print axioms ulCU_specCostOK
#print axioms ulCasc_refutes_a_wrong_toffoli
#print axioms ulCasc_refutes_a_nonzero_clifford
#print axioms ulCasc_refutes_four_at_five
#print axioms ulCU_refutes_the_single_ladder

end FormalRV.QParamSpec.CorpusArithResourceUnaryLookup
