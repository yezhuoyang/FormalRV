/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookup — ★★★★★
  **THE PREFIX LADDER OF `unarylookup.prog` — AND THE FIRST SECOND LANE ON THE CALL-CELL RAIL.**

  ⚠⚠ **`unarylookup.prog` HAD NEVER BEEN BOUND IN LEAN.**  It parses (`check_arith_progs.py` counts
  it among the 16) and an earlier handoff recorded *"every row surveyed AGREES with its declared
  block"* — but **no `prog_env` for it existed anywhere in the tree**, so nothing had ever priced a
  row of it through `Circ.cost?`.  A survey is not a pricing.  §2 below is the first one.

  ## What §2 measured, and what it changes

  All ten blocks were priced against `Circ.cost?` on the real parse.  **Eight AGREE** — the recorded
  claim holds, now for the right reason.  ⚠⚠ **But the cluster is NOT "cheap breadth":**

  | shape | rows | status |
  |---|---|---|
  | leaf                                   | `ulPrefixStep`                              | closed here |
  | loop, cell is a **CALL**               | `ulPrefixCascade`, `ulPrefixUncompute`      | closed here — **the new rail** |
  | `seq` of calls                         | `ulPrefixComputeUncompute`                  | closed here |
  | bitmask loop, primitive cell           | `ulAddrFlips`, `ulWordCnots`                | measured, reachable, NOT yet written |
  | `seq` of five calls                    | `ulIteration`                               | measured, reachable, NOT yet written |
  | loop, call cell, **reindexed** `2^w−1−k` | `ulMultiIteration`                        | measured, reachable, NOT yet written |
  | **SELF-RECURSIVE**                     | `ulGrayWalk`, and `ulGrayRead` through it   | ⛔ BLOCKED |

  ★★ **`ulPrefixCascade` IS THE POINT OF THIS FILE.**  Its body is `for 0 ≤ k < n:
  ulPrefixStep(k) @ id()` — a loop whose cell is a gadget CALL, in a lane that has nothing to do
  with `gidney_modadd.prog`.  `QParamSpec/CostCallLoop.cost_call_forRange_const_env` prices it from
  `ulPrefixStep`'s own cost lemma, cited verbatim, with `hga` discharged by `rfl` and `hfc` by
  `omega`.  That the same rule closes a second, unrelated lane on its first use is the evidence
  that the consolidation is a rail and not a one-row trick.

  ⚠⚠ **THE SELF-RECURSION BLOCKER IS BIGGER THAN IT WAS FILED AS.**  It was recorded against
  `Phaseup` (4 rows) and `MeasuredSqrtUnlookup` (3).  Measured today it also owns `ulGrayWalk` and
  `ulGrayRead` here, the three Gray rows of `Windowed/windowed.prog` (which reach it through
  `ulGrayRead`), and five of the seven in `BabbushQROM/babbushqrom.prog` (`bqTree`/`bqTreeRev` call
  themselves, and `bqRead`/`bqReadRev`/`bqLookupAdd` are wrappers).  **Seventeen rows, one rule.**
  ★ Concrete-depth instances price fine today — `ulGrayWalk(1,0,1,0)` measures `toff=2, cliff=3` —
  so the gap is exactly the parametric step, as filed.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAddChain
import FormalRV.QParamSpec.CostCallLoop
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithResourceUnaryLookup

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.QParamSpec.CostCallLoop (cost_call_forRange_const_env)

set_option maxHeartbeats 4000000

/-! ## §1 THE FILE, AS A PARSE — the first binding of `unarylookup.prog` in Lean -/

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

/-- ⚠ ANTI-VACUITY ON THE BINDING ITSELF: the env is the file, not an empty list.  `use` splices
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

/-- ⚠ `ulPrefixUncompute` carries the SAME block as `ulPrefixCascade` — it is the same ladder walked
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

/-- ⚠⚠ `specCostOK` is `∀ (k,v) ∈ resource, …`; an EMPTY list holds of EVERY cost. -/
theorem ulStep_resource_is_not_empty : ulStepR.resource ≠ [] := by
  rw [ulStep_resource_is_the_parse]; simp
theorem ulCasc_resource_is_not_empty : ulCascR.resource ≠ [] := by
  rw [ulCasc_resource_is_the_parse]; simp
theorem ulUnc_resource_is_not_empty : ulUncR.resource ≠ [] := by
  rw [ulUnc_resource_is_the_parse]; simp
theorem ulCU_resource_is_not_empty : ulCUR.resource ≠ [] := by
  rw [ulCU_resource_is_the_parse]; simp

/-! ## §2 THE PRICED PARSES

★ The whole ladder is Toffoli-only: `clifford = 0` at every row, which is a CLAIM the columns below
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
  -- ⚠ `show` reduces `Circ.substE`; `rfl` alone does not, and the fuel under the call must be a
  --   `_ + 1` for the `CCX` arm of `elabAt` to fire at all.
  show (elabAt ulG aenv (F + 1) env
      (Circ.CCX ((GExpr.lit 2).mul (GExpr.lit iv))
        (((GExpr.lit 2).mul (GExpr.lit iv)).add (GExpr.lit 1))
        (((GExpr.lit 2).mul (GExpr.lit iv)).add (GExpr.lit 2)))).costN? 0 env aenv = _
  rfl

/-- ### §2b ★★★★★★ THE CALL-CELL LOOP, IN A SECOND LANE.

    `for 0 ≤ k < n: ulPrefixStep(k) @ id()`.  `hcell` is `ulStep_cost` cited verbatim; `hga` is
    `rfl` (the certificate descends through the call to the `CCX`); `hfc` is `omega`.  No loop
    induction, no unrolling, and the callee is CITED. -/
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
        (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, FormalRV.Symbolic.NExpr.subst, hA])
        (fun k => ulStep_cost F _ _ (("k", 0 + k) :: env) aenv rfl)]
  simp

/-- ### §2c the same ladder downwards — the cell index is `(n-1) - k`, and the cost does NOT move
    with it, so this is still the CONSTANT-cell rule and not the Σ one. -/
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
        (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, FormalRV.Symbolic.NExpr.subst, hA])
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

/-! ## §3 THE FOUR COLUMNS -/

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

/-! ## §4 THE NEGATIVE CONTROLS — at an ARBITRARY `Cost`

⚠⚠ Everything above shows the blocks are SATISFIED.  Only these show they can REJECT.
★ Two per row: one on `toffoli` (which MOVES with `n`) and one on `clifford` (which is `0` and is a
CLAIM, not a default — a row whose only guard is on the moving key cannot catch a Clifford leak). -/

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

/-- ⚠ INHABITED at `n = 5`: the ladder costs `5` Toffoli and `4` is refused. -/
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

/-- ⚠⚠ **THE COMPOSITE IS NOT THE LEAF.**  `ulPrefixComputeUncompute` costs `2n`, so the ladder's
    own `n` is REFUSED there.  Without this, a copy-paste of the cascade's column into the
    composite's would have gone green at `n = 0` and nowhere else. -/
theorem ulCU_refutes_the_single_ladder (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK ulCUR ulD F c { toff := 5 } :=
  ulCU_refutes_a_wrong_toffoli F c 5 hn { toff := 5 } (by decide)

/-! ## §5 THE AXIOM GATE -/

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
