/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceModMultFold — ★★★★★★
  **THE LAST TWO `gidney_modadd.prog` ROWS — A FOLD WHOSE CELL IS A GADGET CALL.**

  `maModMultConst` and `maModMultInPlace` were the two rows left open after the other seven closed.
  Their `clifford` / `ops` are

      Σ k < multBits . ctrlCliff(bits + 1, N, (a · 2^k) % N)

  — a Σ over a `define` whose ARGUMENT MOVES WITH `k`, so no closed form exists (measured: at
  `bits=2, N=3, a=2, multBits=2` the two trips cost 107 and 109 cliffords; no `multBits · c` can be
  216).  The recorded refusal said the cost side *"needs `cost_unrollAsc_sum` at a cell that is
  itself a call — one step, not a rail hole."*

  ⚠⚠ **IT WAS A RAIL HOLE, AND IT IS NOW CLOSED.**  `Grover.cost_call_forRange_sum` elaborates its
  cell under `("k", …) :: eenv` and prices it under `lenv`; `maCtrlModAddConst_cost` — like every
  `<g>_cost` lemma in this tree — is stated with ONE environment in both positions, so it could not
  instantiate `hcell` at all.  `QParamSpec/CostEnvCongr.lean` proved the semantics
  (`costN?` ignores its `VarEnv` on a GROUND circuit) and `QParamSpec/CostCallLoop.lean` makes it
  usable.  ★ The groundness side condition is NOT a new induction: `Elab.lean` §7b′'s `groundAfter`
  certificate closes it by **`rfl` through the call, at symbolic `bits`/`N`/`a`/`multBits`**.

  ## What is proved here

  | row | key | value |
  |---|---|---|
  | `maMultTargetSwap` | clifford | `3·multBits` |
  | `maModMultConst`   | toffoli/t | `multBits·(10(bits+1)+2)` / `multBits·(70(bits+1)+14)` |
  | `maModMultConst`   | clifford | `Σ k < multBits . ctrlCliff(bits+1, N, (a·2^k) % N)` |
  | `maModMultInPlace` | toffoli/t | `2·multBits·(…)` — the swap stage is Clifford-only |
  | `maModMultInPlace` | clifford | `Σ(a) + 3·multBits + Σ((N−ainv) % N)` |

  ★ **ONE Σ BRIDGE SERVES ALL THREE SUMS.**  `ctrlCliff_fold_eval` takes the multiplier as an
  ARBITRARY `SExpr` with its ℕ value as a hypothesis, so `maModMultInPlace`'s second fold — whose
  multiplier is `(N − ainv) % N`, not a variable — is the same lemma at a different argument.  That
  is what the `.prog`'s own margin demands: *"the two halves use different constants, so one shared
  popcount term cannot serve both"* — two Σs, one rule.

  ⚠ `maMultTargetSwap` was NOT open in the census, and that is a census OVER-COUNT: the file
  `CorpusArithModularAdder.lean` binds the gadget and states a `Gate`-level term pin, but no
  `specCostOK` for it existed anywhere in the tree.  Its column is discharged here.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAddChain
import FormalRV.QParamSpec.CostCallLoop
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithResourceModMultFold

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq)
open FormalRV.QParamSpec.CorpusArithResourceModAdd (maG maGD)
open FormalRV.QParamSpec.CorpusArithResourceModAddChain
  (maCtrlModAddConst_cost ctrlCliff_app_eval)
open FormalRV.QParamSpec.CostCallLoop (cost_call_forRange_sum_env cost_call_forRange_const_env)

set_option maxHeartbeats 4000000

/-! ## §1 THE CALLEE'S CLIFFORD CELL, AS A ℕ FUNCTION OF THE CONSTANT

★ This is `maCtrlModAddConst`'s own proved `clifford`, named so the fold can quantify over it.
It is NOT a new claim — `maCtrlModAddConst_cost` is where it is established. -/

/-- `ctrlCliff(m+2, Nv, cv)` as a ℕ.  ⚠ `m + 2` is the callee's `bits + 1` at `bits = m + 1`. -/
def ctrlCliffN (m Nv cv : Nat) : Nat :=
  5 * (8 * m + 10) + 1
    + 2 * (2 * popcN cv (m + 2) + popcN (2 ^ (m + 2) - Nv) (m + 2) + popcN Nv (m + 2)
           + popcN (2 ^ (m + 2) - cv) (m + 2))

/-- ★ `Finset.range` (what the loop rule produces) ↔ `List.range` (what `evalF_sum_nat` produces).
    The two Σ rails meet exactly here; without it the cost and the spec are different objects. -/
theorem finset_sum_eq_list_sum (g : Nat → Nat) : ∀ n : Nat,
    ∑ k ∈ Finset.range n, g k = ((List.range n).map g).sum := by
  intro n; induction n with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp

/-! ## §2 THE PARSES — READ, NEVER GUESSED (`#eval repr` first, then pinned) -/

qparmspec_def mmtsR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maMultTargetSwap"
qparmspec_def mmcR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maModMultConst"
qparmspec_def mmipR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maModMultInPlace"

/-- the Σ body shared by all three folds, at an ARBITRARY multiplier expression. -/
def ctrlCliffFold (CE : SExpr) : SExpr :=
  SExpr.sum "k" (SExpr.var "multBits")
    (SExpr.app "ctrlCliff"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
       SExpr.mod (SExpr.mul CE (SExpr.pow (SExpr.lit 2) (SExpr.var "k"))) (SExpr.var "N")])

def ctrlOpsFold (CE : SExpr) : SExpr :=
  SExpr.sum "k" (SExpr.var "multBits")
    (SExpr.app "ctrlOps"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
       SExpr.mod (SExpr.mul CE (SExpr.pow (SExpr.lit 2) (SExpr.var "k"))) (SExpr.var "N")])

/-- the `(N − ainv) % N` multiplier of stage 3. -/
def coMul : SExpr := SExpr.mod (SExpr.sub (SExpr.var "N") (SExpr.var "ainv")) (SExpr.var "N")

theorem mmts_resource_is_the_parse :
    mmtsR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "multBits")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "multBits")),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))] := rfl

theorem mmc_resource_is_the_parse :
    mmcR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.var "multBits")
            (SExpr.add (SExpr.mul (SExpr.lit 10)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 2))),
         (ResKey.t, SExpr.mul (SExpr.var "multBits")
            (SExpr.add (SExpr.mul (SExpr.lit 70)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 14))),
         (ResKey.clifford, ctrlCliffFold (SExpr.var "a")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, ctrlOpsFold (SExpr.var "a"))] := rfl

theorem mmip_resource_is_the_parse :
    mmipR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))
            (SExpr.add (SExpr.mul (SExpr.lit 10)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 2))),
         (ResKey.t, SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))
            (SExpr.add (SExpr.mul (SExpr.lit 70)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 14))),
         (ResKey.clifford, SExpr.add
            (SExpr.add (ctrlCliffFold (SExpr.var "a"))
              (SExpr.mul (SExpr.lit 3) (SExpr.var "multBits")))
            (ctrlCliffFold coMul)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add
            (SExpr.add (ctrlOpsFold (SExpr.var "a"))
              (SExpr.mul (SExpr.lit 3) (SExpr.var "multBits")))
            (ctrlOpsFold coMul))] := rfl

/-- ⚠⚠ `specCostOK` is `∀ (k,v) ∈ resource, …`; an EMPTY list holds of EVERY cost.  Without these
    three the columns below are green and dead. -/
theorem mmts_resource_is_not_empty : mmtsR.resource ≠ [] := by
  rw [mmts_resource_is_the_parse]; simp

theorem mmc_resource_is_not_empty : mmcR.resource ≠ [] := by
  rw [mmc_resource_is_the_parse]; simp

theorem mmip_resource_is_not_empty : mmipR.resource ≠ [] := by
  rw [mmip_resource_is_the_parse]; simp

/-! ## §3 THE PRICED PARSES

⚠ FUEL IS `F + <numeral>` throughout — a bare numeral cannot compose into a caller, and a fully
symbolic fuel does not reduce.  ⚠ `groundAfter`'s fuel MUST be the numeral: it recurses on fuel and
`F + 28` leaves the `Nat` match stuck. -/

/-- ### §3a `maMultTargetSwap` — a constant three-`CX` cell.  `cost_call_forRange_const_env` with
    the certificate at fuel `2` (the cell is a `seq` of primitives — no call to descend). -/
theorem mmts_cost (F mv mbv : Nat) (A D : GExpr) (env : List (String × Nat))
    (hA : A.eval env [] = mv) (hD : D.eval env [] = mbv) :
    Circ.cost? env [] (elabAt maG [] (F + 6) env
        (Circ.call "maMultTargetSwap" [A, D] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3 * mbv, rot := 0, meas := 0 } := by
  show (elabAt maG [] (F + 4 + 2) env
        (Circ.call "maMultTargetSwap" [A, D] MapExpr.idM)).costN? 0 env [] = _
  rw [cost_call_forRange_const_env (genv := maG) (aenv := []) env env (F+4) 4
        (name := "maMultTargetSwap") rfl [A, D] rfl rfl
        (by simp only [List.map_cons, List.map_nil, hA, hD]; rfl)
        (by omega) rfl
        ({ t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } : Cost) mbv
        (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, FormalRV.Symbolic.NExpr.subst])
        (fun k => rfl)]
  simp [Nat.mul_comm]

/-- ### §3b ★★★★★★ `maModMultConst` — THE ROW THE RAIL HOLE BLOCKED.

    The cell is `maCtrlModAddConst(bits, N, (a·2^k) % N, …) @ id()` — a CALL — and `hcell` is the
    callee's own `maCtrlModAddConst_cost`, cited verbatim at the loop's extended environment.
    Nothing is unrolled and no cost induction is written. -/
theorem mmc_cost (F m Nv av mbv : Nat) (A B C D : GExpr) (env : List (String × Nat))
    (hA : A.eval env [] = m + 1) (hB : B.eval env [] = Nv) (hC : C.eval env [] = av)
    (hD : D.eval env [] = mbv) :
    Circ.cost? env [] (elabAt maG [] (F + 30) env
        (Circ.call "maModMultConst" [A, B, C, D] MapExpr.idM))
      = some { t := mbv * (70 * (m + 2) + 14), toff := mbv * (10 * (m + 2) + 2),
               cliff := ∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv),
               rot := 0, meas := 0 } := by
  show (elabAt maG [] (F + 28 + 2) env
        (Circ.call "maModMultConst" [A, B, C, D] MapExpr.idM)).costN? 0 env [] = _
  rw [cost_call_forRange_sum_env (genv := maG) (aenv := []) env env (F+28) 28
        (name := "maModMultConst") rfl [A, B, C, D] rfl rfl
        (by simp only [List.map_cons, List.map_nil, hA, hB, hC, hD]; rfl)
        (by omega) rfl
        (fun k => { t := 70 * (m + 2) + 14, toff := 10 * (m + 2) + 2,
                    cliff := ctrlCliffN m Nv ((av * 2 ^ k) % Nv), rot := 0, meas := 0 })
        (fun k => by
          exact maCtrlModAddConst_cost F m Nv ((av * 2 ^ k) % Nv)
            (3 * (m + 1) + 5 + k) (3 * (m + 1) + 5 + mbv) _ _ _ _ _ (("k", 0 + k) :: env)
            rfl rfl (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, FormalRV.Symbolic.NExpr.subst]) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, FormalRV.Symbolic.NExpr.subst])
            (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, FormalRV.Symbolic.NExpr.subst]))]
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, FormalRV.Symbolic.NExpr.subst, Finset.sum_const, Finset.card_range]

/-- ### §3c `maModMultInPlace` — THREE STAGES, `cost_seq` twice.
    ⚠ Stage 3's multiplier is `(N − ainv) % N`, a DIFFERENT constant, so its fold is a second Σ. -/
theorem mmip_cost (F m Nv av ainvv mbv : Nat) (A B C E D : GExpr) (env : List (String × Nat))
    (hA : A.eval env [] = m + 1) (hB : B.eval env [] = Nv) (hC : C.eval env [] = av)
    (hE : E.eval env [] = ainvv) (hD : D.eval env [] = mbv) :
    Circ.cost? env [] (elabAt maG [] (F + 33) env
        (Circ.call "maModMultInPlace" [A, B, C, E, D] MapExpr.idM))
      = some { t := mbv * (70 * (m + 2) + 14) + 0 + mbv * (70 * (m + 2) + 14),
               toff := mbv * (10 * (m + 2) + 2) + 0 + mbv * (10 * (m + 2) + 2),
               cliff := (∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv))
                 + 3 * mbv
                 + ∑ k ∈ Finset.range mbv, ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ k) % Nv),
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 32) (env := env)
        (n := "maModMultInPlace") rfl [A, B, C, E, D] rfl]
  simp only [List.map_cons, List.map_nil, hA, hB, hC, hE, hD]
  rw [show (Circ.substE _ _ : Circ)
        = (Circ.call "maModMultConst"
              [GExpr.lit (m+1), GExpr.lit Nv, GExpr.lit av, GExpr.lit mbv] MapExpr.idM
            ⨾ (Circ.call "maMultTargetSwap"
              [GExpr.lit (m+1), GExpr.lit mbv] MapExpr.idM
            ⨾ Circ.call "maModMultConst"
              [GExpr.lit (m+1), GExpr.lit Nv,
               GExpr.mod (GExpr.sub (GExpr.lit Nv) (GExpr.lit ainvv)) (GExpr.lit Nv),
               GExpr.lit mbv] MapExpr.idM)) from rfl]
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hstep := cost_seq
    (mmts_cost (F + 24) (m+1) mbv (GExpr.lit (m+1)) (GExpr.lit mbv) env rfl rfl)
    (mmc_cost F m Nv ((Nv - ainvv) % Nv) mbv (GExpr.lit (m+1)) (GExpr.lit Nv)
      (GExpr.mod (GExpr.sub (GExpr.lit Nv) (GExpr.lit ainvv)) (GExpr.lit Nv))
      (GExpr.lit mbv) env rfl rfl rfl rfl)
  have htot := cost_seq
    (mmc_cost (F + 1) m Nv av mbv (GExpr.lit (m+1)) (GExpr.lit Nv) (GExpr.lit av)
      (GExpr.lit mbv) env rfl rfl rfl rfl) hstep
  rw [show Circ.cost? env [] _ = _ from htot]
  -- ⚠ `omega` cannot discharge the trailing `True ∧ True` (rot / meas); it is not a number goal.
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩

/-! ## §4 THE SPEC SIDE — ONE Σ BRIDGE, THREE FOLDS

★★★★ The multiplier is an ARBITRARY `SExpr` with its ℕ value as a hypothesis, so
`maModMultInPlace`'s `(N − ainv) % N` fold is this same lemma at a different argument. -/

theorem toN_natCast_mmf (n : Nat) : toN ((n : ℕ) : ℂ) = n := by simp [toN]

theorem lookupVar_withVar_ne (c : Ctx) (v w : String) (x : ℂ) (h : (v == w) = false) :
    (c.withVar v x).lookupVar w = c.lookupVar w := by
  simp [Ctx.withVar, Ctx.lookupVar, h]

/-- ★★★★★★ **THE FOLD, EVALUATED.**  ⚠ `hN0` is load-bearing twice over: `evalF_mod_nat` is FALSE
    at a zero divisor (`Nat.mod _ 0` is the dividend, `emod` returns `0`), and `(x % Nv) ≤ 2^(m+2)`
    is what feeds `ctrlCliff_app_eval`'s `hc2`. -/
theorem ctrlCliff_fold_eval (F : Nat) (c : Ctx) (CE : SExpr) (m Nv av mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hCE : ∀ j : Nat, SExpr.evalF maGD (F + 3) (c.withVar "k" ((j : ℕ) : ℂ)) CE
      = ((av : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2)) :
    SExpr.evalF maGD (F + 4) c (ctrlCliffFold CE)
      = ((((List.range mbv).map (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))).sum : ℕ) : ℂ) := by
  refine evalF_sum_nat maGD (F + 4) c "k" (SExpr.var "multBits") _ mbv
    (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))
    (by rw [evalF_var_any, hmb]; exact toN_natCast_mmf mbv) ?_
  intro j _
  have hb' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "bits" = (((m + 1) : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "bits" _ (by decide)]; exact hb
  have hN' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "N" = ((Nv : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "N" _ (by decide)]; exact hN
  have hk' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "k" = ((j : ℕ) : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hmod : (av * 2 ^ j) % Nv ≤ 2 ^ (m + 2) := le_trans (le_of_lt (Nat.mod_lt _ hN0)) hN2
  exact ctrlCliff_app_eval F (c.withVar "k" ((j : ℕ) : ℂ))
    (SExpr.add (SExpr.var "bits") (SExpr.lit 1)) (SExpr.var "N")
    (SExpr.mod (SExpr.mul CE (SExpr.pow (SExpr.lit 2) (SExpr.var "k"))) (SExpr.var "N"))
    (m + 2) Nv ((av * 2 ^ j) % Nv)
    (by rw [evalF_add_nat maGD (F+3) _ _ _ (m+1) 1 (by rw [evalF_var_any]; exact hb')
              (evalF_lit_any _ _ _ 1)])
    (by rw [evalF_var_any]; exact hN')
    (evalF_mod_nat maGD (F+3) _ _ _ (av * 2 ^ j) Nv hN0
      (evalF_mul_nat maGD (F+3) _ _ _ av (2 ^ j) (hCE j)
        (evalF_pow_two_var maGD (F+3) _ "k" j hk'))
      (by rw [evalF_var_any]; exact hN'))
    (by omega) hN2 hmod

/-! ## §5 THE THREE COLUMNS -/

theorem mmts_specCostOK (F : Nat) (c : Ctx) (mbv : Nat)
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ)) :
    specCostOK mmtsR maGD F c { t := 0, toff := 0, cliff := 3 * mbv, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [mmts_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3 * mbv)
      (evalF_mul_nat maGD F c _ _ 3 mbv (evalF_lit_any _ _ _ 3)
        (by rw [evalF_var_any]; exact hmb))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ops
  · trivial   -- qubits

/-- ★★★★★★ **THE ROW.**  ⚠ `1 ≤ bits` enters as `bits = m + 1`; `0 < N` and `N ≤ 2^bits` are the
    block's own `requires`, and `N ≤ 2^(m+2)` follows from `N ≤ 2^(m+1)`. -/
theorem mmc_specCostOK (F : Nat) (c : Ctx) (m Nv av mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2)) :
    specCostOK mmcR maGD (F + 4) c
      { t := mbv * (70 * (m + 2) + 14), toff := mbv * (10 * (m + 2) + 2),
        cliff := ∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [mmc_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := mbv * (10 * (m + 2) + 2)) ?_
    exact evalF_mul_nat maGD (F+4) c _ _ mbv (10 * (m + 2) + 2)
      (by rw [evalF_var_any]; exact hmb)
      (evalF_add_nat maGD (F+4) c _ _ (10 * (m + 2)) 2
        (evalF_mul_nat maGD (F+4) c _ _ 10 (m + 2) (evalF_lit_any _ _ _ 10)
          (evalF_add_nat maGD (F+4) c _ _ (m + 1) 1 (by rw [evalF_var_any]; exact hb)
            (evalF_lit_any _ _ _ 1)))
        (evalF_lit_any _ _ _ 2))
  · refine toI_of_natCast_eq (m := mbv * (70 * (m + 2) + 14)) ?_
    exact evalF_mul_nat maGD (F+4) c _ _ mbv (70 * (m + 2) + 14)
      (by rw [evalF_var_any]; exact hmb)
      (evalF_add_nat maGD (F+4) c _ _ (70 * (m + 2)) 14
        (evalF_mul_nat maGD (F+4) c _ _ 70 (m + 2) (evalF_lit_any _ _ _ 70)
          (evalF_add_nat maGD (F+4) c _ _ (m + 1) 1 (by rw [evalF_var_any]; exact hb)
            (evalF_lit_any _ _ _ 1)))
        (evalF_lit_any _ _ _ 14))
  · refine toI_of_natCast_eq (m := ∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv)) ?_
    rw [finset_sum_eq_list_sum]
    exact ctrlCliff_fold_eval F c (SExpr.var "a") m Nv av mbv hb hN hmb
      (fun j => by rw [evalF_var_any, lookupVar_withVar_ne c "k" "a" _ (by decide)]; exact ha)
      hN0 hN2
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ops

/-- ★★★★★★ **THE THREE-STAGE ROW.**  ⚠ `ainv < N` is the block's own `requires` and it is what
    makes `(N − ainv) % N` a ℕ subtraction; `evalF_sub_nat` is FALSE without it. -/
theorem mmip_specCostOK (F : Nat) (c : Ctx) (m Nv av ainvv mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hai : c.lookupVar "ainv" = ((ainvv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hle : ainvv ≤ Nv) (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2)) :
    specCostOK mmipR maGD (F + 4) c
      { t := mbv * (70 * (m + 2) + 14) + 0 + mbv * (70 * (m + 2) + 14),
        toff := mbv * (10 * (m + 2) + 2) + 0 + mbv * (10 * (m + 2) + 2),
        cliff := (∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv))
          + 3 * mbv
          + ∑ k ∈ Finset.range mbv, ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ k) % Nv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [mmip_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hbits : SExpr.evalF maGD (F+4) c (SExpr.add (SExpr.var "bits") (SExpr.lit 1))
      = (((m + 2) : ℕ) : ℂ) :=
    evalF_add_nat maGD (F+4) c _ _ (m + 1) 1 (by rw [evalF_var_any]; exact hb)
      (evalF_lit_any _ _ _ 1)
  have h2mb : SExpr.evalF maGD (F+4) c (SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))
      = (((2 * mbv) : ℕ) : ℂ) :=
    evalF_mul_nat maGD (F+4) c _ _ 2 mbv (evalF_lit_any _ _ _ 2)
      (by rw [evalF_var_any]; exact hmb)
  have hfoldA : SExpr.evalF maGD (F + 4) c (ctrlCliffFold (SExpr.var "a"))
      = ((((List.range mbv).map
            (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))).sum : ℕ) : ℂ) :=
    ctrlCliff_fold_eval F c (SExpr.var "a") m Nv av mbv hb hN hmb
      (fun j => by rw [evalF_var_any, lookupVar_withVar_ne c "k" "a" _ (by decide)]; exact ha)
      hN0 hN2
  have hfoldB : SExpr.evalF maGD (F + 4) c (ctrlCliffFold coMul)
      = ((((List.range mbv).map
            (fun j => ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ j) % Nv))).sum : ℕ) : ℂ) := by
    refine ctrlCliff_fold_eval F c coMul m Nv ((Nv - ainvv) % Nv) mbv hb hN hmb ?_ hN0 hN2
    intro j
    have hN' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "N" = ((Nv : ℕ) : ℂ) := by
      rw [lookupVar_withVar_ne c "k" "N" _ (by decide)]; exact hN
    have hai' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "ainv" = ((ainvv : ℕ) : ℂ) := by
      rw [lookupVar_withVar_ne c "k" "ainv" _ (by decide)]; exact hai
    exact evalF_mod_nat maGD (F+3) _ _ _ (Nv - ainvv) Nv hN0
      (evalF_sub_nat maGD (F+3) _ _ _ Nv ainvv hle (by rw [evalF_var_any]; exact hN')
        (by rw [evalF_var_any]; exact hai'))
      (by rw [evalF_var_any]; exact hN')
  have h3mb : SExpr.evalF maGD (F+4) c (SExpr.mul (SExpr.lit 3) (SExpr.var "multBits"))
      = (((3 * mbv) : ℕ) : ℂ) :=
    evalF_mul_nat maGD (F+4) c _ _ 3 mbv (evalF_lit_any _ _ _ 3)
      (by rw [evalF_var_any]; exact hmb)
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq
      (m := mbv * (10 * (m + 2) + 2) + 0 + mbv * (10 * (m + 2) + 2)) ?_
    have := evalF_mul_nat maGD (F+4) c _ _ (2 * mbv) (10 * (m + 2) + 2) h2mb
      (evalF_add_nat maGD (F+4) c _ _ (10 * (m + 2)) 2
        (evalF_mul_nat maGD (F+4) c _ _ 10 (m + 2) (evalF_lit_any _ _ _ 10) hbits)
        (evalF_lit_any _ _ _ 2))
    rw [this]; norm_cast; ring
  · refine toI_of_natCast_eq
      (m := mbv * (70 * (m + 2) + 14) + 0 + mbv * (70 * (m + 2) + 14)) ?_
    have := evalF_mul_nat maGD (F+4) c _ _ (2 * mbv) (70 * (m + 2) + 14) h2mb
      (evalF_add_nat maGD (F+4) c _ _ (70 * (m + 2)) 14
        (evalF_mul_nat maGD (F+4) c _ _ 70 (m + 2) (evalF_lit_any _ _ _ 70) hbits)
        (evalF_lit_any _ _ _ 14))
    rw [this]; norm_cast; ring
  · refine toI_of_natCast_eq
      (m := (∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv)) + 3 * mbv
        + ∑ k ∈ Finset.range mbv, ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ k) % Nv)) ?_
    rw [finset_sum_eq_list_sum, finset_sum_eq_list_sum]
    exact evalF_add_nat maGD (F+4) c _ _ _ _
      (evalF_add_nat maGD (F+4) c _ _ _ _ hfoldA h3mb) hfoldB
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ops

/-! ## §6 THE NEGATIVE CONTROLS — at an ARBITRARY `Cost`

⚠⚠ Everything above shows the block is SATISFIED.  Only these show it can REJECT. -/

theorem mmc_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv av mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2))
    (k : Cost) (hk : k.cliff ≠ ∑ j ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ j) % Nv)) :
    ¬ specCostOK mmcR maGD (F + 4) c k := by
  intro h
  have hmem : (ResKey.clifford, ctrlCliffFold (SExpr.var "a")) ∈ mmcR.resource := by
    rw [mmc_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD (F+4) c (ctrlCliffFold (SExpr.var "a"))) := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := ∑ j ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ j) % Nv))
        (by rw [finset_sum_eq_list_sum]
            exact ctrlCliff_fold_eval F c (SExpr.var "a") m Nv av mbv hb hN hmb
              (fun j => by
                rw [evalF_var_any, lookupVar_withVar_ne c "k" "a" _ (by decide)]; exact ha)
              hN0 hN2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠⚠ **THE REGRESSION GUARD — AND IT RE-REFUSES A MEASURED NUMBER.**  The block declared the
    closed form `multBits * ((40*(bits+1)) + 3)` before it was corrected to a Σ.  At
    `bits = 2, N = 3, a = 2, multBits = 2` the circuit costs `216` cliffords and the old form gave
    `246`; the corrected block REFUSES `246`.

    ★ Stated at an INHABITED context so it is not vacuous — `Ctx.ofVars` binds all four names. -/
theorem mmc_refutes_the_old_two_four_six (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((2 : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((3 : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((2 : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK mmcR maGD (F + 4) c { cliff := 246 } :=
  mmc_refutes_a_wrong_clifford F c 1 3 2 2 hb hN ha hmb (by decide) (by decide)
    { cliff := 246 } (by decide)

/-- ★★ **AND THE CORRECTED NUMBER IS `216`, NOT A MULTIPLE.**  The two trips cost `107` and `109`
    — measured — so no `multBits · c` form can express the total.  That is the whole reason the
    block is a Σ, and stating it here stops anyone re-deriving a closed form from the row. -/
theorem mmc_the_two_trips_differ :
    ctrlCliffN 1 3 ((2 * 2 ^ 0) % 3) = 107 ∧ ctrlCliffN 1 3 ((2 * 2 ^ 1) % 3) = 109 ∧
    (∑ j ∈ Finset.range 2, ctrlCliffN 1 3 ((2 * 2 ^ j) % 3)) = 216 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [finset_sum_eq_list_sum]; decide

theorem mmip_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv av ainvv mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hai : c.lookupVar "ainv" = ((ainvv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hle : ainvv ≤ Nv) (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2))
    (k : Cost)
    (hk : k.cliff ≠ (∑ j ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ j) % Nv)) + 3 * mbv
      + ∑ j ∈ Finset.range mbv, ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ j) % Nv)) :
    ¬ specCostOK mmipR maGD (F + 4) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.add
      (SExpr.add (ctrlCliffFold (SExpr.var "a"))
        (SExpr.mul (SExpr.lit 3) (SExpr.var "multBits")))
      (ctrlCliffFold coMul)) ∈ mmipR.resource := by
    rw [mmip_resource_is_the_parse]; simp
  have hcol := mmip_specCostOK F c m Nv av ainvv mbv hb hN ha hai hmb hle hN0 hN2 _ _ hmem
  have h2 := h _ _ hmem
  rw [← hcol] at h2
  exact hk (by exact_mod_cast h2)

theorem mmts_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (mbv : Nat)
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 3 * mbv) :
    ¬ specCostOK mmtsR maGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "multBits"))
      ∈ mmtsR.resource := by rw [mmts_resource_is_the_parse]; simp
  have hcol := mmts_specCostOK F c mbv hmb _ _ hmem
  have h2 := h _ _ hmem
  rw [← hcol] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `multBits = 4`: the swap costs `12`, and `11` is refused. -/
theorem mmts_refutes_eleven_at_four (F : Nat) (c : Ctx)
    (hmb : c.lookupVar "multBits" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK mmtsR maGD F c { cliff := 11 } :=
  mmts_refutes_a_wrong_clifford F c 4 hmb { cliff := 11 } (by decide)

/-! ## §7 THE AXIOM GATE -/

#print axioms finset_sum_eq_list_sum
#print axioms mmts_cost
#print axioms mmc_cost
#print axioms mmip_cost
#print axioms ctrlCliff_fold_eval
#print axioms mmts_specCostOK
#print axioms mmc_specCostOK
#print axioms mmip_specCostOK
#print axioms mmc_refutes_a_wrong_clifford
#print axioms mmc_refutes_the_old_two_four_six
#print axioms mmc_the_two_trips_differ
#print axioms mmip_refutes_a_wrong_clifford
#print axioms mmts_refutes_a_wrong_clifford

end FormalRV.QParamSpec.CorpusArithResourceModMultFold
