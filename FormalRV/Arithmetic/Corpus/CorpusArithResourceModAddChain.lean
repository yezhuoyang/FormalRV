/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceModAddChain — ★★★★★★
  **THE NINE `gidney_modadd.prog` ROWS THAT WERE DEFERRED ON `gidAdder`, AND THE TWO ALIASES
  THAT WERE REFUTED.**

  ★★ **THE DEFERRAL WAS ALREADY BEATABLE WHEN IT WAS WRITTEN.**  `CorpusArithResourceModAdd` §7
  refuses nine rows with ONE named blocker — *"`gidPropRevPatched` is a DESCENDING loop and THE
  TREE HAS NO COST RULE FOR THAT SHAPE"* — and asks for exactly one thing to unblock them:

  > the unblocking work is ONE rail lemma … or a shape bridge
  > `unrollDown g n = unrollAsc (fun k => g (n-1-k)) n`

  That bridge is `FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev` (`ExE_Loops.lean:163`), stated
  in those characters, and it already existed.  `CorpusArithResourceB` §7–§9 used it to close
  `gidPropRevPatched`, `gidForwardFullRevPatched` and `gidAdder` PARAMETRICALLY.  So §7's blocker
  was gone before §7 was read; this file is the nine rows falling out, as §7 predicted they would
  (*"the nine rows are `cost_seq` compositions over §5/§6 and the seven §5c leaves"*).

  ⚠⚠ **AND THE `HANDOFF_RESOURCE.md` §3 ENTRY FOR THE TWO ALIASES IS WRONG IN THE OTHER
  DIRECTION.**  It calls `cmaGidneyBackend` / `mrGidneyBackend` a *"two-number fix"* — `toffoli`
  and `t`.  It is a FOUR-key fix.  `CorpusArithResourceSmall` §4a, the file the handoff points at,
  proves the deeper half itself: at `bits = 6` the declared `clifford` had to equal BOTH `293`
  (`N=63, cst=31`) and `275` (`N=32, cst=1`), so no expression in `bits` alone can be right.  The
  repair is the one the aliases' own margin already mandates — *carry the callee's contract
  VERBATIM* — i.e. `ctrlCliff(bits+1, N, cst)`, which is popcount-sensitive and reproduces all six
  measured points.  §9 proves the corrected column and KEEPS §4a's refutation of the old numbers.

  ★ **NO NEW LOOP INDUCTION, AND NO SECOND COPY OF ONE.**  Everything here is `cost_seq` over
  rules that already exist:
    * `CorpusArithResourceB.gadder_cost`        — the whole adder, at all `n ≥ 2`;
    * `CorpusArithResourceModAdd.maPrepConst_cost` / `maPrepMasked_cost` — the two bitmask loops;
    * `CorpusArithResourceModAdd.popc_app_eval`  — the `popc` define, evaluated.

  ★★★ **§0 IS THE CONSOLIDATION THAT MADE IT FINITE.**  `gadder_cost` is stated over `gidney.prog`'s
  `prog_env`; every row here lives in `gidney_modadd.prog`'s.  Those are DIFFERENT `GadgetEnv`
  terms, and re-proving the adder over the second one would have been a ~400-line second copy of a
  rail that was just consolidated to one.  It is not needed: `use` splices the callee file
  textually (`Core/SourceLoad.expandUses`), so the gidney gadgets sit FIRST in both lists, every
  `GadgetEnv.find` agrees, and `elabAt` on the `gidAdder` subtree is DEFEQ across the two envs —
  at a symbolic width AND a symbolic fuel.  `gadder_cost_maG` is therefore `gadder_cost` itself,
  applied.  §9 does the same thing again for the two alias files' envs.

  ⚠ **WHY THE ROWS ARE WRITTEN AT `bits = m+2` / `bits = m+1`.**  That IS each row's own
  `requires` (`2 ≤ bits` for the three adders, `1 ≤ bits` for the modular ones), and it is FORCED,
  not chosen: `gidAdder` reaches `gidForwardProp(n-1)` through a TRUNCATED subtraction, so at a
  symbolic `bits` there is no closed elaboration to price.  It also dissolves `SExpr.sub` — the
  declared `addCliff(n,c) = (8n - 6) + 2*popc(n,c)` is TRUE subtraction over ℂ while `Cost.cliff`
  is ℕ, and at `n = m+2` the ℕ side is already `8m+10`.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `ops` dispatches to
  `True`; the `trivial`s below are one per line so that stays visible.  Every row here also
  declares `ops` as an `addOps` / `ctrlOps` sum and NONE of it is proved.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `gidney_modadd.prog`, `ctrlmodadd.prog` or `modaddreg.prog`, touch THIS file or the `rfl` parse
  pins silently keep the OLD parse.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceB
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAdd
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithResourceModAddChain

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq)
open FormalRV.QParamSpec.CorpusArithResourceModAdd
  (maG maGD popc_app_eval maPrepConst_cost maPrepMasked_cost)
open FormalRV.QParamSpec.CorpusArithResourceB (gadder_cost)

set_option maxHeartbeats 4000000

/-! ## §0 THE TRANSPORT -/

theorem gadder_cost_maG (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F+17) env
        (Circ.call "gidAdder" [GExpr.lit (m+2)] MapExpr.idM))
      = some { t := 14*(m+2), toff := 2*(m+2), cliff := 8*m+10, rot := 0, meas := 0 } :=
  gadder_cost m F env

/-! ## §0a the `a * v` shape at an ARBITRARY variable name -/

theorem evalF_linv (de : DefEnv) (F : Nat) (c : Ctx) (v : String) (a N r : Nat)
    (hn : c.lookupVar v = ((N : ℕ) : ℂ)) (h : a * N = r) :
    SExpr.evalF de F c (SExpr.mul (SExpr.lit a) (SExpr.var v)) = ((r : ℕ) : ℂ) := by
  rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]
  exact_mod_cast h

/-! ## §0b THE `addCliff` BRIDGE -/

open FormalRV.QParamSpec.CorpusArithResourceB (evalF_lin_sub)
open FormalRV.QParamSpec.BasisRail (valN_sub valN_pow)

/-- ★★★★★ **`addCliff(A, B)` IS `(8n - 6) + 2·popcN`.**  The `.prog`'s own define, evaluated.
    ⚠ Fuel `F + 3`: one `.app` for `addCliff`, and `popc_app_eval`'s two underneath it.
    ⚠ `h6 : 6 ≤ 8 * nv` is what dissolves `SExpr.sub` (TRUE subtraction over ℂ) into ℕ monus;
    every call site discharges it from the row's own `requires 2 ≤ bits`. -/
theorem addCliff_app_eval (F : Nat) (c : Ctx) (A B : SExpr) (nv cv : Nat)
    (hA : SExpr.evalF maGD (F + 2) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF maGD (F + 2) c B = ((cv : ℕ) : ℂ))
    (h6 : 6 ≤ 8 * nv) :
    SExpr.evalF maGD (F + 3) c (SExpr.app "addCliff" [A, B])
      = (((8 * nv - 6) + 2 * popcN cv nv : ℕ) : ℂ) := by
  rw [evalF_app_any maGD (F + 2) c "addCliff" "addCliff" [A, B] _ rfl]
  have hn' : (Ctx.lookupVar
      { c with vars := (["n", "c"].zip ([A, B].map (fun a => SExpr.evalF maGD (F + 2) c a)))
                        ++ c.vars } "n") = ((nv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hA]
  have hc' : (Ctx.lookupVar
      { c with vars := (["n", "c"].zip ([A, B].map (fun a => SExpr.evalF maGD (F + 2) c a)))
                        ++ c.vars } "c") = ((cv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hB]
  rw [evalF_add_any, evalF_lin_sub maGD (F + 2) _ 8 6 nv (8 * nv - 6) hn' (by omega),
      evalF_mul_any, evalF_lit_any,
      popc_app_eval F _ (SExpr.var "n") (SExpr.var "c") nv cv
        (by rw [evalF_var_any]; exact hn') (by rw [evalF_var_any]; exact hc')]
  push_cast
  ring

/-- the `2^v - w` argument shape, which `ctrlCliff` passes to `addCliff` twice. -/
theorem evalF_pow_two_sub (F : Nat) (c : Ctx) (v w : String) (nv xv : Nat)
    (hv : c.lookupVar v = ((nv : ℕ) : ℂ)) (hw : c.lookupVar w = ((xv : ℕ) : ℂ))
    (h : xv ≤ 2 ^ nv) :
    SExpr.evalF maGD F c (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var v)) (SExpr.var w))
      = (((2 ^ nv - xv : ℕ)) : ℂ) :=
  valN_sub maGD F c _ _ (2 ^ nv) xv
    (valN_pow maGD F c _ _ 2 nv (evalF_lit_any _ _ _ 2) (by rw [evalF_var_any]; exact hv))
    (by rw [evalF_var_any]; exact hw) h

/-- ★★★★★★ **`ctrlCliff(A, BN, BC)` — FIVE `addCliff`s AND THE FLAG `CX`.**
    This is the cell the two REFUTED aliases now declare, and the reason no closed form in `bits`
    could ever have worked: the four popcounts move with `N` and `cst`, not with `n`. -/
theorem ctrlCliff_app_eval (F : Nat) (c : Ctx) (A BN BC : SExpr) (nv Nv cv : Nat)
    (hA : SExpr.evalF maGD (F + 3) c A = ((nv : ℕ) : ℂ))
    (hN : SExpr.evalF maGD (F + 3) c BN = ((Nv : ℕ) : ℂ))
    (hC : SExpr.evalF maGD (F + 3) c BC = ((cv : ℕ) : ℂ))
    (h6 : 6 ≤ 8 * nv) (hN2 : Nv ≤ 2 ^ nv) (hc2 : cv ≤ 2 ^ nv) :
    SExpr.evalF maGD (F + 4) c (SExpr.app "ctrlCliff" [A, BN, BC])
      = ((5 * (8 * nv - 6) + 1
          + 2 * (2 * popcN cv nv + popcN (2 ^ nv - Nv) nv + popcN Nv nv
                 + popcN (2 ^ nv - cv) nv) : ℕ) : ℂ) := by
  rw [evalF_app_any maGD (F + 3) c "ctrlCliff" "ctrlCliff" [A, BN, BC] _ rfl]
  have hn' : (Ctx.lookupVar
      { c with vars := (["n", "N", "c"].zip
                          ([A, BN, BC].map (fun a => SExpr.evalF maGD (F + 3) c a)))
                        ++ c.vars } "n") = ((nv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hA]
  have hN' : (Ctx.lookupVar
      { c with vars := (["n", "N", "c"].zip
                          ([A, BN, BC].map (fun a => SExpr.evalF maGD (F + 3) c a)))
                        ++ c.vars } "N") = ((Nv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hN]
  have hc' : (Ctx.lookupVar
      { c with vars := (["n", "N", "c"].zip
                          ([A, BN, BC].map (fun a => SExpr.evalF maGD (F + 3) c a)))
                        ++ c.vars } "c") = ((cv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hC]
  simp only [evalF_add_any]
  rw [addCliff_app_eval F _ (SExpr.var "n") (SExpr.var "c") nv cv
        (by rw [evalF_var_any]; exact hn') (by rw [evalF_var_any]; exact hc') h6,
      addCliff_app_eval F _ (SExpr.var "n")
        (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.var "N")) nv (2 ^ nv - Nv)
        (by rw [evalF_var_any]; exact hn')
        (evalF_pow_two_sub (F + 2) _ "n" "N" nv Nv hn' hN' hN2) h6,
      addCliff_app_eval F _ (SExpr.var "n") (SExpr.var "N") nv Nv
        (by rw [evalF_var_any]; exact hn') (by rw [evalF_var_any]; exact hN') h6,
      addCliff_app_eval F _ (SExpr.var "n")
        (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.var "c")) nv (2 ^ nv - cv)
        (by rw [evalF_var_any]; exact hn')
        (evalF_pow_two_sub (F + 2) _ "n" "c" nv cv hn' hc' hc2) h6,
      evalF_lit_any]
  push_cast
  ring

/-! ## §1 `maAddConst` — the first row over `gadder_cost` -/

theorem maAddConst_cost (F m cst : Nat) (a b : GExpr) (env : List (String × Nat))
    (ha : a.eval env [] = m + 2) (hb : b.eval env [] = cst) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 20) env
        (Circ.call "maAddConst" [a, b] MapExpr.idM))
      = some { t := 14*(m+2), toff := 2*(m+2),
               cliff := (8*m+10) + 2 * popcN cst (m+2), rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 19) (env := env)
        (n := "maAddConst") rfl [a, b] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb]
  show (Circ.seq
          (FormalRV.QParam.elabAt maG [] (F+18) env
            (Circ.call "maPrepConst" [GExpr.lit (m+2), GExpr.lit cst] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt maG [] (F+17) env
              (Circ.call "gidAdder" [GExpr.lit (m+2)] MapExpr.idM))
            (FormalRV.QParam.elabAt maG [] (F+17) env
              (Circ.call "maPrepConst" [GExpr.lit (m+2), GExpr.lit cst]
                MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (maPrepConst_cost (F+2) (m+2) cst env)
    (cost_seq (gadder_cost_maG m F env) (maPrepConst_cost (F+1) (m+2) cst env))) ?_
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq, and_true]
  omega

/-! ## §2 `maCondAdd` — the same shape through the FLAG -/

theorem maCondAdd_cost (F m Nv flv : Nat) (a b d : GExpr) (env : List (String × Nat))
    (ha : a.eval env [] = m + 2) (hb : b.eval env [] = Nv) (hd : d.eval env [] = flv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 20) env
        (Circ.call "maCondAdd" [a, b, d] MapExpr.idM))
      = some { t := 14*(m+2), toff := 2*(m+2),
               cliff := (8*m+10) + 2 * popcN Nv (m+2), rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 19) (env := env)
        (n := "maCondAdd") rfl [a, b, d] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb, hd]
  show (Circ.seq
          (FormalRV.QParam.elabAt maG [] (F+18) env
            (Circ.call "maPrepMasked" [GExpr.lit (m+2), GExpr.lit Nv, GExpr.lit flv] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt maG [] (F+17) env
              (Circ.call "gidAdder" [GExpr.lit (m+2)] MapExpr.idM))
            (FormalRV.QParam.elabAt maG [] (F+17) env
              (Circ.call "maPrepMasked" [GExpr.lit (m+2), GExpr.lit Nv, GExpr.lit flv]
                MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (maPrepMasked_cost (F+2) (m+2) Nv flv env)
    (cost_seq (gadder_cost_maG m F env) (maPrepMasked_cost (F+1) (m+2) Nv flv env))) ?_
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq, and_true]
  omega

/-! ## §3 `maSubConst` — `maAddConst` at the two's-complement constant -/

theorem maCopyFlag_cost_any (F : Nat) (a b : GExpr) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 2) env
        (Circ.call "maCopyFlag" [a, b] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl

theorem maSubConst_cost (F m Nv : Nat) (a b : GExpr) (env : List (String × Nat))
    (ha : a.eval env [] = m + 2) (hb : b.eval env [] = Nv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 21) env
        (Circ.call "maSubConst" [a, b] MapExpr.idM))
      = some { t := 14*(m+2), toff := 2*(m+2),
               cliff := (8*m+10) + 2 * popcN (2^(m+2) - Nv) (m+2), rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 20) (env := env)
        (n := "maSubConst") rfl [a, b] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb]
  exact maAddConst_cost F m (2^(m+2) - Nv)
    (GExpr.lit (m+2))
    (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit (m+2))) (GExpr.lit Nv)) env rfl rfl

/-! ## §4 `maModAddDirty` — four components, THREE adders -/

theorem maModAddDirty_cost (F m Nv cstv flv : Nat) (a b cc d : GExpr)
    (env : List (String × Nat))
    (ha : a.eval env [] = m + 1) (hb : b.eval env [] = Nv)
    (hc : cc.eval env [] = cstv) (hd : d.eval env [] = flv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 24) env
        (Circ.call "maModAddDirty" [a, b, cc, d] MapExpr.idM))
      = some { t := 42*(m+2), toff := 6*(m+2),
               cliff := 3*(8*m+10) + 1
                 + 2 * (popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)),
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 23) (env := env)
        (n := "maModAddDirty") rfl [a, b, cc, d] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd]
  show (Circ.seq
          (FormalRV.QParam.elabAt maG [] (F+22) env
            (Circ.call "maAddConst"
              [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit cstv] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt maG [] (F+21) env
              (Circ.call "maSubConst"
                [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit Nv] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt maG [] (F+20) env
                (Circ.call "maCopyFlag"
                  [GExpr.lit (m+1), GExpr.lit flv] MapExpr.idM))
              (FormalRV.QParam.elabAt maG [] (F+20) env
                (Circ.call "maCondAdd"
                  [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit Nv, GExpr.lit flv]
                  MapExpr.idM))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (maAddConst_cost (F+2) m cstv ((GExpr.lit (m+1)).add (GExpr.lit 1))
      (GExpr.lit cstv) env rfl rfl)
    (cost_seq
      (maSubConst_cost F m Nv ((GExpr.lit (m+1)).add (GExpr.lit 1))
        (GExpr.lit Nv) env rfl rfl)
      (cost_seq (maCopyFlag_cost_any (F+18) (GExpr.lit (m+1)) (GExpr.lit flv) env)
        (maCondAdd_cost F m Nv flv ((GExpr.lit (m+1)).add (GExpr.lit 1))
          (GExpr.lit Nv) (GExpr.lit flv) env rfl rfl rfl)))) ?_
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq, and_true]
  omega

/-! ## §5 `maFlagUncompute` — the mirror of the flag, TWO adders -/

theorem maFlagUncompute_cost (F m cstv flv : Nat) (a b d : GExpr)
    (env : List (String × Nat))
    (ha : a.eval env [] = m + 1) (hb : b.eval env [] = cstv) (hd : d.eval env [] = flv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 24) env
        (Circ.call "maFlagUncompute" [a, b, d] MapExpr.idM))
      = some { t := 28*(m+2), toff := 4*(m+2),
               cliff := 2*(8*m+10) + 2
                 + 2 * (popcN (2^(m+2) - cstv) (m+2) + popcN cstv (m+2)),
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 23) (env := env)
        (n := "maFlagUncompute") rfl [a, b, d] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb, hd]
  show (Circ.seq
          (FormalRV.QParam.elabAt maG [] (F+22) env
            (Circ.call "maSubConst"
              [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit cstv] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt maG [] (F+21) env
              (Circ.CX (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 1))
                (GExpr.lit flv)))
            (Circ.seq
              (FormalRV.QParam.elabAt maG [] (F+20) env (Circ.X (GExpr.lit flv)))
              (FormalRV.QParam.elabAt maG [] (F+20) env
                (Circ.call "maAddConst"
                  [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit cstv]
                  MapExpr.idM))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (maSubConst_cost (F+1) m cstv ((GExpr.lit (m+1)).add (GExpr.lit 1))
      (GExpr.lit cstv) env rfl rfl)
    (cost_seq (rfl : (FormalRV.QParam.elabAt maG [] (F+21) env
        (Circ.CX (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 1))
          (GExpr.lit flv))).costN? 0 env []
          = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 })
      (cost_seq (rfl : (FormalRV.QParam.elabAt maG [] (F+20) env
          (Circ.X (GExpr.lit flv))).costN? 0 env []
            = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 })
        (maAddConst_cost F m cstv ((GExpr.lit (m+1)).add (GExpr.lit 1))
          (GExpr.lit cstv) env rfl rfl)))) ?_
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq, and_true]
  omega

/-! ## §6 `maModAddConst` — dirty flag, then its uncompute -/

theorem maModAddConst_cost (F m Nv cstv : Nat) (a b cc : GExpr) (env : List (String × Nat))
    (ha : a.eval env [] = m + 1) (hb : b.eval env [] = Nv) (hc : cc.eval env [] = cstv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 26) env
        (Circ.call "maModAddConst" [a, b, cc] MapExpr.idM))
      = some { t := 70*(m+2), toff := 10*(m+2),
               cliff := 5*(8*m+10) + 3
                 + 2 * (2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
                        + popcN (2^(m+2) - cstv) (m+2)),
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 25) (env := env)
        (n := "maModAddConst") rfl [a, b, cc] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb, hc]
  show (Circ.seq
          (FormalRV.QParam.elabAt maG [] (F+24) env
            (Circ.call "maModAddDirty"
              [GExpr.lit (m+1), GExpr.lit Nv, GExpr.lit cstv,
               ((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 5)] MapExpr.idM))
          (FormalRV.QParam.elabAt maG [] (F+24) env
            (Circ.call "maFlagUncompute"
              [GExpr.lit (m+1), GExpr.lit cstv,
               ((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 5)]
              MapExpr.idM))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (maModAddDirty_cost F m Nv cstv (3*(m+1)+5)
      (GExpr.lit (m+1)) (GExpr.lit Nv) (GExpr.lit cstv)
      (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 5)) env rfl rfl rfl rfl)
    (maFlagUncompute_cost F m cstv (3*(m+1)+5)
      (GExpr.lit (m+1)) (GExpr.lit cstv)
      (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 5)) env rfl rfl rfl)) ?_
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq, and_true]
  omega

/-! ## §7 `maCtrlModAddConst` — FIVE `maCondAdd`s and the two `CCX`s -/

theorem maCtrlModAddConst_cost (F m Nv cstv ctlv flv : Nat) (a b cc d e : GExpr)
    (env : List (String × Nat))
    (ha : a.eval env [] = m + 1) (hb : b.eval env [] = Nv) (hc : cc.eval env [] = cstv)
    (hd : d.eval env [] = ctlv) (he : e.eval env [] = flv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 28) env
        (Circ.call "maCtrlModAddConst" [a, b, cc, d, e] MapExpr.idM))
      = some { t := 70*(m+2) + 14, toff := 10*(m+2) + 2,
               cliff := 5*(8*m+10) + 1
                 + 2 * (2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
                        + popcN (2^(m+2) - cstv) (m+2)),
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := maG) (aenv := []) (f := F + 27) (env := env)
        (n := "maCtrlModAddConst") rfl [a, b, cc, d, e] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, he]
  -- ⚠⚠ THESE THREE MUST BE `have`s, NOT INLINE `(rfl : …)` ASCRIPTIONS.  `Circ.CCX`'s cost is
  --   `blocksCost (ctrlBlocks 0 (0,1))`, which is DEFEQ to `{t := 7, toff := 1, cliff := 0}` but
  --   not syntactically it — so `refine` solves `cost_seq`'s implicit `x` from the GOAL, the
  --   ascription still typechecks, and the unreduced projection survives into an `omega` that
  --   cannot unfold it.  A `have` fixes the type before unification sees it.  ★ `Circ.CX` does
  --   NOT show the bug (its cost really is a literal `Cost`), which is exactly why it hid here.
  have hccx1 : (FormalRV.QParam.elabAt maG [] (F+24) env
      (Circ.CCX (GExpr.lit ctlv)
        (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 1))
        (GExpr.lit flv))).costN? 0 env []
      = some ({ t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } : Cost) := rfl
  have hccx2 : (FormalRV.QParam.elabAt maG [] (F+21) env
      (Circ.CCX (GExpr.lit ctlv)
        (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 1))
        (GExpr.lit flv))).costN? 0 env []
      = some ({ t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } : Cost) := rfl
  have hcx : (FormalRV.QParam.elabAt maG [] (F+20) env
      (Circ.CX (GExpr.lit ctlv) (GExpr.lit flv))).costN? 0 env []
      = some ({ t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } : Cost) := rfl
  show (Circ.seq
      (FormalRV.QParam.elabAt maG [] (F+26) env
        (Circ.call "maCondAdd"
          [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit cstv, GExpr.lit ctlv] MapExpr.idM))
      (Circ.seq
        (FormalRV.QParam.elabAt maG [] (F+25) env
          (Circ.call "maCondAdd"
            [(GExpr.lit (m+1)).add (GExpr.lit 1),
             (GExpr.pow (GExpr.lit 2) ((GExpr.lit (m+1)).add (GExpr.lit 1))).sub (GExpr.lit Nv),
             GExpr.lit ctlv] MapExpr.idM))
        (Circ.seq
          (FormalRV.QParam.elabAt maG [] (F+24) env
            (Circ.CCX (GExpr.lit ctlv)
              (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 1)) (GExpr.lit flv)))
          (Circ.seq
            (FormalRV.QParam.elabAt maG [] (F+23) env
              (Circ.call "maCondAdd"
                [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit Nv, GExpr.lit flv] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt maG [] (F+22) env
                (Circ.call "maCondAdd"
                  [(GExpr.lit (m+1)).add (GExpr.lit 1),
                   (GExpr.pow (GExpr.lit 2)
                     ((GExpr.lit (m+1)).add (GExpr.lit 1))).sub (GExpr.lit cstv),
                   GExpr.lit ctlv] MapExpr.idM))
              (Circ.seq
                (FormalRV.QParam.elabAt maG [] (F+21) env
                  (Circ.CCX (GExpr.lit ctlv)
                    (((GExpr.lit 3).mul (GExpr.lit (m+1))).add (GExpr.lit 1)) (GExpr.lit flv)))
                (Circ.seq
                  (FormalRV.QParam.elabAt maG [] (F+20) env
                    (Circ.CX (GExpr.lit ctlv) (GExpr.lit flv)))
                  (FormalRV.QParam.elabAt maG [] (F+20) env
                    (Circ.call "maCondAdd"
                      [(GExpr.lit (m+1)).add (GExpr.lit 1), GExpr.lit cstv, GExpr.lit ctlv]
                      MapExpr.idM))))))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (maCondAdd_cost (F+6) m cstv ctlv ((GExpr.lit (m+1)).add (GExpr.lit 1))
      (GExpr.lit cstv) (GExpr.lit ctlv) env rfl rfl rfl)
    (cost_seq
      (maCondAdd_cost (F+5) m (2^(m+2) - Nv) ctlv ((GExpr.lit (m+1)).add (GExpr.lit 1))
        ((GExpr.pow (GExpr.lit 2) ((GExpr.lit (m+1)).add (GExpr.lit 1))).sub (GExpr.lit Nv))
        (GExpr.lit ctlv) env rfl rfl rfl)
      (cost_seq hccx1
        (cost_seq
          (maCondAdd_cost (F+3) m Nv flv ((GExpr.lit (m+1)).add (GExpr.lit 1))
            (GExpr.lit Nv) (GExpr.lit flv) env rfl rfl rfl)
          (cost_seq
            (maCondAdd_cost (F+2) m (2^(m+2) - cstv) ctlv
              ((GExpr.lit (m+1)).add (GExpr.lit 1))
              ((GExpr.pow (GExpr.lit 2)
                ((GExpr.lit (m+1)).add (GExpr.lit 1))).sub (GExpr.lit cstv))
              (GExpr.lit ctlv) env rfl rfl rfl)
            (cost_seq hccx2
              (cost_seq hcx
                (maCondAdd_cost F m cstv ctlv ((GExpr.lit (m+1)).add (GExpr.lit 1))
                  (GExpr.lit cstv) (GExpr.lit ctlv) env rfl rfl rfl)))))))) ?_
  simp only [cost_add_eq, Option.some_inj, Cost.mk.injEq]
  exact ⟨by omega, by omega, by omega, trivial, trivial⟩


/-! ## §8 THE SPEC SIDE — the shapes the `resource` cells of these rows are written in -/

theorem evalF_var_add_one (F : Nat) (c : Ctx) (v : String) (nv : Nat)
    (hv : c.lookupVar v = ((nv : ℕ) : ℂ)) :
    SExpr.evalF maGD F c (SExpr.add (SExpr.var v) (SExpr.lit 1)) = (((nv + 1 : ℕ)) : ℂ) := by
  rw [evalF_add_any, evalF_var_any, evalF_lit_any, hv]; push_cast; ring

theorem evalF_mul_addone (F : Nat) (c : Ctx) (v : String) (a nv r : Nat)
    (hv : c.lookupVar v = ((nv : ℕ) : ℂ)) (h : a * (nv + 1) = r) :
    SExpr.evalF maGD F c (SExpr.mul (SExpr.lit a) (SExpr.add (SExpr.var v) (SExpr.lit 1)))
      = ((r : ℕ) : ℂ) := by
  rw [evalF_mul_any, evalF_lit_any, evalF_var_add_one F c v nv hv]; exact_mod_cast h

/-- the `2^(v+1) - w` argument the four modular rows pass to `addCliff`. -/
theorem evalF_pow_two_addone_sub (F : Nat) (c : Ctx) (v w : String) (nv xv : Nat)
    (hv : c.lookupVar v = ((nv : ℕ) : ℂ)) (hw : c.lookupVar w = ((xv : ℕ) : ℂ))
    (h : xv ≤ 2 ^ (nv + 1)) :
    SExpr.evalF maGD F c
        (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var v) (SExpr.lit 1)))
          (SExpr.var w))
      = (((2 ^ (nv + 1) - xv : ℕ)) : ℂ) :=
  valN_sub maGD F c _ _ (2 ^ (nv + 1)) xv
    (valN_pow maGD F c _ _ 2 (nv + 1) (evalF_lit_any _ _ _ 2) (evalF_var_add_one F c v nv hv))
    (by rw [evalF_var_any]; exact hw) h

/-- ★ `addCliff` AT THE `bits = m+2` SHAPE, with the `8n-6` monus already dissolved.  Stated once
    because `maAddConst`, `maCondAdd` and `maSubConst` differ only in the second argument. -/
theorem addCliff_at_bits (F : Nat) (c : Ctx) (B : SExpr) (m cv : Nat)
    (hb : c.lookupVar "bits" = (((m+2) : ℕ) : ℂ))
    (hB : SExpr.evalF maGD (F + 2) c B = ((cv : ℕ) : ℂ)) :
    SExpr.evalF maGD (F + 3) c (SExpr.app "addCliff" [SExpr.var "bits", B])
      = (((8*m+10) + 2 * popcN cv (m+2) : ℕ) : ℂ) := by
  have h : (8*(m+2) - 6) + 2 * popcN cv (m+2) = (8*m+10) + 2 * popcN cv (m+2) := by omega
  rw [← h]
  exact addCliff_app_eval F c (SExpr.var "bits") B (m+2) cv
    (by rw [evalF_var_any]; exact hb) hB (by omega)

/-- ★ the same at the `bits = m+1` shape the four MODULAR rows use, where the callee width is
    `bits + 1`. -/
theorem addCliff_at_bits_succ (F : Nat) (c : Ctx) (B : SExpr) (m cv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hB : SExpr.evalF maGD (F + 2) c B = ((cv : ℕ) : ℂ)) :
    SExpr.evalF maGD (F + 3) c
        (SExpr.app "addCliff" [SExpr.add (SExpr.var "bits") (SExpr.lit 1), B])
      = (((8*m+10) + 2 * popcN cv (m+2) : ℕ) : ℂ) := by
  have h : (8*(m+2) - 6) + 2 * popcN cv (m+2) = (8*m+10) + 2 * popcN cv (m+2) := by omega
  rw [← h]
  exact addCliff_app_eval F c (SExpr.add (SExpr.var "bits") (SExpr.lit 1)) B (m+2) cv
    (by rw [evalF_var_add_one (F+2) c "bits" (m+1) hb]) hB (by omega)

/-! ## §8a `maAddConst` — the six pieces -/

qparmspec_def maAddConstR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maAddConst"

theorem maAddConst_resource_is_the_parse :
    maAddConstR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "bits")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "bits")),
         (ResKey.clifford, SExpr.app "addCliff" [SExpr.var "bits", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "addOps" [SExpr.var "bits", SExpr.var "cst"])] := rfl

/-- ⚠⚠ `specCostOK` is `∀ (k,v) ∈ resource, …`; an EMPTY list holds of EVERY cost. -/
theorem maAddConst_resource_is_not_empty : maAddConstR.resource ≠ [] := by
  rw [maAddConst_resource_is_the_parse]; simp

theorem maAddConst_specCostOK (F : Nat) (c : Ctx) (m cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+2) : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ)) :
    specCostOK maAddConstR maGD (F + 3) c
      { t := 14*(m+2), toff := 2*(m+2),
        cliff := (8*m+10) + 2 * popcN cstv (m+2), rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maAddConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(m+2))
      (evalF_linv maGD (F+3) c "bits" 2 (m+2) (2*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 14*(m+2))
      (evalF_linv maGD (F+3) c "bits" 14 (m+2) (14*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := (8*m+10) + 2 * popcN cstv (m+2))
      (addCliff_at_bits F c (SExpr.var "cst") m cstv hb (by rw [evalF_var_any]; exact hc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem maAddConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+2) : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ (8*m+10) + 2 * popcN cstv (m+2)) :
    ¬ specCostOK maAddConstR maGD (F + 3) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "addCliff" [SExpr.var "bits", SExpr.var "cst"])
      ∈ maAddConstR.resource := by rw [maAddConst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD (F+3) c
          (SExpr.app "addCliff" [SExpr.var "bits", SExpr.var "cst"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := (8*m+10) + 2 * popcN cstv (m+2))
        (addCliff_at_bits F c (SExpr.var "cst") m cstv hb
          (by rw [evalF_var_any]; exact hc))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: at `bits = 3, cst = 3` the truth is `22` (measured), and `{cliff := 21}` is
    refused — one Clifford short, i.e. what a popcount-blind closed form would give. -/
theorem maAddConst_refutes_twentyone_at_three (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((3 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK maAddConstR maGD (F + 3) c { cliff := 21 } :=
  maAddConst_refutes_a_wrong_clifford F c 1 3 hb hc { cliff := 21 } (by decide)

/-! ## §8b `maCondAdd` — the same six, through the FLAG -/

qparmspec_def maCondAddR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maCondAdd"

theorem maCondAdd_resource_is_the_parse :
    maCondAddR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "bits")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "bits")),
         (ResKey.clifford, SExpr.app "addCliff" [SExpr.var "bits", SExpr.var "N"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "addOps" [SExpr.var "bits", SExpr.var "N"])] := rfl

theorem maCondAdd_resource_is_not_empty : maCondAddR.resource ≠ [] := by
  rw [maCondAdd_resource_is_the_parse]; simp

theorem maCondAdd_specCostOK (F : Nat) (c : Ctx) (m Nv : Nat)
    (hb : c.lookupVar "bits" = (((m+2) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ)) :
    specCostOK maCondAddR maGD (F + 3) c
      { t := 14*(m+2), toff := 2*(m+2),
        cliff := (8*m+10) + 2 * popcN Nv (m+2), rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maCondAdd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(m+2))
      (evalF_linv maGD (F+3) c "bits" 2 (m+2) (2*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 14*(m+2))
      (evalF_linv maGD (F+3) c "bits" 14 (m+2) (14*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := (8*m+10) + 2 * popcN Nv (m+2))
      (addCliff_at_bits F c (SExpr.var "N") m Nv hb (by rw [evalF_var_any]; exact hN))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem maCondAdd_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv : Nat)
    (hb : c.lookupVar "bits" = (((m+2) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ (8*m+10) + 2 * popcN Nv (m+2)) :
    ¬ specCostOK maCondAddR maGD (F + 3) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "addCliff" [SExpr.var "bits", SExpr.var "N"])
      ∈ maCondAddR.resource := by rw [maCondAdd_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD (F+3) c
          (SExpr.app "addCliff" [SExpr.var "bits", SExpr.var "N"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := (8*m+10) + 2 * popcN Nv (m+2))
        (addCliff_at_bits F c (SExpr.var "N") m Nv hb
          (by rw [evalF_var_any]; exact hN))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: `bits = 3, N = 5` measures `22`; `{cliff := 21}` is refused. -/
theorem maCondAdd_refutes_twentyone_at_three (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((3 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK maCondAddR maGD (F + 3) c { cliff := 21 } :=
  maCondAdd_refutes_a_wrong_clifford F c 1 5 hb hN { cliff := 21 } (by decide)

/-! ## §8c `maSubConst` — `maAddConst` at the two's complement -/

qparmspec_def maSubConstR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maSubConst"

theorem maSubConst_resource_is_the_parse :
    maSubConstR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "bits")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "bits")),
         (ResKey.clifford, SExpr.app "addCliff"
           [SExpr.var "bits",
            SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "addOps"
           [SExpr.var "bits",
            SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")])] := rfl

theorem maSubConst_resource_is_not_empty : maSubConstR.resource ≠ [] := by
  rw [maSubConst_resource_is_the_parse]; simp

/-- ⚠ `hN2 : Nv ≤ 2^(m+2)` IS the row's own `requires N ≤ 2^bits`, and it is load-bearing: it is
    what makes the declared `2^bits - N` (TRUE subtraction over ℂ) agree with ℕ monus. -/
theorem maSubConst_specCostOK (F : Nat) (c : Ctx) (m Nv : Nat)
    (hb : c.lookupVar "bits" = (((m+2) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ)) (hN2 : Nv ≤ 2^(m+2)) :
    specCostOK maSubConstR maGD (F + 3) c
      { t := 14*(m+2), toff := 2*(m+2),
        cliff := (8*m+10) + 2 * popcN (2^(m+2) - Nv) (m+2), rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maSubConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(m+2))
      (evalF_linv maGD (F+3) c "bits" 2 (m+2) (2*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 14*(m+2))
      (evalF_linv maGD (F+3) c "bits" 14 (m+2) (14*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := (8*m+10) + 2 * popcN (2^(m+2) - Nv) (m+2))
      (addCliff_at_bits F c _ m (2^(m+2) - Nv) hb
        (evalF_pow_two_sub (F+2) c "bits" "N" (m+2) Nv hb hN hN2))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem maSubConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv : Nat)
    (hb : c.lookupVar "bits" = (((m+2) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ)) (hN2 : Nv ≤ 2^(m+2))
    (k : Cost) (hk : k.cliff ≠ (8*m+10) + 2 * popcN (2^(m+2) - Nv) (m+2)) :
    ¬ specCostOK maSubConstR maGD (F + 3) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "addCliff"
      [SExpr.var "bits",
       SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")])
      ∈ maSubConstR.resource := by rw [maSubConst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD (F+3) c (SExpr.app "addCliff"
          [SExpr.var "bits",
           SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := (8*m+10) + 2 * popcN (2^(m+2) - Nv) (m+2))
        (addCliff_at_bits F c _ m (2^(m+2) - Nv) hb
          (evalF_pow_two_sub (F+2) c "bits" "N" (m+2) Nv hb hN hN2))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: `bits = 3, N = 5` measures `22` (the complement `8-5 = 3` has popcount 2). -/
theorem maSubConst_refutes_twentyone_at_three (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((3 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK maSubConstR maGD (F + 3) c { cliff := 21 } :=
  maSubConst_refutes_a_wrong_clifford F c 1 5 hb hN (by decide) { cliff := 21 } (by decide)

/-! ## §8d `maModAddDirty` — THREE adders and the flag `CX` -/

qparmspec_def maModAddDirtyR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maModAddDirty"

/-- the `addCliff` cell of a MODULAR row, written once: `2^(bits+1) - x`. -/
abbrev cmplE (w : String) : SExpr :=
  SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
    (SExpr.var w)

abbrev acE (B : SExpr) : SExpr :=
  SExpr.app "addCliff" [SExpr.add (SExpr.var "bits") (SExpr.lit 1), B]

abbrev aoE (B : SExpr) : SExpr :=
  SExpr.app "addOps" [SExpr.add (SExpr.var "bits") (SExpr.lit 1), B]

theorem maModAddDirty_resource_is_the_parse :
    maModAddDirtyR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 6) (SExpr.add (SExpr.var "bits") (SExpr.lit 1))),
         (ResKey.t, SExpr.mul (SExpr.lit 42) (SExpr.add (SExpr.var "bits") (SExpr.lit 1))),
         (ResKey.clifford, SExpr.add (SExpr.add (SExpr.add
            (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1)) (acE (SExpr.var "N"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (SExpr.add (SExpr.add
            (aoE (SExpr.var "cst")) (aoE (cmplE "N"))) (SExpr.lit 1)) (aoE (SExpr.var "N")))] := rfl

theorem maModAddDirty_resource_is_not_empty : maModAddDirtyR.resource ≠ [] := by
  rw [maModAddDirty_resource_is_the_parse]; simp

/-- ★ the `clifford` cell, evaluated — shared by the column and its negative control. -/
theorem maModAddDirty_clifford_value (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ)) (hN2 : Nv ≤ 2^(m+2)) :
    SExpr.evalF maGD (F+3) c
        (SExpr.add (SExpr.add (SExpr.add
          (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1)) (acE (SExpr.var "N")))
      = ((3*(8*m+10) + 1
          + 2*(popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)) : ℕ) : ℂ) := by
  simp only [evalF_add_any]
  rw [addCliff_at_bits_succ F c (SExpr.var "cst") m cstv hb (by rw [evalF_var_any]; exact hc),
      addCliff_at_bits_succ F c (cmplE "N") m (2^(m+2) - Nv) hb
        (evalF_pow_two_addone_sub (F+2) c "bits" "N" (m+1) Nv hb hN hN2),
      addCliff_at_bits_succ F c (SExpr.var "N") m Nv hb (by rw [evalF_var_any]; exact hN),
      evalF_lit_any]
  push_cast
  ring

theorem maModAddDirty_specCostOK (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ)) (hN2 : Nv ≤ 2^(m+2)) :
    specCostOK maModAddDirtyR maGD (F + 3) c
      { t := 42*(m+2), toff := 6*(m+2),
        cliff := 3*(8*m+10) + 1
          + 2*(popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maModAddDirty_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 6*(m+2))
      (evalF_mul_addone (F+3) c "bits" 6 (m+1) (6*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 42*(m+2))
      (evalF_mul_addone (F+3) c "bits" 42 (m+1) (42*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 3*(8*m+10) + 1
        + 2*(popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)))
      (maModAddDirty_clifford_value F c m Nv cstv hb hN hc hN2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem maModAddDirty_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ)) (hN2 : Nv ≤ 2^(m+2))
    (k : Cost) (hk : k.cliff ≠ 3*(8*m+10) + 1
      + 2*(popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2))) :
    ¬ specCostOK maModAddDirtyR maGD (F + 3) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.add (SExpr.add (SExpr.add
      (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1)) (acE (SExpr.var "N")))
      ∈ maModAddDirtyR.resource := by rw [maModAddDirty_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maGD (F+3) c
      (SExpr.add (SExpr.add (SExpr.add
        (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1))
        (acE (SExpr.var "N")))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3*(8*m+10) + 1
        + 2*(popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)))
        (maModAddDirty_clifford_value F c m Nv cstv hb hN hc hN2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: `bits = 2, N = 3, cst = 1` measures `65`; `{cliff := 64}` is refused. -/
theorem maModAddDirty_refutes_sixtyfour_at_two (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((2 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((3 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((1 : ℕ) : ℂ)) :
    ¬ specCostOK maModAddDirtyR maGD (F + 3) c { cliff := 64 } :=
  maModAddDirty_refutes_a_wrong_clifford F c 1 3 1 hb hN hc (by decide)
    { cliff := 64 } (by decide)

/-! ## §8e `maFlagUncompute` — TWO adders and `CX ; X` -/

qparmspec_def maFlagUncomputeR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maFlagUncompute"

theorem maFlagUncompute_resource_is_the_parse :
    maFlagUncomputeR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "bits") (SExpr.lit 1))),
         (ResKey.t, SExpr.mul (SExpr.lit 28) (SExpr.add (SExpr.var "bits") (SExpr.lit 1))),
         (ResKey.clifford, SExpr.add (SExpr.add
            (acE (cmplE "cst")) (SExpr.lit 2)) (acE (SExpr.var "cst"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (SExpr.add
            (aoE (cmplE "cst")) (SExpr.lit 2)) (aoE (SExpr.var "cst")))] := rfl

theorem maFlagUncompute_resource_is_not_empty : maFlagUncomputeR.resource ≠ [] := by
  rw [maFlagUncompute_resource_is_the_parse]; simp

theorem maFlagUncompute_clifford_value (F : Nat) (c : Ctx) (m cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ)) (hc2 : cstv ≤ 2^(m+2)) :
    SExpr.evalF maGD (F+3) c
        (SExpr.add (SExpr.add (acE (cmplE "cst")) (SExpr.lit 2)) (acE (SExpr.var "cst")))
      = ((2*(8*m+10) + 2
          + 2*(popcN (2^(m+2) - cstv) (m+2) + popcN cstv (m+2)) : ℕ) : ℂ) := by
  simp only [evalF_add_any]
  rw [addCliff_at_bits_succ F c (cmplE "cst") m (2^(m+2) - cstv) hb
        (evalF_pow_two_addone_sub (F+2) c "bits" "cst" (m+1) cstv hb hc hc2),
      addCliff_at_bits_succ F c (SExpr.var "cst") m cstv hb (by rw [evalF_var_any]; exact hc),
      evalF_lit_any]
  push_cast
  ring

theorem maFlagUncompute_specCostOK (F : Nat) (c : Ctx) (m cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ)) (hc2 : cstv ≤ 2^(m+2)) :
    specCostOK maFlagUncomputeR maGD (F + 3) c
      { t := 28*(m+2), toff := 4*(m+2),
        cliff := 2*(8*m+10) + 2 + 2*(popcN (2^(m+2) - cstv) (m+2) + popcN cstv (m+2)),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maFlagUncompute_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*(m+2))
      (evalF_mul_addone (F+3) c "bits" 4 (m+1) (4*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 28*(m+2))
      (evalF_mul_addone (F+3) c "bits" 28 (m+1) (28*(m+2)) hb rfl)
  · exact toI_of_natCast_eq
      (m := 2*(8*m+10) + 2 + 2*(popcN (2^(m+2) - cstv) (m+2) + popcN cstv (m+2)))
      (maFlagUncompute_clifford_value F c m cstv hb hc hc2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem maFlagUncompute_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ)) (hc2 : cstv ≤ 2^(m+2))
    (k : Cost) (hk : k.cliff ≠ 2*(8*m+10) + 2
      + 2*(popcN (2^(m+2) - cstv) (m+2) + popcN cstv (m+2))) :
    ¬ specCostOK maFlagUncomputeR maGD (F + 3) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.add (acE (cmplE "cst")) (SExpr.lit 2)) (acE (SExpr.var "cst")))
      ∈ maFlagUncomputeR.resource := by rw [maFlagUncompute_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maGD (F+3) c
      (SExpr.add (SExpr.add (acE (cmplE "cst")) (SExpr.lit 2))
        (acE (SExpr.var "cst")))) := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := 2*(8*m+10) + 2 + 2*(popcN (2^(m+2) - cstv) (m+2) + popcN cstv (m+2)))
        (maFlagUncompute_clifford_value F c m cstv hb hc hc2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: `bits = 2, cst = 1` measures `46`; `{cliff := 45}` is refused. -/
theorem maFlagUncompute_refutes_fortyfive_at_two (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((2 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((1 : ℕ) : ℂ)) :
    ¬ specCostOK maFlagUncomputeR maGD (F + 3) c { cliff := 45 } :=
  maFlagUncompute_refutes_a_wrong_clifford F c 1 1 hb hc (by decide) { cliff := 45 } (by decide)

/-! ## §8f `maModAddConst` — the two of them, FIVE adders -/

qparmspec_def maModAddConstR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maModAddConst"

theorem maModAddConst_resource_is_the_parse :
    maModAddConstR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 10) (SExpr.add (SExpr.var "bits") (SExpr.lit 1))),
         (ResKey.t, SExpr.mul (SExpr.lit 70) (SExpr.add (SExpr.var "bits") (SExpr.lit 1))),
         (ResKey.clifford, SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add
            (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1)) (acE (SExpr.var "N")))
            (acE (cmplE "cst"))) (SExpr.lit 2)) (acE (SExpr.var "cst"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add
            (aoE (SExpr.var "cst")) (aoE (cmplE "N"))) (SExpr.lit 1)) (aoE (SExpr.var "N")))
            (aoE (cmplE "cst"))) (SExpr.lit 2)) (aoE (SExpr.var "cst")))] := rfl

theorem maModAddConst_resource_is_not_empty : maModAddConstR.resource ≠ [] := by
  rw [maModAddConst_resource_is_the_parse]; simp

theorem maModAddConst_clifford_value (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2)) :
    SExpr.evalF maGD (F+3) c
        (SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add
          (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1)) (acE (SExpr.var "N")))
          (acE (cmplE "cst"))) (SExpr.lit 2)) (acE (SExpr.var "cst")))
      = ((5*(8*m+10) + 3
          + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
               + popcN (2^(m+2) - cstv) (m+2)) : ℕ) : ℂ) := by
  simp only [evalF_add_any]
  rw [addCliff_at_bits_succ F c (SExpr.var "cst") m cstv hb (by rw [evalF_var_any]; exact hc),
      addCliff_at_bits_succ F c (cmplE "N") m (2^(m+2) - Nv) hb
        (evalF_pow_two_addone_sub (F+2) c "bits" "N" (m+1) Nv hb hN hN2),
      addCliff_at_bits_succ F c (SExpr.var "N") m Nv hb (by rw [evalF_var_any]; exact hN),
      addCliff_at_bits_succ F c (cmplE "cst") m (2^(m+2) - cstv) hb
        (evalF_pow_two_addone_sub (F+2) c "bits" "cst" (m+1) cstv hb hc hc2),
      evalF_lit_any, evalF_lit_any]
  push_cast
  ring

theorem maModAddConst_specCostOK (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2)) :
    specCostOK maModAddConstR maGD (F + 3) c
      { t := 70*(m+2), toff := 10*(m+2),
        cliff := 5*(8*m+10) + 3
          + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
               + popcN (2^(m+2) - cstv) (m+2)),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maModAddConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 10*(m+2))
      (evalF_mul_addone (F+3) c "bits" 10 (m+1) (10*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 70*(m+2))
      (evalF_mul_addone (F+3) c "bits" 70 (m+1) (70*(m+2)) hb rfl)
  · exact toI_of_natCast_eq (m := 5*(8*m+10) + 3
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
      (maModAddConst_clifford_value F c m Nv cstv hb hN hc hN2 hc2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem maModAddConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2))
    (k : Cost) (hk : k.cliff ≠ 5*(8*m+10) + 3
      + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
           + popcN (2^(m+2) - cstv) (m+2))) :
    ¬ specCostOK maModAddConstR maGD (F + 3) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add
        (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1)) (acE (SExpr.var "N")))
        (acE (cmplE "cst"))) (SExpr.lit 2)) (acE (SExpr.var "cst")))
      ∈ maModAddConstR.resource := by rw [maModAddConst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maGD (F+3) c
      (SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add (SExpr.add
        (acE (SExpr.var "cst")) (acE (cmplE "N"))) (SExpr.lit 1)) (acE (SExpr.var "N")))
        (acE (cmplE "cst"))) (SExpr.lit 2)) (acE (SExpr.var "cst")))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 5*(8*m+10) + 3
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
        (maModAddConst_clifford_value F c m Nv cstv hb hN hc hN2 hc2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: `bits = 2, N = 3, cst = 1` measures `111`; `{cliff := 99}` — the number the OLD,
    lossy `(32*(bits+1)) + 3` closed form gave — is refused. -/
theorem maModAddConst_refutes_the_old_ninetynine (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((2 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((3 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((1 : ℕ) : ℂ)) :
    ¬ specCostOK maModAddConstR maGD (F + 3) c { cliff := 99 } :=
  maModAddConst_refutes_a_wrong_clifford F c 1 3 1 hb hN hc (by decide) (by decide)
    { cliff := 99 } (by decide)

/-! ## §8g `maCtrlModAddConst` — the row the two aliases COPY -/

qparmspec_def maCtrlModAddConstR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maCtrlModAddConst"

theorem maCtrlModAddConst_resource_is_the_parse :
    maCtrlModAddConstR.resource
      = [(ResKey.toffoli, SExpr.add
            (SExpr.mul (SExpr.lit 10) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
            (SExpr.lit 2)),
         (ResKey.t, SExpr.add
            (SExpr.mul (SExpr.lit 70) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
            (SExpr.lit 14)),
         (ResKey.clifford, SExpr.app "ctrlCliff"
            [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "ctrlOps"
            [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
             SExpr.var "cst"])] := rfl

theorem maCtrlModAddConst_resource_is_not_empty : maCtrlModAddConstR.resource ≠ [] := by
  rw [maCtrlModAddConst_resource_is_the_parse]; simp

/-- ★ `ctrlCliff` at the row's own `bits = m+1` shape. -/
theorem ctrlCliff_at_bits_succ (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2)) :
    SExpr.evalF maGD (F+4) c (SExpr.app "ctrlCliff"
        [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"])
      = ((5*(8*m+10) + 1
          + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
               + popcN (2^(m+2) - cstv) (m+2)) : ℕ) : ℂ) := by
  have h : 5*(8*(m+2) - 6) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2))
      = 5*(8*m+10) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)) := by omega
  rw [← h]
  exact ctrlCliff_app_eval F c (SExpr.add (SExpr.var "bits") (SExpr.lit 1))
    (SExpr.var "N") (SExpr.var "cst") (m+2) Nv cstv
    (by rw [evalF_var_add_one (F+3) c "bits" (m+1) hb])
    (by rw [evalF_var_any]; exact hN) (by rw [evalF_var_any]; exact hc)
    (by omega) hN2 hc2

theorem maCtrlModAddConst_specCostOK (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2)) :
    specCostOK maCtrlModAddConstR maGD (F + 4) c
      { t := 70*(m+2) + 14, toff := 10*(m+2) + 2,
        cliff := 5*(8*m+10) + 1
          + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
               + popcN (2^(m+2) - cstv) (m+2)),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maCtrlModAddConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := 10*(m+2) + 2) ?_
    rw [evalF_add_any, evalF_mul_addone (F+4) c "bits" 10 (m+1) (10*(m+2)) hb rfl,
        evalF_lit_any]
    push_cast; ring
  · refine toI_of_natCast_eq (m := 70*(m+2) + 14) ?_
    rw [evalF_add_any, evalF_mul_addone (F+4) c "bits" 70 (m+1) (70*(m+2)) hb rfl,
        evalF_lit_any]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 5*(8*m+10) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
      (ctrlCliff_at_bits_succ F c m Nv cstv hb hN hc hN2 hc2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem maCtrlModAddConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2))
    (k : Cost) (hk : k.cliff ≠ 5*(8*m+10) + 1
      + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
           + popcN (2^(m+2) - cstv) (m+2))) :
    ¬ specCostOK maCtrlModAddConstR maGD (F + 4) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "ctrlCliff"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"])
      ∈ maCtrlModAddConstR.resource := by
    rw [maCtrlModAddConst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maGD (F+4) c (SExpr.app "ctrlCliff"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
       SExpr.var "cst"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 5*(8*m+10) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
        (ctrlCliff_at_bits_succ F c m Nv cstv hb hN hc hN2 hc2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: `bits = 2, N = 3, cst = 1` measures `109`; `{cliff := 123}` — the number the OLD
    `(40*(bits+1)) + 3` closed form gave — is refused. -/
theorem maCtrlModAddConst_refutes_the_old_onetwentythree (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((2 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((3 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((1 : ℕ) : ℂ)) :
    ¬ specCostOK maCtrlModAddConstR maGD (F + 4) c { cliff := 123 } :=
  maCtrlModAddConst_refutes_a_wrong_clifford F c 1 3 1 hb hN hc (by decide) (by decide)
    { cliff := 123 } (by decide)

/-! ## §9 ★★★★★★ THE TWO REFUTED ALIASES — `cmaGidneyBackend` AND `mrGidneyBackend`

⚠⚠ **WHAT WAS WRONG, AND WHY "TWO-NUMBER FIX" UNDERSTATES IT.**  Both files carry ONE gadget whose
body is `maCtrlModAddConst(bits, N, cst, ctl, flag) @ id()` — the identity placement, formals
passed straight through — and both margins state the rule they broke: *the alias carries the
callee's contract VERBATIM*.  `maCtrlModAddConst` was re-priced against `Circ.cost?` earlier the
same day and BOTH aliases were missed, so they still declared

    toffoli: 10 * (bits + 1)    t: 70 * (bits + 1)    clifford: (40 * (bits + 1)) + 3

★ `toffoli`/`t` were short by the callee's two `CCX`s (2 and 14 at every width) — that is the half
`HANDOFF_RESOURCE.md` §3 describes.
★★ `clifford`/`ops` were WORSE THAN A CONSTANT OFFSET, and `CorpusArithResourceSmall` §4a proves it:
at `bits = 6` one expression in `bits` had to equal BOTH `293` (`N=63, cst=31`) and `275`
(`N=32, cst=1`).  Five `maCondAdd`s each cost `addCliff(n,c) = (8n-6) + 2·popc(n,c)`, so the count
moves with the POPCOUNTS of `N` and `cst`.  No closed form in `bits` can do that, and the repair is
not a number — it is `ctrlCliff(bits+1, N, cst)`, the callee's own cell.

★★★ **THE ENV TRANSPORT AGAIN.**  Each alias file has its OWN `prog_env`, and `elabAt` on the
`maCtrlModAddConst` subtree is DEFEQ across all three envs, so §7's cost row is reused, not redone. -/

prog_env cmaG from "FormalRV/Arithmetic/ControlledModAdd/ctrlmodadd.prog"
qparmspec_defs cmaGD from "FormalRV/Arithmetic/ControlledModAdd/ctrlmodadd.prog"
qparmspec_def cmaR from "FormalRV/Arithmetic/ControlledModAdd/ctrlmodadd.prog"
  for "cmaGidneyBackend"

prog_env mrG from "FormalRV/Arithmetic/ModAddReg/modaddreg.prog"
qparmspec_defs mrGD from "FormalRV/Arithmetic/ModAddReg/modaddreg.prog"
qparmspec_def mrR from "FormalRV/Arithmetic/ModAddReg/modaddreg.prog" for "mrGidneyBackend"

/-- ⚠⚠ ANTI-DRIFT, AND THE REASON THE SPEC SIDE NEEDS NO SECOND COPY: neither alias file declares a
    `define` of its own, so `use` gives each of them the callee's table EXACTLY.  If either file
    ever grows a `define`, this goes red and the `maGD` lemmas below stop applying — which is the
    correct failure. -/
theorem cmaGD_is_maGD : cmaGD = maGD := rfl

theorem mrGD_is_maGD : mrGD = maGD := rfl

/-- ⚠ 31 = the callee file's 30 gadgets plus this file's one alias. -/
theorem cmaG_count : cmaG.length = 31 := rfl

theorem mrG_count : mrG.length = 31 := rfl

/-! ### §9a `cmaGidneyBackend` -/

theorem cma_resource_is_the_parse :
    cmaR.resource
      = [(ResKey.toffoli, SExpr.add
            (SExpr.mul (SExpr.lit 10) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
            (SExpr.lit 2)),
         (ResKey.t, SExpr.add
            (SExpr.mul (SExpr.lit 70) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
            (SExpr.lit 14)),
         (ResKey.clifford, SExpr.app "ctrlCliff"
            [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "ctrlOps"
            [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
             SExpr.var "cst"])] := rfl

theorem cma_resource_is_not_empty : cmaR.resource ≠ [] := by
  rw [cma_resource_is_the_parse]; simp

/-- ★ the ALIAS's own priced parse — one `elab_call_idM` step onto §7. -/
theorem cma_cost (F m Nv cstv ctlv flv : Nat) (a b cc d e : GExpr)
    (env : List (String × Nat))
    (ha : a.eval env [] = m + 1) (hb : b.eval env [] = Nv) (hc : cc.eval env [] = cstv)
    (hd : d.eval env [] = ctlv) (he : e.eval env [] = flv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt cmaG [] (F + 29) env
        (Circ.call "cmaGidneyBackend" [a, b, cc, d, e] MapExpr.idM))
      = some { t := 70*(m+2) + 14, toff := 10*(m+2) + 2,
               cliff := 5*(8*m+10) + 1
                 + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
                      + popcN (2^(m+2) - cstv) (m+2)),
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := cmaG) (aenv := []) (f := F + 28) (env := env)
        (n := "cmaGidneyBackend") rfl [a, b, cc, d, e] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, he]
  exact maCtrlModAddConst_cost F m Nv cstv ctlv flv
    (GExpr.lit (m+1)) (GExpr.lit Nv) (GExpr.lit cstv) (GExpr.lit ctlv) (GExpr.lit flv)
    env rfl rfl rfl rfl rfl

theorem cma_specCostOK (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2)) :
    specCostOK cmaR cmaGD (F + 4) c
      { t := 70*(m+2) + 14, toff := 10*(m+2) + 2,
        cliff := 5*(8*m+10) + 1
          + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
               + popcN (2^(m+2) - cstv) (m+2)),
        rot := 0, meas := 0 } := by
  rw [cmaGD_is_maGD]
  intro key val hmem
  rw [cma_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := 10*(m+2) + 2) ?_
    rw [evalF_add_any, evalF_mul_addone (F+4) c "bits" 10 (m+1) (10*(m+2)) hb rfl,
        evalF_lit_any]
    push_cast; ring
  · refine toI_of_natCast_eq (m := 70*(m+2) + 14) ?_
    rw [evalF_add_any, evalF_mul_addone (F+4) c "bits" 70 (m+1) (70*(m+2)) hb rfl,
        evalF_lit_any]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 5*(8*m+10) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
      (ctrlCliff_at_bits_succ F c m Nv cstv hb hN hc hN2 hc2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem cma_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2))
    (k : Cost) (hk : k.cliff ≠ 5*(8*m+10) + 1
      + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
           + popcN (2^(m+2) - cstv) (m+2))) :
    ¬ specCostOK cmaR cmaGD (F + 4) c k := by
  rw [cmaGD_is_maGD]
  intro h
  have hmem : (ResKey.clifford, SExpr.app "ctrlCliff"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"])
      ∈ cmaR.resource := by rw [cma_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maGD (F+4) c (SExpr.app "ctrlCliff"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
       SExpr.var "cst"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 5*(8*m+10) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
        (ctrlCliff_at_bits_succ F c m Nv cstv hb hN hc hN2 hc2)] at h2
  exact hk (by exact_mod_cast h2)

/-- ★★★★★★ **THE REGRESSION GUARD — THE OLD NUMBER IS STILL REFUSED, AT BOTH POINTS THAT KILLED
    IT.**  `(40 * (bits + 1)) + 3` is `283` at `bits = 6`, and the corrected block refuses `283`
    at `N=63, cst=31` (where the truth is `293`) — this is the `toffoli`-style undercount half. -/
theorem cma_refutes_the_old_clifford_at_six_A (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((6 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((63 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((31 : ℕ) : ℂ)) :
    ¬ specCostOK cmaR cmaGD (F + 4) c { cliff := 283 } :=
  cma_refutes_a_wrong_clifford F c 5 63 31 hb hN hc (by decide) (by decide)
    { cliff := 283 } (by decide)

/-- ★★★★★★ …and refuses THE SAME `283` at `N=32, cst=1`, where the truth is `275` — the
    OVERcount half.  ⚠⚠ THE PAIR IS THE POINT: one declared expression, one width, two moduli,
    two different true answers and two different signs of error.  That is what makes
    "no expression in `bits` alone" a machine-checked claim rather than a remark. -/
theorem cma_refutes_the_old_clifford_at_six_B (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((6 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((32 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((1 : ℕ) : ℂ)) :
    ¬ specCostOK cmaR cmaGD (F + 4) c { cliff := 283 } :=
  cma_refutes_a_wrong_clifford F c 5 32 1 hb hN hc (by decide) (by decide)
    { cliff := 283 } (by decide)

/-! ### §9b `mrGidneyBackend` — a DISTINCT `.prog` row, so it owes its own six -/

theorem mr_resource_is_the_parse :
    mrR.resource
      = [(ResKey.toffoli, SExpr.add
            (SExpr.mul (SExpr.lit 10) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
            (SExpr.lit 2)),
         (ResKey.t, SExpr.add
            (SExpr.mul (SExpr.lit 70) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
            (SExpr.lit 14)),
         (ResKey.clifford, SExpr.app "ctrlCliff"
            [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "ctrlOps"
            [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
             SExpr.var "cst"])] := rfl

theorem mr_resource_is_not_empty : mrR.resource ≠ [] := by
  rw [mr_resource_is_the_parse]; simp

theorem mr_cost (F m Nv cstv ctlv flv : Nat) (a b cc d e : GExpr)
    (env : List (String × Nat))
    (ha : a.eval env [] = m + 1) (hb : b.eval env [] = Nv) (hc : cc.eval env [] = cstv)
    (hd : d.eval env [] = ctlv) (he : e.eval env [] = flv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mrG [] (F + 29) env
        (Circ.call "mrGidneyBackend" [a, b, cc, d, e] MapExpr.idM))
      = some { t := 70*(m+2) + 14, toff := 10*(m+2) + 2,
               cliff := 5*(8*m+10) + 1
                 + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
                      + popcN (2^(m+2) - cstv) (m+2)),
               rot := 0, meas := 0 } := by
  rw [FormalRV.QParam.elab_call_idM (genv := mrG) (aenv := []) (f := F + 28) (env := env)
        (n := "mrGidneyBackend") rfl [a, b, cc, d, e] rfl]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, he]
  exact maCtrlModAddConst_cost F m Nv cstv ctlv flv
    (GExpr.lit (m+1)) (GExpr.lit Nv) (GExpr.lit cstv) (GExpr.lit ctlv) (GExpr.lit flv)
    env rfl rfl rfl rfl rfl

theorem mr_specCostOK (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2)) :
    specCostOK mrR mrGD (F + 4) c
      { t := 70*(m+2) + 14, toff := 10*(m+2) + 2,
        cliff := 5*(8*m+10) + 1
          + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
               + popcN (2^(m+2) - cstv) (m+2)),
        rot := 0, meas := 0 } := by
  rw [mrGD_is_maGD]
  intro key val hmem
  rw [mr_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := 10*(m+2) + 2) ?_
    rw [evalF_add_any, evalF_mul_addone (F+4) c "bits" 10 (m+1) (10*(m+2)) hb rfl,
        evalF_lit_any]
    push_cast; ring
  · refine toI_of_natCast_eq (m := 70*(m+2) + 14) ?_
    rw [evalF_add_any, evalF_mul_addone (F+4) c "bits" 70 (m+1) (70*(m+2)) hb rfl,
        evalF_lit_any]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 5*(8*m+10) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
      (ctrlCliff_at_bits_succ F c m Nv cstv hb hN hc hN2 hc2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial

theorem mr_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv cstv : Nat)
    (hb : c.lookupVar "bits" = (((m+1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cstv : ℕ) : ℂ))
    (hN2 : Nv ≤ 2^(m+2)) (hc2 : cstv ≤ 2^(m+2))
    (k : Cost) (hk : k.cliff ≠ 5*(8*m+10) + 1
      + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
           + popcN (2^(m+2) - cstv) (m+2))) :
    ¬ specCostOK mrR mrGD (F + 4) c k := by
  rw [mrGD_is_maGD]
  intro h
  have hmem : (ResKey.clifford, SExpr.app "ctrlCliff"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"])
      ∈ mrR.resource := by rw [mr_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maGD (F+4) c (SExpr.app "ctrlCliff"
      [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
       SExpr.var "cst"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 5*(8*m+10) + 1
        + 2*(2 * popcN cstv (m+2) + popcN (2^(m+2) - Nv) (m+2) + popcN Nv (m+2)
             + popcN (2^(m+2) - cstv) (m+2)))
        (ctrlCliff_at_bits_succ F c m Nv cstv hb hN hc hN2 hc2)] at h2
  exact hk (by exact_mod_cast h2)

theorem mr_refutes_the_old_clifford_at_six_A (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((6 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((63 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((31 : ℕ) : ℂ)) :
    ¬ specCostOK mrR mrGD (F + 4) c { cliff := 283 } :=
  mr_refutes_a_wrong_clifford F c 5 63 31 hb hN hc (by decide) (by decide)
    { cliff := 283 } (by decide)

theorem mr_refutes_the_old_clifford_at_six_B (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((6 : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((32 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((1 : ℕ) : ℂ)) :
    ¬ specCostOK mrR mrGD (F + 4) c { cliff := 283 } :=
  mr_refutes_a_wrong_clifford F c 5 32 1 hb hN hc (by decide) (by decide)
    { cliff := 283 } (by decide)

/-! ## §10 ⚠⚠ THE MEASUREMENTS, AT HELD-OUT POINTS

★ Every closed form above was proved PARAMETRICALLY, but a parametric proof of the wrong statement
is still wrong.  These price the elaborated call by `rfl` at concrete parameters and agree with the
theorems.  ★★ The last two are the pair that killed the old `clifford`: same width, two moduli. -/

example : Circ.cost? [] [] (FormalRV.QParam.elabAt maG [] 20 []
    (Circ.call "maAddConst" [GExpr.lit 3, GExpr.lit 3] MapExpr.idM))
  = some { t := 42, toff := 6, cliff := 22, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt maG [] 20 []
    (Circ.call "maCondAdd" [GExpr.lit 3, GExpr.lit 5, GExpr.lit 40] MapExpr.idM))
  = some { t := 42, toff := 6, cliff := 22, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt maG [] 21 []
    (Circ.call "maSubConst" [GExpr.lit 3, GExpr.lit 5] MapExpr.idM))
  = some { t := 42, toff := 6, cliff := 22, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt maG [] 24 []
    (Circ.call "maModAddDirty" [GExpr.lit 2, GExpr.lit 3, GExpr.lit 1, GExpr.lit 40]
      MapExpr.idM))
  = some { t := 126, toff := 18, cliff := 65, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt maG [] 24 []
    (Circ.call "maFlagUncompute" [GExpr.lit 2, GExpr.lit 1, GExpr.lit 40] MapExpr.idM))
  = some { t := 84, toff := 12, cliff := 46, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt maG [] 26 []
    (Circ.call "maModAddConst" [GExpr.lit 2, GExpr.lit 3, GExpr.lit 1] MapExpr.idM))
  = some { t := 210, toff := 30, cliff := 111, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt maG [] 28 []
    (Circ.call "maCtrlModAddConst"
      [GExpr.lit 2, GExpr.lit 3, GExpr.lit 1, GExpr.lit 40, GExpr.lit 41] MapExpr.idM))
  = some { t := 224, toff := 32, cliff := 109, rot := 0, meas := 0 } := rfl

/-- ⚠⚠ the pair.  `bits = 6`, `N = 63`, `cst = 31`. -/
example : Circ.cost? [] [] (FormalRV.QParam.elabAt cmaG [] 29 []
    (Circ.call "cmaGidneyBackend"
      [GExpr.lit 6, GExpr.lit 63, GExpr.lit 31, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
  = some { t := 504, toff := 72, cliff := 293, rot := 0, meas := 0 } := rfl

/-- ⚠⚠ …and `bits = 6`, `N = 32`, `cst = 1` — SAME width, `275`, not `293`. -/
example : Circ.cost? [] [] (FormalRV.QParam.elabAt cmaG [] 29 []
    (Circ.call "cmaGidneyBackend"
      [GExpr.lit 6, GExpr.lit 32, GExpr.lit 1, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
  = some { t := 504, toff := 72, cliff := 275, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt mrG [] 29 []
    (Circ.call "mrGidneyBackend"
      [GExpr.lit 6, GExpr.lit 63, GExpr.lit 31, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
  = some { t := 504, toff := 72, cliff := 293, rot := 0, meas := 0 } := rfl

/-! ## §11 ⚠⚠ WHAT THIS FILE DOES **NOT** CLOSE

⚠⚠ **`maModMultConst` AND `maModMultInPlace` ARE STILL OPEN, AND THE BLOCKER IS A NAMED RAIL HOLE
— NOT "one more step".**  (An earlier revision of this section said "one step, not a rail hole".
That was wrong, and it was wrong in exactly the way §7 of `CorpusArithResourceModAdd` was wrong:
asserted from the shape of the goal instead of measured.  Corrected here.)

The `clifford`/`ops` cells are `Σ k < multBits . ctrlCliff(bits+1, N, (a·2^k) % N)` — a parsed `Σ`
over a `define` whose argument moves with `k`.  ★ **THE SPEC SIDE IS REACHABLE**: `evalF_sum_nat`
(`QParamEval.lean:295`) is fuel- and binder-general, §8's `ctrlCliff_at_bits_succ` is the summand,
and `Meaning.sum_map_range_eq_finset_sum` (`QParamCompose.lean:175`) bridges its `List`-sum answer
to the `Finset.range` sum the cost rule produces.

⚠⚠⚠ **THE COST SIDE IS BLOCKED ON AN ENV MISMATCH, AND IT BLOCKS EVERY "LOOP WHOSE CELL IS A CALL
WITH A PROVED COST LEMMA" IN THIS TREE.**  `Grover.cost_call_forRange_sum` takes TWO environments
and its cell hypothesis is

    hcell : ∀ k, (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
              = some (x k)

— the cell is ELABORATED under `("k", …) :: eenv` but PRICED under `lenv`.  Every `_cost` lemma in
this tree, including §7's, is stated with ONE env in both positions
(`Circ.cost? env [] (elabAt … env …)`), so none of them instantiates `hcell`.  The rows below it —
`maPrepConst`, `maPrepMasked` — do not hit this because their cells are PRIMITIVES, whose cost is
`rfl` at any env; the defect only appears once the cell is a call.

⇒ **the missing lemma, as a statement**:

    theorem costN?_env_congr (n : Nat) (aenv : ArrEnv) (e₁ e₂ : VarEnv) (c : Circ)
        (h : <c contains no env-reading node>) : c.costN? n e₁ aenv = c.costN? n e₂ aenv

`Circ.costN?` reads its `VarEnv` in exactly three arms (`GateLang.lean:1997`): `.Rz` (via
`k.eval env aenv`), `.ite` (the predicate) and the loop bounds.  ⚠ The hypothesis **cannot** be
`isGround` — §7b′ records that `isGround (elabAt … f env c)` is not computable at a SYMBOLIC width,
which is precisely where these rows live.  It has to be structural.  The alternative fix is to give
`gadder_cost` and the §1–§7 chain a second env parameter throughout; that is a wider edit and it
touches `CorpusArithResourceB`, another lane's file.

⚠ **FIVE KEYS OF SIX.**  `ops` is declared by every row here (as `addOps` / `ctrlOps` sums) and
`specCostOK` dispatches it to `True`.  Not proved, not claimed.

⚠ **THE COLUMN IS NOT WELDED TO `specSat`.**  `specCostOK` takes a BARE `Cost`, so a green column
says "the block accepts this cost, and the parse really prices it".  Each `<g>_cost` /
`<g>_specCostOK` pair is stated at the SAME `Cost` term so the weld is plumbing — but `specSat`
still has zero uses repo-wide.

⚠ **NOTHING HERE IS A STATE ROW.**  `Circ.cost?` walks the elaborated `Circ` directly: no
`toBaseCom`, no `Gate`, no basis action.  The `max(…)` headers these gadgets carry block
`specTriple`, and that is a different obligation in a different file. -/

/-! ## §12 THE AXIOM GATE -/

#print axioms gadder_cost_maG
#print axioms addCliff_app_eval
#print axioms ctrlCliff_app_eval
#print axioms maAddConst_cost
#print axioms maCondAdd_cost
#print axioms maSubConst_cost
#print axioms maModAddDirty_cost
#print axioms maFlagUncompute_cost
#print axioms maModAddConst_cost
#print axioms maCtrlModAddConst_cost
#print axioms maAddConst_specCostOK
#print axioms maCondAdd_specCostOK
#print axioms maSubConst_specCostOK
#print axioms maModAddDirty_specCostOK
#print axioms maFlagUncompute_specCostOK
#print axioms maModAddConst_specCostOK
#print axioms maCtrlModAddConst_specCostOK
#print axioms cma_cost
#print axioms cma_specCostOK
#print axioms mr_cost
#print axioms mr_specCostOK
#print axioms maAddConst_refutes_a_wrong_clifford
#print axioms maCondAdd_refutes_a_wrong_clifford
#print axioms maSubConst_refutes_a_wrong_clifford
#print axioms maModAddDirty_refutes_a_wrong_clifford
#print axioms maFlagUncompute_refutes_a_wrong_clifford
#print axioms maModAddConst_refutes_a_wrong_clifford
#print axioms maCtrlModAddConst_refutes_a_wrong_clifford
#print axioms cma_refutes_the_old_clifford_at_six_A
#print axioms cma_refutes_the_old_clifford_at_six_B
#print axioms mr_refutes_the_old_clifford_at_six_A
#print axioms mr_refutes_the_old_clifford_at_six_B

end FormalRV.QParamSpec.CorpusArithResourceModAddChain
