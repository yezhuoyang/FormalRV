/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceModExp — ★★★★★
  **`FormalRV/Arithmetic/ModExp/modexp.prog`, BOUND — AND `mxModMultShor` PRICED.**

  ★ WHAT THIS FILE IS.  `mxModMultShor` is one of the campaign's three REFUTED rows: its declared
  block agrees with the circuit at ZERO points.  This file binds `modexp.prog`, proves
  `maRevRegSwap`'s missing cost lemma, and prices the whole row through `Circ.cost?` at abstract
  parameters — which is the half of the repair that needed the `use`-transport.

  ⚠⚠ **THE `.prog` LINE IS NOT EDITED HERE, AND THAT IS DELIBERATE.**  The measurement is complete
  (three points plus a held-out fourth, in `HANDOFF_RESOURCE.md` §0) and the repaired line is
  written out there, but the SPEC side needs one generalisation first — see §4.  Replacing a
  known-wrong line with an unproved one is what `§6 THE STANDARD` forbids, so the row stays REFUTED
  and this file supplies the priced parse it will be repaired against.

  ## ★ THE COST SIDE TRANSPORTS FOR FREE; THE SPEC SIDE DOES NOT

  `modexp.prog` opens `use ../ModularAdder/gidney_modadd.prog`, so `elabAt` over the two GADGET
  envs is defeq and `CorpusArithResourceModMultFold.mmip_cost` — already general in its argument
  expressions — is cited verbatim.

  ⚠⚠ The DEF env is a different story, and it is the finding worth carrying: `modexp.prog` declares
  ONE `define` of its own (`revN`, `:12`), so `mxGD` differs from `maGD` **as a list** and the
  `rfl` transport that works everywhere else in this campaign fails for the SPEC side.  The symptom
  (a Σ bridge that will not apply) looks nothing like the cause (an extra `define` at the top of an
  unrelated part of the file).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceModMultFold
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceModExp

open FormalRV.QParamSpec.CorpusArithResourceModMultFold (ctrlCliffN mmip_cost)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq cost_unrollAsc_const)
open FormalRV.QParamSpec.CorpusArithResourceB (evalF_lin_sub)

/-! ## §1 THE FILE, AS A PARSE — the first binding of `modexp.prog` in Lean -/

prog_env mxG from "FormalRV/Arithmetic/ModExp/modexp.prog"
qparmspec_defs mxGD from "FormalRV/Arithmetic/ModExp/modexp.prog"

/-- ⚠ ANTI-DRIFT: the file's gadget count, pinned. -/
theorem mxG_is_the_file : mxG.length = 32 := rfl

/-! ## §2 ★★★★★ `maRevRegSwap` — a cost lemma that existed NOWHERE

★ `gidney_modadd.prog:349` is `for 0 ≤ k < n:` over THREE `CX`s (the textbook three-CNOT swap), so
its clifford is `3n` and the rule is `cost_unrollAsc_const`.  ⚠ It had no cost lemma anywhere in
the tree — `mxModMultShor` is the first row that needs one, which is why a REFUTED row can hide a
missing lemma two levels down. -/

/-- the swap cell, after parameter substitution.  ⚠ THREE statements, right-nested. -/
abbrev revCell (N OA OB : Nat) : Circ :=
  Circ.seq
    (Circ.CX (GExpr.add (GExpr.lit OA) (GExpr.var "k"))
      (GExpr.add (GExpr.lit OB)
        (GExpr.sub (GExpr.sub (GExpr.lit N) (GExpr.lit 1)) (GExpr.var "k"))))
    (Circ.seq
      (Circ.CX (GExpr.add (GExpr.lit OB)
          (GExpr.sub (GExpr.sub (GExpr.lit N) (GExpr.lit 1)) (GExpr.var "k")))
        (GExpr.add (GExpr.lit OA) (GExpr.var "k")))
      (Circ.CX (GExpr.add (GExpr.lit OA) (GExpr.var "k"))
        (GExpr.add (GExpr.lit OB)
          (GExpr.sub (GExpr.sub (GExpr.lit N) (GExpr.lit 1)) (GExpr.var "k")))))

/-- ★★★★★ **`maRevRegSwap` COSTS `3n` CLIFFORD**, at abstract width and abstract offsets.
    ⚠ Stated in GENERAL offset EXPRESSIONS: `mxModMultShor` passes `(3*bits) + 5`, and a
    literal-only lemma could not be cited there. -/
theorem maRevRegSwap_cost (F : Nat) (env : VarEnv) (nE oaE obE : GExpr) :
    Circ.cost? env [] (elabAt mxG [] (F+5) env
        (Circ.call "maRevRegSwap" [nE, oaE, obE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3 * (nE.eval env []), rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt mxG [] (F+3) (("k", 0+k) :: env)
        (revCell (nE.eval env []) (oaE.eval env []) (obE.eval env [])))
      (nE.eval env [])).costN? 0 env [] = _
  rw [cost_unrollAsc_const env [] 0 ({ cliff := 3 } : Cost) (fun _ => rfl) (nE.eval env [])]
  simp [Nat.mul_comm]

/-! ## §3 ★★★★★★ `mxModMultShor`, PRICED — `swap ⨾ maModMultInPlace ⨾ swap`

⚠ THE ROW IS STATED AT `bits = m + 1`.  That is `mmip_cost`'s own shape and it is the row's own
`requires 1 ≤ bits`; writing it at a free `bits` would drag a `Nat`-monus cast through every
popcount.  Same trick that unlocked the parametric cascades elsewhere in this campaign. -/

theorem mxModMultShor_cost (F m Nv av ainvv mbv : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt mxG [] (F+36) env
        (Circ.call "mxModMultShor"
          [GExpr.lit (m+1), GExpr.lit Nv, GExpr.lit av, GExpr.lit ainvv, GExpr.lit mbv]
          MapExpr.idM))
      = some { t := mbv * (70 * (m + 2) + 14) + 0 + mbv * (70 * (m + 2) + 14),
               toff := mbv * (10 * (m + 2) + 2) + 0 + mbv * (10 * (m + 2) + 2),
               cliff := 3 * mbv
                 + ((∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv))
                     + 3 * mbv
                     + (∑ k ∈ Finset.range mbv,
                          ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ k) % Nv))
                   + 3 * mbv),
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt mxG [] (F+34) env (Circ.call "maRevRegSwap"
        [GExpr.lit mbv, GExpr.lit 0,
         GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit (m+1))) (GExpr.lit 5)] MapExpr.idM))
      (Circ.seq
        (elabAt mxG [] (F+33) env (Circ.call "maModMultInPlace"
          [GExpr.lit (m+1), GExpr.lit Nv, GExpr.lit av, GExpr.lit ainvv, GExpr.lit mbv]
          MapExpr.idM))
        (elabAt mxG [] (F+33) env (Circ.call "maRevRegSwap"
          [GExpr.lit mbv, GExpr.lit 0,
           GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit (m+1))) (GExpr.lit 5)]
          MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (maRevRegSwap_cost (F+29) env (GExpr.lit mbv) (GExpr.lit 0)
      (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit (m+1))) (GExpr.lit 5)))
    (cost_seq
      (mmip_cost F m Nv av ainvv mbv (GExpr.lit (m+1)) (GExpr.lit Nv) (GExpr.lit av)
        (GExpr.lit ainvv) (GExpr.lit mbv) env rfl rfl rfl rfl rfl)
      (maRevRegSwap_cost (F+28) env (GExpr.lit mbv) (GExpr.lit 0)
        (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit (m+1))) (GExpr.lit 5))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

/-! ## §4 ⚠⚠⚠ WHAT IS STILL OWED, AND IT IS ONE GENERALISATION

★ §3 is the priced parse the repair will be checked against.  The `.prog` line is still the OLD,
REFUTED one — measured wrong at four points (see `HANDOFF_RESOURCE.md` §0 for the table and the
repaired text) — and it is NOT edited here on purpose.

**OWED — the spec side.**  `modexp.prog` declares `revN`, so `mxGD ≠ maGD` as a list and the Σ
bridge `CorpusArithResourceModMultFold.ctrlCliff_fold_eval` (`:260`), which is pinned at `maGD`,
does not apply.  ★ THE FIX IS THE PATTERN THIS SESSION USED FIVE TIMES: generalise that bridge and
the two peels below it — `ctrlCliff_app_eval` (`CorpusArithResourceModAddChain:136`) and
`addCliff_app_eval` (`:101`) — over the `DefEnv`, taking the `ctrlCliff` / `addCliff` lookups as
hypotheses.  ⚠ The bottom of the chain needs NOTHING new: `popc_app_eval` can be replaced by
`CorpusArithResourceCuccaro.popc_value_gen`, which is already `DefEnv`-general.

With that, both `modexp` rows are `mmip_specCostOK`'s proof with `3 * multBits` replaced by
`9 * multBits` — `3` from `maMultTargetSwap` plus `6` from the two swaps §2 now prices.

⚠ `mxModMultFamily` is `mxModMultShor` at the SQUARED constants, so it needs the same bridge plus a
value chain for `(a^(2^i)) % N`.  **Its declared line has no `i` in it at all, and the cost MOVES
with `i`** — measured `cliff = 1624` at `i = 0` and `1606` at `i = 1` and `i = 2`
(`bits,N,a,ainv,multBits = 4,13,5,8,4`).  ★ Note `i = 1` and `i = 2` AGREE, so a sweep that tried
only those two would have passed the row: two agreeing points are one point. -/


/-! ## §5 ★★★★★★ THE FOLD BRIDGE, GENERALISED OVER THE `DefEnv`

⚠⚠ **THIS IS THE STEP §4 SAID WAS OWED.**  `ctrlCliff_fold_eval` and the two peels beneath it are
pinned at `maGD`, and `modexp.prog`'s extra `define` puts `mxGD` out of reach of them.  The three
lemmas below are the same derivations with the `DefEnv` and its lookups abstracted — the pattern
this campaign has now used six times, and the same one that let `v_mi_gen` serve `windowed.prog`.

★ THE BOTTOM OF THE CHAIN NEEDED NOTHING NEW.  `CorpusArithResourceCuccaro.popc_value_gen` was
already `DefEnv`-general, so only the `addCliff` and `ctrlCliff` peels had to be lifted.

⚠ CONSOLIDATION OWED (not done here, and deliberately): `CorpusArithResourceModAddChain`'s
`addCliff_app_eval` / `ctrlCliff_app_eval` and `CorpusArithResourceModMultFold`'s
`ctrlCliff_fold_eval` should become one-line INSTANCES of these three.  That is a three-line edit
to each, but both files sit UPSTREAM of this one, so doing it needs an import-graph move rather
than an edit — it is a refactor for whoever owns those lanes, not a change to smuggle in here. -/

open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody popc_value_gen)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN)

/-- `addCliff(n, c) = ((8 * n) - 6) + (2 * popc(n, c))`, read out of the parse. -/
abbrev addCliffBody : SExpr :=
  SExpr.add (SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 6))
    (SExpr.mul (SExpr.lit 2) (SExpr.app "popc" [SExpr.var "n", SExpr.var "c"]))

/-- `ctrlCliff(n, N, c)` — FIVE `addCliff`s and the flag `CX`.  ⚠ LEFT-nested. -/
abbrev ctrlCliffBody : SExpr :=
  SExpr.add
    (SExpr.add
      (SExpr.add
        (SExpr.add
          (SExpr.add (SExpr.app "addCliff" [SExpr.var "n", SExpr.var "c"])
            (SExpr.app "addCliff" [SExpr.var "n",
              SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.var "N")]))
          (SExpr.app "addCliff" [SExpr.var "n", SExpr.var "N"]))
        (SExpr.app "addCliff" [SExpr.var "n",
          SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.var "c")]))
      (SExpr.app "addCliff" [SExpr.var "n", SExpr.var "c"]))
    (SExpr.lit 1)

theorem mx_popc_lookup : mxGD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem mx_bit_lookup : mxGD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem mx_addCliff_lookup : mxGD.find? (fun p => p.1 == "addCliff")
    = some ("addCliff", { params := ["n","c"], body := addCliffBody }) := rfl

theorem mx_ctrlCliff_lookup : mxGD.find? (fun p => p.1 == "ctrlCliff")
    = some ("ctrlCliff", { params := ["n","N","c"], body := ctrlCliffBody }) := rfl

/-- §5.1 `addCliff(A, B)` as a value, over an ARBITRARY `DefEnv` that declares the three. -/
theorem addCliff_app_gen (de : DefEnv)
    (hlkA : de.find? (fun p => p.1 == "addCliff")
      = some ("addCliff", { params := ["n","c"], body := addCliffBody }))
    (hlkP : de.find? (fun p => p.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (A B : SExpr) (nv cv : Nat)
    (hA : SExpr.evalF de (F + 2) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF de (F + 2) c B = ((cv : ℕ) : ℂ))
    (h6 : 6 ≤ 8 * nv) :
    SExpr.evalF de (F + 3) c (SExpr.app "addCliff" [A, B])
      = (((8 * nv - 6) + 2 * popcN cv nv : ℕ) : ℂ) := by
  rw [evalF_app_any de (F + 2) c "addCliff" "addCliff" [A, B] _ hlkA]
  have hn' : (Ctx.lookupVar
      { c with vars := (["n", "c"].zip ([A, B].map (fun a => SExpr.evalF de (F + 2) c a)))
                        ++ c.vars } "n") = ((nv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hA]
  have hc' : (Ctx.lookupVar
      { c with vars := (["n", "c"].zip ([A, B].map (fun a => SExpr.evalF de (F + 2) c a)))
                        ++ c.vars } "c") = ((cv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hB]
  rw [evalF_add_any, evalF_lin_sub de (F + 2) _ 8 6 nv (8 * nv - 6) hn' (by omega),
      evalF_mul_any, evalF_lit_any,
      popc_value_gen de hlkP hlkB F _ (SExpr.var "n") (SExpr.var "c") nv cv
        (by rw [evalF_var_any]; exact hn') (by rw [evalF_var_any]; exact hc')]
  push_cast
  ring

/-- §5.2 `ctrlCliff(A, BN, BC)` as a value, over an arbitrary `DefEnv`. -/
theorem ctrlCliff_app_gen (de : DefEnv)
    (hlkC : de.find? (fun p => p.1 == "ctrlCliff")
      = some ("ctrlCliff", { params := ["n","N","c"], body := ctrlCliffBody }))
    (hlkA : de.find? (fun p => p.1 == "addCliff")
      = some ("addCliff", { params := ["n","c"], body := addCliffBody }))
    (hlkP : de.find? (fun p => p.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (A BN BC : SExpr) (nv Nv cv : Nat)
    (hA : SExpr.evalF de (F + 3) c A = ((nv : ℕ) : ℂ))
    (hN : SExpr.evalF de (F + 3) c BN = ((Nv : ℕ) : ℂ))
    (hC : SExpr.evalF de (F + 3) c BC = ((cv : ℕ) : ℂ))
    (h6 : 6 ≤ 8 * nv) (hN2 : Nv ≤ 2 ^ nv) (hc2 : cv ≤ 2 ^ nv) :
    SExpr.evalF de (F + 4) c (SExpr.app "ctrlCliff" [A, BN, BC])
      = ((5 * (8 * nv - 6) + 1
          + 2 * (2 * popcN cv nv + popcN (2 ^ nv - Nv) nv + popcN Nv nv
                 + popcN (2 ^ nv - cv) nv) : ℕ) : ℂ) := by
  rw [evalF_app_any de (F + 3) c "ctrlCliff" "ctrlCliff" [A, BN, BC] _ hlkC]
  have hn' : (Ctx.lookupVar
      { c with vars := (["n", "N", "c"].zip
                          ([A, BN, BC].map (fun a => SExpr.evalF de (F + 3) c a)))
                        ++ c.vars } "n") = ((nv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hA]
  have hN' : (Ctx.lookupVar
      { c with vars := (["n", "N", "c"].zip
                          ([A, BN, BC].map (fun a => SExpr.evalF de (F + 3) c a)))
                        ++ c.vars } "N") = ((Nv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hN]
  have hc' : (Ctx.lookupVar
      { c with vars := (["n", "N", "c"].zip
                          ([A, BN, BC].map (fun a => SExpr.evalF de (F + 3) c a)))
                        ++ c.vars } "c") = ((cv : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, hC]
  have hps : ∀ (w : String) (xv : Nat), (Ctx.lookupVar
      { c with vars := (["n", "N", "c"].zip
                          ([A, BN, BC].map (fun a => SExpr.evalF de (F + 3) c a)))
                        ++ c.vars } w) = ((xv : ℕ) : ℂ) → xv ≤ 2 ^ nv →
      SExpr.evalF de (F + 2)
        { c with vars := (["n", "N", "c"].zip
                            ([A, BN, BC].map (fun a => SExpr.evalF de (F + 3) c a)))
                          ++ c.vars }
        (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.var w))
        = (((2 ^ nv - xv : ℕ)) : ℂ) := by
    intro w xv hw hle
    exact valN_sub de (F + 2) _ _ _ (2 ^ nv) xv
      (valN_pow de (F + 2) _ _ _ 2 nv (evalF_lit_any _ _ _ 2)
        (by rw [evalF_var_any]; exact hn'))
      (by rw [evalF_var_any]; exact hw) hle
  simp only [evalF_add_any]
  rw [addCliff_app_gen de hlkA hlkP hlkB F _ (SExpr.var "n") (SExpr.var "c") nv cv
        (by rw [evalF_var_any]; exact hn') (by rw [evalF_var_any]; exact hc') h6,
      addCliff_app_gen de hlkA hlkP hlkB F _ (SExpr.var "n")
        (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.var "N")) nv (2 ^ nv - Nv)
        (by rw [evalF_var_any]; exact hn') (hps "N" Nv hN' hN2) h6,
      addCliff_app_gen de hlkA hlkP hlkB F _ (SExpr.var "n") (SExpr.var "N") nv Nv
        (by rw [evalF_var_any]; exact hn') (by rw [evalF_var_any]; exact hN') h6,
      addCliff_app_gen de hlkA hlkP hlkB F _ (SExpr.var "n")
        (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.var "c")) nv (2 ^ nv - cv)
        (by rw [evalF_var_any]; exact hn') (hps "c" cv hc' hc2) h6,
      evalF_lit_any]
  push_cast
  ring

#print axioms addCliff_app_gen
#print axioms ctrlCliff_app_gen


/-! ## §6 ★★★★★★ THE FOLD Σ, GENERALISED — and then the ROW

★ `ctrlCliffFold` is a pure `SExpr` constructor and carries no `DefEnv`, so only the EVALUATION had
to be lifted. -/

open FormalRV.QParamSpec.CorpusArithResourceModMultFold
  (ctrlCliffFold ctrlOpsFold coMul toN_natCast_mmf lookupVar_withVar_ne)

theorem ctrlCliff_fold_gen (de : DefEnv)
    (hlkC : de.find? (fun p => p.1 == "ctrlCliff")
      = some ("ctrlCliff", { params := ["n","N","c"], body := ctrlCliffBody }))
    (hlkA : de.find? (fun p => p.1 == "addCliff")
      = some ("addCliff", { params := ["n","c"], body := addCliffBody }))
    (hlkP : de.find? (fun p => p.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (CE : SExpr) (m Nv av mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hCE : ∀ j : Nat, SExpr.evalF de (F + 3) (c.withVar "k" ((j : ℕ) : ℂ)) CE
      = ((av : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2)) :
    SExpr.evalF de (F + 4) c (ctrlCliffFold CE)
      = ((((List.range mbv).map (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))).sum : ℕ) : ℂ) := by
  refine evalF_sum_nat de (F + 4) c "k" (SExpr.var "multBits") _ mbv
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
  exact ctrlCliff_app_gen de hlkC hlkA hlkP hlkB F (c.withVar "k" ((j : ℕ) : ℂ))
    (SExpr.add (SExpr.var "bits") (SExpr.lit 1)) (SExpr.var "N")
    (SExpr.mod (SExpr.mul CE (SExpr.pow (SExpr.lit 2) (SExpr.var "k"))) (SExpr.var "N"))
    (m + 2) Nv ((av * 2 ^ j) % Nv)
    (by rw [evalF_add_nat de (F+3) _ _ _ (m+1) 1 (by rw [evalF_var_any]; exact hb')
              (evalF_lit_any _ _ _ 1)])
    (by rw [evalF_var_any]; exact hN')
    (evalF_mod_nat de (F+3) _ _ _ (av * 2 ^ j) Nv hN0
      (evalF_mul_nat de (F+3) _ _ _ av (2 ^ j) (hCE j)
        (evalF_pow_two_var de (F+3) _ "k" j hk'))
      (by rw [evalF_var_any]; exact hN'))
    (by omega) hN2 hmod

/-! ## §7 ★★★★★★ `mxModMultShor` — THE `.prog` LINE IS REPAIRED, AND THE COLUMN CLOSES

⚠⚠⚠ **THE OLD LINE WAS REFUTED AND IS EDITED.**  It read
`toffoli: 20 * multBits * (bits + 1)`, `t: 140 * multBits * (bits + 1)` and
`clifford: (2 * multBits * ((40 * (bits + 1)) + 3)) + (9 * multBits)`.

★ THE `+ (9 * multBits)` WAS ALREADY RIGHT — `3·multBits` from `maMultTargetSwap` plus `6·multBits`
from the two `maRevRegSwap`s §2 prices.  What was wrong is everything else: `20·multBits·(bits+1)`
and `140·multBits·(bits+1)` DROPPED the `+2` and `+14` per unit (the two unpriced `CCX`s,
`2·multBits` times over), and the skeleton `2·multBits·((40·(bits+1))+3)` replaced the callee's TWO
Σs — which run at DIFFERENT constants and therefore have different popcounts.

★ MEASURED at three points and confirmed at a HELD-OUT FOURTH before the edit; old wrong on all
three keys at all four points.  §7.3 re-refutes it. -/

qparmspec_def rMXS from "FormalRV/Arithmetic/ModExp/modexp.prog" for "mxModMultShor"

theorem mxModMultShor_resource_is_the_parse :
    rMXS.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))
            (SExpr.add (SExpr.mul (SExpr.lit 10)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 2))),
         (ResKey.t, SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))
            (SExpr.add (SExpr.mul (SExpr.lit 70)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 14))),
         (ResKey.clifford, SExpr.add
            (SExpr.add (ctrlCliffFold (SExpr.var "a"))
              (SExpr.mul (SExpr.lit 9) (SExpr.var "multBits")))
            (ctrlCliffFold coMul)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add
            (SExpr.add (ctrlOpsFold (SExpr.var "a"))
              (SExpr.mul (SExpr.lit 9) (SExpr.var "multBits")))
            (ctrlOpsFold coMul))] := rfl

theorem mxModMultShor_resource_is_not_empty : rMXS.resource ≠ [] := by
  rw [mxModMultShor_resource_is_the_parse]; simp

/-- §7.1 the priced parse, NORMALISED to the shape the `.prog` line declares. -/
theorem mxModMultShor_cost' (F m Nv av ainvv mbv : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt mxG [] (F+36) env
        (Circ.call "mxModMultShor"
          [GExpr.lit (m+1), GExpr.lit Nv, GExpr.lit av, GExpr.lit ainvv, GExpr.lit mbv]
          MapExpr.idM))
      = some { t := 2 * mbv * (70 * (m + 2) + 14), toff := 2 * mbv * (10 * (m + 2) + 2),
               cliff := (∑ k ∈ Finset.range mbv, ctrlCliffN m Nv ((av * 2 ^ k) % Nv))
                          + 9 * mbv
                          + (∑ k ∈ Finset.range mbv,
                               ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ k) % Nv)),
               rot := 0, meas := 0 } := by
  refine Eq.trans (mxModMultShor_cost F m Nv av ainvv mbv env) ?_
  simp only [Option.some.injEq, Cost.mk.injEq]
  -- ⚠ `ring`, not `omega`: `2*mbv * X` against `mbv*X + mbv*X` is a product of two VARIABLES,
  --   and omega returns a spurious counterexample rather than failing on the shape.
  and_intros <;> first | trivial | ring | omega

/-- §7.2 ★★★★★★ **THE COLUMN.** -/
theorem mxModMultShor_specCostOK (F : Nat) (c : Ctx) (m Nv av ainvv mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hai : c.lookupVar "ainv" = ((ainvv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hai0 : ainvv ≤ Nv) (hN2 : Nv ≤ 2 ^ (m + 2)) :
    specCostOK rMXS mxGD (F + 4) c
      { t := 2 * mbv * (70 * (m + 2) + 14), toff := 2 * mbv * (10 * (m + 2) + 2),
        cliff := (((List.range mbv).map (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))).sum)
                   + 9 * mbv
                   + (((List.range mbv).map
                        (fun j => ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ j) % Nv))).sum),
        rot := 0, meas := 0 } := by
  have hfa : SExpr.evalF mxGD (F + 4) c (ctrlCliffFold (SExpr.var "a"))
      = ((((List.range mbv).map (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))).sum : ℕ) : ℂ) :=
    ctrlCliff_fold_gen mxGD mx_ctrlCliff_lookup mx_addCliff_lookup mx_popc_lookup mx_bit_lookup
      F c (SExpr.var "a") m Nv av mbv hb hN hmb
      (fun j => by
        rw [evalF_var_any, lookupVar_withVar_ne c "k" "a" _ (by decide)]; exact ha)
      hN0 hN2
  have hfb : SExpr.evalF mxGD (F + 4) c (ctrlCliffFold coMul)
      = ((((List.range mbv).map
            (fun j => ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ j) % Nv))).sum : ℕ) : ℂ) :=
    ctrlCliff_fold_gen mxGD mx_ctrlCliff_lookup mx_addCliff_lookup mx_popc_lookup mx_bit_lookup
      F c coMul m Nv ((Nv - ainvv) % Nv) mbv hb hN hmb
      (fun j => by
        have hN'' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "N" = ((Nv : ℕ) : ℂ) := by
          rw [lookupVar_withVar_ne c "k" "N" _ (by decide)]; exact hN
        have hai'' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "ainv" = ((ainvv : ℕ) : ℂ) := by
          rw [lookupVar_withVar_ne c "k" "ainv" _ (by decide)]; exact hai
        exact valN_mod mxGD (F+3) _ _ _ (Nv - ainvv) Nv
          (valN_sub mxGD (F+3) _ _ _ Nv ainvv (valN_var _ _ _ _ _ hN'')
            (valN_var _ _ _ _ _ hai'') hai0)
          (valN_var _ _ _ _ _ hN'') hN0)
      hN0 hN2
  have hmb2 : SExpr.evalF mxGD (F + 4) c
      (SExpr.add (SExpr.var "bits") (SExpr.lit 1)) = (((m + 2 : Nat)) : ℂ) := by
    rw [evalF_add_nat mxGD (F+4) _ _ _ (m+1) 1 (by rw [evalF_var_any]; exact hb)
      (evalF_lit_any _ _ _ 1)]
  intro key val hmem
  rw [mxModMultShor_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * mbv * (10 * (m + 2) + 2))
      (valN_mul mxGD (F+4) c _ _ (2*mbv) (10*(m+2)+2)
        (valN_mul mxGD (F+4) c _ _ 2 mbv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb))
        (valN_add mxGD (F+4) c _ _ (10*(m+2)) 2
          (valN_mul mxGD (F+4) c _ _ 10 (m+2) (valN_lit _ _ _ _) hmb2) (valN_lit _ _ _ _)))
  · exact toI_of_natCast_eq (m := 2 * mbv * (70 * (m + 2) + 14))
      (valN_mul mxGD (F+4) c _ _ (2*mbv) (70*(m+2)+14)
        (valN_mul mxGD (F+4) c _ _ 2 mbv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb))
        (valN_add mxGD (F+4) c _ _ (70*(m+2)) 14
          (valN_mul mxGD (F+4) c _ _ 70 (m+2) (valN_lit _ _ _ _) hmb2) (valN_lit _ _ _ _)))
  · exact toI_of_natCast_eq
      (m := (((List.range mbv).map (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))).sum)
              + 9 * mbv
              + (((List.range mbv).map
                   (fun j => ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ j) % Nv))).sum))
      (valN_add mxGD (F+4) c _ _ _ _
        (valN_add mxGD (F+4) c _ _ _ (9*mbv) hfa
          (valN_mul mxGD (F+4) c _ _ 9 mbv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb)))
        hfb)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

/-! ### §7.3 ⚠⚠⚠ THE REGRESSION CONTROL — the OLD number is re-refused -/

/-- the OLD declared `toffoli`, as a function. -/
def oldToff (B MB : Nat) : Nat := 20 * MB * (B + 1)
/-- the OLD declared `clifford`, as a function. -/
def oldCliffMX (B MB : Nat) : Nat := 2 * MB * (40 * (B + 1) + 3) + 9 * MB

/-- ⚠⚠ THE OLD `toffoli` IS SHORT BY EXACTLY `2·multBits` — the two `CCX`s `maModMultInPlace`
    charges per unit and the old line dropped, once for every one of the `2·multBits` windows. -/
theorem old_toffoli_drops_two_per_window (B MB : Nat) :
    2 * MB * (10 * (B + 1) + 2) = oldToff B MB + 4 * MB := by
  simp only [oldToff]; ring

/-- ⚠ AND THE OLD NUMBERS ARE WRONG AT EVERY MEASURED POINT — three fitted plus the HELD-OUT
    fourth.  `(bits,N,a,ainv,multBits)` with the circuit's `(toff, cliff)`:
    `(2,3,2,2,2) → (128,450)`, `(4,13,5,8,4) → (416,1624)`, `(3,5,2,3,3) → (252,937)`,
    ★held-out `(5,17,3,6,5) → (620,2469)`. -/
theorem old_numbers_are_wrong_at_every_point :
    (oldToff 2 2, oldCliffMX 2 2) = (120, 510)
      ∧ (oldToff 4 4, oldCliffMX 4 4) = (400, 1660)
      ∧ (oldToff 3 3, oldCliffMX 3 3) = (240, 1005)
      ∧ (oldToff 5 5, oldCliffMX 5 5) = (600, 2475) := by decide

/-- ⚠⚠ AND THE COLUMN ITSELF REFUSES A WRONG `clifford` — the parsed block at the REPAIRED text. -/
theorem mxModMultShor_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv av ainvv mbv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hai : c.lookupVar "ainv" = ((ainvv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hai0 : ainvv ≤ Nv) (hN2 : Nv ≤ 2 ^ (m + 2))
    (k : Cost)
    (hk : k.cliff ≠ (((List.range mbv).map (fun j => ctrlCliffN m Nv ((av * 2 ^ j) % Nv))).sum)
            + 9 * mbv
            + (((List.range mbv).map
                 (fun j => ctrlCliffN m Nv (((Nv - ainvv) % Nv * 2 ^ j) % Nv))).sum)) :
    ¬ specCostOK rMXS mxGD (F + 4) c k := by
  intro h
  have hc := mxModMultShor_specCostOK F c m Nv av ainvv mbv hb hN ha hai hmb hN0 hai0 hN2
  have hmem : (ResKey.clifford, SExpr.add
      (SExpr.add (ctrlCliffFold (SExpr.var "a"))
        (SExpr.mul (SExpr.lit 9) (SExpr.var "multBits")))
      (ctrlCliffFold coMul)) ∈ rMXS.resource := by
    rw [mxModMultShor_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

#print axioms ctrlCliff_fold_gen
#print axioms mxModMultShor_specCostOK
#print axioms old_toffoli_drops_two_per_window
#print axioms mxModMultShor_refutes_a_wrong_clifford



/-! ## §8 ★★★★★★ `mxModMultFamily` — THE SAME REPAIR AT THE SQUARED CONSTANTS

⚠⚠⚠ **THIS ROW'S DEFECT WAS STRICTLY WORSE THAN §7's.**  It carried the SAME `i`-free expression —
but the gadget is `mxModMultShor` at `a^(2^i) % N`, so its Clifford count MOVES WITH `i` and no
`i`-free expression can be right.  MEASURED at `bits,N,a,ainv,multBits = 4,13,5,8,4`:
`cliff = 1624` at `i = 0`, `1606` at `i = 1` AND at `i = 2`.

★★ NOTE `i = 1` AND `i = 2` AGREE.  A sweep that tried only those two would have passed the row —
**two agreeing points are one point**, and it is `i = 0` that decides it.  §8.3 states that as a
theorem rather than leaving it in a margin. -/

/-- `a^(2^i) % N`, as the `.prog` writes it. -/
abbrev aSq : SExpr :=
  SExpr.mod (SExpr.pow (SExpr.var "a") (SExpr.pow (SExpr.lit 2) (SExpr.var "i"))) (SExpr.var "N")

/-- `ainv^(2^i) % N`. -/
abbrev aiSq : SExpr :=
  SExpr.mod (SExpr.pow (SExpr.var "ainv") (SExpr.pow (SExpr.lit 2) (SExpr.var "i")))
    (SExpr.var "N")

/-- `(N − (ainv^(2^i) % N)) % N` — the second multiplier, at the squared constant. -/
abbrev coMulSq : SExpr := SExpr.mod (SExpr.sub (SExpr.var "N") aiSq) (SExpr.var "N")

qparmspec_def rMXF from "FormalRV/Arithmetic/ModExp/modexp.prog" for "mxModMultFamily"

theorem mxModMultFamily_resource_is_the_parse :
    rMXF.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))
            (SExpr.add (SExpr.mul (SExpr.lit 10)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 2))),
         (ResKey.t, SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))
            (SExpr.add (SExpr.mul (SExpr.lit 70)
              (SExpr.add (SExpr.var "bits") (SExpr.lit 1))) (SExpr.lit 14))),
         (ResKey.clifford, SExpr.add
            (SExpr.add (ctrlCliffFold aSq)
              (SExpr.mul (SExpr.lit 9) (SExpr.var "multBits")))
            (ctrlCliffFold coMulSq)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add
            (SExpr.add (ctrlOpsFold aSq)
              (SExpr.mul (SExpr.lit 9) (SExpr.var "multBits")))
            (ctrlOpsFold coMulSq))] := rfl

theorem mxModMultFamily_resource_is_not_empty : rMXF.resource ≠ [] := by
  rw [mxModMultFamily_resource_is_the_parse]; simp

/-- §8.1 ★ THE ARGUMENT NORMALISATION.  `elab_call_idM` literalises, so at a fuel of the form
    `_ + 1` the body's `(a^(2^i)) % N` and the family's `GExpr.lit ((av^(2^iv)) % Nv)` become the
    same term.  ⚠ Same device as `walk_args_norm`; without it `isDefEq` would whnf the whole
    `mxModMultShor` expansion. -/
theorem famArgs_norm (F m Nv av ainvv mbv iv : Nat) (env : VarEnv) :
    elabAt mxG [] (F+1) env (Circ.call "mxModMultShor"
        [GExpr.lit (m+1), GExpr.lit Nv,
         GExpr.mod (GExpr.pow (GExpr.lit av) (GExpr.pow (GExpr.lit 2) (GExpr.lit iv)))
           (GExpr.lit Nv),
         GExpr.mod (GExpr.pow (GExpr.lit ainvv) (GExpr.pow (GExpr.lit 2) (GExpr.lit iv)))
           (GExpr.lit Nv),
         GExpr.lit mbv] MapExpr.idM)
      = elabAt mxG [] (F+1) env (Circ.call "mxModMultShor"
        [GExpr.lit (m+1), GExpr.lit Nv, GExpr.lit ((av ^ 2 ^ iv) % Nv),
         GExpr.lit ((ainvv ^ 2 ^ iv) % Nv), GExpr.lit mbv] MapExpr.idM) := rfl

/-- §8.2 ★★★★★ **THE PRICED PARSE.**  One call, at the squared constants. -/
theorem mxModMultFamily_cost (F m Nv av ainvv mbv iv : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt mxG [] (F+37) env
        (Circ.call "mxModMultFamily"
          [GExpr.lit (m+1), GExpr.lit Nv, GExpr.lit av, GExpr.lit ainvv, GExpr.lit mbv,
           GExpr.lit iv] MapExpr.idM))
      = some { t := 2 * mbv * (70 * (m + 2) + 14), toff := 2 * mbv * (10 * (m + 2) + 2),
               cliff := (∑ k ∈ Finset.range mbv,
                           ctrlCliffN m Nv (((av ^ 2 ^ iv) % Nv * 2 ^ k) % Nv))
                          + 9 * mbv
                          + (∑ k ∈ Finset.range mbv,
                               ctrlCliffN m Nv
                                 (((Nv - (ainvv ^ 2 ^ iv) % Nv) % Nv * 2 ^ k) % Nv)),
               rot := 0, meas := 0 } := by
  show Circ.cost? env [] (elabAt mxG [] (F+36) env
      (Circ.call "mxModMultShor"
        [GExpr.lit (m+1), GExpr.lit Nv,
         GExpr.mod (GExpr.pow (GExpr.lit av) (GExpr.pow (GExpr.lit 2) (GExpr.lit iv)))
           (GExpr.lit Nv),
         GExpr.mod (GExpr.pow (GExpr.lit ainvv) (GExpr.pow (GExpr.lit 2) (GExpr.lit iv)))
           (GExpr.lit Nv),
         GExpr.lit mbv] MapExpr.idM)) = _
  rw [famArgs_norm (F+35) m Nv av ainvv mbv iv env]
  exact mxModMultShor_cost' F m Nv ((av ^ 2 ^ iv) % Nv) ((ainvv ^ 2 ^ iv) % Nv) mbv env

/-- §8.3 ⚠⚠⚠ **THE STRUCTURAL REFUTATION — the old line had no `i` in it, and the cost moves.**
    ⚠ And `i = 1` and `i = 2` AGREE, so the pair that would have been sampled first proves nothing.
    It is `i = 0` against either of them that settles it. -/
theorem family_clifford_moves_with_i :
    ((∑ k ∈ Finset.range 4, ctrlCliffN 3 13 (((5 ^ 2 ^ 0) % 13 * 2 ^ k) % 13))
       + 9 * 4
       + (∑ k ∈ Finset.range 4,
            ctrlCliffN 3 13 (((13 - (8 ^ 2 ^ 0) % 13) % 13 * 2 ^ k) % 13)) = 1624)
      ∧ ((∑ k ∈ Finset.range 4, ctrlCliffN 3 13 (((5 ^ 2 ^ 1) % 13 * 2 ^ k) % 13))
           + 9 * 4
           + (∑ k ∈ Finset.range 4,
                ctrlCliffN 3 13 (((13 - (8 ^ 2 ^ 1) % 13) % 13 * 2 ^ k) % 13)) = 1606)
      ∧ ((∑ k ∈ Finset.range 4, ctrlCliffN 3 13 (((5 ^ 2 ^ 2) % 13 * 2 ^ k) % 13))
           + 9 * 4
           + (∑ k ∈ Finset.range 4,
                ctrlCliffN 3 13 (((13 - (8 ^ 2 ^ 2) % 13) % 13 * 2 ^ k) % 13)) = 1606) := by
  decide

/-- §8.4 the two squared constants as VALUES. -/
theorem v_aSq (F : Nat) (c : Ctx) (av Nv iv j : Nat)
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hi : c.lookupVar "i" = ((iv : ℕ) : ℂ)) (hN0 : 0 < Nv) :
    SExpr.evalF mxGD F (c.withVar "k" ((j : ℕ) : ℂ)) aSq
      = ((((av ^ 2 ^ iv) % Nv : Nat)) : ℂ) := by
  have ha' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "a" = ((av : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "a" _ (by decide)]; exact ha
  have hN' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "N" = ((Nv : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "N" _ (by decide)]; exact hN
  have hi' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "i" = ((iv : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "i" _ (by decide)]; exact hi
  exact valN_mod mxGD F _ _ _ (av ^ 2 ^ iv) Nv
    (valN_pow mxGD F _ _ _ av (2 ^ iv) (valN_var _ _ _ _ _ ha')
      (valN_pow mxGD F _ _ _ 2 iv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hi')))
    (valN_var _ _ _ _ _ hN') hN0

theorem v_coMulSq (F : Nat) (c : Ctx) (ainvv Nv iv j : Nat)
    (hai : c.lookupVar "ainv" = ((ainvv : ℕ) : ℂ)) (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (hi : c.lookupVar "i" = ((iv : ℕ) : ℂ)) (hN0 : 0 < Nv) :
    SExpr.evalF mxGD F (c.withVar "k" ((j : ℕ) : ℂ)) coMulSq
      = ((((Nv - (ainvv ^ 2 ^ iv) % Nv) % Nv : Nat)) : ℂ) := by
  have hai' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "ainv" = ((ainvv : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "ainv" _ (by decide)]; exact hai
  have hN' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "N" = ((Nv : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "N" _ (by decide)]; exact hN
  have hi' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "i" = ((iv : ℕ) : ℂ) := by
    rw [lookupVar_withVar_ne c "k" "i" _ (by decide)]; exact hi
  have hsq : SExpr.evalF mxGD F (c.withVar "k" ((j : ℕ) : ℂ)) aiSq
      = ((((ainvv ^ 2 ^ iv) % Nv : Nat)) : ℂ) :=
    valN_mod mxGD F _ _ _ (ainvv ^ 2 ^ iv) Nv
      (valN_pow mxGD F _ _ _ ainvv (2 ^ iv) (valN_var _ _ _ _ _ hai')
        (valN_pow mxGD F _ _ _ 2 iv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hi')))
      (valN_var _ _ _ _ _ hN') hN0
  exact valN_mod mxGD F _ _ _ (Nv - (ainvv ^ 2 ^ iv) % Nv) Nv
    (valN_sub mxGD F _ _ _ Nv ((ainvv ^ 2 ^ iv) % Nv) (valN_var _ _ _ _ _ hN') hsq
      (le_of_lt (Nat.mod_lt _ hN0)))
    (valN_var _ _ _ _ _ hN') hN0

/-- §8.5 ★★★★★★ **THE COLUMN.** -/
theorem mxModMultFamily_specCostOK (F : Nat) (c : Ctx) (m Nv av ainvv mbv iv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hai : c.lookupVar "ainv" = ((ainvv : ℕ) : ℂ))
    (hi : c.lookupVar "i" = ((iv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2)) :
    specCostOK rMXF mxGD (F + 4) c
      { t := 2 * mbv * (70 * (m + 2) + 14), toff := 2 * mbv * (10 * (m + 2) + 2),
        cliff := (((List.range mbv).map
                     (fun j => ctrlCliffN m Nv (((av ^ 2 ^ iv) % Nv * 2 ^ j) % Nv))).sum)
                   + 9 * mbv
                   + (((List.range mbv).map
                        (fun j => ctrlCliffN m Nv
                          (((Nv - (ainvv ^ 2 ^ iv) % Nv) % Nv * 2 ^ j) % Nv))).sum),
        rot := 0, meas := 0 } := by
  have hfa : SExpr.evalF mxGD (F + 4) c (ctrlCliffFold aSq)
      = ((((List.range mbv).map
            (fun j => ctrlCliffN m Nv (((av ^ 2 ^ iv) % Nv * 2 ^ j) % Nv))).sum : ℕ) : ℂ) :=
    ctrlCliff_fold_gen mxGD mx_ctrlCliff_lookup mx_addCliff_lookup mx_popc_lookup mx_bit_lookup
      F c aSq m Nv ((av ^ 2 ^ iv) % Nv) mbv hb hN hmb
      (fun j => v_aSq (F+3) c av Nv iv j ha hN hi hN0) hN0 hN2
  have hfb : SExpr.evalF mxGD (F + 4) c (ctrlCliffFold coMulSq)
      = ((((List.range mbv).map
            (fun j => ctrlCliffN m Nv
              (((Nv - (ainvv ^ 2 ^ iv) % Nv) % Nv * 2 ^ j) % Nv))).sum : ℕ) : ℂ) :=
    ctrlCliff_fold_gen mxGD mx_ctrlCliff_lookup mx_addCliff_lookup mx_popc_lookup mx_bit_lookup
      F c coMulSq m Nv ((Nv - (ainvv ^ 2 ^ iv) % Nv) % Nv) mbv hb hN hmb
      (fun j => v_coMulSq (F+3) c ainvv Nv iv j hai hN hi hN0) hN0 hN2
  have hmb2 : SExpr.evalF mxGD (F + 4) c
      (SExpr.add (SExpr.var "bits") (SExpr.lit 1)) = (((m + 2 : Nat)) : ℂ) := by
    rw [evalF_add_nat mxGD (F+4) _ _ _ (m+1) 1 (by rw [evalF_var_any]; exact hb)
      (evalF_lit_any _ _ _ 1)]
  intro key val hmem
  rw [mxModMultFamily_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * mbv * (10 * (m + 2) + 2))
      (valN_mul mxGD (F+4) c _ _ (2*mbv) (10*(m+2)+2)
        (valN_mul mxGD (F+4) c _ _ 2 mbv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb))
        (valN_add mxGD (F+4) c _ _ (10*(m+2)) 2
          (valN_mul mxGD (F+4) c _ _ 10 (m+2) (valN_lit _ _ _ _) hmb2) (valN_lit _ _ _ _)))
  · exact toI_of_natCast_eq (m := 2 * mbv * (70 * (m + 2) + 14))
      (valN_mul mxGD (F+4) c _ _ (2*mbv) (70*(m+2)+14)
        (valN_mul mxGD (F+4) c _ _ 2 mbv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb))
        (valN_add mxGD (F+4) c _ _ (70*(m+2)) 14
          (valN_mul mxGD (F+4) c _ _ 70 (m+2) (valN_lit _ _ _ _) hmb2) (valN_lit _ _ _ _)))
  · exact toI_of_natCast_eq
      (m := (((List.range mbv).map
                (fun j => ctrlCliffN m Nv (((av ^ 2 ^ iv) % Nv * 2 ^ j) % Nv))).sum)
              + 9 * mbv
              + (((List.range mbv).map
                   (fun j => ctrlCliffN m Nv
                     (((Nv - (ainvv ^ 2 ^ iv) % Nv) % Nv * 2 ^ j) % Nv))).sum))
      (valN_add mxGD (F+4) c _ _ _ _
        (valN_add mxGD (F+4) c _ _ _ (9*mbv) hfa
          (valN_mul mxGD (F+4) c _ _ 9 mbv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb)))
        hfb)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

theorem mxModMultFamily_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m Nv av ainvv mbv iv : Nat)
    (hb : c.lookupVar "bits" = (((m + 1) : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((Nv : ℕ) : ℂ))
    (ha : c.lookupVar "a" = ((av : ℕ) : ℂ))
    (hai : c.lookupVar "ainv" = ((ainvv : ℕ) : ℂ))
    (hi : c.lookupVar "i" = ((iv : ℕ) : ℂ))
    (hmb : c.lookupVar "multBits" = ((mbv : ℕ) : ℂ))
    (hN0 : 0 < Nv) (hN2 : Nv ≤ 2 ^ (m + 2))
    (k : Cost)
    (hk : k.cliff ≠ (((List.range mbv).map
                        (fun j => ctrlCliffN m Nv (((av ^ 2 ^ iv) % Nv * 2 ^ j) % Nv))).sum)
            + 9 * mbv
            + (((List.range mbv).map
                 (fun j => ctrlCliffN m Nv
                   (((Nv - (ainvv ^ 2 ^ iv) % Nv) % Nv * 2 ^ j) % Nv))).sum)) :
    ¬ specCostOK rMXF mxGD (F + 4) c k := by
  intro h
  have hc := mxModMultFamily_specCostOK F c m Nv av ainvv mbv iv hb hN ha hai hi hmb hN0 hN2
  have hmem : (ResKey.clifford, SExpr.add
      (SExpr.add (ctrlCliffFold aSq)
        (SExpr.mul (SExpr.lit 9) (SExpr.var "multBits")))
      (ctrlCliffFold coMulSq)) ∈ rMXF.resource := by
    rw [mxModMultFamily_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

#print axioms mxModMultFamily_cost
#print axioms family_clifford_moves_with_i
#print axioms mxModMultFamily_specCostOK
#print axioms mxModMultFamily_refutes_a_wrong_clifford


#print axioms maRevRegSwap_cost
#print axioms mxModMultShor_cost

end FormalRV.QParamSpec.CorpusArithResourceModExp
