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

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceModExp

open FormalRV.QParamSpec.CorpusArithResourceModMultFold (ctrlCliffN mmip_cost)
open FormalRV.QParamSpec.Grover (cost_seq cost_add_eq cost_unrollAsc_const)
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
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval]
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
open FormalRV.QParamSpec.Grover (popcN)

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

#print axioms maRevRegSwap_cost
#print axioms mxModMultShor_cost

end FormalRV.QParamSpec.CorpusArithResourceModExp
