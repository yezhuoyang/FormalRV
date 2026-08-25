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

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceModExp

open FormalRV.QParamSpec.CorpusArithResourceModMultFold (ctrlCliffN mmip_cost)
open FormalRV.QParamSpec.Grover (cost_seq cost_add_eq cost_unrollAsc_const)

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

#print axioms maRevRegSwap_cost
#print axioms mxModMultShor_cost

end FormalRV.QParamSpec.CorpusArithResourceModExp
