import FormalRV.Shor.ProgramAdapters.SignedTransportArrDefect

/-!
# ⚠★★★★★★ THE REPAIR IS SMALLER THAN I SAID — the GExpr layer is ALREADY aenv-general

## ⚠ TWO CORRECTIONS TO MY OWN PREVIOUS ROUND

`SignedTransportArrDefect` defined `sigmaEvalA` and called threading `aenv` through `sigmaEval` an open
repair "not yet proved".  Searching before building would have shown both claims are wrong:

1. **`sigmaEvalA` DUPLICATES EXISTING INFRASTRUCTURE.**  The term
   `σ.map (fun p => (p.1, p.2.eval env aenv))` is already the right-hand side of
   `Contract/Instances/CircSyntax.lean:609`'s `CircIR.eval_subst`, and `CircSubst.lean:149`'s `sigmaEval_eq_of_arrFree` is
   EXACTLY the bridge lemma I was about to prove.  §1 reuses them.

2. **THE GExpr LAYER OF THE REPAIR IS DONE, NOT TO-DO.**  `eval_subst` carries NO `arrSyms`
   hypothesis:

       (e.subst σ).eval env aenv = e.eval ((σ.map (fun p => (p.1, p.2.eval env aenv))) ++ env) aenv

   That IS the aenv-aware substitution theorem, already proved for every `GExpr` including `.idx`.

⇒ the outstanding work is NOT "re-prove `toBaseCom_substE`".  It is only the CIRC-level lift, and
within that only the loop cases, whose bookkeeping (`sigmaEval_cons`, the `filter` stability arguments)
is stated for `sigmaEval` rather than for the aenv-aware map.  §4 states that precisely.

## What §2-§3 establish

The REPAIRED statement — transport phrased with the aenv-aware map — is ALREADY A THEOREM wherever
`arrCheck` holds (§2).  So `sigmaEvalA` is a strict EXTENSION: adopting it costs nothing on the 51
covered sites and is the only phrasing under which the 12 `.idx` sites could ever be true.

⚠ It does NOT make the 12 sites true yet.  §2 still carries `harr`; removing it is the whole job.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTransportArr

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComCongr
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. ⚠ THE DUPLICATION, CORRECTED -/

/-- **⚠★★★★★ `sigmaEvalA` WAS A DUPLICATE.**  It is definitionally the map already used by
`eval_subst` (`CircSyntax.lean:609-611`) and by `sigmaEval_eq_of_arrFree` (`CircSubst.lean:149-151`).

Recorded as an equation rather than deleted, so the previous round's theorems keep their meaning while
everything downstream reuses the repo's own term. -/
theorem sigmaEvalA_is_the_existing_map (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv) :
    sigmaEvalA σ env aenv = σ.map (fun p => (p.1, p.2.eval env aenv)) := rfl

/-- **★★★★★ AND THE BRIDGE LEMMA ALREADY EXISTED** — `CircSubst.sigmaEval_eq_of_arrFree`.

⚠ I was about to prove this from `gexpr_eval_congr`.  It IS proved from `gexpr_eval_congr`, in the
repo, already.  Re-exported here rather than restated. -/
theorem sigmaEvalA_eq_sigmaEval_of_arrFree (σ : List (String × GExpr)) (env : VarEnv)
    (aenv : ArrEnv) (harr : ∀ p ∈ σ, p.2.arrSyms = []) :
    sigmaEvalA σ env aenv = sigmaEval σ env :=
  FormalRV.Shor.ProgramAdapters.CircSubst.sigmaEval_eq_of_arrFree σ env aenv harr

/-! ## §2. ★★★★★★ THE REPAIRED STATEMENT IS ALREADY A THEOREM ON THE COVERED DOMAIN -/

/-- **★★★★★★ `toBaseCom_substE`, PHRASED WITH THE AENV-AWARE MAP.**

Same content as `CircBaseComCongr.toBaseCom_substE`, stated the way the repair needs.  Proved by
reusing the existing lemma plus §1's bridge — no induction re-run.

⇒ adopting `sigmaEvalA` is FREE on every site the current machinery already covers.  That is what makes
it an extension rather than a fork. -/
theorem toBaseCom_substE_A {dim : Nat} (aenv : ArrEnv) (c : Circ)
    (σ : List (String × GExpr)) (env : VarEnv) (off : Nat)
    (hav : AvoidsB σ (loopBinders c)) (harr : ∀ p ∈ σ, p.2.arrSyms = []) :
    (c.substE σ).toBaseCom aenv dim env off
      = c.toBaseCom aenv dim (sigmaEvalA σ env aenv ++ env) off := by
  rw [sigmaEvalA_eq_sigmaEval_of_arrFree σ env aenv harr]
  exact toBaseCom_substE aenv c σ env off hav harr

/-- **★★★★★ AND THE TRANSPORT IN THE REPAIRED PHRASING**, at a checked call site. -/
theorem transport_at_site_A {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d)
    (hav : AvoidsB (d.params.zip args) (loopBinders d.body))
    (harr : ∀ p ∈ d.params.zip args, p.2.arrSyms = []) :
    ((Circ.call name args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim (sigmaEvalA (d.params.zip args) env aenv ++ env) off := by
  rw [show (Circ.call name args MapExpr.idM).expand1 envD = d.body.substE (d.params.zip args) from by
        simp only [Circ.expand1, hd]]
  exact toBaseCom_substE_A aenv d.body (d.params.zip args) env off hav harr

/-! ## §3. ★ THE EXTENSION IS CONSERVATIVE AND THE COUNTEREXAMPLE STILL DISCRIMINATES -/

/-- **★ CONSERVATIVE**: at an `arrCheck`-passing substitution the two phrasings are literally equal, so
no covered site's statement changes. -/
theorem the_two_phrasings_agree_where_arrcheck_holds (σ : List (String × GExpr)) (env : VarEnv)
    (aenv : ArrEnv) (harr : ∀ p ∈ σ, p.2.arrSyms = []) :
    sigmaEvalA σ env aenv ++ env = sigmaEval σ env ++ env := by
  rw [sigmaEvalA_eq_sigmaEval_of_arrFree σ env aenv harr]

/-- **⚠★★★★★ AND THEY DISAGREE EXACTLY AT THE `.idx` ARGUMENTS** — the previous round's counterexample,
re-read as the statement that the extension is PROPER.  If the two phrasings never differed, adopting
`sigmaEvalA` could not close anything. -/
theorem the_extension_is_proper :
    sigmaEvalA idxArg [] populated ≠ sigmaEval idxArg [] := by
  intro h
  have : (5 : Nat) = 0 := congrArg (fun l => (l.head? ).elim 0 (fun p => p.2)) h
  omega

/-! ## §4. ⚠★★★★★★ THE REMAINING OBLIGATION, NAMED EXACTLY -/

/-- **⚠★★★★★★ WHAT IS LEFT IS THE LOOP BOOKKEEPING, NOT THE SUBSTITUTION THEORY.**

`toBaseCom_substE`'s gate cases go through `eval_subst_sigma`, which is `eval_subst` (already
aenv-general, NO `arrSyms`) composed with the bridge.  So dropping `harr` costs nothing there.

The cost is in the LOOP cases: they carry `AvoidsB.filter`, `stable_of_avoids` and `envEq_bind`
arguments phrased over `sigmaEval`, and each needs its aenv-aware analogue.

⇒ the remaining work is bounded and named: aenv-aware versions of the `sigmaEval` loop lemmas, then one
re-run of the `toBaseCom_substE` induction with `harr` deleted.  That is a much smaller and better
understood task than "re-prove the substitution theory", which is how I described it last round.

The theorem below is the fact that makes this true — the GExpr-level lemma needs no `arrSyms`. -/
theorem the_gexpr_layer_needs_no_arrsyms (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv)
    (e : GExpr) :
    (e.subst σ).eval env aenv = e.eval (sigmaEvalA σ env aenv ++ env) aenv :=
  FormalRV.Contract.CircIR.eval_subst σ env aenv e

/-- **★ AND IT HOLDS FOR AN `.idx` EXPRESSION** — the very case `arrCheck` excludes, so the general
lemma really does cover the 12 sites' argument shape at the `GExpr` layer. -/
theorem the_gexpr_layer_covers_idx (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv)
    (n : String) (i : GExpr) :
    ((GExpr.idx n i).subst σ).eval env aenv
      = (GExpr.idx n i).eval (sigmaEvalA σ env aenv ++ env) aenv :=
  the_gexpr_layer_needs_no_arrsyms σ env aenv (GExpr.idx n i)

/-- **⚠ AND THE CIRC-LEVEL LIFT IS STILL GATED** — `toBaseCom_substE_A` above still takes `harr`.
Stated so §4's good news is not read as the 12 sites being closed. -/
theorem the_twelve_sites_are_still_open :
    (GExpr.idx "Pm1" (.var "i")).arrSyms ≠ [] := by simp [GExpr.arrSyms]

#verify_clean sigmaEvalA_is_the_existing_map
#verify_clean sigmaEvalA_eq_sigmaEval_of_arrFree
#verify_clean toBaseCom_substE_A
#verify_clean transport_at_site_A
#verify_clean the_two_phrasings_agree_where_arrcheck_holds
#verify_clean the_extension_is_proper
#verify_clean the_gexpr_layer_needs_no_arrsyms
#verify_clean the_gexpr_layer_covers_idx
#verify_clean the_twelve_sites_are_still_open

end FormalRV.Shor.ProgramAdapters.SignedTransportArr
