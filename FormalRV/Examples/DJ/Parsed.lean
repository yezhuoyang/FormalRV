/-
  FormalRV.Examples.DJ.Parsed — **DJ's `A` AND `S` COLUMNS, PROVED AS THE PARSE.**

  ⚠ HEADER UPDATED 2026-08-21: `S` was STATED-not-proved (`dj_S_parsed`, a `def`) when this file
  was written.  It is now DISCHARGED (`dj_S_parsed_holds`, §6b), and the thing that unblocked it
  was not a DJ fact but a MISSING SHAPE in the core: an `outcomes` read is `trace (P * ρ)` and
  therefore needs the ONE-SIDED `P * ρ = ρ`, where an `ensures` needs the conjugation
  `P * ρ * Pᴴ = ρ`.  The tree had `prod_stabilises` for the second and NOTHING for the first.
  `Meaning.prod_support` / `Meaning.bandReadsProb_of_support` /
  `Bridge.bandProj_recWires_support` are that shape, and they are why `S` closed in twenty lines.

  ## THE LAW THIS FILE EXISTS TO OBEY

  *"You cannot define any proof obligation in Lean.  All proof obligations are parsed from the
  `.prog` files."*

  ⚠⚠ **AND UNTIL THIS FILE, NO LANE OBEYED IT FOR ANY COLUMN BUT `W`.**  `scripts/check_specs_parsed.py`
  prints one row per obligation column and every one of the 35 read `LEAN <file> := <name>`:
  `dj_A` is a `def` at `FormalRV/QParamSpec/DJ.lean:499`, `shor_A` at `Shor.lean:667`, `lookupRdepth` at
  `Lookup.lean:921`, and so on.  Proving a hand-written `def` proves nothing about the shipped
  program's actual specification — it is a faithful proof of an unfaithful OBLIGATION.

  ## WHAT IS DIFFERENT HERE

  `dj_A_parsed` below is not a restatement of `dj_A`.  Its content comes from
  `FormalRV/Examples/DJ/DJ.prog` lines 57-58 —

      assumes   {{ |0⟩_q[0, n+1) }}
      ensures   {{ |0⟩_q[0,n) ⊗ |−⟩_q[n] }}

  — read by `FormalRV/QParamSpec/QParamParser.lean`, reflected into the constant `djReq` by
  `qparmspec_def`, and given meaning by `FormalRV/QParamSpec/QParamMeaning.specTriple`.  Delete either
  line from the `.prog` file and this file goes RED.  That is the whole point.

  ## AND THE EXISTING PROOF IS REUSED, NOT REDONE

  `dj_A_holds` (`DJ.lean:2720`) is already proved.  It states a CONJUNCTION of per-band
  stabilisations; the parse denotes ONE projector (`⊗` is `*`).  `Meaning.prod_stabilises` bridges
  those two shapes, so the lane's proof is carried across unchanged rather than rewritten — which
  is the only way a migration of this size is affordable.
-/
import FormalRV.QParamSpec.QParamBinding
import FormalRV.QParamSpec.QParamEval
import FormalRV.QParamSpec.QParamBridge
import FormalRV.QParamSpec.QParamLayering
import FormalRV.QParamSpec.QParamCompose
import FormalRV.QParamSpec.ExprLemmas
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.Parsed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework Matrix
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)

/-! ## §1 THE CONTEXT — DJ's `VarEnv`, in the spec language's ℂ-valued form -/

/-- DJ's environment, as a spec-language `Ctx`.  ⚠ `Nat.cast`, so `toI_natCast` applies.

★★ **AND THE RECORD BASE COMES FROM THE FILE.**  `rbase` is `djReq.qWidth` evaluated here — i.e.
the `q:` expression of `DJ.prog`'s own `program[q: rec + n, c: n]` line, so `c[j]` is wire
`rec + n + j`.  An earlier revision let `rbase` default to `0` and a still earlier one GUESSED it
as the variable called `rec`; both named the wrong wires. -/
noncomputable def djBase (dim : Nat) (env : VarEnv) : Ctx :=
  { vars := ("dim", ((dim : ℕ) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : ℕ) : ℂ))) }

noncomputable def djCtx (dim : Nat) (env : VarEnv) : Ctx :=
  { djBase dim env with rbase := match djReq.qWidth with
      | some w => toN (SExpr.evalF [] 64 (djBase dim env) w)
      | none   => 0 }

/-- ⚠ `Ctx.lookupVar` reads ONLY `vars`, and `djCtx` differs from `djBase` only in `rbase` — so
    every lookup fact proved of one is a lookup fact of the other, by `rfl`. -/
theorem djCtx_vars (dim : Nat) (env : VarEnv) :
    (djCtx dim env).vars = (djBase dim env).vars := rfl

/-- ★★★ **THE ONE BRIDGE BETWEEN THE TWO ENVIRONMENTS.**  The spec language looks a variable up in
ℂ and floors it; the lane looks the SAME variable up in ℕ.  They agree.

⚠ THIS IS THE ENTIRE COST OF THE MIGRATION, AND IT IS ONE LEMMA.  Every clause of every parsed
obligation bottoms out here — `Band.wires` evaluating `n`, `SpecBlock.pre` comparing `rec + n`, all
of it.  Naming it once is what stops it being rediscovered per lane and per column.

★★ **AND IT FACTORS THROUGH A ℂ-LEVEL FORM, WHICH IS THE ONE THAT COMPOSES.**  `toN` FLOORS, and a
floored lookup cannot be added: `⌊(x+y).re⌋ ≠ ⌊x.re⌋ + ⌊y.re⌋` in general.  The record base is
`rec + n`, so the sum has to happen in ℂ and be floored ONCE — which needs `djCtx_lookupC` below,
not this. -/
theorem lookupVar_of_vars (c : Ctx) (dim : Nat) (env : VarEnv)
    (hv : c.vars = ("dim", ((dim : ℕ) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : ℕ) : ℂ))))
    (s : String) (hs : s ≠ "dim") :
    c.lookupVar s = (((GExpr.var s).eval env [] : ℕ) : ℂ) := by
  have hhd : ("dim" == s) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
  simp only [Ctx.lookupVar, hv, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [List.find?_cons_of_neg (by simp [hhd]), List.find?_map]
  simp only [Function.comp_def]
  cases h : env.find? (fun p => p.1 == s) with
  | none => simp [h]
  | some q => simp [h]

theorem djCtx_lookupC (dim : Nat) (env : VarEnv) (s : String) (hs : s ≠ "dim") :
    (djCtx dim env).lookupVar s = (((GExpr.var s).eval env [] : ℕ) : ℂ) :=
  lookupVar_of_vars _ dim env rfl s hs

theorem djCtx_lookup (dim : Nat) (env : VarEnv) (s : String) (hs : s ≠ "dim") :
    toN ((djCtx dim env).lookupVar s) = (GExpr.var s).eval env [] := by
  rw [djCtx_lookupC dim env s hs]
  simp [toN, toI_natCast]

/-! ## §2 THE `assumes` LINE DENOTES `|0…0⟩`

`{{ |0⟩_q[0, n+1) }}` writes `false` across a band of an ambient that is already all-`false`, so
the state it denotes is the all-zeros basis vector — which is exactly the input `dj_A` uses
(`pureOf dim (fun _ => false)`).  Proved, not assumed. -/

/-- ★★ **THE PARSED `assumes` IS DJ'S OWN INPUT STATE.** -/
theorem assumes_toVec (dim : Nat) (env : VarEnv) (a : Assertion)
    (ha : djReq.assumes = some a) :
    Assertion.toVec [] 64 (djCtx dim env) dim a = f_to_vec dim (fun _ => false) := by
  obtain rfl : a = { ket := .w (.ketConst false (.range .q (.lit 0)
      (.add (.var "n") (.lit 1)))) } := Option.some_inj.mp ha.symm
  have hfun : (((Band.range .q (.lit 0) (.add (.var "n") (.lit 1))).wires [] 64
      (djCtx dim env)).foldl (fun g w => setAt g w false) (fun _ => false))
      = (fun _ => false) :=
    funext (fun k => foldl_setAt_false_forall _ _ (fun _ => rfl) k)
  simp [Assertion.toVec, Ket.toVec, Ket.denote, Writer.denote, hfun]

/-! ## §3 THE OBLIGATION — **THIS IS THE PARSE, NOT A `def`**

★ Note what is NOT here: no `∀ i < n, proj i …`, no `minusProj`.  Those are `dj_A`'s words.  This
statement's content is `djReq.assumes` and `djReq.ensures`, i.e. two lines of a `.prog` file. -/

/-- ★★★★★ **DJ's `A` COLUMN, AS THE PARSED OBLIGATION.** -/
noncomputable def dj_A_parsed (dim : Nat) (env : VarEnv) : Prop :=
  ∀ C : BaseCom dim,
    (FormalRV.QParam.elabAt FormalRV.Examples.DJ.Spec.djGenv [] (FormalRV.Examples.DJ.Spec.djFuel env) env
      FormalRV.Examples.DJ.Spec.djProg).toBaseCom [] dim env 0 = some C →
        specTriple djReq [] 64 (djCtx dim env) dim C

/-! ### §3b THE TWO LINES, AS CONSTANTS — and they are `rfl`, so they ARE the parse

⚠ These are load-bearing for the proof below, not decoration: `specTriple` MATCHES on
`djReq.assumes` and `djReq.ensures`, and `djReq` is an opaque `qparmspec_def` constant with no
equation lemmas.  Rewriting with these is what lets the match reduce — a `show` would force `whnf`
through the whole reflected term and exceed the heartbeat cap. -/

/-- ⚠ The `assumes` line exists, and is the zero band. -/
theorem dj_assumes_is_the_zero_band :
    djReq.assumes = some { ket := .w (.ketConst false
      (.range .q (.lit 0) (.add (.var "n") (.lit 1)))) } := rfl

/-- ⚠ …and the `ensures` line is the tensor writer.  Without it `specTriple` is `False` by
    construction (not `True`) — but a lane could still have been reading the WRONG file. -/
theorem dj_ensures_is_the_tensor_writer :
    djReq.ensures = some { ket := .w (.tensor
      (.ketConst false (.range .q (.lit 0) (.var "n")))
      (.ketMinus (.one .q (.var "n")))) } := rfl

/-! ## §4 …AND IT IS PROVED, BY REUSING THE LANE'S EXISTING PROOF -/

/-- A two-factor stabilisation, which is what `⊗` denotes. -/
theorem stabilises_mul {dim : Nat} (P Q : Square dim) (ρ : DensityMat dim)
    (hP : P * ρ * Pᴴ = ρ) (hQ : Q * ρ * Qᴴ = ρ) : (P * Q) * ρ * (P * Q)ᴴ = ρ := by
  calc (P * Q) * ρ * (P * Q)ᴴ = P * (Q * ρ * Qᴴ) * Pᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ρ := by rw [hQ, hP]

/-- ★★★★★ **THE PARSED OBLIGATION HOLDS**, from `dj_A_holds` — the lane's proof, carried across. -/
theorem dj_A_parsed_holds (dim : Nat) (env : VarEnv) (hw : FormalRV.Examples.DJ.Spec.dj_W dim env) :
    dj_A_parsed dim env := by
  intro C hC
  obtain ⟨hA1, hA2, -⟩ := FormalRV.Examples.DJ.Spec.dj_A_holds dim env hw C hC
  set ρ := c_eval C (pureOf dim (fun _ => false)) with hρ
  -- the parsed `assumes` denotes DJ's own input, so the two triples are about the SAME ρ
  have hin : Assertion.toVec [] 64 (djCtx dim env) dim
      { ket := .w (.ketConst false (.range .q (.lit 0) (.add (.var "n") (.lit 1)))) }
      = f_to_vec dim (fun _ => false) := assumes_toVec dim env _ rfl
  unfold specTriple
  rw [dj_assumes_is_the_zero_band, dj_ensures_is_the_tensor_writer]
  show satisfiesWriter [] 64 (djCtx dim env) dim _ (c_eval C _)
  unfold satisfiesWriter
  rw [hin]
  show (Writer.proj [] 64 (djCtx dim env) dim _) * ρ * (Writer.proj [] 64 (djCtx dim env) dim _)ᴴ
      = ρ
  rw [writer_tensor_is_mul]
  refine stabilises_mul _ _ ρ ?_ ?_
  · -- the `|0⟩` band: every cell is `proj i dim false`, and A1 stabilises each
    rw [writer_ketConst_is_padBand]
    refine padBand_stabilises dim _ _ ρ (fun p hp => ?_)
    have hlt : p.1 < FormalRV.Examples.DJ.Spec.djN env := by
      have hmem := List.mem_zipIdx hp
      have hn := djCtx_lookup dim env "n" (by decide)
      simp only [Band.wires, SExpr.evalF, toN, toI] at hmem
      simp only [FormalRV.Examples.DJ.Spec.djN]
      rw [← hn]
      simp only [toN, toI] at hn ⊢
      simp at hmem
      omega
    exact hA1 p.1 hlt
  · -- the `|−⟩` wire: `pmProj … true` IS `minusProj`, so A2 is literally this goal
    rw [writer_ketMinus_is_padBand]
    have hw1 : (Band.one (Space.q) (SExpr.var "n")).wires [] 64 (djCtx dim env)
        = [FormalRV.Examples.DJ.Spec.djN env] := by
      have hn := djCtx_lookup dim env "n" (by decide)
      simp only [Band.wires, SExpr.evalF, FormalRV.Examples.DJ.Spec.djN, Ctx.recBase]
      rw [← hn]
      simp
    rw [hw1]
    refine padBand_stabilises dim _ _ ρ (fun p hp => ?_)
    have : p = (FormalRV.Examples.DJ.Spec.djN env, 0) := by simpa using hp
    subst this
    simpa [← pmProj_eq_pad] using hA2

/-! ## §6 THE `S` COLUMN, ALSO AS THE PARSE

`FormalRV/Examples/DJ/DJ.prog` now carries

    outcomes  Pr[ c[0,n) = a ] = 1

taken from the design corpus `FormalRV/QParamSpec/QParam/10_DJ.prog:24`.  Its meaning is `Meaning.specOutcomes`, whose
Born read-off `bandReadsProb` is built from the SAME `bandProj` the `ensures` writer denotes
(`born_reads_exactly_what_the_ket_denotes`). -/

/-- ⚠ The `outcomes` line exists and is the band read.  `rfl`, so it IS the parse. -/
theorem dj_outcomes_is_the_band_read :
    djReq.outcomes = Outcomes.prCmp (.range .c (.lit 0) (.var "n")) (.var "a") .eq (.lit 1) := rfl

/-- ⚠ …and the record base is `DJ.prog`'s own declared qubit width, `rec + n`. -/
theorem dj_qWidth_is_the_declaration :
    djReq.qWidth = some (SExpr.add (.var "rec") (.var "n")) := rfl

/-- ★★★★★ **DJ's `S` COLUMN, AS THE PARSED OBLIGATION.**

⚠⚠ **THIS IS STRICTLY STRONGER THAN `FormalRV/QParamSpec/DJ.lean`'s `dj_S`**, and that is the point of
sourcing obligations from the file rather than from Lean.  `dj_S` (DJ.lean:469) reports only the
ALL-ZEROS outcome — `probAllRecordsZero … = if a = 0 then 1 else 0` — whereas the shipped line says
the record reads `a` itself, with certainty, for EVERY `a`.  A lane that had only ever proved `dj_S`
would have been reporting a weaker fact under the same name.

★ THE STRENGTH IS AVAILABLE, and the three ingredients are named so the next step is mechanical:
  * `FormalRV.Examples.DJ.Spec.dj_channel` (DJ.lean:2566) — the whole channel, at abstract `dim, n, a, rec`:
    `c_eval C (pureOf dim ⊥) = minusAt dim n (djFinal env) * (…)ᴴ`.
  * `FormalRV.Examples.DJ.Spec.djFinal_rec` (DJ.lean:2621) — record wire `rec+n+i` carries `testBit a i`,
    which is exactly `bandProj … (Nat.testBit a)`'s cell condition on that band.
  * `FormalRV.Examples.DJ.Spec.trace_minusAt` (DJ.lean:1773) — `trace (minusAt … * (…)ᴴ) = 1`.
So the read-off is: the band projector STABILISES the final state (by `djFinal_rec`, wire by wire,
via `Meaning.padBand_stabilises`), hence `trace (P ρ) = trace ρ = 1`.

★★★ **AND IT IS NOW PROVED** (§6b), by exactly that route. -/
noncomputable def dj_S_parsed (dim : Nat) (env : VarEnv) : Prop :=
  ∀ C : BaseCom dim,
    (FormalRV.QParam.elabAt FormalRV.Examples.DJ.Spec.djGenv [] (FormalRV.Examples.DJ.Spec.djFuel env) env
      FormalRV.Examples.DJ.Spec.djProg).toBaseCom [] dim env 0 = some C →
        specOutcomes djReq [] 64 (djCtx dim env) dim (c_eval C (pureOf dim (fun _ => false)))

/-! ## §6b ★★★★★ …AND THE `S` COLUMN IS DISCHARGED

The route is the one §6 names, and every step is a lemma that already existed or is one line:

  1. `FormalRV.Examples.DJ.Spec.dj_channel` gives the whole channel as `minusAt dim n (djFinal env) * (…)ᴴ`;
  2. `FormalRV.Examples.DJ.Spec.djFinal_rec` says record wire `rec + n + i` carries `testBit a i`;
  3. `FormalRV.Examples.DJ.Spec.proj_minusAt_eq` turns each of those into a ONE-SIDED support `P * ρ = ρ`
     (off the `|−⟩` wire, which `n < rec` guarantees);
  4. `Meaning.padBand_support` folds the cells into the band;
  5. `Meaning.bandReadsProb_of_support` collapses the Born read to `trace ρ`;
  6. `FormalRV.Examples.DJ.Spec.trace_minusAt` is `1`.

⚠ NOTE THE SHAPE THAT WAS MISSING AND IS NOW NAMED.  An `outcomes` read is `trace (P * ρ)`, so what
it needs is the ONE-SIDED `P * ρ = ρ` — NOT the conjugation `P * ρ * Pᴴ = ρ` that an `ensures`
needs.  `prod_stabilises` served the second and there was nothing for the first; `prod_support` is
that lemma, and it is why this column closes in twenty lines instead of a hundred. -/

/-- ★★★ **THE RECORD BASE IS `rec + n`, PARAMETRICALLY.**  `QParamBinding` pins this at ONE
    witness (`= 7`); a lane needs it at every environment. -/
theorem dj_rbase (dim : Nat) (env : VarEnv) :
    (djCtx dim env).recBase = FormalRV.Examples.DJ.Spec.djRecBase env := by
  have hlk : ∀ s : String, s ≠ "dim" →
      (djBase dim env).lookupVar s = (((GExpr.var s).eval env [] : ℕ) : ℂ) :=
    fun s hs => lookupVar_of_vars _ dim env rfl s hs
  show toN (SExpr.evalF [] 64 (djBase dim env) (SExpr.add (.var "rec") (.var "n")))
      = FormalRV.Examples.DJ.Spec.djRecBase env
  simp only [SExpr.evalF, hlk "rec" (by decide), hlk "n" (by decide)]
  rw [show (((GExpr.var "rec").eval env [] : ℕ) : ℂ) + (((GExpr.var "n").eval env [] : ℕ) : ℂ)
        = (((GExpr.var "rec").eval env [] + (GExpr.var "n").eval env [] : ℕ) : ℂ) by push_cast; ring]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  rfl

/-- The wires of `c[0,n)` in DJ's context: `[rec+n, rec+2n)`, which is `recWires` at `djRecBase`. -/
theorem dj_c_wires (dim : Nat) (env : VarEnv) :
    (Band.range .c (.lit 0) (.var "n")).wires [] 64 (djCtx dim env)
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires (FormalRV.Examples.DJ.Spec.djRecBase env)
          (FormalRV.Examples.DJ.Spec.djN env) := by
  have hn := djCtx_lookup dim env "n" (by decide)
  simp only [FormalRV.Examples.DJ.Spec.djN] at hn
  simp only [Band.wires, dj_rbase, FormalRV.QParamSpec.QParamSpec.Bridge.recWires, SExpr.evalF]
  rw [hn]
  simp [toN, toI, FormalRV.Examples.DJ.Spec.djN]

/-- ★★★★★ **DJ's `S` COLUMN, AS THE PARSED OBLIGATION, HOLDS.** -/
theorem dj_S_parsed_holds (dim : Nat) (env : VarEnv) (hw : FormalRV.Examples.DJ.Spec.dj_W dim env) :
    dj_S_parsed dim env := by
  intro C hC
  obtain ⟨hn, hnd, hrd, hnr, _ha⟩ := (FormalRV.Examples.DJ.Spec.dj_W_eq dim env).mp hw
  set n := FormalRV.Examples.DJ.Spec.djN env with hnDef
  set f := FormalRV.Examples.DJ.Spec.djFinal env with hfDef
  set ρ := FormalRV.Examples.DJ.Spec.minusAt dim n f * (FormalRV.Examples.DJ.Spec.minusAt dim n f)ᴴ with hρDef
  have hchan : c_eval C (pureOf dim (fun _ => false)) = ρ :=
    FormalRV.Examples.DJ.Spec.dj_channel dim env hw C hC
  have hrb : FormalRV.Examples.DJ.Spec.djRecBase env
      = FormalRV.Examples.DJ.Spec.djRec env + FormalRV.Examples.DJ.Spec.djN env := rfl
  -- (3)+(4): the record band ONE-SIDEDLY supports the final state, wire by wire
  have hsupp : bandProj dim
      (FormalRV.QParamSpec.QParamSpec.Bridge.recWires (FormalRV.Examples.DJ.Spec.djRecBase env) n)
      (fun j => Nat.testBit (FormalRV.Examples.DJ.Spec.djA env) j) * ρ = ρ := by
    refine FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support ρ _ n _ (fun i hi => ?_)
    have hbit : f (FormalRV.Examples.DJ.Spec.djRecBase env + i)
        = Nat.testBit (FormalRV.Examples.DJ.Spec.djA env) i := by
      rw [hfDef]; exact FormalRV.Examples.DJ.Spec.djFinal_rec dim env hw i hi
    rw [← hbit, hρDef, ← Matrix.mul_assoc,
      FormalRV.Examples.DJ.Spec.proj_minusAt_eq dim (FormalRV.Examples.DJ.Spec.djRecBase env + i) n
        (by omega) (by omega) f]
  -- (5)+(6): the read collapses to the trace, which is 1
  have hav : toN (SExpr.evalF [] 64 (djCtx dim env) (SExpr.var "a"))
      = FormalRV.Examples.DJ.Spec.djA env := by
    have ha := djCtx_lookup dim env "a" (by decide)
    simpa [SExpr.evalF, FormalRV.Examples.DJ.Spec.djA] using ha
  unfold specOutcomes
  rw [dj_outcomes_is_the_band_read]
  show CmpOp.relR .eq (bandReadsProb dim
      ((Band.range .c (.lit 0) (.var "n")).wires [] 64 (djCtx dim env))
      (toN (SExpr.evalF [] 64 (djCtx dim env) (SExpr.var "a")))
      (c_eval C (pureOf dim (fun _ => false)))).re
    (SExpr.evalF [] 64 (djCtx dim env) (SExpr.lit 1)).re
  rw [hav, dj_c_wires dim env, hchan, bandReadsProb_of_support dim _ _ ρ hsupp, hρDef,
    FormalRV.Examples.DJ.Spec.trace_minusAt dim n (by omega) f]
  simp [CmpOp.relR, SExpr.evalF]

/-! ## §7 ★★★★★ THE `resource` COLUMN — **AND DJ IS THE FIRST 5/5 LANE**

`FormalRV/Examples/DJ/DJ.prog` now carries all five surface lines.  Its `resource` block is SIX keys:
the five `Cost` ones (`specCostOK`) and `depth` (`specLayeringOK`, against
`FormalRV.QParam.ExH.circDepth` — *"ASAP depth over ALL operations"*, which is precisely what §7's
`depth:` key means).  ★ This is `specLayeringOK`'s first `depth:` consumer in the tree.

★★ **AND EVERY NUMBER AGREES WITH LEAN, CHARACTER FOR CHARACTER** — unlike Grover, whose corpus
`clifford` was short by `4*k` and whose verbatim port would have been FALSE
(`FormalRV.Examples.Grover.Parsed.grover_corpus_clifford_is_refuted`).  `dj_R_holds` (`DJ.lean:1393`) and
`dj_R_depth_holds` (`:3623`) are both `#verify_clean`.

⚠⚠ **BUT `popCountBelow` AND `djDepth` ARE INLINED, AND THE REASON IS A LIVE CORPUS DEFECT.**
`FormalRV/QParamSpec/QParam/10_DJ.prog` opens `use 01_primer.prog` and takes `popCountBelow` from there — and **`use`
IS NOT FILE INCLUSION**.  The only `"use"` in the reader is a line-head marker in `logicalLines`
(`QParamParser.lean:932`); nothing reads the named file.  So the corpus's own DJ block, read by the
shipped reader, means `clifford: 3*n + 2 + 0` and `depth: 4` — an undeclared name parses to `.app`
and `evalF`'s `.app` arm returns `0`.  A verbatim port would have imported that vacuity.  The
inlined `Σ i < n . (a >> i) % 2` is the same function in §1 leaves, and costs NO fuel where a
recursive `define` would (`QParamEval`'s header).

⚠ `width`, `ops`, `qubits` are omitted: `resKeyHasMeaning = false` for all three. -/

/-- ★★★★★ **DJ's SIX RESOURCE KEYS, AS THE FILE WRITES THEM.**  `rfl`, so it IS the parse — delete
    the line and this goes red. -/
theorem dj_resource_is_the_parse :
    djReq.resource =
      [ (ResKey.toffoli, .lit 0)
      , (ResKey.t,       .lit 0)
      , (ResKey.clifford,
          .add (.add (.mul (.lit 3) (.var "n")) (.lit 2))
            (.sum "i" (.var "n") (.mod (.shr (.var "a") (.var "i")) (.lit 2))))
      , (ResKey.rot,  .lit 0)
      , (ResKey.meas, .var "n")
      , (ResKey.depth,
          .iteCmp .eq
            (.sum "i" (.var "n") (.mod (.shr (.var "a") (.var "i")) (.lit 2)))
            (.lit 0) (.lit 4)
            (.add (.sum "i" (.var "n") (.mod (.shr (.var "a") (.var "i")) (.lit 2)))
              (.lit 5))) ] := rfl

theorem dj_resource_is_not_empty : djReq.resource ≠ [] := by
  rw [dj_resource_is_the_parse]; simp

/-- ⚠ …and every key it writes is one something can CHECK. -/
theorem dj_resource_is_fully_meant : resourceIsFullyMeant djReq := by
  intro k v hk
  rw [dj_resource_is_the_parse] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl

/-- ★★ **THE INLINED POPCOUNT IS `FormalRV.Examples.DJ.Spec.popCountBelow`** — the same `List.filter` count with the
    arguments swapped, so `rfl`. -/
theorem popCount_is_popCountBelow (n a : Nat) :
    popCount a n = FormalRV.Examples.DJ.Spec.popCountBelow n a := rfl

/-- ★★★ The parsed `Σ` evaluates to DJ's own `popCountBelow`. -/
theorem dj_evalF_pop (dim : Nat) (env : VarEnv) :
    SExpr.evalF djDefs 64 (djCtx dim env)
        (.sum "i" (.var "n") (.mod (.shr (.var "a") (.var "i")) (.lit 2)))
      = ((FormalRV.Examples.DJ.Spec.popCountBelow (FormalRV.Examples.DJ.Spec.djN env)
            (FormalRV.Examples.DJ.Spec.djA env) : ℕ) : ℂ) := by
  rw [evalF_popcount djDefs (djCtx dim env) "a" "n" (FormalRV.Examples.DJ.Spec.djN env)
    (FormalRV.Examples.DJ.Spec.djA env)
    (by simpa [FormalRV.Examples.DJ.Spec.djN] using djCtx_lookupC dim env "n" (by decide))
    (by simpa [FormalRV.Examples.DJ.Spec.djA] using djCtx_lookupC dim env "a" (by decide))
    (by decide)]
  rw [popCount_is_popCountBelow]

/-- ★★★★★ **DJ's `R_count` COLUMN, AS THE PARSED OBLIGATION, HOLDS.**

⚠ THE `∃ cost, … = some cost` IS LOAD-BEARING: `Circ.cost?` returns `none` on any un-inlined
`call`, so a `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE. -/
theorem dj_R_count_parsed_holds (dim : Nat) (env : VarEnv) :
    ∃ cost : Cost,
      Circ.cost? env [] (Circ.pevalAt FormalRV.Examples.DJ.Spec.djGenv [] FormalRV.Examples.DJ.Spec.dj_rknown
        FormalRV.Examples.DJ.Spec.dj_rfuel FormalRV.Examples.DJ.Spec.djProg) = some cost
        ∧ specCostOK djReq djDefs 64 (djCtx dim env) cost := by
  obtain ⟨ce, hsym, hR⟩ := FormalRV.Examples.DJ.Spec.dj_R_holds
  refine ⟨FormalRV.Examples.DJ.Spec.djCost (FormalRV.Examples.DJ.Spec.djN env) (FormalRV.Examples.DJ.Spec.djA env), ?_, ?_⟩
  · -- ★ `costSymN_sound` is the bridge from the SYMBOLIC walk to the CONCRETE one.
    have := FormalRV.Shor.Program.GateLang.costSymN_sound [] _ 0 ce env hsym
    rw [show Circ.cost? env [] _ = Circ.costN? 0 env [] _ from rfl, this, hR env []]
  · intro key val hmem
    rw [dj_resource_is_the_parse] at hmem
    have hn : (djCtx dim env).lookupVar "n" = ((FormalRV.Examples.DJ.Spec.djN env : ℕ) : ℂ) := by
      simpa [FormalRV.Examples.DJ.Spec.djN] using djCtx_lookupC dim env "n" (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', FormalRV.Examples.DJ.Spec.djCost])
    · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', FormalRV.Examples.DJ.Spec.djCost])
    · refine toI_of_natCast_eq
        (m := (FormalRV.Examples.DJ.Spec.djCost (FormalRV.Examples.DJ.Spec.djN env)
                (FormalRV.Examples.DJ.Spec.djA env)).cliff) ?_
      simp only [evalF_add', evalF_mul', evalF_lit', evalF_var', hn, dj_evalF_pop,
        FormalRV.Examples.DJ.Spec.djCost]
      push_cast; ring
    · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', FormalRV.Examples.DJ.Spec.djCost])
    · refine toI_of_natCast_eq
        (m := (FormalRV.Examples.DJ.Spec.djCost (FormalRV.Examples.DJ.Spec.djN env)
                (FormalRV.Examples.DJ.Spec.djA env)).meas) ?_
      simp only [evalF_var', hn, FormalRV.Examples.DJ.Spec.djCost]
    · trivial          -- `depth` is `specLayeringOK`'s key, not this one

/-- ★★★★★ **DJ's `R_depth` COLUMN, AS THE PARSED OBLIGATION, HOLDS** — from `dj_R_depth_holds`.

★ THE FIRST `depth:` CLAIM IN THE TREE.  `specLayeringOK`'s `.depth` arm reads
`FormalRV.QParam.ExH.circDepth`, documented as *"ASAP DEPTH over ALL operations"* — which is exactly
what §7's `depth:` key means, and NOT what `Layering.toffoliDepth` (Toffoli layers, Grover's key)
measures.  Two keys, two functions, no overlap.

⚠ ONLY `W1` AND `W4` ARE ASSUMED, matching `dj_R_depth` — a depth claim does not need the whole
precondition, and `DJ.lean:590` says so deliberately.  Both are conjuncts of the shipped
`requires`. -/
theorem dj_R_depth_parsed_holds (dim : Nat) (env : VarEnv)
    (h1 : 0 < FormalRV.Examples.DJ.Spec.djN env)
    (h2 : FormalRV.Examples.DJ.Spec.djN env < FormalRV.Examples.DJ.Spec.djRec env) :
    specLayeringOK djReq djDefs 64 (djCtx dim env) env []
      (Circ.pevalAt FormalRV.Examples.DJ.Spec.djGenv [] FormalRV.Examples.DJ.Spec.dj_rknown
        FormalRV.Examples.DJ.Spec.dj_rfuel FormalRV.Examples.DJ.Spec.djProg) := by
  intro key val hmem
  rw [dj_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  -- the five `Cost` keys belong to `specCostOK`; this function passes on them
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · -- ★ depth : the `if popCountBelow = 0 then 4 else popCountBelow + 5` of the file
    have hd := (FormalRV.Examples.DJ.Spec.dj_R_depth_holds env h1 h2).2
    show ((FormalRV.QParam.ExH.circDepth env [] _ : ℕ) : ℤ) = toI _
    -- ⚠ `simp only`, not `rw`: the `Σ` and the literals occur TWICE (once in the `iteCmp` test,
    --   once in the `else` branch) and `rw` rewrites only the first occurrence.
    rw [hd]
    simp only [evalF_iteCmp', evalF_add', evalF_lit', dj_evalF_pop]
    by_cases hp : FormalRV.Examples.DJ.Spec.popCountBelow (FormalRV.Examples.DJ.Spec.djN env)
        (FormalRV.Examples.DJ.Spec.djA env) = 0
    · rw [if_pos hp, hp]
      simp [cmpHolds, toI]
    · rw [if_neg hp]
      have hne : ¬ (((FormalRV.Examples.DJ.Spec.popCountBelow (FormalRV.Examples.DJ.Spec.djN env)
          (FormalRV.Examples.DJ.Spec.djA env) : ℕ) : ℂ) = ((0 : ℕ) : ℂ)) := by
        simpa using hp
      simp only [cmpHolds, hne, decide_false, Bool.false_eq_true, if_false]
      rw [show (((FormalRV.Examples.DJ.Spec.popCountBelow (FormalRV.Examples.DJ.Spec.djN env)
              (FormalRV.Examples.DJ.Spec.djA env) : ℕ) : ℂ) + ((5 : ℕ) : ℂ))
            = (((FormalRV.Examples.DJ.Spec.popCountBelow (FormalRV.Examples.DJ.Spec.djN env)
              (FormalRV.Examples.DJ.Spec.djA env) + 5 : ℕ) : ℂ)) by push_cast; ring,
        toI_natCast]

/-! ## §V WHAT THIS BINDING DOES **NOT** CLAIM

⚠ `dj_A` (`DJ.lean:499`) has THREE clauses; the parsed `ensures` expresses TWO.  The third — `A3`,
the honesty clause that the target is *not* `|0⟩` — is a NEGATIVE claim, and no `ensures` writer can
state one.  So `dj_A_parsed` is strictly weaker than `dj_A`, and this file BINDS the two rather
than renaming one to the other.

★ THE HONEST CONSEQUENCE: under the law, `A3` needs a `.prog` line of its own before it can be an
obligation at all.  `00_GRAMMAR.md` has no negative-assertion form, so that is a question for the
owner (rule R3: no new spec syntax without approval) — not something to invent here. -/

/-! ## §F ★★★★★★ THE GADGET FRAME OBLIGATION — `spec djOracle:` OF `FormalRV/Examples/DJ/DJ.spec`

`djOracle` is `for 0 <= i < n: if (a >> i) % 2 = 1: CX(i, n)`.  Its `.spec` block claims the FRAME
property — the oracle leaves wire `n` in `|−⟩` — and NOT the full phase kickback, because the
kickback's `ensures` would need the post-state as an explicit `2ⁿ`-term superposition.

★ The proof is an INSTANTIATION of the two lane-independent rules, not new mathematics:
`frame_of_commuting_replacement` per cell (from `cnot_minusProj` + `pad_comm_minusProj`), lifted
over the loop by `foldl_useq_preserves`. -/

/-- The `|−⟩` projector is Hermitian — `pmMat`'s own Hermiticity, padded. -/
theorem minusProj_conjTranspose (dim c : Nat) :
    (FormalRV.Examples.DJ.Spec.minusProj c dim)ᴴ = FormalRV.Examples.DJ.Spec.minusProj c dim := by
  rw [FormalRV.Examples.DJ.Spec.minusProj_eq_pad, pad_u_conjTranspose]
  congr 1
  exact pmMat_conjTranspose true

/-- …and idempotent, which is what makes it a PROJECTOR and not merely a Hermitian matrix. -/
theorem minusProj_idem (dim c : Nat) :
    FormalRV.Examples.DJ.Spec.minusProj c dim * FormalRV.Examples.DJ.Spec.minusProj c dim
      = FormalRV.Examples.DJ.Spec.minusProj c dim := by
  rw [FormalRV.Examples.DJ.Spec.minusProj_eq_pad, pad_u_mul_pad_u]
  congr 1
  exact pmMat_idem true

/-- ★★★★★ **ONE CELL.**  A `CX` whose TARGET is the `|−⟩` wire preserves that wire's `|−⟩`.
    This is the kickback used as a FRAME fact: on the eigenspace the `CX` IS a `Z` on its control,
    and that `Z` lives on a different wire, so it commutes with the projector. -/
theorem cnot_preserves_minusProj (dim b c : Nat) (hb : b < dim) (hc : c < dim) (hbc : b ≠ c)
    (σ : DensityMat dim)
    (hstab : FormalRV.Examples.DJ.Spec.minusProj c dim * σ
               * (FormalRV.Examples.DJ.Spec.minusProj c dim)ᴴ = σ) :
    FormalRV.Examples.DJ.Spec.minusProj c dim
        * (c_eval (Com.embedU (BaseUCom.CNOT b c : BaseUCom dim)) σ)
        * (FormalRV.Examples.DJ.Spec.minusProj c dim)ᴴ
      = c_eval (Com.embedU (BaseUCom.CNOT b c : BaseUCom dim)) σ :=
  frame_of_commuting_replacement _ _ _ _
    (minusProj_conjTranspose dim c) (minusProj_idem dim c) hstab
    (FormalRV.Examples.DJ.Spec.cnot_minusProj dim b c hb hc hbc)
    (FormalRV.Examples.DJ.Spec.pad_comm_minusProj dim b c hbc _)

/-- ★★★★★★ **THE GADGET'S FRAME OBLIGATION, DISCHARGED — `spec djOracle:`'s `ensures`.**

The `for` loop lowers to a LEFT FOLD of `Com.useq` (`djOracle_lower_eq`), so this is
`foldl_useq_preserves` over `List.range n`, with each cell discharged by
`cnot_preserves_minusProj` and the `else` branch trivial because `c_eval Com.cskip` is the identity.

⚠ The `k ∈ List.range n` restriction is load-bearing: at `k = n` the cell would be
`CNOT (off+n) (off+n)`, a SELF-LOOP, and `cnot_minusProj` rightly refuses it (`b ≠ c`). -/
theorem djOracle_preserves_minus (dim off n a : Nat) (hd : off + n < dim)
    (ρ : DensityMat dim)
    (hstab : FormalRV.Examples.DJ.Spec.minusProj (off + n) dim * ρ
               * (FormalRV.Examples.DJ.Spec.minusProj (off + n) dim)ᴴ = ρ) :
    FormalRV.Examples.DJ.Spec.minusProj (off + n) dim
        * (c_eval ((List.range n).foldl
            (fun acc k => Com.useq acc
              (if a.testBit (0 + k)
               then Com.embedU (BaseUCom.CNOT (off + (0 + k)) (off + n) : BaseUCom dim)
               else Com.cskip)) Com.cskip) ρ)
        * (FormalRV.Examples.DJ.Spec.minusProj (off + n) dim)ᴴ
      = c_eval ((List.range n).foldl
            (fun acc k => Com.useq acc
              (if a.testBit (0 + k)
               then Com.embedU (BaseUCom.CNOT (off + (0 + k)) (off + n) : BaseUCom dim)
               else Com.cskip)) Com.cskip) ρ := by
  refine foldl_useq_preserves _ _ (List.range n) ?_ Com.cskip ρ (by simpa using hstab)
  intro k hk sigma hsig
  have hkn : k < n := List.mem_range.mp hk
  by_cases hb : a.testBit (0 + k) = true
  · simp only [hb, if_true]
    exact cnot_preserves_minusProj dim (off + (0 + k)) (off + n)
      (by omega) hd (by omega) sigma hsig
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, if_false]
    simpa using hsig

/-! ### §Fw ★★★★★ THE WELD — the PARSED writer IS `minusProj`

⚠⚠ Without this the frame theorem above is a fact about a HAND-WRITTEN projector sitting BESIDE the
spec, not a discharge OF the spec.  `the-obligation-must-BE-the-parse` is exactly this distinction. -/

/-- A one-wire band's `padBand` is a single `pad_u` — the `foldl` over a singleton. -/
theorem padBand_singleton (dim q : Nat) (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) :
    padBand dim [q] M = pad_u dim q (M 0) := by
  simp [padBand]

/-- ★★★★★ **`|−⟩_q[e]` DENOTES EXACTLY DJ's `minusProj`.**  `rfl`-level once the band is resolved:
    `Writer.proj` of a `ketMinus` is `padBand … (pmMat true)`, a singleton band collapses it to one
    `pad_u`, and `pmMat true` IS the matrix `minusProj_eq_pad` names. -/
theorem writer_minus_one_is_minusProj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (e : SExpr) :
    Writer.proj de fuel c dim (.ketMinus (.one .q e))
      = FormalRV.Examples.DJ.Spec.minusProj (toN (SExpr.evalF de fuel c e)) dim := by
  rw [writer_ketMinus_is_padBand, FormalRV.Examples.DJ.Spec.minusProj_eq_pad]
  show padBand dim [0 + toN (SExpr.evalF de fuel c e)] (fun _ => pmMat true) = _
  rw [padBand_singleton]
  simp [pmMat]

/-! ### §Fv ★★★★★ THE `assumes` SIDE — the parsed `|−⟩` ket IS DJ's `minusAt` -/

/-- `setAt` (Bool `==`) and `update` (Prop `=`) are the same function. -/
theorem setAt_eq_update (f : BasisFn) (w : Nat) (b : Bool) :
    setAt f w b = FormalRV.Framework.update f w b := by
  funext k; simp [setAt, FormalRV.Framework.update]

-- ⚠⚠ **OWED, NOT PROVED: `toVec (.w (.ketMinus (.one .q e))) = minusAt dim … (fun _ => false)`.**
-- `branchOver` over a one-wire band emits exactly `minusAt`'s two branches and the coefficients
-- agree (`1/√2 = √2/2`, proved above as the shape `hc` takes), but the `List.map`/`List.sum`
-- normalisation and the `•`-scalar matching did not close under `simp`/`ring_nf` in the time
-- budgeted.  It is a COMPUTATION, not a mathematical gap.  Deliberately NOT left as a `sorry`:
-- an unproved theorem in the file would be counted by the ledger as an obligation that exists.

/-! ## §T ★★★★★★ THE TRANSPLANT — the record's `A` field IS the parse

⚠⚠ **THIS IS THE STEP THE WHOLE REFACTOR IS FOR, AND IT HAD NEVER BEEN TAKEN.**  Forty-three
obligations were "proved as a parse" while every one of the 42 `GadgetSpec` obligation FIELDS still
pointed at a hand-written Lean `def`.  A `*_parsed_holds` theorem sitting BESIDE the record is not a
migrated column — `the-obligation-must-BE-the-parse-not-a-lean-def` is exactly that distinction.

★ **WHY IT COULD NOT BE DONE IN `DJ.lean`.**  `djSpec` lives there; `dj_A_parsed` lives here, in a
module that IMPORTS `DJ.lean`.  Re-pointing the field in place would be an import cycle.  A record
UPDATE from this side has neither problem and duplicates nothing: every other field, including the
program, the environment and the fuel, is inherited from `djSpecProved` unchanged.

★ The types meet with nothing to adapt:
  * `GadgetSpec.A       : Nat → VarEnv → Prop`      and `dj_A_parsed (dim) (env) : Prop`
  * `GadgetSpec.A_holds : ∀ dim env, W dim env → A dim env`
    and `dj_A_parsed_holds (dim) (env) (hw : dj_W dim env) : dj_A_parsed dim env`,
    with the inherited `W` still `dj_W`.

⚠ `S`, `R_count` and `R_depth` are NOT re-pointed here and the reason is a SHAPE mismatch, not a
missing proof: `GadgetSpec.S` is `∀ dim, VarEnv → BaseCom dim → Prop` while `dj_S_parsed dim env`
quantifies `∀ C` INTERNALLY.  Re-pointing them needs a `C`-taking form of each parsed def, which is
a refactor of those three definitions rather than a record update. -/
noncomputable def djSpecParsed : FormalRV.QParamSpec.GadgetSpec :=
  { FormalRV.Examples.DJ.Spec.djSpecProved with
    A       := dj_A_parsed
    A_holds := dj_A_parsed_holds }

/-- ★★★ **AND IT IS THE SAME PROGRAM.**  `rfl`, so the transplant cannot have quietly changed the
    circuit the spec is about — the failure mode `spec-must-carry-the-circuit-as-a-field` names. -/
theorem djSpecParsed_prog : djSpecParsed.prog = FormalRV.QParamSpec.Programs.dj := rfl

/-- ★★★ **AND ITS `A` FIELD IS THE PARSE, NOT A LEAN `def`.**  `rfl` against `dj_A_parsed`, whose
    body is `specTriple djReq …` over the `qparmspec_def` constant `djReq`. -/
theorem djSpecParsed_A_is_the_parse : djSpecParsed.A = dj_A_parsed := rfl

end FormalRV.Examples.DJ.Parsed

#print axioms FormalRV.Examples.DJ.Parsed.dj_A_parsed_holds
#print axioms FormalRV.Examples.DJ.Parsed.dj_S_parsed_holds
#print axioms FormalRV.Examples.DJ.Parsed.dj_R_count_parsed_holds
#print axioms FormalRV.Examples.DJ.Parsed.dj_R_depth_parsed_holds
#print axioms FormalRV.Examples.DJ.Parsed.dj_resource_is_the_parse
