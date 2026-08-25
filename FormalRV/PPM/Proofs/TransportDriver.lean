/-
  FormalRV.PPM.Proofs.TransportDriver
  ───────────────────────────────────
  **THE PIPELINE: A `.prog` SPEC PROOF + A COMPILATION FACT ⇒ THE `.qppm` OBLIGATION.**

  ★★★★★★ THIS FILE EXISTS SO THE NEXT UNIT IS CHEAP.  Rungs 1–5 close through
  `ExactLowering.ppmSpecSat_of_circAgree`, which demands UNCONDITIONAL channel equality — fine for
  pure-frame gadgets, useless the moment a gadget measures.  `01_primer`'s `mz` was therefore closed
  by hand: transport the triple, then assemble `ppmSpecSat`, ~40 lines of bespoke proof.  Doing that
  once per gadget does not scale to a corpus with 285 units.

  This file factors that bespoke proof into two reusable pieces:

    §1  `specTriple_of_agree_on_assumes` — a `.prog` triple transports to ANY channel agreeing with
        it **on the assumes state alone**.  Not on all states: on the ones the block talks about.
    §2  `ppmSpecSat_of_progSpec`         — the whole pipeline, with the per-unit obligations reduced
        to (i) the shape pins, (ii) agreement at the assumes state, (iii) the `.prog` triple.

  ## ★★★★ WHY "AGREEMENT ON THE ASSUMES STATE" IS THE RIGHT HYPOTHESIS

  It is strictly weaker than `CEq` and strictly weaker than `CEqOn` at any fixed predicate, and it
  is *exactly* what `specTriple` consumes: the obligation only ever evaluates the channel at
  `ρin = v·vᴴ` built from the block's own `assumes`.  Everything a compiler does to junk wires,
  ancillas, or unreferenced bands is invisible to it — which is the whole reason a compiled circuit
  can satisfy a source spec without being the same channel.

  ⚠ THE HYPOTHESIS IS QUANTIFIED OVER `c'`, NOT STATED AT ONE `Ctx`.  A block with binders
  (`∀ v < 2^n .`) evaluates its `assumes` at each instantiation, so agreement must hold at all of
  them.  Stating it at the caller's `Ctx` only would be unsound for every block with a `∀` prefix —
  60 of the design corpus's 75.
-/
import FormalRV.PPM.Proofs.ExactLowering
import FormalRV.QParamSpec.QParamCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.TransportDriver

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open Matrix

/-! ## §0 ★★★★★★ **THE PER-CONTEXT TRANSPORT — THE ONE PROOF PATH**

★ Every driver below is a wrapper around `tripleBody_transport`.  Stating the case analysis once
and citing it is the repo's own rule: three copies of a `match` on `assumes`/`ensures`/`asWriter`
would drift the moment `specTriple` grows an arm. -/

/-- The body of `specTriple` at ONE context — what `underBinders` is applied to.  Naming it lets the
per-context transport be proved ONCE and cited by every driver. -/
noncomputable def tripleBody (b : SpecBlock) (de : DefEnv) (F : Nat) (dim : Nat)
    (C : BaseCom dim) (c : Ctx) : Prop :=
  match b.assumes, b.ensures with
  | some pre, some post =>
      match Assertion.asWriter post with
      | some w =>
          satisfiesWriter de F c dim w
            (c_eval C (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ))
      -- ⚠⚠ **THIS ARM IS A HAND-WRITTEN COPY OF `specTriple`'s, PINNED BY `specTriple_eq := rfl`
      --   BELOW.**  It used to be a full `dim`-wide density equality; when that arm was corrected
      --   to `satisfiesKetStab` this line had to move with it or the `rfl` at :73 fails and takes
      --   down the entire `.prog → .qppm` transport lane.  ⇒ if `specTriple`'s arms ever change
      --   again, CHANGE THEM HERE TOO — a census of *callers* does not find a `:= rfl` twin.
      | none =>
          satisfiesKetStab de F c dim post.ket
            (c_eval C (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ))
  | _, _ => False

/-- ★ `specTriple` IS `underBinders` over `tripleBody` — by `rfl`, but stated so `rw` can use it. -/
theorem specTriple_eq (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (C : BaseCom dim) :
    specTriple b de F c dim C = underBinders de F b.binders c (tripleBody b de F dim C) := rfl

/-- ★★★★ **THE PER-CONTEXT TRANSPORT, ONCE.**  Both arms evaluate the channel at the same `ρin`,
so one rewrite discharges both — and every driver below is a wrapper around this. -/
theorem tripleBody_transport (b : SpecBlock) (de : DefEnv) (F : Nat) (dim : Nat)
    (C C' : BaseCom dim) (c : Ctx)
    (hag : ∀ pre : Assertion, b.assumes = some pre →
        c_eval C (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ)
          = c_eval C' (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ))
    (h : tripleBody b de F dim C' c) : tripleBody b de F dim C c := by
  revert h
  unfold tripleBody
  cases hA : b.assumes with
  | none => simp only [hA]; exact id
  | some pre =>
    cases hE : b.ensures with
    | none => simp only [hA, hE]; exact id
    | some post =>
      simp only [hA, hE]
      cases hW : Assertion.asWriter post with
      | some w => simp only [hW]; rw [hag pre hA]; exact id
      | none => simp only [hW]; rw [hag pre hA]; exact id

/-! ## §1 ★★★★★★ **A `.prog` TRIPLE TRANSPORTS ALONG AGREEMENT AT THE ASSUMES STATE** -/

/-- The states a block's obligation actually evaluates its channel at: the rank-one state built
from `assumes`, at every binder instantiation. -/
def AgreeOnAssumes (b : SpecBlock) (de : DefEnv) (F : Nat) (dim : Nat)
    (C C' : BaseCom dim) : Prop :=
  ∀ (c' : Ctx) (pre : Assertion), b.assumes = some pre →
    c_eval C (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ)
      = c_eval C' (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ)

/-- ★★★★★★ **THE TRANSPORT.**  Both arms of `specTriple` — the writer arm and the state-equality
arm — evaluate the channel at the same `ρin`, so ONE rewrite discharges both.  ⚠ That is why this
is a theorem about `specTriple` and not two theorems about its arms. -/
theorem specTriple_of_agree_on_assumes (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (C C' : BaseCom dim)
    (hagree : AgreeOnAssumes b de F dim C C')
    (h : specTriple b de F c dim C') :
    specTriple b de F c dim C := by
  rw [specTriple_eq] at h ⊢
  exact underBinders_mp1 de F b.binders c _ _
    (fun c' hc' => tripleBody_transport b de F dim C C' c' (hagree c') hc') h

/-! ## §2 ★★★★★★ **THE PIPELINE** -/

/-- ★★★★★★ **GIVEN A `.prog` SPEC PROOF AND A COMPILATION FACT, THE `.qppm` OBLIGATION FOLLOWS.**

The three per-unit obligations, and nothing else:

  * `hInline` / `hShape` — the artifact's own lowering, through the real compiler.  A `.call` is
    resolved by `ExactLowering` §4h, so `p'` need not be `p`.
  * `hAgree` — at each `(dim, env)` the block's `requires` admits, both sides lower and the two
    channels agree AT THE ASSUMES STATE.  This is where a measurement bridge is cited.
  * `hSrc` — the `.prog` triple.  Already proved for the whole design corpus.

⚠ `hAgree` IS ALLOWED TO USE `hpre`.  A wire-disjointness fact needed by a measurement bridge is
usually derivable from the block's own `requires`, and a driver that did not pass `hpre` in would
force every caller to re-derive it outside. -/
theorem ppmSpecSat_of_progSpec
    {b : SpecBlock} {de : DefEnv} {F : Nat} {genv : PPMGadgetEnv} {ifuel : Nat} {aenv : ArrEnv}
    {ancBase mBase measAnc : GExpr} {p p' : PPMSymN} {src compiled : Circ}
    (hInline : inlineCalls genv ifuel p = p')
    (hShape : toCircFresh ancBase mBase measAnc p' = some compiled)
    (hAgree : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          compiled.toBaseCom aenv dim env 0 = some Cp
          ∧ src.toBaseCom aenv dim env 0 = some Cs
          ∧ AgreeOnAssumes b de F dim Cp Cs)
    (hSrc : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∀ Cs : BaseCom dim, src.toBaseCom aenv dim env 0 = some Cs →
          specTriple b de F (Obligation.ctxOfEnv dim env) dim Cs) :
    Obligation.ppmSpecSat b de F genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨Cp, Cs, hCp, hCs, hag⟩ := hAgree dim env hpre
  refine ⟨Cp, ?_, ?_⟩
  · show (toCircFreshInlined genv ifuel ancBase mBase measAnc p).bind _ = _
    rw [toCircFreshInlined, hInline, hShape]
    exact hCp
  · exact specTriple_of_agree_on_assumes b de F _ dim Cp Cs hag (hSrc dim env hpre Cs hCs)


/-! ## §2b ★★★★★★ **THE NO-BINDER SPECIALISATION — AND WHY IT IS NEEDED**

⚠⚠ `AgreeOnAssumes` QUANTIFIES OVER *EVERY* `Ctx`, AND THAT IS OFTEN TOO STRONG.  A measurement
bridge is conditioned on facts about the WIRES — "the ancilla is not the data qubit" — and the wire
values are read out of the obligation's own `env`.  At an arbitrary `c'` they are unknown, so the
caller cannot discharge the hypothesis even though the row is true.

★ FOR A BLOCK WITH NO `∀` PREFIX the difficulty is illusory: `underBinders … [] c P` IS `P c`, so
only the base context is ever used.  This specialisation says so, and it is what every gadget-level
row in the corpus needs — `mz`, `qclaNotB`, and the whole primer library have `binders = []`.

◻ OWED FOR BLOCKS *WITH* BINDERS (60 of the design corpus's 75): the agreement must be shown at
each instantiation.  When it comes from a state predicate that holds at every assumes state
(`agreeOnAssumes_of_cEqOn`) that is automatic; when it comes from wire facts it is not, and the
honest driver for that case quantifies `c'` over the binder image rather than over all of `Ctx`.
Nothing here pretends otherwise. -/

/-- `underBinders` at the empty binder list IS the body — `rfl`, but `rw` cannot see through it, so
it is stated. -/
theorem underBinders_nil (de : DefEnv) (F : Nat) (c : Ctx) (P : Ctx → Prop) :
    underBinders de F [] c P = P c := rfl

/-- ★★★★ **TRANSPORT FOR A BLOCK WITH NO BINDERS** — agreement at the ONE context that matters. -/
theorem specTriple_of_agree_nil (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (C C' : BaseCom dim) (hb : b.binders = [])
    (hagree : ∀ pre : Assertion, b.assumes = some pre →
        c_eval C (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ)
          = c_eval C' (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ))
    (h : specTriple b de F c dim C') :
    specTriple b de F c dim C := by
  rw [specTriple_eq, hb, underBinders_nil] at h ⊢
  exact tripleBody_transport b de F dim C C' c hagree h

/-- ★★★★★★ **THE PIPELINE FOR A NO-BINDER BLOCK.**  This is the one a gadget row calls. -/
theorem ppmSpecSat_of_progSpec_nil
    {b : SpecBlock} {de : DefEnv} {F : Nat} {genv : PPMGadgetEnv} {ifuel : Nat} {aenv : ArrEnv}
    {ancBase mBase measAnc : GExpr} {p p' : PPMSymN} {src compiled : Circ}
    (hb : b.binders = [])
    (hInline : inlineCalls genv ifuel p = p')
    (hShape : toCircFresh ancBase mBase measAnc p' = some compiled)
    (hAgree : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          compiled.toBaseCom aenv dim env 0 = some Cp
          ∧ src.toBaseCom aenv dim env 0 = some Cs
          ∧ ∀ pre : Assertion, b.assumes = some pre →
              c_eval Cp (Assertion.toVec de F (Obligation.ctxOfEnv dim env) dim pre
                          * (Assertion.toVec de F (Obligation.ctxOfEnv dim env) dim pre)ᴴ)
                = c_eval Cs (Assertion.toVec de F (Obligation.ctxOfEnv dim env) dim pre
                          * (Assertion.toVec de F (Obligation.ctxOfEnv dim env) dim pre)ᴴ))
    (hSrc : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∀ Cs : BaseCom dim, src.toBaseCom aenv dim env 0 = some Cs →
          specTriple b de F (Obligation.ctxOfEnv dim env) dim Cs) :
    Obligation.ppmSpecSat b de F genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨Cp, Cs, hCp, hCs, hag⟩ := hAgree dim env hpre
  refine ⟨Cp, ?_, ?_⟩
  · show (toCircFreshInlined genv ifuel ancBase mBase measAnc p).bind _ = _
    rw [toCircFreshInlined, hInline, hShape]
    exact hCp
  · exact specTriple_of_agree_nil b de F _ dim Cp Cs hb hag (hSrc dim env hpre Cs hCs)

/-! ## §3 ★ THE UNCONDITIONAL CASE, AS A COROLLARY

★ A pure-frame gadget agrees on EVERY state, so it agrees on the assumes states.  This keeps
rungs 1–5's hypothesis usable through the new driver without restating anything. -/

theorem agreeOnAssumes_of_cEq {b : SpecBlock} {de : DefEnv} {F : Nat} {dim : Nat}
    {C C' : BaseCom dim} (h : ExactLowering.CEq C C') : AgreeOnAssumes b de F dim C C' :=
  fun _ _ _ => h _

/-- ★★ And the `CEqOn` case: agreement on any predicate the assumes states satisfy. -/
theorem agreeOnAssumes_of_cEqOn {b : SpecBlock} {de : DefEnv} {F : Nat} {dim : Nat}
    {S : DensityMat dim → Prop} {C C' : BaseCom dim}
    (h : ExactLowering.CEqOn S C C')
    (hS : ∀ (c' : Ctx) (pre : Assertion), b.assumes = some pre →
        S (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ)) :
    AgreeOnAssumes b de F dim C C' :=
  fun c' pre hpre => h _ (hS c' pre hpre)

/-! ## §4 ⚠ THE ANTI-VACUITY END

`AgreeOnAssumes` is trivially true for a block with NO `assumes` — the hypothesis is vacuous there.
That is not a hole in §1: `specTriple` sends a missing `assumes` to `False` (`QParamMeaning`'s
`| _, _ => False`), so such a block has no provable triple to transport in the first place.  The
lemma below records that, so a reader does not have to reconstruct the argument. -/

theorem agreeOnAssumes_vacuous_without_assumes (b : SpecBlock) (de : DefEnv) (F : Nat) (dim : Nat)
    (C C' : BaseCom dim) (h : b.assumes = none) : AgreeOnAssumes b de F dim C C' := by
  intro _ pre hpre
  rw [h] at hpre
  exact absurd hpre (by simp)


/-! ## §5 ★★★★★★ **THE BINDER-CARRYING DRIVER — THE OTHER 60 OF 75 BLOCKS**

§2b handles blocks with no `∀` prefix.  Most of the corpus is not like that: a `spec` opens with
`∀ v < 2^n .` and its `assumes` is evaluated at each instantiation.  §1's `AgreeOnAssumes` is
provable for those only when the agreement is context-INDEPENDENT; when it rests on wire facts read
out of the obligation's `env` it is not, and §2b does not apply.

★★ THE FIX IS TO STATE THE AGREEMENT WHERE THE OBLIGATION USES IT — **under the same binders**.
`underBinders_mp2` then consumes the agreement and the source triple together, one context at a
time, which is exactly the shape the corpus needs and strictly more general than both §1 and §2b. -/

/-- ★★★ Agreement stated WHERE THE OBLIGATION USES IT: under the block's own binders. -/
def AgreeUnderBinders (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (C C' : BaseCom dim) : Prop :=
  underBinders de F b.binders c (fun c' =>
    ∀ pre : Assertion, b.assumes = some pre →
      c_eval C (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ)
        = c_eval C' (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ))

/-- ★★★★★★ **TRANSPORT FOR A BLOCK WITH BINDERS.** -/
theorem specTriple_of_agree_underBinders (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (C C' : BaseCom dim)
    (hagree : AgreeUnderBinders b de F c dim C C')
    (h : specTriple b de F c dim C') :
    specTriple b de F c dim C := by
  rw [specTriple_eq] at h ⊢
  exact underBinders_mp2 de F b.binders c _ _ _
    (fun c' hag hb => tripleBody_transport b de F dim C C' c' hag hb) hagree h

/-- ★★★★★★ **THE PIPELINE, FOR ANY BLOCK.**  §2b is the `binders = []` case of this. -/
theorem ppmSpecSat_of_progSpec_gen
    {b : SpecBlock} {de : DefEnv} {F : Nat} {genv : PPMGadgetEnv} {ifuel : Nat} {aenv : ArrEnv}
    {ancBase mBase measAnc : GExpr} {p p' : PPMSymN} {src compiled : Circ}
    (hInline : inlineCalls genv ifuel p = p')
    (hShape : toCircFresh ancBase mBase measAnc p' = some compiled)
    (hAgree : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          compiled.toBaseCom aenv dim env 0 = some Cp
          ∧ src.toBaseCom aenv dim env 0 = some Cs
          ∧ AgreeUnderBinders b de F (Obligation.ctxOfEnv dim env) dim Cp Cs)
    (hSrc : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∀ Cs : BaseCom dim, src.toBaseCom aenv dim env 0 = some Cs →
          specTriple b de F (Obligation.ctxOfEnv dim env) dim Cs) :
    Obligation.ppmSpecSat b de F genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨Cp, Cs, hCp, hCs, hag⟩ := hAgree dim env hpre
  refine ⟨Cp, ?_, ?_⟩
  · show (toCircFreshInlined genv ifuel ancBase mBase measAnc p).bind _ = _
    rw [toCircFreshInlined, hInline, hShape]
    exact hCp
  · exact specTriple_of_agree_underBinders b de F _ dim Cp Cs hag (hSrc dim env hpre Cs hCs)

/-- ★★ **AND §2b IS A SPECIAL CASE** — stated so the two drivers cannot drift apart. -/
theorem agreeUnderBinders_of_nil {b : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx} {dim : Nat}
    {C C' : BaseCom dim} (hb : b.binders = [])
    (h : ∀ pre : Assertion, b.assumes = some pre →
        c_eval C (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ)
          = c_eval C' (Assertion.toVec de F c dim pre * (Assertion.toVec de F c dim pre)ᴴ)) :
    AgreeUnderBinders b de F c dim C C' := by
  rw [AgreeUnderBinders, hb, underBinders_nil]
  exact h

#print axioms specTriple_of_agree_underBinders
#print axioms ppmSpecSat_of_progSpec_gen


/-! ## §6 ★★★ **FEEDING THE BINDER DRIVER FROM AN UNCONDITIONAL AGREEMENT**

★ A pure-frame gadget agrees on EVERY state, so it agrees at every binder instantiation — but
`AgreeUnderBinders` is an `underBinders` statement and needs an INTRODUCTION rule to get there.
That is `underBinders_of_forall`, and it is what lets rungs 1–5 (all of which carry a `∀ v < 2^n .`
prefix) reach the general driver without any new content. -/

/-- ★★★ **INTRODUCTION FOR `underBinders`** — a predicate true at EVERY context holds under any
binder prefix.  ⚠ Both binder forms are handled: the bounded `∀ j <` form and the amplitude form. -/
theorem underBinders_of_forall (de : DefEnv) (F : Nat) :
    ∀ (bs : List (String × Option SExpr)) (c : Ctx) (P : Ctx → Prop),
      (∀ c', P c') → underBinders de F bs c P := by
  intro bs
  induction bs with
  | nil => intro c P h; exact h c
  | cons b bs ih =>
      obtain ⟨v, bd⟩ := b
      cases bd with
      | some e => intro c P h j _; exact ih _ P h
      | none   => intro c P h g; exact ih _ P h

/-- ★★★★ **AN UNCONDITIONAL CHANNEL EQUALITY FEEDS THE GENERAL DRIVER.**  This is the bridge that
keeps the pure-frame rungs on the same path as the measuring ones. -/
theorem agreeUnderBinders_of_cEq {b : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx} {dim : Nat}
    {C C' : BaseCom dim} (h : ExactLowering.CEq C C') :
    AgreeUnderBinders b de F c dim C C' :=
  underBinders_of_forall de F b.binders c _ (fun _ _ _ => h _)

/-- ★★ And the state-conditioned version: `CEqOn` feeds it whenever the predicate holds at every
assumes state — the shape a measurement bridge produces. -/
theorem agreeUnderBinders_of_cEqOn {b : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx} {dim : Nat}
    {S : DensityMat dim → Prop} {C C' : BaseCom dim} (h : ExactLowering.CEqOn S C C')
    (hS : ∀ (c' : Ctx) (pre : Assertion), b.assumes = some pre →
        S (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ)) :
    AgreeUnderBinders b de F c dim C C' :=
  underBinders_of_forall de F b.binders c _ (fun c' pre hpre => h _ (hS c' pre hpre))

#print axioms underBinders_of_forall
#print axioms agreeUnderBinders_of_cEq


/-! ## §7 ★★★★★★ **THE GENERAL DRIVER SUBSUMES `ExactLowering`'s — WITH ONE HYPOTHESIS FEWER**

★★ THIS IS THE DEMONSTRATION THAT §5 IS REAL.  Rungs 1–5 all carry a `∀ v < 2^n .` prefix, so they
are exactly the binder-carrying case, and they close through
`ExactLowering.ppmSpecSat_of_circAgree`.  The theorem below reproves that driver's conclusion from
`ppmSpecSat_of_progSpec_gen` — and **does not need `hW`**.

⚠⚠ WHY `hW` DROPS OUT, AND IT IS NOT AN OVERSIGHT.  `ppmSpecSat_of_circAgree` routes through
`CompilerCorrect.ppmSpecSat_of_resourceLocal`, whose junk-channel argument is stated about the
WRITER arm, so it must know the `ensures` IS a writer.  The transport here is about `specTriple`
itself and treats both arms uniformly (§0), so a block whose `ensures` is a general ket — the arm
`specTripleTooStrong`'s note says is a real obligation and not a refusal — is now in scope too.
That is a genuine gain in reach, not a bookkeeping difference. -/

theorem ppmSpecSat_of_circAgree_gen
    {b : SpecBlock} {de : DefEnv} {F : Nat} {genv : PPMGadgetEnv} {ifuel : Nat} {aenv : ArrEnv}
    {ancBase mBase measAnc : GExpr} {p p' : PPMSymN} {src compiled : Circ}
    (hInline : inlineCalls genv ifuel p = p')
    (hShape : toCircFresh ancBase mBase measAnc p' = some compiled)
    (hAgree : ∀ (dim : Nat) (env : VarEnv),
        ExactLowering.CircAgree aenv dim env 0 compiled src)
    (hSrc : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∀ Cs : BaseCom dim, src.toBaseCom aenv dim env 0 = some Cs →
          specTriple b de F (Obligation.ctxOfEnv dim env) dim Cs) :
    Obligation.ppmSpecSat b de F genv ifuel aenv ancBase mBase measAnc p :=
  ppmSpecSat_of_progSpec_gen hInline hShape
    (fun dim env _ => by
      obtain ⟨Cp, Cs, hp, hs, heq⟩ := hAgree dim env
      exact ⟨Cp, Cs, hp, hs, agreeUnderBinders_of_cEq heq⟩)
    hSrc

/-- ⚠⚠ **ANTI-VACUITY FOR §7.**  The subsumption would say nothing if `CircAgree` were unprovable.
It is not: reflexivity inhabits it whenever the circuit lowers, which is the degenerate case a
compiler that changed nothing would produce. -/
theorem circAgree_is_inhabited {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {c : Circ}
    {C : BaseCom dim} (h : c.toBaseCom aenv dim env 0 = some C) :
    ExactLowering.CircAgree aenv dim env 0 c c :=
  ⟨C, C, h, h, fun _ => rfl⟩

#print axioms ppmSpecSat_of_circAgree_gen

#print axioms specTriple_of_agree_on_assumes
#print axioms ppmSpecSat_of_progSpec
#print axioms ppmSpecSat_of_progSpec_nil

end FormalRV.PPM.Proofs.TransportDriver
