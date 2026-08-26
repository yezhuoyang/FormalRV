/-
  FormalRV.PPM.Proofs.KetArmTransport
  ───────────────────────────────────
  **THE DRIVER EVERY MEASURING KET-ARM ROW NEEDS — AND WITHOUT WHICH NONE OF THEM IS PROVABLE.**

  ## ⚠⚠⚠ THE GAP, NAMED

  `TransportDriver`'s three pipelines (`ppmSpecSat_of_progSpec`, `_nil`, `_gen`) all take the SAME
  hypothesis: the compiled channel and the source channel agree **exactly**, at the assumes state.
  For a pure-frame gadget that is fine.  **For every gadget in `PPM/Examples` it is FALSE**, and not
  marginally: the compiled circuit leaves measurement outcomes on the `m` record wires and a
  half-mixed `|Y+⟩` ancilla behind, while the source circuit is a unitary that never touches them.

  ⇒ as the drivers stood, **no measuring row could be closed by any of them.**  `mz` got through only
  because its source is ALSO a measurement writing the SAME record (`Circ.mzInto`), so the two
  channels really are equal on clean-ancilla states.  Nothing else in either exercise file is like
  that.

  ## ★★★★★ WHY THE KET ARM MAKES IT WORK ANYWAY

  `specTriple`'s `| none =>` arm is `satisfiesKetStab` (`QParamMeaning` §1c′), i.e.

      forgetRest rs ρ  =  forgetRest rs (target)      with  rs = the wires the `ensures` never names

  and `forgetRest` RESETS those wires.  The record band, the resource ancilla and the parity ancilla
  are exactly wires no gadget's `ensures` names — so **the obligation cannot see the junk.**  The
  right hypothesis is therefore agreement AFTER FORGETTING, which is strictly weaker than channel
  equality and is what a compiled gadget can actually satisfy.

  ⚠ THIS IS NOT A WEAKENING OF THE OBLIGATION.  `ppmSpecSat` is unchanged; only the *hypothesis of
  the driver* moves, from "the channels agree" to "the channels agree on what the claim observes".

  ## ⚠ WHAT IS STILL OWED

  The driver does not discharge its own hypothesis.  For a `quarterRot` chain that is
  `QuarterRotGadget.quarterRot_branch_op` (the data action, proved) plus `MeasPChannel` (the two
  measurement channels, proved) plus the `c_eval` assembly over the four branches and the loop —
  the assembly is NOT done.
-/
import FormalRV.PPM.Proofs.TransportDriver
import FormalRV.PPM.Proofs.QuarterRotGadget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.KetArmTransport

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.PPM.Proofs.TransportDriver
open Matrix

/-! ## §1 ★★★★ THE RELATION -/

/-- The states and the resolution the obligation actually looks at: the rank-one `assumes` density,
seen through `forgetRest` on the wires the `ensures` does not name. -/
def ForgetAgree (de : DefEnv) (F : Nat) (dim : Nat) (c' : Ctx)
    (pre post : Assertion) (C C' : BaseCom dim) : Prop :=
  forgetRest dim (restWires dim (Ket.wires de F c' post.ket))
      (c_eval C (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ))
    = forgetRest dim (restWires dim (Ket.wires de F c' post.ket))
      (c_eval C' (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ))

/-- ★★★ Stated WHERE THE OBLIGATION USES IT — under the block's own binder prefix, exactly as
`AgreeUnderBinders` is.  A block opening `∀ v < 2^n .` evaluates its clauses at each instantiation,
so agreement at the caller's `Ctx` alone would be unsound. -/
def ForgetAgreeUnderBinders (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (C C' : BaseCom dim) : Prop :=
  underBinders de F b.binders c (fun c' =>
    ∀ pre post : Assertion, b.assumes = some pre → b.ensures = some post →
      ForgetAgree de F dim c' pre post C C')

/-! ## §2 ★★★★★★ **THE PER-CONTEXT TRANSPORT**

⚠ THE `hW` HYPOTHESIS IS LOAD-BEARING AND NOT A TECHNICALITY.  On the WRITER arm the obligation is
`satisfiesWriter`, which is NOT stated through `forgetRest`, so agreement-after-forgetting says
nothing about it.  A driver that dropped `hW` would be unsound on precisely the rows
`TransportDriver` already handles. -/

theorem tripleBody_transport_forget (b : SpecBlock) (de : DefEnv) (F : Nat) (dim : Nat)
    (C C' : BaseCom dim) (c : Ctx)
    (hW : ∀ post : Assertion, b.ensures = some post → Assertion.asWriter post = none)
    (hag : ∀ pre post : Assertion, b.assumes = some pre → b.ensures = some post →
        ForgetAgree de F dim c pre post C C')
    (h : tripleBody b de F dim C' c) : tripleBody b de F dim C c := by
  revert h
  unfold tripleBody
  cases hA : b.assumes with
  | none => simp only [hA]; exact id
  | some pre =>
    cases hE : b.ensures with
    | none => simp only [hA, hE]; exact id
    | some post =>
      simp only [hA, hE, hW post hE]
      intro h
      -- ★ both sides ARE `forgetRest … = forgetRest … (target)`; one `trans` closes it.
      exact (hag pre post hA hE).trans h

/-- ★★★★★★ **THE TRIPLE TRANSPORTS ALONG AGREEMENT-AFTER-FORGETTING.** -/
theorem specTriple_of_forgetAgree (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (C C' : BaseCom dim)
    (hW : ∀ post : Assertion, b.ensures = some post → Assertion.asWriter post = none)
    (hagree : ForgetAgreeUnderBinders b de F c dim C C')
    (h : specTriple b de F c dim C') :
    specTriple b de F c dim C := by
  rw [specTriple_eq] at h ⊢
  exact underBinders_mp2 de F b.binders c _ _ _
    (fun c' hag hb => tripleBody_transport_forget b de F dim C C' c' hW hag hb) hagree h

/-! ## §3 ★★★★★★ **THE PIPELINE** -/

/-- ★★★★★★ **A `.prog` TRIPLE + A JUNK-TOLERANT COMPILATION FACT ⇒ THE `.qppm` OBLIGATION**, for a
ket-arm block.  This is `TransportDriver.ppmSpecSat_of_progSpec_gen` with its `hAgree` replaced by
the hypothesis a MEASURING compilation can actually meet. -/
theorem ppmSpecSat_of_progSpec_ketArm
    {b : SpecBlock} {de : DefEnv} {F : Nat} {genv : PPMGadgetEnv} {ifuel : Nat} {aenv : ArrEnv}
    {ancBase mBase measAnc : GExpr} {p p' : PPMSymN} {src compiled : Circ}
    (hW : ∀ post : Assertion, b.ensures = some post → Assertion.asWriter post = none)
    (hInline : inlineCalls genv ifuel p = p')
    (hShape : toCircFresh ancBase mBase measAnc p' = some compiled)
    (hAgree : ∀ (dim : Nat) (env : VarEnv), b.pre de F (Obligation.ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          compiled.toBaseCom aenv dim env 0 = some Cp
          ∧ src.toBaseCom aenv dim env 0 = some Cs
          ∧ ForgetAgreeUnderBinders b de F (Obligation.ctxOfEnv dim env) dim Cp Cs)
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
  · exact specTriple_of_forgetAgree b de F _ dim Cp Cs hW hag (hSrc dim env hpre Cs hCs)

#print axioms tripleBody_transport_forget
#print axioms specTriple_of_forgetAgree
#print axioms ppmSpecSat_of_progSpec_ketArm

/-! ## §4 ⚠⚠ THE ANTI-VACUITY END — the new hypothesis is STRICTLY WEAKER, and it is INHABITED

Two things a reader must be able to check without trusting the header: that §3 is not just §2 of
`TransportDriver` renamed (it takes a weaker hypothesis), and that the weaker hypothesis is not so
weak as to be free. -/

/-- ★ **CHANNEL EQUALITY IMPLIES IT** — so `ForgetAgree` is genuinely weaker, and every row that
closed through the old driver still closes through this one.  ⚠ Stated as a one-directional
implication on purpose: the converse is FALSE, which is the entire point. -/
theorem forgetAgree_of_cEq {de : DefEnv} {F : Nat} {dim : Nat} {c' : Ctx}
    {pre post : Assertion} {C C' : BaseCom dim} (h : ExactLowering.CEq C C') :
    ForgetAgree de F dim c' pre post C C' := by
  unfold ForgetAgree
  rw [h]

theorem forgetAgreeUnderBinders_of_cEq {b : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx}
    {dim : Nat} {C C' : BaseCom dim} (h : ExactLowering.CEq C C') :
    ForgetAgreeUnderBinders b de F c dim C C' :=
  underBinders_of_forall de F b.binders c _ (fun _ _ _ _ _ => forgetAgree_of_cEq h)

/-- ⚠⚠ **AND IT IS NOT FREE.**  `ForgetAgree` still constrains the DATA band: two channels whose
outputs differ on a wire the `ensures` DOES name are not related by it.  Witness: at `rs = []`
(an `ensures` naming every wire) `forgetRest` is the identity and the relation IS channel equality
at that state.  So the relation ranges from "equality" to "equality modulo the named band" and never
degenerates to `True`. -/
theorem forgetAgree_at_nil_is_equality (de : DefEnv) (F : Nat) (dim : Nat) (c' : Ctx)
    (pre post : Assertion) (C C' : BaseCom dim)
    (hnil : restWires dim (Ket.wires de F c' post.ket) = []) :
    ForgetAgree de F dim c' pre post C C'
      ↔ c_eval C (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ)
        = c_eval C' (Assertion.toVec de F c' dim pre * (Assertion.toVec de F c' dim pre)ᴴ) := by
  unfold ForgetAgree
  rw [hnil]
  exact Iff.rfl

#print axioms forgetAgree_of_cEq
#print axioms forgetAgree_at_nil_is_equality


/-! ## §5 ★★★★★ **THE FORGOTTEN SET DEPENDS ONLY ON MEMBERSHIP — which is what makes a Σ-ket usable**

⚠⚠ **MEASURED: `Ket.wires` OF A Σ-KET REPEATS ITS BAND ONCE PER SUMMAND.**  The `.sum` arm is

    (List.range (toN (evalF bd))).flatMap (fun j => Ket.wires (c.withVar v j) k)

and for a ket like `nparH`'s `Σ x < 2^n . (1/√2^n)·|x⟩_q[base,base+n)` the BAND does not depend on
the binder — only the VALUE does.  So the result is the `n`-wire band concatenated **`2^n` times**.

★ THAT IS NOT WRONG, AND IT IS NOT HARMLESS EITHER.  `restWires` filters by MEMBERSHIP, so the
duplicates cannot change which wires are forgotten — but the list itself is exponential in `n`, so
nothing about it can be computed, and any proof that touches it must go through membership rather
than through the list.  ⚠ `Ket.wires` is `noncomputable` besides (it evaluates through ℂ-valued
`SExpr.evalF`), so this cannot be discharged by evaluation even at a concrete point.

⇒ §5 is the pair of facts that make the exponential form irrelevant: the forgotten set depends only
on the membership predicate, and a binder-independent body contributes exactly one copy. -/

/-- ★★★★ **`restWires` SEES ONLY THE SET.**  Duplicates, order and repetition cannot move it. -/
theorem restWires_congr (dim : Nat) (ws vs : List Nat) (h : ∀ w, w ∈ ws ↔ w ∈ vs) :
    restWires dim ws = restWires dim vs := by
  unfold restWires
  refine List.filter_congr ?_
  intro w _
  simp only [decide_eq_decide]
  exact not_congr (h w)

/-- ★★★ **A BINDER-INDEPENDENT BODY CONTRIBUTES ONE COPY.**  ⚠ `0 < n` is load-bearing: over an
EMPTY range the flatMap is `[]` and the ket names NO wires, so `restWires` would forget everything —
including the data band the claim is about.  A `Σ x < 2^n` always has `2^n > 0`, but a `Σ x < m` with
`m` a parameter does not, and that is a real vacuity risk on this rail. -/
theorem mem_flatMap_const (n : Nat) (B : List Nat) (w : Nat) (hn : 0 < n) :
    w ∈ (List.range n).flatMap (fun _ => B) ↔ w ∈ B := by
  simp only [List.mem_flatMap, List.mem_range]
  exact ⟨fun ⟨_, _, hw⟩ => hw, fun hw => ⟨0, hn, hw⟩⟩

/-- ★★★★★ **THE TWO COMBINED** — the exponential repetition a Σ-ket produces forgets exactly the
same wires as one copy of the band. -/
theorem restWires_flatMap_const (dim n : Nat) (B : List Nat) (hn : 0 < n) :
    restWires dim ((List.range n).flatMap (fun _ => B)) = restWires dim B :=
  restWires_congr dim _ _ (fun w => mem_flatMap_const n B w hn)

/-- ⚠⚠ **THE VACUITY CONTROL FOR THE `0 < n` HYPOTHESIS.**  At an EMPTY range the ket names nothing
and `restWires` is the whole register — so the obligation would reset the answer it is checking.
Without this, `restWires_flatMap_const` could be read as "the bound never matters". -/
theorem restWires_flatMap_empty (dim : Nat) (B : List Nat) :
    restWires dim ((List.range 0).flatMap (fun _ => B)) = List.range dim := by
  unfold restWires
  simp

#print axioms restWires_congr
#print axioms restWires_flatMap_const
#print axioms restWires_flatMap_empty

end FormalRV.PPM.Proofs.KetArmTransport
