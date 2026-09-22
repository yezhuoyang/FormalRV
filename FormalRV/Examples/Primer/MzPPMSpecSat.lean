import FormalRV.Examples.Primer.SpecTargets
import FormalRV.Examples.DJ.ParsedArtifacts
import FormalRV.QParamPPM.MeasureResetCore
import FormalRV.QParamSpecPPM.WriterArmVacuity
import FormalRV.QParamSpecPPM.FromQppm

/-!
# `mz` ⊨ ITS `.qppm` SPEC — the first `ppmSpecSat` row closed by LOCAL PPM correctness

★★★★ **WHAT THIS FILE PROVES.**  The gadget `mz(q0, cb)` of `01_primer.qppm` (and, byte for
byte, of `10_DJ.qppm`) is

    measure Z[q0] -> c[cb]; if c[cb] { frame X[q0] }

and its parsed spec block `mz` (`Primer/SpecTargets.lean`) says: under
`requires q0 < dim ∧ 0 < phaseDen ∧ cb + 2 ≤ dim ∧ q0 + 1 ≤ cb`, the input
`cos θ |0⟩_q[q0] + ω·sin θ |1⟩_q[q0]` is taken to `|0⟩_q[q0]`.  That `ensures` is the WRITER arm of
`specTriple`, and the writer arm is LITERALLY `SuppAt` (`MeasureResetCore` §1): the projector onto
`|0⟩` at `q0` fixes the output state.  So the row is `mz_lands_in_zero` (`MeasureResetCore` §6)
applied to the COMPILED circuit — no branch enumeration, no vector calculation, one support
transformer per leaf.

★ THE ARTIFACT IS THE OBJECT.  `mzBodyP` is pinned (`mz_body_in_primer`, `mz_body_in_dj`) to the
gadget body the PARSER produced, and `mz_lowers` pins the lowering of THAT body through
`toCircFreshInlined` + `Circ.toBaseCom` to `mzComC`.  Nothing here transcribes the `.qppm` by hand
as the object under proof; the transcriptions are checked against the parse by `decide`/`rfl`.

⚠⚠ **THE ROW IS FALSE FOR AN ARBITRARY `measAnc`.**  `measP` borrows the measurement ancilla
`measAnc` as the target of a CNOT ladder; if the compiler were told to use `q0`'s own wire, or a
wire outside `dim`, the channel is wrong or ZERO.  The main theorem therefore takes the hypothesis
`hma` (in range, distinct from `q0` and `cb`), and `mz_ppmSpecSat_at_cb_succ` discharges it from the
parsed `requires` at the canonical placement `measAnc := cb + 1` — the `cb + 2 ≤ dim` conjunct is
EXACTLY the room for that ancilla.

⚠⚠ **THE CLEANLINESS OF THE OTHER WIRES IS SUPPLIED BY THE SPEC LANGUAGE, NOT ASSUMED.**  The
`assumes` ket names only `q[q0]`; `Ket.toVec` starts from the all-`false` basis function, so every
wire the ket does not name is `|0⟩` — `mz_input_clean` proves that for any `k ≠ q0`, which is what
lets the ancilla `measAnc` and the record `cb` enter `mz_lands_in_zero` clean.

⚠ **NON-VACUITY, TWICE.**  `mz_is_satisfiable` exhibits a point of the `requires`;
`mz_vacuous_when_measAnc_out_of_range` shows the companion defect the handoff warned about: at
`dim ≤ measAnc` the channel is identically `0` and the writer arm holds for NOTHING
(`WriterArmVacuity`), so a row stated without `hma` would be provable there and empty.

Verify: `lake build FormalRV.Examples.Primer.MzPPMSpecSat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Primer.MzPPMSpecSat

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpecPPM.WriterArmVacuity
open FormalRV.Examples.Primer.SpecTargets (mz mz_defs)
open FormalRV.Examples.DJ.ArtifactIsTheCompilation (djQppm)
open Matrix

/-! ## §1 THE ARTIFACTS — the gadget body, pinned to BOTH parses -/

qppm_file_def primerQppm from "FormalRV/Examples/Primer/01_primer.qppm"

/-- The body of `mz(q0, cb)` as the parser produces it.  ⚠ A transcription — pinned below. -/
def mzBodyP : QParamPPMAST :=
  .app (.measP [⟨.var "q0", .z, .q⟩] ⟨.var "cb", .c⟩)
       (.cond ⟨.var "cb", .c⟩ (.frameP [⟨.var "q0", .x, .q⟩]))

/-- ★ `01_primer.qppm` declares `mz` with exactly this body. -/
theorem mz_body_in_primer :
    primerQppm.gadgets.find? (·.name == "mz") = some ⟨"mz", ["q0", "cb"], mzBodyP⟩ := rfl

/-- ★ `10_DJ.qppm` declares the SAME `mz`, byte for byte (memory: two papers share gadgets, so
share the proof). -/
theorem mz_body_in_dj :
    djQppm.gadgets.find? (·.name == "mz") = some ⟨"mz", ["q0", "cb"], mzBodyP⟩ := rfl

/-! ## §2 THE SPEC BLOCK, PINNED -/

/-- The `assumes` ket: `cos θ |0⟩_q[q0] + ω(phaseNum/phaseDen)·sin θ |1⟩_q[q0]`. -/
def mzKet : Ket :=
  .add (.smul (.cos (.var "theta")) (.w (.ketConst false (.one .q (.var "q0")))))
       (.smul (.mul (.omega (.var "phaseNum") (.var "phaseDen")) (.sin (.var "theta")))
              (.w (.ketConst true (.one .q (.var "q0")))))

/-- The `ensures` writer: `|0⟩_q[q0]`. -/
def mzW : Writer := .ketConst false (.one .q (.var "q0"))

theorem mz_binders_pin : mz.binders = [] := rfl
theorem mz_assumes_pin : mz.assumes = some { ket := mzKet, err := none, creg := [] } := rfl
theorem mz_ensures_pin : mz.ensures = some { ket := .w mzW, err := none, creg := [] } := rfl
theorem mz_requires_pin :
    mz.requires =
      SProp'.and (.cmp .lt (.var "q0") (.var "dim"))
        (SProp'.and (.cmp .lt (.lit 0) (.var "phaseDen"))
          (SProp'.and (.cmp .le ((SExpr.var "cb").add (.lit 2)) (.var "dim"))
            (.cmp .le ((SExpr.var "q0").add (.lit 1)) (.var "cb")))) := rfl

/-! ## §3 THE LOWERING, PINNED — `mzBodyP` compiles to `mzComC` -/

/-- The `Circ` that `toCircFreshInlined` produces from `mzBodyP` (fuel `8`, as every template
uses — `inlineCalls` recurses on the fuel, so it must be a literal). -/
def mzCirc (ma : GExpr) : Circ :=
  .seq (.seq (.seq .skip .skip)
             (.seq (.seq .skip (.CX (.add (.lit 0) (.var "q0")) ma))
                   (.seq (.measure ma (.var "cb"))
                         (.seq (.seq .skip (.CX (.add (.lit 0) (.var "q0")) ma))
                               (.seq .skip .skip)))))
       (.cif (.var "cb") (.seq .skip (.X (.add (.lit 0) (.var "q0")))))

/-- ★★★ **THE COMPILER OUTPUT IS `mzComC`** at the wires the environment names.  This is the pin
that `MeasureResetCore` §6 owed: `mzComC` is not a hand-built circuit but the image of the parsed
gadget under the lowering. -/
theorem mz_lowers (genv : PPMGadgetEnv) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ab mb ma : GExpr) :
    ppmDenote genv 8 aenv dim ab mb ma env mzBodyP
      = some (mzComC dim ((GExpr.var "q0").eval env aenv) (ma.eval env aenv)
                          ((GExpr.var "cb").eval env aenv)) := by
  unfold ppmDenote
  rw [show toCircFreshInlined genv 8 ab mb ma mzBodyP = some (mzCirc ma) from rfl]
  show (mzCirc ma).toBaseCom aenv dim env 0 = _
  simp only [mzCirc, Circ.toBaseCom, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.zero_add]
  rfl

/-! ## §4 READING THE PARSED `requires` -/

/-- What the `requires` says at a point of `ctxOfEnv`, in ℕ.  ⚠ Read off the PARSE
(`mz_requires_pin`), not restated. -/
theorem mz_pre_reads (de : DefEnv) (fuel dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hpre : mz.pre de fuel (ctxOfEnv dim env)) :
    (GExpr.var "q0").eval env aenv < dim
      ∧ (GExpr.var "cb").eval env aenv + 2 ≤ dim
      ∧ (GExpr.var "q0").eval env aenv + 1 ≤ (GExpr.var "cb").eval env aenv := by
  unfold SpecBlock.pre at hpre
  rw [mz_binders_pin] at hpre
  have h0 : SProp'.holds de fuel (ctxOfEnv dim env) mz.requires := hpre
  rw [mz_requires_pin] at h0
  obtain ⟨hq, -, hcb, hqc⟩ := h0
  have hlq := ctxOfEnv_lookupVar dim env aenv "q0" (by decide)
  have hlc := ctxOfEnv_lookupVar dim env aenv "cb" (by decide)
  have hd : (ctxOfEnv dim env).lookupVar "dim" = ((dim : ℕ) : ℂ) := rfl
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, hlq, hlc, hd] at hq hcb hqc
  -- ⚠ a `.lit 2` evaluates to the CAST `((2 : ℕ) : ℂ)`, so fold the sum back into ℕ before `toI`.
  simp only [← Nat.cast_add, toI_natCast] at hq hcb hqc
  omega

/-! ## §5 SMALL BASIS FACTS (restated locally — their home `Primer/StabArm.lean` sits on a
broken import chain; see the session handoff) -/

theorem setAt_ne (g : BasisFn) (u w : Nat) (b : Bool) (h : w ≠ u) : setAt g u b w = g w := by
  simp [setAt, h]

/-- `proj w false` fixes a sum of basis vectors all of which are `false` at `w`. -/
theorem proj_false_on_denote_sum (dim w : Nat) (hw : w < dim) :
    ∀ L : List (ℂ × BasisFn), (∀ p ∈ L, p.2 w = false) →
      BaseUCom.proj w dim false * (L.map (fun p => p.1 • f_to_vec dim p.2)).sum
        = (L.map (fun p => p.1 • f_to_vec dim p.2)).sum
  | [], _ => by simp
  | p :: L, h => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul]
      rw [proj_false_on_denote_sum dim w hw L (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      rw [proj_false_on_f_to_vec dim w hw, h p (List.mem_cons_self ..)]
      simp

/-- A pure state whose vector is fixed by `proj k b` has support at `k = b`. -/
theorem suppAt_outer (dim k : Nat) (b : Bool) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hv : BaseUCom.proj k dim b * v = v) : SuppAt dim k b (v * vᴴ) := by
  have hv' : vᴴ * BaseUCom.proj k dim b = vᴴ := by
    have := congrArg conjTranspose hv
    rwa [Matrix.conjTranspose_mul, BaseUCom.proj_conjTranspose] at this
  show BaseUCom.proj k dim b * (v * vᴴ) * BaseUCom.proj k dim b = v * vᴴ
  calc BaseUCom.proj k dim b * (v * vᴴ) * BaseUCom.proj k dim b
      = (BaseUCom.proj k dim b * v) * (vᴴ * BaseUCom.proj k dim b) := by
        simp only [Matrix.mul_assoc]
    _ = v * vᴴ := by rw [hv, hv']

/-- ★ **THE SPEC LANGUAGE PINS EVERY UNNAMED WIRE TO `|0⟩`.**  `Ket.toVec` starts from the
all-`false` basis function and `mzKet` writes only `q0`, so the input is supported at `false` on
every other in-range wire. -/
theorem mz_input_clean (de : DefEnv) (fuel dim : Nat) (env : VarEnv) (aenv : ArrEnv)
    (k : Nat) (hk : k < dim) (hkq : k ≠ (GExpr.var "q0").eval env aenv) :
    SuppAt dim k false
      (Ket.toVec de fuel (ctxOfEnv dim env) dim mzKet
        * (Ket.toVec de fuel (ctxOfEnv dim env) dim mzKet)ᴴ) := by
  apply suppAt_outer
  have hq0 : toN (SExpr.evalF de fuel (ctxOfEnv dim env) (.var "q0"))
      = (GExpr.var "q0").eval env aenv := by
    simp only [SExpr.evalF, ctxOfEnv_lookupVar dim env aenv "q0" (by decide), toN, toI_natCast,
      Int.toNat_natCast]
  unfold Ket.toVec
  apply proj_false_on_denote_sum dim k hk
  show ∀ p ∈ [(SExpr.evalF de fuel (ctxOfEnv dim env) (.cos (.var "theta")) * 1,
                setAt (fun _ => false) (0 + toN (SExpr.evalF de fuel (ctxOfEnv dim env) (.var "q0"))) false),
              (SExpr.evalF de fuel (ctxOfEnv dim env)
                  (.mul (.omega (.var "phaseNum") (.var "phaseDen")) (.sin (.var "theta"))) * 1,
                setAt (fun _ => false) (0 + toN (SExpr.evalF de fuel (ctxOfEnv dim env) (.var "q0"))) true)],
      p.2 k = false
  rw [hq0, Nat.zero_add]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact setAt_ne (fun _ => false) _ k false hkq
  · exact setAt_ne (fun _ => false) _ k true hkq

/-! ## §6 THE ROW -/

/-- The writer projector of `|0⟩_q[q0]` is the single-wire projector at `q0`. -/
theorem mz_writer_proj (de : DefEnv) (fuel dim : Nat) (env : VarEnv) (aenv : ArrEnv) :
    Writer.proj de fuel (ctxOfEnv dim env) dim mzW
      = BaseUCom.proj ((GExpr.var "q0").eval env aenv) dim false := by
  have hq0 : toN (SExpr.evalF de fuel (ctxOfEnv dim env) (.var "q0"))
      = (GExpr.var "q0").eval env aenv := by
    simp only [SExpr.evalF, ctxOfEnv_lookupVar dim env aenv "q0" (by decide), toN, toI_natCast,
      Int.toNat_natCast]
  show (1 : Square dim)
      * BaseUCom.proj (0 + toN (SExpr.evalF de fuel (ctxOfEnv dim env) (.var "q0"))) dim false = _
  rw [hq0, Nat.zero_add, Matrix.one_mul]

/-- ★★★★ **`mz` ⊨ ITS SPEC**, for every measurement-ancilla placement that is in range and off
the two wires the gadget names.  The proof is one support transformer (`mz_lands_in_zero`) on
the pinned compilation. -/
theorem mz_ppmSpecSat_of_measAnc (de : DefEnv) (fuel : Nat) (genv : PPMGadgetEnv)
    (aenv : ArrEnv) (ab mb ma : GExpr)
    (hma : ∀ (dim : Nat) (env : VarEnv), mz.pre de fuel (ctxOfEnv dim env) →
      ma.eval env aenv < dim
        ∧ ma.eval env aenv ≠ (GExpr.var "q0").eval env aenv
        ∧ ma.eval env aenv ≠ (GExpr.var "cb").eval env aenv) :
    ppmSpecSat mz de fuel genv 8 aenv ab mb ma mzBodyP := by
  intro dim env hpre
  obtain ⟨hq, hcb, hqc⟩ := mz_pre_reads de fuel dim env aenv hpre
  obtain ⟨hma1, hma2, hma3⟩ := hma dim env hpre
  refine ⟨_, mz_lowers genv aenv dim env ab mb ma, ?_⟩
  -- open `specTriple` down to the writer arm
  unfold specTriple
  rw [mz_binders_pin]
  show (match mz.assumes, mz.ensures with
        | some pre, some post =>
            let ρin := Assertion.toVec de fuel (ctxOfEnv dim env) dim pre
                        * (Assertion.toVec de fuel (ctxOfEnv dim env) dim pre)ᴴ
            match Assertion.asWriter post with
            | some w => satisfiesWriter de fuel (ctxOfEnv dim env) dim w
                          (c_eval (mzComC dim ((GExpr.var "q0").eval env aenv) (ma.eval env aenv)
                            ((GExpr.var "cb").eval env aenv)) ρin)
            | none => satisfiesKetStab de fuel (ctxOfEnv dim env) dim post.ket
                        (c_eval (mzComC dim ((GExpr.var "q0").eval env aenv) (ma.eval env aenv)
                            ((GExpr.var "cb").eval env aenv)) ρin)
        | _, _ => False)
  rw [mz_assumes_pin, mz_ensures_pin]
  show satisfiesWriter de fuel (ctxOfEnv dim env) dim mzW
        (c_eval (mzComC dim ((GExpr.var "q0").eval env aenv) (ma.eval env aenv)
            ((GExpr.var "cb").eval env aenv))
          (Ket.toVec de fuel (ctxOfEnv dim env) dim mzKet
            * (Ket.toVec de fuel (ctxOfEnv dim env) dim mzKet)ᴴ))
  simp only [satisfiesWriter]
  rw [mz_writer_proj de fuel dim env aenv, BaseUCom.proj_conjTranspose]
  exact mz_lands_in_zero dim _ _ _ hq hma1 (by omega) (Ne.symm hma2) (by omega) hma3 _
    (mz_input_clean de fuel dim env aenv _ hma1 hma2)
    (mz_input_clean de fuel dim env aenv _ (by omega) (by omega))

/-- ★★★ **AT THE CANONICAL PLACEMENT `measAnc := cb + 1`** the hypothesis is the parsed
`requires`: `cb + 2 ≤ dim` is the room for the ancilla and `q0 + 1 ≤ cb` keeps it off `q0`. -/
theorem mz_ppmSpecSat_at_cb_succ (de : DefEnv) (fuel : Nat) (genv : PPMGadgetEnv)
    (aenv : ArrEnv) (ab mb : GExpr) :
    ppmSpecSat mz de fuel genv 8 aenv ab mb (.add (.var "cb") (.lit 1)) mzBodyP := by
  apply mz_ppmSpecSat_of_measAnc
  intro dim env hpre
  obtain ⟨hq, hcb, hqc⟩ := mz_pre_reads de fuel dim env aenv hpre
  -- ⚠ `simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]` would also open the `.var` arms and desynchronise the atoms.
  rw [show (GExpr.add (.var "cb") (.lit 1)).eval env aenv = (GExpr.var "cb").eval env aenv + 1
        from rfl]
  omega

/-! ## §7 NON-VACUITY -/

/-- The `requires` is inhabited: `dim = 3`, `q0 = 0`, `cb = 1`, `phaseDen = 1`. -/
theorem mz_is_satisfiable (de : DefEnv) (fuel : Nat) : ppmSpecSat_nonvacuous mz de fuel := by
  refine ⟨3, [("q0", 0), ("cb", 1), ("phaseDen", 1)], ?_⟩
  unfold SpecBlock.pre
  rw [mz_binders_pin]
  show SProp'.holds de fuel _ mz.requires
  rw [mz_requires_pin]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, ctxOfEnv, Ctx.lookupVar, toI]

/-- ⚠⚠ **THE COMPANION DEFECT.**  With the measurement ancilla OUT OF RANGE the compiled channel
is identically zero, so the writer arm holds for nothing — a row stated without `hma` would be
"proved" here and mean nothing (`WriterArmVacuity`). -/
theorem mz_vacuous_when_measAnc_out_of_range (dim q c ma : Nat) (hma : dim ≤ ma)
    (ρ : DensityMat dim) : c_eval (mzComC dim q ma c) ρ = 0 := by
  unfold mzComC
  simp only [c_eval_useq, c_eval_skip, meas_out_of_range_is_zero hma, c_eval_zero]

/-- …and therefore `specTriple` holds there for FREE — the vacuity, exhibited. -/
theorem mz_specTriple_vacuous_out_of_range (de : DefEnv) (fuel dim : Nat) (env : VarEnv)
    (q c ma : Nat) (hma : dim ≤ ma) :
    specTriple mz de fuel (ctxOfEnv dim env) dim (mzComC dim q ma c) :=
  specTriple_holds_of_zero_channel mz de fuel (ctxOfEnv dim env) dim (mzComC dim q ma c)
    _ _ mzW mz_binders_pin mz_assumes_pin mz_ensures_pin rfl
    (mz_vacuous_when_measAnc_out_of_range dim q c ma hma)

end FormalRV.Examples.Primer.MzPPMSpecSat
