/-
  FormalRV.PPM.Proofs.PrimerMz
  ────────────────────────────
  **`01_primer.qppm`'s `mz` — THE FIRST MEASURING GADGET IN THE ORIGINAL TWELVE WHOSE COMPILED
  CHANNEL IS PROVED EQUAL TO ITS SOURCE CHANNEL.**

  Rungs 1–5 (`SmallPauli`) are pure-frame and close with unconditional `CEq`.  Every gadget in
  `PPM/Examples` measures.  This is the first one bridged, and it is bridged against the artifact on
  disk — the `Circ` shape in §2 is `decide`d out of the real parse, not transcribed.

  ## THE TWO SIDES

      .qppm   measure Z q[q0] -> c[cb] ⨾ when c[cb]: frame X q[q0]
      .prog   Circ.mzInto q0 cb           (= measure q0 cb ⨾ cif cb (X q0))

  and `toCircFresh` does NOT emit a direct measurement for the first: it copies onto a fresh
  ancilla, measures THAT, and copies back.  `MeasBridge` §2–§3 is the identity that closes the gap;
  this file supplies the artifact and the wiring.

  ## ⚠ WHAT IS AND IS NOT CLAIMED

  §3 proves the two CHANNELS agree on clean-ancilla states.  Composed with `Corpus.Primer.mz_correct`
  — the `.prog` triple, already proved — that is everything the meta theorem needs about this gadget
  EXCEPT the `ppmSpecSat` wrapper, which still wants a `CircAgreeOn` driver (`ExactLowering` §4g is
  stated for unconditional `CircAgree`).  ◻ That driver is the one remaining step, and it is
  plumbing, not mathematics.
-/
import FormalRV.PPM.Proofs.MeasBridge
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.QParamSpec.Corpus.Primer.Proof
import FormalRV.PPM.Proofs.TransportDriver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.PrimerMz

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo
open Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.PPM.Proofs.ExactLowering
open FormalRV.PPM.Proofs.MeasBridge
open FormalRV.PPM.Proofs.TransportDriver

/-! ## §1 THE ARTIFACT -/

qppm_file_def primerQppm from "FormalRV/PPM/Examples/01_primer.qppm"

/-- The `mz` gadget's body, lifted out of the parse. -/
def mzBody : Option PPMSymN :=
  (primerQppm.gadgets.find? (fun g => g.name == "mz")).map (fun g => g.body)

/-! ## §2 ★★★ THE COMPILED SHAPE — `decide`d against the parse, not transcribed

⚠ THIS IS THE STEP THAT MAKES §3 A THEOREM ABOUT THE ARTIFACT.  Without it §3 would be a theorem
about a shape that might occur nowhere.  The `skip`s and the `add (lit 0)` are the compiler's own
residue.  ★ Note the ancilla wire is `measAnc` UNSHIFTED — `toCircFresh` does not offset it by
`ancBase`, and writing the pin by eye would have got that wrong. -/
theorem mzBody_toCirc :
    mzBody.bind (toCircFresh (.var "ab") (.var "mb") (.var "anc"))
      = some
        (Circ.seq
          (Circ.seq (Circ.seq Circ.skip Circ.skip)
            (Circ.seq
              (Circ.seq Circ.skip (Circ.CX (.add (.lit 0) (.var "q0")) (.var "anc")))
              (Circ.seq (Circ.measure (.var "anc") (.var "cb"))
                (Circ.seq
                  (Circ.seq Circ.skip (Circ.CX (.add (.lit 0) (.var "q0")) (.var "anc")))
                  (Circ.seq Circ.skip Circ.skip)))))
          (Circ.cif (.var "cb")
            (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.var "q0")))))) := by decide

/-! ## §3 ★★★★★★ **THE COMPILED CHANNEL IS THE SOURCE CHANNEL** -/

/-- ★★★★★★ **`mz`'s COMPILED CHANNEL AGREES WITH `Circ.mzInto`'s, ON EVERY CLEAN-ANCILLA STATE.**

The right-hand side is verbatim the `Com` that `Corpus.Primer.mz_correct` proves the triple for
(`Proof.lean` ~L1975), so the two compose with no reshaping.

★ THE PROOF IS THREE LINES BECAUSE THE `skip`s VANISH DEFINITIONALLY: `c_eval (useq cskip C)` and
`c_eval (useq C cskip)` are both `c_eval C` by `rfl`, and that holds THROUGH the `meas` arms too,
so the compiler's residue costs nothing.  What is left is exactly `MeasBridge` §3. -/
theorem mz_channels_agree (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim) (hR : R < dim)
    (hQA : Q ≠ A) (hRQ : R ≠ Q) (hRA : R ≠ A) :
    CEqOn (CleanAt dim A)
      (Com.useq
        (Com.useq (Com.useq Com.cskip Com.cskip)
          (Com.useq
            (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
            (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
              (Com.useq
                (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
                (Com.useq Com.cskip Com.cskip)))))
        (Com.meas R (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip))
      (Com.useq (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip)
                (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip)) := by
  intro ρ hρ
  show c_eval (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip)
        (c_eval
          (Com.useq (Com.embedU (BaseUCom.CNOT Q A))
            (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
                      (Com.embedU (BaseUCom.CNOT Q A)))) ρ)
      = c_eval (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip)
          (c_eval (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip) ρ)
  rw [cEqOn_meas_through_ancilla_X dim Q A R hQ hA hR hQA hRQ hRA ρ hρ]

/-- ⚠⚠ **AND THE TWO CIRCUITS ARE NOT EQUAL AS TERMS.**  Without this, §3 could be read as "the
compiler is the identity on `mz`", which is false — the compiled form measures a DIFFERENT WIRE
(the ancilla `A`, not the data qubit `Q`).  Agreement is of CHANNELS, and only on clean states.
★ It needs NO wire hypothesis at all — the two terms differ structurally, whatever the wires. -/
theorem compiled_differs_from_source (dim Q A R : Nat) :
    (Com.useq
      (Com.useq (Com.useq Com.cskip Com.cskip)
        (Com.useq
          (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
          (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
            (Com.useq
              (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
              (Com.useq Com.cskip Com.cskip)))))
      (Com.meas R (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip) : BaseCom dim)
    ≠ Com.useq (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip)
               (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip) := by
  intro h
  exact absurd (Com.useq.injEq _ _ _ _ ▸ h) (by simp)

#print axioms mzBody_toCirc
#print axioms mz_channels_agree


/-! ## §4 ★★★★★ **THE ANCILLA IS CLEAN — BECAUSE THE `assumes` KET DOES NOT NAME IT**

★★ `mz_correct` already needs this at the RECORD wire and proves it inline.  The measurement
bridge needs the SAME fact at the ANCILLA wire, so it is worth stating once, for an arbitrary wire
off the band.  That is the general shape: **any wire the `assumes` ket does not name is `|0⟩`**,
because `Ket.toVec`'s ambient assignment is `fun _ => false`. -/

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.QParamSpec.Meaning in
/-- `mz`'s `assumes` ket, as `01_primer.prog` parses it (`CorpusPrimer.mz_assumes`). -/
def mzKA : Ket :=
  (Ket.smul (SExpr.cos (SExpr.var "theta"))
      (.w (.ketConst false (.one .q (.var "q0"))))).add
  (Ket.smul (SExpr.mul (SExpr.omega (.var "phaseNum") (.var "phaseDen"))
              (SExpr.sin (.var "theta")))
      (.w (.ketConst true (.one .q (.var "q0")))))

theorem mzKA_is_the_assumes :
    FormalRV.QParamSpec.CorpusPrimer.mzReq.assumes = some { ket := mzKA } := rfl

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.QParamSpec.Meaning in
open FormalRV.QParamSpec.CorpusRail in
/-- ★★★ **EVERY WIRE OFF THE `assumes` BAND READS `|0⟩`.**  Both basis legs of the superposition
write only the band `q[q0] = [Q]`, so a wire `W ≠ Q` keeps the ambient `false`.  ⚠ The
`theta`/`phaseNum`/`phaseDen` scalars are never evaluated — they ride through `toVec_smul`
untouched, exactly as in `mz_correct`. -/
theorem mz_vec_zero_off_band (de : DefEnv) (fuel : Nat) (c : Ctx) (dim Q W : Nat)
    (hQ : toN (SExpr.evalF de fuel c (SExpr.var "q0")) = Q)
    (hWd : W < dim) (hQW : Q ≠ W) :
    BaseUCom.proj W dim false * Ket.toVec de fuel c dim mzKA
      = Ket.toVec de fuel c dim mzKA := by
  have hw : Band.wires de fuel c (Band.one Space.q (SExpr.var "q0")) = [Q] := by
    simp [Band.wires, hQ]
  have hb : ∀ bit : Bool,
      basisOf de fuel c (Writer.ketConst bit (Band.one Space.q (SExpr.var "q0")))
        (fun _ => false) W = false := by
    intro bit
    simp [basisOf, hw, setAt, Ne.symm hQW]
  rw [mzKA, toVec_add, toVec_smul, toVec_smul,
    toVec_of_isBasis _ _ _ _ _ rfl, toVec_of_isBasis _ _ _ _ _ rfl,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    proj_false_on_f_to_vec dim W hWd _, proj_false_on_f_to_vec dim W hWd _,
    hb false, hb true]
  simp

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.QParamSpec.Meaning in
/-- ★★★★ **`CleanAt` AT THE ANCILLA, FOR FREE.**  `MeasBridge` §4 turns the vector fact into the
two-sided density fact; nothing about measurement appears. -/
theorem mz_cleanAt (de : DefEnv) (fuel : Nat) (c : Ctx) (dim Q W : Nat)
    (hQ : toN (SExpr.evalF de fuel c (SExpr.var "q0")) = Q)
    (hWd : W < dim) (hQW : Q ≠ W) :
    CleanAt dim W
      (Ket.toVec de fuel c dim mzKA * (Ket.toVec de fuel c dim mzKA)ᴴ) :=
  cleanAt_of_vec dim W _ (mz_vec_zero_off_band de fuel c dim Q W hQ hWd hQW)

#print axioms mz_cleanAt


/-! ## §5 ★★★★★★ **`mz`'s `ppmSpecSat` — AND A REAL GAP IN THE OBLIGATION, NAMED**

⚠⚠⚠ **`ppmSpecSat`'s PRECONDITION COVERS THE *PROGRAM* PARAMETERS AND NOT THE *COMPILATION*
PARAMETERS.**  `mz`'s `requires` is `q0 < dim ∧ 0 < phaseDen ∧ cb + 1 ≤ dim ∧ q0 + 1 ≤ cb` — it
says nothing about `measAnc`, because the ancilla base is a compiler input, not something a `.prog`
author writes.  So `ppmSpecSat b … measAnc p` at an ARBITRARY `measAnc` is **FALSE**: place the
measurement ancilla on `q0` and the compiled circuit measures the wrong wire.

★ THE HONEST STATEMENT CARRIES THE PLACEMENT DISCIPLINE AS A HYPOTHESIS.  `hplace` below is what
`toCircFresh`'s freshening is supposed to guarantee and what the obligation cannot currently see.
◻ OWED: either `ppmSpecSat` grows a compilation-parameter side condition, or `toCircFresh` gets a
theorem saying its `measAnc` avoids every program wire.  Until one exists this hypothesis is the
place the gap is visible — which is better than it being invisible. -/

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.QParamSpec.Meaning in
open FormalRV.QParamSpec.CorpusPrimer (mzReq mz_binders mz_correct) in
/-- ★★★★★★ **THE COMPILED `mz` SATISFIES THE SOURCE SPEC**, at every `dim` and every environment
the block's own `requires` admits, GIVEN the ancilla is placed off the program's wires.

★ THE THREE INGREDIENTS, ALL ALREADY PROVED: `mz_channels_agree` (§3, the compiled channel is the
source channel on clean-ancilla states), `mz_cleanAt` (§4, the `assumes` ket leaves the ancilla at
`|0⟩`), and `CorpusPrimer.mz_correct` (the `.prog` triple).  Nothing about what `mz` MEANS is
re-derived here — which is the whole point of the compiler framing. -/
theorem mz_triple_transports (de : DefEnv) (F : Nat) (c : Ctx) (dim Q A R : Nat)
    (hQd : Q < dim) (hAd : A < dim) (hRd : R < dim)
    (hQA : Q ≠ A) (hRQ : R ≠ Q) (hRA : R ≠ A)
    (hQ : toN (SExpr.evalF de F c (SExpr.var "q0")) = Q)
    (hRdim : R + 1 ≤ dim) (hQR : Q + 1 ≤ R) :
    specTriple mzReq de F c dim
      (Com.useq
        (Com.useq (Com.useq Com.cskip Com.cskip)
          (Com.useq
            (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
            (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
              (Com.useq
                (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
                (Com.useq Com.cskip Com.cskip)))))
        (Com.meas R (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip)) := by
  have hsrc := mz_correct de F c dim Q R hQ hRdim hQR
  have hclean : CleanAt dim A
      (Ket.toVec de F c dim mzKA * (Ket.toVec de F c dim mzKA)ᴴ) :=
    mz_cleanAt de F c dim Q A hQ hAd hQA
  have hEq := mz_channels_agree dim Q A R hQd hAd hRd hQA hRQ hRA _ hclean
  -- ★ `mzReq.binders = []`, so both triples ARE the `satisfiesWriter` statement, definitionally.
  have hsrc' : satisfiesWriter de F c dim
      (Writer.ketConst false (Band.one Space.q (SExpr.var "q0")))
      (FormalRV.Framework.BaseCom.c_eval
        (Com.useq (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip)
                  (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip))
        (Ket.toVec de F c dim mzKA * (Ket.toVec de F c dim mzKA)ᴴ)) := hsrc
  show satisfiesWriter de F c dim
      (Writer.ketConst false (Band.one Space.q (SExpr.var "q0")))
      (FormalRV.Framework.BaseCom.c_eval _
        (Ket.toVec de F c dim mzKA * (Ket.toVec de F c dim mzKA)ᴴ))
  rw [hEq]
  exact hsrc'

#print axioms mz_triple_transports


/-! ## §6 THE LOWERING, PARAMETRIC IN THE COMPILATION OFFSETS

★ §2's pin is `decide`d at three concrete `GExpr`s.  The obligation quantifies over none of them,
but a theorem about `ppmSpecSat` must supply whatever the compiler was given — so the pin is
restated with the offsets ABSTRACT.  ★★ It is `rfl`: `toCircFresh` plugs the offsets in
structurally and never inspects them, and `ab`/`mb` do not appear in the result at all. -/

def mzP : PPMSymN :=
  (PPMSymN.measP [{ qubit := .var "q0", kind := FormalRV.PPM.Prog.PKind.z, reg := PReg.q }]
      { idx := .var "cb", reg := CReg.c }).app
    (PPMSymN.cond { idx := .var "cb", reg := CReg.c }
      (PPMSymN.frameP [{ qubit := .var "q0", kind := FormalRV.PPM.Prog.PKind.x, reg := PReg.q }]))

theorem mzBody_is_mzP : mzBody = some mzP := by decide

theorem mzP_toCirc (ab mb anc : GExpr) :
    toCircFresh ab mb anc mzP
      = some
        (Circ.seq
          (Circ.seq (Circ.seq Circ.skip Circ.skip)
            (Circ.seq
              (Circ.seq Circ.skip (Circ.CX (.add (.lit 0) (.var "q0")) anc))
              (Circ.seq (Circ.measure anc (.var "cb"))
                (Circ.seq
                  (Circ.seq Circ.skip (Circ.CX (.add (.lit 0) (.var "q0")) anc))
                  (Circ.seq Circ.skip Circ.skip)))))
          (Circ.cif (.var "cb")
            (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.var "q0")))))) := rfl

/-- `mz` contains no gadget call, so inlining is the identity at every fuel. -/
theorem mzP_inline_id (genv : PPMGadgetEnv) (ifuel : Nat) :
    inlineCalls genv ifuel mzP = mzP := by
  rcases ifuel with _ | _ | _ | j <;> rfl


/-- The `Com` the compiler's `mz` lowers to at offset `0`, named so §7 never hands the elaborator a
metavariable to unify against it.  ⚠ Doing so blew the elaboration stack — the defeq check on the
implicit `∃`-witness is not something to leave to unification. -/
noncomputable def mzCom (dim Q A R : Nat) : BaseCom dim :=
  Com.useq
    (Com.useq (Com.useq Com.cskip Com.cskip)
      (Com.useq
        (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
        (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
          (Com.useq
            (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
            (Com.useq Com.cskip Com.cskip)))))
    (Com.meas R (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip)

/-! ## §7 ★★★★★★ **`ppmSpecSat` FOR `mz` — THE FIRST ONE IN THE ORIGINAL TWELVE** -/

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.QParamSpec.Meaning in
open FormalRV.QParamSpec.CorpusPrimer (mzReq mz_binders) in
theorem mz_requires_pin :
    mzReq.requires
      = SProp'.and (.cmp .lt (.var "q0") (.var "dim"))
          (SProp'.and (.cmp .lt (.lit 0) (.var "phaseDen"))
            (SProp'.and (.cmp .le ((SExpr.var "cb").add (.lit 1)) (.var "dim"))
              (.cmp .le ((SExpr.var "q0").add (.lit 1)) (.var "cb")))) := rfl

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.CorpusPrimer (mzReq mz_binders) in
open FormalRV.QParamSpec.CorpusRail in
/-- ★★★★ **THE WIRE FACTS, ONCE.**  Everything `mz`'s rows need out of the block's own `requires`,
extracted so §7 and §9 share it instead of each re-deriving four `simp`-and-cast arguments.

⚠ `mzReq` IS A PARSE — reach its fields through `mz_binders`/`mz_requires_pin`, never by defeq;
`have h := hpre` at the wrong type unfolds the whole file parse and blows the elaboration stack. -/
theorem mz_wire_facts (de : DefEnv) (F : Nat) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (hpre : mzReq.pre de F (Obligation.ctxOfEnv dim env)) :
    (GExpr.var "q0").eval env aenv < dim
    ∧ (GExpr.var "cb").eval env aenv < dim
    ∧ (GExpr.var "q0").eval env aenv < (GExpr.var "cb").eval env aenv
    ∧ SExpr.evalF de F (Obligation.ctxOfEnv dim env) (SExpr.var "q0")
        = (((GExpr.var "q0").eval env aenv : ℕ) : ℂ) := by
  have hlkQ : (Obligation.ctxOfEnv dim env).lookupVar "q0" = (((GExpr.var "q0").eval env aenv : ℕ) : ℂ) :=
    Obligation.ctxOfEnv_lookupVar dim env aenv "q0" (by decide)
  have hlkR : (Obligation.ctxOfEnv dim env).lookupVar "cb" = (((GExpr.var "cb").eval env aenv : ℕ) : ℂ) :=
    Obligation.ctxOfEnv_lookupVar dim env aenv "cb" (by decide)
  have hqv : SExpr.evalF de F (Obligation.ctxOfEnv dim env) (SExpr.var "q0")
      = (((GExpr.var "q0").eval env aenv : ℕ) : ℂ) := valN_var _ _ _ _ _ hlkQ
  have hrv : SExpr.evalF de F (Obligation.ctxOfEnv dim env) (SExpr.var "cb")
      = (((GExpr.var "cb").eval env aenv : ℕ) : ℂ) := valN_var _ _ _ _ _ hlkR
  -- ★ the block's own `requires`, conjunct for conjunct
  --   ⚠ `mzReq` IS A PARSE, so reach its fields through the PROVED equations (`mz_binders`,
  --   `mz_requires_pin`) and never by defeq — `have hh := hpre` forces the elaborator to unfold the
  --   whole file parse and BLOWS THE STACK.  Measured.
  have hh : SProp'.holds de F (Obligation.ctxOfEnv dim env) mzReq.requires := by
    have h0 := hpre
    unfold SpecBlock.pre at h0
    rw [mz_binders] at h0
    exact h0
  rw [mz_requires_pin] at hh
  obtain ⟨hQd, -, hRd, hQR⟩ := hh
  have hQdim : (GExpr.var "q0").eval env aenv < dim := by
    simp only [SProp'.holds, SExpr.evalF, CmpOp.rel, hqv, ctxOfEnv_lookupVar_dim] at hQd
    simpa [toI_natCast] using hQd
  have hRdim : (GExpr.var "cb").eval env aenv < dim := by
    simp only [SProp'.holds, SExpr.evalF, CmpOp.rel, hrv, ctxOfEnv_lookupVar_dim] at hRd
    -- ⚠ `← Nat.cast_add_one` AS A SIMP LEMMA LOOPS against simp's own cast set and blows the
    --   elaboration stack.  Measured.  A targeted `rw` does the same job and terminates.
    have h1 : toI ((((GExpr.var "cb").eval env aenv + 1 : ℕ) : ℂ)) ≤ toI (((dim : ℕ)) : ℂ) := by
      rw [Nat.cast_add]; exact hRd
    rw [toI_natCast, toI_natCast] at h1
    omega
  have hQlt : (GExpr.var "q0").eval env aenv < (GExpr.var "cb").eval env aenv := by
    simp only [SProp'.holds, SExpr.evalF, CmpOp.rel, hqv, hrv] at hQR
    have h1 : toI ((((GExpr.var "q0").eval env aenv + 1 : ℕ) : ℂ))
        ≤ toI ((((GExpr.var "cb").eval env aenv : ℕ)) : ℂ) := by
      rw [Nat.cast_add]; exact hQR
    rw [toI_natCast, toI_natCast] at h1
    omega
  exact ⟨hQdim, hRdim, hQlt, hqv⟩

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.QParamSpec.Meaning in
open FormalRV.QParamSpec.CorpusPrimer (mzReq mz_binders) in
open FormalRV.QParamSpec.CorpusRail in
/-- ★★★★★★ **`01_primer.qppm`'s `mz` SATISFIES ITS SOURCE SPEC.**

⚠⚠⚠ `hplace` IS NOT BOOKKEEPING — IT IS THE GAP §5 NAMES, MADE INTO A HYPOTHESIS.  The block's
`requires` constrains `q0`, `cb` and `dim`; it cannot constrain `anc`, because the ancilla base is
a COMPILER input and no `.prog` author writes it.  Without `hplace` the statement is FALSE (place
the ancilla on `q0` and the compiled circuit measures the wrong wire), so a caller must supply the
freshening discipline until `toCircFresh` carries a theorem that it holds.

◻ OWED, AND STATED PLAINLY: no anti-vacuity witness for `hplace` is shipped.  It CANNOT be
discharged from `requires` alone at any fixed `anc` — `requires` gives `cb + 1 ≤ dim`, not
`< dim`, so there is no room provably left over — which is the gap restated, not a proof gap here.
A caller establishes it by CONSTRUCTION (choose `dim` with ancilla room, place `anc` above the
program band).  Until `toCircFresh` carries that theorem, read this row as conditional. -/
theorem mz_qppm_spec_holds (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv) (ifuel : Nat)
    (aenv : ArrEnv) (ab mb anc : GExpr)
    (hplace : ∀ (dim : Nat) (env : VarEnv),
        mzReq.pre de F (Obligation.ctxOfEnv dim env) →
          anc.eval env aenv < dim
          ∧ (GExpr.var "q0").eval env aenv ≠ anc.eval env aenv
          ∧ (GExpr.var "cb").eval env aenv ≠ anc.eval env aenv) :
    Obligation.ppmSpecSat mzReq de F genv ifuel aenv ab mb anc mzP := by
  intro dim env hpre
  -- ★ the three value facts, from the parameter weld
  obtain ⟨hQdim, hRdim, hQlt, hqv⟩ := mz_wire_facts de F aenv dim env hpre
  obtain ⟨hAd, hQA, hRA⟩ := hplace dim env hpre
  refine ⟨mzCom dim (0 + (0 + (GExpr.var "q0").eval env aenv)) (0 + anc.eval env aenv)
            ((GExpr.var "cb").eval env aenv), ?_, ?_⟩
  · show (toCircFreshInlined genv ifuel ab mb anc mzP).bind _ = _
    rw [toCircFreshInlined, mzP_inline_id, mzP_toCirc]
    rfl
  · exact mz_triple_transports de F (Obligation.ctxOfEnv dim env) dim
      (0 + (0 + (GExpr.var "q0").eval env aenv)) (0 + anc.eval env aenv)
      ((GExpr.var "cb").eval env aenv)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [valN_toN hqv]) (by omega) (by omega)

#print axioms mz_qppm_spec_holds



/-! ## §9 ◻ **THE DRIVER-BASED VERSION OF THIS ROW IS OWED, AND THE OBSTACLE IS NAMED**

`TransportDriver.ppmSpecSat_of_progSpec_nil` is built and proved, and §7's four ingredients are
exactly its four hypotheses.  Routing this row through it nonetheless does NOT go through yet, for
one measured reason worth recording:

⚠⚠ **THE TWO LOWERINGS DISAGREE SYNTACTICALLY ON THE WIRE EXPRESSION.**  The COMPILED side reaches
`toBaseCom` as `CX (add (lit 0) (var "q0")) …`, so at offset `0` its wire is `0 + (0 + q0v)`.  The
SOURCE side (`Circ.mzInto (.var "q0") _`) gives `0 + q0v`.  They are propositionally equal and NOT
defeq — `Nat.add` recurses on its second argument, so `0 + x` does not reduce to `x`.  The driver
takes ONE wire for both sides, so a caller must normalise first.

◻ OWED: a wire-normalisation step in the driver (or a `toBaseCom` congruence along
`Nat.zero_add`).  Attempting it inline hit a `whnf` timeout, which is the third distinct symptom of
the same underlying hazard — forcing the elaborator to compute through a FILE PARSE.  ★ That is the
real lesson of this file and it is now recorded three times over: reach a parsed block's fields
through PROVED equations, never through defeq. -/

/-! ## §8 ★★★★★ **`10_DJ.qppm` SHARES THE PRIMER'S GADGET LIBRARY — SO THIS ROW IS A *DJ* ROW**

★★ MEASURED, THEN PROVED.  All twelve gadgets of `10_DJ.qppm` are byte-identical to
`01_primer.qppm`'s — DJ adds a `program` and no gadget.  So `mz` in DJ is not "the same kind of
gadget", it is THE SAME TERM, and §7 closes one of DJ's thirteen specs with nothing re-proved.

★ THE USEFUL CONSEQUENCE IS FORWARD-LOOKING: every gadget proof against the primer library is
automatically a DJ proof.  The library is where the leverage is, not the individual file. -/

qppm_file_def djQppm from "FormalRV/PPM/Examples/10_DJ.qppm"

/-- ★★★ **DJ'S GADGET LIBRARY *IS* THE PRIMER'S**, term for term. -/
theorem dj_shares_the_primer_library : djQppm.gadgets = primerQppm.gadgets := rfl

/-- ★ And in particular DJ's `mz` is the term §7 is about. -/
theorem dj_mz_is_mzP :
    (djQppm.gadgets.find? (fun g => g.name == "mz")).map (fun g => g.body) = some mzP := by
  rw [dj_shares_the_primer_library]
  exact mzBody_is_mzP

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.CorpusPrimer (mzReq) in
/-- ★★★★★★ **ONE OF `10_DJ.qppm`'s THIRTEEN SPECS, CLOSED.**  Stated at DJ's OWN gadget — the
`Option.some` peeled off `dj_mz_is_mzP` — so it is a theorem about that file, not a corollary a
reader has to transport by hand. -/
theorem dj_mz_qppm_spec_holds (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv) (ifuel : Nat)
    (aenv : ArrEnv) (ab mb anc : GExpr)
    (hplace : ∀ (dim : Nat) (env : VarEnv),
        mzReq.pre de F (Obligation.ctxOfEnv dim env) →
          anc.eval env aenv < dim
          ∧ (GExpr.var "q0").eval env aenv ≠ anc.eval env aenv
          ∧ (GExpr.var "cb").eval env aenv ≠ anc.eval env aenv)
    (g : PPMGadget) (hg : djQppm.gadgets.find? (fun g => g.name == "mz") = some g) :
    Obligation.ppmSpecSat mzReq de F genv ifuel aenv ab mb anc g.body := by
  have h : some g.body = some mzP := by rw [← dj_mz_is_mzP, hg]; rfl
  rw [Option.some.inj h]
  exact mz_qppm_spec_holds de F genv ifuel aenv ab mb anc hplace

#print axioms dj_shares_the_primer_library
#print axioms dj_mz_qppm_spec_holds

end FormalRV.PPM.Proofs.PrimerMz
