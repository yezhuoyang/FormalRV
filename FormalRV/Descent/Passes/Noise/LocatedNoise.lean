import FormalRV.Descent.Passes.Noise.NoisyPrinted
import FormalRV.Descent.Passes.Noise.LocationNoise

/-!
# Logical errors by location, at the PPM layer

`LogicalNoise.NoisyAs` charges each instruction the error of the whole machine and proves a
product bound `(1 + pL)^N_L · (1 + pT)^N_T − 1`.  Here the machine's run is the ideal program with
a noise channel inserted AFTER each located step and at each idle location:

* a **location** is one executed physical step (a logical measurement, a `|Y+>` preparation, a
  magic-state preparation) or one idle carrier-round;
* its noise `Nl` is a channel, trace preserving, and within `2·p` of the identity on every
  observable (`LocNoise p Nl`), `p` the rate of its kind (`pL`, `pT`, `pI`; `0` for a frame update);
* nothing is assumed about independence or about the noise being stochastic.

`LocatedAs.close`: such a realisation is within `2·(pL·N_L + pT·N_T + pI·v)` of the ideal program
on every observable — a SUM — with `N_L`, `N_T` the instruction counts of `LogicalNoise`
(`countL`, `countT`) and `v` the number of idle locations.  The ideal steps are trace
non-increasing because each realised step is a channel and its noise preserves trace.

`locatedRow_of`: the printed row

    ensures   A  within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ P ] ≥ q - E - (pL * N_L + pT * N_T + pI * N_I)

The outcome bound is half the trace-norm one; it needs the realisation to preserve the trace of
the valid input, which is an explicit hypothesis (`LocatedAs` does not imply it: an ideal step
that loses trace can be fed a different weight by the noise before it).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

/-! ## The noise specification and its realisations -/

section Model

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.AllocatedNormalization (controlWire)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving ComOK c_eval_trace_preserving)
open scoped Matrix ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-! ## The negated guard

`condNot c b` is allocated as `X w; cif w b; X w` on the record wire `w` the guard resolves to
(`ToCirc.allocCircAt`; command `FormalRV.QParamPPM.CczTeleport.condNotCom`, allocation facts
`AllocatedNormalization.condNot`/`condNot_inv`).  The record flips are classical: they carry no
location. -/

/-- The record flip of a negated guard: `X` on the record wire `k`. -/
noncomputable def recFlipCom (k : Nat) : BaseCom dim := Com.embedU (BaseUCom.X k)

/-- Its channel. -/
noncomputable def recFlip (k : Nat) : Square dim → Square dim := c_eval (recFlipCom (dim := dim) k)

theorem comOK_recFlip {k : Nat} (hk : k < dim) : ComOK (recFlipCom (dim := dim) k) :=
  .embedU (UCom.WellTyped.app1 hk)

theorem chan_recFlip {k : Nat} (hk : k < dim) : Chan (recFlip (dim := dim) k) :=
  chan_c_eval (comOK_recFlip hk)

theorem recFlip_trace {k : Nat} (hk : k < dim) (ρ : Square dim) : (recFlip k ρ).trace = ρ.trace :=
  c_eval_trace_preserving (comOK_recFlip hk) ρ

theorem c_eval_condNotCom (k : Nat) (Cb : BaseCom dim) (ρ : Square dim) :
    c_eval (FormalRV.QParamPPM.CczTeleport.condNotCom k Cb) ρ = recFlip k (c_eval (Com.meas k Cb Com.cskip) (recFlip k ρ)) := by
  simp only [FormalRV.QParamPPM.CczTeleport.condNotCom, recFlip, recFlipCom, c_eval_useq]

/-- **The located error rates of the PPM machine**, one per kind of location. -/
structure LocRates where
  /-- a logical measurement, a `|Y+>` preparation, a gate leaf -/
  pL : ℝ
  /-- a distilled magic-state preparation -/
  pT : ℝ
  /-- one idle carrier for one round -/
  pI : ℝ

/-- Rates are error bounds, so non-negative. -/
def LocRates.Nonneg (rs : LocRates) : Prop := 0 ≤ rs.pL ∧ 0 ≤ rs.pT ∧ 0 ≤ rs.pI

/-- The rate of one physical step (the kinds of `leafRate`). -/
def locRate (rs : LocRates) : QParamPPMAST → ℝ
  | .gate _ => rs.pL
  | .meas _ _ => rs.pL
  | .measP _ _ => rs.pL
  | .prepMagic .yState _ => rs.pL
  | .prepMagic .tState _ => rs.pT
  | .prepMagic .cczState _ => rs.pT
  | .prepAutoCcz _ => rs.pT
  | _ => 0

theorem locRate_nonneg {rs : LocRates} (hrs : rs.Nonneg) (x : QParamPPMAST) :
    0 ≤ locRate rs x := by
  obtain ⟨h1, h2, -⟩ := hrs
  unfold locRate
  split <;> first | exact h1 | exact h2 | exact le_rfl

/-- On a leaf the rate is the leaf's own counts. -/
theorem locRate_eq (rs : LocRates) (x : QParamPPMAST) (hx : isLeaf x = true) :
    locRate rs x = rs.pL * countL x + rs.pT * countT x := by
  cases x with
  | prepMagic sp a => cases sp <;> simp [locRate, countL, countT]
  | gate g => simp [locRate, countL, countT]
  | meas q c => simp [locRate, countL, countT]
  | measP ps c => simp [locRate, countL, countT]
  | frameP ps => simp [locRate, countL, countT]
  | parityC v n s q d => simp [locRate, countL, countT]
  | prepAutoCcz a => simp [locRate, countL, countT]
  | _ => simp [isLeaf] at hx

/-- **The noise at one location of rate `p`**: a channel, trace preserving, within `2·p` of the
identity on every observable.  `‖(Nl − id)(ρ)‖₁ ≤ 2·p·tr ρ`. -/
structure LocNoise (p : ℝ) (Nl : Square dim → Square dim) : Prop where
  chan : Chan Nl
  trace_eq : ∀ ρ : Square dim, (Nl ρ).trace = ρ.trace
  close : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
    ‖(O * (Nl ρ - ρ)).trace‖ ≤ 2 * p * ρ.trace.re

/-- No noise is noise of any non-negative rate. -/
theorem locNoise_id {p : ℝ} (hp : 0 ≤ p) : LocNoise p (id : Square dim → Square dim) :=
  ⟨chan_id, fun _ ↦ rfl, fun ρ hρ O _ ↦ by
    have := re_trace_nonneg hρ
    simp only [id, sub_self, Matrix.mul_zero, Matrix.trace_zero, norm_zero]
    positivity⟩

/-- **A location that fails with probability `p ≤ 1`**, applying some trace-preserving channel
`Ψ`, is noise of rate `p`. -/
theorem locNoise_stochastic {Ψ Nl : Square dim → Square dim} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hΨ : Chan Ψ) (hΨt : ∀ σ : Square dim, (Ψ σ).trace = σ.trace)
    (hN : ∀ σ, Nl σ = ((1 - p : ℝ) : ℂ) • σ + (p : ℂ) • Ψ σ) : LocNoise p Nl := by
  refine ⟨LocationNoise.chan_mix h0 h1 hΨ hN, fun ρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
  · rw [hN, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hΨt, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  · exact LocationNoise.stochastic_within h0 hΨ hN ρ hρ O hO

/-- **A located realisation of a ground program on a machine with the rates `rs`**, at the
allocator's placement and cursor; the last index counts its idle locations.  Each step is the
ideal step followed by the noise of its location; idle noise sits anywhere between steps. -/
inductive LocatedAs (rs : LocRates) (ae : ArrEnv) (dim : Nat) (env : VarEnv) :
    Placement → ACursor → ACursor → QParamPPMAST → (Square dim → Square dim) → Nat → Prop
  | leaf {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {C : BaseCom dim}
      {Nl : Square dim → Square dim} (hx : isLeaf x = true)
      (hA : AllocatedAs cfg s s' ae dim env x C) (hl : LocNoise (locRate rs x) Nl)
      (hc : Chan (Nl ∘ c_eval C)) :
      LocatedAs rs ae dim env cfg s s' x (Nl ∘ c_eval C) 0
  | idleAfter {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST}
      {N Nl : Square dim → Square dim} {v : Nat}
      (h : LocatedAs rs ae dim env cfg s s' x N v) (hl : LocNoise rs.pI Nl) :
      LocatedAs rs ae dim env cfg s s' x (Nl ∘ N) (v + 1)
  | idleBefore {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST}
      {N Nl : Square dim → Square dim} {v : Nat}
      (h : LocatedAs rs ae dim env cfg s s' x N v) (hl : LocNoise rs.pI Nl) :
      LocatedAs rs ae dim env cfg s s' x (N ∘ Nl) (v + 1)
  | nop {cfg : Placement} {s : ACursor} : LocatedAs rs ae dim env cfg s s .nop id 0
  | app {cfg : Placement} {s0 s1 s2 : ACursor} {a b : QParamPPMAST}
      {Na Nb : Square dim → Square dim} {va vb : Nat}
      (ha : LocatedAs rs ae dim env cfg s0 s1 a Na va)
      (hb : LocatedAs rs ae dim env cfg s1 s2 b Nb vb) :
      LocatedAs rs ae dim env cfg s0 s2 (.app a b) (Nb ∘ Na) (va + vb)
  | cond {cfg : Placement} {s s' : ACursor} {c : CSite} {w : GExpr} {b : QParamPPMAST}
      {Nb : Square dim → Square dim} {v : Nat}
      (hw : controlWire s c = some w) (hb : LocatedAs rs ae dim env cfg s s' b Nb v) :
      LocatedAs rs ae dim env cfg s s' (.cond c b) (condMap (w.eval env ae) Nb) v
  /-- A negated guard: the record flipped, the body's realisation on its `1` branch, the record
  flipped back.  The flips are classical and carry no location. -/
  | condNot {cfg : Placement} {s s' : ACursor} {c : CSite} {w : GExpr} {b : QParamPPMAST}
      {Nb : Square dim → Square dim} {v : Nat}
      (hw : controlWire s c = some w) (hk : w.eval env ae < dim)
      (hb : LocatedAs rs ae dim env cfg s s' b Nb v) :
      LocatedAs rs ae dim env cfg s s' (.condNot c b)
        (recFlip (w.eval env ae) ∘ condMap (w.eval env ae) Nb ∘ recFlip (w.eval env ae)) v
  | embed {cfg : Placement} {s s' : ACursor} {o : GExpr} {b : QParamPPMAST}
      {N : Square dim → Square dim} {v : Nat}
      (hb : LocatedAs rs ae dim env { cfg with dataOff := .add cfg.dataOff o } s s' b N v) :
      LocatedAs rs ae dim env cfg s s' (.embed o b) N v

/-! ## Accumulation -/

/-- **The located sum** `pL·N_L + pT·N_T + pI·v` of a ground program with `v` idle locations. -/
def locSum (rs : LocRates) (x : QParamPPMAST) (v : Nat) : ℝ :=
  rs.pL * countL x + rs.pT * countT x + rs.pI * v

theorem locSum_nonneg {rs : LocRates} (hrs : rs.Nonneg) (x : QParamPPMAST) (v : Nat) :
    0 ≤ locSum rs x v := by
  obtain ⟨h1, h2, h3⟩ := hrs
  exact add_nonneg (add_nonneg (mul_nonneg h1 (Nat.cast_nonneg _))
    (mul_nonneg h2 (Nat.cast_nonneg _))) (mul_nonneg h3 (Nat.cast_nonneg _))

theorem locSum_mono {rs : LocRates} (hrs : rs.Nonneg) (x : QParamPPMAST) {v V : Nat}
    (h : v ≤ V) : locSum rs x v ≤ locSum rs x V := by
  have hc : (v : ℝ) ≤ V := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left hc hrs.2.2
  simp only [locSum]
  linarith

/-- The `when` step: a body realisation within `2·L` of its ideal command gives a guarded
realisation within `2·L` of the guarded command, and the guarded command loses no trace. -/
theorem cond_step {k : Nat} {Nb : Square dim → Square dim} {Cb : BaseCom dim} {L : ℝ}
    (hL : 0 ≤ L) (cNb : Chan Nb)
    (trb : ∀ ρ : Square dim, ρ.PosSemidef → (c_eval Cb ρ).trace.re ≤ ρ.trace.re)
    (erb : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (Nb ρ - c_eval Cb ρ)).trace‖ ≤ 2 * L * ρ.trace.re) :
    Chan (condMap k Nb) ∧
      (∀ ρ : Square dim, ρ.PosSemidef →
        (c_eval (Com.meas k Cb Com.cskip) ρ).trace.re ≤ ρ.trace.re) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (condMap k Nb ρ - c_eval (Com.meas k Cb Com.cskip) ρ)).trace‖ ≤
          2 * L * ρ.trace.re := by
  refine ⟨chan_branch k cNb chan_id, fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
  · have hP := branch_psd (dim := dim) k true hρ
    have t := trb _ hP
    have hs := branch_trace_le (dim := dim) k hρ
    simp only [c_eval_meas, c_eval_skip, Matrix.trace_add, Complex.add_re]
    linarith
  · have hP := branch_psd (dim := dim) k true hρ
    have hQ := branch_psd (dim := dim) k false hρ
    have hs := branch_trace_le (dim := dim) k hρ
    have q0 := re_trace_nonneg hQ
    have nb : 0 ≤ 2 * L := by linarith
    have e : condMap k Nb ρ - c_eval (Com.meas k Cb Com.cskip) ρ =
        Nb (BaseUCom.proj k dim true * ρ * (BaseUCom.proj k dim true)ᴴ) -
          c_eval Cb (BaseUCom.proj k dim true * ρ * (BaseUCom.proj k dim true)ᴴ) := by
      simp only [condMap, c_eval_meas, c_eval_skip]
      abel
    rw [e]
    calc _ ≤ 2 * L * (BaseUCom.proj k dim true * ρ * (BaseUCom.proj k dim true)ᴴ).trace.re :=
          erb _ hP O hO
      _ ≤ 2 * L * ρ.trace.re := mul_le_mul_of_nonneg_left (by linarith) nb

/-- Conjugating by a trace-preserving channel `F` (the record flips) keeps a step's bounds. -/
theorem conj_step {F M I : Square dim → Square dim} {L : ℝ} (cF : Chan F)
    (tF : ∀ ρ : Square dim, (F ρ).trace = ρ.trace) (cM : Chan M)
    (tI : ∀ ρ : Square dim, ρ.PosSemidef → (I ρ).trace.re ≤ ρ.trace.re)
    (er : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (M ρ - I ρ)).trace‖ ≤ 2 * L * ρ.trace.re) :
    Chan (F ∘ M ∘ F) ∧
      (∀ ρ : Square dim, ρ.PosSemidef → (F (I (F ρ))).trace.re ≤ ρ.trace.re) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (F (M (F ρ)) - F (I (F ρ)))).trace‖ ≤ 2 * L * ρ.trace.re := by
  refine ⟨cF.comp (cM.comp cF), fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
  · have h := tI _ (cF.psd ρ hρ)
    rw [tF] at h
    rw [tF]
    exact h
  · obtain ⟨O', hO', eO⟩ := cF.dual O hO
    have e : (O * (F (M (F ρ)) - F (I (F ρ)))).trace = (O' * (M (F ρ) - I (F ρ))).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, eO, eO, Matrix.mul_sub, Matrix.trace_sub]
    rw [e]
    have h := er _ (cF.psd ρ hρ) O' hO'
    rwa [tF] at h

/-- **Located errors add.**  A located realisation of an allocated ground program is a channel
within `2·(pL·N_L + pT·N_T + pI·v)` of the ideal one on every observable; and the ideal channel is
trace non-increasing. -/
theorem LocatedAs.close {rs : LocRates} (hrs : rs.Nonneg) {ae : ArrEnv} {env : VarEnv}
    {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {N : Square dim → Square dim} {v : Nat}
    (h : LocatedAs rs ae dim env cfg s s' x N v) :
    ∃ C : BaseCom dim, AllocatedAs cfg s s' ae dim env x C ∧ Chan N ∧
      (∀ ρ : Square dim, ρ.PosSemidef → (c_eval C ρ).trace.re ≤ ρ.trace.re) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ 2 * locSum rs x v * ρ.trace.re := by
  induction h with
  | @leaf cfg s s' x C Nl hx hA hl hc =>
    have hr : 0 ≤ locRate rs x := locRate_nonneg hrs x
    have tC : ∀ ρ : Square dim, ρ.PosSemidef → (c_eval C ρ).trace.re ≤ ρ.trace.re := fun ρ hρ ↦ by
      have h1 : (Nl (c_eval C ρ)).trace.re ≤ ρ.trace.re := hc.trace_le ρ hρ
      rwa [hl.trace_eq] at h1
    refine ⟨C, hA, hc, tC, fun ρ hρ O hO ↦ ?_⟩
    have hσ := c_eval_psd_preserving C ρ hρ
    have b : ‖(O * (Nl (c_eval C ρ) - c_eval C ρ)).trace‖ ≤
        2 * locRate rs x * (c_eval C ρ).trace.re := hl.close _ hσ O hO
    have e : locSum rs x 0 = locRate rs x := by simp [locSum, locRate_eq rs x hx]
    rw [e]
    exact b.trans (mul_le_mul_of_nonneg_left (tC ρ hρ) (by linarith))
  | @idleAfter cfg s s' x N Nl v h hl ih =>
    obtain ⟨C, hC, cN, tC, er⟩ := ih
    refine ⟨C, hC, hl.chan.comp cN, tC, fun ρ hρ O hO ↦ ?_⟩
    have hσ := cN.psd ρ hρ
    have b1 := hl.close _ hσ O hO
    have b2 := er ρ hρ O hO
    have t := cN.trace_le ρ hρ
    have h2 : 0 ≤ 2 * rs.pI := by linarith [hrs.2.2]
    have e : (O * ((Nl ∘ N) ρ - c_eval C ρ)).trace =
        (O * (Nl (N ρ) - N ρ)).trace + (O * (N ρ - c_eval C ρ)).trace := by
      simp only [Function.comp, Matrix.mul_sub, Matrix.trace_sub]
      ring
    rw [e]
    calc _ ≤ ‖(O * (Nl (N ρ) - N ρ)).trace‖ + ‖(O * (N ρ - c_eval C ρ)).trace‖ := norm_add_le _ _
      _ ≤ 2 * rs.pI * (N ρ).trace.re + 2 * locSum rs x v * ρ.trace.re := add_le_add b1 b2
      _ ≤ 2 * rs.pI * ρ.trace.re + 2 * locSum rs x v * ρ.trace.re :=
        add_le_add (mul_le_mul_of_nonneg_left t h2) le_rfl
      _ = _ := by simp only [locSum]; push_cast; ring
  | @idleBefore cfg s s' x N Nl v h hl ih =>
    obtain ⟨C, hC, cN, tC, er⟩ := ih
    refine ⟨C, hC, cN.comp hl.chan, tC, fun ρ hρ O hO ↦ ?_⟩
    obtain ⟨O', hO', eO⟩ := cN.dual O hO
    have b1 := hl.close ρ hρ O' hO'
    have b2 := er ρ hρ O hO
    have e : (O * ((N ∘ Nl) ρ - c_eval C ρ)).trace =
        (O' * (Nl ρ - ρ)).trace + (O * (N ρ - c_eval C ρ)).trace := by
      simp only [Function.comp, Matrix.mul_sub, Matrix.trace_sub, eO]
      ring
    rw [e]
    calc _ ≤ ‖(O' * (Nl ρ - ρ)).trace‖ + ‖(O * (N ρ - c_eval C ρ)).trace‖ := norm_add_le _ _
      _ ≤ 2 * rs.pI * ρ.trace.re + 2 * locSum rs x v * ρ.trace.re := add_le_add b1 b2
      _ = _ := by simp only [locSum]; push_cast; ring
  | @nop cfg s =>
    refine ⟨Com.cskip, AllocatedAs.nop cfg s ae dim env, chan_id, fun ρ _ ↦ ?_, fun ρ _ O _ ↦ ?_⟩
    · simp [c_eval]
    · simp [locSum, countL, countT, c_eval]
  | @app cfg s0 s1 s2 a b Na Nb va vb ha hb iha ihb =>
    obtain ⟨Ca, hCa, cNa, tra, era⟩ := iha
    obtain ⟨Cb, hCb, cNb, trb, erb⟩ := ihb
    refine ⟨Com.useq Ca Cb, hCa.app hCb, cNb.comp cNa, fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
    · have hσ := c_eval_psd_preserving Ca ρ hρ
      simp only [c_eval_useq]
      exact (trb _ hσ).trans (tra ρ hρ)
    · have hσ := c_eval_psd_preserving Ca ρ hρ
      obtain ⟨O', hO', eO⟩ := cNb.dual O hO
      have e1 : (O * (Nb (Na ρ) - Nb (c_eval Ca ρ))).trace = (O' * (Na ρ - c_eval Ca ρ)).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub, eO, eO, Matrix.mul_sub, Matrix.trace_sub]
      have e2 : (O * ((Nb ∘ Na) ρ - c_eval (Com.useq Ca Cb) ρ)).trace =
          (O' * (Na ρ - c_eval Ca ρ)).trace +
            (O * (Nb (c_eval Ca ρ) - c_eval Cb (c_eval Ca ρ))).trace := by
        rw [← e1]
        simp only [Function.comp, c_eval_useq, Matrix.mul_sub, Matrix.trace_sub]
        ring
      have b1 := era ρ hρ O' hO'
      have b2 := erb _ hσ O hO
      have nb : 0 ≤ 2 * locSum rs b vb := by linarith [locSum_nonneg hrs b vb]
      rw [e2]
      calc _ ≤ ‖(O' * (Na ρ - c_eval Ca ρ)).trace‖ +
            ‖(O * (Nb (c_eval Ca ρ) - c_eval Cb (c_eval Ca ρ))).trace‖ := norm_add_le _ _
        _ ≤ 2 * locSum rs a va * ρ.trace.re + 2 * locSum rs b vb * (c_eval Ca ρ).trace.re :=
          add_le_add b1 b2
        _ ≤ 2 * locSum rs a va * ρ.trace.re + 2 * locSum rs b vb * ρ.trace.re :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (tra ρ hρ) nb)
        _ = _ := by simp only [locSum, countL, countT]; push_cast; ring
  | @cond cfg s s' c w b Nb v hw hb ihb =>
    obtain ⟨Cb, hCb, cNb, trb, erb⟩ := ihb
    set k := w.eval env ae
    obtain ⟨cM, tM, eM⟩ := cond_step (k := k) (locSum_nonneg hrs b v) cNb trb erb
    have el : locSum rs (.cond c b) v = locSum rs b v := by simp only [locSum, countL, countT]
    refine ⟨Com.meas k Cb Com.cskip,
      FormalRV.QParamSpecPPM.AllocatedNormalization.cond hw hCb, cM, tM, fun ρ hρ O hO ↦ ?_⟩
    rw [el]
    exact eM ρ hρ O hO
  | @condNot cfg s s' c w b Nb v hw hk hb ihb =>
    obtain ⟨Cb, hCb, cNb, trb, erb⟩ := ihb
    set k := w.eval env ae
    obtain ⟨cM, tM, eM⟩ := cond_step (k := k) (locSum_nonneg hrs b v) cNb trb erb
    obtain ⟨cN, tN, eN⟩ := conj_step (chan_recFlip hk) (recFlip_trace hk) cM tM eM
    have el : locSum rs (.condNot c b) v = locSum rs b v := by
      simp only [locSum, countL, countT]
    refine ⟨FormalRV.QParamPPM.CczTeleport.condNotCom k Cb, FormalRV.QParamSpecPPM.AllocatedNormalization.condNot hw hCb, cN,
      fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
    · rw [c_eval_condNotCom]
      exact tN ρ hρ
    · rw [c_eval_condNotCom, el]
      exact eN ρ hρ O hO
  | @embed cfg s s' o b N v hb ihb =>
    obtain ⟨C, hC, cN, tr, er⟩ := ihb
    have el : locSum rs (.embed o b) v = locSum rs b v := by simp only [locSum, countL, countT]
    refine ⟨C, AllocatedAs.embed o hC, cN, tr, fun ρ hρ O hO ↦ ?_⟩
    rw [el]
    exact er ρ hρ O hO

/-! ## Non-vacuity: the ideal program is a located realisation -/

/-- An allocated ground program each of whose leaf commands is a channel. -/
inductive IdealAs (ae : ArrEnv) (dim : Nat) (env : VarEnv) :
    Placement → ACursor → ACursor → QParamPPMAST → BaseCom dim → Prop
  | leaf {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {C : BaseCom dim}
      (hx : isLeaf x = true) (hA : AllocatedAs cfg s s' ae dim env x C) (hc : Chan (c_eval C)) :
      IdealAs ae dim env cfg s s' x C
  | nop {cfg : Placement} {s : ACursor} : IdealAs ae dim env cfg s s .nop Com.cskip
  | app {cfg : Placement} {s0 s1 s2 : ACursor} {a b : QParamPPMAST} {Ca Cb : BaseCom dim}
      (ha : IdealAs ae dim env cfg s0 s1 a Ca) (hb : IdealAs ae dim env cfg s1 s2 b Cb) :
      IdealAs ae dim env cfg s0 s2 (.app a b) (Com.useq Ca Cb)
  | cond {cfg : Placement} {s s' : ACursor} {c : CSite} {w : GExpr} {b : QParamPPMAST}
      {Cb : BaseCom dim} (hw : controlWire s c = some w)
      (hb : IdealAs ae dim env cfg s s' b Cb) :
      IdealAs ae dim env cfg s s' (.cond c b) (Com.meas (w.eval env ae) Cb Com.cskip)
  | condNot {cfg : Placement} {s s' : ACursor} {c : CSite} {w : GExpr} {b : QParamPPMAST}
      {Cb : BaseCom dim} (hw : controlWire s c = some w) (hk : w.eval env ae < dim)
      (hb : IdealAs ae dim env cfg s s' b Cb) :
      IdealAs ae dim env cfg s s' (.condNot c b) (FormalRV.QParamPPM.CczTeleport.condNotCom (w.eval env ae) Cb)
  | embed {cfg : Placement} {s s' : ACursor} {o : GExpr} {b : QParamPPMAST} {C : BaseCom dim}
      (hb : IdealAs ae dim env { cfg with dataOff := .add cfg.dataOff o } s s' b C) :
      IdealAs ae dim env cfg s s' (.embed o b) C

/-- The noiseless realisation of one leaf whose command is a channel. -/
theorem LocatedAs.ideal_leaf {rs : LocRates} (hrs : rs.Nonneg) {ae : ArrEnv} {env : VarEnv}
    {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {C : BaseCom dim}
    (hx : isLeaf x = true) (hA : AllocatedAs cfg s s' ae dim env x C) (hc : Chan (c_eval C)) :
    LocatedAs rs ae dim env cfg s s' x (c_eval C) 0 :=
  LocatedAs.leaf (Nl := id) hx hA (locNoise_id (locRate_nonneg hrs x)) hc

/-- **The noise specification is satisfiable**: the ideal program, with no noise and no idle
location, is a located realisation, whenever each allocated leaf command is a channel. -/
theorem LocatedAs.ideal {rs : LocRates} (hrs : rs.Nonneg) {ae : ArrEnv} {env : VarEnv}
    {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {C : BaseCom dim}
    (h : IdealAs ae dim env cfg s s' x C) : LocatedAs rs ae dim env cfg s s' x (c_eval C) 0 := by
  induction h with
  | leaf hx hA hc => exact LocatedAs.ideal_leaf hrs hx hA hc
  | nop => exact LocatedAs.nop
  | @app cfg s0 s1 s2 a b Ca Cb ha hb iha ihb =>
    have e : c_eval (Com.useq Ca Cb) = c_eval Cb ∘ c_eval Ca := by
      funext ρ; simp only [c_eval_useq, Function.comp]
    rw [e]
    exact LocatedAs.app iha ihb
  | @cond cfg s s' c w b Cb hw hb ihb =>
    have e : c_eval (Com.meas (w.eval env ae) Cb Com.cskip) =
        condMap (w.eval env ae) (c_eval Cb) := by
      funext ρ; simp only [condMap, c_eval_meas, c_eval_skip]
    rw [e]
    exact LocatedAs.cond hw ihb
  | @condNot cfg s s' c w b Cb hw hk hb ihb =>
    have e : c_eval (FormalRV.QParamPPM.CczTeleport.condNotCom (w.eval env ae) Cb) =
        recFlip (w.eval env ae) ∘ condMap (w.eval env ae) (c_eval Cb) ∘ recFlip (w.eval env ae) := by
      funext ρ
      simp only [c_eval_condNotCom, Function.comp, condMap, c_eval_meas, c_eval_skip]
    rw [e]
    exact LocatedAs.condNot hw hk ihb
  | embed hb ihb => exact LocatedAs.embed ihb

end Model

/-! ## The located per-parameter semantics -/

section Ground

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open scoped ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-- **The machine's located realisations of a `.qppm` program at a parameter point**, with at
most `V` idle locations: instantiate, resolve, scope — as `groundDenote` does — and realise the
scoped program on a machine with the rates `rs`. -/
def LocatedGround (rs : LocRates) (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (f F : Nat)
    (ae : ArrEnv) (dim ab mb ma : Nat) (env : VarEnv) (p : QParamPPMAST)
    (N : Square dim → Square dim) (V : Nat) : Prop :=
  ∃ (G G' outs : List QParamPPMAST) (bx : GExpr) (am : AMap) (s' : ACursor) (v : Nat),
    inst genv ae f env p = some G ∧ rsv policy G = some G' ∧
    scopeL genv F (.lit 0) [] G' = some (outs, bx, am) ∧
    LocatedAs rs ae dim [] (rootCfg ab mb ma) rootCursor s' (QParamPPMAST.seqAll outs) N v ∧
    v ≤ V

/-- **A located realisation is within the located sum of the ideal program.** -/
theorem locatedGround_close {rs : LocRates} (hrs : rs.Nonneg) {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {actual : BaseCom dim} {N : Square dim → Square dim} {V : Nat}
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hN : LocatedGround rs policy genv f F ae dim ab mb ma env p N V) :
    Chan N ∧ ∃ (G G' outs : List QParamPPMAST) (bx : GExpr) (am : AMap),
      inst genv ae f env p = some G ∧ rsv policy G = some G' ∧
      scopeL genv F (.lit 0) [] G' = some (outs, bx, am) ∧
      (∀ ρ : Square dim, ρ.PosSemidef → (c_eval actual ρ).trace.re ≤ ρ.trace.re) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval actual ρ)).trace‖ ≤
          2 * locSum rs (QParamPPMAST.seqAll outs) V * ρ.trace.re := by
  obtain ⟨G, G', outs, bx, am, s', v, hi, hv, hs, hn, hvV⟩ := hN
  obtain ⟨C, hC, cN, trC, err⟩ := hn.close hrs
  simp only [groundDenote, hi, hv, hs, Option.bind_eq_bind, Option.bind_some] at hden
  cases hc : toCircFresh (.lit ab) (.lit mb) (.lit ma) (QParamPPMAST.seqAll outs) with
  | none => simp [hc] at hden
  | some c =>
    simp only [hc, Option.bind_some] at hden
    unfold toCircFresh at hc
    cases ha : allocCircAt (.lit ab) (.lit mb) (.lit ma) (.lit 0) (.lit 0) []
        (QParamPPMAST.seqAll outs) with
    | none => simp [ha] at hc
    | some r =>
      obtain ⟨c', next, cm⟩ := r
      simp only [ha, Option.map_some, Option.some.injEq] at hc
      subst hc
      have hA : AllocatedAs (rootCfg ab mb ma) rootCursor ⟨next, cm⟩ ae dim []
          (QParamPPMAST.seqAll outs) actual := ⟨c', actual, ha, hden, fun _ ↦ rfl⟩
      obtain ⟨-, e⟩ := hC.unique hA
      refine ⟨cN, G, G', outs, bx, am, hi, hv, hs, fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
      · rw [← e ρ]
        exact trC ρ hρ
      · rw [← e ρ]
        have hr := re_trace_nonneg hρ
        have hm := locSum_mono hrs (QParamPPMAST.seqAll outs) hvV
        exact (err ρ hρ O hO).trans (mul_le_mul_of_nonneg_right (by linarith) hr)

/-- **The located realisation is charged the instantiated program's counts.**  Every located
realisation with at most `V` idle locations is within `2·(pL·N_L + pT·N_T + pI·V)` of the ideal
channel on every observable, where `N_L`, `N_T` are counted on the instantiated program `G`, each
synthesis request of depth `d` charged `wL d`, `wT d`. -/
theorem locatedGround_counts {rs : LocRates} (hrs : rs.Nonneg)
    {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv}
    {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {actual : BaseCom dim}
    {N : Square dim → Square dim} {V : Nat} {wL wT : Nat → Nat}
    (hpol : ∀ q b, policy q = some b → CallFree b = true) (hwithin : PolicyWithin ae policy wL wT)
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hN : LocatedGround rs policy genv f F ae dim ab mb ma env p N V) :
    Chan N ∧ ∃ G : List QParamPPMAST, inst genv ae f env p = some G ∧
      (∀ ρ : Square dim, ρ.PosSemidef → (c_eval actual ρ).trace.re ≤ ρ.trace.re) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval actual ρ)).trace‖ ≤
          2 * (rs.pL * ((G.map (reqCountL ae wL)).sum : Nat) +
            rs.pT * ((G.map (reqCountT ae wT)).sum : Nat) + rs.pI * V) * ρ.trace.re := by
  obtain ⟨cN, G, G', outs, bx, am, hi, hv, hs, trC, err⟩ := locatedGround_close hrs hden hN
  refine ⟨cN, G, hi, trC, fun ρ hρ O hO ↦ ?_⟩
  have hcG : ∀ x ∈ G, CallFree x = true := fun x hx ↦ inst_callFree genv ae f env p G hi x hx
  have hcG' : ∀ x ∈ G', CallFree x = true := callFree_rsv policy hpol G G' hcG hv
  obtain ⟨sL, sT⟩ := scopeL_count genv F G' (.lit 0) [] outs bx am hcG' hs
  obtain ⟨rL, rT⟩ := rsv_count hwithin G G' hv
  have hr := re_trace_nonneg hρ
  obtain ⟨h1, h2, h3⟩ := hrs
  have hL : ((countL (QParamPPMAST.seqAll outs) : Nat) : ℝ) ≤
      ((G.map (reqCountL ae wL)).sum : Nat) := by
    rw [countL_seqAll, sL]; exact_mod_cast rL
  have hT : ((countT (QParamPPMAST.seqAll outs) : Nat) : ℝ) ≤
      ((G.map (reqCountT ae wT)).sum : Nat) := by
    rw [countT_seqAll, sT]; exact_mod_cast rT
  have a := mul_le_mul_of_nonneg_left hL h1
  have b := mul_le_mul_of_nonneg_left hT h2
  refine (err ρ hρ O hO).trans (mul_le_mul_of_nonneg_right ?_ hr)
  simp only [locSum]
  linarith

end Ground

/-! ## Outcomes move by half the trace-norm bound -/

section Half

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisReadoutEvent (bandProj_eq_diagonal)
open Matrix
open scoped ComplexOrder

variable {dim : Nat}

/-- A diagonal matrix with entries `0` or `1` is positive. -/
theorem psd_diagonal01 (d : Fin (2 ^ dim) → ℂ) (h : ∀ i, d i = 0 ∨ d i = 1) :
    (Matrix.diagonal d).PosSemidef :=
  PosSemidef.diagonal (fun i ↦ by rcases h i with h | h <;> rw [h] <;> norm_num)

theorem psd_bandProj (ws : List Nat) (bitAt : Nat → Bool) (hw : ∀ w ∈ ws, w < dim) :
    (bandProj dim ws bitAt).PosSemidef := by
  rw [bandProj_eq_diagonal dim ws bitAt hw]
  exact psd_diagonal01 _ (fun i ↦ by split_ifs <;> simp)

theorem psd_eventProj (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp') (w : Nat)
    (hw : c.recBase + w ≤ dim) : (eventProj de fuel c dim pr w).PosSemidef := by
  classical
  have hws : ∀ q ∈ (List.range w).map (fun j ↦ c.recBase + j), q < dim := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj
    omega
  unfold eventProj
  induction (List.range (2 ^ w)) with
  | nil => simpa using (PosSemidef.zero : (0 : Square dim).PosSemidef)
  | cons v L ih =>
    rw [List.map_cons, List.sum_cons]
    refine PosSemidef.add ?_ ih
    split_ifs
    · exact psd_bandProj _ _ hws
    · exact PosSemidef.zero

/-- `2P − 1` is an observable on the data when the positive `P` is. -/
theorem dObs_two_sub {D : Nat} {P : Square dim} (h0 : P.PosSemidef) (hP : DObs D P) :
    DObs D ((2 : ℂ) • P - 1) :=
  ⟨LocationNoise.obs_two_sub h0 hP.1.1, fun w hw V ↦ by
    have := hP.2 w hw V
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, this, Matrix.one_mul,
      Matrix.mul_one]⟩

/-- **The halving argument.**  Between states of equal trace, the Born weight of a positive
data observable `P ≤ 1` moves by at most half the bound: `tr(PΔ) = ½·tr((2P − 1)Δ)`. -/
theorem DClose.born_half {D : Nat} {ε : ℝ} {X Y P : Square dim} (h : DClose D ε X Y)
    (h0 : P.PosSemidef) (hP : DObs D P) (htr : X.trace = Y.trace) :
    |(P * X).trace.re - (P * Y).trace.re| ≤ ε / 2 := by
  have h1 := h _ (dObs_two_sub h0 hP)
  have e : (((2 : ℂ) • P - 1) * (X - Y)).trace = 2 * ((P * X).trace - (P * Y).trace) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, htr, smul_eq_mul]
    ring
  rw [e, norm_mul] at h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at h1
  have h3 := Complex.abs_re_le_norm ((P * X).trace - (P * Y).trace)
  rw [Complex.sub_re] at h3
  linarith

/-- **The outcome columns transport with half the error**, between states of equal trace.
Every outcome form (`prCmp`, `prPred`, `and`) gets the half bound. -/
theorem outcomes_transport_half {D : Nat} {ε : ℝ} (de : DefEnv) (fuel : Nat) (c : Ctx)
    {ρ σ : DensityMat dim} (hdim : D ≤ dim) (hclose : DClose D ε ρ σ)
    (htr : Matrix.trace ρ = Matrix.trace σ) :
    ∀ o : Outcomes, OutcomesOnData de fuel c D o → outcomesHolds de fuel c dim σ o →
      outcomesWithin de fuel c dim (ε / 2) ρ o
  | .none, _, _ => trivial
  | .prCmp band val op bound, hd, h => by
      refine ⟨_, h, ?_⟩
      exact hclose.born_half (psd_bandProj _ _ (fun w hw ↦ by have := hd w hw; omega))
        (dObs_bandProj _ _ hd hdim) htr
  | .prPred pr op bound, hd, h => by
      refine ⟨_, h, ?_⟩
      unfold eventProb
      rw [eventProbAtWidth_eq_trace, eventProbAtWidth_eq_trace]
      exact hclose.born_half (psd_eventProj de fuel c pr _ (le_trans hd hdim))
        (dObs_eventProj de fuel c pr _ hd hdim) htr
  | .and l r, hd, h =>
      ⟨outcomes_transport_half de fuel c hdim hclose htr l hd.1 h.1,
        outcomes_transport_half de fuel c hdim hclose htr r hd.2 h.2⟩

theorem dObs_zero {D : Nat} : DObs D (0 : Square dim) :=
  ⟨obs_zero, fun _ _ V ↦ by simp⟩

/-! ## The located row -/

/-- **The meaning of a row on the located-noise machine**, for a realisation `N`:
`TraceNormRow` with `N` for the channel (the shape of `NoisyRow`). -/
def LocatedRow (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim D : Nat)
    (pool : List Nat) (E : Option SExpr) (N : Square dim → Square dim) : Prop :=
  ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
    ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim b.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ →
      (∃ σ : DensityMat dim, ValidState σ ∧ StateAssertionHolds de fuel c dim b.ensures σ ∧
        TraceNormLe (forgetRest dim (ancWires D dim) (N ρ - σ)) (boundValue de fuel c E)) ∧
      outcomesHolds de fuel c dim (N ρ) b.outcomes

theorem locatedRow_iff_noisyRow (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (D : Nat)
    (pool : List Nat) (E : Option SExpr) (N : Square dim → Square dim) :
    LocatedRow b de fuel c dim D pool E N ↔ NoisyRow b de fuel c dim D pool E N := Iff.rfl

/-- **The located row, from the pass chain and the located bound.**  `h` is the pass chain's
approximate contract for the ideal program `C`, within the synthesis error `ε`; `hN` bounds the
realisation `N` against `C` by `2·lam` on every observable; `hT` is the physical statement that the
machine's run preserves the trace of a valid input.  The trace norm is bounded by `Et ≥ ε + 2·lam`;
each outcome moves by `E`, then by `L ≥ lam` — half the located bound. -/
theorem locatedRow_of {src row : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D : Nat}
    {pool : List Nat} {ε lam : ℝ} {C : BaseCom dim} {N : Square dim → Square dim}
    {Et : Option SExpr} {E L : SExpr}
    (h : ApproxSemanticAt src de fuel c dim D pool ε C) (cN : Chan N)
    (hN : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ 2 * lam * ρ.trace.re)
    (hT : ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim src.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ → Matrix.trace (N ρ) = Matrix.trace ρ)
    (hdim : D ≤ dim)
    (ha : row.assumes = src.assumes) (he : row.ensures = src.ensures)
    (ho : row.outcomes = widen L (widen E src.outcomes)) (hne : NoNe src.outcomes)
    (hd : OutcomesOnData de fuel c D src.outcomes)
    (hEt : ε + 2 * lam ≤ boundValue de fuel c Et) (hE : ε ≤ (SExpr.evalF de fuel c E).re)
    (hL : lam ≤ (SExpr.evalF de fuel c L).re) :
    LocatedRow row de fuel c dim D pool Et N := by
  refine ⟨ha ▸ h.1, he ▸ h.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [ha] at hassm
  obtain ⟨σ, hσ, hpost, hclose⟩ := h.2.2 ρ hv hassm hcl
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hclose 0 dObs_zero)
  have hclose' : DClose D (ε + 2 * lam) (N ρ) σ := fun O hO ↦ by
    have e : N ρ - σ = (N ρ - c_eval C ρ) + (c_eval C ρ - σ) := by abel
    have b1 := hN ρ hv.1 O hO.1
    rw [hv.2, Complex.one_re, mul_one] at b1
    rw [e, Matrix.mul_add, Matrix.trace_add]
    calc _ ≤ ‖(O * (N ρ - c_eval C ρ)).trace‖ + ‖(O * (c_eval C ρ - σ)).trace‖ := norm_add_le _ _
      _ ≤ 2 * lam + ε := add_le_add b1 (hclose O hO)
      _ = ε + 2 * lam := add_comm _ _
  have htr : Matrix.trace (N ρ) = Matrix.trace σ :=
    (hT ρ hv hassm hcl).trans (hv.2.trans hσ.2.symm)
  have hH : (N ρ - σ).IsHermitian := (cN.psd ρ hv.1).isHermitian.sub hσ.1.isHermitian
  refine ⟨⟨σ, hσ, he ▸ hpost.1,
    ((dClose_iff_traceNormLe hH (ε + 2 * lam)).mp hclose').mono hEt⟩, ?_⟩
  rw [ho]
  exact widen_widen_holds de fuel c E L hE hL _ _ hne
    (outcomesWithin_mono (by linarith) _ _
      (outcomes_transport_half de fuel c hdim hclose' htr _ hd hpost.2))

end Half

/-! ## The located row, read with the rates in its context -/

section Congr

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.Hoare
open scoped ComplexOrder

variable {dim : Nat}

/-- **The located row in a context that adds names the source row does not read.**  The pass
chain's contract `h` is read in `c`; the printed row in `c'`, which agrees with `c` off `S`. -/
theorem locatedRow_ext {src row : SpecBlock} {de : DefEnv} {fuel : Nat} {c c' : Ctx} {D : Nat}
    {pool : List Nat} {ε lam : ℝ} {C : BaseCom dim} {N : Square dim → Square dim}
    {Et : Option SExpr} {E L : SExpr} (S : List String) (hde : DefEnvFresh de S)
    (hagree : CtxAgreeOff S c' c)
    (hfa : FreshOff S (stateVarsOf src.assumes)) (hfe : FreshOff S (stateVarsOf src.ensures))
    (hfo : FreshOff S (outcomesVarsOf src.outcomes))
    (h : ApproxSemanticAt src de fuel c dim D pool ε C) (cN : Chan N)
    (hN : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ 2 * lam * ρ.trace.re)
    (hT : ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim src.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ → Matrix.trace (N ρ) = Matrix.trace ρ)
    (hdim : D ≤ dim)
    (ha : row.assumes = src.assumes) (he : row.ensures = src.ensures)
    (ho : row.outcomes = widen L (widen E src.outcomes)) (hne : NoNe src.outcomes)
    (hd : OutcomesOnData de fuel c' D src.outcomes)
    (hEt : ε + 2 * lam ≤ boundValue de fuel c' Et) (hE : ε ≤ (SExpr.evalF de fuel c' E).re)
    (hL : lam ≤ (SExpr.evalF de fuel c' L).re) :
    LocatedRow row de fuel c' dim D pool Et N := by
  refine ⟨ha ▸ h.1, he ▸ h.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [ha] at hassm
  have hassm' := (stateAssertionHolds_congr de S hde fuel _ hfa c' c hagree ρ).mp hassm
  obtain ⟨σ, hσ, hpost, hclose⟩ := h.2.2 ρ hv hassm' hcl
  have hens := (stateAssertionHolds_congr de S hde fuel _ hfe c' c hagree σ).mpr hpost.1
  have hout := (outcomesHolds_congr de S hde fuel c' c hagree σ _ hfo).mpr hpost.2
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hclose 0 dObs_zero)
  have hclose' : DClose D (ε + 2 * lam) (N ρ) σ := fun O hO ↦ by
    have e : N ρ - σ = (N ρ - c_eval C ρ) + (c_eval C ρ - σ) := by abel
    have b1 := hN ρ hv.1 O hO.1
    rw [hv.2, Complex.one_re, mul_one] at b1
    rw [e, Matrix.mul_add, Matrix.trace_add]
    calc _ ≤ ‖(O * (N ρ - c_eval C ρ)).trace‖ + ‖(O * (c_eval C ρ - σ)).trace‖ := norm_add_le _ _
      _ ≤ 2 * lam + ε := add_le_add b1 (hclose O hO)
      _ = ε + 2 * lam := add_comm _ _
  have htr : Matrix.trace (N ρ) = Matrix.trace σ :=
    (hT ρ hv hassm' hcl).trans (hv.2.trans hσ.2.symm)
  have hH : (N ρ - σ).IsHermitian := (cN.psd ρ hv.1).isHermitian.sub hσ.1.isHermitian
  refine ⟨⟨σ, hσ, he ▸ hens,
    ((dClose_iff_traceNormLe hH (ε + 2 * lam)).mp hclose').mono hEt⟩, ?_⟩
  rw [ho]
  exact widen_widen_holds de fuel c' E L hE hL _ _ hne
    (outcomesWithin_mono (by linarith) _ _
      (outcomes_transport_half de fuel c' hdim hclose' htr _ hd hout))

end Congr

/-! ## The printed located term -/

section Printed

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecSyntaxEquality
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthL ctDepthT ctPolicy_within ctPolicy_callFree)
open scoped ComplexOrder

/-- `pL * N_L + pT * N_T + pI * N_I`, the rates and counts named by the global noise
specification. -/
def lsumE : SExpr :=
  .add (.add (.mul (.var "pL") (.var "N_L")) (.mul (.var "pT") (.var "N_T")))
    (.mul (.var "pI") (.var "N_I"))

/-- **The printed term is at least the located sum**, at any counts its `N_L`, `N_T`, `N_I`
bound. -/
theorem lsum_value (de : DefEnv) (F : Nat) (c : Ctx) (pL pT pI : ℝ) (xL xT xI : ℂ)
    (hL0 : 0 ≤ pL) (hT0 : 0 ≤ pT) (hI0 : 0 ≤ pI)
    (hpL : c.lookupVar "pL" = (pL : ℂ)) (hpT : c.lookupVar "pT" = (pT : ℂ))
    (hpI : c.lookupVar "pI" = (pI : ℂ))
    (hxL : c.lookupVar "N_L" = xL) (hxT : c.lookupVar "N_T" = xT) (hxI : c.lookupVar "N_I" = xI)
    (nL nT v : Nat) (hL : (nL : ℝ) ≤ xL.re) (hT : (nT : ℝ) ≤ xT.re) (hI : (v : ℝ) ≤ xI.re) :
    pL * nL + pT * nT + pI * v ≤ (SExpr.evalF de F c lsumE).re := by
  have e : SExpr.evalF de F c lsumE = (pL : ℂ) * xL + (pT : ℂ) * xT + (pI : ℂ) * xI := by
    simp only [lsumE, SExpr.evalF, hpL, hpT, hpI, hxL, hxT, hxI]
  rw [e]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  have a := mul_le_mul_of_nonneg_left hL hL0
  have b := mul_le_mul_of_nonneg_left hT hT0
  have d := mul_le_mul_of_nonneg_left hI hI0
  linarith

/-- The names the located noise specification binds. -/
def locNames : List String := ["pL", "pT", "pI", "N_L", "N_T", "N_I"]

/-- **A row's context with the located noise specification's names bound**: the rates `pL`,
`pT`, `pI`, the program's step counts `N_L`, `N_T` and the idle bound `N_I`. -/
noncomputable def withLoc (c : Ctx) (pL pT pI : ℝ) (xL xT xI : ℂ) : Ctx :=
  (((((c.withVar "N_I" xI).withVar "N_T" xT).withVar "N_L" xL).withVar "pI" (pI : ℂ)).withVar
    "pT" (pT : ℂ)).withVar "pL" (pL : ℂ)

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
theorem withLoc_agree (c : Ctx) (pL pT pI : ℝ) (xL xT xI : ℂ) :
    CtxAgreeOff locNames (withLoc c pL pT pI xL xT xI) c := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl, rfl, rfl⟩
  simp only [locNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  simp only [withLoc, lookupVar_withVar]
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4),
    if_neg (Ne.symm h5), if_neg (Ne.symm h6)]

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
theorem withLoc_lookups (c : Ctx) (pL pT pI : ℝ) (xL xT xI : ℂ) :
    (withLoc c pL pT pI xL xT xI).lookupVar "pL" = (pL : ℂ) ∧
      (withLoc c pL pT pI xL xT xI).lookupVar "pT" = (pT : ℂ) ∧
      (withLoc c pL pT pI xL xT xI).lookupVar "pI" = (pI : ℂ) ∧
      (withLoc c pL pT pI xL xT xI).lookupVar "N_L" = xL ∧
      (withLoc c pL pT pI xL xT xI).lookupVar "N_T" = xT ∧
      (withLoc c pL pT pI xL xT xI).lookupVar "N_I" = xI := by
  simp [withLoc, lookupVar_withVar]

theorem withLoc_arr (c : Ctx) (pL pT pI : ℝ) (xL xT xI : ℂ) :
    (withLoc c pL pT pI xL xT xI).lookupArr = c.lookupArr := rfl

theorem withLoc_recBase (c : Ctx) (pL pT pI : ℝ) (xL xT xI : ℂ) :
    (withLoc c pL pT pI xL xT xI).recBase = c.recBase := rfl

/-- **A located realisation is within the located sum of its counted steps.**  On a machine
with the rates `rs`, every located realisation `N` of the program under the Clifford+T policy, with
at most `V` idle locations, is a channel within `2·(pL·nL + pT·nT + pI·V)` of the ideal program on
every observable, for step counts `nL`, `nT` at most the values of the program's count expressions
`lL`, `lT` — read in the noise specification's own definitions `de`, at a fuel `Fe` at which the
program instantiates.  The ideal program is trace non-increasing. -/
theorem located_counts_printed {dim : Nat} {rs : LocRates} (hrs : rs.Nonneg)
    {genv : PPMGadgetEnv} {f F' : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {actual : BaseCom dim} {N : Square dim → Square dim} {V : Nat}
    (hden : groundDenote (ctPolicy ae) genv f F' ae dim ab mb ma env p = some actual)
    (hN : LocatedGround rs (ctPolicy ae) genv f F' ae dim ab mb ma env p N V)
    {de : DefEnv} {S A : List String} {c : Ctx} {lL lT : Lin}
    (hTL : TableOK .L genv de S A) (hTT : TableOK .T genv de S A)
    (hrL : renderLin .L p = .ok lL) (hrT : renderLin .T p = .ok lT) (hp : pOK S A p = true)
    (hc : AgreeOff S A env ae c)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (Fe f₀ : Nat) (G₀ : List QParamPPMAST) (hf₀ : inst genv ae f₀ env p = some G₀)
    (hfe : f₀ ≤ Fe) :
    Chan N ∧ (∀ ρ : Square dim, ρ.PosSemidef → (c_eval actual ρ).trace.re ≤ ρ.trace.re) ∧
      ∃ nL nT : Nat,
      (nL : ℝ) ≤ (SExpr.evalF de Fe c lL.toExpr).re ∧
      (nT : ℝ) ≤ (SExpr.evalF de Fe c lT.toExpr).re ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval actual ρ)).trace‖ ≤
          2 * (rs.pL * nL + rs.pT * nT + rs.pI * V) * ρ.trace.re := by
  obtain ⟨cN, G, hi, trC, hb⟩ := locatedGround_counts hrs (ctPolicy_callFree ae)
    (ctPolicy_within ae) hden hN
  have hG : G₀ = G := Inst.unique ⟨f₀, hf₀⟩ ⟨f, hi⟩
  subst hG
  have sL := renderLin_sound .L hTL ctDepthL f₀ env p G₀ hf₀ lL hrL hp c hc hwL Fe hfe
  have sT := renderLin_sound .T hTT ctDepthT f₀ env p G₀ hf₀ lT hrT hp c hc hwT Fe hfe
  rw [← Lin.toExpr_val] at sL sT
  exact ⟨cN, trC, _, _, sL, sT, hb⟩

/-- **A located realisation is within twice the printed term.**  In any context `c'` that
binds the six names — the rates, `N_L` and `N_T` at least the program's count expressions, `N_I` at
least the idle bound `V` — the realisation is within `2 · (pL * N_L + pT * N_T + pI * N_I)` of the
ideal program on every observable. -/
theorem located_lsum_printed {dim : Nat} {rs : LocRates} (hrs : rs.Nonneg)
    {genv : PPMGadgetEnv} {f F' : Nat} {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv}
    {p : QParamPPMAST} {actual : BaseCom dim} {N : Square dim → Square dim} {V : Nat}
    (hden : groundDenote (ctPolicy ae) genv f F' ae dim ab mb ma env p = some actual)
    (hN : LocatedGround rs (ctPolicy ae) genv f F' ae dim ab mb ma env p N V)
    {de : DefEnv} {S A : List String} {c : Ctx} {lL lT : Lin}
    (hTL : TableOK .L genv de S A) (hTT : TableOK .T genv de S A)
    (hrL : renderLin .L p = .ok lL) (hrT : renderLin .T p = .ok lT) (hp : pOK S A p = true)
    (hc : AgreeOff S A env ae c)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (Fe f₀ : Nat) (G₀ : List QParamPPMAST) (hf₀ : inst genv ae f₀ env p = some G₀)
    (hfe : f₀ ≤ Fe)
    (de' : DefEnv) (Fr : Nat) (c' : Ctx) (xL xT xI : ℂ)
    (hpL : c'.lookupVar "pL" = (rs.pL : ℂ)) (hpT : c'.lookupVar "pT" = (rs.pT : ℂ))
    (hpI : c'.lookupVar "pI" = (rs.pI : ℂ))
    (hxL : c'.lookupVar "N_L" = xL) (hxT : c'.lookupVar "N_T" = xT)
    (hxI : c'.lookupVar "N_I" = xI)
    (hL : (SExpr.evalF de Fe c lL.toExpr).re ≤ xL.re)
    (hT : (SExpr.evalF de Fe c lT.toExpr).re ≤ xT.re) (hI : (V : ℝ) ≤ xI.re) :
    Chan N ∧ (∀ ρ : Square dim, ρ.PosSemidef → (c_eval actual ρ).trace.re ≤ ρ.trace.re) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval actual ρ)).trace‖ ≤
          2 * (SExpr.evalF de' Fr c' lsumE).re * ρ.trace.re := by
  obtain ⟨cN, trC, nL, nT, sL, sT, hb⟩ := located_counts_printed hrs hden hN hTL hTT hrL hrT hp
    hc hwL hwT Fe f₀ G₀ hf₀ hfe
  refine ⟨cN, trC, fun ρ hρ O hO ↦ ?_⟩
  have hv := lsum_value de' Fr c' rs.pL rs.pT rs.pI xL xT xI hrs.1 hrs.2.1 hrs.2.2 hpL hpT hpI
    hxL hxT hxI nL nT V (sL.trans hL) (sT.trans hT) hI
  have hr := re_trace_nonneg hρ
  exact (hb ρ hρ O hO).trans (mul_le_mul_of_nonneg_right (by linarith) hr)

end Printed

#verify_clean locNoise_stochastic
#verify_clean LocatedAs.close
#verify_clean LocatedAs.ideal
#verify_clean locatedGround_close
#verify_clean locatedGround_counts
#verify_clean DClose.born_half
#verify_clean outcomes_transport_half
#verify_clean locatedRow_of
#verify_clean locatedRow_ext
#verify_clean lsum_value
#verify_clean located_counts_printed
#verify_clean located_lsum_printed

end FormalRV.Descent.Passes
