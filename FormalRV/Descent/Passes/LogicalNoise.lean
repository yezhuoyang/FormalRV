import FormalRV.Descent.Passes.GroundEndpoint
import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedNormalization

/-!
# Logical errors of the PPM machine

`groundDenote` runs every PPM instruction exactly.  A fault-tolerant machine runs each one with a
logical error.  This module fixes that error model at the PPM layer and proves how the errors of a
program accumulate.

* **The noise specification** (`NoiseRates`).  The machine's realisation `Φ̃` of one instruction,
  whose ideal channel is `Φ`, is a channel with `‖(Φ̃ − Φ)(ρ)‖₁ ≤ p · tr ρ` for every state `ρ` of
  the whole machine, where `p` is
  - `pL` for a logical measurement (`measure`), a stabiliser preparation (`prepare |Y+>`) and a
    gate leaf;
  - `pT` for a distilled magic state (`prepare |T>`; a `|CCZ>` is charged the same, though the
    resource scoper refuses it, as it refuses a gate leaf, so neither reaches a scoped program);
  - `0` for a Pauli-frame update, which is classical bookkeeping.

  `ρ` is the state of the whole machine, so the bound of one instruction covers whatever happens to
  the other qubits while it runs.
* **`NoisyAs`**: a realisation of a ground program by such instructions, composed as the allocator
  composes them: in sequence, under a classically controlled `when` (the control reads a record,
  which is classical), and under a placement.
* **`NoisyAs.close`**: the realisation is within `F − 1` of the ideal channel, in the trace norm on
  every observable, where `F = Π (1 + p)` over the program's instructions:
  `F = (1 + pL)^N_L · (1 + pT)^N_T` (`noiseFactor_eq`), with `N_L`, `N_T` the instruction counts
  (`countL`, `countT`).  `F − 1 ≤ e^(pL·N_L + pT·N_T) − 1`.

The factor is a product, not a sum, because only the realisations are assumed to be channels: an
ideal command is positive, but nothing here shows it trace non-increasing (a `CNOT` whose control
is its target is not), so an ideal step can carry the error before it forward by at most its own
`1 + p` — which the realisation's being a channel gives.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.AllocatedNormalization (controlWire)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open scoped Matrix ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-! ## The noise specification -/

/-- ★ **The logical-error rates of the PPM machine**, one per kind of physical instruction. -/
structure NoiseRates where
  /-- a logical measurement, a `|Y+>` preparation, a gate leaf -/
  pL : ℝ
  /-- a distilled magic-state preparation -/
  pT : ℝ

/-- Rates are error bounds, so non-negative. -/
def NoiseRates.Nonneg (ns : NoiseRates) : Prop := 0 ≤ ns.pL ∧ 0 ≤ ns.pT

/-- A ground instruction the allocator emits as one physical step. -/
def isLeaf : QParamPPMAST → Bool
  | .gate _ | .meas _ _ | .measP _ _ | .frameP _ | .prepMagic _ _ | .parityC _ _ _ _ _ => true
  -- ⚠ S-ACCX stage 2: `|AutoCCZ⟩` and the negated guard are not yet located/noisy steps (no
  --   realisation is proved for them); they get their arms with the stage-3 leaf.
  | .prepAutoCcz _ | .condNot _ _ => false
  | _ => false

/-- The error bound of one physical step. -/
def leafRate (ns : NoiseRates) : QParamPPMAST → ℝ
  | .gate _ => ns.pL
  | .meas _ _ => ns.pL
  | .measP _ _ => ns.pL
  | .prepMagic .yState _ => ns.pL
  | .prepMagic .tState _ => ns.pT
  | .prepMagic .cczState _ => ns.pT
  | .prepAutoCcz _ => ns.pT
  | _ => 0

/-- Steps charged `pL`: logical measurements, `|Y+>` preparations and gate leaves, including those
under a `when` whether or not it fires. -/
def countL : QParamPPMAST → Nat
  | .gate _ => 1
  | .meas _ _ => 1
  | .measP _ _ => 1
  | .prepMagic .yState _ => 1
  | .app a b => countL a + countL b
  | .cond _ b => countL b
  | .condNot _ b => countL b
  | .embed _ b => countL b
  | _ => 0

/-- Steps charged `pT`: distilled magic-state preparations. -/
def countT : QParamPPMAST → Nat
  | .prepMagic .tState _ => 1
  | .prepMagic .cczState _ => 1
  | .prepAutoCcz _ => 1
  | .app a b => countT a + countT b
  | .cond _ b => countT b
  | .condNot _ b => countT b
  | .embed _ b => countT b
  | _ => 0

/-- ★ **The noise factor** `Π (1 + p)` over the steps of a ground program. -/
noncomputable def noiseFactor (ns : NoiseRates) : QParamPPMAST → ℝ
  | .app a b => noiseFactor ns a * noiseFactor ns b
  | .cond _ b => noiseFactor ns b
  | .condNot _ b => noiseFactor ns b
  | .embed _ b => noiseFactor ns b
  | x => 1 + leafRate ns x

/-- ★ **The factor, by counts**: `(1 + pL)^N_L · (1 + pT)^N_T`. -/
theorem noiseFactor_eq (ns : NoiseRates) : ∀ x : QParamPPMAST,
    noiseFactor ns x = (1 + ns.pL) ^ countL x * (1 + ns.pT) ^ countT x
  | .app a b => by
      rw [noiseFactor, noiseFactor_eq ns a, noiseFactor_eq ns b]
      simp only [countL, countT, pow_add]
      ring
  | .cond _ b => by rw [noiseFactor, noiseFactor_eq ns b]; rfl
  | .condNot _ b => by rw [noiseFactor, noiseFactor_eq ns b]; rfl
  | .embed _ b => by rw [noiseFactor, noiseFactor_eq ns b]; rfl
  | .prepMagic sp _ => by
      cases sp <;> simp [noiseFactor, leafRate, countL, countT]
  | .prepAutoCcz _ => by simp [noiseFactor, leafRate, countL, countT]
  | .gate _ | .meas _ _ | .measP _ _ => by simp [noiseFactor, leafRate, countL, countT]
  | .rot _ | .nop | .ite _ _ _ | .forRange _ _ _ _ | .forRangeH _ _ _ _ | .forRangeDown _ _ _
  | .frameP _ | .call _ _ _ | .ppmRot _ _ _ _ _ _ _ _ | .frameC _ | .parityC _ _ _ _ _ => by
      simp [noiseFactor, leafRate, countL, countT]

theorem leafRate_nonneg {ns : NoiseRates} (hns : ns.Nonneg) (x : QParamPPMAST) :
    0 ≤ leafRate ns x := by
  obtain ⟨h1, h2⟩ := hns
  unfold leafRate
  split <;> first | exact h1 | exact h2 | exact le_rfl

theorem one_le_noiseFactor {ns : NoiseRates} (hns : ns.Nonneg) : ∀ x : QParamPPMAST,
    1 ≤ noiseFactor ns x := by
  intro x
  rw [noiseFactor_eq]
  obtain ⟨h1, h2⟩ := hns
  have a := one_le_pow₀ (n := countL x) (show (1 : ℝ) ≤ 1 + ns.pL by linarith)
  have b := one_le_pow₀ (n := countT x) (show (1 : ℝ) ≤ 1 + ns.pT by linarith)
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ _ := by gcongr

/-- `F − 1` is at most the compounded union bound `e^(pL·N_L + pT·N_T) − 1`. -/
theorem noiseFactor_sub_one_le_exp {ns : NoiseRates} (hns : ns.Nonneg) (x : QParamPPMAST) :
    noiseFactor ns x - 1 ≤ Real.exp (ns.pL * countL x + ns.pT * countT x) - 1 := by
  obtain ⟨h1, h2⟩ := hns
  have e : ∀ (p : ℝ) (n : Nat), 0 ≤ p → (1 + p) ^ n ≤ Real.exp (p * n) := fun p n hp ↦ by
    calc (1 + p) ^ n ≤ Real.exp p ^ n := by
          gcongr
          linarith [Real.add_one_le_exp p]
      _ = Real.exp (p * n) := by rw [← Real.exp_nat_mul]; ring_nf
  rw [noiseFactor_eq, Real.exp_add]
  have a := e _ (countL x) h1
  have b := e _ (countT x) h2
  have : (1 + ns.pL) ^ countL x * (1 + ns.pT) ^ countT x ≤
      Real.exp (ns.pL * countL x) * Real.exp (ns.pT * countT x) := by
    gcongr
  linarith

/-! ## Realisations -/

/-- A classically controlled step: the body on the record's `1` branch, nothing on `0` — the
channel of `Com.meas w C cskip`. -/
noncomputable def condMap (w : Nat) (N : Square dim → Square dim) : Square dim → Square dim :=
  fun ρ ↦ N (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ) +
    BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ

/-- ★★ **A realisation of a ground program on a machine with the noise rates `ns`**, at the
allocator's placement and cursor.  Each step is realised by some channel within its rate of the
step's ideal channel; the steps compose as the allocator composes them. -/
inductive NoisyAs (ns : NoiseRates) (ae : ArrEnv) (dim : Nat) (env : VarEnv) :
    Placement → ACursor → ACursor → QParamPPMAST → (Square dim → Square dim) → Prop
  | leaf {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {C : BaseCom dim}
      {N : Square dim → Square dim} (hx : isLeaf x = true)
      (hA : AllocatedAs cfg s s' ae dim env x C) (hN : Chan N)
      (hp : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ leafRate ns x * ρ.trace.re) :
      NoisyAs ns ae dim env cfg s s' x N
  | nop {cfg : Placement} {s : ACursor} : NoisyAs ns ae dim env cfg s s .nop id
  | app {cfg : Placement} {s0 s1 s2 : ACursor} {a b : QParamPPMAST}
      {Na Nb : Square dim → Square dim}
      (ha : NoisyAs ns ae dim env cfg s0 s1 a Na) (hb : NoisyAs ns ae dim env cfg s1 s2 b Nb) :
      NoisyAs ns ae dim env cfg s0 s2 (.app a b) (Nb ∘ Na)
  | cond {cfg : Placement} {s s' : ACursor} {c : CSite} {w : GExpr} {b : QParamPPMAST}
      {Nb : Square dim → Square dim}
      (hw : controlWire s c = some w) (hb : NoisyAs ns ae dim env cfg s s' b Nb) :
      NoisyAs ns ae dim env cfg s s' (.cond c b) (condMap (w.eval env ae) Nb)
  | embed {cfg : Placement} {s s' : ACursor} {o : GExpr} {b : QParamPPMAST}
      {N : Square dim → Square dim}
      (hb : NoisyAs ns ae dim env { cfg with dataOff := .add cfg.dataOff o } s s' b N) :
      NoisyAs ns ae dim env cfg s s' (.embed o b) N

/-! ## Accumulation -/

theorem obs_one : Obs (1 : Square dim) := by
  refine ⟨by simpa using Matrix.PosSemidef.zero, ?_⟩
  exact Matrix.PosSemidef.one.add Matrix.PosSemidef.one

/-- The two branches of a record read lose no trace. -/
theorem branch_trace_le (w : Nat) {ρ : Square dim} (hρ : ρ.PosSemidef) :
    (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ).trace.re +
      (BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ).trace.re ≤ ρ.trace.re := by
  have h := (chan_branch (dim := dim) w chan_id chan_id).trace_le ρ hρ
  simpa [Matrix.trace_add] using h

theorem branch_psd (w : Nat) (b : Bool) {ρ : Square dim} (hρ : ρ.PosSemidef) :
    (BaseUCom.proj w dim b * ρ * (BaseUCom.proj w dim b)ᴴ).PosSemidef := by
  simpa using hρ.conjTranspose_mul_mul_same (BaseUCom.proj w dim b)ᴴ

/-- ★★★ **Logical errors accumulate by the noise factor.**  A realisation of an allocated ground
program is a channel within `F − 1` of the ideal one on every observable, `F = noiseFactor`; and
the ideal channel grows trace by at most `F`. -/
theorem NoisyAs.close {ns : NoiseRates} (hns : ns.Nonneg) {ae : ArrEnv} {env : VarEnv}
    {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {N : Square dim → Square dim}
    (h : NoisyAs ns ae dim env cfg s s' x N) :
    ∃ C : BaseCom dim, AllocatedAs cfg s s' ae dim env x C ∧ Chan N ∧
      (∀ ρ : Square dim, ρ.PosSemidef → (c_eval C ρ).trace.re ≤ noiseFactor ns x * ρ.trace.re) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ (noiseFactor ns x - 1) * ρ.trace.re := by
  induction h with
  | @leaf cfg s s' x C N hx hA hN hp =>
    have hF : noiseFactor ns x = 1 + leafRate ns x := by
      cases x <;> simp_all [isLeaf, noiseFactor]
    refine ⟨C, hA, hN, fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
    · have h1 := hp ρ hρ 1 obs_one
      have h2 := hN.trace_le ρ hρ
      rw [Matrix.one_mul, Matrix.trace_sub] at h1
      have h3 : (N ρ).trace.re - (c_eval C ρ).trace.re ≥ -(leafRate ns x * ρ.trace.re) := by
        have hre := (Complex.abs_re_le_norm ((N ρ).trace - (c_eval C ρ).trace)).trans h1
        rw [Complex.sub_re] at hre
        have := neg_abs_le ((N ρ).trace.re - (c_eval C ρ).trace.re)
        linarith
      rw [hF]
      linarith
    · rw [hF]
      simpa using hp ρ hρ O hO
  | @nop cfg s =>
    refine ⟨Com.cskip, AllocatedAs.nop cfg s ae dim env, chan_id, fun ρ _ ↦ ?_, fun ρ _ O _ ↦ ?_⟩
    · simp [noiseFactor, leafRate]
    · simp [noiseFactor, leafRate, c_eval]
  | @app cfg s0 s1 s2 a b Na Nb ha hb iha ihb =>
    obtain ⟨Ca, hCa, cNa, tra, era⟩ := iha
    obtain ⟨Cb, hCb, cNb, trb, erb⟩ := ihb
    have hFa := one_le_noiseFactor hns a
    have hFb := one_le_noiseFactor hns b
    refine ⟨Com.useq Ca Cb, hCa.app hCb, cNb.comp cNa, fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
    · have hσ := c_eval_psd_preserving Ca ρ hρ
      have t1 := trb _ hσ
      have t2 := tra ρ hρ
      simp only [c_eval_useq, noiseFactor]
      calc (c_eval Cb (c_eval Ca ρ)).trace.re ≤ noiseFactor ns b * (c_eval Ca ρ).trace.re := t1
        _ ≤ noiseFactor ns b * (noiseFactor ns a * ρ.trace.re) :=
          mul_le_mul_of_nonneg_left t2 (by linarith)
        _ = _ := by ring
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
      have t2 := tra ρ hρ
      have hr := re_trace_nonneg hρ
      rw [e2]
      simp only [noiseFactor]
      calc _ ≤ ‖(O' * (Na ρ - c_eval Ca ρ)).trace‖ +
            ‖(O * (Nb (c_eval Ca ρ) - c_eval Cb (c_eval Ca ρ))).trace‖ := norm_add_le _ _
        _ ≤ (noiseFactor ns a - 1) * ρ.trace.re +
            (noiseFactor ns b - 1) * (c_eval Ca ρ).trace.re := add_le_add b1 b2
        _ ≤ (noiseFactor ns a - 1) * ρ.trace.re +
            (noiseFactor ns b - 1) * (noiseFactor ns a * ρ.trace.re) := by
          gcongr; linarith
        _ = _ := by ring
  | @cond cfg s s' c w b Nb hw hb ihb =>
    obtain ⟨Cb, hCb, cNb, trb, erb⟩ := ihb
    have hFb := one_le_noiseFactor hns b
    set k := w.eval env ae
    refine ⟨Com.meas k Cb Com.cskip,
      FormalRV.QParamSpecPPM.AllocatedNormalization.cond hw hCb,
      chan_branch k cNb chan_id, fun ρ hρ ↦ ?_, fun ρ hρ O hO ↦ ?_⟩
    · have hP := branch_psd (dim := dim) k true hρ
      have hQ := branch_psd (dim := dim) k false hρ
      have t := trb _ hP
      have hs := branch_trace_le (dim := dim) k hρ
      have q0 := re_trace_nonneg hQ
      simp only [c_eval_meas, c_eval_skip, Matrix.trace_add, Complex.add_re, noiseFactor]
      nlinarith
    · have hP := branch_psd (dim := dim) k true hρ
      have hQ := branch_psd (dim := dim) k false hρ
      have hs := branch_trace_le (dim := dim) k hρ
      have q0 := re_trace_nonneg hQ
      have e : condMap k Nb ρ - c_eval (Com.meas k Cb Com.cskip) ρ =
          Nb (BaseUCom.proj k dim true * ρ * (BaseUCom.proj k dim true)ᴴ) -
            c_eval Cb (BaseUCom.proj k dim true * ρ * (BaseUCom.proj k dim true)ᴴ) := by
        simp only [condMap, c_eval_meas, c_eval_skip]
        abel
      rw [e]
      simp only [noiseFactor]
      calc _ ≤ (noiseFactor ns b - 1) *
            (BaseUCom.proj k dim true * ρ * (BaseUCom.proj k dim true)ᴴ).trace.re := erb _ hP O hO
        _ ≤ (noiseFactor ns b - 1) * ρ.trace.re :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  | @embed cfg s s' o b N hb ihb =>
    obtain ⟨C, hC, cN, tr, er⟩ := ihb
    exact ⟨C, AllocatedAs.embed o hC, cN, tr, er⟩

#verify_clean noiseFactor_eq
#verify_clean noiseFactor_sub_one_le_exp
#verify_clean NoisyAs.close

end FormalRV.Descent.Passes
