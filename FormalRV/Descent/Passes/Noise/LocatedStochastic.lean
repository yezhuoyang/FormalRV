import FormalRV.Descent.Passes.Noise.LocatedIdeal
import FormalRV.Shor.OrderFinding.RepeatedRuns

/-!
# Independent stochastic faults: the fault-free branch

`LocatedAs.close` charges located noise additively: an event's probability moves by at most
`pL·N_L + pT·N_T + pI·v`.  That bound holds for every noise within its rates, coherent noise
included, and it proves nothing once the sum exceeds the noiseless success probability.

Here the faults are **independent and stochastic**, the model in which resource estimates multiply
per-location survival probabilities: each *location* of the run, whatever happened before it,
runs as intended with probability at least `1 − q` and otherwise runs some arbitrary channel
(`FaultAs.fault`), or, for an idle location, leaves the state alone with probability at least
`1 − q` (`StochNoise`).  A location may be one step, an idle carrier-round, or a whole
sub-program (a fused gadget whose one magic state may fail).  Then the run in which no location
faults is one branch of the machine's run, and every other branch puts a non-negative weight on
any event, so for every event `0 ≤ P ≤ 1`

    Pr_noisy[P]  ≥  (∏ over locations (1 − q)) · Pr_ideal[P]  ≥  exp(−Σ q/(1 − q)) · Pr_ideal[P]

(`FaultAs.mul`, `faultGround_mul`, `exp_neg_budget_le_faultWeight`), which stays positive at any
count.  The faulty branches are arbitrary channels; what is assumed is the stochastic form itself.
A channel that is not such a mixture (coherent noise, amplitude damping, leakage) is not of this
form; for it only the additive bound holds.

* `Chan.effect_dual`: an event seen through a channel is an event.
* `chan_convex`: a mixture of two channels is a channel.
* `FaultAs`: an allocated program realised with located stochastic faults, indexed by the list of
  its locations' rates; `faultGround_ideal`: the ideal run is one, with no location.
* `FaultAs.mul`, `faultGround_mul`: the fault-free bound; each composition step uses only the dual
  of a noisy step, never a property of the ideal one beyond positivity.
* `faultWeight`, `exp_neg_budget_le_faultWeight`, `budget_le_of_caps`, `budget_replicate`:
  evaluating `∏ (1 − q)` from rate caps and location counts.
* `fault_event_ge`: an event that the ideal run meets with probability at least `s` is met by every
  faulty run with probability at least `exp(−Λ) · s`, `Λ` a bound on `Σ q/(1 − q)`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

/-! ## Events, channels and stochastic idle locations -/

section Model

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.AllocatedNormalization (controlWire)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open Matrix
open scoped ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-- **An event**: a positive matrix at most the identity, `0 ≤ P ≤ 1`. -/
def Effect (P : Square dim) : Prop := P.PosSemidef ∧ (1 - P).PosSemidef

theorem Effect.obs {P : Square dim} (h : Effect P) : Obs P :=
  ⟨h.2, Matrix.PosSemidef.one.add h.1⟩

/-- An event has a non-negative weight on a positive matrix. -/
theorem Effect.re_nonneg {P σ : Square dim} (hP : Effect P) (hσ : σ.PosSemidef) :
    0 ≤ (P * σ).trace.re :=
  (Complex.nonneg_iff.mp (trace_mul_psd hP.1 hσ)).1

/-- **An event seen through a channel is an event.**  The dual of an event (`Chan.dual`) is
positive, because the channel maps positive matrices to positive matrices. -/
theorem Chan.effect_dual {I : Square dim → Square dim} (hI : Chan I) {P : Square dim}
    (hP : Effect P) : ∃ P' : Square dim, Effect P' ∧ ∀ X, (P * I X).trace = (P' * X).trace := by
  obtain ⟨P', hO, e⟩ := hI.dual P hP.obs
  refine ⟨P', ⟨?_, hO.1⟩, e⟩
  have hH : P'.IsHermitian := by
    simpa [sub_sub_cancel] using Matrix.isHermitian_one.sub hO.1.isHermitian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ ?_⟩
  have h0 := trace_mul_psd hP.1 (hI.psd _ (Matrix.posSemidef_vecMulVec_self_star x))
  rw [e] at h0
  have h : (P' * vecMulVec x (star x)).trace = star x ⬝ᵥ (P' *ᵥ x) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rwa [h] at h0

/-- **A mixture of two channels is a channel.** -/
theorem chan_convex {N Φ : Square dim → Square dim} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hN : Chan N) (hΦ : Chan Φ) :
    Chan (fun σ ↦ ((1 - q : ℝ) : ℂ) • N σ + (q : ℂ) • Φ σ) := by
  have ca : (0 : ℂ) ≤ ((1 - q : ℝ) : ℂ) := by exact_mod_cast (sub_nonneg.mpr h1)
  have cb : (0 : ℂ) ≤ (q : ℂ) := by exact_mod_cast h0
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_, fun M hM ↦ ?_⟩
  · exact ((hN.psd σ hσ).smul ca).add ((hΦ.psd σ hσ).smul cb)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have t1 := hN.trace_le σ hσ
    have t2 := hΦ.trace_le σ hσ
    nlinarith
  · obtain ⟨M1, hM1, e1⟩ := hN.dual M hM
    obtain ⟨M2, hM2, e2⟩ := hΦ.dual M hM
    obtain ⟨a1, a2⟩ := hM1
    obtain ⟨b1, b2⟩ := hM2
    refine ⟨((1 - q : ℝ) : ℂ) • M1 + (q : ℂ) • M2, ⟨?_, ?_⟩, fun X ↦ ?_⟩
    · have e : (1 : Square dim) - (((1 - q : ℝ) : ℂ) • M1 + (q : ℂ) • M2) =
          ((1 - q : ℝ) : ℂ) • (1 - M1) + (q : ℂ) • (1 - M2) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e]
      exact (a1.smul ca).add (b1.smul cb)
    · have e : (1 : Square dim) + (((1 - q : ℝ) : ℂ) • M1 + (q : ℂ) • M2) =
          ((1 - q : ℝ) : ℂ) • (1 + M1) + (q : ℂ) • (1 + M2) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e]
      exact (a2.smul ca).add (b2.smul cb)
    · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, e1 X, e2 X, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]

/-- **A stochastic idle location of rate `p`**: whatever the state, no fault with probability
`1 − p`, and some trace-preserving channel `Ψ` with probability `p`. -/
structure StochNoise (p : ℝ) (Nl : Square dim → Square dim) : Prop where
  nonneg : 0 ≤ p
  le_one : p ≤ 1
  fault : ∃ Ψ : Square dim → Square dim, Chan Ψ ∧ (∀ σ : Square dim, (Ψ σ).trace = σ.trace) ∧
    ∀ σ, Nl σ = ((1 - p : ℝ) : ℂ) • σ + (p : ℂ) • Ψ σ

/-- A stochastic location is a location of the same rate. -/
theorem StochNoise.locNoise {p : ℝ} {Nl : Square dim → Square dim} (h : StochNoise p Nl) :
    LocNoise p Nl := by
  obtain ⟨Ψ, hΨ, hΨt, hN⟩ := h.fault
  exact locNoise_stochastic h.nonneg h.le_one hΨ hΨt hN

/-- **A stochastic location keeps the fault-free share of every event.** -/
theorem StochNoise.ge {p : ℝ} {Nl : Square dim → Square dim} (h : StochNoise p Nl)
    {P σ : Square dim} (hP : Effect P) (hσ : σ.PosSemidef) :
    (1 - p) * (P * σ).trace.re ≤ (P * Nl σ).trace.re := by
  obtain ⟨Ψ, hΨ, -, hN⟩ := h.fault
  have hf := mul_nonneg h.nonneg (hP.re_nonneg (hΨ.psd σ hσ))
  rw [hN, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  linarith

/-! ## The fault-free weight -/

/-- **The fault-free weight** `∏ (1 − q)` of a list of location rates. -/
noncomputable def faultWeight (qs : List ℝ) : ℝ := (qs.map (fun q ↦ 1 - q)).prod

theorem faultWeight_cons (q : ℝ) (qs : List ℝ) :
    faultWeight (q :: qs) = (1 - q) * faultWeight qs := by
  simp [faultWeight]

theorem faultWeight_append (a b : List ℝ) :
    faultWeight (a ++ b) = faultWeight a * faultWeight b := by
  simp [faultWeight, List.prod_append]

/-- Rates in `[0, 1]` give a weight in `[0, 1]`. -/
theorem faultWeight_mem {qs : List ℝ} (h : ∀ q ∈ qs, 0 ≤ q ∧ q ≤ 1) :
    0 ≤ faultWeight qs ∧ faultWeight qs ≤ 1 := by
  induction qs with
  | nil => simp [faultWeight]
  | cons q qs ih =>
    obtain ⟨h0, h1⟩ := h q (by simp)
    obtain ⟨a, b⟩ := ih (fun r hr ↦ h r (by simp [hr]))
    rw [faultWeight_cons]
    exact ⟨mul_nonneg (by linarith) a, (mul_le_of_le_one_left a (by linarith)).trans b⟩

/-- `exp(−p/(1 − p)) ≤ 1 − p` for `p < 1`. -/
theorem exp_neg_le_one_sub {p : ℝ} (h1 : p < 1) :
    Real.exp (-(p / (1 - p))) ≤ 1 - p := by
  have hq : 0 < 1 - p := by linarith
  have h := Real.add_one_le_exp (p / (1 - p))
  have e : p / (1 - p) + 1 = (1 - p)⁻¹ := by field_simp; ring
  rw [e] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hq]
  exact h

/-- **The weight from the fault budget**: `∏ (1 − q) ≥ exp(−Σ q/(1 − q))` for rates below one. -/
theorem exp_neg_budget_le_faultWeight (qs : List ℝ) (h : ∀ q ∈ qs, q < 1) :
    Real.exp (-(qs.map (fun q ↦ q / (1 - q))).sum) ≤ faultWeight qs := by
  induction qs with
  | nil => simp [faultWeight]
  | cons q qs ih =>
    have hq := h q (by simp)
    have ih' := ih (fun r hr ↦ h r (by simp [hr]))
    rw [faultWeight_cons, List.map_cons, List.sum_cons, neg_add, Real.exp_add]
    exact mul_le_mul (exp_neg_le_one_sub hq) ih' (Real.exp_pos _).le (by linarith)

/-- **Rates under caps**: if each location's rate lies in `[0, c]` for its cap `c < 1`, the
budget is at most the caps'. -/
theorem budget_le_of_caps {qs cs : List ℝ}
    (h : List.Forall₂ (fun q c ↦ 0 ≤ q ∧ q ≤ c ∧ c < 1) qs cs) :
    (qs.map (fun q ↦ q / (1 - q))).sum ≤ (cs.map (fun q ↦ q / (1 - q))).sum := by
  induction h with
  | nil => simp
  | @cons q c qs cs hqc _ ih =>
    obtain ⟨h0, hle, hc⟩ := hqc
    simp only [List.map_cons, List.sum_cons]
    have hq1 : 0 < 1 - q := by linarith
    have hc1 : 0 < 1 - c := by linarith
    have hd : q / (1 - q) ≤ c / (1 - c) := by
      rw [div_le_div_iff₀ hq1 hc1]
      nlinarith
    linarith

/-- **Rates under caps, in any order, at most as many**: if the locations' rates match one to
one some of the caps, in any order, each rate in `[0, c]` for its cap `c < 1`, the budget is at
most the caps'. -/
theorem budget_le_of_subperm_caps {qs cs caps : List ℝ}
    (h : List.Forall₂ (fun q c ↦ 0 ≤ q ∧ q ≤ c ∧ c < 1) qs cs) (hsub : cs.Subperm caps)
    (hcaps : ∀ c ∈ caps, 0 ≤ c ∧ c < 1) :
    (qs.map (fun q ↦ q / (1 - q))).sum ≤ (caps.map (fun q ↦ q / (1 - q))).sum := by
  refine (budget_le_of_caps h).trans ?_
  obtain ⟨l, hperm, hsubl⟩ := hsub
  rw [← (hperm.map (fun q ↦ q / (1 - q))).sum_eq]
  refine (hsubl.map _).sum_le_sum fun a ha ↦ ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  obtain ⟨h0, h1⟩ := hcaps c hc
  exact div_nonneg h0 (by linarith)

/-- The budget of `n` locations of rate `p`. -/
theorem budget_replicate (n : Nat) (p : ℝ) :
    ((List.replicate n p).map (fun q ↦ q / (1 - q))).sum = n * (p / (1 - p)) := by
  simp [List.map_replicate, List.sum_replicate, nsmul_eq_mul]

/-! ## Located realisations with stochastic faults -/

/-- **An allocated program realised with independent stochastic faults**, at the allocator's
placement and cursor; the last index lists the rates of its locations.
* `ideal`: an allocated sub-program whose command is a channel, run without fault;
* `fault`: a realisation `N` made one location of rate `q`: with probability `1 − q` it runs as
  `N`, with probability `q` as some channel `Φ` (a faulty step, or a fused gadget whose resource
  state failed);
* `idleBefore`: an idle location of rate `q` before a realisation (one after it is a `fault`);
* `app`, `cond`, `condNot`, `embed`: composed as the allocator composes programs. -/
inductive FaultAs (ae : ArrEnv) (dim : Nat) (env : VarEnv) :
    Placement → ACursor → ACursor → QParamPPMAST → (Square dim → Square dim) → List ℝ → Prop
  | ideal {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {C : BaseCom dim}
      (hA : AllocatedAs cfg s s' ae dim env x C) (hc : Chan (c_eval C)) :
      FaultAs ae dim env cfg s s' x (c_eval C) []
  | fault {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST} {N Φ : Square dim → Square dim}
      {qs : List ℝ} {q : ℝ}
      (h : FaultAs ae dim env cfg s s' x N qs) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hΦ : Chan Φ) :
      FaultAs ae dim env cfg s s' x (fun σ ↦ ((1 - q : ℝ) : ℂ) • N σ + (q : ℂ) • Φ σ) (q :: qs)
  | idleBefore {cfg : Placement} {s s' : ACursor} {x : QParamPPMAST}
      {N Nl : Square dim → Square dim} {qs : List ℝ} {q : ℝ}
      (h : FaultAs ae dim env cfg s s' x N qs) (hl : StochNoise q Nl) :
      FaultAs ae dim env cfg s s' x (N ∘ Nl) (q :: qs)
  | app {cfg : Placement} {s0 s1 s2 : ACursor} {a b : QParamPPMAST}
      {Na Nb : Square dim → Square dim} {qa qb : List ℝ}
      (ha : FaultAs ae dim env cfg s0 s1 a Na qa) (hb : FaultAs ae dim env cfg s1 s2 b Nb qb) :
      FaultAs ae dim env cfg s0 s2 (.app a b) (Nb ∘ Na) (qa ++ qb)
  | cond {cfg : Placement} {s s' : ACursor} {c : CSite} {w : GExpr} {b : QParamPPMAST}
      {Nb : Square dim → Square dim} {qs : List ℝ}
      (hw : controlWire s c = some w) (hb : FaultAs ae dim env cfg s s' b Nb qs) :
      FaultAs ae dim env cfg s s' (.cond c b) (condMap (w.eval env ae) Nb) qs
  | condNot {cfg : Placement} {s s' : ACursor} {c : CSite} {w : GExpr} {b : QParamPPMAST}
      {Nb : Square dim → Square dim} {qs : List ℝ}
      (hw : controlWire s c = some w) (hk : w.eval env ae < dim)
      (hb : FaultAs ae dim env cfg s s' b Nb qs) :
      FaultAs ae dim env cfg s s' (.condNot c b)
        (recFlip (w.eval env ae) ∘ condMap (w.eval env ae) Nb ∘ recFlip (w.eval env ae)) qs
  | embed {cfg : Placement} {s s' : ACursor} {o : GExpr} {b : QParamPPMAST}
      {N : Square dim → Square dim} {qs : List ℝ}
      (hb : FaultAs ae dim env { cfg with dataOff := .add cfg.dataOff o } s s' b N qs) :
      FaultAs ae dim env cfg s s' (.embed o b) N qs

/-- The `when` step keeps a fault-free bound `f ≤ 1`: the untaken branch has a non-negative
weight. -/
theorem cond_mul {k : Nat} {Nb : Square dim → Square dim} {Cb : BaseCom dim} {f : ℝ}
    (hf1 : f ≤ 1)
    (mb : ∀ ρ : Square dim, ρ.PosSemidef → ∀ P : Square dim, Effect P →
      f * (P * c_eval Cb ρ).trace.re ≤ (P * Nb ρ).trace.re) :
    ∀ ρ : Square dim, ρ.PosSemidef → ∀ P : Square dim, Effect P →
      f * (P * c_eval (Com.meas k Cb Com.cskip) ρ).trace.re ≤ (P * condMap k Nb ρ).trace.re := by
  intro ρ hρ P hP
  have a := mb _ (branch_psd (dim := dim) k true hρ) P hP
  have b := hP.re_nonneg (branch_psd (dim := dim) k false hρ)
  have hb : f * (P * (BaseUCom.proj k dim false * ρ * (BaseUCom.proj k dim false)ᴴ)).trace.re ≤
      (P * (BaseUCom.proj k dim false * ρ * (BaseUCom.proj k dim false)ᴴ)).trace.re := by
    nlinarith
  simp only [condMap, c_eval_meas, c_eval_skip, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  linarith

/-- **The fault-free bound.**  A realisation with stochastic faults of an allocated ground
program is a channel, its rates lie in `[0, 1]`, and for every event `P` its weight is at least
`∏ (1 − q)` times the ideal program's. -/
theorem FaultAs.mul {ae : ArrEnv} {env : VarEnv} {cfg : Placement} {s s' : ACursor}
    {x : QParamPPMAST} {N : Square dim → Square dim} {qs : List ℝ}
    (h : FaultAs ae dim env cfg s s' x N qs) :
    ∃ C : BaseCom dim, AllocatedAs cfg s s' ae dim env x C ∧ Chan N ∧
      (∀ q ∈ qs, 0 ≤ q ∧ q ≤ 1) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ P : Square dim, Effect P →
        faultWeight qs * (P * c_eval C ρ).trace.re ≤ (P * N ρ).trace.re := by
  induction h with
  | @ideal cfg s s' x C hA hc =>
    exact ⟨C, hA, hc, by simp, fun ρ _ P _ ↦ by simp [faultWeight]⟩
  | @fault cfg s s' x N Φ qs q h h0 h1 hΦ ih =>
    obtain ⟨C, hC, cN, hq, m⟩ := ih
    refine ⟨C, hC, chan_convex h0 h1 cN hΦ, fun r hr ↦ ?_, fun ρ hρ P hP ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨h0, h1⟩
      · exact hq r hr
    · have a := m ρ hρ P hP
      have b := mul_nonneg h0 (hP.re_nonneg (hΦ.psd ρ hρ))
      have c1 : 0 ≤ 1 - q := by linarith
      have e : (P * (((1 - q : ℝ) : ℂ) • N ρ + (q : ℂ) • Φ ρ)).trace.re =
          (1 - q) * (P * N ρ).trace.re + q * (P * Φ ρ).trace.re := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      show _ ≤ (P * (((1 - q : ℝ) : ℂ) • N ρ + (q : ℂ) • Φ ρ)).trace.re
      rw [e, faultWeight_cons, mul_assoc]
      linarith [mul_le_mul_of_nonneg_left a c1]
  | @idleBefore cfg s s' x N Nl qs q h hl ih =>
    obtain ⟨C, hC, cN, hq, m⟩ := ih
    refine ⟨C, hC, cN.comp hl.locNoise.chan, fun r hr ↦ ?_, fun ρ hρ P hP ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hl.nonneg, hl.le_one⟩
      · exact hq r hr
    · obtain ⟨P', hP', eP⟩ := cN.effect_dual hP
      have a := m ρ hρ P hP
      have b := hl.ge hP' hρ
      rw [← eP ρ, ← eP (Nl ρ)] at b
      rw [faultWeight_cons, mul_assoc]
      exact (mul_le_mul_of_nonneg_left a (by linarith [hl.le_one])).trans b
  | @app cfg s0 s1 s2 a b Na Nb qa qb ha hb iha ihb =>
    obtain ⟨Ca, hCa, cNa, hqa, ma⟩ := iha
    obtain ⟨Cb, hCb, cNb, hqb, mb⟩ := ihb
    refine ⟨Com.useq Ca Cb, hCa.app hCb, cNb.comp cNa, fun r hr ↦ ?_, fun ρ hρ P hP ↦ ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hqa r hr
      · exact hqb r hr
    · obtain ⟨P', hP', eP⟩ := cNb.effect_dual hP
      have hσ := c_eval_psd_preserving Ca ρ hρ
      have h_a := ma ρ hρ P' hP'
      have h_b := mb (c_eval Ca ρ) hσ P hP
      rw [← eP (c_eval Ca ρ), ← eP (Na ρ)] at h_a
      rw [faultWeight_append, c_eval_useq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h_b (faultWeight_mem hqa).1).trans h_a
  | @cond cfg s s' c w b Nb qs hw hb ihb =>
    obtain ⟨Cb, hCb, cNb, hq, mb⟩ := ihb
    exact ⟨Com.meas (w.eval env ae) Cb Com.cskip,
      FormalRV.QParamSpecPPM.AllocatedNormalization.cond hw hCb, chan_branch _ cNb chan_id, hq,
      cond_mul (faultWeight_mem hq).2 mb⟩
  | @condNot cfg s s' c w b Nb qs hw hk hb ihb =>
    obtain ⟨Cb, hCb, cNb, hq, mb⟩ := ihb
    have cM : Chan (condMap (w.eval env ae) Nb) := chan_branch _ cNb chan_id
    have cF := chan_recFlip (dim := dim) hk
    refine ⟨FormalRV.QParamPPM.CczTeleport.condNotCom (w.eval env ae) Cb,
      FormalRV.QParamSpecPPM.AllocatedNormalization.condNot hw hCb, cF.comp (cM.comp cF), hq,
      fun ρ hρ P hP ↦ ?_⟩
    rw [c_eval_condNotCom]
    obtain ⟨P', hP', eP⟩ := cF.effect_dual hP
    have m := cond_mul (k := w.eval env ae) (faultWeight_mem hq).2 mb
      (recFlip (w.eval env ae) ρ) (cF.psd ρ hρ) P' hP'
    rw [← eP, ← eP] at m
    exact m
  | @embed cfg s s' o b N qs hb ihb =>
    obtain ⟨C, hC, cN, hq, m⟩ := ihb
    exact ⟨C, AllocatedAs.embed o hC, cN, hq, m⟩

end Model

/-! ## The ground program -/

section Ground

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open scoped ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-- **The machine's realisations of a `.qppm` program at a parameter point with stochastic
faults** at locations of rates `qs`: instantiate, resolve, scope — as `groundDenote` does — and
realise the scoped program with `FaultAs`. -/
def FaultGround (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (f F : Nat) (ae : ArrEnv)
    (dim ab mb ma : Nat) (env : VarEnv) (p : QParamPPMAST) (N : Square dim → Square dim)
    (qs : List ℝ) : Prop :=
  ∃ (G G' outs : List QParamPPMAST) (bx : GExpr) (am : AMap) (s' : ACursor),
    inst genv ae f env p = some G ∧ rsv policy G = some G' ∧
    scopeL genv F (.lit 0) [] G' = some (outs, bx, am) ∧
    FaultAs ae dim [] (rootCfg ab mb ma) rootCursor s' (QParamPPMAST.seqAll outs) N qs

/-- The scoped program's allocated command is `groundDenote`'s. -/
theorem allocated_of_groundDenote {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat}
    {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {actual : BaseCom dim}
    {G G' outs : List QParamPPMAST} {bx : GExpr} {am : AMap}
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hi : inst genv ae f env p = some G) (hv : rsv policy G = some G')
    (hs : scopeL genv F (.lit 0) [] G' = some (outs, bx, am)) :
    ∃ s'' : ACursor, AllocatedAs (rootCfg ab mb ma) rootCursor s'' ae dim []
      (QParamPPMAST.seqAll outs) actual := by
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
      exact ⟨⟨next, cm⟩, c', actual, ha, hden, fun _ ↦ rfl⟩

/-- **The ideal run is a faulty realisation with no location**, for a checked program. -/
theorem faultGround_ideal {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat}
    {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {actual : BaseCom dim}
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hok : groundOKB policy genv f F ae dim ab mb ma env p = true) :
    FaultGround policy genv f F ae dim ab mb ma env p (c_eval actual) [] := by
  cases hi : inst genv ae f env p with
  | none => simp [groundOKB, hi] at hok
  | some G =>
    cases hv : rsv policy G with
    | none => simp [groundOKB, hi, hv] at hok
    | some G' =>
      cases hs : scopeL genv F (.lit 0) [] G' with
      | none => simp [groundOKB, hi, hv, hs] at hok
      | some r =>
        obtain ⟨outs, bx, am⟩ := r
        simp only [groundOKB, hi, hv, hs] at hok
        obtain ⟨s'', hA⟩ := allocated_of_groundDenote hden hi hv hs
        exact ⟨G, G', outs, bx, am, s'', hi, hv, hs,
          FaultAs.ideal hA (allocated_chan hok hA).1⟩

/-- **The fault-free bound for the ground program.**  Every realisation with stochastic
faults at rates `qs` is a channel, its rates lie in `[0, 1]`, and for every event `P` its weight is
at least `∏ (1 − q)` times the ideal program's. -/
theorem faultGround_mul {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat}
    {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {actual : BaseCom dim}
    {N : Square dim → Square dim} {qs : List ℝ}
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hN : FaultGround policy genv f F ae dim ab mb ma env p N qs) :
    Chan N ∧ (∀ q ∈ qs, 0 ≤ q ∧ q ≤ 1) ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ P : Square dim, Effect P →
        faultWeight qs * (P * c_eval actual ρ).trace.re ≤ (P * N ρ).trace.re := by
  obtain ⟨G, G', outs, bx, am, s', hi, hv, hs, hn⟩ := hN
  obtain ⟨C, hC, cN, hq, m⟩ := hn.mul
  obtain ⟨s'', hA⟩ := allocated_of_groundDenote hden hi hv hs
  obtain ⟨-, e⟩ := hC.unique hA
  refine ⟨cN, hq, fun ρ hρ P hP ↦ ?_⟩
  have hm := m ρ hρ P hP
  rwa [e ρ] at hm

/-- An event read on a record window inside the device is an event. -/
theorem effect_eventProj (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp') (w : Nat)
    (hw : c.recBase + w ≤ dim) : Effect (eventProj de fuel c dim pr w) :=
  ⟨psd_eventProj de fuel c pr w hw, (obs_eventProj de fuel c pr w hw).1⟩

/-- **An event under stochastic faults.**  If the ideal run meets the event `pr` with
probability at least `s`, every realisation with stochastic faults at rates `qs` below one whose
budget `Σ q/(1 − q)` is at most `Λ` meets it with probability at least `exp(−Λ) · s`. -/
theorem fault_event_ge {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat}
    {ae : ArrEnv} {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {actual : BaseCom dim}
    {N : Square dim → Square dim} {qs : List ℝ}
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hN : FaultGround policy genv f F ae dim ab mb ma env p N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp')
    (hw : c.recBase + eventWidth de fuel c pr ≤ dim)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (s : ℝ)
    (hs : s ≤ (eventProb de fuel c dim (c_eval actual ρ) pr).re) :
    Real.exp (-Λ) * s ≤ (eventProb de fuel c dim (N ρ) pr).re := by
  obtain ⟨cN, hq, m⟩ := faultGround_mul hden hN
  have hP := effect_eventProj de fuel c pr _ hw
  have hprob : ∀ X : DensityMat dim, (eventProb de fuel c dim X pr).re =
      (eventProj de fuel c dim pr (eventWidth de fuel c pr) * X).trace.re := by
    intro X
    unfold eventProb
    rw [eventProbAtWidth_eq_trace]
  have hm := m ρ hρ _ hP
  rw [← hprob, ← hprob] at hm
  have hw1 : Real.exp (-Λ) ≤ faultWeight qs :=
    (Real.exp_le_exp.mpr (neg_le_neg hΛ)).trans (exp_neg_budget_le_faultWeight qs hlt)
  have hN0 : 0 ≤ (eventProb de fuel c dim (N ρ) pr).re := by
    rw [hprob]; exact hP.re_nonneg (cN.psd ρ hρ)
  rcases le_or_gt s 0 with hs0 | hs0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs0).trans hN0
  · calc Real.exp (-Λ) * s ≤ faultWeight qs * s := mul_le_mul_of_nonneg_right hw1 hs0.le
      _ ≤ faultWeight qs * (eventProb de fuel c dim (c_eval actual ρ) pr).re :=
        mul_le_mul_of_nonneg_left hs (faultWeight_mem hq).1
      _ ≤ _ := hm

/-- At zero rates the printed located term `pL * N_L + pT * N_T + pI * N_I` is zero, whatever
the counts: the noiseless run's row has no logical-error charge. -/
theorem lsumE_zero (de : DefEnv) (F : Nat) (c : Ctx) (xL xT xI : ℂ) :
    (SExpr.evalF de F (withLoc c 0 0 0 xL xT xI) SpecText.programLterm).re = 0 := by
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c 0 0 0 xL xT xI
  simp only [SpecText.programLterm, SExpr.evalF, lpL, lpT, lpI, lxL, lxT, lxI]
  simp

end Ground

#verify_clean Chan.effect_dual
#verify_clean chan_convex
#verify_clean StochNoise.locNoise
#verify_clean StochNoise.ge
#verify_clean exp_neg_budget_le_faultWeight
#verify_clean budget_le_of_caps
#verify_clean budget_le_of_subperm_caps
#verify_clean budget_replicate
#verify_clean cond_mul
/-- **The expected number of runs.**  If every run, whatever happened in the runs before it,
fails with probability at most `1 − exp(−Λ)·b` (`fault_event_ge` gives a run of a realisation of
budget `Λ` the success probability `exp(−Λ)·b`), the expected number of runs up to the first
success is at most `1 / (exp(−Λ)·b)` (`RepeatedRuns.expected_shots_le`). -/
theorem expected_runs_le (Λ b : ℝ) (hb : 0 < b) (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - Real.exp (-Λ) * b) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 1 / (Real.exp (-Λ) * b) :=
  FormalRV.Shor.RepeatedRuns.expected_shots_le (mul_pos (Real.exp_pos _) hb)
    (by linarith [h0 0, hfail 0]) fail h0 hfail

#verify_clean FaultAs.mul
#verify_clean expected_runs_le
#verify_clean allocated_of_groundDenote
#verify_clean faultGround_ideal
#verify_clean faultGround_mul
#verify_clean effect_eventProj
#verify_clean fault_event_ge
#verify_clean lsumE_zero

end FormalRV.Descent.Passes
