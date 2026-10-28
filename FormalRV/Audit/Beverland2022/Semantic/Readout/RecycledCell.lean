import FormalRV.Audit.Beverland2022.Semantic.Bindings.Source
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.ParityGridPair
import FormalRV.QParamSpec.Basis.Readout.AdaptiveReadout
import FormalRV.QParamSpec.Basis.Phase.PhaseBandBasis
import FormalRV.Audit.Textbook.Semantic.Composition.Proof

/-!
# The actual Beverland feedback and readout cell

The complete cell is projected from the parsed `bvRecycled` loop. Its negative-angle
feedback, Hadamard, record write, and conditional reset have an exact coherent-pair
channel. On a fixed prior-record branch its coefficients are the existing adaptive
kernel's `stage` factors. The source modulus determines the prior-record indices,
history extension, and restart between the two exponent registers.

The phase table has unit entries, so it instantiates the shared kernel isometry.
Fresh records and the history invariant remain explicit state hypotheses. Composing
the interleaved multiplication/readout loop, transporting the reversed exponent labels,
and identifying the final inverse-Fourier outcome distribution are separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisAsc
open FormalRV.QParamSpec.BasisPhaseBand (gradAngle gradPhase_eq)
open FormalRV.Shor.ProgramAdapters.ParityGridPair (ascCom_scale)
open scoped BigOperators

/-- A structural projection of the parsed source, not an independently authored circuit. -/
def bvReadoutTail : Option Circ := do
  let d ← bvGadgets.find? (fun d => d.name == "bvRecycled")
  match d.body with
  | .seq _ (.seq _ (.seq _ (.forRange _ _ _
      (.seq _ (.seq _ (.forRange _ _ _ (.seq _ tail))))))) => some tail
  | _ => none

/-- Source presence also rules out a vacuous comparison between failed projections. -/
theorem beverland_readout_tail_present :
    bvReadoutTail = some (Circ.seq
      (Circ.H (.add (.var "expWire") (.var "i")))
      (Circ.mzInto (.add (.var "expWire") (.var "i"))
        (.add (.add (.add (.var "cb") (.var "readBase"))
          (.mul (.var "m") (.lit 5))) (.var "i")))) := rfl

/-- The source's classical record is absolute; only its quantum wire receives `off`. -/
theorem beverland_readout_tail_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) :
    let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
    let r := (GExpr.add (.add (.add (.var "cb") (.var "readBase"))
      (.mul (.var "m") (.lit 5))) (.var "i")).eval env aenv
    bvReadoutTail.bind (fun body => body.toBaseCom aenv dim env off) =
      some (Com.useq (Com.embedU (BaseUCom.H q))
        (Com.useq (writeCell dim q r) (writeCell dim r q))) := by
  rw [beverland_readout_tail_present]
  rfl

/-- The source suffix's exact channel includes the recorded outcome and the reset qubit. -/
theorem beverland_readout_tail_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off q r : Nat)
    (hqv : q = off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv)
    (hrv : r = (GExpr.add (.add (.add (.var "cb") (.var "readBase"))
      (.mul (.var "m") (.lit 5))) (.var "i")).eval env aenv)
    (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (f g : Nat → Bool) (hf : f r = false) (hg : g r = false) :
    ∃ C : BaseCom dim,
      bvReadoutTail.bind (fun body => body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (outerOf dim f g) =
        ((1 : ℂ) / 2) • outerOf dim (update (update f r false) q false)
          (update (update g r false) q false) +
        ((if f q then (-1 : ℂ) else 1) * (if g q then (-1 : ℂ) else 1) * (1 / 2)) •
          outerOf dim (update (update f r true) q false)
            (update (update g r true) q false) := by
  refine ⟨_, ?_, hadamard_mzInto_pair_channel dim q r hq hr hqr f g hf hg⟩
  simpa only [hqv, hrv] using beverland_readout_tail_lower dim aenv env off

#verify_clean beverland_readout_tail_present
#verify_clean beverland_readout_tail_lower
#verify_clean beverland_readout_tail_channel

/-- The complete readout cell selected from the authored recycled loop. -/
def bvReadoutCell : Option Circ := do
  let d ← bvGadgets.find? (fun d => d.name == "bvRecycled")
  match d.body with
  | .seq _ (.seq _ (.seq _ (.forRange _ _ _
      (.seq _ (.seq _ (.forRange _ _ _ cell)))))) => some cell
  | _ => none

/-- Its feedback prefix, obtained by projection rather than a replacement program. -/
def bvFeedback : Option Circ := do
  let .seq feedback _ ← bvReadoutCell | none
  some feedback

theorem beverland_feedback_present :
    bvFeedback = some (.forRange "d" (.lit 1)
      (.add (.mod (.add (.mul (.var "m") (.lit 5)) (.var "i")) (.var "nA")) (.lit 1))
      (.cif (.sub (.add (.add (.add (.var "cb") (.var "readBase"))
        (.mul (.var "m") (.lit 5))) (.var "i")) (.var "d"))
        (.Rz (.add (.var "expWire") (.var "i")) (.var "d")))) := rfl

theorem beverland_readout_cell_present :
    bvReadoutCell = some (.seq (bvFeedback.getD .skip) (bvReadoutTail.getD .skip)) := rfl

/-- Exact source lowering: the record is absolute and the rotation angle is negative. -/
noncomputable def bvFeedbackCom (dim q R j u : Nat) : BaseCom dim :=
  ascCom dim (fun k ↦ Com.meas (R + j - (1 + k))
    (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 + k))) q)) Com.cskip) u

theorem beverland_feedback_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
    let R := (GExpr.add (.var "cb") (.var "readBase")).eval env aenv
    let j := (GExpr.add (.mul (.var "m") (.lit 5)) (.var "i")).eval env aenv
    let u := j % (GExpr.var "nA").eval env aenv
    bvFeedback.bind (fun body ↦ body.toBaseCom aenv dim env off) =
      some (bvFeedbackCom dim q R j u) := by
  let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
  let R := (GExpr.add (.var "cb") (.var "readBase")).eval env aenv
  let j := (GExpr.add (.mul (.var "m") (.lit 5)) (.var "i")).eval env aenv
  rw [beverland_feedback_present]
  dsimp only [Option.bind_some]
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_fixed
    dim aenv env off _ _ _ _ (bvFeedbackCom dim q R j) _ rfl (fun _ ↦ rfl)]
  · simp only [q, R, j, nexpr_eval, Nat.add_sub_cancel, bvFeedbackCom, Nat.add_assoc]
  · intro k
    simp [q, R, j, Circ.toBaseCom, nexpr_eval, Nat.add_assoc]

/-- All pairs, including disagreeing histories: the real classical guards dephase them. -/
theorem beverland_feedback_pair (dim q R j u : Nat) (hq : q < dim)
    (hr : ∀ k < u, R + j - (1 + k) < dim) (f g : Nat → Bool) :
    c_eval (bvFeedbackCom dim q R j u) (outerOf dim f g) =
      (∏ k ∈ Finset.range u, cifKappa (R + j - (1 + k))
        (fun a b ↦ rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k))) (a q) *
          star (rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k))) (b q))) f g) •
        outerOf dim f g := by
  apply ascCom_scale
  intro k hk a b
  rw [cif_pair_channel dim _ (hr k hk) _ id _
    (embedU_Rz_pair dim q hq _) a b]
  simp only [cifSem, id_eq, ite_self]

/-- The current register begins at `j - j % nA`; every guard addresses an earlier bit. -/
theorem beverland_feedback_record_index (R j nA k : Nat)
    (hk : k < j % nA) :
    R + j - (1 + k) = R + (j - j % nA) + (j % nA - (1 + k)) ∧
      j % nA - (1 + k) < j % nA ∧ R + j - (1 + k) < R + j := by
  have hle := Nat.mod_le j nA
  omega

#verify_clean beverland_feedback_present
#verify_clean beverland_readout_cell_present
#verify_clean beverland_feedback_lower
#verify_clean beverland_feedback_pair
#verify_clean beverland_feedback_record_index

/-- The source's phase table at stage `u`, with the earlier outcomes packed low first. -/
noncomputable def bvFeedbackPhase (u p : Nat) : ℂ :=
  ∏ k ∈ Finset.range u,
    rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k))) (p.testBit (u - (1 + k)))

/-- A fixed prior-record branch turns the actual feedback loop into a diagonal phase,
while retaining all off-diagonal spectator entries. -/
theorem beverland_feedback_branch (dim q R j u p : Nat) (hu : u ≤ j)
    (hq : q < dim) (hr : ∀ k < u, R + j - (1 + k) < dim)
    (f g : Nat → Bool)
    (hf : ∀ t < u, f (R + (j - u) + t) = p.testBit t)
    (hg : ∀ t < u, g (R + (j - u) + t) = p.testBit t) :
    c_eval (bvFeedbackCom dim q R j u) (outerOf dim f g) =
      ((if f q then bvFeedbackPhase u p else 1) *
        star (if g q then bvFeedbackPhase u p else 1)) • outerOf dim f g := by
  rw [beverland_feedback_pair dim q R j u hq hr]
  have hc (k : Nat) (hk : k ∈ Finset.range u) :
      cifKappa (R + j - (1 + k))
        (fun a b ↦ rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k))) (a q) *
          star (rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k))) (b q))) f g =
      (if f q then rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k)))
        (p.testBit (u - (1 + k))) else 1) *
      star (if g q then rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k)))
        (p.testBit (u - (1 + k))) else 1) := by
    have hk' := Finset.mem_range.mp hk
    have ht : u - (1 + k) < u := by omega
    have ha : R + j - (1 + k) = R + (j - u) + (u - (1 + k)) := by omega
    simp only [cifKappa, ha, hf _ ht, hg _ ht, ite_true]
    cases hp : p.testBit (u - (1 + k)) <;> cases hqf : f q <;> cases hqg : g q <;>
      simp [rzPhase]
  have hp (b : Bool) :
      (∏ k ∈ Finset.range u, if b then rzPhase (-(Real.pi / (2 : ℝ) ^ (1 + k)))
        (p.testBit (u - (1 + k))) else 1) = if b then bvFeedbackPhase u p else 1 := by
    cases b <;> simp [bvFeedbackPhase]
  congr 1
  rw [Finset.prod_congr rfl hc, Finset.prod_mul_distrib, ← star_prod, hp, hp]

/-- Only the previous `u` outcome bits affect this stage. This is the branch key used
by the existing adaptive kernel's `kern_eq_prod` theorem. -/
theorem beverland_feedback_phase_mod (u p : Nat) :
    bvFeedbackPhase u (p % 2 ^ u) = bvFeedbackPhase u p := by
  apply Finset.prod_congr rfl
  intro k hk
  have ht : u - (1 + k) < u := by have := Finset.mem_range.mp hk; omega
  simp only [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]

/-- The recorded low word sets the inverse-Fourier feedback angle exactly. -/
theorem beverland_feedback_phase_fourier_bounded (u p : Nat) (hp : p < 2 ^ u) :
    bvFeedbackPhase u p =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(p : ℂ)) / (2 : ℂ) ^ (u + 1)) := by
  have hrev : bvFeedbackPhase u p =
      ∏ i ∈ Finset.range u,
        if p.testBit i then Complex.exp ((gradAngle (u + 1) i : ℂ) * Complex.I) else 1 := by
    unfold bvFeedbackPhase
    rw [← Finset.prod_range_reflect
      (fun i ↦ if p.testBit i then
        Complex.exp ((gradAngle (u + 1) i : ℂ) * Complex.I) else 1) u]
    apply Finset.prod_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hbit : u - (1 + k) = u - 1 - k := by omega
    have hang : u + 1 - (u - 1 - k) - 1 = 1 + k := by omega
    simp only [rzPhase, gradAngle, hbit, hang]
  have hp' : p < 2 ^ (u + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ u := by positivity
    omega
  have h := gradPhase_eq (u + 1) p hp'
  rw [Finset.prod_range_succ] at h
  simp only [Nat.testBit_lt_two_pow hp, Bool.false_eq_true, if_false, mul_one] at h
  exact hrev.trans h

/-- No bound on the supplied history word is needed: only its low `u` bits are read. -/
theorem beverland_feedback_phase_fourier (u p : Nat) :
    bvFeedbackPhase u p =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((p % 2 ^ u : Nat) : ℂ)) /
        (2 : ℂ) ^ (u + 1)) := by
  rw [← beverland_feedback_phase_mod u p]
  exact beverland_feedback_phase_fourier_bounded u (p % 2 ^ u)
    (Nat.mod_lt _ (by positivity))

/-- Writing a new outcome and resetting the recycled quantum wire extends the branch
word; previously written record bits are preserved. -/
theorem beverland_readout_history_step (R q u p : Nat) (hp : p < 2 ^ u)
    (hq : ∀ t ≤ u, q ≠ R + t) (f : Nat → Bool)
    (hf : ∀ t < u, f (R + t) = p.testBit t) (b : Bool) :
    ∀ t < u + 1,
      update (update f (R + u) b) q false (R + t) =
        (p + 2 ^ u * (if b then 1 else 0)).testBit t := by
  intro t ht
  rw [Nat.add_comm p, Nat.testBit_two_pow_mul_add _ hp]
  have hqt : R + t ≠ q := Ne.symm (hq t (by omega))
  by_cases htu : t < u
  · simp [update, hqt, htu, Nat.ne_of_lt htu, hf t htu]
  · have he : t = u := by omega
    subst t
    cases b <;> simp [update, hqt]

#verify_clean beverland_feedback_branch
#verify_clean beverland_feedback_phase_mod
#verify_clean beverland_feedback_phase_fourier_bounded
#verify_clean beverland_feedback_phase_fourier
#verify_clean beverland_readout_history_step

/-- The complete projected cell lowers to feedback followed by the actual two-write
measurement/reset suffix. No measurement or reset is dropped in this composition. -/
theorem beverland_readout_cell_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) :
    let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
    let R := (GExpr.add (.var "cb") (.var "readBase")).eval env aenv
    let j := (GExpr.add (.mul (.var "m") (.lit 5)) (.var "i")).eval env aenv
    let u := j % (GExpr.var "nA").eval env aenv
    bvReadoutCell.bind (fun body ↦ body.toBaseCom aenv dim env off) =
      some (Com.useq (bvFeedbackCom dim q R j u)
        (Com.useq (Com.embedU (BaseUCom.H q))
          (Com.useq (writeCell dim q (R + j)) (writeCell dim (R + j) q)))) := by
  have hF := beverland_feedback_lower dim aenv env off
  have hT := beverland_readout_tail_lower dim aenv env off
  rw [beverland_feedback_present] at hF
  rw [beverland_readout_tail_present] at hT
  rw [beverland_readout_cell_present, beverland_feedback_present,
    beverland_readout_tail_present]
  dsimp only [Option.bind_some, Option.getD_some] at *
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · exact hF
  · simpa only [nexpr_eval, Nat.add_assoc] using hT

/-- The actual source cell has precisely the two `stage` coefficients of the existing
adaptive kernel, and its output labels retain the outcome and reset the reused wire. -/
theorem beverland_readout_cell_branch (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off q R j u p : Nat)
    (hqv : q = off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv)
    (hRv : R = (GExpr.add (.var "cb") (.var "readBase")).eval env aenv)
    (hjv : j = (GExpr.add (.mul (.var "m") (.lit 5)) (.var "i")).eval env aenv)
    (huv : u = j % (GExpr.var "nA").eval env aenv)
    (hq : q < dim) (hr : R + j < dim) (hqr : q ≠ R + j)
    (f g : Nat → Bool) (hfr : f (R + j) = false) (hgr : g (R + j) = false)
    (hf : ∀ t < u, f (R + (j - u) + t) = p.testBit t)
    (hg : ∀ t < u, g (R + (j - u) + t) = p.testBit t) :
    ∃ C : BaseCom dim,
      bvReadoutCell.bind (fun body ↦ body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (outerOf dim f g) =
        (FormalRV.QParamSpec.BasisAdaptiveReadout.stage (bvFeedbackPhase u p) false (f q) *
          star (FormalRV.QParamSpec.BasisAdaptiveReadout.stage
            (bvFeedbackPhase u p) false (g q)) / 2) •
          outerOf dim (update (update f (R + j) false) q false)
            (update (update g (R + j) false) q false) +
        (FormalRV.QParamSpec.BasisAdaptiveReadout.stage (bvFeedbackPhase u p) true (f q) *
          star (FormalRV.QParamSpec.BasisAdaptiveReadout.stage
            (bvFeedbackPhase u p) true (g q)) / 2) •
          outerOf dim (update (update f (R + j) true) q false)
            (update (update g (R + j) true) q false) := by
  have hu : u ≤ j := by rw [huv]; exact Nat.mod_le _ _
  refine ⟨Com.useq (bvFeedbackCom dim q R j u)
    (Com.useq (Com.embedU (BaseUCom.H q))
      (Com.useq (writeCell dim q (R + j)) (writeCell dim (R + j) q))), ?_, ?_⟩
  · simpa only [hqv, hRv, hjv, huv] using
      beverland_readout_cell_lower dim aenv env off
  · rw [c_eval_useq, beverland_feedback_branch dim q R j u p hu hq
      (fun k _ ↦ by omega) f g hf hg, c_eval_smul,
      hadamard_mzInto_pair_channel dim q (R + j) hq hr hqr f g hfr hgr,
      smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;>
      cases hqf : f q <;> cases hqg : g q <;>
      simp [FormalRV.QParamSpec.BasisAdaptiveReadout.stage] <;> ring

#verify_clean beverland_readout_cell_lower
#verify_clean beverland_readout_cell_branch

/-- Inside either exponent register the next source index carries the extended history.
The modulus in the authored loop is used here, not an assumed branch-index convention. -/
theorem beverland_readout_history_next (R q j nA p : Nat) (hn : 0 < nA)
    (hnext : j % nA + 1 < nA) (hp : p < 2 ^ (j % nA))
    (hq : ∀ t ≤ j % nA, q ≠ R + (j - j % nA) + t) (f : Nat → Bool)
    (hf : ∀ t < j % nA, f (R + (j - j % nA) + t) = p.testBit t) (b : Bool) :
    ∀ t < (j + 1) % nA,
      update (update f (R + j) b) q false (R + (j + 1 - (j + 1) % nA) + t) =
        (p + 2 ^ (j % nA) * (if b then 1 else 0)).testBit t := by
  have hmod : (j + 1) % nA = j % nA + 1 := by
    rw [Nat.add_mod]
    have hn1 : 1 < nA := by omega
    rw [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hnext]
  have hle := Nat.mod_le j nA
  have hbase : j + 1 - (j + 1) % nA = j - j % nA := by omega
  have hrec : R + (j - j % nA) + j % nA = R + j := by omega
  intro t ht
  rw [hbase]
  have ht' : t < j % nA + 1 := by omega
  simpa only [hrec] using
    beverland_readout_history_step (R + (j - j % nA)) q (j % nA) p hp hq f hf b t ht'

/-- At the register boundary there are no preceding outcomes in the new register. -/
theorem beverland_readout_history_restart (j nA : Nat) (hn : 0 < nA)
    (hboundary : j % nA + 1 = nA) : (j + 1) % nA = 0 := by
  rw [Nat.add_mod]
  by_cases h1 : nA = 1
  · simp only [h1, Nat.mod_one]
  · have hn1 : 1 < nA := by omega
    rw [Nat.mod_eq_of_lt hn1, hboundary, Nat.mod_self]

#verify_clean beverland_readout_history_next
#verify_clean beverland_readout_history_restart

/-- Every source feedback entry is a unit phase; the adaptive isometry premise is
proved for this schedule rather than delegated to the paper. -/
theorem beverland_feedback_phase_unit (u p : Nat) :
    Complex.normSq (bvFeedbackPhase u p) = 1 := by
  unfold bvFeedbackPhase
  rw [map_prod]
  apply Finset.prod_eq_one
  intro k _
  unfold rzPhase
  split
  · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  · simp

/-- The source-derived table instantiates the existing adaptive isometry theorem.
This concerns the readout kernel; the multiplication/readout loop needs its own composition. -/
theorem beverland_readout_kernel_isometry (w : Nat) :
    FormalRV.QParamSpec.BasisAdaptiveReadout.IsIso
      (FormalRV.QParamSpec.BasisAdaptiveReadout.kern w bvFeedbackPhase) w :=
  FormalRV.QParamSpec.BasisAdaptiveReadout.kern_iso w bvFeedbackPhase
    beverland_feedback_phase_unit

#verify_clean beverland_feedback_phase_unit
#verify_clean beverland_readout_kernel_isometry

open FormalRV.QParamSpec.BasisAdaptiveReadout
open FormalRV.QParamSpec.CorpusShor.QftInv

/-- The source-derived adaptive kernel is the existing negative Fourier phase,
with the same input and outcome word order. -/
theorem beverland_readout_kernel_phase (w r x : Nat) :
    kern w bvFeedbackPhase r x =
      ph (r * (x % 2 ^ w)) w / (Real.sqrt 2 : ℂ) ^ w := by
  have hc (u p : Nat) (hp : p < 2 ^ u) : bvFeedbackPhase u p = ph p (u + 1) := by
    rw [beverland_feedback_phase_fourier_bounded u p hp]
    unfold ph
    congr 1
    ring
  calc
    _ = kern w (fun u p ↦ ph p (u + 1)) r x := by
      rw [kern_eq_prod, kern_eq_prod]
      congr 1
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [hc u (r % 2 ^ u) (Nat.mod_lt _ (by positivity))]
    _ = _ := by
      simpa only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] using
        kern_phase_character ph ph_zero ph_add ph_shift ph_double ph_half w 0 0 r x

/-- Exact inverse-Fourier coefficient for the mathematical adaptive kernel.
Connecting this kernel to the complete recycled program remains a channel-composition step. -/
theorem beverland_readout_kernel_fourier (w r x : Nat) :
    kern w bvFeedbackPhase r x = star (fourierK w r x) := by
  rw [beverland_readout_kernel_phase, fourierK, star_div₀]
  have hs : star (Real.sqrt ((2 : ℝ) ^ w) : ℂ) = (Real.sqrt ((2 : ℝ) ^ w) : ℂ) :=
    Complex.conj_ofReal _
  rw [hs, sqrt_two_pow_cast]
  congr 1
  unfold ph
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_pow, map_natCast, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

#verify_clean beverland_readout_kernel_phase
#verify_clean beverland_readout_kernel_fourier

open FormalRV.QParam

/-- Elaborating the actual feedback loop preserves its proved lowering, under any
lowering environment and physical offset. The source indices are frozen to literals. -/
theorem beverland_feedback_elab_lower (dim G : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (off : Nat) :
    let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
    let R := (GExpr.add (.var "cb") (.var "readBase")).eval env aenv
    let j := (GExpr.add (.mul (.var "m") (.lit 5)) (.var "i")).eval env aenv
    let u := j % (GExpr.var "nA").eval env aenv
    bvFeedback.bind (fun body ↦
      (elabAt bvGadgets aenv (G + 3) env body).toBaseCom aenv dim venv off) =
      some (bvFeedbackCom dim q R j u) := by
  rw [beverland_feedback_present]
  dsimp only [Option.bind_some]
  rw [elab_forRange]
  have hcnt :
      (GExpr.add (.mod (.add (.mul (.var "m") (.lit 5)) (.var "i")) (.var "nA"))
        (.lit 1)).eval env aenv - (GExpr.lit 1).eval env aenv =
      (GExpr.add (.mul (.var "m") (.lit 5)) (.var "i")).eval env aenv %
        (GExpr.var "nA").eval env aenv := by
    simp only [nexpr_eval, Nat.add_sub_cancel]
  rw [hcnt]
  unfold bvFeedbackCom
  refine toBaseCom_unrollAsc_asc aenv venv off _ _ (fun k ↦ ?_) _
  rw [elab_cif, elab_Rz]
  simp [Circ.toBaseCom, nexpr_eval, Nat.add_assoc]

/-- The source Hadamard, recorded measurement, and reset retain the same lowering
after elaboration, with absolute record addresses and shifted quantum addresses. -/
theorem beverland_readout_tail_elab_lower (dim G : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (off : Nat) :
    let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
    let r := (GExpr.add (.add (.add (.var "cb") (.var "readBase"))
      (.mul (.var "m") (.lit 5))) (.var "i")).eval env aenv
    bvReadoutTail.bind (fun body ↦
      (elabAt bvGadgets aenv (G + 4) env body).toBaseCom aenv dim venv off) =
      some (Com.useq (Com.embedU (BaseUCom.H q))
        (Com.useq (writeCell dim q r) (writeCell dim r q))) := by
  rw [beverland_readout_tail_present]
  dsimp only [Option.bind_some]
  rw [elab_seq, elab_H, Circ.mzInto, elab_seq, elab_measure, elab_cif, elab_X]
  rfl

/-- The complete parsed cell also lowers through the canonical elaboration path.
This is a source-lowering equality; no state or channel-correctness premise is assumed. -/
theorem beverland_readout_cell_elab_lower (dim G : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (off : Nat) :
    let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
    let R := (GExpr.add (.var "cb") (.var "readBase")).eval env aenv
    let j := (GExpr.add (.mul (.var "m") (.lit 5)) (.var "i")).eval env aenv
    let u := j % (GExpr.var "nA").eval env aenv
    bvReadoutCell.bind (fun body ↦
      (elabAt bvGadgets aenv (G + 7) env body).toBaseCom aenv dim venv off) =
      some (Com.useq (bvFeedbackCom dim q R j u)
        (Com.useq (Com.embedU (BaseUCom.H q))
          (Com.useq (writeCell dim q (R + j)) (writeCell dim (R + j) q)))) := by
  have hf := beverland_feedback_elab_lower dim (G + 3) aenv env venv off
  have ht := beverland_readout_tail_elab_lower dim (G + 2) aenv env venv off
  rw [beverland_feedback_present] at hf
  rw [beverland_readout_tail_present] at ht
  rw [beverland_readout_cell_present]
  simp only [Option.bind_some, elab_seq]
  change (match
    (elabAt bvGadgets aenv (G + 6) env (bvFeedback.getD .skip)).toBaseCom
      aenv dim venv off,
    (elabAt bvGadgets aenv (G + 6) env (bvReadoutTail.getD .skip)).toBaseCom
      aenv dim venv off with
    | some a, some b => some (Com.useq a b)
    | _, _ => none) = _
  simp only [beverland_feedback_present, beverland_readout_tail_present,
    Option.getD_some, Option.bind_some] at hf ht ⊢
  rw [hf, ht]
  simp only [nexpr_eval, Nat.add_assoc]

#verify_clean beverland_feedback_elab_lower
#verify_clean beverland_readout_tail_elab_lower
#verify_clean beverland_readout_cell_elab_lower

end FormalRV.Audit.Beverland2022.Semantic
