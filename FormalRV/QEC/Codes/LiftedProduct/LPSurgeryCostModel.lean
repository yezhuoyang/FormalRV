import FormalRV.QEC.Codes.LiftedProduct.LPChain
import FormalRV.QEC.Codes.LiftedProduct.LPFamily
import FormalRV.QEC.LatticeSurgery.ZSurgeryBuilder
import FormalRV.QEC.Time.LogicalCycle
import FormalRV.QEC.Parametric.RoutingContract
import FormalRV.QEC.SyscallStudy.Calibration
import FormalRV.Verifier.ProofGate

/-!
# The routing syscall cost model instantiated for lifted-product codes

This module tests the surgery cost model of `RoutingContract` on lifted-product codes in the
Cain–Xu setting, reusing the footprint and routing results of `SyscallStudy.Calibration`. It proves
that the reported time `m·d` brackets the actual `m·τ_s` within a tight factor 3/2
(`T1_time_bracket`, `T1_alpha_is_tight`) while `RoutingSpecOK` excludes Cain–Xu's
`τ_s = ⌈2d/3⌉` (`T1_paper_convention_excluded`); that on `lpTiny` the verifier accepts the genuine
X-logical and the zero vector and rejects a Z-logical on the X axis, which only a genuineness check
separates (`T4a_verifier_rejects_wrong_axis`, `T4b_genuineness_separates`); and that a parallel PPM
costs the sum of its footprints and same-block pairs are rejected (`T3b_par_costs_the_sum`,
`T3d_same_block_parallel_rejected`). Its negative result is that the gadget footprint ignores the
logical's weight, so no bounded ratio relates reported and actual ancilla
(`T5a_footprint_ignores_the_logical`, `T5b_no_bounded_ratio`), realised on the 39-qubit code `lp39`
whose X-logicals have different weights (`T5d_lp39_weight_spread`); `T2a_model_is_exact` and
`T2c_family_footprints` show the model's prediction equals the compiled count.

Cain–Xu is arXiv:2603.28627; its App. C.1 sizes the surgery ancilla by the physical weight of the measured
logical. On the surface code every logical has weight Θ(d), so a model parameterised by patches and `d`
sees the operator weight for free; on an LP code the weight is not a function of `d`, so the
parameterisation is wrong in kind and no multiplicative bound repairs it. Reconfigurable neutral-atom
hardware removes the placement blindness of the surface-code study (`RoutingSpec.ancillaPerMerge` sees only
the patch count and `d`), but the leak moves to the logical's weight rather than closing. §5 pairs
`SyscallStudy.canonicalX_matW` (the per-round CNOT count does see the weight) with the qubit count, which
does not, and §2.1 follows from `SyscallStudy.T3_no_conformant_spec_matches_min_rounds`, which excludes
`⌈2d/3⌉` rounds for every conformant spec.
-/

set_option maxRecDepth 16384

namespace FormalRV.QEC.Codes.LP.CostModel

open FormalRV.QEC FormalRV.QEC.LogicalFinder FormalRV.QEC.Algebraic
open FormalRV.QEC.Codes.LP
open FormalRV.Framework FormalRV.Framework.LDPC
open FormalRV.LatticeSurgery.SurfaceShorResourceCount
open FormalRV.QEC.Time
open FormalRV.QEC.Parametric

/-! ## §1. Footprint of the canonical surgery gadget — REUSED, not re-derived.

`SyscallStudy.Calibration` §1 already establishes the builder's merged-code shape for
every data code and every target: `canonicalX_merged_n` (`merged_n = n + 1`) and
`canonicalX_check_count` (`|H̃_X| + |H̃_Z| = |H_X| + |H_Z| + 2`).  The two lines below
are all this study needs to add. -/

/-- **THE FOOTPRINT FORMULA.**  The compiled extraction circuit's physical-qubit
count, in closed form, for every code and every support.  This is the `②` column of
the numerical study — a model prediction with no free parameters.

Derived directly from `SyscallStudy.canonicalX_merged_n` and
`SyscallStudy.canonicalX_check_count`; the content is theirs, the packaging is ours. -/
theorem canonicalX_footprint (qec : QECCode) (ℓ : BoolVec) (tau bound : Nat) :
    surgeryPhysQubits (canonicalXSurgery qec ℓ tau bound)
      = (qec.n + 1) + (qec.hx.length + qec.hz.length + 2) := by
  have hn := FormalRV.QEC.SyscallStudy.canonicalX_merged_n qec ℓ tau bound
  have hc := FormalRV.QEC.SyscallStudy.canonicalX_check_count qec ℓ tau bound
  unfold surgeryPhysQubits
  omega

/-- Measurements per syndrome round: one per merged check, likewise closed form. -/
theorem canonicalX_meas_per_round (qec : QECCode) (ℓ : BoolVec) (tau bound : Nat) :
    surgeryMeasPerRound (canonicalXSurgery qec ℓ tau bound)
      = qec.hx.length + qec.hz.length + 2 :=
  FormalRV.QEC.SyscallStudy.canonicalX_check_count qec ℓ tau bound

/-! ## §2. T1 — THE TIME BOUND.  Reported `m·d`, actual `m·τ_s`; α = 3/2, TIGHT.

Two conventions collide in this repository.

* `RoutingContract.RoutingSpecOK.rounds_is_d` obliges every routing contract to run
  `d` syndrome rounds per merge — the surface-code convention.
* `LDPCSurgery.tau_s_sufficient` requires only `3·τ_s ≥ 2·d`, i.e. `τ_s ≥ ⌈2d/3⌉` —
  Cain–Xu's convention (main.tex:211, `τ_s = 2d_p/3`), chosen to balance space-like
  against time-like logical error.

So the compiler REPORTS `m·d` where the paper's gadget ACTUALLY runs `m·τ_s`. -/

/-- Rounds the routing contract reports for `m` merges at distance `d`
    (`RoutingSpecOK.rounds_is_d`). -/
def reportedRounds (m d : Nat) : Nat := m * d

/-- Rounds a Cain–Xu surgery gadget actually runs: `m` merges of `τ_s` cycles. -/
def actualRounds (m tau : Nat) : Nat := m * tau

/-- **T1 — BOUNDED ERROR (TIME).**  For any merge count `m`, distance `d` and surgery
cycle `τ_s` satisfying the framework's own fault-tolerance criterion `3τ_s ≥ 2d`
together with `τ_s ≤ d`, the reported and actual round counts bracket each other with
`α = 3/2` and `β = 1`:

    actual ≤ reported          and          2 · reported ≤ 3 · actual.

Both constants are in closed form and neither depends on the code, the program or the
logical operator.  Nothing here is assumed about LP codes: the bound is a consequence
of `tau_s_sufficient` alone. -/
theorem T1_time_bracket (m d tau : Nat) (hsuff : 2 * d ≤ 3 * tau) (hle : tau ≤ d) :
    actualRounds m tau ≤ reportedRounds m d
      ∧ 2 * reportedRounds m d ≤ 3 * actualRounds m tau := by
  unfold actualRounds reportedRounds
  constructor
  · exact Nat.mul_le_mul_left m hle
  · calc 2 * (m * d) = m * (2 * d) := by ring
      _ ≤ m * (3 * tau) := Nat.mul_le_mul_left m hsuff
      _ = 3 * (m * tau) := by ring

/-- **α = 3/2 IS ATTAINED**, so T1's constant cannot be improved.  At `d = 3`,
`τ_s = 2 = ⌈2·3/3⌉` — the exact Cain–Xu choice — one merge is reported as 3 rounds and
runs 2.  A model claiming any `α < 3/2` is refuted by this witness. -/
theorem T1_alpha_is_tight :
    2 * reportedRounds 1 3 = 3 * actualRounds 1 2 := rfl

/-- ...and the witness satisfies T1's hypotheses, so it is a point OF the bracket and
not a counterexample to it. -/
theorem T1_tight_witness_is_admissible : 2 * 3 ≤ 3 * 2 ∧ (2 : Nat) ≤ 3 :=
  ⟨Nat.le_refl 6, Nat.le_succ 2⟩

/-! ### §2.1 The obligation bundle EXCLUDES the paper's convention.

T1 measures a gap.  This subsection shows the gap cannot be closed by supplying a
different `RoutingSpec`: `RoutingSpecOK` does not merely PREFER `rounds = d`, it
REQUIRES it, so no contract implementing Cain–Xu's surgery cycle can satisfy the
obligations the repository's resource theorems consume. -/

/-- A routing contract that runs Cain–Xu's surgery cycle `τ_s = ⌈2d/3⌉` rather than
`d`, with the strip model's routing width. -/
def cainXuRouting : RoutingSpec :=
  { name := "cain-xu(ceil(2d/3) per merge)"
    ancillaPerMerge := fun k d => k * d
    roundsPerMerge := fun d => (2 * d + 2) / 3 }

/-- It really is the paper's cycle count: `τ_s = ⌈2d/3⌉` satisfies the framework's
fault-tolerance criterion at every distance. -/
theorem cainXuRouting_tau_s_sufficient (d : Nat) :
    2 * d ≤ 3 * cainXuRouting.roundsPerMerge d := by
  show 2 * d ≤ 3 * ((2 * d + 2) / 3)
  omega

/-- ...and it is strictly cheaper than `d` from `d = 3` on, so it is a genuinely
different contract and not a renaming. -/
theorem cainXuRouting_is_cheaper : cainXuRouting.roundsPerMerge 3 < 3 := by
  show (2 * 3 + 2) / 3 < 3
  omega

/-- **THE STRUCTURAL OBSTRUCTION** (an INSTANCE of prior work).  `cainXuRouting` does
not satisfy `RoutingSpecOK`.  The failing clause is `rounds_is_d`, which pins the round
count to the code distance; the paper's `2d/3` violates it from `d = 3` on.

The general fact is NOT new and is not proved here: it is
`SyscallStudy.T3_no_conformant_spec_matches_min_rounds`, which quantifies over ALL
routing specs and is strictly stronger.  We derive our instance from it, so the
dependence is visible in the proof term rather than asserted in a comment.

Consequence for this study: the repository's routing-contract theorems (`progRounds_eq`
and every resource line consuming it) are unavailable to a Cain–Xu-faithful cost model,
so T1's 3/2 over-count is forced by the obligation bundle rather than chosen. -/
theorem T1_paper_convention_excluded : ¬ RoutingSpecOK cainXuRouting := fun h =>
  FormalRV.QEC.SyscallStudy.T3_no_conformant_spec_matches_min_rounds
    cainXuRouting h 3 (Nat.le_refl 3) rfl

/-- The `stripRouting` contract that IS admissible pays exactly the T1 factor against
the paper at `d = 3`: 3 rounds reported, 2 actually needed. -/
theorem T1_gap_at_d3 :
    stripRouting.roundsPerMerge 3 = 3 ∧ cainXuRouting.roundsPerMerge 3 = 2 :=
  ⟨rfl, rfl⟩

/-! ## §3. T4 — WHAT THE VERIFIER CANNOT SEE, ON AN LP CODE.

`verify_surgery_gadget = dimensions_consistent && tau_s_sufficient && merged_is_qldpc
&& merged_is_css && targets_logical_correctly`. The CSS conjunct rejects anticommuting merges;
`targets_logical_correctly` is true by construction of `canonicalXSurgery` for ANY
vector.  `QEC/Parametric/CssAxis.lean` proves this for the rotated surface code.  The
prompt for this study asks whether the same trap exists for LP codes and requires the
fix to be re-derived per family — §3 does that on `lpTiny = LP(A, A†)`,
`ℓ = 3`, `A = [1  x]`, i.e. `[[15, 3, ·]]`.

The three targets below are the genuine X-logical, the all-zero vector, and a genuine
Z-logical used on the wrong axis. The verifier accepts the first two and rejects the
wrong-axis non-code. A separate genuineness obligation accepts exactly the first. -/

/-- The tiny LP code's first computed X-logical, support `{2,3}`. -/
def lpLX : BoolVec := (logicalX lpTiny).getD 0 []

/-- Its first computed Z-logical, support `{2,6}` — a genuine logical of the code, but
of the WRONG CSS type for an X-surgery builder. -/
def lpLZ : BoolVec := (logicalZ lpTiny).getD 0 []

/-- Garbage: the all-zero vector, which is not a logical operator at all. -/
def lpZero : BoolVec := zero_vec 15

/-- The data code as the framework's `QECCode`, `k = 3`, declared `d = 3`. -/
def lpQ : QECCode := lpTiny.toQECCode 3 3

/-- The merged code of a gadget, viewed as a CSS code so its commutation is checkable.
(Defined locally: `CssAxis.mergedCSS` lives in `QEC/Parametric` and is stated for the
surface-code board.) -/
def mergedCSS (g : SurgeryGadget) : CSSCode :=
  ⟨g.merged_n, g.merged_hx, g.merged_hz⟩

/-- **The separating obligation.**  `v` is a genuine X-type logical of `c`: it commutes
with every Z-check, and it is not itself a product of X-stabilizers.  This is the
predicate `verify_surgery_gadget` does NOT contain. -/
def genuineXLogical (c : CSSCode) (v : BoolVec) : Bool :=
  c.hz.all (fun r => ! gf2dot r v) && ! inRowspace c.hx v

/-- The three gadgets: same code, same `τ_s`, same qLDPC bound, same builder — only
the target vector differs. -/
def gX : SurgeryGadget := canonicalXSurgery lpQ lpLX 2 8
def gZintoX : SurgeryGadget := canonicalXSurgery lpQ lpLZ 2 8
def gZero : SurgeryGadget := canonicalXSurgery lpQ lpZero 2 8

/-- The strengthened verifier rejects the wrong-axis non-code. It still accepts identity
measurements, so acceptance alone does not assert a nontrivial logical observable. -/
theorem T4a_verifier_rejects_wrong_axis :
    SurgeryGadget.verify_surgery_gadget gX = true
    ∧ SurgeryGadget.verify_surgery_gadget gZintoX = false
    ∧ SurgeryGadget.verify_surgery_gadget gZero = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **T4b — THE SEPARATING OBLIGATION SPLITS THEM.**  Genuineness accepts exactly the
X-logical.  Because the three gadgets differ only in the target vector, this is
attributable: the verifier's blindness is to the vector, not to the board or builder. -/
theorem T4b_genuineness_separates :
    genuineXLogical lpTiny lpLX = true
    ∧ genuineXLogical lpTiny lpLZ = false
    ∧ genuineXLogical lpTiny lpZero = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Feeding the Z-logical to the X-surgery builder produces anticommuting merged checks.
The strengthened verifier rejects this lifted-product instance. -/
theorem T4c_css_axis_defect_on_LP :
    (mergedCSS gZintoX).css_condition = false
    ∧ SurgeryGadget.verify_surgery_gadget gZintoX = false := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **CONTROL.**  The SAME builder on the X-logical gives a genuine CSS merged code, so
T4c is attributable to the axis and to nothing else. -/
theorem T4c_control_x_axis_is_css :
    (mergedCSS gX).css_condition = true := by decide

/-- **T4d — THE FIX, ON THE LP CODE.**  Orienting to the CSS dual (`canonicalZSurgery`)
repairs the commutation for the Z-logical, and the gadget still verifies. -/
def gZoriented : SurgeryGadget := canonicalZSurgery lpQ lpLZ 2 8

theorem T4d_oriented_merge_is_css :
    (mergedCSS gZoriented).css_condition = true
    ∧ SurgeryGadget.verify_surgery_gadget gZoriented = true := by
  refine ⟨?_, ?_⟩ <;> decide

/-- ...and orientation is free in TIME: the repaired gadget runs the same `τ_s`, at
every `τ` and every bound.  Parametric, so this is a fact about the builders. -/
theorem T4d_fix_costs_no_time (qec : QECCode) (v : BoolVec) (tau bound : Nat) :
    (canonicalZSurgery qec v tau bound).tau_s = (canonicalXSurgery qec v tau bound).tau_s :=
  rfl

/-! ## §4. T3 — PARALLEL PPM: THE NON-INTERFERENCE CONDITION, AND WHAT IT COSTS.

`CycleSchedule.wellFormed` admits a `par` junction exactly when the branches occupy
DISJOINT VIRTUAL-QUBIT RANGES (`CycleOp.disjoint`).  That is the repository's
non-interference condition, and §4 states it precisely, proves the soundness and space
laws that follow from it, and exhibits the violating pair.

The condition is PLACEMENT disjointness.  Cain–Xu's high-rate surgery (App. C.1,
`dim ker H_X'ᵀ = t > 1`) measures `t` logicals of ONE code block in parallel — the
mechanism behind the time-efficient architecture's projected speedup.  Those PPMs
share a block, hence a range.  §4.2 proves they are rejected. -/

/-- The footprint of one surgery PPM: merged block plus one syndrome ancilla per
merged check.  Equal to `surgeryPhysQubits`, by construction of `CycleOp.size`. -/
theorem ppm_size_is_footprint (g : SurgeryGadget) (base : Nat) :
    (CycleOp.ppmVia g base).size = surgeryPhysQubits g := rfl

/-- **T3a — SOUNDNESS.**  Two footprint-disjoint PPMs compose into one well-formed
parallel slot whose duration is the MAX of theirs — one time-slot for both. -/
theorem T3a_par_is_one_slot (g₁ g₂ : SurgeryGadget) (b₁ b₂ : Nat)
    (h : (CycleOp.ppmVia g₁ b₁).disjoint (CycleOp.ppmVia g₂ b₂) = true) :
    CycleSchedule.wellFormed
        (.par (.op (.ppmVia g₁ b₁)) (.op (.ppmVia g₂ b₂))) = true
    ∧ CycleSchedule.duration
        (.par (.op (.ppmVia g₁ b₁)) (.op (.ppmVia g₂ b₂)))
      = max g₁.tau_s g₂.tau_s :=
  ⟨CycleSchedule.par_ops_wellFormed _ _ h, rfl⟩

/-- **T3b — THE SPACE LAW.**  A well-formed parallel slot demands at least the SUM of
its members' footprints.  Sequential composition demands only the max.  So in this
model parallelism buys time at a strictly additive price in space. -/
theorem T3b_par_costs_the_sum (o₁ o₂ : CycleOp) (h : o₁.disjoint o₂ = true) :
    o₁.size + o₂.size
      ≤ CycleSchedule.widthDemand (.par (.op o₁) (.op o₂)) := by
  have hd : o₁.hi ≤ o₂.lo ∨ o₂.hi ≤ o₁.lo := by
    unfold CycleOp.disjoint at h
    rcases Bool.or_eq_true _ _ |>.mp h with h' | h'
    · exact Or.inl (of_decide_eq_true h')
    · exact Or.inr (of_decide_eq_true h')
  unfold CycleOp.hi CycleOp.lo at hd
  simp only [CycleSchedule.widthDemand, CycleSchedule.opsOf, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    CycleOp.hi]
  omega

/-! ### §4.1 The `n`-fold parallel slot -/

/-- `n + 1` copies of the same PPM, laid out end-to-end at stride `s`. -/
def parN (g : SurgeryGadget) (s : Nat) : Nat → CycleSchedule
  | 0 => .op (.ppmVia g 0)
  | (n + 1) => .par (parN g s n) (.op (.ppmVia g (s * (n + 1))))

/-- **T3c — TIME IS FLAT.**  However many PPMs are stacked in parallel, the slot lasts
one gadget's `τ_s`.  This is the speedup the paper wants, and the model does deliver
it — the question is what it charges, which is T3b/§5.2. -/
theorem T3c_parN_duration (g : SurgeryGadget) (s n : Nat) :
    CycleSchedule.duration (parN g s n) = g.tau_s := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show max (CycleSchedule.duration (parN g s m)) g.tau_s = g.tau_s
    rw [ih]
    exact Nat.max_self _

/-! ### §4.2 THE VIOLATING PAIR — high-rate surgery is inexpressible -/

/-- **T3d — THE NEGATIVE CONTROL.**  Two PPMs placed on the SAME block are rejected by
`wellFormed` whenever both footprints are non-empty — regardless of whether the
logicals they measure commute, overlap, or are disjoint IN THE CODE.

This is exactly Cain–Xu's high-rate surgery: `t > 1` logicals of one block measured by
one gadget.  The repository's non-interference condition is placement disjointness,
which is strictly stronger than logical disjointness, so the paper's parallel-PPM
protocol is not merely unproved here — it is inexpressible in this schedule algebra. -/
theorem T3d_same_block_parallel_rejected (g₁ g₂ : SurgeryGadget) (base : Nat)
    (h₁ : 0 < surgeryPhysQubits g₁) (h₂ : 0 < surgeryPhysQubits g₂) :
    CycleSchedule.wellFormed
      (.par (.op (.ppmVia g₁ base)) (.op (.ppmVia g₂ base))) = false := by
  have hdis : (CycleOp.ppmVia g₁ base).disjoint (CycleOp.ppmVia g₂ base) = false := by
    have e₁ : ¬ ((CycleOp.ppmVia g₁ base).hi ≤ (CycleOp.ppmVia g₂ base).lo) := by
      show ¬ (base + (g₁.merged_n + g₁.merged_hx.length + g₁.merged_hz.length) ≤ base)
      unfold surgeryPhysQubits at h₁
      omega
    have e₂ : ¬ ((CycleOp.ppmVia g₂ base).hi ≤ (CycleOp.ppmVia g₁ base).lo) := by
      show ¬ (base + (g₂.merged_n + g₂.merged_hx.length + g₂.merged_hz.length) ≤ base)
      unfold surgeryPhysQubits at h₂
      omega
    unfold CycleOp.disjoint
    simp [decide_eq_false e₁, decide_eq_false e₂]
  simp [CycleSchedule.wellFormed, CycleSchedule.opsOf, hdis]

/-- The pair really is a pair of genuine, separately-verified LP gadgets — so T3d is a
statement about the schedule algebra, not about two degenerate objects. -/
theorem T3d_witness_gadgets_verify :
    SurgeryGadget.verify_surgery_gadget gX = true
    ∧ SurgeryGadget.verify_surgery_gadget gZoriented = true := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §5. T5 — THE NEGATIVE RESULT.  SPACE HAS NO BOUNDED ERROR.

Cain–Xu App. C.1: a low-rate graph-based surgery gadget uses an ancilla system of size
`|A| = O(|P̄| log³|P̄|)`, where `|P̄|` is the PHYSICAL Hamming weight of the measured
logical.  The paper's own Extended Data Table 3 realises this — on ONE code (`bb₁₈`),
at ONE distance, with ONE data block, `|P̄| = 1` costs 39 ancilla qubits and `|P̄| = 9`
costs 189.

The repository's model cannot see this, for a reason that is structural rather than a
tuning error: `canonicalXSurgery` sets `ancilla_n := 1`, so its footprint is a function
of the CODE alone. -/

/-- **T5a — THE MODEL IS BLIND TO THE LOGICAL.**  Two surgeries on the same code, at
the same distance, over the same single block, measuring DIFFERENT logical operators,
are assigned the same footprint — for every code and every pair of supports.  Immediate
from §1, and that is the point: the blindness is in the builder's shape. -/
theorem T5a_footprint_ignores_the_logical (qec : QECCode) (ℓ₁ ℓ₂ : BoolVec)
    (tau bound : Nat) :
    surgeryPhysQubits (canonicalXSurgery qec ℓ₁ tau bound)
      = surgeryPhysQubits (canonicalXSurgery qec ℓ₂ tau bound) := by
  rw [canonicalX_footprint, canonicalX_footprint]

/-- **T5a′ — THE CONTRAST, FULLY PARAMETRIC.**  The per-round CNOT count DOES track
the logical's weight — `SyscallStudy.canonicalX_matW` proves it equals
`matW H_X + matW H_Z + rowW ℓ + 2` — while the qubit count, by T5a, does not move at
all.  So the builder is not uniformly weight-blind: it is weight-blind exactly in the
SPACE column, which is the column Cain–Xu's operation zone `N_𝒜` is made of.

Half of this contrast (the CNOT side) is prior work; only the pairing is ours. -/
theorem T5a'_cnots_see_the_weight_but_qubits_do_not
    (qec : QECCode) (ℓ₁ ℓ₂ : BoolVec) (tau bound : Nat) :
    (FormalRV.QEC.SyscallStudy.matW (canonicalXSurgery qec ℓ₁ tau bound).merged_hx
       + FormalRV.QEC.SyscallStudy.matW (canonicalXSurgery qec ℓ₁ tau bound).merged_hz)
      + FormalRV.QEC.SyscallStudy.rowW ℓ₂
    = (FormalRV.QEC.SyscallStudy.matW (canonicalXSurgery qec ℓ₂ tau bound).merged_hx
       + FormalRV.QEC.SyscallStudy.matW (canonicalXSurgery qec ℓ₂ tau bound).merged_hz)
      + FormalRV.QEC.SyscallStudy.rowW ℓ₁
    ∧ surgeryPhysQubits (canonicalXSurgery qec ℓ₁ tau bound)
      = surgeryPhysQubits (canonicalXSurgery qec ℓ₂ tau bound) := by
  refine ⟨?_, T5a_footprint_ignores_the_logical qec ℓ₁ ℓ₂ tau bound⟩
  rw [FormalRV.QEC.SyscallStudy.canonicalX_matW,
      FormalRV.QEC.SyscallStudy.canonicalX_matW]
  omega

/-- Cain–Xu's ancilla law, as an INTERFACE.  We assume only the lower bound: an ancilla
system that carries the support of `P̄` has at least `|P̄|` qubits.  The `log³` factor
and the constant are not needed and are not assumed. -/
structure AncillaLaw where
  /-- Ancilla qubits the gadget measuring `v` actually needs. -/
  cost : BoolVec → Nat
  /-- The support must be carried: `|P̄| ≤ |A|` (App. C.1). -/
  atLeastWeight : ∀ v, rowWeight v ≤ cost v

/-- **T5b — NO MULTIPLICATIVE BOUND EXISTS.**  Fix any code, any distance, any qLDPC
bound — so the model's reported footprint `M` is a fixed number — and fix any
constant `α`.  Then there is a logical operator whose TRUE ancilla cost exceeds
`α · M`.

This is the negative of T1 for space: where the time gap is a factor of exactly 3/2,
the space gap admits no `α` whatsoever.  The reason is T5a: the reported figure is
constant in the logical while the true figure is not bounded in it. -/
theorem T5b_no_bounded_ratio (L : AncillaLaw) (qec : QECCode) (tau bound α : Nat) :
    ∃ ℓ : BoolVec,
      α * surgeryPhysQubits (canonicalXSurgery qec ℓ tau bound) < L.cost ℓ := by
  classical
  -- A support of weight `w` for `w` large enough to beat `α · M`.
  set M : Nat := (qec.n + 1) + (qec.hx.length + qec.hz.length + 2) with hM
  refine ⟨List.replicate (α * M + 1) true, ?_⟩
  have hw : rowWeight (List.replicate (α * M + 1) true) = α * M + 1 := by
    unfold rowWeight
    simp
  have hle : rowWeight (List.replicate (α * M + 1) true)
      ≤ L.cost (List.replicate (α * M + 1) true) := L.atLeastWeight _
  have hfoot : surgeryPhysQubits
      (canonicalXSurgery qec (List.replicate (α * M + 1) true) tau bound) = M := by
    rw [canonicalX_footprint]
  rw [hfoot]
  omega

/-- **T5c — AND THE MODEL IS NOT MERELY CONSERVATIVE.**  The reported footprint is the
SAME number for the cheap and the expensive logical, so the error is an under-count on
one side rather than a uniform safety margin.  Together with T5b: the reported figure
is a lower bound of unbounded slack, not an estimate. -/
theorem T5c_same_report_unbounded_truth (L : AncillaLaw) (qec : QECCode)
    (tau bound c : Nat) :
    ∃ ℓ₁ ℓ₂ : BoolVec,
      surgeryPhysQubits (canonicalXSurgery qec ℓ₁ tau bound)
        = surgeryPhysQubits (canonicalXSurgery qec ℓ₂ tau bound)
      ∧ c ≤ L.cost ℓ₂ := by
  refine ⟨zero_vec qec.n, List.replicate c true, ?_, ?_⟩
  · exact T5a_footprint_ignores_the_logical qec _ _ tau bound
  · have := L.atLeastWeight (List.replicate c true)
    have hw : rowWeight (List.replicate c true) = c := by unfold rowWeight; simp
    omega

/-! ### §5.1 The leak is REAL on a lifted-product code, not only in principle.

`lp39 = LP(A, A†)` with `ℓ = 3` and the `2 × 3` seed below is a `[[39, 7, ·]]` LP code.
Its seven computed X-logicals do NOT have a common weight: they range over `{4, 6, 10}`.
On the rotated surface code the corresponding numbers are all `d`.  That contrast is
the whole finding — a cost model parameterised by `(patches, d)` is adequate for the
surface code because there `|P̄| = d`, and it is inadequate here because there is no
such function. -/

/-- A `[[39, 7, ·]]` lifted-product code: lift `ℓ = 3`, `2 × 3` polynomial seed. -/
def lp39 : CSSCode := code 3 [[[0], [1], [2]], [[1], [0], [2]]] 2 3

theorem lp39_n : lp39.n = 39 := rfl
theorem lp39_css : lp39.css_condition = true := by decide

/-- **T5d — THE WEIGHT SPREAD IS REAL.**  Three of `lp39`'s X-logicals have weights
4, 6 and 10 — a 2.5× spread inside ONE code at ONE distance. -/
theorem T5d_lp39_weight_spread :
    rowWeight ((logicalX lp39).getD 1 []) = 4
    ∧ rowWeight ((logicalX lp39).getD 0 []) = 6
    ∧ rowWeight ((logicalX lp39).getD 6 []) = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **T5e — AND THE MODEL PRICES THEM IDENTICALLY.**  All three surgeries report a
78-qubit footprint.  This is T5a instantiated on real objects: same code, same
distance, same single block, 2.5× spread in the quantity the paper's ancilla system
scales with, zero spread in the reported cost. -/
theorem T5e_lp39_identical_footprints :
    surgeryPhysQubits (canonicalXSurgery (lp39.toQECCode 7 3) ((logicalX lp39).getD 1 []) 2 8) = 78
    ∧ surgeryPhysQubits (canonicalXSurgery (lp39.toQECCode 7 3) ((logicalX lp39).getD 0 []) 2 8) = 78
    ∧ surgeryPhysQubits (canonicalXSurgery (lp39.toQECCode 7 3) ((logicalX lp39).getD 6 []) 2 8) = 78 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **CONTROL — the surface code does NOT show the spread.**  Every computed logical of
the distance-3 rotated surface code has weight 3 = d.  So `(patches, d)` really does
determine the operator weight there, and the model's parameterisation is adequate for
the reason it was designed. -/
theorem T5_surface_control_weight_is_d :
    ((logicalX FormalRV.QEC.Instances.surface3).map rowWeight) = [3]
    ∧ ((logicalZ FormalRV.QEC.Instances.surface3).map rowWeight) = [3] := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ### §5.2 The parallel-PPM space gap

T3b charges the SUM of footprints for a parallel slot, and T3d forbids sharing a block.
So measuring `k` logicals of one `[[n, k, d]]` block simultaneously costs at least
`k · n` in this model.  Cain–Xu's high-rate surgery does it with an ancilla system
bounded by a constant multiple of the block (main.tex:778, `γ = 1–3`), i.e. `O(n)`.
The ratio is therefore `Ω(k)`, and `k` is unbounded over the LP family — 3 for
`lpTiny`, 7 for `lp39`, 1224 for the paper's `lp₂₀^{3,7}` memory. -/

/-- **T5f — THE PARALLEL SPACE RATIO GROWS WITH THE CODE'S RATE.**  A well-formed
parallel slot of two PPMs on one `[[n, ·, ·]]` code already demands more than `2n`
qubits, whereas the whole block is `n`.  Iterating T3b, `k` simultaneous PPMs demand
`≥ k · n`; the paper's construction demands `O(n)`.  Stated here for the base case,
which is the case the algebra can express at all. -/
theorem T5f_two_parallel_ppms_cost_two_blocks (qec : QECCode) (ℓ₁ ℓ₂ : BoolVec)
    (tau bound b₁ b₂ : Nat)
    (h : (CycleOp.ppmVia (canonicalXSurgery qec ℓ₁ tau bound) b₁).disjoint
         (CycleOp.ppmVia (canonicalXSurgery qec ℓ₂ tau bound) b₂) = true) :
    2 * qec.n
      ≤ CycleSchedule.widthDemand
          (.par (.op (.ppmVia (canonicalXSurgery qec ℓ₁ tau bound) b₁))
                (.op (.ppmVia (canonicalXSurgery qec ℓ₂ tau bound) b₂))) := by
  have hsum := T3b_par_costs_the_sum _ _ h
  rw [ppm_size_is_footprint, ppm_size_is_footprint, canonicalX_footprint,
      canonicalX_footprint] at hsum
  omega

/-! ## §6. T2 — REALISABILITY.  The model prediction IS the compiled count.

T5 says the model's SHAPE is wrong for qLDPC ancilla systems.  T2 says the model is
nonetheless an honest description of the object the repository actually compiles: the
closed-form prediction of §1 equals the counted footprint of the verified gadget,
parametrically and then on three LP instances.  Without T2 the criticism in T5 would be
aimed at nothing. -/

/-- **T2a — THE PREDICTION IS EXACT, FOR EVERY LP CODE.**  This is `canonicalX_footprint`
read as a contract: supply `(n, |S_X|, |S_Z|)` and the model returns the compiled
circuit's width with no residual. -/
theorem T2a_model_is_exact (qec : QECCode) (ℓ : BoolVec) (tau bound : Nat) :
    surgeryPhysQubits (canonicalXSurgery qec ℓ tau bound)
      = (qec.n + 1) + (qec.hx.length + qec.hz.length + 2) :=
  canonicalX_footprint qec ℓ tau bound

/-- **T2b — A CONCRETE REALISING REGIME.**  On `lpTiny` the gadget passes
`verify_surgery_gadget`, measures a GENUINE logical (the separating obligation of T4b),
runs Cain–Xu's own `τ_s = ⌈2d/3⌉ = 2` at `d = 3`, and its resources are exactly the
model's prediction: 30 physical qubits, 14 measurements per round, 28 in total.

This is the realisability the study needs: a parameter regime in which the modelling is
about something that exists. -/
theorem T2b_lpTiny_realises_the_model :
    SurgeryGadget.verify_surgery_gadget gX = true
    ∧ genuineXLogical lpTiny lpLX = true
    ∧ gX.tau_s = 2
    ∧ 2 * 3 ≤ 3 * gX.tau_s
    ∧ surgeryPhysQubits gX = 30
    ∧ surgeryMeasPerRound gX = 14
    ∧ surgeryTotalMeas gX = 28 := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide⟩

/-- **T2c — AND IT SCALES ACROSS THE FAMILY.**  Three lifted products of increasing
size, each with a verified X-surgery whose footprint matches the closed form.
`lp25 = LP(ℓ=5, [1  x²])` is `[[25,·,·]]`; `lp39` is `[[39,7,·]]`. -/
theorem T2c_family_footprints :
    surgeryPhysQubits (canonicalXSurgery lpQ lpLX 2 8) = 30
    ∧ surgeryPhysQubits
        (canonicalXSurgery (lp25.toQECCode 5 3) ((logicalX lp25).getD 0 []) 2 8) = 48
    ∧ surgeryPhysQubits
        (canonicalXSurgery (lp39.toQECCode 7 3) ((logicalX lp39).getD 0 []) 2 8) = 78 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §7. THE GATE. -/

#verify_clean canonicalX_footprint
#verify_clean canonicalX_meas_per_round
#verify_clean T1_time_bracket
#verify_clean T1_alpha_is_tight
#verify_clean T1_tight_witness_is_admissible
#verify_clean cainXuRouting_tau_s_sufficient
#verify_clean cainXuRouting_is_cheaper
#verify_clean T1_paper_convention_excluded
#verify_clean T1_gap_at_d3
#verify_clean T4a_verifier_rejects_wrong_axis
#verify_clean T4b_genuineness_separates
#verify_clean T4c_css_axis_defect_on_LP
#verify_clean T4c_control_x_axis_is_css
#verify_clean T4d_oriented_merge_is_css
#verify_clean T4d_fix_costs_no_time
#verify_clean ppm_size_is_footprint
#verify_clean T3a_par_is_one_slot
#verify_clean T3b_par_costs_the_sum
#verify_clean T3c_parN_duration
#verify_clean T3d_same_block_parallel_rejected
#verify_clean T3d_witness_gadgets_verify
#verify_clean T5a_footprint_ignores_the_logical
#verify_clean T5a'_cnots_see_the_weight_but_qubits_do_not
#verify_clean T5b_no_bounded_ratio
#verify_clean T5c_same_report_unbounded_truth
#verify_clean lp39_n
#verify_clean lp39_css
#verify_clean T5d_lp39_weight_spread
#verify_clean T5e_lp39_identical_footprints
#verify_clean T5_surface_control_weight_is_d
#verify_clean T5f_two_parallel_ppms_cost_two_blocks
#verify_clean T2a_model_is_exact
#verify_clean T2b_lpTiny_realises_the_model
#verify_clean T2c_family_footprints

end FormalRV.QEC.Codes.LP.CostModel
