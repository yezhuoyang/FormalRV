/-
  FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal
  ════════════════════════════════════════════════════════════════════════════
  TIER A — the ~20M-qubit RECYCLED one-control QFT, via the FULL-WIDTH intermediate, avoiding O3.

  The GE2021 real circuit RECYCLES the exponent register to ONE control qubit (`recycledIterMeas :
  BaseCom (1 + t)`, `SemiClassicalQFT.lean`): each stage Hadamards wire `0`, feeds a
  classically-controlled phase forward onto a work wire, then MEASURE-AND-RESETS wire `0` to `|0⟩`
  (`Com.meas 0 (X 0) cskip`).  Wire `0` is reused across all stages — the width linchpin.

  ── WHAT THIS FILE PROVES (kernel-clean, `#verify_clean` each) ──

  The RESET-RECYCLE COMPOSITION, unconditionally, via O1 (`DensityPtrace.reset_factorization` +
  `ptraceFirst_kronSq`):

    • `recycledStage_reset_factor` — ONE recycled stage's channel = `kronSq |0⟩⟨0| (ptraceFirst₁ (post-
      H, post-phase state))`.  The reset genuinely returns wire `0` to a CLEAN `|0⟩⟨0|` PRODUCT factor;
      the next stage therefore sees a FRESH `|0⟩` control.  This is O1's `reset_factorization` composed.

    • `recycledStage_on_fresh` — starting from a FRESH-FORM density `kronSq |0⟩⟨0| τ` (wire-`0` control
      in `|0⟩`, work register `τ`), one recycled stage RETURNS a fresh-form density
      `kronSq |0⟩⟨0| (stageTargetChannel τ)`.  So the fresh-`|0⟩`-control form is an INVARIANT of the
      recycled loop — reusing wire `0` behaves EXACTLY like allocating a fresh `|0⟩` ancilla per stage.

    • `recycledIterMeas_on_fresh` — ★★ THE RESET-FOLD BRIDGE (the cross-dimension crux).  The whole
      `nStages`-stage recycled circuit on a fresh-form input equals the fresh form of the pure
      TARGET-register fold `targetFold` — a `Square t` recursion with NO recycled control carried between
      stages.  The `1 + t` recycled density is peeled to a `Square t` object stage-by-stage; O1 GROWS the
      effective register by a fresh `|0⟩` ancilla and SHRINKS it back each step (the recycle).  This is a
      GENUINE Born-DISTRIBUTION / density equivalence built from O1, NOT a same-dimension cast and NOT a
      diagonal-compose — the two live on different effective registers and are bridged by the reset's
      tensor-factorization, exactly the WATCH-POINT-(a) requirement.

    • The Born-marginal reading on the work register (`recycled_work_marginal_eq_targetFold_diag`): for
      any input `τ`, the recycled circuit's work-register diagonal marginal equals the diagonal of
      `targetFold τ`.

  ── WATCH POINT (b) — O3 IS NEVER INVOKED ──  Everything here is O1 (`reset_factorization`,
  `ptraceFirst_kronSq`) plus plain fold induction.  No coherent cross-ladder regroup of any
  `real_QFTinv_layer` past neighbouring `H` gates appears — the recycled loop is peeled purely by the
  reset tensor-factorization.

  ── HONEST SCOPE (the wall, reported not forced) ──  The repo's `recycledIterMeas` is measure-and-
  FORGET on wire `0` (the reset re-prepares `|0⟩`; the measured control bit is used only to feed the
  phase forward, then DISCARDED).  Consequently there is NO joint `(a+b)`-bit CONTROL-OUTCOME tuple
  stored anywhere in the recycled `1 + t` density — after every reset, wire `0` is `|0⟩`.  So the
  "recycled iterated-outcome Born distribution = full-width `scTwoRegIQFT` joint-outcome distribution"
  identification CANNOT be reached from this object by any O1+O2 argument: the joint outcome literally is
  not in the recycled density.  What O1 DOES give — and what is proven here — is the WORK-REGISTER
  (target) marginal, which the recycled circuit faithfully computes as the per-stage feed-forward fold
  with the recycled control traced out.  See §5 for the precise statement of the outcome-recording gap
  and how an outcome-recording variant (fresh classical wire per stage) would close it.

  Reuses: `DensityPtrace` (O1), `SemiClassicalQFT` (`recycledStage`/`recycledIterMeas`),
  `SemiClassicalQFTMultiControl` (O2 `outcomeSplitEquiv`).  No `sorry`/`native_decide`; kernel-clean.
-/
import FormalRV.Core.DensityPtrace
import FormalRV.QFT.SemiClassical.SemiClassicalQFT
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal

open FormalRV.Framework
open FormalRV.Shor.ShiftBaseCom (kronSq)
open FormalRV.Core.DensityPtrace (ptraceFirst reset_factorization ptraceFirst_kronSq
  ptraceFirst_add ptraceFirst_smul trace_kronSq)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase recycledStage recycledIterMeas)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl (outcomeSplitEquiv
  partial_meas_index_eq_split)

/-! ### §1 — The STAGE MATCH: one recycled stage factorizes via O1 (`reset_factorization`). -/

/-- **★ THE STAGE MATCH (Target 1).**  One recycled stage `recycledStage t θ tgt` (= `H 0 ; scCPhase 0
    tgt θ ; (meas 0 (X 0) cskip)`) has density action `kronSq |0⟩⟨0| (ptraceFirst₁ (post-H-post-phase
    state))`.  The trailing measure-and-`X`-reset is EXACTLY O1's `reset_factorization` gate, which
    erases wire `0`'s coherences (measurement) and re-prepares `|0⟩`, so wire `0` factors out as a clean
    `proj0` product tensored with the reduced work-register density on wires `1 … t`.  CONFIRMS the reset
    genuinely makes the NEXT stage see a fresh `|0⟩` control.  Pure O1 — no O3 regroup. -/
theorem recycledStage_reset_factor (t : Nat) (θ : ℝ) (tgt : Nat) (σ : DensityMat (1 + t)) :
    BaseCom.c_eval (recycledStage t θ tgt) σ
      = kronSq proj0
          (ptraceFirst 1 t (BaseCom.c_eval
            (Com.useq (Com.embedU (BaseUCom.H 0)) (scCPhase 0 tgt θ)) σ)) := by
  show BaseCom.c_eval (Com.meas 0 (Com.embedU (BaseUCom.X 0)) Com.cskip)
      (BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H 0)) (scCPhase 0 tgt θ)) σ) = _
  rw [reset_factorization]

/-! ### §2 — The reset-peel: `ptraceFirst₁ (|0⟩⟨0| ⊗ B) = B` (trace `|0⟩⟨0| = 1`). -/

/-- `trace |0⟩⟨0| = 1` (the reset re-prepares a NORMALIZED `|0⟩`). -/
theorem trace_proj0 : Matrix.trace (proj0 : Square 1) = 1 := by
  show Matrix.trace (proj0 : Matrix (Fin 2) (Fin 2) ℂ) = 1
  simp [Matrix.trace, Matrix.diag, proj0, Fin.sum_univ_two]

/-- **The reset-peel.**  Tracing out the leading (reset) qubit of a `|0⟩⟨0| ⊗ B` product returns `B`
    unchanged — the fresh `|0⟩` control carries `trace = 1`, so the work register is recovered exactly.
    Instance of O1's `ptraceFirst_kronSq` at `A = proj0`. -/
theorem ptraceFirst_kronSq_proj0 (t : Nat) (B : Square t) :
    ptraceFirst 1 t (kronSq proj0 B) = B := by
  rw [ptraceFirst_kronSq, trace_proj0, one_smul]

/-! ### §3 — The per-stage work-register channel and the fresh-form INVARIANT. -/

/-- **The per-stage WORK-REGISTER channel.**  On a fresh-`|0⟩`-control work state `τ`: prepend the fresh
    `|0⟩` control (`kronSq proj0 τ`), apply the coherent-and-measured stage body `H 0 ; scCPhase 0 tgt θ`,
    then trace out wire `0`.  A pure `Square t → Square t` map — the recycled control never appears in the
    output (it is measured/reset). -/
noncomputable def stageTargetChannel (t : Nat) (θ : ℝ) (tgt : Nat) (τ : Square t) : Square t :=
  ptraceFirst 1 t (BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H 0)) (scCPhase 0 tgt θ))
    (kronSq proj0 τ))

/-- **★★ THE FRESH-FORM INVARIANT.**  Starting from a fresh-form density `kronSq |0⟩⟨0| τ`, ONE recycled
    stage returns a fresh-form density `kronSq |0⟩⟨0| (stageTargetChannel τ)`.  So "wire `0` in `|0⟩` ⊗
    work register" is PRESERVED across the recycled loop: reusing wire `0` behaves EXACTLY as allocating a
    FRESH `|0⟩` ancilla per stage (the reset re-prepares it).  Direct from `recycledStage_reset_factor`
    (the output already IS a `kronSq proj0 (…)`) + the definition of `stageTargetChannel`. -/
theorem recycledStage_on_fresh (t : Nat) (θ : ℝ) (tgt : Nat) (τ : Square t) :
    BaseCom.c_eval (recycledStage t θ tgt) (kronSq proj0 τ)
      = kronSq proj0 (stageTargetChannel t θ tgt τ) := by
  rw [recycledStage_reset_factor]
  rfl

/-! ### §4 — THE RESET-FOLD BRIDGE (the cross-dimension crux, Target 3). -/

/-- The pure WORK-REGISTER fold over the `nStages` stages — a `Square t` recursion carrying NO recycled
    control.  This is what a FRESH-ANCILLA-per-stage circuit computes: each stage's feed-forward phase
    applied to the work register with the (fresh, then measured) control traced out. -/
noncomputable def targetFold (t nStages : Nat) (θ : Nat → ℝ) (tgt : Nat → Nat) (τ : Square t) :
    Square t :=
  (List.range nStages).foldl (fun (M : Square t) j => stageTargetChannel t (θ j) (tgt j) M) τ

/-- **★★★ THE RESET-FOLD BRIDGE (Target 3 — the cross-dimension crux).**  The WHOLE `nStages`-stage
    recycled circuit `recycledIterMeas t nStages θ tgt` on a fresh-form input `kronSq |0⟩⟨0| τ` equals the
    fresh form of the pure work-register fold, `kronSq |0⟩⟨0| (targetFold … τ)`.

    ── WHY THIS IS A GENUINE CROSS-DIMENSION EQUALITY (WATCH POINT (a)) ──  The LHS lives on `1 + t`
    qubits; `targetFold` lives on the `t`-qubit work register alone.  The bridge is NOT a same-dimension
    cast: the induction PEELS the recycled `1 + t` density down to a `Square t` object stage-by-stage.
    At each step, O1's `reset_factorization` GROWS the effective register by a fresh `|0⟩` control
    (`recycledStage_on_fresh` re-attaches `kronSq proj0 (…)`) and the next stage traces it back out —
    exactly the recycle.  The fresh `|0⟩` re-prepared by the reset IS the ancilla a fresh-wire circuit
    would allocate, so recycling one wire = using fresh wires, as a density equality (not a diagonal
    compose, not a cast).

    ── WATCH POINT (b): O3 IS NOT USED ──  The proof is fold induction over the stages closing each step
    by `recycledStage_on_fresh` (= O1).  No coherent cross-ladder regroup of `real_QFTinv_layer` past
    neighbouring `H` gates ever appears. -/
theorem recycledIterMeas_on_fresh (t nStages : Nat) (θ : Nat → ℝ) (tgt : Nat → Nat) (τ : Square t) :
    BaseCom.c_eval (recycledIterMeas t nStages θ tgt) (kronSq proj0 τ)
      = kronSq proj0 (targetFold t nStages θ tgt τ) := by
  unfold recycledIterMeas targetFold
  induction nStages with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    show BaseCom.c_eval (recycledStage t (θ n) (tgt n))
        (BaseCom.c_eval ((List.range n).foldl
          (fun c j => Com.useq c (recycledStage t (θ j) (tgt j))) Com.cskip) (kronSq proj0 τ)) = _
    rw [ih, recycledStage_on_fresh]

/-! ### §5 — THE WORK-REGISTER BORN MARGINAL, and the O2 index alignment. -/

/-- **★ THE WORK-REGISTER BORN MARGINAL.**  The recycled circuit's work-register diagonal on a fresh-form
    input equals the diagonal of the pure fold `targetFold` — evaluated at the LEADING-qubit-`0`
    (`kron_vec_combine (0 : Fin 2) k`) diagonal, i.e. the work-register value `k` with the recycled
    control in `|0⟩`.  The Born probability of reading work-register value `k` out of the recycled
    circuit therefore equals reading it out of the fresh-ancilla fold — the recycled/fresh distributions
    agree on the work register.  Direct from `recycledIterMeas_on_fresh` + the `kronSq proj0`/`ptraceFirst`
    entry laws. -/
theorem recycled_work_marginal_eq_targetFold_diag (t nStages : Nat) (θ : Nat → ℝ) (tgt : Nat → Nat)
    (τ : Square t) (k : Fin (2 ^ t)) :
    ptraceFirst 1 t (BaseCom.c_eval (recycledIterMeas t nStages θ tgt) (kronSq proj0 τ)) k k
      = (targetFold t nStages θ tgt τ) k k := by
  rw [recycledIterMeas_on_fresh, ptraceFirst_kronSq_proj0]

/-- **★ O2 — THE INDEX ALIGNMENT (re-export).**  The endianness bijection between a register split
    `Fin (2^s) × Fin (2^(dim-s))` and the joint index `Fin (2^dim)` (`outcomeSplitEquiv`), matched to
    `partial_meas_index`, is exactly what an OUTCOME-RECORDING recycled variant would use to read the
    per-stage measured control bit as the `s`-th bit of the joint outcome.  Re-exported here from the
    multi-control template (`partial_meas_index_eq_split`) so the outcome-recording slot-in has its index
    bijection ready.  It is the O2 primitive that Target 2 names; it is NOT consumed by the target-marginal
    result above (which traces the controls out), and is stated for completeness / the recorded-variant. -/
theorem partial_meas_index_split_reexport {s dim : Nat} (hsd : s ≤ dim)
    (hdvd : 2 ^ s ∣ 2 ^ dim) (o : Nat) (ho : o < 2 ^ s) (y : Fin (2 ^ dim / 2 ^ s)) :
    FormalRV.SQIRPort.partial_meas_index hdvd ⟨o, ho⟩ y
      = outcomeSplitEquiv hsd (⟨o, ho⟩, Fin.cast (by rw [Nat.pow_div hsd (by norm_num)]) y) :=
  partial_meas_index_eq_split hsd hdvd o ho y

/-! ### §6 — THE OUTCOME-RECORDING GAP (precise, honest — NOT forced).

The repo's `recycledIterMeas` is measure-and-FORGET on wire `0` (its reset is `Com.meas 0 (X 0) cskip`;
the measured bit feeds the phase forward, then wire `0` is reset to `|0⟩`).  So after every stage wire `0`
is `|0⟩` and the joint `(a+b)`-bit CONTROL-OUTCOME tuple is not stored anywhere in the `1 + t` density.
The full-width `scTwoRegIQFT`, by contrast, KEEPS all `a+b` measured control wires DISTINCT, so its final
density carries the full joint outcome and `partial_meas_index` reads it off.

CONSEQUENCE (the wall, reported not papered over): the "recycled iterated-outcome Born distribution =
full-width joint-outcome distribution" identification is NOT reachable from `recycledIterMeas` as defined —
the joint outcome literally is not in its density.  What O1 gives — and §1–§5 prove — is the WORK-REGISTER
(target) marginal, which the recycled circuit faithfully computes as the per-stage feed-forward fold with
the control traced out.

HOW AN OUTCOME-RECORDING VARIANT WOULD CLOSE IT (the honest next step, not built here): replace the
FORGET reset `Com.meas 0 (X 0) cskip` at stage `j` by a RECORD-then-reset `Com.meas 0 (CNOT 0 rⱼ ; X 0)
cskip` copying wire `0`'s outcome onto a fresh classical/ancilla wire `rⱼ` before resetting.  Then the
recorded wires `r₀ … r_{a+b-1}` carry the joint outcome; the reset-fold bridge (§4) grows the effective
register by that fresh recorded wire each step (O1 unchanged), and O2's `outcomeSplitEquiv`
(§5, `partial_meas_index_split_reexport`) reads the recorded tuple as the joint `partial_meas_index` — at
which point the joint distribution matches a fresh-ancilla full-width circuit.  This is a genuine ADDITION
to the circuit object (a per-stage record gate), not a reinterpretation of the existing one, so it is
scoped out here and named precisely. -/

/-! ### §7 — Kernel-cleanliness gates. -/

#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycledStage_reset_factor
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.trace_proj0
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.ptraceFirst_kronSq_proj0
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycledStage_on_fresh
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycledIterMeas_on_fresh
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.recycled_work_marginal_eq_targetFold_diag
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal.partial_meas_index_split_reexport

end FormalRV.QFT.RecycledQFT.Support.RecycledTargetMarginal
