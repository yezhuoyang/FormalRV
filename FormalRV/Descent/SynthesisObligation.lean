/-
  FormalRV.Descent.SynthesisObligation
  ════════════════════════════════════
  **A2 — THE REPAIRED CLIFFORD+T SYNTHESIS CONTRACT, AND A THEOREM THAT CONSUMES IT.**

  Round 1 shipped `WholeProgram.SynthesisContract` (WholeProgram.lean:415).  Three independent
  audits found it (F4) angle-convention-wrong by a factor of 4, (F5) satisfiable by a physically
  absurd "arbitrarily accurate synthesis at zero T-cost" instance, (F6) needlessly hostile to
  ancilla-assisted synthesis — and, worst, ORPHANED: no theorem anywhere took it as a hypothesis.

  This module rebuilds it.  Its deliverables, in order of importance:

    §1  **The angle convention, PINNED** — three mutually-consistent readings of "the rung angle"
        (`controlled_Rz` parameter / SQIR single-qubit `Rz` parameter / Litinski full Pauli angle)
        are named, related by explicit theorems, and the factor-4 confusion is turned into a
        THEOREM (`factor_four_trap`) plus decidable `#guard`s with an oracle that is NOT a
        restatement of its own input (`naiveDepthBound_iff` / `pauliDepthBound_iff` tie the Bools
        to the real-valued statements).
    §2  `SynthObligation` — the repaired contract.  The accuracy field is stated against the
        LITERAL repo circuit `BaseUCom.controlled_Rz q t (rungLam d)`, so no angle can be
        misread; the T-count is bounded below by the accuracy (`tcount_floor`), and the PPM
        program is not a free field but `C.compile synth` for a supplied
        `CliffordTToPPMProgContract`.
    §3  **F5 discharged as theorems** — `no_free_lunch`, `round1_free_lunch_excluded`,
        `empty_ppm_forces_trivial_accuracy`: the round-1 counterexample (`eps = 10⁻¹⁰⁰`,
        `tcount = 0`, `ppm = []`) provably does NOT satisfy the repaired fields.
    §4  **The consuming theorem** — `phase_ladder_synthesis_capstone`: from a list of obligations,
        one per rung, the ASSEMBLED circuit is within `(#rungs)·ε` of the repo's own EXACT ladder
        object `AQFTCompile.compileLadder c rs`, AND is realized by a single `PPMProg` that is
        well-formed with CCZ-magic zero (T-only), AND every rung carries the no-free-lunch
        guarantee `2^(-tcount) ≤ ε`.
    §5  **Non-degenerate inhabitation** — a concrete instance at rung distance `d = 1`, width 2,
        `ε = 1/8 > 0`, `tcount = 3 > 0`, with TRUE synthesis error `0`; and the capstone applied
        to it on a NON-EMPTY one-rung ladder.  §5.1 makes both witnesses UNCONDITIONAL and, in the
        same breath, PROVES that the structural PPM contract is semantically blind.

  ## ⚠⚠ THE ANGLE CONVENTION — read this before touching anything in §2

  Three different real numbers are all called "the angle of the rung at distance `d`".  This
  module names all three and never lets them mix:

  * `rungLam d = −π/2^d` — the **`controlled_Rz` parameter**.  This is the number that
    `FormalRV.Framework.BaseUCom.inverse_qft_phase_ladder` actually passes (QPE/QPE.lean:66:
    `controlled_Rz j target (-(π / 2 ^ (j - target))))`, so `d = j − target`), and the number
    `AQFTCompile.compileRot` passes (QFT/AQFTCompile.lean:48).  `compileRot_angle_is_rungLam`
    proves the identification by `rfl`.
  * `rungLam d / 2` — the **SQIR single-qubit `Rz` parameter** inside the five-gate expansion
    `controlled_Rz q t lam = Rz(lam/2) q ; CNOT ; Rz(−lam/2) t ; CNOT ; Rz(lam/2) t`
    (QPE/QPE.lean:50-54).
  * `rungPauliAngle d = π/2^(d+2)` — the **full-angle Litinski Pauli angle**, i.e. the convention
    of `RAngle.val` and of `AngleDepth.RAngleN.val`.  A diagonal phase `diag(1, e^{iφ})` is the
    Litinski rotation of angle `|φ|/2` (Descent/Prims.lean:837-841), and the SQIR parameter is
    already `lam/2`, so **the Litinski angle is `|lam|/4`** — `rungPauliAngle_eq_lam_div_four`.

  `AngleDepth.rungAngle d = ⟨d+2⟩` (Descent/AngleDepth.lean:479) has
  `(AngleDepth.rungAngle d).val = π/2^(d+2)` definitionally (AngleDepth.lean:481, proved by
  `rfl`), i.e. it is EXACTLY this module's `rungPauliAngle d`.  See the honest-scope note below
  for why this file does not import `AngleDepth`.

  **The round-1 bug**: `SynthesisContract.synth_accurate` fed `alpha.val = π/2^exp` — a Litinski
  angle — directly as the `lam` of `controlled_Rz`.  That is off by a factor of 4, and it is not
  a harmless off-by-a-constant: it moves the RAngle-representability boundary from `d ≤ 1` to
  `d ≤ 3`, so the rungs at `d = 2, 3` — the very ones
  `Prims.QFTinv_rung_not_representable` proves are NOT representable — would have been treated as
  needing no synthesis contract at all.  `factor_four_trap` states exactly that, and
  `#guard`s pin the disagreement set to `[2, 3]`.

  ## ⚠ HONEST SCOPE — read before citing anything here

  * **This module does not touch `QFTinv m` / `real_QFTinv_layer m`.**  The ideal object the
    capstone compares against is `AQFTCompile.compileLadder c rs` — the repo's own exact
    phase-ladder object, at a cutoff `c` above every rung depth.  It is a PHASE LADDER: it
    contains no Hadamards and no bit-reversal SWAPs.  Welding `compileLadder` to
    `Framework.BaseUCom.real_QFTinv_layer m` (which interleaves `H` and `bit_reversal_swaps`) is
    a separate, NOT-delivered step, and until it lands nothing here says anything about the full
    inverse QFT.  Named missing lemma: `uc_eval (real_QFTinv_layer m) = (H/SWAP factors) *
    uc_eval (compileLadder c (rungsOf m))`.
  * **No PPM run-semantics.**  `CliffordTToPPMProgContract`
    (PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:57) is STRUCTURAL: it gives `wf` and
    `countMagicCCZ = 0`, not a denotational equality between the `PPMProg` and the `BaseUCom`.
    So "`Q` is realized by a T-only `PPMProg`" here means exactly: *the supplied compiler's
    output on `Q` is well-formed and consumes no CCZ magic*.  It does NOT mean the `PPMProg` has
    been proved to implement `Q`.  That field arrives with the Phase-D semantics bridge, exactly
    as `AQFTCliffordTBoundary`'s own docstring says.  The contract is a `structure`, never an
    `axiom`: every theorem below is conditional on a supplied instance.
    §5.1 proves this limitation rather than merely asserting it:
    `structural_contract_is_semantically_blind` exhibits a `CliffordTToPPMProgContract` that maps
    EVERY circuit at EVERY width to the SAME three-T program and still discharges both fields.
  * **The unconditional witnesses of §5.1 use that blind compiler.**  They prove the repaired
    fields are JOINTLY SATISFIABLE at `eps = 1/8 > 0`, `tcount = 3 > 0`, rung distance `1 ≥ 1` —
    they do NOT exhibit a real synthesizer or a real PPM compilation.  The conditional witnesses
    of §5 (`synthObligation_at_distance_one`, `capstone_witness`) are the ones to instantiate
    with a genuine `C` when one exists.
  * **`tcount_floor` is a DECLARATION DISCIPLINE, not a proved lower bound on real synthesis.**
    It is a contract field asserting `2^(−tcount) ≤ eps` (equivalently `tcount ≥ log₂(1/eps)`,
    `tcount_ge_logb`).  It is the information-theoretic direction of Ross–Selinger and it is what
    excludes the free lunch, but this repo does not PROVE that Clifford+T synthesis needs
    `Θ(log(1/eps))` T gates — no such counting theorem exists here.  It also means the contract
    cannot express `eps = 0`: an exactly-representable rung enters with `eps = 2^(−tcount)` and
    TRUE error `0`, which is what `synthObligation_at_distance_one` exhibits.  That is a
    conservatism, not unsoundness: no legitimate realizer is rejected, it merely may not
    ADVERTISE an accuracy its T-count does not pay for.
  * **Ancilla-assisted synthesis is allowed (F6 fixed), with a caveat.**  The width `w` is a
    parameter and only `rung.q, rung.t < w` is required; `synth` may act on all `w` wires.  But
    the accuracy field compares full-width operators, so an ancilla-using realizer must return
    its ancillas to their initial state — which is what ancilla-assisted synthesis means.  The
    contract does NOT support ancillas prepared outside the `w` wires.
  * **Inhabitation covers `d ≤ 1` only.**  `synthObligation_at_distance_one` is real and
    non-degenerate, but it is at a rung the four-angle IR already represents.  At `d ≥ 2` no
    instance is exhibited: building one is the actual Ross–Selinger synthesis work, which this
    repo does not do.  `deep_rung_not_representable` records the obstruction, and — per
    `Prims`' own honest scope — it is a SINGLE-angle statement: it does not rule out a SEQUENCE
    of `RAngle` rotations realizing the rung, so it must not be cited as a full impossibility.
  * **Why `FormalRV.Descent.AngleDepth` is not imported.**  It is a round-1 sibling with no
    `.olean` in the current tree and is concurrently owned by another author; importing it would
    make this file un-elaborable and un-gateable right now.  The obstruction is therefore taken
    from `Descent/Prims.lean` — which is precisely what `AngleDepth`'s own §5 theorems are
    `simpa` wrappers of (AngleDepth.lean:496, :502) — so nothing is reproved.
    `rungPauliAngle d` is definitionally `(AngleDepth.rungAngle d).val`; a one-line swap to the
    import is all that is needed once the `.olean` exists.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import FormalRV.Descent.LadderProd
import FormalRV.Descent.UnitaryNorm
import FormalRV.Descent.Prims
import FormalRV.PPM.Gadgets.QFT.AQFTCliffordTBoundary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.SynthesisObligation

open FormalRV.Framework
open FormalRV.Framework.BaseUCom
open FormalRV.Framework.AQFTCompile
open FormalRV.Framework.CliffordTRotations
open FormalRV.PPM.Gadgets.QFTPPM
open FormalRV.PauliRotation (RAngle)
open scoped Matrix.Norms.L2Operator

/-! ## §1. THE ANGLE CONVENTION, PINNED.

Read the header's convention paragraph first.  Everything in this section exists so that a future
reader cannot repeat round 1's factor-4 slip. -/

/-- **Reading 1 — the `controlled_Rz` PARAMETER of the inverse-QFT rung at distance `d`.**

This is the literal number the repo's ladder passes: `QPE/QPE.lean:66` emits
`controlled_Rz j target (-(π / 2 ^ (j - target)))`, and `AQFTCompile.compileRot`
(QFT/AQFTCompile.lean:48) emits `controlled_Rz r.q r.t (-(π / 2 ^ r.m))`. -/
noncomputable def rungLam (d : Nat) : ℝ := -(Real.pi / 2 ^ d)

/-- **Reading 3 — the full-angle LITINSKI Pauli angle of the same rung**, `π/2^(d+2)`.

This is the convention of `RAngle.val` (PauliRotation/Semantics/Core.lean:33) and of
`AngleDepth.RAngleN.val`; `(AngleDepth.rungAngle d).val` is definitionally this number
(Descent/AngleDepth.lean:479-481). -/
noncomputable def rungPauliAngle (d : Nat) : ℝ := Real.pi / 2 ^ (d + 2)

/-- **The identification is by `rfl`**: `compileRot`'s emitted angle IS `rungLam`.  Stated so
that the ideal object of §4 is welded to the repo's compiler and not to a lookalike. -/
theorem compileRot_angle_is_rungLam {w : Nat} (c : Nat) (r : PhaseRot) :
    (compileRot c r : BaseUCom w)
      = if r.m < c then BaseUCom.controlled_Rz r.q r.t (rungLam r.m) else SKIP := rfl

theorem rungLam_neg (d : Nat) : rungLam d < 0 := by
  have h : (0:ℝ) < Real.pi / 2 ^ d := by positivity
  rw [rungLam]; linarith

theorem rungLam_abs (d : Nat) : |rungLam d| = Real.pi / 2 ^ d := by
  have h : (0:ℝ) < Real.pi / 2 ^ d := by positivity
  rw [rungLam, abs_neg, abs_of_pos h]

/-- **★★★ THE FACTOR OF 4, AS A THEOREM.**  The Litinski Pauli angle of a rung is one QUARTER of
the `controlled_Rz` parameter's magnitude.  Round 1 identified the two; this is the exact size of
that error. -/
theorem rungPauliAngle_eq_lam_div_four (d : Nat) : rungPauliAngle d = |rungLam d| / 4 := by
  rw [rungLam_abs, rungPauliAngle, pow_add]; ring

/-- The same factor, split into its two independent halves: one factor of 2 from
`controlled_Rz`'s half-angle expansion (QPE/QPE.lean:50-54), one from the full-angle Litinski
convention (Prims.lean:837-841). -/
theorem rungPauliAngle_eq_half_of_half (d : Nat) : rungPauliAngle d = |rungLam d / 2| / 2 := by
  rw [abs_div, rungLam_abs, rungPauliAngle, pow_add]
  norm_num
  ring

theorem rungPauliAngle_pos (d : Nat) : 0 < rungPauliAngle d := by
  rw [rungPauliAngle]; positivity

/-! ### §1.1 The two representability boundaries, and the trap between them. -/

/-- **The NAIVE (round-1) boundary.**  If one wrongly reads the `controlled_Rz` parameter as a
Litinski angle, the rung looks `RAngle`-representable exactly when `d ≤ 3`.  Reused from
`Prims.RAngle_representable_iff` (Descent/Prims.lean:811). -/
theorem naive_representable_iff (d : Nat) :
    (∃ a : RAngle, a.val = |rungLam d|) ↔ d ≤ 3 := by
  rw [rungLam_abs]; exact FormalRV.Descent.Prims.RAngle_representable_iff d

/-- **The CORRECT boundary.**  In the actual Litinski convention the rung is
`RAngle`-representable exactly when `d ≤ 1`.  This IS `Prims.QFTinv_rung_representable_iff`
(Descent/Prims.lean:855); nothing is reproved. -/
theorem pauli_representable_iff (d : Nat) :
    (∃ a : RAngle, a.val = rungPauliAngle d) ↔ d ≤ 1 :=
  FormalRV.Descent.Prims.QFTinv_rung_representable_iff d

/-- **★★★ THE FACTOR-4 TRAP, AS A THEOREM.**  At rung distances `d = 2` and `d = 3` the two
readings give OPPOSITE answers: naively representable, actually not.  Those are exactly the rungs
round 1's contract would have declared free of any synthesis obligation while
`Prims.QFTinv_rung_not_representable` proves they are unrepresentable. -/
theorem factor_four_trap (d : Nat) (h2 : 2 ≤ d) (h3 : d ≤ 3) :
    (∃ a : RAngle, a.val = |rungLam d|) ∧ (∀ a : RAngle, a.val ≠ rungPauliAngle d) := by
  refine ⟨(naive_representable_iff d).mpr h3, fun a ha => ?_⟩
  have := (pauli_representable_iff d).mp ⟨a, ha⟩
  omega

/-- The obstruction at every deep rung, for the record.
⚠ SINGLE-angle statement — see the header's honest scope. -/
theorem deep_rung_not_representable (d : Nat) (hd : 2 ≤ d) (a : RAngle) :
    a.val ≠ rungPauliAngle d := by
  intro ha
  have := (pauli_representable_iff d).mp ⟨a, ha⟩
  omega

/-! ### §1.2 Decidable guards for the convention, with a non-restating oracle.

Per the repo's guard discipline a band assertion is worthless if its oracle merely restates its
input.  So the two Bool predicates below are tied by THEOREMS to the real-valued statements
above, and only then guarded. -/

/-- Round-1's (WRONG) representability test for the rung at distance `d`. -/
def naiveDepthBound (d : Nat) : Bool := decide (d ≤ 3)

/-- The CORRECT representability test for the rung at distance `d`. -/
def pauliDepthBound (d : Nat) : Bool := decide (d + 2 ≤ 3)

/-- The naive Bool really does decide the naive real-valued question. -/
theorem naiveDepthBound_iff (d : Nat) :
    naiveDepthBound d = true ↔ (∃ a : RAngle, a.val = |rungLam d|) := by
  rw [naiveDepthBound, decide_eq_true_eq, naive_representable_iff]

/-- The correct Bool really does decide the correct real-valued question. -/
theorem pauliDepthBound_iff (d : Nat) :
    pauliDepthBound d = true ↔ (∃ a : RAngle, a.val = rungPauliAngle d) := by
  rw [pauliDepthBound, decide_eq_true_eq, pauli_representable_iff]
  omega

#guard ((List.range 8).filter naiveDepthBound) == [0, 1, 2, 3]
#guard ((List.range 8).filter pauliDepthBound) == [0, 1]
#guard ((List.range 8).filter (fun d => naiveDepthBound d && !pauliDepthBound d)) == [2, 3]
#guard ((List.range 8).filter naiveDepthBound) != ((List.range 8).filter pauliDepthBound)
#guard (List.range 6).map (fun d => d + 2) == [2, 3, 4, 5, 6, 7]

/-- The guarded disagreement, as a kernel-decided proposition rather than a `#guard`. -/
theorem convention_disagreement_set :
    ((List.range 8).filter (fun d => naiveDepthBound d && !pauliDepthBound d)) = [2, 3] := by
  decide

/-! ## §2. THE REPAIRED SYNTHESIS OBLIGATION.

Compare `WholeProgram.SynthesisContract` (WholeProgram.lean:415-447) field by field:

| round 1                                   | here                                                        |
|-------------------------------------------|-------------------------------------------------------------|
| `synth_accurate` uses `alpha.val` as `lam` | accuracy is stated against `controlled_Rz q t (rungLam d)`  |
| `∀ dim, q,t < dim` (no ancillas)           | one width `w`, `synth : BaseUCom w` may use all of it       |
| `tcount` unrelated to `eps`                | `tcount_floor : 2^(−tcount) ≤ eps`                          |
| `ppm` a free field                         | `ppm := C.compile synth`, plus `tcount ≤ countMagicT ppm`   |
-/

/-- **★★★ THE REPAIRED CONTRACT.**  One rung of an inverse-QFT phase ladder, realized at width
`w` by a Clifford+T circuit that is accurate to `eps`, whose T-count pays for that accuracy, and
whose PPM realization is the supplied compiler's output.

`C : CliffordTToPPMProgContract` (PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:57) is the repo's
established named obligation for "Clifford+T `BaseUCom` → `PPMProg`"; making it a PARAMETER (not
a field) is what stops the PPM side from being an unconstrained free choice. -/
structure SynthObligation (C : CliffordTToPPMProgContract) (w : Nat) where
  /-- The ladder rung being realized: control `rung.q`, target `rung.t`, distance `rung.m`.
      Same `PhaseRot` record the repo's own AQFT compiler uses (QFT/AQFTCompile.lean:38). -/
  rung : PhaseRot
  hq : rung.q < w
  ht : rung.t < w
  hqt : rung.q ≠ rung.t
  /-- The synthesized realizer.  It may act on ALL `w` wires — ancilla-assisted synthesis is
      allowed (F6); the accuracy field below then forces the ancillas to be returned clean. -/
  synth : BaseUCom w
  synth_wt : UCom.WellTyped w synth
  synth_cliffordT : IsCliffordT synth
  /-- The declared accuracy. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- **★ THE ACCURACY FIELD, IN THE PINNED CONVENTION (F4).**  The target is the LITERAL repo
      circuit `BaseUCom.controlled_Rz rung.q rung.t (rungLam rung.m)` — the object
      `AQFTCompile.compileRot` emits (`compileRot_angle_is_rungLam`).  No Litinski angle is ever
      fed to `controlled_Rz`, so the factor-4 slip is unrepresentable here. -/
  synth_accurate :
    ‖uc_eval synth
        - uc_eval (BaseUCom.controlled_Rz rung.q rung.t (rungLam rung.m) : BaseUCom w)‖ ≤ eps
  /-- The T-count of the realizer. -/
  tcount : Nat
  /-- **★ NO FREE LUNCH (F5a).**  `2^(−tcount) ≤ eps`; equivalently `tcount ≥ log₂(1/eps)`
      (`tcount_ge_logb`).  This is the information-theoretic direction of Ross–Selinger — see the
      header for why it is a declaration discipline and not a proved synthesis lower bound. -/
  tcount_floor : 1 / (2:ℝ) ^ tcount ≤ eps
  /-- **★ THE PPM SIDE IS NOT FREE (F5b).**  The declared T-count must be paid for out of the
      magic budget of the compiler's ACTUAL output on `synth`. -/
  tcount_le_ppm_magic : tcount ≤ FormalRV.Resource.countMagicT (C.compile synth)

variable {C : CliffordTToPPMProgContract} {w : Nat}

/-- The PPM realization of a rung: the supplied compiler's output on the synthesized circuit.
This is a DEFINITION, not a field — round 1's `ppm` was an unconstrained field. -/
noncomputable def SynthObligation.ppm (O : SynthObligation C w) : FormalRV.PPM.Prog.PPMProg :=
  C.compile O.synth

theorem SynthObligation.ppm_eq (O : SynthObligation C w) : O.ppm = C.compile O.synth := rfl

/-- The realization is well-formed — from `CliffordTToPPMProgContract.compile_wf`. -/
theorem SynthObligation.ppm_wf (O : SynthObligation C w) : O.ppm.wf = true :=
  C.compile_wf _ O.synth_cliffordT

/-- **The realization's magic is T-ONLY** — no CCZ states.  From
`CliffordTToPPMProgContract.compile_tOnly`. -/
theorem SynthObligation.ppm_tOnly (O : SynthObligation C w) :
    FormalRV.Resource.countMagicCCZ O.ppm = 0 :=
  C.compile_tOnly _ O.synth_cliffordT

theorem SynthObligation.tcount_le_ppm_magicT (O : SynthObligation C w) :
    O.tcount ≤ FormalRV.Resource.countMagicT O.ppm :=
  O.tcount_le_ppm_magic

/-! ## §3. F5 DISCHARGED: the absurd instance is EXCLUDED.

This is the section that turns the contract from decorative into load-bearing. -/

/-- The Ross–Selinger reading of `tcount_floor`: `tcount ≥ log₂(1/eps)`.  Stated so that the
elementary field and the task's logarithmic phrasing are provably the same requirement. -/
theorem SynthObligation.tcount_ge_logb (O : SynthObligation C w) :
    Real.logb 2 (1 / O.eps) ≤ (O.tcount : ℝ) := by
  have hpos : (0:ℝ) < (2:ℝ) ^ O.tcount := by positivity
  have h1 : 1 / O.eps ≤ (2:ℝ) ^ O.tcount := by
    rw [div_le_iff₀ O.eps_pos]
    have h := O.tcount_floor
    rw [div_le_iff₀ hpos] at h
    linarith
  have h2 : Real.logb 2 ((2:ℝ) ^ O.tcount) = (O.tcount : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
  calc Real.logb 2 (1 / O.eps) ≤ Real.logb 2 ((2:ℝ) ^ O.tcount) :=
        Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr O.eps_pos) h1
    _ = (O.tcount : ℝ) := h2

/-- The converse, which is what an INSTANCE BUILDER needs: to declare accuracy `2^(−t)` it
suffices to exhibit `t` T gates.  (Proved so that §5's witness does not have to reason about
`Real.logb` at all.) -/
theorem tcount_floor_of_logb {eps : ℝ} (heps : 0 < eps) (t : Nat)
    (h : Real.logb 2 (1 / eps) ≤ (t : ℝ)) : 1 / (2:ℝ) ^ t ≤ eps := by
  have h2 : Real.logb 2 ((2:ℝ) ^ t) = (t : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
  have h3 : Real.logb 2 (1 / eps) ≤ Real.logb 2 ((2:ℝ) ^ t) := by rw [h2]; exact h
  rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)] at h3
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ) ^ t)]
  rw [div_le_iff₀ heps] at h3
  linarith

/-- **★★★ NO FREE LUNCH.**  Zero T gates forces `eps ≥ 1` — i.e. an accuracy so poor it says
nothing (two unitaries are always within 2 of each other in the operator norm).  Round 1's
contract admitted `eps = 10⁻¹⁰⁰` at `tcount = 0`; this theorem is why it cannot recur. -/
theorem SynthObligation.no_free_lunch (O : SynthObligation C w) (h : O.tcount = 0) :
    1 ≤ O.eps := by
  have hf := O.tcount_floor
  rw [h] at hf
  simpa using hf

/-- Any non-trivial accuracy costs at least one T gate. -/
theorem SynthObligation.tcount_pos_of_eps_lt_one (O : SynthObligation C w) (h : O.eps < 1) :
    0 < O.tcount := by
  by_contra hc
  have h0 : O.tcount = 0 := by omega
  have := O.no_free_lunch h0
  linarith

/-- **The quantitative form**: accuracy better than `2^(−k)` costs strictly more than `k` T
gates.  Uniform in `k`, no numerics. -/
theorem SynthObligation.tcount_gt_of_eps_lt (O : SynthObligation C w) (k : Nat)
    (h : O.eps < 1 / (2:ℝ) ^ k) : k < O.tcount := by
  by_contra hc
  have hk : O.tcount ≤ k := by omega
  have h1 : (1:ℝ) / 2 ^ k ≤ 1 / 2 ^ O.tcount := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num) hk
  have := O.tcount_floor
  linarith

/-- **★★★ THE ROUND-1 COUNTEREXAMPLE IS EXCLUDED.**  `eps = 10⁻¹⁰⁰` with `tcount = 0` — the
instance three auditors used to show `WholeProgram.SynthesisContract` was decorative — does not
satisfy the repaired fields. -/
theorem SynthObligation.round1_free_lunch_excluded (O : SynthObligation C w)
    (heps : O.eps ≤ 1 / 10 ^ 100) (ht : O.tcount = 0) : False := by
  have h1 := O.no_free_lunch ht
  have h2 : (1:ℝ) / 10 ^ 100 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by norm_num)
  linarith

/-- **The `ppm = []` half of the same counterexample is excluded too.**  An empty PPM program has
no magic at all, so `tcount_le_ppm_magic` forces `tcount = 0`, and then `no_free_lunch` forces
`eps ≥ 1`. -/
theorem SynthObligation.empty_ppm_forces_trivial_accuracy (O : SynthObligation C w)
    (h : O.ppm = []) : 1 ≤ O.eps := by
  have h0 : O.tcount = 0 := by
    have h2 := O.tcount_le_ppm_magic
    rw [show FormalRV.Resource.countMagicT (C.compile O.synth)
          = FormalRV.Resource.countMagicT O.ppm from rfl, h] at h2
    simpa [FormalRV.Resource.countMagicT] using h2
  exact O.no_free_lunch h0

/-- The full round-1 absurd instance `(eps = 10⁻¹⁰⁰, tcount = 0, ppm = [])`, refuted in the form
the audit stated it. -/
theorem SynthObligation.round1_absurd_instance_excluded (O : SynthObligation C w) :
    ¬ (O.eps ≤ 1 / 10 ^ 100 ∧ O.ppm = []) := by
  rintro ⟨heps, hppm⟩
  have h1 := O.empty_ppm_forces_trivial_accuracy hppm
  have h2 : (1:ℝ) / 10 ^ 100 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by norm_num)
  linarith

/-! ## §4. THE CONSUMING THEOREM.

Round 1's fatal flaw was an ORPHANED contract.  Everything below takes `SynthObligation`s as
input. -/

/-- Sequence a list of circuits, left to right.  The general form of `AQFTCompile.compileLadder`
(QFT/AQFTCompile.lean:54), which is `seqAll ∘ map (compileRot c)`
(`seqAll_compileRot_eq_compileLadder`). -/
noncomputable def seqAll {w : Nat} (cs : List (BaseUCom w)) : BaseUCom w :=
  cs.foldr (fun c acc => UCom.seq c acc) SKIP

/-- `seqAll` is a matrix product over the REVERSED list — SQIR sequences left to right, matrices
compose right to left (`LadderProd.uc_eval_seq`, Descent/LadderProd.lean:187).  Mirrors
`LadderProd.uc_eval_compileLadder_prod` (Descent/LadderProd.lean:196) at the general fold. -/
theorem uc_eval_seqAll {w : Nat} (hw : 0 < w) (cs : List (BaseUCom w)) :
    (uc_eval (seqAll cs) : Square w) = (cs.reverse.map uc_eval).prod := by
  induction cs with
  | nil =>
      show (uc_eval (SKIP : BaseUCom w) : Square w) = _
      rw [uc_eval_SKIP_eq_one hw]; simp
  | cons c cs ih =>
      show (uc_eval (UCom.seq c (seqAll cs)) : Square w) = _
      rw [FormalRV.Descent.LadderProd.uc_eval_seq, ih]
      simp [List.reverse_cons, List.map_append, List.prod_append]

/-- The mapped form, which is the one the assembly consumes. -/
theorem uc_eval_seqAll_map {w : Nat} {α : Type*} (hw : 0 < w) (L : List α)
    (f : α → BaseUCom w) :
    (uc_eval (seqAll (L.map f)) : Square w)
      = (L.reverse.map (fun a => (uc_eval (f a) : Square w))).prod := by
  rw [uc_eval_seqAll hw, ← List.map_reverse, List.map_map]; rfl

theorem seqAll_wellTyped {w : Nat} (hw : 0 < w) (cs : List (BaseUCom w))
    (h : ∀ c ∈ cs, UCom.WellTyped w c) : UCom.WellTyped w (seqAll cs) := by
  induction cs with
  | nil => exact FormalRV.Descent.UnitaryNorm.skip_wellTyped hw
  | cons c cs ih =>
      exact UCom.WellTyped.seq (h c List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- **A sequence of Clifford+T circuits is Clifford+T.**  Reuses `IsCliffordT.seq`
(Core/CliffordTRotations.lean:111) and `AQFTCompile.skip_isCliffordT` (QFT/AQFTCompile.lean:60). -/
theorem seqAll_isCliffordT {w : Nat} (cs : List (BaseUCom w))
    (h : ∀ c ∈ cs, IsCliffordT c) : IsCliffordT (seqAll cs) := by
  induction cs with
  | nil => exact skip_isCliffordT
  | cons c cs ih =>
      exact IsCliffordT.seq (h c List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- The IDEAL (unsynthesized) rung circuit at width `w`. -/
noncomputable def idealRung {w : Nat} (r : PhaseRot) : BaseUCom w :=
  BaseUCom.controlled_Rz r.q r.t (rungLam r.m)

theorem idealRung_eq_compileRot {w : Nat} (c : Nat) (r : PhaseRot) (h : r.m < c) :
    (idealRung r : BaseUCom w) = compileRot c r := by
  unfold idealRung compileRot rungLam; rw [if_pos h]

theorem idealRung_wellTyped {w : Nat} (r : PhaseRot)
    (hq : r.q < w) (ht : r.t < w) (hqt : r.q ≠ r.t) :
    UCom.WellTyped w (idealRung r : BaseUCom w) :=
  FormalRV.Descent.UnitaryNorm.controlled_Rz_wellTyped r.q r.t (rungLam r.m) hq ht hqt

/-- `compileLadder` IS a `seqAll` of `compileRot`s. -/
theorem seqAll_compileRot_eq_compileLadder {w : Nat} (c : Nat) (rs : List PhaseRot) :
    seqAll (rs.map (fun r => (compileRot c r : BaseUCom w))) = compileLadder c rs := by
  unfold seqAll compileLadder; rw [List.foldr_map]

/-- **★ THE IDEAL LADDER IS THE REPO'S OWN OBJECT.**  For any cutoff `c` above every rung depth,
the sequenced ideal rungs are literally `AQFTCompile.compileLadder c rs`.  This is what stops §4's
"ideal" side from being a lookalike invented here. -/
theorem exactLadder_eq_compileLadder {w : Nat} (c : Nat) (rs : List PhaseRot)
    (h : ∀ r ∈ rs, r.m < c) :
    seqAll (rs.map (fun r => (idealRung r : BaseUCom w))) = compileLadder c rs := by
  rw [← seqAll_compileRot_eq_compileLadder c rs]
  exact congrArg seqAll (List.map_congr_left (fun r hr => idealRung_eq_compileRot c r (h r hr)))

/-- Termwise-bounded zip sum — the shape `Approx.prod_dist_le` produces and a `k · eps` bound
consumes.  Stated for an arbitrary index type, so it is reusable by any gate-replacement
compiler. -/
theorem zip_map_norm_sum_le {α : Type*} {n : ℕ} (L : List α)
    (f g : α → Matrix (Fin n) (Fin n) ℂ) (eps : ℝ)
    (h : ∀ a ∈ L, ‖f a - g a‖ ≤ eps) :
    (((L.map f).zip (L.map g)).map (fun p => ‖p.1 - p.2‖)).sum ≤ (L.length : ℝ) * eps := by
  induction L with
  | nil => simp
  | cons a t ih =>
      have h1 : ‖f a - g a‖ ≤ eps := h a List.mem_cons_self
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith

/-- **★★ THE ASSEMBLY BOUND.**  Given one `SynthObligation` per rung, each accurate to at most
`eps`, the ASSEMBLED synthesized circuit is within `(#rungs) · eps` of the assembled ideal rungs.

`Approx.prod_dist_le` (Descent/ApproxError.lean:46) supplies the telescoping;
`UnitaryNorm.norm_uc_eval_le_one` (Descent/UnitaryNorm.lean:95) discharges every norm side
condition from well-typedness.  No norm hypothesis is assumed. -/
theorem assembled_error_le (hw : 0 < w) (L : List (SynthObligation C w)) (eps : ℝ)
    (heps : ∀ O ∈ L, O.eps ≤ eps) :
    ‖(uc_eval (seqAll (L.map (fun O => O.synth))) : Square w)
        - uc_eval (seqAll (L.map (fun O => (idealRung O.rung : BaseUCom w))))‖
      ≤ (L.length : ℝ) * eps := by
  rw [uc_eval_seqAll_map hw, uc_eval_seqAll_map hw]
  set f : SynthObligation C w → Square w := fun O => uc_eval O.synth with hf
  set g : SynthObligation C w → Square w :=
    fun O => uc_eval (idealRung O.rung : BaseUCom w) with hg
  have hmemrev : ∀ O ∈ L.reverse, O ∈ L := by intro O hO; simpa using hO
  refine le_trans (FormalRV.Descent.Approx.prod_dist_le
      FormalRV.Descent.UnitaryNorm.norm_one_le_one _ _ (by simp) ?_ ?_) ?_
  · intro U hU
    obtain ⟨O, hO, rfl⟩ := List.mem_map.1 hU
    exact FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one _ O.synth_wt
  · intro V hV
    obtain ⟨O, hO, rfl⟩ := List.mem_map.1 hV
    exact FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one _
      (idealRung_wellTyped O.rung O.hq O.ht O.hqt)
  · have hbound : (((L.reverse.map f).zip (L.reverse.map g)).map (fun p => ‖p.1 - p.2‖)).sum
        ≤ ((L.reverse.length : ℝ)) * eps := by
      refine zip_map_norm_sum_le L.reverse f g eps ?_
      intro O hO
      exact le_trans O.synth_accurate (heps O (hmemrev O hO))
    simpa using hbound

/-- **★★★ THE CAPSTONE — a theorem that CONSUMES the contract and concludes about an actual PPM
object.**

Given one repaired `SynthObligation` per rung of a phase ladder, all accurate to `eps`, and any
cutoff `c` above every rung depth:

1. the assembled synthesized circuit is within `(#rungs) · eps` of the repo's own EXACT ladder
   `AQFTCompile.compileLadder c (L.map rung)`;
2. the assembled circuit is Clifford+T, so the supplied compiler realizes it as a `PPMProg`;
3. that `PPMProg` is well-formed and consumes ZERO CCZ magic — **T-only**;
4. every rung still carries the no-free-lunch guarantee `2^(−tcount) ≤ eps`.

⚠ Read the header's honest scope.  Two limits are visible in the STATEMENT itself, which is why
the name says "phase ladder" and not "iqft":
* the ideal object is `compileLadder c (L.map rung)` — a PHASE LADDER, no Hadamards, no
  bit-reversal SWAPs, hence NOT `QFTinv m`; and
* the rung list is whatever the CALLER's obligations name.  Nothing here forces it to be the rung
  list of an `m`-wire inverse QFT; making it so is the caller's job, and welding the result to
  `real_QFTinv_layer m` is a separate, undelivered step.
"Realized by a `PPMProg`" is the STRUCTURAL content of `CliffordTToPPMProgContract` (wf +
no-CCZ), not a denotational equality — see `structural_contract_is_semantically_blind`. -/
theorem phase_ladder_synthesis_capstone (hw : 0 < w) (L : List (SynthObligation C w))
    (c : Nat) (eps : ℝ)
    (hc : ∀ O ∈ L, O.rung.m < c)
    (heps : ∀ O ∈ L, O.eps ≤ eps) :
    ‖(uc_eval (seqAll (L.map (fun O => O.synth))) : Square w)
        - uc_eval (compileLadder c (L.map (fun O => O.rung)) : BaseUCom w)‖
        ≤ (L.length : ℝ) * eps
    ∧ IsCliffordT (seqAll (L.map (fun O => O.synth)))
    ∧ (C.compile (seqAll (L.map (fun O => O.synth)))).wf = true
    ∧ FormalRV.Resource.countMagicCCZ (C.compile (seqAll (L.map (fun O => O.synth)))) = 0
    ∧ (∀ O ∈ L, 1 / (2:ℝ) ^ O.tcount ≤ O.eps) := by
  have hct : IsCliffordT (seqAll (L.map (fun O => O.synth))) := by
    refine seqAll_isCliffordT _ ?_
    intro x hx
    obtain ⟨O, hO, rfl⟩ := List.mem_map.1 hx
    exact O.synth_cliffordT
  refine ⟨?_, hct, C.compile_wf _ hct, C.compile_tOnly _ hct, fun O _ => O.tcount_floor⟩
  have hideal : seqAll (L.map (fun O => (idealRung O.rung : BaseUCom w)))
      = compileLadder c (L.map (fun O => O.rung)) := by
    rw [← exactLadder_eq_compileLadder (w := w) c (L.map (fun O => O.rung))
      (by intro r hr; obtain ⟨O, hO, rfl⟩ := List.mem_map.1 hr; exact hc O hO)]
    rw [List.map_map]; rfl
  rw [← hideal]
  exact assembled_error_le hw L eps heps

/-- The per-rung PPM realizations are T-only as well (the capstone's clause 3, rung by rung). -/
theorem rungwise_ppm_tOnly (L : List (SynthObligation C w)) :
    ∀ O ∈ L, FormalRV.Resource.countMagicCCZ O.ppm = 0 ∧ O.ppm.wf = true :=
  fun O _ => ⟨O.ppm_tOnly, O.ppm_wf⟩

/-! ## §5. NON-DEGENERATE INHABITATION.

`#verify_clean` checks axioms, not satisfiability, and round 1's only witness fired at `eps = 0`,
`m = 0`.  This section exhibits a genuine instance at `eps = 1/8 > 0` and rung distance `1 ≥ 1`,
and applies the capstone to a NON-EMPTY ladder. -/

/-- The `d = 1` rung on wires `0 → 1`: the nearest-neighbour inverse-QFT rotation. -/
def demoRung : PhaseRot := { q := 0, t := 1, m := 1 }

/-- Its ideal circuit is EXACTLY Clifford+T — reused verbatim from
`AQFTCompile.controlled_Rz_isCliffordT_depth1` (QFT/AQFTCompile.lean:95): the half angles are
`T†, T`. -/
theorem demoRung_isCliffordT : IsCliffordT (idealRung demoRung : BaseUCom 2) :=
  controlled_Rz_isCliffordT_depth1 0 1

theorem demoRung_wellTyped : UCom.WellTyped 2 (idealRung demoRung : BaseUCom 2) :=
  idealRung_wellTyped demoRung (by decide) (by decide) (by decide)

/-- **★★ A NON-DEGENERATE INSTANCE.**  At rung distance `1`, width `2`, the realizer is the ideal
rung itself (`Prims.QFTinv_rung_representable_iff` says `d ≤ 1` is exactly representable), so the
TRUE synthesis error is `0`; it is declared at `eps = 1/8 > 0` with `tcount = 3`, which is what
the three `Rz(±π/4)` factors of the five-gate expansion actually cost.

The single hypothesis `hT` is a FAITHFULNESS requirement on the supplied compiler: it must charge
at least the three T gates the circuit contains.  It is not dischargeable here because
`CliffordTToPPMProgContract` is a named obligation with no instance in this repo.

⚠ This does NOT cover `d ≥ 2` (Litinski exponent `≥ 4`).  There, no instance is exhibited —
building one is Ross–Selinger synthesis, which this repo does not do.  See
`deep_rung_not_representable`. -/
theorem synthObligation_at_distance_one (C : CliffordTToPPMProgContract)
    (hT : 3 ≤ FormalRV.Resource.countMagicT (C.compile (idealRung demoRung : BaseUCom 2))) :
    ∃ O : SynthObligation C 2,
      O.rung = demoRung ∧ O.eps = 1/8 ∧ O.tcount = 3 ∧ 1 ≤ O.rung.m ∧
      ‖(uc_eval O.synth : Square 2)
          - uc_eval (BaseUCom.controlled_Rz O.rung.q O.rung.t (rungLam O.rung.m)
              : BaseUCom 2)‖ = 0 := by
  refine ⟨{ rung := demoRung
          , hq := by decide
          , ht := by decide
          , hqt := by decide
          , synth := (idealRung demoRung : BaseUCom 2)
          , synth_wt := demoRung_wellTyped
          , synth_cliffordT := demoRung_isCliffordT
          , eps := 1/8
          , eps_pos := by norm_num
          , synth_accurate := by
              show ‖(uc_eval (idealRung demoRung : BaseUCom 2) : Square 2)
                      - uc_eval (idealRung demoRung : BaseUCom 2)‖ ≤ (1:ℝ)/8
              rw [sub_self, norm_zero]; norm_num
          , tcount := 3
          , tcount_floor := by norm_num
          , tcount_le_ppm_magic := hT }, rfl, rfl, rfl, Nat.le_refl 1, ?_⟩
  show ‖(uc_eval (idealRung demoRung : BaseUCom 2) : Square 2)
          - uc_eval (idealRung demoRung : BaseUCom 2)‖ = 0
  rw [sub_self, norm_zero]

/-- **★★ THE CAPSTONE, APPLIED — non-vacuously.**  A ONE-rung ladder built from the instance
above satisfies every hypothesis of `phase_ladder_synthesis_capstone` at `eps = 1/8 > 0`, so the
capstone is not being proved about an empty or degenerate hypothesis set. -/
theorem capstone_witness (C : CliffordTToPPMProgContract)
    (hT : 3 ≤ FormalRV.Resource.countMagicT (C.compile (idealRung demoRung : BaseUCom 2))) :
    ∃ L : List (SynthObligation C 2),
      L.length = 1 ∧
      ‖(uc_eval (seqAll (L.map (fun O => O.synth))) : Square 2)
          - uc_eval (compileLadder 2 (L.map (fun O => O.rung)) : BaseUCom 2)‖
          ≤ (L.length : ℝ) * (1/8)
      ∧ (C.compile (seqAll (L.map (fun O => O.synth)))).wf = true
      ∧ FormalRV.Resource.countMagicCCZ (C.compile (seqAll (L.map (fun O => O.synth)))) = 0
      ∧ (∀ O ∈ L, 1 / (2:ℝ) ^ O.tcount ≤ O.eps) := by
  obtain ⟨O, hrung, heps, _, _, _⟩ := synthObligation_at_distance_one C hT
  refine ⟨[O], rfl, ?_⟩
  obtain ⟨h1, _, h3, h4, h5⟩ :=
    phase_ladder_synthesis_capstone (C := C) (w := 2) (by norm_num) [O] 2 (1/8)
      (by intro x hx; rw [List.mem_singleton.1 hx, hrung]; decide)
      (by intro x hx; rw [List.mem_singleton.1 hx, heps])
  exact ⟨h1, h3, h4, h5⟩

/-! ## §5.1 UNCONDITIONAL inhabitation — and the honest disclosure that comes with it.

Both witnesses above are conditional on a supplied `C` and on `hT`.  Is that hypothesis set even
satisfiable?  Yes — and showing HOW is simultaneously the sharpest honest statement about what
`CliffordTToPPMProgContract` does and does not deliver. -/

/-- A **resource-only witness compiler**: it sends every circuit, at every width, to the same
three-T program.  It satisfies every field of `CliffordTToPPMProgContract` — which is the point of
the next theorem. -/
def witnessCompiler : CliffordTToPPMProgContract where
  compile := fun {_} _ => [.useT 0, .useT 0, .useT 0]
  compile_wf := fun _ _ => by decide
  compile_tOnly := fun _ _ => by decide

theorem witnessCompiler_magicT {dim : Nat} (u : BaseUCom dim) :
    FormalRV.Resource.countMagicT (witnessCompiler.compile u) = 3 := rfl

/-- ⚠⚠ **THE STRUCTURAL CONTRACT IS SEMANTICALLY BLIND — and here is the proof.**
`witnessCompiler` maps ANY two circuits, of ANY two widths, to the SAME `PPMProg`, yet discharges
`compile_wf` and `compile_tOnly` in full.

Consequence, stated plainly: `SynthObligation`'s PPM clauses — and clause 3 of
`phase_ladder_synthesis_capstone` — assert well-formedness and T-only magic and NOTHING about the
`PPMProg` implementing the circuit.  Do not read them as "the QFT has been compiled to PPM".
That reading needs the denotational field `AQFTCliffordTBoundary`'s own docstring defers to the
Phase-D semantics bridge. -/
theorem structural_contract_is_semantically_blind
    {dim₁ dim₂ : Nat} (u₁ : BaseUCom dim₁) (u₂ : BaseUCom dim₂) :
    witnessCompiler.compile u₁ = witnessCompiler.compile u₂ := rfl

/-- **★★ INHABITATION WITH NO HYPOTHESES AT ALL.**  A `SynthObligation` exists, at `eps = 1/8 > 0`
(NOT the degenerate `eps = 0`), `tcount = 3 > 0` (NOT the free lunch), and rung distance `1 ≥ 1`
(NOT the degenerate `m = 0`).  So every theorem in §3/§4 is applied to a non-empty class of
instances.

⚠ The compiler used is `witnessCompiler`, which by
`structural_contract_is_semantically_blind` implements nothing.  This witness therefore proves
SATISFIABILITY of the repaired fields; it does not exhibit a real synthesizer. -/
theorem synthObligation_inhabited_unconditionally :
    ∃ (C : CliffordTToPPMProgContract) (O : SynthObligation C 2),
      O.eps = 1/8 ∧ O.tcount = 3 ∧ 1 ≤ O.rung.m := by
  obtain ⟨O, _, h2, h3, h4, _⟩ :=
    synthObligation_at_distance_one witnessCompiler (le_of_eq (witnessCompiler_magicT _).symm)
  exact ⟨witnessCompiler, O, h2, h3, h4⟩

/-- **★★ THE CAPSTONE HOLDS OF A REAL, NON-EMPTY INSTANCE, UNCONDITIONALLY.**  Same caveat about
`witnessCompiler` as above: this establishes that `phase_ladder_synthesis_capstone`'s hypotheses are
JOINTLY SATISFIABLE at `eps = 1/8 > 0` on a one-rung ladder — it does not claim a real
compilation. -/
theorem capstone_witness_unconditional :
    ∃ (C : CliffordTToPPMProgContract) (L : List (SynthObligation C 2)),
      L.length = 1 ∧
      ‖(uc_eval (seqAll (L.map (fun O => O.synth))) : Square 2)
          - uc_eval (compileLadder 2 (L.map (fun O => O.rung)) : BaseUCom 2)‖
          ≤ (L.length : ℝ) * (1/8)
      ∧ (C.compile (seqAll (L.map (fun O => O.synth)))).wf = true
      ∧ FormalRV.Resource.countMagicCCZ (C.compile (seqAll (L.map (fun O => O.synth)))) = 0
      ∧ (∀ O ∈ L, 1 / (2:ℝ) ^ O.tcount ≤ O.eps) := by
  obtain ⟨L, hlen, hrest⟩ :=
    capstone_witness witnessCompiler (le_of_eq (witnessCompiler_magicT _).symm)
  exact ⟨witnessCompiler, L, hlen, hrest⟩

/-! ## §6. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.SynthesisObligation.compileRot_angle_is_rungLam
#verify_clean FormalRV.Descent.SynthesisObligation.rungLam_neg
#verify_clean FormalRV.Descent.SynthesisObligation.rungLam_abs
#verify_clean FormalRV.Descent.SynthesisObligation.rungPauliAngle_eq_lam_div_four
#verify_clean FormalRV.Descent.SynthesisObligation.rungPauliAngle_eq_half_of_half
#verify_clean FormalRV.Descent.SynthesisObligation.rungPauliAngle_pos
#verify_clean FormalRV.Descent.SynthesisObligation.naive_representable_iff
#verify_clean FormalRV.Descent.SynthesisObligation.pauli_representable_iff
#verify_clean FormalRV.Descent.SynthesisObligation.factor_four_trap
#verify_clean FormalRV.Descent.SynthesisObligation.deep_rung_not_representable
#verify_clean FormalRV.Descent.SynthesisObligation.naiveDepthBound_iff
#verify_clean FormalRV.Descent.SynthesisObligation.pauliDepthBound_iff
#verify_clean FormalRV.Descent.SynthesisObligation.convention_disagreement_set
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.ppm_eq
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.ppm_wf
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.ppm_tOnly
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.tcount_le_ppm_magicT
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.tcount_ge_logb
#verify_clean FormalRV.Descent.SynthesisObligation.tcount_floor_of_logb
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.no_free_lunch
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.tcount_pos_of_eps_lt_one
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.tcount_gt_of_eps_lt
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.round1_free_lunch_excluded
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.empty_ppm_forces_trivial_accuracy
#verify_clean FormalRV.Descent.SynthesisObligation.SynthObligation.round1_absurd_instance_excluded
#verify_clean FormalRV.Descent.SynthesisObligation.uc_eval_seqAll
#verify_clean FormalRV.Descent.SynthesisObligation.uc_eval_seqAll_map
#verify_clean FormalRV.Descent.SynthesisObligation.seqAll_wellTyped
#verify_clean FormalRV.Descent.SynthesisObligation.seqAll_isCliffordT
#verify_clean FormalRV.Descent.SynthesisObligation.idealRung_eq_compileRot
#verify_clean FormalRV.Descent.SynthesisObligation.idealRung_wellTyped
#verify_clean FormalRV.Descent.SynthesisObligation.seqAll_compileRot_eq_compileLadder
#verify_clean FormalRV.Descent.SynthesisObligation.exactLadder_eq_compileLadder
#verify_clean FormalRV.Descent.SynthesisObligation.zip_map_norm_sum_le
#verify_clean FormalRV.Descent.SynthesisObligation.assembled_error_le
#verify_clean FormalRV.Descent.SynthesisObligation.phase_ladder_synthesis_capstone
#verify_clean FormalRV.Descent.SynthesisObligation.rungwise_ppm_tOnly
#verify_clean FormalRV.Descent.SynthesisObligation.demoRung_isCliffordT
#verify_clean FormalRV.Descent.SynthesisObligation.demoRung_wellTyped
#verify_clean FormalRV.Descent.SynthesisObligation.synthObligation_at_distance_one
#verify_clean FormalRV.Descent.SynthesisObligation.capstone_witness
#verify_clean FormalRV.Descent.SynthesisObligation.witnessCompiler_magicT
#verify_clean FormalRV.Descent.SynthesisObligation.structural_contract_is_semantically_blind
#verify_clean FormalRV.Descent.SynthesisObligation.synthObligation_inhabited_unconditionally
#verify_clean FormalRV.Descent.SynthesisObligation.capstone_witness_unconditional

end FormalRV.Descent.SynthesisObligation
