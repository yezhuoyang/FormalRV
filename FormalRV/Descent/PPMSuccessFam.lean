/-
  FormalRV.Descent.PPMSuccessFam
  ──────────────────────────────
  **QPE STAGE 2 AS `k+1` CONTROLLED POWERS — THE FAMILY PROGRAM, AND WHAT IT DOES AND DOES NOT
  CLOSE.**

  ## §0.0 THE ANSWER TO THE QUESTION THIS FILE WAS WRITTEN FOR, STATED FIRST

  **Is `PPMSuccess.PhaseMarginalBridge`, or its analogue here, now a THEOREM?  NO.**
  `FamPhaseMarginalBridge` (§7) is a HYPOTHESIS, exactly as `PPMSuccess.PhaseMarginalBridge` is.
  §7.2's capstone is a CONDITIONAL derivation with one named residual.  Nothing below may be read as
  saying the compiled `PPMProg` realises `QPE_var_lsb`.

  **Is it TRUE at the natural (clean-ancilla, `|0…0⟩` phase register) input?  UNKNOWN — but it is no
  longer REFUTED, which is the change this file makes.**  The old bridge's left-hand side applied the
  multiplier ONCE, UNCONTROLLED; `RealOracleInstance.realOracleGate_data_action_ignores_phase` proves
  that operator is completely independent of the phase register, so the old bridge could not hold
  against a `controlled_powers` right-hand side.  The new left-hand side is the `k+1`-fold controlled
  cascade, and `fam_stage_differs_from_uncontrolled` (§5) exhibits an input at which the two stage-2
  factors actually disagree.  Status moved from *refuted* to *unproven with a smaller residual*.
  That is a real change; it is NOT a discharge, and §7's preamble lists what is left.

  ## §0.1 What IS proved here, unconditionally

  * §1  `ctrlFold` — the `k+1` controlled powers folded over the `Gate` IR through
        `PPMCompile.ctrlAnc`, in the SAME association `BaseUCom.controlled_powers` uses
        (`QPE/QPE.lean:214`), with the ancilla counter threaded; plus its two `PPMProg` side
        conditions (`ctrlFold_opsOK`, `ctrlFold_width_le`) by structural induction, no `decide`.
  * §2  `ctrlAct` — the reference controlled-powers ACTION, and `applyNat_ctrlFold`: on the
        clean-ancilla sector the built `Gate` acts exactly as it.  Plus `ctrlAct_phase` (the phase
        register is read, never written) and `ctrlAct_above` (the ancilla sector is preserved).
  * §3  **★ THE IDENTITY `RealOracleInstance` §6.2 NAMED AND DID NOT PROVE.**  Its own words:
        "Closing it requires … relating `Descent/CtrlElim`'s shared-ancilla control (`ctrlAnc`) to
        SQIR's `control`; the nearest existing result … is at the `applyNat` level".  Three theorems:
        - `uc_eval_ctrlAnc_eq_control_on_clean_basis` — `ctrlAnc c anc g` and SQIR's `control c U`
          send every CLEAN-ANCILLA basis column to the same vector;
        - `uc_eval_controlled_powers_basis` — `uc_eval (controlled_powers F n)` realises `ctrlAct`,
          i.e. SQIR's stage 2 IS the phase-dependent cascade (no ancilla hypothesis at all);
        - `uc_eval_ctrlFold_eq_controlled_powers` — the two agree, column by column, on the sector.
        ⚠ These are equalities of VECTORS on a SECTOR, not of matrices, and they cannot be upgraded:
        on a dirty control ancilla `ctrlAnc`'s uncompute leaves it flipped.  The `hclean` hypothesis
        is not removable.  What made §3 possible is that the repo already had SQIR's general control
        theorem (`SQIRPort.uc_eval_control_eq_proj_decomp`, `QPE/ControlledGates.lean:907`) — only
        the ancilla-mediated half was missing.
  * §4  the real family (`famBody`/`famOracleGate`/`famWidth`), its side conditions at every
        parameter tuple satisfying the multiplier's preconditions, and `exactShorPPMFam_wf`.
        §4.2 INSTANTIATES §3 at the REAL family — not an abstract `F`:
        `uc_eval_famOracleGate_eq_controlled_powers` says `Gate.toUCom` of the `Gate` the PPM
        compiler consumes and `uc_eval (controlled_powers (famRefFamily …) (k+1))` agree on every
        clean-ancilla basis column, where `shorOracleStage_family_anchor` (`rfl`) proves
        `famRefFamily` is LITERALLY the family `WholeProgramExact.shorOracleStage (k+1)
        (bits + sqir_modmult_rev_anc bits) (compilerOracleFamily a ainv N bits)` feeds to
        `controlled_powers` — same `revIndex`, same `+(k+1)` shift, differing ONLY in the width at
        which it is elaborated (item (b1b)).
  * §5  the family stage's semantics and the SEPARATION from the uncontrolled one.
  * §6  the Born chain, by instantiation of `PPMSuccess` §1–§5 (which knows nothing about the oracle
        beyond `opsOK` and `width ≤ n`, and whose `PPMBorn.progDenote_born_complete` is
        hypothesis-free for every `PPMProg`).  `famAcceptWeight_eq` is the phase-marginal identity of
        the family program: the entire adaptive teleport cascade marginalises away and the operator
        that survives carries the CONTROLLED stage in its oracle slot.
  * §9  numeric validation with negative controls, including an ORDER test that discriminates against
        the reversed composition.

  ## §0.2 What is NOT proved — the residual, in one place

  `FamPhaseMarginalBridge` is assumed.  Its content is (b1b) the width transport from `famWidth`
  (which carries `ctrlAnc`'s control ancillas) down to `(k+1) + (bits + sqir_modmult_rev_anc bits)`
  together with the MSB/LSB frame; (b2) the H layer (`hLayerMat` is built from the UNNORMALISED
  `hadSum`); (b3) the input (arbitrary `ψ` versus `Shor_initial_state`); (b4)
  `WidthTransport.bitRevResidual`, which `bitRevResidual_ne_one` proves is not the identity.  Only
  (b1a) — the structural mismatch — is discharged, in §3.  ⚠ `#verify_clean` cannot see vacuity: if
  the residual is false at these parameters, §7.2 is a vacuous implication.

  ⚠ **RESOURCE.**  `ctrlAnc` allocates one fresh ancilla per Toffoli and never reuses them, so
  `famWidth` is wildly pessimistic (one wire would do).  §9 measures it: at `(k=1, bits=2, N=3)` the
  register goes from 21 to 149 wires for two powers.  NO resource number may be read off this file.
  And nothing here pays for magic: `ExactShorPPM.exactShorPPM_magic_is_not_all_T` stands unchanged.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` in any theorem.
-/
import FormalRV.Descent.PPMSuccess
import FormalRV.Descent.CtrlAncSideConditions
import FormalRV.QPE.PhaseKickback.ShiftedCascade
import FormalRV.Arithmetic.GateToUCom
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.PPMSuccessFam

open FormalRV.Framework
open FormalRV.PauliRotation
open FormalRV.BQAlgo
open FormalRV.PPM.Prog
open FormalRV.Descent
open FormalRV.Descent.PPMBorn
open FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.Dictionary (revPerm)
open FormalRV.Descent.CtrlAncSideConditions
open FormalRV.Shor.Program.GateLang (gateShift)

/-! ## §1. THE CONTROLLED-POWERS FOLD OVER THE `Gate` IR.

`ExactShorPPM` takes ONE oracle `Gate`.  QPE stage 2 is `m` DIFFERENT operators, the `i`-th
controlled on phase wire `i`.  `PPMCompile.ctrlAnc` makes quantum control TOTAL on the `Gate` IR
(one fresh ancilla per Toffoli); this section folds it over `i < m`, threading the ancilla counter,
in EXACTLY the association `BaseUCom.controlled_powers` uses
(`controlled_powers f (n+1) = seq (controlled_powers f n) (control n (f n))`, `QPE/QPE.lean:214`),
so the `i`-th power is applied AFTER all earlier ones — which matters, because the powers share the
data register and do not commute. -/

/-- **THE FOLD.**  `ctrlFold base body n` is the composition of the first `n` controlled powers:
power `i` is `body i` controlled on wire `i` via `ctrlAnc`, with the ancilla counter threaded
forward.  `.2` is the next free ancilla index, i.e. the register width the fold needs. -/
def ctrlFold (base : Nat) (body : Nat → Gate) : Nat → Gate × Nat
  | 0 => (Gate.I, base)
  | i + 1 =>
      let p := ctrlFold base body i
      let q := ctrlAnc i p.2 (body i)
      (Gate.seq p.1 q.1, q.2)

theorem ctrlFold_zero (base : Nat) (body : Nat → Gate) :
    ctrlFold base body 0 = (Gate.I, base) := rfl

theorem ctrlFold_succ (base : Nat) (body : Nat → Gate) (i : Nat) :
    ctrlFold base body (i + 1)
      = (Gate.seq (ctrlFold base body i).1 (ctrlAnc i (ctrlFold base body i).2 (body i)).1,
         (ctrlAnc i (ctrlFold base body i).2 (body i)).2) := rfl

/-- The ancilla counter never drops below the base. -/
theorem base_le_ctrlFold_snd (base : Nat) (body : Nat → Gate) :
    ∀ n, base ≤ (ctrlFold base body n).2 := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans ih (ctrlAnc_mono n (body n) _)

/-- …and it is monotone in the number of powers. -/
theorem ctrlFold_snd_mono (base : Nat) (body : Nat → Gate) :
    ∀ n, (ctrlFold base body n).2 ≤ (ctrlFold base body (n + 1)).2 := by
  intro n; exact ctrlAnc_mono n (body n) _

/-! ### §1.1 Three small facts about the wire-range predicate `CtrlAncSideConditions.wiresIn`. -/

/-- A gate all of whose wires are `< hi` has `width ≤ hi`. -/
theorem width_le_of_wiresIn (lo hi : Nat) :
    ∀ g : Gate, wiresIn lo hi g = true → FormalRV.Resource.width g ≤ hi := by
  intro g
  induction g with
  | I => intro _; simp [FormalRV.Resource.width]
  | X q => intro h; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
           simp only [FormalRV.Resource.width]; omega
  | CX a b => intro h; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
              simp only [FormalRV.Resource.width, Nat.max_le]; omega
  | CCX a b t => intro h; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
                 simp only [FormalRV.Resource.width, Nat.max_le]; omega
  | seq x y ihx ihy =>
      intro h
      simp only [wiresIn, Bool.and_eq_true] at h
      simp only [FormalRV.Resource.width, Nat.max_le]
      exact ⟨ihx h.1, ihy h.2⟩

/-- A gate all of whose wires are `≥ lo` never writes a wire `< lo`. -/
theorem avoids_of_wiresIn (lo hi c : Nat) (hc : c < lo) :
    ∀ g : Gate, wiresIn lo hi g = true → avoids c g = true := by
  intro g
  induction g with
  | I => intro _; rfl
  | X q => intro h; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
           simp only [avoids, bne_iff_ne, ne_eq]; omega
  | CX a b => intro h; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
              simp only [avoids, bne_iff_ne, ne_eq]; omega
  | CCX a b t => intro h; simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
                 simp only [avoids, bne_iff_ne, ne_eq]; omega
  | seq x y ihx ihy =>
      intro h
      simp only [wiresIn, Bool.and_eq_true] at h
      simp only [avoids, Bool.and_eq_true]
      exact ⟨ihx h.1, ihy h.2⟩

/-- **The phase register is invisible to a body that lives above it.**  A gate all of whose wires
are `≥ lo` leaves every wire `< lo` exactly as it found it. -/
theorem applyNat_below_of_wiresIn (lo hi : Nat) :
    ∀ g : Gate, wiresIn lo hi g = true → ∀ (f : Nat → Bool) (p : Nat), p < lo →
      Gate.applyNat g f p = f p := by
  intro g
  induction g with
  | I => intro _ f p _; rfl
  | X q =>
      intro h f p hp
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
      have : p ≠ q := by omega
      simp [Gate.applyNat, this]
  | CX a b =>
      intro h f p hp
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
      have : p ≠ b := by omega
      simp [Gate.applyNat, this]
  | CCX a b t =>
      intro h f p hp
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at h
      have : p ≠ t := by omega
      simp [Gate.applyNat, this]
  | seq x y ihx ihy =>
      intro h f p hp
      simp only [wiresIn, Bool.and_eq_true] at h
      show Gate.applyNat y (Gate.applyNat x f) p = f p
      rw [ihy h.2 _ p hp, ihx h.1 f p hp]

/-! ### §1.2 The fold's two `PPMProg` side conditions, parametrically. -/

/-- **★★ THE FOLD IS `opsOK`.**  Control wires `< m`, bodies in `[m, base)`, ancillas `≥ base`:
every emitted `CX`/`CCX` has distinct operands.  Structural induction; no `decide`. -/
theorem ctrlFold_opsOK (m base : Nat) (body : Nat → Gate)
    (hw : ∀ i, wiresIn m base (body i) = true) (ho : ∀ i, opsOK (body i) = true) :
    ∀ n, n ≤ m → opsOK (ctrlFold base body n).1 = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      rw [ctrlFold_succ]
      simp only [opsOK, Bool.and_eq_true]
      refine ⟨ih (by omega), ?_⟩
      exact opsOK_ctrlAnc n m base (by omega) (body n) _ (hw n) (ho n)
        (base_le_ctrlFold_snd base body n)

/-- **★★ THE FOLD FITS UNDER ITS OWN FINAL ANCILLA COUNTER.**  So the register width it needs is
explicit: `(ctrlFold base body n).2`. -/
theorem ctrlFold_width_le (m base : Nat) (body : Nat → Gate)
    (hw : ∀ i, wiresIn m base (body i) = true) :
    ∀ n, n ≤ m → FormalRV.Resource.width (ctrlFold base body n).1 ≤ (ctrlFold base body n).2 := by
  intro n
  induction n with
  | zero => intro _; simp [ctrlFold, FormalRV.Resource.width]
  | succ n ih =>
      intro hn
      rw [ctrlFold_succ]
      simp only [FormalRV.Resource.width, Nat.max_le]
      refine ⟨le_trans (ih (by omega)) (ctrlFold_snd_mono base body n), ?_⟩
      exact width_ctrlAnc_le n m base (by omega) (body n) _ (hw n)
        (base_le_ctrlFold_snd base body n)

/-! ## §2. THE REFERENCE ACTION — WHAT "CONTROLLED POWERS" MEANS ON A BASIS STATE.

`ctrlAct body n` is the honest reference model, written in the SAME recursion as
`controlled_powers`: power `i` fires iff wire `i` is set in the state the earlier powers left.
It mentions no ancilla, because `ctrlAnc` restores every one it uses. -/

/-- **THE CONTROLLED-POWERS ACTION.**  `body i` is applied iff wire `i` is set. -/
def ctrlAct (body : Nat → Gate) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0,     f => f
  | i + 1, f =>
      let f' := ctrlAct body i f
      if f' i then Gate.applyNat (body i) f' else f'

theorem ctrlAct_zero (body : Nat → Gate) (f : Nat → Bool) : ctrlAct body 0 f = f := rfl

theorem ctrlAct_succ (body : Nat → Gate) (i : Nat) (f : Nat → Bool) :
    ctrlAct body (i + 1) f
      = (if ctrlAct body i f i then Gate.applyNat (body i) (ctrlAct body i f)
         else ctrlAct body i f) := rfl

/-- **THE ANCILLA SECTOR IS PRESERVED.**  Bodies of width `≤ base` cannot touch a wire `≥ base`. -/
theorem ctrlAct_above (base : Nat) (body : Nat → Gate)
    (hb : ∀ i, FormalRV.Resource.width (body i) ≤ base) :
    ∀ (n : Nat) (f : Nat → Bool) (q : Nat), base ≤ q → ctrlAct body n f q = f q := by
  intro n
  induction n with
  | zero => intro f q _; rfl
  | succ n ih =>
      intro f q hq
      rw [ctrlAct_succ]
      by_cases hc : ctrlAct body n f n
      · rw [if_pos hc, applyNat_above (body n) _ q (le_trans (hb n) hq), ih f q hq]
      · rw [if_neg hc, ih f q hq]

/-- **★★ THE PHASE REGISTER IS NEVER WRITTEN.**  Every control bit the cascade reads is the bit of
the ORIGINAL input — the QPE-correct behaviour, and the reason `ctrlAct` is a well-defined function
of the input's phase bits alone. -/
theorem ctrlAct_phase (m base : Nat) (body : Nat → Gate)
    (hw : ∀ i, wiresIn m base (body i) = true) :
    ∀ (n : Nat) (f : Nat → Bool) (p : Nat), p < m → ctrlAct body n f p = f p := by
  intro n
  induction n with
  | zero => intro f p _; rfl
  | succ n ih =>
      intro f p hp
      rw [ctrlAct_succ]
      by_cases hc : ctrlAct body n f n
      · rw [if_pos hc, applyNat_below_of_wiresIn m base (body n) (hw n) _ p hp, ih f p hp]
      · rw [if_neg hc, ih f p hp]

/-- **★★★ THE FOLD'S ACTION IS THE CONTROLLED-POWERS ACTION.**  On the clean-ancilla sector, the
`Gate` the fold builds acts EXACTLY as the reference model — every teleportation-free control
ancilla having been restored.  Parametric in `m`, `base`, `body`, `n`; no `decide`. -/
theorem applyNat_ctrlFold (m base : Nat) (body : Nat → Gate) (hmb : m ≤ base)
    (hw : ∀ i, wiresIn m base (body i) = true) (ho : ∀ i, opsOK (body i) = true) :
    ∀ n, n ≤ m → ∀ f : Nat → Bool, (∀ q, base ≤ q → f q = false) →
      Gate.applyNat (ctrlFold base body n).1 f = ctrlAct body n f := by
  have hbw : ∀ i, FormalRV.Resource.width (body i) ≤ base :=
    fun i => width_le_of_wiresIn m base (body i) (hw i)
  intro n
  induction n with
  | zero => intro _ f _; rfl
  | succ n ih =>
      intro hn f hf
      rw [ctrlFold_succ]
      show Gate.applyNat (ctrlAnc n (ctrlFold base body n).2 (body n)).1
          (Gate.applyNat (ctrlFold base body n).1 f) = _
      rw [ih (by omega) f hf,
        applyNat_ctrlAnc n (body n) (ctrlFold base body n).2 (ctrlAct body n f)
          (by have := base_le_ctrlFold_snd base body n; omega)
          (le_trans (hbw n) (base_le_ctrlFold_snd base body n))
          (avoids_of_wiresIn m base n (by omega) (body n) (hw n)) (ho n)
          (fun i hi => by
            rw [ctrlAct_above base body hbw n f i
              (le_trans (base_le_ctrlFold_snd base body n) hi)]
            exact hf i (le_trans (base_le_ctrlFold_snd base body n) hi))]
      rfl

/-! ## §3. ★★★★ `ctrlAnc` IS SQIR's `control`, ON THE CLEAN-ANCILLA SECTOR.

`RealOracleInstance` §6.2 names this as the missing identity:

    "Closing it requires … relating `Descent/CtrlElim`'s shared-ancilla control (`ctrlAnc`) to
     SQIR's `control`; the nearest existing result, `CtrlElim.ctrlOne_applyNat`, is at the
     `applyNat` level and holds only on the ancilla-zero sector."

The repo already had SQIR's general control theorem — `SQIRPort.uc_eval_control_eq_proj_decomp`
(`QPE/ControlledGates.lean:907`), `uc_eval (control q c) = P0_q + P1_q · uc_eval c` for any
well-typed `c` with `q` fresh in it.  What was missing is the other half: that the ANCILLA-MEDIATED
control agrees with it.  That is §3.1, and it is a theorem. -/

/-- The `f_to_vec` action of the shift-lifted `Gate` translation.  `map_qubits (·+m) ∘ Gate.toUCom`
and `Gate.toUCom ∘ gateShift m` agree on every arm EXCEPT `Gate.I`, where the first gives
`BaseUCom.ID m` and the second `BaseUCom.ID 0`; both denote `1`, which is why this is stated at
`uc_eval` level rather than as an AST identity. -/
theorem uc_eval_map_qubits_shift_toUCom (m anc dim : Nat) (hm : m < dim) :
    ∀ G : Gate,
      (uc_eval (FormalRV.SQIRPort.map_qubits (fun x => m + x) (Gate.toUCom anc G)
          : BaseUCom dim) : Square dim)
        = uc_eval (Gate.toUCom dim (gateShift m G)) := by
  intro G
  induction G with
  | I =>
      show (uc_eval (BaseUCom.ID (m + 0) : BaseUCom dim) : Square dim)
        = uc_eval (BaseUCom.ID 0 : BaseUCom dim)
      rw [uc_eval_ID_eq_one (by omega), uc_eval_ID_eq_one (by omega)]
  | X q => rfl
  | CX a b => rfl
  | CCX a b t => rfl
  | seq x y ihx ihy =>
      show (uc_eval (FormalRV.SQIRPort.map_qubits (fun x => m + x) (Gate.toUCom anc y)
              : BaseUCom dim) : Square dim)
            * uc_eval (FormalRV.SQIRPort.map_qubits (fun x => m + x) (Gate.toUCom anc x)
              : BaseUCom dim)
          = uc_eval (Gate.toUCom dim (gateShift m y))
            * uc_eval (Gate.toUCom dim (gateShift m x))
      rw [ihx, ihy]

/-- Freshness of a control wire below the shift, at ANY target width.
`SQIRPort.is_fresh_map_qubits_shift` fixes the target width to `m + anc`; the family cascade lives on
a WIDER register (it carries `ctrlAnc`'s control ancillas), so the width has to be free.  Same
three-line induction. -/
theorem is_fresh_map_qubits_shift_at (m anc dim q : Nat) (c : BaseUCom anc) (hq : q < m) :
    BaseUCom.is_fresh q (FormalRV.SQIRPort.map_qubits (fun x => m + x) c : BaseUCom dim) := by
  induction c with
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | app1 _ n => show q ≠ m + n; omega
  | app2 _ a b => exact ⟨by show q ≠ m + a; omega, by show q ≠ m + b; omega⟩
  | app3 _ a b c =>
      exact ⟨by show q ≠ m + a; omega, by show q ≠ m + b; omega, by show q ≠ m + c; omega⟩

/-- Well-typedness of a shift-lifted circuit at ANY target width at least `m + anc` — the
width-monotone companion of `SQIRPort.wellTyped_map_qubits_shift`. -/
theorem wellTyped_map_qubits_shift_at (m anc dim : Nat) (c : BaseUCom anc)
    (hle : m + anc ≤ dim) (h_wt : UCom.WellTyped anc c) :
    UCom.WellTyped dim (FormalRV.SQIRPort.map_qubits (fun x => m + x) c : BaseUCom dim) := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
      cases h_wt with
      | seq h₁ h₂ => exact UCom.WellTyped.seq (ih₁ h₁) (ih₂ h₂)
  | app1 _ n =>
      cases h_wt with
      | app1 hn => exact UCom.WellTyped.app1 (show m + n < dim by omega)
  | app2 _ a b =>
      cases h_wt with
      | app2 ha hb hab =>
        exact UCom.WellTyped.app2 (show m + a < dim by omega) (show m + b < dim by omega)
          (show m + a ≠ m + b by omega)
  | app3 _ a b d =>
      cases h_wt with
      | app3 ha hb hd hab hbd had =>
        exact UCom.WellTyped.app3 (show m + a < dim by omega) (show m + b < dim by omega)
          (show m + d < dim by omega) (show m + a ≠ m + b by omega)
          (show m + b ≠ m + d by omega) (show m + a ≠ m + d by omega)

/-- **★★★★ ANCILLA-MEDIATED CONTROL IS SQIR's `control`, ON EVERY CLEAN-ANCILLA BASIS STATE.**

`ctrlAnc c anc g` (one fresh ancilla per Toffoli, `PPMCompile.lean:502`) and `control c U` (SQIR's
structural control former, `Core/UnitaryOps.lean:991`) send every basis state whose wires `≥ anc`
are `0` to the SAME vector, provided `U` realises `g`'s classical action.

This is a genuine equality of vectors, not of matrices, and it cannot be strengthened to a matrix
identity: on a DIRTY ancilla the two sides differ, because `ctrlAnc`'s uncompute leaves the ancilla
flipped.  The hypothesis `hclean` is exactly that restriction and is not removable. -/
theorem uc_eval_ctrlAnc_eq_control_on_clean_basis
    (dim c anc : Nat) (g : Gate) (U : BaseUCom dim) (f : Nat → Bool)
    (hcd : c < dim) (hc : c < anc) (hgw : FormalRV.Resource.width g ≤ anc)
    (hav : avoids c g = true) (hops : opsOK g = true)
    (hwtA : Gate.WellTyped dim (ctrlAnc c anc g).1)
    (hfresh : BaseUCom.is_fresh c U) (hUwt : UCom.WellTyped dim U)
    (hUact : ∀ f' : Nat → Bool, uc_eval U * f_to_vec dim f' = f_to_vec dim (Gate.applyNat g f'))
    (hclean : ∀ i, anc ≤ i → f i = false) :
    uc_eval (Gate.toUCom dim (ctrlAnc c anc g).1) * f_to_vec dim f
      = uc_eval (BaseUCom.control c U) * f_to_vec dim f := by
  have hcfix : Gate.applyNat g f c = f c := applyNat_avoids c g hav f
  rw [uc_eval_toUCom_acts_on_basis dim _ hwtA f,
    applyNat_ctrlAnc c g anc f hc hgw hav hops hclean,
    FormalRV.SQIRPort.uc_eval_control_eq_proj_decomp c U hcd hfresh hUwt,
    Matrix.add_mul, Matrix.mul_assoc, hUact f,
    pad_u_proj0_on_f_to_vec dim c hcd f,
    pad_u_proj1_on_f_to_vec dim c hcd (Gate.applyNat g f), hcfix]
  by_cases hfc : f c
  · rw [if_pos hfc, if_pos hfc, if_pos hfc, zero_add]
  · rw [if_neg hfc, if_neg hfc, if_neg hfc, add_zero]

/-- **★★★ ONE SQIR-CONTROLLED POWER, ON A BASIS STATE.**  `control c U` acts as `U`'s classical
action on the branch where wire `c` is set and as the identity on the branch where it is not.  This
is `SQIRPort.uc_eval_control_eq_proj_decomp` specialised to a basis column; it is the step §3.3
iterates. -/
theorem uc_eval_control_step (dim c : Nat) (g : Gate) (U : BaseUCom dim) (f : Nat → Bool)
    (hcd : c < dim) (hav : avoids c g = true)
    (hfresh : BaseUCom.is_fresh c U) (hUwt : UCom.WellTyped dim U)
    (hUact : ∀ f' : Nat → Bool, uc_eval U * f_to_vec dim f' = f_to_vec dim (Gate.applyNat g f')) :
    uc_eval (BaseUCom.control c U) * f_to_vec dim f
      = f_to_vec dim (if f c then Gate.applyNat g f else f) := by
  rw [FormalRV.SQIRPort.uc_eval_control_eq_proj_decomp c U hcd hfresh hUwt,
    Matrix.add_mul, Matrix.mul_assoc, hUact f,
    pad_u_proj0_on_f_to_vec dim c hcd f,
    pad_u_proj1_on_f_to_vec dim c hcd (Gate.applyNat g f), applyNat_avoids c g hav f]
  by_cases hfc : f c
  · rw [if_pos hfc, if_pos hfc, if_pos hfc, zero_add]
  · rw [if_neg hfc, if_neg hfc, if_neg hfc, add_zero]

/-! ### §3.3 THE WHOLE CASCADE: `controlled_powers` REALISES THE REFERENCE ACTION. -/

/-- **★★★★★ SQIR's `controlled_powers` IS THE CONTROLLED-POWERS ACTION.**

For any family `F` of circuits realising the classical actions `body i` (with control wire `i` fresh
in `F i`), `uc_eval (controlled_powers F n)` sends every basis column to the basis column of
`ctrlAct body n` — the reference model of §2, whose `i`-th power fires exactly when wire `i` is set.

No clean-ancilla hypothesis: the SQIR side allocates none.  This is the phase-DEPENDENT stage-2
semantics that `RealOracleInstance` §6 says the single uncontrolled oracle `Gate` does not have. -/
theorem uc_eval_controlled_powers_basis
    (m dim : Nat) (body : Nat → Gate) (F : Nat → BaseUCom dim)
    (hdim : 0 < dim) (hmd : m ≤ dim)
    (hav : ∀ i, i < m → avoids i (body i) = true)
    (hfresh : ∀ i, i < m → BaseUCom.is_fresh i (F i))
    (hFwt : ∀ i, i < m → UCom.WellTyped dim (F i))
    (hFact : ∀ i, i < m → ∀ f' : Nat → Bool,
      uc_eval (F i) * f_to_vec dim f' = f_to_vec dim (Gate.applyNat (body i) f')) :
    ∀ n, n ≤ m → ∀ f : Nat → Bool,
      uc_eval (BaseUCom.controlled_powers F n) * f_to_vec dim f
        = f_to_vec dim (ctrlAct body n f) := by
  intro n
  induction n with
  | zero =>
      intro _ f
      rw [BaseUCom.uc_eval_controlled_powers_zero_eq_one F hdim, Matrix.one_mul]
      rfl
  | succ n ih =>
      intro hn f
      rw [BaseUCom.uc_eval_controlled_powers_succ, Matrix.mul_assoc, ih (by omega) f,
        uc_eval_control_step dim n (body n) (F n) (ctrlAct body n f) (by omega)
          (hav n (by omega)) (hfresh n (by omega)) (hFwt n (by omega))
          (hFact n (by omega))]
      rfl

/-- **★★★★★ THE FOLD AND `controlled_powers` AGREE ON THE CLEAN-ANCILLA SECTOR.**

The `Gate` the compiler can actually consume — `ctrlFold`, built from `ctrlAnc` — and the SQIR
object QPE's stage 2 IS — `controlled_powers` — send every clean-ancilla basis column to the same
vector.  This is the identity `RealOracleInstance.StageTwoIsQPEOracleStage` was named for, at the
`Gate`-versus-`BaseUCom` boundary and restricted to the sector on which it can hold.

⚠ It is a column-by-column identity on a SECTOR, not a matrix identity, and it cannot be upgraded:
`ctrlFold`'s ancillas live in `[base, (ctrlFold …).2)` and on a dirty ancilla the two sides differ. -/
theorem uc_eval_ctrlFold_eq_controlled_powers
    (m base dim : Nat) (body : Nat → Gate) (F : Nat → BaseUCom dim)
    (hdim : 0 < dim) (hmb : m ≤ base)
    (hw : ∀ i, wiresIn m base (body i) = true) (ho : ∀ i, opsOK (body i) = true)
    (hfresh : ∀ i, i < m → BaseUCom.is_fresh i (F i))
    (hFwt : ∀ i, i < m → UCom.WellTyped dim (F i))
    (hFact : ∀ i, i < m → ∀ f' : Nat → Bool,
      uc_eval (F i) * f_to_vec dim f' = f_to_vec dim (Gate.applyNat (body i) f')) :
    ∀ n, n ≤ m → (ctrlFold base body n).2 ≤ dim → ∀ f : Nat → Bool,
      (∀ q, base ≤ q → f q = false) →
      uc_eval (Gate.toUCom dim (ctrlFold base body n).1) * f_to_vec dim f
        = uc_eval (BaseUCom.controlled_powers F n) * f_to_vec dim f := by
  intro n hn hfit f hf
  have hbd : base ≤ dim := le_trans (base_le_ctrlFold_snd base body n) hfit
  have hwt : Gate.WellTyped dim (ctrlFold base body n).1 :=
    FormalRV.Descent.GateDictionary.wellTyped_of_opsOK_width dim hdim _
      (ctrlFold_opsOK m base body hw ho n hn)
      (le_trans (ctrlFold_width_le m base body hw n hn) hfit)
  rw [uc_eval_toUCom_acts_on_basis dim _ hwt f,
    applyNat_ctrlFold m base body hmb hw ho n hn f hf,
    uc_eval_controlled_powers_basis m dim body F hdim (by omega)
      (fun i hi => avoids_of_wiresIn m base i hi (body i) (hw i)) hfresh hFwt hFact n hn f]

/-! ## §4. THE REAL SHOR FAMILY, AND THE FAMILY PROGRAM.

The body at phase wire `i` is the verified modular multiplier for `a^(2^(revIndex m i))`, positioned
above the `m = k+1` phase wires — i.e. EXACTLY the per-`i` gate of
`SuccessBound.compilerOracleFamily a ainv N bits` under `shorOracleStage`'s own `revIndex`
reindexing (`WholeProgramExact.lean:210`). -/

/-- The `i`-th controlled power's body: the multiplier for `a^(2^(revIndex m i)) mod N`, positioned
above the `m` phase wires. -/
def famBody (m bits N a ainv : Nat) (i : Nat) : Gate :=
  gateShift m (modmult_MCP_gate bits N
    ((a ^ (2 ^ FormalRV.SQIRPort.revIndex m i)) % N)
    ((ainv ^ (2 ^ FormalRV.SQIRPort.revIndex m i)) % N))

/-- **THE FAMILY ORACLE GATE.**  `k+1` controlled powers, the `i`-th controlled on phase wire `i`,
folded in `controlled_powers` order over the register `RealOracleInstance.realWidth k bits` with the
control ancillas above it. -/
def famOracleGate (k bits N a ainv : Nat) : Gate :=
  (ctrlFold (FormalRV.Descent.RealOracleInstance.realWidth k bits)
    (famBody (k + 1) bits N a ainv) (k + 1)).1

/-- The register the family program runs on: the phase register, the multiplier's own register, and
the control ancillas `ctrlAnc` consumes.

⚠ **RESOURCE WARNING** (inherited verbatim from `CtrlAncSideConditions`'s header): `ctrlAnc`
allocates one fresh ancilla per Toffoli and never reuses them, so this width is wildly pessimistic —
one wire would suffice.  No resource number may be read off it. -/
def famWidth (k bits N a ainv : Nat) : Nat :=
  (ctrlFold (FormalRV.Descent.RealOracleInstance.realWidth k bits)
    (famBody (k + 1) bits N a ainv) (k + 1)).2

theorem realWidth_le_famWidth (k bits N a ainv : Nat) :
    FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ famWidth k bits N a ainv :=
  base_le_ctrlFold_snd _ _ (k + 1)

/-- The phase register fits — the third guard `exactShorPPM` carries. -/
theorem phase_le_famWidth (k bits N a ainv : Nat) : k + 1 ≤ famWidth k bits N a ainv :=
  le_trans (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
    (realWidth_le_famWidth k bits N a ainv)

/-- Every body lies in `[k+1, realWidth k bits)` — the structural fact that makes every control wire
automatically safe (`CtrlAncSideConditions.wiresIn_gateShift` + `wiresIn_mono_hi`). -/
theorem famBody_wiresIn (k bits N a ainv i : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    wiresIn (k + 1) (FormalRV.Descent.RealOracleInstance.realWidth k bits)
      (famBody (k + 1) bits N a ainv i) = true := by
  refine wiresIn_mono_hi (k + 1)
    ((k + 1) + FormalRV.Resource.width (modmult_MCP_gate bits N
        ((a ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N)
        ((ainv ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N)))
    _ ?_ _ (wiresIn_gateShift (k + 1) _)
  have := FormalRV.Descent.OracleSideConditions.modmult_width_le bits N
    ((a ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N)
    ((ainv ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N) hbits hN_pos hN hN2
  show _ ≤ (k + 1) + modmult_total_dim bits
  omega

theorem famBody_opsOK (k bits N a ainv i : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (famBody (k + 1) bits N a ainv i) = true :=
  FormalRV.Descent.OracleSideConditions.embedded_modmult_opsOK (k + 1) bits N _ _
    hbits hN_pos hN hN2

/-- **★★ `opsOK` FOR THE WHOLE FAMILY CASCADE, PARAMETRICALLY.**  No `decide`; at `N = 15` the
cascade carries ≈3200 control ancillas, so `decide` is not an option anyway. -/
theorem famOracleGate_opsOK (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    opsOK (famOracleGate k bits N a ainv) = true :=
  ctrlFold_opsOK (k + 1) _ _ (fun i => famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2)
    (fun i => famBody_opsOK k bits N a ainv i hbits hN_pos hN hN2) (k + 1) le_rfl

/-- **★★ `width ≤ n` FOR THE WHOLE FAMILY CASCADE**, at its own register `famWidth`. -/
theorem famOracleGate_width_le (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    FormalRV.Resource.width (famOracleGate k bits N a ainv) ≤ famWidth k bits N a ainv :=
  ctrlFold_width_le (k + 1) _ _
    (fun i => famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2) (k + 1) le_rfl

/-! ### §4.1 The family program. -/

/-- **★★★ THE FAMILY PROGRAM.**  `ExactShorPPM.exactShorPPM` with its oracle slot filled by the
CONTROLLED CASCADE rather than by one uncontrolled multiplication. -/
noncomputable def exactShorPPMFam (k bits N a ainv anc : Nat) : PPMProg :=
  exactShorPPM (famWidth k bits N a ainv) k (k + 1) anc (famOracleGate k bits N a ainv)

/-- **★★★ THE FAMILY PROGRAM IS WELL FORMED.**  `exactShorPPM_wf` with both Gate-IR guards
discharged by §4, parametrically. -/
theorem exactShorPPMFam_wf (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf (exactShorPPMFam k bits N a ainv anc) = true :=
  exactShorPPM_wf (famWidth k bits N a ainv) k (k + 1) anc (phase_le_famWidth k bits N a ainv) _
    (famOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (famOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)

/-! ### §4.2 ★★★★★ THE FAMILY GATE IS QPE's OWN STAGE 2, AT THE REAL SHOR FAMILY.

§3 is generic in the reference family `F`.  Here `F` is the REAL one: the per-`i` member of
`SuccessBound.compilerOracleFamily a ainv N bits` under `shorOracleStage`'s own `revIndex`
reindexing, shift-lifted by `+(k+1)` — i.e. the family `WholeProgramExact.shorOracleStage (k+1) …`
feeds to `controlled_powers`, term for term (`WholeProgramExact.lean:210`). -/

/-- The compiler's oracle family, as a `Gate` translation — `SuccessBound.compilerOracle_toGate`
packaged for use as `Gate.toUCom` of the verified multiplier. -/
theorem compilerOracleFamily_toUCom (a ainv N bits j : Nat) :
    FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits j
      = Gate.toUCom (bits + sqir_modmult_rev_anc bits)
          (modmult_MCP_gate bits N ((a ^ (2 ^ j)) % N) ((ainv ^ (2 ^ j)) % N)) := by
  unfold FormalRV.Descent.SuccessBound.compilerOracleFamily
  rw [FormalRV.Descent.SuccessBound.compilerOracle_toGate]

/-- **THE REFERENCE STAGE-2 FAMILY**, verbatim the one `shorOracleStage (k+1) (bits + anc)
(compilerOracleFamily a ainv N bits)` uses, elaborated on the family program's own (wider) register. -/
noncomputable def famRefFamily (k bits N a ainv : Nat) :
    Nat → BaseUCom (famWidth k bits N a ainv) :=
  fun i => FormalRV.SQIRPort.map_qubits (fun x => (k + 1) + x)
    (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits
      (FormalRV.SQIRPort.revIndex (k + 1) i))

/-- **ANCHOR (`rfl`).**  `shorOracleStage` at the Shor parameters IS `controlled_powers` over exactly
the function `famRefFamily` is built from — same `revIndex`, same `+(k+1)` shift, same family.  The
ONLY difference between the two objects is the width at which they are elaborated, which is item
(b1b) of §7 and is stated as such.  So `famRefFamily` is not a look-alike. -/
theorem shorOracleStage_family_anchor (k bits N a ainv : Nat) :
    FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
        (bits + sqir_modmult_rev_anc bits)
        (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
      = BaseUCom.controlled_powers
          (fun i => FormalRV.SQIRPort.map_qubits (fun q => (k + 1) + q)
            (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits
              (FormalRV.SQIRPort.revIndex (k + 1) i))) (k + 1) := rfl

/-- …and `famRefFamily` is that function, at the family program's own width (`rfl`). -/
theorem famRefFamily_eq (k bits N a ainv i : Nat) :
    famRefFamily k bits N a ainv i
      = FormalRV.SQIRPort.map_qubits (fun q => (k + 1) + q)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits
            (FormalRV.SQIRPort.revIndex (k + 1) i)) := rfl

/-- Each reference member realises the corresponding body's classical action. -/
theorem famRefFamily_act (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (i : Nat) (f : Nat → Bool) :
    uc_eval (famRefFamily k bits N a ainv i) * f_to_vec (famWidth k bits N a ainv) f
      = f_to_vec (famWidth k bits N a ainv)
          (Gate.applyNat (famBody (k + 1) bits N a ainv i) f) := by
  have hkw : k + 1 < famWidth k bits N a ainv := by
    have := phase_le_famWidth k bits N a ainv
    have h2 := realWidth_le_famWidth k bits N a ainv
    have h3 : (k + 1) + modmult_total_dim bits
        = FormalRV.Descent.RealOracleInstance.realWidth k bits := rfl
    have h4 : 1 ≤ modmult_total_dim bits := by
      have := FormalRV.Descent.OracleSideConditions.modmult_width_le bits N
        ((a ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N)
        ((ainv ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N) hbits hN_pos hN hN2
      show 0 < modmult_total_dim bits
      show 0 < bits + sqir_modmult_rev_anc bits
      omega
    omega
  have hwt : Gate.WellTyped (famWidth k bits N a ainv) (famBody (k + 1) bits N a ainv i) :=
    FormalRV.Descent.GateDictionary.wellTyped_of_opsOK_width _ (by omega) _
      (famBody_opsOK k bits N a ainv i hbits hN_pos hN hN2)
      (le_trans (width_le_of_wiresIn (k + 1)
          (FormalRV.Descent.RealOracleInstance.realWidth k bits) _
          (famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2))
        (realWidth_le_famWidth k bits N a ainv))
  rw [famRefFamily, compilerOracleFamily_toUCom,
    uc_eval_map_qubits_shift_toUCom (k + 1) (bits + sqir_modmult_rev_anc bits) _ hkw]
  exact uc_eval_toUCom_acts_on_basis _ _ hwt f

/-- **★★★★★ THE FAMILY ORACLE GATE IS QPE's CONTROLLED-POWERS STAGE, AT THE VERIFIED MULTIPLIER
FAMILY, ON EVERY CLEAN-ANCILLA BASIS COLUMN.**

`Gate.toUCom` of the `Gate` the PPM compiler consumes, and `uc_eval` of
`BaseUCom.controlled_powers` over the family `shorOracleStage` itself uses, agree column by column on
the clean-ancilla sector.

⚠ **WHAT THIS IS NOT.**  It is not `RealOracleInstance.StageTwoIsQPEOracleStage`.  Two things are
still missing between them: (i) the register — the right-hand side here is elaborated at
`famWidth k bits N a ainv`, which is `(k+1) + (bits + sqir_modmult_rev_anc bits)` PLUS `ctrlAnc`'s
control ancillas, whereas `shorOracleStage` lives at the narrower width, so a padding transport is
needed; (ii) the frame — that `Prop` is stated with the `revPerm` conjugation
(`GateDictionary.uc_eval_toUCom_eq_revPerm_conj`) and as a MATRIX identity, which cannot hold here
because of the clean-ancilla restriction.  Both are named in §7 as part of (b1b). -/
theorem uc_eval_famOracleGate_eq_controlled_powers
    (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (f : Nat → Bool)
    (hf : ∀ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q → f q = false) :
    uc_eval (Gate.toUCom (famWidth k bits N a ainv) (famOracleGate k bits N a ainv))
        * f_to_vec (famWidth k bits N a ainv) f
      = uc_eval (BaseUCom.controlled_powers (famRefFamily k bits N a ainv) (k + 1))
        * f_to_vec (famWidth k bits N a ainv) f := by
  have hrw : FormalRV.Descent.RealOracleInstance.realWidth k bits
      ≤ famWidth k bits N a ainv := realWidth_le_famWidth k bits N a ainv
  have hpos : 0 < famWidth k bits N a ainv := by
    have := phase_le_famWidth k bits N a ainv; omega
  exact uc_eval_ctrlFold_eq_controlled_powers (k + 1)
    (FormalRV.Descent.RealOracleInstance.realWidth k bits) _ _ _ hpos
    (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
    (fun i => famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2)
    (fun i => famBody_opsOK k bits N a ainv i hbits hN_pos hN hN2)
    (fun i _ => is_fresh_map_qubits_shift_at (k + 1) _ _ i _ (by omega))
    (fun i _ => wellTyped_map_qubits_shift_at (k + 1) _ _ _ hrw
      (FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped _ _
        (by rw [FormalRV.Descent.SuccessBound.compilerOracle_toGate]
            exact modmult_MCP_gate_wellTyped bits N _ _ hbits hN_pos hN hN2)))
    (fun i _ f' => famRefFamily_act k bits N a ainv hbits hN_pos hN hN2 i f')
    (k + 1) le_rfl le_rfl f hf

/-! ## §5. THE FAMILY STAGE'S SEMANTICS — AND THE SEPARATION FROM THE UNCONTROLLED ONE.

`RealOracleInstance` §6.1 proves the single-gate stage 2 is INDEPENDENT of the phase register
(`realOracleGate_data_action_ignores_phase`) and says a controlled cascade "does the opposite by
construction".  §5 turns that into theorems about the object built in §4. -/

/-- **★★★ THE FAMILY GATE'S ACTION IS THE CONTROLLED-POWERS ACTION.**  On the clean-ancilla sector,
at every parameter tuple satisfying the multiplier's preconditions. -/
theorem applyNat_famOracleGate (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (f : Nat → Bool)
    (hf : ∀ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q → f q = false) :
    Gate.applyNat (famOracleGate k bits N a ainv) f
      = ctrlAct (famBody (k + 1) bits N a ainv) (k + 1) f :=
  applyNat_ctrlFold (k + 1) _ _ (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
    (fun i => famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2)
    (fun i => famBody_opsOK k bits N a ainv i hbits hN_pos hN hN2) (k + 1) le_rfl f hf

/-- **★★ THE PHASE REGISTER IS READ, NEVER WRITTEN.**  Every control bit the cascade consults is a
bit of the ORIGINAL input — which is what makes the `i`-th power fire on `|x⟩`'s `i`-th bit. -/
theorem famAct_phase (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (n : Nat) (f : Nat → Bool) (p : Nat)
    (hp : p < k + 1) :
    ctrlAct (famBody (k + 1) bits N a ainv) n f p = f p :=
  ctrlAct_phase (k + 1) (FormalRV.Descent.RealOracleInstance.realWidth k bits) _
    (fun i => famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2) n f p hp

/-- **★★ THE CASCADE IS THE IDENTITY ON A CLEARED PHASE REGISTER.**  Parametric in `m`: if every
control wire is `0`, no power fires.

This is the parametric form of the numerical fact the round started from: on `|0…0⟩` the stage-2
factor contributes NOTHING, so all the phase structure has to come from the `hLayer` superposition —
which is precisely how QPE works and precisely what an UNCONTROLLED oracle destroys. -/
theorem ctrlAct_of_phase_clear (m : Nat) (body : Nat → Gate) (f : Nat → Bool)
    (hz : ∀ p, p < m → f p = false) :
    ∀ n, n ≤ m → ctrlAct body n f = f := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      rw [ctrlAct_succ, ih (by omega),
        show f n = false from hz n (by omega), if_neg (by simp)]

/-- **★★★ THE TWO STAGE-2 FACTORS ARE DIFFERENT OBJECTS.**  At any input whose phase register is
cleared, the FAMILY cascade acts as the identity while the UNCONTROLLED gate acts as the multiplier.
So the two differ whenever the multiplier moves a single bit — `hnt`, the multiplier's
non-triviality, is the only hypothesis, and it is a property of the multiplier alone.

This is the sharp form of `RealOracleInstance.realOracleGate_data_action_ignores_phase`, which proved
the single-gate stage cannot depend on the phase register; this one exhibits an input at which the
family stage and the single gate actually disagree. -/
theorem fam_stage_differs_from_uncontrolled
    (k bits N a ainv : Nat) (f : Nat → Bool)
    (hz : ∀ p, p < k + 1 → f p = false)
    (hnt : Gate.applyNat
      (FormalRV.Descent.RealOracleInstance.realOracleGate k bits N a ainv) f ≠ f) :
    ctrlAct (famBody (k + 1) bits N a ainv) (k + 1) f
      ≠ Gate.applyNat (FormalRV.Descent.RealOracleInstance.realOracleGate k bits N a ainv) f := by
  rw [ctrlAct_of_phase_clear (k + 1) _ f hz (k + 1) le_rfl]
  exact fun h => hnt h.symm

/-- **THE MATRIX COLUMN FORM.**  `applyMat` is *defined* pointwise from `Gate.applyNat`
(`BasisAction.lean:232`), so §5's action theorem transports to the matrix the Born chain actually
multiplies — no reindexing lemma. -/
theorem applyMat_famOracleGate (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (x y : Fin (2 ^ famWidth k bits N a ainv))
    (hy : ∀ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q →
      (y : Nat).testBit q = false) :
    applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv) x y
      = (if ∀ p, p < famWidth k bits N a ainv →
            (x : Nat).testBit p
              = ctrlAct (famBody (k + 1) bits N a ainv) (k + 1) (fun b => (y : Nat).testBit b) p
         then (1 : ℂ) else 0) := by
  simp only [applyMat,
    applyNat_famOracleGate k bits N a ainv hbits hN_pos hN hN2
      (fun b => (y : Nat).testBit b) hy]

/-! ## §6. THE BORN CHAIN OVER THE FAMILY PROGRAM.

Nothing in `PPMBorn` or in `PPMSuccess` §1–§5 knows anything about the oracle beyond `opsOK` and
`width ≤ n`; `PPMBorn.progDenote_born_complete` is hypothesis-free for EVERY `PPMProg`.  So the whole
chain transfers to the family program by instantiation — that is the point of having built it
parametrically, and it is why this section is short. -/

/-- The family program's accepting Born weight — `PPMSuccess.ppmAcceptWeight` at the family gate and
the family register. -/
noncomputable abbrev famAcceptWeight (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
    (famOracleGate k bits N a ainv) ψ

/-- The family program's success probability. -/
noncomputable abbrev famSuccessProb (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  FormalRV.Descent.PPMSuccess.ppmSuccessProb a r N (famWidth k bits N a ainv) k anc
    (famOracleGate k bits N a ainv) ψ

/-- **★★★★ THE CASCADE MARGINALISES AWAY — AT THE FAMILY PROGRAM.**  `PPMSuccess.ppmAcceptWeight_eq`
instantiated: the accepting weight of `exactShorPPMFam` is the branch-free ancilla factor times the
Born marginal, at the FAMILY operator `applyMat _ (famOracleGate …)`.

This is the phase-marginal identity of the family program: the whole adaptive teleport cascade, every
magic-state injection and every conditional correction, is gone, and the operator that survives has
the controlled-powers stage of §5 in the oracle slot. -/
theorem famAcceptWeight_eq (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    famAcceptWeight a ainv r N bits k anc ψ
      = stateFactor
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
        * ∑ x ∈ Finset.range (2 ^ (k + 1)),
            FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) x) (k + 1) r a N
              * (Complex.normSq
                    (gphase (famOracleGate k bits N a ainv)
                      * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
                  * FormalRV.Descent.PPMSuccess.phaseMarg (k + 1) x
                      ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                          * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
                          * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ)) :=
  FormalRV.Descent.PPMSuccess.ppmAcceptWeight_eq a r N (famWidth k bits N a ainv) k anc _
    (famOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (famOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (phase_le_famWidth k bits N a ainv) ψ

/-- The denominator is POVM completeness, not a fudge factor. -/
theorem famSuccess_denominator (k bits N a ainv anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    bornTotalPPM
        (FormalRV.Descent.PPMSuccess.ppmWidth (famWidth k bits N a ainv) k
          (famOracleGate k bits N a ainv))
        (exactShorPPMFam k bits N a ainv anc)
        (FormalRV.Descent.PPMSuccess.ppmInState (famWidth k bits N a ainv) k
          (famOracleGate k bits N a ainv) ψ)
      = stateFactor
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
        * nrm2 ψ :=
  FormalRV.Descent.PPMSuccess.ppmSuccess_denominator (famWidth k bits N a ainv) k anc _ ψ

theorem famSuccessProb_nonneg (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) (hψ : nrm2 ψ = 1) :
    0 ≤ famSuccessProb a ainv r N bits k anc ψ :=
  FormalRV.Descent.PPMSuccess.ppmSuccessProb_nonneg a r N _ k anc _ ψ hψ

theorem famSuccessProb_le_one (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) (hψ : nrm2 ψ = 1) :
    famSuccessProb a ainv r N bits k anc ψ ≤ 1 :=
  FormalRV.Descent.PPMSuccess.ppmSuccessProb_le_one a r N _ k anc _ ψ hψ

/-! ## §7. THE RESIDUAL, NAMED — AND THE CAPSTONE UNDER IT.

⚠⚠ **READ THIS BEFORE CITING §7.**  The capstone below is CONDITIONAL.  Its one hypothesis
`FamPhaseMarginalBridge` has the SAME SHAPE as `PPMSuccess.PhaseMarginalBridge`, and it is **not
discharged here**.  What changed is which of that `Prop`'s four constituents survive:

* (b1) *the uncontrolled-oracle-versus-`controlled_powers` mismatch* — the conjunct that made
  `PPMSuccess.PhaseMarginalBridge` **FALSE** rather than merely unproven.  Two halves:
  - (b1a) `ctrlAnc` (the `Gate`-IR ancilla-mediated control) versus SQIR's `control`, and the fold
    versus `controlled_powers`.  **DISCHARGED, as theorems**:
    `uc_eval_ctrlAnc_eq_control_on_clean_basis`, `uc_eval_controlled_powers_basis`,
    `uc_eval_ctrlFold_eq_controlled_powers`.  This is exactly the identity
    `RealOracleInstance` §6.2 named and did not prove.
  - (b1b) the WIDTH transport from `famWidth` (which carries `ctrlAnc`'s control ancillas) down to
    `(k+1) + (bits + sqir_modmult_rev_anc bits)`, plus the MSB/LSB frame
    (`GateDictionary.uc_eval_toUCom_eq_revPerm_conj`).  **OPEN**, and it is a padding/frame
    obligation, not a structural mismatch.
* (b2) the H layer — `hLayerMat n (k+1)` is built from the UNNORMALISED `hadSum`, versus
  `uc_eval (npar_H (k+1))`.  **OPEN, unchanged.**
* (b3) the input — an arbitrary `ψ` versus `SQIRPort.Shor_initial_state`.  **OPEN, unchanged.**
* (b4) `WidthTransport.bitRevResidual`, which `bitRevResidual_ne_one` proves is not the identity.
  **OPEN, unchanged.**

So the honest statement is: the bridge went from **refuted** to **unproven-with-a-smaller-residual**.
`RealOracleInstance.realOracleGate_data_action_ignores_phase` refutes the phase-dependence the old
LHS needed; `fam_stage_differs_from_uncontrolled` shows the new LHS has it.  That is a real change of
status and it is NOT the same as a discharge.  ⚠ `#verify_clean` cannot see vacuity: if
`FamPhaseMarginalBridge` is false at these parameters, §7.2 is a vacuous implication. -/

/-- The bit-reversal reindexing of a sum over the `2^m` phase outcomes.  (`PPMSuccess`'s copy of this
is `private`; it is re-derived here from the same two ingredients rather than duplicated by
copy-paste of a proof — `Dictionary.revFin` and its involutivity.) -/
theorem sum_range_bitReverseVal (m : Nat) (H : Nat → ℝ) :
    ∑ x ∈ Finset.range (2 ^ m), H (bitReverseVal m x) = ∑ z ∈ Finset.range (2 ^ m), H z := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => H (bitReverseVal m x)) (2 ^ m),
    ← Fin.sum_univ_eq_sum_range H (2 ^ m)]
  exact Equiv.sum_comp
    (Function.Involutive.toPerm (FormalRV.Descent.Dictionary.revFin m)
      (FormalRV.Descent.Dictionary.revFin_involutive m))
    (fun z : Fin (2 ^ m) => H (z : Nat))

/-- **⚠ THE RESIDUAL — AN ASSUMPTION, NOT A LEMMA.**

`FamPhaseMarginalBridge k bits N a ainv ψ` says: at every phase outcome `x`, the FAMILY program's
own Born marginal on its phase wires (scaled by the branch-free prefactor §6 exposes) equals
`prob_partial_meas` of the verified SQIR whole-program operator.

Falsifiable, about two concrete states, mentions no `r_found`, no `κ`.  Its residual content is
(b1b) + (b2) + (b3) + (b4) of §7's preamble — (b1a) is a theorem in §3. -/
def FamPhaseMarginalBridge (k bits N a ainv : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : Prop :=
  ∀ x : Nat, x < 2 ^ (k + 1) →
    Complex.normSq
        (gphase (famOracleGate k bits N a ainv)
          * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
      * FormalRV.Descent.PPMSuccess.phaseMarg (k + 1) x
          ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
              * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
              * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ)
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1)) (bitReverseVal (k + 1) x))
          (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
            (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
              (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
              (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
              (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
                • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))))

/-! ### §7.1 The identification with the verified program. -/

/-- **★★★★ THE FAMILY PROGRAM'S SUCCESS PROBABILITY IS THE VERIFIED PROGRAM'S**, under §7's named
residual.  The ancilla factor cancels between numerator and denominator, which is why the compiled
program's magic-state dressing does not change the probability. -/
theorem famSuccessProb_eq_probSuccessOfOp (a ainv r N bits k anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) (hψ : nrm2 ψ = 1)
    (hbridge : FamPhaseMarginalBridge k bits N a ainv ψ) :
    famSuccessProb a ainv r N bits k anc ψ
      = FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
          (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
            (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
            (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
              • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))) := by
  have hSFpos : 0 < stateFactor
      (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv))))
      (ancAmpsN (exactQpeRotsN (k + 1) (gateRots (famOracleGate k bits N a ainv)))) :=
    stateFactor_pos _ _
  have hkey : ∑ x ∈ Finset.range (2 ^ (k + 1)),
        FormalRV.SQIRPort.r_found (bitReverseVal (k + 1) x) (k + 1) r a N
          * (Complex.normSq
                (gphase (famOracleGate k bits N a ainv)
                  * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
              * FormalRV.Descent.PPMSuccess.phaseMarg (k + 1) x
                  ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
                      * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
                      * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec ψ))
      = FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
          (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
            (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
            (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
            (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
              • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))) := by
    rw [FormalRV.Descent.WholeProgramExact.probSuccessOfOp,
      ← sum_range_bitReverseVal (k + 1)
        (fun z => FormalRV.SQIRPort.r_found z (k + 1) r a N
          * FormalRV.SQIRPort.prob_partial_meas
              (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1)) z)
              (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
                (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
                (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
                  (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
                  (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
                  (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
                    • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1)))))))]
    exact Finset.sum_congr rfl (fun x hx => by rw [hbridge x (Finset.mem_range.mp hx)])
  rw [famSuccessProb, FormalRV.Descent.PPMSuccess.ppmSuccessProb,
    show FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
        (famOracleGate k bits N a ainv) ψ = _ from
      famAcceptWeight_eq a ainv r N bits k anc hbits hN_pos hN hN2 ψ,
    FormalRV.Descent.PPMSuccess.ppmSuccess_denominator (famWidth k bits N a ainv) k anc _ ψ,
    hψ, mul_one, hkey, mul_div_cancel_left₀ _ (ne_of_gt hSFpos)]

/-! ### §7.2 The capstone. -/

/-- **★★★★★ THE FAMILY PROGRAM'S SUCCESS PROBABILITY IS `≥ κ/(log₂N)⁴`.**

The subject of the conclusion is `famSuccessProb` — the accepting Born weight of
`exactShorPPMFam k bits N a ainv anc` over its total Born weight, both computed from `progDenote`
and nothing else — and its oracle stage is the `k+1`-fold CONTROLLED cascade of §4, not one
uncontrolled multiplication.  Routed through
`SuccessBound.compilerOracle_success_bound_relaxed` (via
`WholeProgramExact.exactPPMShor_succeeds_relaxed`), i.e. the NON-degenerate relaxed setting that
admits odd `N`.

⚠ **CONDITIONAL.**  `hbridge` is §7's named residual, NOT a theorem.  Read §7's preamble: what §3
discharges is (b1a); (b1b), (b2), (b3), (b4) are open.  This is a conditional derivation with a named
hypothesis. -/
theorem famSuccessProb_ge_kappa (a ainv r N bits k anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) (hψ : nrm2 ψ = 1)
    (hbridge : FamPhaseMarginalBridge k bits N a ainv ψ)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    famSuccessProb a ainv r N bits k anc ψ ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [famSuccessProb_eq_probSuccessOfOp a ainv r N bits k anc hbits hN_pos hN hN2 ψ hψ hbridge]
  exact FormalRV.Descent.WholeProgramExact.exactPPMShor_succeeds_relaxed a ainv r N (k + 1) bits
    (Nat.succ_pos k) h_basic_r h_sizing h_inv

/-! ## §8. THE WITNESS — `N = 15`, ODD, WITH THE REAL CONTROLLED CASCADE. -/

/-- **★★★★ THE `N = 15` WITNESS ON THE FAMILY PROGRAM.**  `a = 2`, `ainv = 8`, `r = 4`, `bits = 5`,
`k = 7` so the phase register is `m = 8`.  The oracle stage is EIGHT controlled powers of the
verified multiplier — `famOracleGate 7 5 15 2 8` — not the single uncontrolled gate every earlier
witness used.  The number-theoretic side conditions are the repo's own `N = 15` witnesses.

The only hypotheses left are `hψ` (unit input) and `hbridge` (§7's named residual). -/
theorem famOracle_ppmSuccess_at_15 (anc : Nat)
    (ψ : Fin (2 ^ famWidth 7 5 15 2 8) → ℂ) (hψ : nrm2 ψ = 1)
    (hbridge : FamPhaseMarginalBridge 7 5 15 2 8 ψ) :
    famSuccessProb 2 8 4 15 5 7 anc ψ ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  famSuccessProb_ge_kappa 2 8 4 15 5 7 anc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ψ hψ hbridge
    FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-- **The family program is WELL FORMED at `N = 15`** — no hypotheses, no `decide` on the gate. -/
theorem exactShorPPMFam_wf_at_15 (anc : Nat) :
    PPMProg.wf (exactShorPPMFam 7 5 15 2 8 anc) = true :=
  exactShorPPMFam_wf 7 5 15 2 8 anc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The input hypothesis of §8 is SATISFIABLE**, so `hψ` is not the vacuous binder and `hbridge`
is the only questionable one. -/
theorem unit_input_exists_at_15 :
    nrm2 (Pi.single (⟨0, Nat.two_pow_pos (famWidth 7 5 15 2 8)⟩ : Fin (2 ^ famWidth 7 5 15 2 8))
      (1 : ℂ)) = 1 :=
  nrm2_single _

/-! ## §9. NUMERIC VALIDATION OF THE OBJECT — measured, with negative controls.

The standing rule: validate the OBJECT at a toy size before believing any proof about it.  Two
things are checked here.

**(A) The construction.**  A two-power fold over two NON-COMMUTING toy bodies
(`toyBody 0 = X 2`, `toyBody 1 = CX 2 3`) over the window `[2, 5)`.  This is where the ORDER and the
CONTROL are pinned, each against a negative control.

**(B) The real family's scale**, so nobody can read §4–§8 as being about a small object. -/

/-- Two non-commuting bodies in the window `[2, 5)`, for the order and control tests. -/
def toyBody : Nat → Gate := fun i => if i = 0 then Gate.X 2 else Gate.CX 2 3

-- (A1) the fold consumes NO ancilla here (both bodies are Toffoli-free), so the register is the base
#guard (ctrlFold 5 toyBody 2).2 == 5
#guard toffCount (toyBody 0) + toffCount (toyBody 1) == 0

-- (A2) CONTROL: with the phase register cleared the fold is the IDENTITY on every wire …
#guard (List.range 5).all (fun p =>
  Gate.applyNat (ctrlFold 5 toyBody 2).1 (fun _ => false) p == false)
-- … and with phase wire 0 set, power 0 fires (wire 2 flips) while power 1 does not (wire 3 stays)
#guard Gate.applyNat (ctrlFold 5 toyBody 2).1 (fun i => decide (i = 0)) 2 == true
#guard Gate.applyNat (ctrlFold 5 toyBody 2).1 (fun i => decide (i = 0)) 3 == false
-- NEGATIVE CONTROL: with only phase wire 1 set, NOTHING happens — `CX 2 3` needs wire 2, which
-- power 0 did not set.  So the cascade is genuinely conditional, not "always fires".
#guard (List.range 5).all (fun p =>
  Gate.applyNat (ctrlFold 5 toyBody 2).1 (fun i => decide (i = 1)) p == decide (p = 1))

-- (A3) ORDER: with both phase wires set, wire 3 ends UP.  That happens only if power 0 (which sets
-- wire 2) runs BEFORE power 1 (which reads it) — the `controlled_powers` association.  The reversed
-- order would leave wire 3 down, so this guard discriminates.
#guard Gate.applyNat (ctrlFold 5 toyBody 2).1 (fun i => decide (i < 2)) 3 == true
#guard Gate.applyNat (Gate.seq (Gate.CCX 1 2 3) (Gate.CX 0 2)) (fun i => decide (i < 2)) 3 == false

-- (A4) §2's REFERENCE MODEL agrees with the built `Gate` on all 32 inputs, wire by wire —
-- `applyNat_ctrlFold` at a toy instance
#guard (List.range 32).all (fun v =>
  (List.range 5).all (fun p =>
    Gate.applyNat (ctrlFold 5 toyBody 2).1 (fun i => Nat.testBit v i) p
      == ctrlAct toyBody 2 (fun i => Nat.testBit v i) p))
-- NEGATIVE CONTROL: the model is NOT the identity, so (A4) is not comparing `f` with `f`
#guard ¬ ((List.range 32).all (fun v =>
  (List.range 5).all (fun p =>
    ctrlAct toyBody 2 (fun i => Nat.testBit v i) p == Nat.testBit v p)))

-- (B) THE REAL FAMILY AT A TOY MODULUS `(k = 1, bits = 2, N = 3, a = ainv = 2)`: two controlled
-- powers of the VERIFIED multiplier.  258 gates per body, 772 in the cascade, 756 Toffoli, and the
-- register grows from 21 to 149 wires — the `ctrlAnc` ancilla price, visible rather than asserted.
#guard modmult_total_dim 2 == 19
#guard FormalRV.Descent.RealOracleInstance.realWidth 1 2 == 21
#guard FormalRV.Resource.gateCount (famBody 2 2 3 2 2 0) == 258
#guard FormalRV.Resource.gateCount (famOracleGate 1 2 3 2 2) == 772
#guard FormalRV.Resource.countToffoli (famOracleGate 1 2 3 2 2) == 756
#guard famWidth 1 2 3 2 2 == 149
-- the ancilla price is REAL: the family register is strictly wider than the uncontrolled one
#guard FormalRV.Descent.RealOracleInstance.realWidth 1 2 < famWidth 1 2 3 2 2
-- and the cascade is NOT the single uncontrolled gate (which has 258 gates, not 772)
#guard ¬ (FormalRV.Resource.gateCount (famOracleGate 1 2 3 2 2)
        == FormalRV.Resource.gateCount (FormalRV.Descent.RealOracleInstance.realOracleGate 1 2 3 2 2))

/-! ## §10. GATES. -/

#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlFold_zero
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlFold_succ
#verify_clean FormalRV.Descent.PPMSuccessFam.base_le_ctrlFold_snd
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlFold_snd_mono
#verify_clean FormalRV.Descent.PPMSuccessFam.width_le_of_wiresIn
#verify_clean FormalRV.Descent.PPMSuccessFam.avoids_of_wiresIn
#verify_clean FormalRV.Descent.PPMSuccessFam.applyNat_below_of_wiresIn
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlFold_opsOK
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlFold_width_le
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlAct_zero
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlAct_succ
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlAct_above
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlAct_phase
#verify_clean FormalRV.Descent.PPMSuccessFam.applyNat_ctrlFold
#verify_clean FormalRV.Descent.PPMSuccessFam.uc_eval_map_qubits_shift_toUCom
#verify_clean FormalRV.Descent.PPMSuccessFam.is_fresh_map_qubits_shift_at
#verify_clean FormalRV.Descent.PPMSuccessFam.wellTyped_map_qubits_shift_at
#verify_clean FormalRV.Descent.PPMSuccessFam.uc_eval_ctrlAnc_eq_control_on_clean_basis
#verify_clean FormalRV.Descent.PPMSuccessFam.uc_eval_control_step
#verify_clean FormalRV.Descent.PPMSuccessFam.uc_eval_controlled_powers_basis
#verify_clean FormalRV.Descent.PPMSuccessFam.uc_eval_ctrlFold_eq_controlled_powers
#verify_clean FormalRV.Descent.PPMSuccessFam.realWidth_le_famWidth
#verify_clean FormalRV.Descent.PPMSuccessFam.phase_le_famWidth
#verify_clean FormalRV.Descent.PPMSuccessFam.famBody_wiresIn
#verify_clean FormalRV.Descent.PPMSuccessFam.famBody_opsOK
#verify_clean FormalRV.Descent.PPMSuccessFam.famOracleGate_opsOK
#verify_clean FormalRV.Descent.PPMSuccessFam.famOracleGate_width_le
#verify_clean FormalRV.Descent.PPMSuccessFam.exactShorPPMFam_wf
#verify_clean FormalRV.Descent.PPMSuccessFam.compilerOracleFamily_toUCom
#verify_clean FormalRV.Descent.PPMSuccessFam.shorOracleStage_family_anchor
#verify_clean FormalRV.Descent.PPMSuccessFam.famRefFamily_eq
#verify_clean FormalRV.Descent.PPMSuccessFam.famRefFamily_act
#verify_clean FormalRV.Descent.PPMSuccessFam.uc_eval_famOracleGate_eq_controlled_powers
#verify_clean FormalRV.Descent.PPMSuccessFam.applyNat_famOracleGate
#verify_clean FormalRV.Descent.PPMSuccessFam.famAct_phase
#verify_clean FormalRV.Descent.PPMSuccessFam.ctrlAct_of_phase_clear
#verify_clean FormalRV.Descent.PPMSuccessFam.fam_stage_differs_from_uncontrolled
#verify_clean FormalRV.Descent.PPMSuccessFam.applyMat_famOracleGate
#verify_clean FormalRV.Descent.PPMSuccessFam.famAcceptWeight_eq
#verify_clean FormalRV.Descent.PPMSuccessFam.famSuccess_denominator
#verify_clean FormalRV.Descent.PPMSuccessFam.famSuccessProb_nonneg
#verify_clean FormalRV.Descent.PPMSuccessFam.famSuccessProb_le_one
#verify_clean FormalRV.Descent.PPMSuccessFam.sum_range_bitReverseVal
#verify_clean FormalRV.Descent.PPMSuccessFam.famSuccessProb_eq_probSuccessOfOp
#verify_clean FormalRV.Descent.PPMSuccessFam.famSuccessProb_ge_kappa
#verify_clean FormalRV.Descent.PPMSuccessFam.famOracle_ppmSuccess_at_15
#verify_clean FormalRV.Descent.PPMSuccessFam.exactShorPPMFam_wf_at_15
#verify_clean FormalRV.Descent.PPMSuccessFam.unit_input_exists_at_15

end FormalRV.Descent.PPMSuccessFam
