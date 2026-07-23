/-
  FormalRV.Shor.MeasuredAdderCarryPhys — the PHASE-PERFECT physical version of ONE measured reverse
  step of the Gidney ripple adder: the carry `EGate.mz (carry_idx i)` is replaced by the X-basis
  measure + NEGATED-input CZ fixup `measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i)`,
  keeping the surrounding CX gates.  This preserves off-diagonal coherence even when the carry value
  DIFFERS across the two branches — the physics `EGate.toCom`/`measReset` cannot supply for a
  data-dependent carry.  A Gidney-based semantic fill-in beyond QianXu/CainXu's specified construction
  (conservative; NOT paper-resource-faithful unless a later resource bridge is proved).  Does NOT
  modify `EGate.toCom`.

  ── ⚠ WIRE-CHOICE CORRECTION (supersedes an earlier version of this file) ────────────────────────
  An earlier version modelled the carry sites with the PLAIN `measANDUncompute (read i) (target i)
  (carry i)` and the precondition `carry = read ∧ target` at fire time.  That is REFUTABLE on actual
  `gidneyAdderMeasured` runs: by `Gidney.post_forward_final_cx_invariant` (proven to hold after
  `forward ; final_cx` by `post_forward_final_cx_invariant_holds`), at each reverse step's entry
  `carry_j = c_{j+1}`, `read_j = a_j⊕c_j`, and `target_j = a_j⊕b_j` (the final-CX cascade has already
  stamped `read⊕target` into target).  After the step's chain CX the measured carry holds
  `c_{i+1}⊕c_i = (a⊕c)∧(b⊕c)`, which on the CURRENT wires is `read_i ∧ ¬target_i` — NOT
  `read_i ∧ target_i` (counterexample `a=1, b=0, c=0`: fire value `0`, `read∧target = 1`).  The same
  form holds at all three step shapes (first: `c_1 = a₀∧b₀ = read₀∧¬target₀` since `c₀ = 0`; last:
  post-chain `c_{i+1}⊕c_i` likewise).  The faithful fixup phase is therefore `(-1)^{read ∧ ¬target}`,
  implemented Clifford-ly as `X target ; CZ read target ; X target` —
  `MeasuredANDNUncompute.measANDNUncompute`, whose off-diagonal perfection is
  `measANDNUncompute_outer`.  This also corrects `MeasuredAdderDef`'s header narrative: the plain
  `measANDUncompute_perfect` computed-family model does NOT literally apply to the post-final-CX
  ordering; the ANDN variant does.

  ── MEASUREMENT-SITE CLASSIFICATION for `gidneyModAddRegMeasured` (do NOT blur classes) ──────────
  `gidneyModAddRegMeasured bits N = gidneyAdderMeasured (bits+1) 0 ; mzList (read_idx…) ; CX(flag) ;
   conditionalAddP (bits+1) (adder_n_qubits…) N ; EGate.mz (adder_n_qubits…)` has FOUR measurement-site
  classes, which must NOT all be treated alike:
    (a) CARRY `EGate.mz (carry_idx i)` inside `gidneyAdderMeasured`'s reverse sweep — at fire the wire
        holds `read_idx i ∧ ¬target_idx i` (see the correction above; derivable from
        `post_forward_final_cx_invariant`).  ⇒ target of `measANDNUncompute_outer` (this file proves
        one such step).
    (b) the explicit `mzList ((List.range (bits+1)).map read_idx)` — measures the READ-WORD register.
        ⚠ Scope refinement (2026-07-02): in the CONTROLLED skeleton (`cGidneyModAddRegMeasured` =
        `ctrlMaskRead ; …`), at fire time the read word is the RESTORED MASK `ctrl ∧ srcA_i` — a plain
        per-bit AND of two LIVE wires — so this site is CLOSED by a cascade of the ORIGINAL
        `measANDUncompute` (`MeasuredANDWordPhys.measANDWordClearPhys_outer`, plugged in
        `GidneyModAddRegPhys.cGidneyModAddRegMeasuredPhysFlagOnly_outer`).  In an UNCONTROLLED context
        where the read word is a loaded CONSTANT/table word with no live AND inputs (e.g.
        `addConstMeasured`'s `loadConst`), it remains a data word needing a
        `measWordUncompute`/`phaseLookup`-style channel — OPEN there only.
    (c) CARRY `EGate.mz` inside `conditionalAddP` (which nests `gidneyAdderMeasured (bits+1) 0`) — same
        gate structure as (a), so the same `read ∧ ¬target` fire-value analysis is EXPECTED to apply
        (with `read[i] = flag ∧ N.testBit i` after the masked prepare); its entry invariant has not
        been re-derived here, so its exact fire value is NOT yet formalized.  Same technique as (a),
        pending its own invariant derivation.
    (d) the FINAL flag `EGate.mz (adder_n_qubits (bits+1))` — the wire holds the UNDERFLOW comparison
        bit `decide (H ≤ v1)` (H = 2^bits), NOT an AND.  ⇒ a single-bit DATA-dependent measurement;
        needs a separate phase-perfect single-wire treatment (or `MeasCompatible` only if the branches
        agree on it).  OPEN.
  So the carry sites (a) (and, expectedly, (c)) are ANDN-uncompute; the read-word `mzList` (b) and the
  flag (d) are DIFFERENT and are NOT solved here — folding them into any AND-style uncompute would be
  an overclaim.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Shor.MeasuredANDNUncompute
import FormalRV.Arithmetic.ModularAdder.GidneyModAddRegWellTyped
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredAdderCarryPhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasuredANDNUncompute (measANDNUncompute measANDNUncompute_outer)
open FormalRV.Shor.MeasuredStageCoherence
open Matrix

/-- The 3-CX prefix of `gidneyMeasInteriorReverse i` (everything before its final `mz (carry_idx i)`). -/
def gidneyMeasInteriorReversePrefix (i : Nat) : EGate :=
  EGate.seq (EGate.seq
    (EGate.base (Gate.CX (carry_idx i) (target_idx (i + 1))))
    (EGate.base (Gate.CX (carry_idx i) (read_idx (i + 1)))))
    (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i)))

/-- The PHYSICAL interior reverse step: the 3 CX gates as `Com.embedU`, then the phase-perfect
    NEGATED-input `measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i)` in place of
    `mz (carry_idx i)` (the carry fires with `read ∧ ¬target` — see the header correction). -/
noncomputable def gidneyMeasInteriorReversePhys (dim i : Nat) : BaseCom dim :=
  Com.useq
    (Com.useq (Com.useq
      (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx i) (target_idx (i + 1)))))
      (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx i) (read_idx (i + 1))))))
      (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx (i - 1)) (carry_idx i)))))
    (measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i))

/-- **★ ONE PHASE-PERFECT CARRY-UNCOMPUTE REVERSE STEP (correct wires) ★** — the physical interior
    reverse step preserves the off-diagonal outer product `|f₁⟩⟨f₂|`, mapping it to
    `|applyNat(gidneyMeasInteriorReverse i) ·⟩⟨·|` (the exact Boolean post-state of the measured step),
    PROVIDED each branch's post-prefix carry equals `read_idx i ∧ ¬target_idx i` (`handn₁`/`handn₂`,
    the branch-local ANDN-cleanliness — the value the carry ACTUALLY holds at fire time on
    `gidneyAdderMeasured` runs, per `post_forward_final_cx_invariant`; the earlier `read ∧ target`
    form was refutable there).  Crucially there is NO hypothesis that `f₁` and `f₂` agree on the
    carry: the measured carry may DIFFER across the two branches — that is the whole point
    (`measReset`/`MeasCompatible` would decohere).  `i ≥ 1`; `hdim` bounds the wires. -/
theorem gidneyMeasInteriorReversePhys_outer (dim i : Nat) (hi : 0 < i) (hdim : 3 * i + 5 ≤ dim)
    (f₁ f₂ : Nat → Bool)
    (handn₁ : EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₁ (carry_idx i)
        = (EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₁ (read_idx i)
          && !(EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₁ (target_idx i))))
    (handn₂ : EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₂ (carry_idx i)
        = (EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₂ (read_idx i)
          && !(EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₂ (target_idx i)))) :
    c_eval (gidneyMeasInteriorReversePhys dim i) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (gidneyMeasInteriorReverse i) f₁)
        * (f_to_vec dim (EGate.applyNat (gidneyMeasInteriorReverse i) f₂))ᴴ := by
  -- Well-typedness of the three CX gates.
  have hwt1 : Gate.WellTyped dim (Gate.CX (carry_idx i) (target_idx (i + 1))) := by
    simp only [Gate.WellTyped, carry_idx, target_idx]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hwt2 : Gate.WellTyped dim (Gate.CX (carry_idx i) (read_idx (i + 1))) := by
    simp only [Gate.WellTyped, carry_idx, read_idx]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hwt3 : Gate.WellTyped dim (Gate.CX (carry_idx (i - 1)) (carry_idx i)) := by
    simp only [Gate.WellTyped, carry_idx]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  -- The prefix action: the 3 embedU CXs preserve the outer product.
  have hpre : c_eval (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx i) (target_idx (i + 1)))))
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx i) (read_idx (i + 1))))))
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx (i - 1)) (carry_idx i)))))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₁)
        * (f_to_vec dim (EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₂))ᴴ := by
    rw [c_eval_useq, c_eval_useq,
        embedU_toUCom_outer dim (Gate.CX (carry_idx i) (target_idx (i + 1))) hwt1,
        embedU_toUCom_outer dim (Gate.CX (carry_idx i) (read_idx (i + 1))) hwt2,
        embedU_toUCom_outer dim (Gate.CX (carry_idx (i - 1)) (carry_idx i)) hwt3]
    rfl
  -- Finish: the physical step is `<prefix> ; measANDNUncompute …`.
  show c_eval (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx i) (target_idx (i + 1)))))
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx i) (read_idx (i + 1))))))
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx (i - 1)) (carry_idx i)))))
      (measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i)))
      (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
  rw [c_eval_useq, hpre,
      measANDNUncompute_outer (read_idx i) (target_idx i) (carry_idx i)
        (by simp only [read_idx]; omega) (by simp only [target_idx]; omega)
        (by simp only [carry_idx]; omega)
        (by simp only [read_idx, target_idx]; omega)
        (by simp only [read_idx, carry_idx]; omega)
        (by simp only [target_idx, carry_idx]; omega)
        (EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₁)
        (EGate.applyNat (gidneyMeasInteriorReversePrefix i) f₂) handn₁ handn₂,
      ← funupd_eq_update, ← funupd_eq_update]
  rfl

/-! ## §A. The physical First/Last reverse steps (mirrors of the interior one).

    The full measured reverse sweep folds THREE step shapes (MeasuredAdderDef §1); the interior
    shape is closed above.  Here are the FIRST (two prop CXs, fire on `carry 0`) and LAST (chain
    CX only, fire on `carry i`) physical companions: the same phase-perfect NEGATED-input
    `measANDNUncompute` replaces the step's `mz`, and the same off-diagonal outer theorems hold
    under the branch-local ANDN-cleanliness of the post-prefix carry. -/

/-- The 2-CX prefix of `gidneyMeasFirstReverse` (everything before its final `mz (carry_idx 0)`). -/
def gidneyMeasFirstReversePrefix : EGate :=
  EGate.seq (EGate.base (Gate.CX (carry_idx 0) (target_idx 1)))
            (EGate.base (Gate.CX (carry_idx 0) (read_idx 1)))

/-- The PHYSICAL first reverse step: the 2 propagation CXs as `Com.embedU`, then the phase-perfect
    NEGATED-input `measANDNUncompute dim (read_idx 0) (target_idx 0) (carry_idx 0)` in place of
    `mz (carry_idx 0)`. -/
noncomputable def gidneyMeasFirstReversePhys (dim : Nat) : BaseCom dim :=
  Com.useq
    (Com.useq (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx 0) (target_idx 1))))
      (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx 0) (read_idx 1)))))
    (measANDNUncompute dim (read_idx 0) (target_idx 0) (carry_idx 0))

/-- The PHYSICAL last reverse step: the chain CX as `Com.embedU`, then the phase-perfect
    NEGATED-input `measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i)` in place of
    `mz (carry_idx i)`. -/
noncomputable def gidneyMeasLastReversePhys (dim i : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx (i - 1)) (carry_idx i))))
    (measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i))

/-- **Phase-perfect FIRST reverse step (off-diagonal)** — mirror of
    `gidneyMeasInteriorReversePhys_outer` for the first step shape: the physical first reverse
    step maps `|f₁⟩⟨f₂|` to `|applyNat gidneyMeasFirstReverse ·⟩⟨·|`, PROVIDED each branch's
    post-prefix `carry 0` equals `read_idx 0 ∧ ¬target_idx 0`.  No cross-branch agreement on the
    carry is assumed.  `hdim` bounds the wires (max wire = `target_idx 1 = 4`). -/
theorem gidneyMeasFirstReversePhys_outer (dim : Nat) (hdim : 5 ≤ dim) (f₁ f₂ : Nat → Bool)
    (handn₁ : EGate.applyNat gidneyMeasFirstReversePrefix f₁ (carry_idx 0)
        = (EGate.applyNat gidneyMeasFirstReversePrefix f₁ (read_idx 0)
          && !(EGate.applyNat gidneyMeasFirstReversePrefix f₁ (target_idx 0))))
    (handn₂ : EGate.applyNat gidneyMeasFirstReversePrefix f₂ (carry_idx 0)
        = (EGate.applyNat gidneyMeasFirstReversePrefix f₂ (read_idx 0)
          && !(EGate.applyNat gidneyMeasFirstReversePrefix f₂ (target_idx 0)))) :
    c_eval (gidneyMeasFirstReversePhys dim) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat gidneyMeasFirstReverse f₁)
        * (f_to_vec dim (EGate.applyNat gidneyMeasFirstReverse f₂))ᴴ := by
  -- Well-typedness of the two CX gates.
  have hwt1 : Gate.WellTyped dim (Gate.CX (carry_idx 0) (target_idx 1)) := by
    simp only [Gate.WellTyped, carry_idx, target_idx]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hwt2 : Gate.WellTyped dim (Gate.CX (carry_idx 0) (read_idx 1)) := by
    simp only [Gate.WellTyped, carry_idx, read_idx]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  -- The prefix action: the 2 embedU CXs preserve the outer product.
  have hpre : c_eval (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx 0) (target_idx 1))))
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx 0) (read_idx 1)))))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat gidneyMeasFirstReversePrefix f₁)
        * (f_to_vec dim (EGate.applyNat gidneyMeasFirstReversePrefix f₂))ᴴ := by
    rw [c_eval_useq,
        embedU_toUCom_outer dim (Gate.CX (carry_idx 0) (target_idx 1)) hwt1,
        embedU_toUCom_outer dim (Gate.CX (carry_idx 0) (read_idx 1)) hwt2]
    rfl
  -- Finish: the physical step is `<prefix> ; measANDNUncompute …`.
  show c_eval (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx 0) (target_idx 1))))
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx 0) (read_idx 1)))))
      (measANDNUncompute dim (read_idx 0) (target_idx 0) (carry_idx 0)))
      (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
  rw [c_eval_useq, hpre,
      measANDNUncompute_outer (read_idx 0) (target_idx 0) (carry_idx 0)
        (by simp only [read_idx]; omega) (by simp only [target_idx]; omega)
        (by simp only [carry_idx]; omega)
        (by simp only [read_idx, target_idx]; omega)
        (by simp only [read_idx, carry_idx]; omega)
        (by simp only [target_idx, carry_idx]; omega)
        (EGate.applyNat gidneyMeasFirstReversePrefix f₁)
        (EGate.applyNat gidneyMeasFirstReversePrefix f₂) handn₁ handn₂,
      ← funupd_eq_update, ← funupd_eq_update]
  rfl

/-- **Phase-perfect LAST reverse step (off-diagonal)** — mirror of
    `gidneyMeasInteriorReversePhys_outer` for the last step shape (prefix = the single chain CX
    `CX (carry_idx (i-1)) (carry_idx i)`): maps `|f₁⟩⟨f₂|` to
    `|applyNat (gidneyMeasLastReverse i) ·⟩⟨·|` under the branch-local ANDN-cleanliness of the
    post-chain `carry i`.  `i ≥ 1`; `hdim` bounds the wires. -/
theorem gidneyMeasLastReversePhys_outer (dim i : Nat) (hi : 0 < i) (hdim : 3 * i + 3 ≤ dim)
    (f₁ f₂ : Nat → Bool)
    (handn₁ : EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₁ (carry_idx i)
        = (EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₁ (read_idx i)
          && !(EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₁ (target_idx i))))
    (handn₂ : EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₂ (carry_idx i)
        = (EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₂ (read_idx i)
          && !(EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₂ (target_idx i)))) :
    c_eval (gidneyMeasLastReversePhys dim i) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (gidneyMeasLastReverse i) f₁)
        * (f_to_vec dim (EGate.applyNat (gidneyMeasLastReverse i) f₂))ᴴ := by
  -- Well-typedness of the chain CX (distinctness needs `i ≥ 1`).
  have hwt : Gate.WellTyped dim (Gate.CX (carry_idx (i - 1)) (carry_idx i)) := by
    simp only [Gate.WellTyped, carry_idx]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  -- The prefix action: the single embedU CX preserves the outer product.
  have hpre : c_eval (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx (i - 1)) (carry_idx i))))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₁)
        * (f_to_vec dim
            (EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₂))ᴴ := by
    rw [embedU_toUCom_outer dim (Gate.CX (carry_idx (i - 1)) (carry_idx i)) hwt]
    rfl
  -- Finish: the physical step is `<chain CX> ; measANDNUncompute …`.
  show c_eval (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CX (carry_idx (i - 1)) (carry_idx i))))
      (measANDNUncompute dim (read_idx i) (target_idx i) (carry_idx i)))
      (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
  rw [c_eval_useq, hpre,
      measANDNUncompute_outer (read_idx i) (target_idx i) (carry_idx i)
        (by simp only [read_idx]; omega) (by simp only [target_idx]; omega)
        (by simp only [carry_idx]; omega)
        (by simp only [read_idx, target_idx]; omega)
        (by simp only [read_idx, carry_idx]; omega)
        (by simp only [target_idx, carry_idx]; omega)
        (EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₁)
        (EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f₂) handn₁ handn₂,
      ← funupd_eq_update, ← funupd_eq_update]
  rfl

/-! ## §B. The sweep-entry invariant `SweepReady` + per-step derivation/preservation lemmas.

    `SweepReady a b m f` is the restriction of `Gidney.post_forward_final_cx_invariant`
    (RippleCarryAdderPostStates) to bits `< m`: exactly what the reverse sweep sees at each
    step's entry (per branch).  From it each step's ANDN-cleanliness `handn` hypothesis is
    DERIVED (not assumed) — the Boolean crux is the carry recurrence
    `c_{j+1} ⊕ c_j = (a_j ⊕ c_j) ∧ ¬(a_j ⊕ b_j)` — and each step PRESERVES the invariant at the
    next (smaller) bound, so a sweep fold can thread it top-down. -/

/-- Restriction of `Gidney.post_forward_final_cx_invariant` to bits `< m`: what the sweep
    sees at each step's entry (per branch). -/
def SweepReady (a b m : Nat) (f : Nat → Bool) : Prop :=
  ∀ j, j < m →
    (f (carry_idx j) = Adder.carry false (j + 1) a.testBit b.testBit)
    ∧ (f (read_idx j) = xor (a.testBit j) (Adder.carry false j a.testBit b.testBit))
    ∧ (f (target_idx j) = xor (a.testBit j) (b.testBit j))

/-- `SweepReady` is antitone in the bound. -/
theorem SweepReady.mono (a b : Nat) {m m' : Nat} (h : m' ≤ m) (f : Nat → Bool)
    (H : SweepReady a b m f) : SweepReady a b m' f :=
  fun j hj => H j (by omega)

/-- **Boolean crux (interior/last fire value)**: the carry chain XOR
    `c_{j+1} ⊕ c_j` equals `(a_j ⊕ c_j) ∧ ¬(a_j ⊕ b_j)` — on the sweep-entry wires this is
    `read_j ∧ ¬target_j`, the ANDN fire value. -/
theorem carry_chain_fire (a b : Nat) (j : Nat) :
    xor (Adder.carry false (j + 1) a.testBit b.testBit) (Adder.carry false j a.testBit b.testBit)
      = ((xor (a.testBit j) (Adder.carry false j a.testBit b.testBit))
          && !(xor (a.testBit j) (b.testBit j))) := by
  have hsucc : Adder.carry false (j + 1) a.testBit b.testBit
      = xor (xor (a.testBit j && b.testBit j)
                 (b.testBit j && Adder.carry false j a.testBit b.testBit))
            (a.testBit j && Adder.carry false j a.testBit b.testBit) := rfl
  rw [hsucc]
  generalize a.testBit j = x
  generalize b.testBit j = y
  generalize Adder.carry false j a.testBit b.testBit = c
  cases x <;> cases y <;> cases c <;> rfl

/-- **Boolean crux (first fire value)**: `c_1 = (a₀ ⊕ c₀) ∧ ¬(a₀ ⊕ b₀)` (with `c₀ = 0`). -/
theorem carry_first_fire (a b : Nat) :
    Adder.carry false 1 a.testBit b.testBit
      = ((xor (a.testBit 0) (Adder.carry false 0 a.testBit b.testBit))
          && !(xor (a.testBit 0) (b.testBit 0))) := by
  have hsucc : Adder.carry false 1 a.testBit b.testBit
      = xor (xor (a.testBit 0 && b.testBit 0)
                 (b.testBit 0 && Adder.carry false 0 a.testBit b.testBit))
            (a.testBit 0 && Adder.carry false 0 a.testBit b.testBit) := rfl
  have h0 : Adder.carry false 0 a.testBit b.testBit = false := rfl
  rw [hsucc, h0]
  cases a.testBit 0 <;> cases b.testBit 0 <;> rfl

/-- **Interior handn from `SweepReady`**: at an interior step `j ≥ 1` whose entry state is
    `SweepReady a b (j+1)`, the post-prefix `carry j` holds exactly
    `read_idx j ∧ ¬target_idx j` — the hypothesis `gidneyMeasInteriorReversePhys_outer` needs,
    now DERIVED. -/
theorem sweepReady_interior_handn (a b j : Nat) (hj : 0 < j) (f : Nat → Bool)
    (H : SweepReady a b (j + 1) f) :
    EGate.applyNat (gidneyMeasInteriorReversePrefix j) f (carry_idx j)
      = (EGate.applyNat (gidneyMeasInteriorReversePrefix j) f (read_idx j)
        && !(EGate.applyNat (gidneyMeasInteriorReversePrefix j) f (target_idx j))) := by
  -- wire disequalities
  have h1 : carry_idx j ≠ read_idx (j + 1) := by simp only [carry_idx, read_idx]; omega
  have h2 : carry_idx j ≠ target_idx (j + 1) := by simp only [carry_idx, target_idx]; omega
  have h3 : carry_idx (j - 1) ≠ read_idx (j + 1) := by simp only [carry_idx, read_idx]; omega
  have h4 : carry_idx (j - 1) ≠ target_idx (j + 1) := by simp only [carry_idx, target_idx]; omega
  have h5 : read_idx j ≠ carry_idx j := by simp only [read_idx, carry_idx]; omega
  have h6 : read_idx j ≠ read_idx (j + 1) := by simp only [read_idx]; omega
  have h7 : read_idx j ≠ target_idx (j + 1) := by simp only [read_idx, target_idx]; omega
  have h8 : target_idx j ≠ carry_idx j := by simp only [target_idx, carry_idx]; omega
  have h9 : target_idx j ≠ read_idx (j + 1) := by simp only [target_idx, read_idx]; omega
  have h10 : target_idx j ≠ target_idx (j + 1) := by simp only [target_idx]; omega
  -- the three wire values after the 3-CX prefix
  have hval_c : EGate.applyNat (gidneyMeasInteriorReversePrefix j) f (carry_idx j)
      = xor (f (carry_idx j)) (f (carry_idx (j - 1))) := by
    simp only [gidneyMeasInteriorReversePrefix, EGate.applyNat, Gate.applyNat_CX]
    rw [update_eq, update_neq _ _ _ _ h1, update_neq _ _ _ _ h2,
        update_neq _ _ _ _ h3, update_neq _ _ _ _ h4]
  have hval_r : EGate.applyNat (gidneyMeasInteriorReversePrefix j) f (read_idx j)
      = f (read_idx j) := by
    simp only [gidneyMeasInteriorReversePrefix, EGate.applyNat, Gate.applyNat_CX]
    rw [update_neq _ _ _ _ h5, update_neq _ _ _ _ h6, update_neq _ _ _ _ h7]
  have hval_t : EGate.applyNat (gidneyMeasInteriorReversePrefix j) f (target_idx j)
      = f (target_idx j) := by
    simp only [gidneyMeasInteriorReversePrefix, EGate.applyNat, Gate.applyNat_CX]
    rw [update_neq _ _ _ _ h8, update_neq _ _ _ _ h9, update_neq _ _ _ _ h10]
  -- plug the invariant + the crux recurrence
  obtain ⟨hcj, hrj, htj⟩ := H j (by omega)
  have hcjm1 := (H (j - 1) (by omega)).1
  rw [show j - 1 + 1 = j from by omega] at hcjm1
  rw [hval_c, hval_r, hval_t, hcj, hcjm1, hrj, htj]
  exact carry_chain_fire a b j

/-- **Last handn from `SweepReady`**: same as the interior case, for the last step's single
    chain CX prefix. -/
theorem sweepReady_last_handn (a b i : Nat) (hi : 0 < i) (f : Nat → Bool)
    (H : SweepReady a b (i + 1) f) :
    EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f (carry_idx i)
      = (EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f (read_idx i)
        && !(EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f (target_idx i))) := by
  have h5 : read_idx i ≠ carry_idx i := by simp only [read_idx, carry_idx]; omega
  have h8 : target_idx i ≠ carry_idx i := by simp only [target_idx, carry_idx]; omega
  have hval_c : EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f
        (carry_idx i)
      = xor (f (carry_idx i)) (f (carry_idx (i - 1))) := by
    simp only [EGate.applyNat, Gate.applyNat_CX]
    rw [update_eq]
  have hval_r : EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f
        (read_idx i)
      = f (read_idx i) := by
    simp only [EGate.applyNat, Gate.applyNat_CX]
    rw [update_neq _ _ _ _ h5]
  have hval_t : EGate.applyNat (EGate.base (Gate.CX (carry_idx (i - 1)) (carry_idx i))) f
        (target_idx i)
      = f (target_idx i) := by
    simp only [EGate.applyNat, Gate.applyNat_CX]
    rw [update_neq _ _ _ _ h8]
  obtain ⟨hci, hri, hti⟩ := H i (by omega)
  have hcim1 := (H (i - 1) (by omega)).1
  rw [show i - 1 + 1 = i from by omega] at hcim1
  rw [hval_c, hval_r, hval_t, hci, hcim1, hri, hti]
  exact carry_chain_fire a b i

/-- **First handn from `SweepReady`**: the first step's 2-CX prefix writes only bit 1's
    read/target, so `carry 0` still holds its entry value `c_1`, which is
    `read_idx 0 ∧ ¬target_idx 0` by `carry_first_fire`. -/
theorem sweepReady_first_handn (a b : Nat) (f : Nat → Bool) (H : SweepReady a b 1 f) :
    EGate.applyNat gidneyMeasFirstReversePrefix f (carry_idx 0)
      = (EGate.applyNat gidneyMeasFirstReversePrefix f (read_idx 0)
        && !(EGate.applyNat gidneyMeasFirstReversePrefix f (target_idx 0))) := by
  have h1 : carry_idx 0 ≠ read_idx 1 := by simp only [carry_idx, read_idx]; omega
  have h2 : carry_idx 0 ≠ target_idx 1 := by simp only [carry_idx, target_idx]; omega
  have h3 : read_idx 0 ≠ read_idx 1 := by simp only [read_idx]; omega
  have h4 : read_idx 0 ≠ target_idx 1 := by simp only [read_idx, target_idx]; omega
  have h5 : target_idx 0 ≠ read_idx 1 := by simp only [target_idx, read_idx]; omega
  have h6 : target_idx 0 ≠ target_idx 1 := by simp only [target_idx]; omega
  have hval_c : EGate.applyNat gidneyMeasFirstReversePrefix f (carry_idx 0)
      = f (carry_idx 0) := by
    simp only [gidneyMeasFirstReversePrefix, EGate.applyNat, Gate.applyNat_CX]
    rw [update_neq _ _ _ _ h1, update_neq _ _ _ _ h2]
  have hval_r : EGate.applyNat gidneyMeasFirstReversePrefix f (read_idx 0)
      = f (read_idx 0) := by
    simp only [gidneyMeasFirstReversePrefix, EGate.applyNat, Gate.applyNat_CX]
    rw [update_neq _ _ _ _ h3, update_neq _ _ _ _ h4]
  have hval_t : EGate.applyNat gidneyMeasFirstReversePrefix f (target_idx 0)
      = f (target_idx 0) := by
    simp only [gidneyMeasFirstReversePrefix, EGate.applyNat, Gate.applyNat_CX]
    rw [update_neq _ _ _ _ h5, update_neq _ _ _ _ h6]
  obtain ⟨hc0, hr0, ht0⟩ := H 0 (by omega)
  rw [Nat.zero_add] at hc0
  rw [hval_c, hval_r, hval_t, hc0, hr0, ht0]
  exact carry_first_fire a b

/-- **Interior step preserves `SweepReady`** at the smaller bound: the step writes only
    `read/target (j+1)` and `carry j`, all OUTSIDE bits `< j`.  (`hj` kept for fold
    uniformity with `sweepReady_interior_handn`.) -/
theorem sweepReady_after_interior (a b j : Nat) (hj : 0 < j) (f : Nat → Bool)
    (H : SweepReady a b (j + 1) f) :
    SweepReady a b j (EGate.applyNat (gidneyMeasInteriorReverse j) f) := by
  have _ := hj
  have hpres : ∀ w : Nat, w ≠ carry_idx j → w ≠ read_idx (j + 1) → w ≠ target_idx (j + 1) →
      EGate.applyNat (gidneyMeasInteriorReverse j) f w = f w := by
    intro w hwc hwr hwt
    simp only [gidneyMeasInteriorReverse, EGate.applyNat, Gate.applyNat_CX]
    rw [funupd_eq_update, update_neq _ _ _ _ hwc, update_neq _ _ _ _ hwc,
        update_neq _ _ _ _ hwr, update_neq _ _ _ _ hwt]
  intro k hk
  obtain ⟨hc, hr, ht⟩ := H k (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hpres (carry_idx k)
        (by simp only [carry_idx]; omega)
        (by simp only [carry_idx, read_idx]; omega)
        (by simp only [carry_idx, target_idx]; omega)]
    exact hc
  · rw [hpres (read_idx k)
        (by simp only [read_idx, carry_idx]; omega)
        (by simp only [read_idx]; omega)
        (by simp only [read_idx, target_idx]; omega)]
    exact hr
  · rw [hpres (target_idx k)
        (by simp only [target_idx, carry_idx]; omega)
        (by simp only [target_idx, read_idx]; omega)
        (by simp only [target_idx]; omega)]
    exact ht

/-- **Last step preserves `SweepReady`** at the smaller bound: the step writes only `carry i`,
    OUTSIDE bits `< i`.  (`hi` kept for fold uniformity with `sweepReady_last_handn`.) -/
theorem sweepReady_after_last (a b i : Nat) (hi : 0 < i) (f : Nat → Bool)
    (H : SweepReady a b (i + 1) f) :
    SweepReady a b i (EGate.applyNat (gidneyMeasLastReverse i) f) := by
  have _ := hi
  have hpres : ∀ w : Nat, w ≠ carry_idx i →
      EGate.applyNat (gidneyMeasLastReverse i) f w = f w := by
    intro w hwc
    simp only [gidneyMeasLastReverse, EGate.applyNat, Gate.applyNat_CX]
    rw [funupd_eq_update, update_neq _ _ _ _ hwc, update_neq _ _ _ _ hwc]
  intro k hk
  obtain ⟨hc, hr, ht⟩ := H k (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hpres (carry_idx k) (by simp only [carry_idx]; omega)]
    exact hc
  · rw [hpres (read_idx k) (by simp only [read_idx, carry_idx]; omega)]
    exact hr
  · rw [hpres (target_idx k) (by simp only [target_idx, carry_idx]; omega)]
    exact ht

/-! ## §Status — the full measured reverse SWEEP is now IMPLEMENTED below (§C).

    (An earlier version of this file deferred the sweep here as a residual; that is DONE.)
    `gidneyMeasPropReversePhys`/`gidneyMeasFullReversePhys`/`gidneyAdderMeasuredPhys` (§C) mirror the
    `EGate` recursions exactly, and `gidneyAdderMeasuredPhys_outer_on_encoded` closes the whole
    carry-uncompute sweep with the ANDN-cleanliness DERIVED from
    `post_forward_final_cx_invariant_holds` (no per-step hypotheses).  What the sweep still STOPS
    BEFORE (deliberately): the read `mzList` (class (b)) and the final flag `mz` (class (d)) of
    `gidneyModAddRegMeasured` — those are NOT carry ANDs (see the header classification) and need
    separate treatment. -/

/-! ## §C. The full physical measured reverse SWEEP + THE HEADLINE (builds §Residual).

    The physical cascades `gidneyMeasPropReversePhys` / `gidneyMeasFullReversePhys` mirror the
    measured `EGate` recursions `gidneyMeasPropReverse` / `gidneyMeasFullReverse`
    (MeasuredAdderDef §2) case-for-case, with each measured step replaced by its phase-perfect
    physical companion (§A).  The fold theorems thread `SweepReady` top-down — PER BRANCH: `f₁`
    carries operands `a₁,b₁` and `f₂` carries `a₂,b₂`, fully INDEPENDENT — deriving each step's
    ANDN-cleanliness `handn` from the §B lemmas (never assuming it).  The headline
    `gidneyAdderMeasuredPhys_outer_on_encoded` then DERIVES the sweep-entry invariant from the
    actual `forward ; final_cx` prefix (`Gidney.post_forward_final_cx_invariant_holds`), so its
    public statement carries NO per-step cleanliness hypotheses, NO `f₁ = f₂`, and NO cross-branch
    agreement — only the encoded inputs and the operand bounds.  This is exactly the sweep skeleton
    §Residual called for; the read-word `mzList` (class (b)) and the final flag (class (d)) of the
    MODULAR pipeline remain OUT of scope, as classified in the header. -/

open FormalRV.Arithmetic.ModularAdder.GidneyModAddRegWellTyped (gidneyAdderMeasured_wellTypedAt)

/-- The PHYSICAL measured propagation-reverse cascade — mirror of `gidneyMeasPropReverse`
    (MeasuredAdderDef §2): identity at 0, the physical first step at 1, interior steps folded
    top-down. -/
noncomputable def gidneyMeasPropReversePhys (dim : Nat) : Nat → BaseCom dim
  | 0     => Com.embedU (Gate.toUCom dim Gate.I)
  | 1     => gidneyMeasFirstReversePhys dim
  | n + 2 => Com.useq (gidneyMeasInteriorReversePhys dim (n + 1))
                      (gidneyMeasPropReversePhys dim (n + 1))

/-- The PHYSICAL measured full reverse cascade — mirror of `gidneyMeasFullReverse`:
    the physical last step, then the propagation-reverse cascade. -/
noncomputable def gidneyMeasFullReversePhys (dim : Nat) : Nat → BaseCom dim
  | 0     => Com.embedU (Gate.toUCom dim Gate.I)
  | 1     => Com.embedU (Gate.toUCom dim Gate.I)
  | n + 2 => Com.useq (gidneyMeasLastReversePhys dim (n + 1))
                      (gidneyMeasPropReversePhys dim (n + 1))

/-- The PHYSICAL measured Gidney adder — mirror of `gidneyAdderMeasured` (MeasuredAdderDef §6):
    the unitary `forward ; final_cx` prefix as one `Com.embedU`, then the physical measured
    reverse sweep (each carry `mz` realised as the phase-perfect `measANDNUncompute`). -/
noncomputable def gidneyAdderMeasuredPhys (dim n : Nat) : BaseCom dim :=
  Com.useq
    (Com.embedU (Gate.toUCom dim (Gate.seq (gidney_adder_forward_faithful_full n)
                                           (gidney_final_cx_cascade n))))
    (gidneyMeasFullReversePhys dim n)

/-- **Physical propagation-reverse FOLD (off-diagonal)** — the physical cascade of length `m`
    maps `|f₁⟩⟨f₂|` to `|applyNat (gidneyMeasPropReverse m) ·⟩⟨·|`, with each branch's per-step
    ANDN-cleanliness DERIVED from its own `SweepReady` invariant (threaded down the fold by
    `sweepReady_after_interior`).  The two branches carry INDEPENDENT operands (`a₁,b₁` vs
    `a₂,b₂`) — no cross-branch agreement anywhere. -/
theorem gidneyMeasPropReversePhys_outer (dim a₁ b₁ a₂ b₂ : Nat) :
    ∀ (m : Nat) (f₁ f₂ : Nat → Bool), 0 < dim → 3 * m + 2 ≤ dim →
      SweepReady a₁ b₁ m f₁ → SweepReady a₂ b₂ m f₂ →
      c_eval (gidneyMeasPropReversePhys dim m) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (EGate.applyNat (gidneyMeasPropReverse m) f₁)
          * (f_to_vec dim (EGate.applyNat (gidneyMeasPropReverse m) f₂))ᴴ
  | 0, f₁, f₂, hdim0, _, _, _ =>
      embedU_toUCom_outer dim Gate.I (show Gate.WellTyped dim Gate.I from hdim0) f₁ f₂
  | 1, f₁, f₂, _, hdim, H₁, H₂ =>
      gidneyMeasFirstReversePhys_outer dim (by omega) f₁ f₂
        (sweepReady_first_handn a₁ b₁ f₁ H₁) (sweepReady_first_handn a₂ b₂ f₂ H₂)
  | m + 2, f₁, f₂, hdim0, hdim, H₁, H₂ => by
      show c_eval (Com.useq (gidneyMeasInteriorReversePhys dim (m + 1))
            (gidneyMeasPropReversePhys dim (m + 1)))
          (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (EGate.applyNat (gidneyMeasPropReverse (m + 2)) f₁)
          * (f_to_vec dim (EGate.applyNat (gidneyMeasPropReverse (m + 2)) f₂))ᴴ
      rw [c_eval_useq,
          gidneyMeasInteriorReversePhys_outer dim (m + 1) (by omega) (by omega) f₁ f₂
            (sweepReady_interior_handn a₁ b₁ (m + 1) (by omega) f₁ H₁)
            (sweepReady_interior_handn a₂ b₂ (m + 1) (by omega) f₂ H₂)]
      exact gidneyMeasPropReversePhys_outer dim a₁ b₁ a₂ b₂ (m + 1)
        (EGate.applyNat (gidneyMeasInteriorReverse (m + 1)) f₁)
        (EGate.applyNat (gidneyMeasInteriorReverse (m + 1)) f₂)
        hdim0 (by omega)
        (sweepReady_after_interior a₁ b₁ (m + 1) (by omega) f₁ H₁)
        (sweepReady_after_interior a₂ b₂ (m + 1) (by omega) f₂ H₂)

/-- **Physical full-reverse FOLD (off-diagonal)** — the physical full reverse sweep at width `n`
    maps `|f₁⟩⟨f₂|` to `|applyNat (gidneyMeasFullReverse n) ·⟩⟨·|` under the per-branch
    `SweepReady` entry invariants (last step's cleanliness derived by `sweepReady_last_handn`,
    then the propagation fold above). -/
theorem gidneyMeasFullReversePhys_outer (dim a₁ b₁ a₂ b₂ n : Nat)
    (hdim0 : 0 < dim) (hdim : 3 * n ≤ dim) (f₁ f₂ : Nat → Bool)
    (H₁ : SweepReady a₁ b₁ n f₁) (H₂ : SweepReady a₂ b₂ n f₂) :
    c_eval (gidneyMeasFullReversePhys dim n) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (gidneyMeasFullReverse n) f₁)
        * (f_to_vec dim (EGate.applyNat (gidneyMeasFullReverse n) f₂))ᴴ := by
  rcases n with _ | (_ | m)
  · exact embedU_toUCom_outer dim Gate.I (show Gate.WellTyped dim Gate.I from hdim0) f₁ f₂
  · exact embedU_toUCom_outer dim Gate.I (show Gate.WellTyped dim Gate.I from hdim0) f₁ f₂
  · show c_eval (Com.useq (gidneyMeasLastReversePhys dim (m + 1))
          (gidneyMeasPropReversePhys dim (m + 1)))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (gidneyMeasFullReverse (m + 2)) f₁)
        * (f_to_vec dim (EGate.applyNat (gidneyMeasFullReverse (m + 2)) f₂))ᴴ
    rw [c_eval_useq,
        gidneyMeasLastReversePhys_outer dim (m + 1) (by omega) (by omega) f₁ f₂
          (sweepReady_last_handn a₁ b₁ (m + 1) (by omega) f₁ H₁)
          (sweepReady_last_handn a₂ b₂ (m + 1) (by omega) f₂ H₂)]
    exact gidneyMeasPropReversePhys_outer dim a₁ b₁ a₂ b₂ (m + 1)
      (EGate.applyNat (gidneyMeasLastReverse (m + 1)) f₁)
      (EGate.applyNat (gidneyMeasLastReverse (m + 1)) f₂)
      hdim0 (by omega)
      (sweepReady_after_last a₁ b₁ (m + 1) (by omega) f₁ H₁)
      (sweepReady_after_last a₂ b₂ (m + 1) (by omega) f₂ H₂)

/-- **★ THE HEADLINE — the full physical measured Gidney adder is phase-perfect on encoded
    off-diagonals, cleanliness DERIVED ★**.  On two INDEPENDENTLY-encoded operand inputs
    `adder_input_F (n+2) a₁ b₁` / `adder_input_F (n+2) a₂ b₂` (matching
    `gidneyAdderMeasured_correct`'s indexing), the physical measured adder maps the outer product
    to `|applyNat (gidneyAdderMeasured (n+2) 0) ·⟩⟨·|` — the exact Boolean post-state of the
    measured adder on EACH branch.  NO per-step `handn` hypotheses, NO `f₁ = f₂`, NO cross-branch
    agreement: every carry-fire ANDN-cleanliness is DERIVED from the actual `forward ; final_cx`
    prefix via `Gidney.post_forward_final_cx_invariant_holds`, and threaded down the sweep by the
    §B `SweepReady` lemmas.  The measured carries may DIFFER across the two branches — the
    phase-perfect `measANDNUncompute` sites preserve the coherence `measReset` would destroy. -/
theorem gidneyAdderMeasuredPhys_outer_on_encoded (dim n a₁ b₁ a₂ b₂ : Nat)
    (hdim : adder_n_qubits (n + 2) ≤ dim)
    (ha₁ : a₁ < 2 ^ (n + 2)) (hb₁ : b₁ < 2 ^ (n + 2))
    (ha₂ : a₂ < 2 ^ (n + 2)) (hb₂ : b₂ < 2 ^ (n + 2)) :
    c_eval (gidneyAdderMeasuredPhys dim (n + 2))
        (f_to_vec dim (adder_input_F (n + 2) a₁ b₁)
          * (f_to_vec dim (adder_input_F (n + 2) a₂ b₂))ᴴ)
      = f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
            (adder_input_F (n + 2) a₁ b₁))
        * (f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
            (adder_input_F (n + 2) a₂ b₂)))ᴴ := by
  have hdim' : 3 * (n + 2) + 2 ≤ dim := hdim
  have hdim0 : 0 < dim := by omega
  -- Well-typedness of the `forward ; final_cx` prefix (base component of the measured adder's
  -- proven `EGate.WellTypedAt`).
  have hwt : Gate.WellTyped dim
      (Gate.seq (gidney_adder_forward_faithful_full (n + 2)) (gidney_final_cx_cascade (n + 2))) :=
    (gidneyAdderMeasured_wellTypedAt n 0 dim hdim).1
  -- The SweepReady bridge: `forward ; final_cx` puts each branch in sweep-entry shape —
  -- `SweepReady` IS `Gidney.post_forward_final_cx_invariant` on the prefix's applyNat state.
  have hbridge : ∀ a b : Nat, a < 2 ^ (n + 2) → b < 2 ^ (n + 2) →
      SweepReady a b (n + 2)
        (Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
            (gidney_final_cx_cascade (n + 2))) (adder_input_F (n + 2) a b)) := by
    intro a b ha hb
    have hstate : Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
          (gidney_final_cx_cascade (n + 2))) (adder_input_F (n + 2) a b)
        = gidney_final_cx_cascade_post_state (n + 2)
            (gidney_forward_faithful_full_post_state (n + 2) (adder_input_F (n + 2) a b)) := by
      rw [Gate.applyNat_seq, gidney_adder_forward_faithful_full_applyNat,
          gidney_final_cx_cascade_applyNat]
    have hinv := Gidney.post_forward_final_cx_invariant_holds (n + 2) a b (by omega) ha hb
    rw [hstate]
    intro j hj
    exact hinv j hj
  -- Split the physical adder, discharge the unitary prefix, then run the sweep fold.
  show c_eval (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
                                               (gidney_final_cx_cascade (n + 2)))))
        (gidneyMeasFullReversePhys dim (n + 2)))
      (f_to_vec dim (adder_input_F (n + 2) a₁ b₁)
        * (f_to_vec dim (adder_input_F (n + 2) a₂ b₂))ᴴ) = _
  rw [c_eval_useq,
      embedU_toUCom_outer dim (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
          (gidney_final_cx_cascade (n + 2))) hwt
        (adder_input_F (n + 2) a₁ b₁) (adder_input_F (n + 2) a₂ b₂)]
  exact gidneyMeasFullReversePhys_outer dim a₁ b₁ a₂ b₂ (n + 2) hdim0 (by omega)
    (Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
        (gidney_final_cx_cascade (n + 2))) (adder_input_F (n + 2) a₁ b₁))
    (Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
        (gidney_final_cx_cascade (n + 2))) (adder_input_F (n + 2) a₂ b₂))
    (hbridge a₁ b₁ ha₁ hb₁) (hbridge a₂ b₂ ha₂ hb₂)

/-- **★ THE BLOCK-LOCAL HEADLINE — the composition enabler ★**.  Inside the modular adder both
    `gidneyAdderMeasured` occurrences run MID-CIRCUIT, with live wires OUTSIDE the adder block
    (ctrl, srcA, flag) carrying arbitrary — and across the two branches possibly DIFFERENT —
    values, so the exact-input `adder_input_F` hypothesis of `_outer_on_encoded` fails globally;
    only BLOCK agreement holds.  This is the BLOCK-LOCAL form: each branch `f₁`/`f₂` is
    ARBITRARY outside the adder block (`k ≥ adder_n_qubits (n+2)`) and need not agree with the
    other branch anywhere; it is required only to agree with an INDEPENDENTLY-encoded input
    `adder_input_F (n+2) aᵢ bᵢ` ON the block (`hblk₁`/`hblk₂`).  The conclusion is the same
    phase-perfect off-diagonal transport as the headline.  NO per-step `handn` hypotheses, NO
    `f₁ = f₂`, NO cross-branch agreement: each branch's carry-fire ANDN-cleanliness is DERIVED —
    the encoded-input sweep-entry invariant (`Gidney.post_forward_final_cx_invariant_holds`) is
    transported to the LIVE branch state via `EGate.applyNat_congr_lt` with the prefix component
    of `gidneyAdderMeasured_boundedBy` (the `forward ; final_cx` prefix only references block
    wires, so block agreement suffices below the block bound).  This is exactly the form the
    modular-adder skeleton composes with mid-circuit. -/
theorem gidneyAdderMeasuredPhys_outer_on_block (dim n a₁ b₁ a₂ b₂ : Nat) (f₁ f₂ : Nat → Bool)
    (hdim : adder_n_qubits (n + 2) ≤ dim)
    (ha₁ : a₁ < 2 ^ (n + 2)) (hb₁ : b₁ < 2 ^ (n + 2))
    (ha₂ : a₂ < 2 ^ (n + 2)) (hb₂ : b₂ < 2 ^ (n + 2))
    (hblk₁ : ∀ k, k < adder_n_qubits (n + 2) → f₁ k = adder_input_F (n + 2) a₁ b₁ k)
    (hblk₂ : ∀ k, k < adder_n_qubits (n + 2) → f₂ k = adder_input_F (n + 2) a₂ b₂ k) :
    c_eval (gidneyAdderMeasuredPhys dim (n + 2))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0) f₁)
        * (f_to_vec dim (EGate.applyNat (gidneyAdderMeasured (n + 2) 0) f₂))ᴴ := by
  have hdim' : 3 * (n + 2) + 2 ≤ dim := hdim
  have hdim0 : 0 < dim := by omega
  -- Well-typedness of the `forward ; final_cx` prefix (as in `_outer_on_encoded`).
  have hwt : Gate.WellTyped dim
      (Gate.seq (gidney_adder_forward_faithful_full (n + 2)) (gidney_final_cx_cascade (n + 2))) :=
    (gidneyAdderMeasured_wellTypedAt n 0 dim hdim).1
  -- Boundedness of the same prefix: the first component of the measured adder's `boundedBy`
  -- (`gidneyAdderMeasured (n+2) 0` is definitionally `EGate.seq (EGate.base (fwd ; fcx)) …`).
  have hbound : EGate.boundedBy (adder_n_qubits (n + 2))
      (EGate.base (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
                            (gidney_final_cx_cascade (n + 2)))) :=
    (gidneyAdderMeasured_boundedBy n 0).1
  -- Per-branch SweepReady on the LIVE state: encoded-input invariant + block congruence.
  have hsweep : ∀ (a b : Nat) (f : Nat → Bool), a < 2 ^ (n + 2) → b < 2 ^ (n + 2) →
      (∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) a b k) →
      SweepReady a b (n + 2)
        (Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
            (gidney_final_cx_cascade (n + 2))) f) := by
    intro a b f ha hb hblk
    -- 1. the prefix only references block wires ⇒ post-prefix agreement below the block bound.
    have hagree : ∀ p, p < adder_n_qubits (n + 2) →
        Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
            (gidney_final_cx_cascade (n + 2))) f p
          = Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
              (gidney_final_cx_cascade (n + 2))) (adder_input_F (n + 2) a b) p := by
      intro p hp
      exact EGate.applyNat_congr_lt (adder_n_qubits (n + 2))
        (EGate.base (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
            (gidney_final_cx_cascade (n + 2)))) hbound
        f (adder_input_F (n + 2) a b) hblk p hp
    -- 2. the encoded-input invariant (the `_outer_on_encoded` derivation, verbatim).
    have hstate : Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
          (gidney_final_cx_cascade (n + 2))) (adder_input_F (n + 2) a b)
        = gidney_final_cx_cascade_post_state (n + 2)
            (gidney_forward_faithful_full_post_state (n + 2) (adder_input_F (n + 2) a b)) := by
      rw [Gate.applyNat_seq, gidney_adder_forward_faithful_full_applyNat,
          gidney_final_cx_cascade_applyNat]
    have hinv : SweepReady a b (n + 2)
        (Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
            (gidney_final_cx_cascade (n + 2))) (adder_input_F (n + 2) a b)) := by
      have hinv0 := Gidney.post_forward_final_cx_invariant_holds (n + 2) a b (by omega) ha hb
      rw [hstate]
      intro j hj
      exact hinv0 j hj
    -- 3. transport: all three wires of bit `j < n+2` lie inside the block.
    intro j hj
    obtain ⟨hc, hr, ht⟩ := hinv j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [hagree (carry_idx j) (by simp only [carry_idx, adder_n_qubits]; omega)]
      exact hc
    · rw [hagree (read_idx j) (by simp only [read_idx, adder_n_qubits]; omega)]
      exact hr
    · rw [hagree (target_idx j) (by simp only [target_idx, adder_n_qubits]; omega)]
      exact ht
  -- Split the physical adder, discharge the unitary prefix, then run the sweep fold.
  show c_eval (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
                                               (gidney_final_cx_cascade (n + 2)))))
        (gidneyMeasFullReversePhys dim (n + 2)))
      (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
  rw [c_eval_useq,
      embedU_toUCom_outer dim (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
          (gidney_final_cx_cascade (n + 2))) hwt f₁ f₂]
  exact gidneyMeasFullReversePhys_outer dim a₁ b₁ a₂ b₂ (n + 2) hdim0 (by omega)
    (Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
        (gidney_final_cx_cascade (n + 2))) f₁)
    (Gate.applyNat (Gate.seq (gidney_adder_forward_faithful_full (n + 2))
        (gidney_final_cx_cascade (n + 2))) f₂)
    (hsweep a₁ b₁ f₁ ha₁ hb₁ hblk₁) (hsweep a₂ b₂ f₂ ha₂ hb₂ hblk₂)

end FormalRV.Shor.MeasuredAdderCarryPhys

#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.gidneyMeasInteriorReversePhys_outer
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.gidneyMeasFirstReversePhys_outer
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.gidneyMeasLastReversePhys_outer
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.carry_chain_fire
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.carry_first_fire
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.sweepReady_interior_handn
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.sweepReady_last_handn
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.sweepReady_first_handn
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.sweepReady_after_interior
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.sweepReady_after_last
-- ✅ ★ the full physical measured reverse SWEEP folds (per-branch SweepReady threaded top-down,
--    each step's ANDN-cleanliness DERIVED) + THE HEADLINE (whole physical measured adder on
--    independently-encoded off-diagonals, NO cleanliness hypotheses in the public statement):
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.gidneyMeasPropReversePhys_outer
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.gidneyMeasFullReversePhys_outer
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys_outer_on_encoded
-- ✅ ★ the BLOCK-LOCAL form (composition enabler): branches arbitrary outside the adder block
--    (live ctrl/srcA/flag wires allowed, no cross-branch agreement), block agreement with
--    independent encoded inputs only; cleanliness DERIVED via boundedBy congruence:
#verify_clean FormalRV.Shor.MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys_outer_on_block
