/-
  FormalRV.Shor.ControlledSwap — a REUSABLE controlled (Fredkin / CSWAP) swap cascade.
  ════════════════════════════════════════════════════════════════════════════════════════════

  Generic infrastructure (no Gidney-specific layout): a Fredkin pair `cSwapPair ctrl a b` and its
  register cascade `cSwapCascade ctrl u v n`, with control-ON (swaps `u i ↔ v i`) and control-OFF
  (LITERAL identity on the whole state) laws, plus exact Toffoli counts.  Extracted here so routed
  QPE stages / any controlled swap can reuse it with minimal imports.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.GateToUCom
import FormalRV.Verifier

namespace FormalRV.Shor.ControlledSwap

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo

/-! ## §1. The Fredkin (controlled-swap) pair and its true/false semantics. -/

/-- **Fredkin / CSWAP pair**: `CX(a,b) ; CCX(ctrl,b,a) ; CX(a,b)`.  Swaps wires `a` and `b` when
    `ctrl` is set, and is the identity when `ctrl` is clear (`ctrl` disjoint from `a`,`b`). -/
def cSwapPair (ctrl a b : Nat) : Gate :=
  Gate.seq (Gate.seq (Gate.CX a b) (Gate.CCX ctrl b a)) (Gate.CX a b)

/-- **Fredkin, control OFF** — with `f ctrl = false` (and `a ≠ b`, `ctrl ≠ a,b`) the pair is the
    identity on the WHOLE state (the CCX is a no-op, and the two `CX(a,b)` cancel). -/
theorem cSwapPair_false (ctrl a b : Nat) (hab : a ≠ b) (hca : ctrl ≠ a) (hcb : ctrl ≠ b)
    (f : Nat → Bool) (hc : f ctrl = false) :
    Gate.applyNat (cSwapPair ctrl a b) f = f := by
  funext p
  have hcb' : ctrl ≠ b := hcb
  simp only [cSwapPair, Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp_all

/-- **Fredkin, control ON** — with `f ctrl = true` (and `a ≠ b`, `ctrl ≠ a,b`) the pair SWAPS `a` and
    `b` and fixes every other wire. -/
theorem cSwapPair_true (ctrl a b : Nat) (hab : a ≠ b) (hca : ctrl ≠ a) (hcb : ctrl ≠ b)
    (f : Nat → Bool) (hc : f ctrl = true) :
    Gate.applyNat (cSwapPair ctrl a b) f a = f b
    ∧ Gate.applyNat (cSwapPair ctrl a b) f b = f a
    ∧ (∀ p, p ≠ a → p ≠ b → Gate.applyNat (cSwapPair ctrl a b) f p = f p) := by
  have hba : b ≠ a := Ne.symm hab
  have hac : a ≠ ctrl := Ne.symm hca
  have hbc : b ≠ ctrl := Ne.symm hcb
  refine ⟨?_, ?_, ?_⟩
  · simp only [cSwapPair, Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
    cases hfa : f a <;> cases hfb : f b <;> simp_all
  · simp only [cSwapPair, Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
    cases hfa : f a <;> cases hfb : f b <;> simp_all
  · intro p hpa hpb
    simp only [cSwapPair, Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
    simp_all

/-! ## §2. The controlled swap CASCADE and its true / false laws. -/

/-- Controlled (Fredkin) swap cascade: `cSwapPair ctrl (u i) (v i)` for `i < n`. -/
def cSwapCascade (ctrl : Nat) (u v : Nat → Nat) : Nat → Gate
  | 0     => Gate.I
  | n + 1 => Gate.seq (cSwapCascade ctrl u v n) (cSwapPair ctrl (u n) (v n))

/-- **Cascade, control OFF** — identity on the whole state (disjointness only for `i < n`). -/
theorem cSwapCascade_false (ctrl : Nat) (u v : Nat → Nat) (g : Nat → Bool) (hc : g ctrl = false) :
    ∀ n, (∀ i, i < n → ctrl ≠ u i) → (∀ i, i < n → ctrl ≠ v i) → (∀ i, i < n → u i ≠ v i) →
      Gate.applyNat (cSwapCascade ctrl u v n) g = g := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro hu hv huv
      show Gate.applyNat (Gate.seq (cSwapCascade ctrl u v n) (cSwapPair ctrl (u n) (v n))) g = g
      rw [Gate.applyNat_seq,
          ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega)) (fun i hi => huv i (by omega))]
      exact cSwapPair_false ctrl (u n) (v n) (huv n (by omega)) (hu n (by omega)) (hv n (by omega)) g hc

/-- **Cascade, control ON** — swaps `u i ↔ v i` for every `i < n`, framing all other wires
    (disjointness/injectivity only required for indices `< n`). -/
theorem cSwapCascade_true (ctrl : Nat) (u v : Nat → Nat) (g : Nat → Bool) (hc : g ctrl = true) :
    ∀ n, (∀ i, i < n → ctrl ≠ u i) → (∀ i, i < n → ctrl ≠ v i)
       → (∀ i k, i < n → k < n → u i = u k → i = k) → (∀ i k, i < n → k < n → v i = v k → i = k)
       → (∀ i k, i < n → k < n → u i ≠ v k)
       → (∀ i, i < n → Gate.applyNat (cSwapCascade ctrl u v n) g (u i) = g (v i))
       ∧ (∀ i, i < n → Gate.applyNat (cSwapCascade ctrl u v n) g (v i) = g (u i))
       ∧ (∀ p, (∀ i, i < n → p ≠ u i ∧ p ≠ v i) →
            Gate.applyNat (cSwapCascade ctrl u v n) g p = g p) := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _ _
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i),
             fun i hi => absurd hi (Nat.not_lt_zero i), fun p _ => rfl⟩
  | succ n ih =>
      intro hu hv hu_inj hv_inj huv
      obtain ⟨ih_u, ih_v, ih_fr⟩ := ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))
        (fun i k hi hk => hu_inj i k (by omega) (by omega))
        (fun i k hi hk => hv_inj i k (by omega) (by omega))
        (fun i k hi hk => huv i k (by omega) (by omega))
      have hstep : ∀ q, Gate.applyNat (cSwapCascade ctrl u v (n + 1)) g q
          = Gate.applyNat (cSwapPair ctrl (u n) (v n))
              (Gate.applyNat (cSwapCascade ctrl u v n) g) q := by
        intro q
        show Gate.applyNat (Gate.seq (cSwapCascade ctrl u v n) (cSwapPair ctrl (u n) (v n))) g q = _
        rw [Gate.applyNat_seq]
      set gn := Gate.applyNat (cSwapCascade ctrl u v n) g with hgn
      have hgn_ctrl : gn ctrl = true := by
        rw [ih_fr ctrl (fun i hi => ⟨hu i (by omega), hv i (by omega)⟩), hc]
      obtain ⟨hp_u, hp_v, hp_fr⟩ :=
        cSwapPair_true ctrl (u n) (v n) (huv n n (by omega) (by omega)) (hu n (by omega))
          (hv n (by omega)) gn hgn_ctrl
      have hun_ne : ∀ k, k < n → u k ≠ u n ∧ u k ≠ v n := fun k hk =>
        ⟨fun h => absurd (hu_inj k n (by omega) (by omega) h) (by omega), huv k n (by omega) (by omega)⟩
      have hvn_ne : ∀ k, k < n → v k ≠ u n ∧ v k ≠ v n := fun k hk =>
        ⟨fun h => (huv n k (by omega) (by omega) h.symm),
         fun h => absurd (hv_inj k n (by omega) (by omega) h) (by omega)⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [hstep]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · rw [hp_fr (u i) (hun_ne i hlt).1 (hun_ne i hlt).2]; exact ih_u i hlt
        · rw [heq, hp_u]
          exact ih_fr (v n) (fun k hk =>
            ⟨(huv k n (by omega) (by omega)).symm,
             fun h => absurd (hv_inj n k (by omega) (by omega) h) (by omega)⟩)
      · intro i hi
        rw [hstep]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · rw [hp_fr (v i) (hvn_ne i hlt).1 (hvn_ne i hlt).2]; exact ih_v i hlt
        · rw [heq, hp_v]
          exact ih_fr (u n) (fun k hk =>
            ⟨fun h => absurd (hu_inj n k (by omega) (by omega) h) (by omega),
             (huv n k (by omega) (by omega))⟩)
      · intro p hp
        rw [hstep, hp_fr p (hp n (by omega)).1 (hp n (by omega)).2]
        exact ih_fr p (fun i hi => hp i (by omega))

/-! ## §3. Toffoli / T counts (a Fredkin pair = one Toffoli). -/

theorem tcount_cSwapPair (ctrl a b : Nat) : Gate.tcount (cSwapPair ctrl a b) = 7 := by
  simp [cSwapPair, Gate.tcount]

theorem tcount_cSwapCascade (ctrl : Nat) (u v : Nat → Nat) :
    ∀ n, Gate.tcount (cSwapCascade ctrl u v n) = 7 * n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show Gate.tcount (Gate.seq (cSwapCascade ctrl u v n) (cSwapPair ctrl (u n) (v n))) = 7 * (n + 1)
      show Gate.tcount (cSwapCascade ctrl u v n) + Gate.tcount (cSwapPair ctrl (u n) (v n)) = 7 * (n + 1)
      rw [ih, tcount_cSwapPair]; ring

/-! ## §4. Well-typedness (a Fredkin pair is `CX;CCX;CX` — all three wires in range, pairwise distinct). -/

theorem cSwapPair_wellTyped (ctrl a b dim : Nat) (hctrl : ctrl < dim) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) :
    Gate.WellTyped dim (cSwapPair ctrl a b) :=
  ⟨⟨⟨ha, hb, hab⟩, ⟨hctrl, hb, ha, hcb, hca, Ne.symm hab⟩⟩, ⟨ha, hb, hab⟩⟩

theorem cSwapCascade_wellTyped (ctrl : Nat) (u v : Nat → Nat) (dim : Nat) (hctrl : ctrl < dim) :
    ∀ n, (∀ i, i < n → u i < dim ∧ v i < dim ∧ u i ≠ v i ∧ ctrl ≠ u i ∧ ctrl ≠ v i) →
      Gate.WellTyped dim (cSwapCascade ctrl u v n) := by
  intro n
  induction n with
  | zero => intro _; show (0 : Nat) < dim; omega
  | succ n ih =>
      intro h
      show Gate.WellTyped dim (Gate.seq (cSwapCascade ctrl u v n) (cSwapPair ctrl (u n) (v n)))
      exact ⟨ih (fun i hi => h i (by omega)),
        cSwapPair_wellTyped ctrl (u n) (v n) dim hctrl (h n (by omega)).1 (h n (by omega)).2.1
          (h n (by omega)).2.2.1 (h n (by omega)).2.2.2.1 (h n (by omega)).2.2.2.2⟩

end FormalRV.Shor.ControlledSwap

-- ✅ reusable Fredkin controlled-swap: pair (true/false), cascade (true/false), counts, well-typedness:
#verify_clean FormalRV.Shor.ControlledSwap.cSwapCascade_wellTyped
#verify_clean FormalRV.Shor.ControlledSwap.cSwapPair_false
#verify_clean FormalRV.Shor.ControlledSwap.cSwapPair_true
#verify_clean FormalRV.Shor.ControlledSwap.cSwapCascade_false
#verify_clean FormalRV.Shor.ControlledSwap.cSwapCascade_true
#verify_clean FormalRV.Shor.ControlledSwap.tcount_cSwapCascade
