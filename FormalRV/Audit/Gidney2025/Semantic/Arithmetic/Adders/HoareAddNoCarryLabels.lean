import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarry

/-! # THE MEASURED NO-CARRY ADDER'S LABELS, WIRE BY WIRE

The basis actions of the adder's three phases at an offset `off` (the forward carry sweep
`fpCell`, the final `CX` cascade, the measured reverse cells `ncCell`), spelt as the label a
computational basis state carries at every wire.  What the coherent (pair) reading of the adder
needs and the diagonal ledger never did: at every measured release the carry wire holds
`read ∧ ¬target` (`rev_release`), so the release's phase fix cancels on EVERY pair of labels —
and the data rails end at `a`, `(a + b) % 2^n`, clean carries (`final_read`, `final_target`,
`final_carry`).  Pure Boolean algebra; no density matrices here. -/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarryLabels

open FormalRV.Framework
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA)
open FormalRV.BQAlgo

/-! ## §1 THE CARRY CHAIN OF A LABEL -/

/-- the classical carry into position `k` of the label's two data rails -/
def carryOf (off : Nat) (f : Nat → Bool) (k : Nat) : Bool :=
  Adder.carry false k (fun j ↦ f (off + 3 * j)) (fun j ↦ f (off + 3 * j + 1))

theorem carryOf_zero (off : Nat) (f : Nat → Bool) : carryOf off f 0 = false := rfl

theorem carryOf_succ (off : Nat) (f : Nat → Bool) (k : Nat) :
    carryOf off f (k + 1) =
      xor (xor (f (off + 3 * k) && f (off + 3 * k + 1)) (f (off + 3 * k + 1) && carryOf off f k))
        (f (off + 3 * k) && carryOf off f k) := rfl

/-- `MAJ(a, b, c) = ((a ⊕ c) ∧ (b ⊕ c)) ⊕ c`, the form the carry sweep computes it in -/
theorem maj_sweep (a b c : Bool) :
    xor (xor false ((xor a c) && (xor b c))) c = xor (xor (a && b) (b && c)) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `MAJ(a, b, c) ⊕ c = (a ⊕ c) ∧ ¬(a ⊕ b)`: the released carry is `read ∧ ¬target` -/
theorem maj_release (a b c : Bool) :
    xor (xor (xor (a && b) (b && c)) (a && c)) c = ((xor a c) && !(xor a b)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## §2 THE FOUR UPDATE READS -/

theorem cxA_eq (x y : Nat) (f : Nat → Bool) : cxA x y f y = xor (f y) (f x) := update_eq _ _ _
theorem cxA_ne (x y w : Nat) (f : Nat → Bool) (h : w ≠ y) : cxA x y f w = f w :=
  update_neq _ _ _ _ h
theorem ccxA_eq (x y z : Nat) (f : Nat → Bool) : ccxA x y z f z = xor (f z) (f x && f y) :=
  update_eq _ _ _
theorem ccxA_ne (x y z w : Nat) (f : Nat → Bool) (h : w ≠ z) : ccxA x y z f w = f w :=
  update_neq _ _ _ _ h
theorem relA_eq (w : Nat) (f : Nat → Bool) : relA w f w = false := update_eq _ _ _
theorem relA_ne (w v : Nat) (f : Nat → Bool) (h : v ≠ w) : relA w f v = f v :=
  update_neq _ _ _ _ h
/-- `update_eq` with the index equation as a side condition, so `simp (disch := omega)` decides
every read of a nested update whatever the spelling of the wires -/
theorem upd_eq (f : Nat → Bool) (c i : Nat) (v : Bool) (h : i = c) : update f c v i = v := by
  subst h; exact update_eq _ _ _

/-! ## §3 THE FORWARD SWEEP -/

/-- the action of `fpCell dim off k` on a label -/
def fwdAct (off : Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, f => cxA (off + 2) (off + 4) (cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) f))
  | J + 1, f => cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
      (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
        (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
          (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) f)))

/-- the first `n` forward cells -/
def fwdFold (off n : Nat) (f : Nat → Bool) : Nat → Bool :=
  (List.range n).foldl (fun g k ↦ fwdAct off k g) f

theorem fwdFold_zero (off : Nat) (f : Nat → Bool) : fwdFold off 0 f = f := rfl
theorem fwdFold_succ (off n : Nat) (f : Nat → Bool) :
    fwdFold off (n + 1) f = fwdAct off n (fwdFold off n f) := by
  unfold fwdFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- the label after `n` forward cells, from the input label `f` -/
structure FwdProps (off n : Nat) (f g : Nat → Bool) : Prop where
  carry : ∀ j, j < n → g (off + 3 * j + 2) = carryOf off f (j + 1)
  read : ∀ j, j ≤ n → g (off + 3 * j) = xor (f (off + 3 * j)) (carryOf off f j)
  target : ∀ j, j ≤ n → g (off + 3 * j + 1) = xor (f (off + 3 * j + 1)) (carryOf off f j)
  rest : ∀ w, (∀ j, j < n → w ≠ off + 3 * j + 2) →
    (∀ j, j ≤ n → w ≠ off + 3 * j ∧ w ≠ off + 3 * j + 1) → g w = f w

theorem fwd_props_zero (off : Nat) (f : Nat → Bool) : FwdProps off 0 f f where
  carry := fun j hj ↦ absurd hj (Nat.not_lt_zero _)
  read := fun j hj ↦ by
    have : j = 0 := Nat.le_zero.mp hj
    subst this; rw [carryOf_zero, Bool.xor_false]
  target := fun j hj ↦ by
    have : j = 0 := Nat.le_zero.mp hj
    subst this; rw [carryOf_zero, Bool.xor_false]
  rest := fun _ _ _ ↦ rfl

/-- one forward cell advances the props (the cell's carry wire must start clean) -/
theorem fwd_step (off n : Nat) (f g : Nat → Bool) (h : FwdProps off n f g)
    (hclean : f (off + 3 * n + 2) = false) : FwdProps off (n + 1) f (fwdAct off n g) := by
  cases n with
  | zero =>
    -- the wires of the first cell
    have hr0 : g (off + 0) = f (off + 0) := by
      have := h.read 0 le_rfl; rw [carryOf_zero] at this; simpa using this
    have ht0 : g (off + 1) = f (off + 1) := by
      have := h.target 0 le_rfl; rw [carryOf_zero] at this; simpa using this
    have hc0 : g (off + 2) = false := by
      rw [h.rest (off + 2) (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun j hj ↦ by
        have : j = 0 := Nat.le_zero.mp hj; subst this; omega)]
      simpa using hclean
    have hr1 : g (off + 3) = f (off + 3) := h.rest _ (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun j hj ↦ by have : j = 0 := Nat.le_zero.mp hj; subst this; omega)
    have ht1 : g (off + 4) = f (off + 4) := h.rest _ (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun j hj ↦ by have : j = 0 := Nat.le_zero.mp hj; subst this; omega)
    -- the new carry
    have hcarry : fwdAct off 0 g (off + 2) = carryOf off f 1 := by
      show cxA (off + 2) (off + 4)
        (cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) g)) (off + 2) = _
      rw [cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), ccxA_eq, hc0, hr0, ht0,
        carryOf_succ, carryOf_zero]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst this
      rw [show off + 3 * 0 + 2 = off + 2 by ring]
      exact hcarry
    · intro j hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · show cxA (off + 2) (off + 4)
          (cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) g)) (off + 3 * 0) = _
        rw [cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), ccxA_ne _ _ _ _ _ (by omega),
          carryOf_zero, Bool.xor_false]
        simpa using hr0
      · show cxA (off + 2) (off + 4)
          (cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) g)) (off + 3 * 1) = _
        rw [cxA_ne _ _ _ _ (by omega), show off + 3 * 1 = off + 3 by ring, cxA_eq,
          ccxA_ne _ _ _ _ _ (by omega), ccxA_eq, hc0, hr0, ht0, hr1, carryOf_succ, carryOf_zero]
        simp
    · intro j hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · show cxA (off + 2) (off + 4)
          (cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) g)) (off + 3 * 0 + 1) = _
        rw [cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), ccxA_ne _ _ _ _ _ (by omega),
          carryOf_zero, Bool.xor_false]
        simpa using ht0
      · show cxA (off + 2) (off + 4)
          (cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) g)) (off + 3 * 1 + 1) = _
        rw [show off + 3 * 1 + 1 = off + 4 by ring, cxA_eq, cxA_ne _ _ _ _ (by omega),
          cxA_ne _ _ _ _ (by omega), ccxA_ne _ _ _ _ _ (by omega), ccxA_eq, hc0, hr0, ht0, ht1,
          carryOf_succ, carryOf_zero]
        simp
    · intro w hc hrt
      have h2 : w ≠ off + 2 := hc 0 (by omega)
      have h3 : w ≠ off + 3 := by have := (hrt 1 (by omega)).1; omega
      have h4 : w ≠ off + 4 := by have := (hrt 1 (by omega)).2; omega
      show cxA (off + 2) (off + 4) (cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) g))
        w = _
      rw [cxA_ne _ _ _ _ h4, cxA_ne _ _ _ _ h3, ccxA_ne _ _ _ _ _ h2]
      exact h.rest w (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun j hj ↦ by
        have : j = 0 := Nat.le_zero.mp hj; subst this; exact hrt 0 (by omega))
  | succ J =>
    -- the wires of cell `J + 1`
    set a := f (off + 3 * (J + 1)) with ha
    set b := f (off + 3 * (J + 1) + 1) with hb
    set c := carryOf off f (J + 1) with hc
    have hcJ : g (off + (3 * J + 2)) = c := by
      have := h.carry J (by omega); rwa [show off + (3 * J + 2) = off + 3 * J + 2 by ring]
    have hr : g (off + 3 * (J + 1)) = xor a c := h.read (J + 1) le_rfl
    have ht : g (off + (3 * (J + 1) + 1)) = xor b c := by
      have := h.target (J + 1) le_rfl
      rwa [show off + (3 * (J + 1) + 1) = off + 3 * (J + 1) + 1 by ring]
    have hcc : g (off + (3 * (J + 1) + 2)) = false := by
      rw [h.rest _ (fun j hj ↦ by omega) (fun j hj ↦ by omega)]
      rwa [show off + (3 * (J + 1) + 2) = off + 3 * (J + 1) + 2 by ring]
    have hr2 : g (off + 3 * ((J + 1) + 1)) = f (off + 3 * ((J + 1) + 1)) :=
      h.rest _ (fun j hj ↦ by omega) (fun j hj ↦ by omega)
    have ht2 : g (off + (3 * ((J + 1) + 1) + 1)) = f (off + (3 * ((J + 1) + 1) + 1)) :=
      h.rest _ (fun j hj ↦ by omega) (fun j hj ↦ by omega)
    -- the new carry, at the cell's carry wire
    have hcarry : fwdAct off (J + 1) g (off + (3 * (J + 1) + 2)) = carryOf off f (J + 2) := by
      show cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
        (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
          (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
            (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) g)))
        (off + (3 * (J + 1) + 2)) = _
      rw [cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), cxA_eq, ccxA_eq,
        ccxA_ne _ _ _ _ _ (by omega), hcc, hr, ht, hcJ, carryOf_succ, maj_sweep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjJ : j = J + 1
      · subst hjJ
        rw [show off + 3 * (J + 1) + 2 = off + (3 * (J + 1) + 2) by ring]
        exact hcarry
      · have hjJ' : j < J + 1 := by omega
        show cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
          (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
            (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
              (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) g)))
          (off + 3 * j + 2) = _
        rw [cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega),
          ccxA_ne _ _ _ _ _ (by omega)]
        exact h.carry j hjJ'
    · intro j hj
      by_cases hjJ : j = J + 2
      · subst hjJ
        show cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
          (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
            (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
              (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) g)))
          (off + 3 * (J + 2)) = _
        rw [cxA_ne _ _ _ _ (by omega), show off + 3 * (J + 2) = off + 3 * ((J + 1) + 1) by ring,
          cxA_eq, cxA_ne _ _ _ _ (by omega), cxA_eq, ccxA_ne _ _ _ _ _ (by omega), ccxA_eq,
          ccxA_ne _ _ _ _ _ (by omega), hr2, hcc, hr, ht, hcJ, carryOf_succ, maj_sweep]
      · have hjJ' : j ≤ J + 1 := by omega
        show cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
          (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
            (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
              (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) g)))
          (off + 3 * j) = _
        rw [cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega),
          ccxA_ne _ _ _ _ _ (by omega)]
        exact h.read j hjJ'
    · intro j hj
      by_cases hjJ : j = J + 2
      · subst hjJ
        show cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
          (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
            (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
              (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) g)))
          (off + 3 * (J + 2) + 1) = _
        rw [show off + 3 * (J + 2) + 1 = off + (3 * ((J + 1) + 1) + 1) by ring, cxA_eq,
          cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega),
          cxA_eq, ccxA_ne _ _ _ _ _ (by omega), ccxA_eq, ccxA_ne _ _ _ _ _ (by omega), ht2, hcc,
          hr, ht, hcJ, carryOf_succ, maj_sweep]
      · have hjJ' : j ≤ J + 1 := by omega
        show cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
          (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
            (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
              (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) g)))
          (off + 3 * j + 1) = _
        rw [cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega), cxA_ne _ _ _ _ (by omega),
          ccxA_ne _ _ _ _ _ (by omega)]
        exact h.target j hjJ'
    · intro w hcw hrt
      have h1 : w ≠ off + (3 * (J + 1) + 2) := by have := hcw (J + 1) (by omega); omega
      have h2 : w ≠ off + 3 * ((J + 1) + 1) := by have := (hrt (J + 2) le_rfl).1; omega
      have h3 : w ≠ off + (3 * ((J + 1) + 1) + 1) := by have := (hrt (J + 2) le_rfl).2; omega
      show cxA (off + (3 * (J + 1) + 2)) (off + (3 * ((J + 1) + 1) + 1))
        (cxA (off + (3 * (J + 1) + 2)) (off + 3 * ((J + 1) + 1))
          (cxA (off + (3 * J + 2)) (off + (3 * (J + 1) + 2))
            (ccxA (off + 3 * (J + 1)) (off + (3 * (J + 1) + 1)) (off + (3 * (J + 1) + 2)) g)))
        w = _
      rw [cxA_ne _ _ _ _ h3, cxA_ne _ _ _ _ h2, cxA_ne _ _ _ _ h1, ccxA_ne _ _ _ _ _ h1]
      exact h.rest w (fun j hj ↦ hcw j (by omega)) (fun j hj ↦ hrt j (by omega))

/-- the forward sweep of `n` cells on a label with clean carries -/
theorem fwd_props (off n : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j < n → f (off + 3 * j + 2) = false) :
    FwdProps off n f (fwdFold off n f) := by
  induction n with
  | zero => exact fwd_props_zero off f
  | succ n ih =>
    rw [fwdFold_succ]
    exact fwd_step off n f _ (ih (fun j hj ↦ hclean j (by omega))) (hclean n (by omega))

/-! ## §4 THE CASCADE -/

/-- the action of the `n` cascade `CX`s (`CX (off + 3k) (off + 3k + 1)`, `k < n`) -/
def casFold (off n : Nat) (f : Nat → Bool) : Nat → Bool :=
  (List.range n).foldl (fun g k ↦ cxA (off + 3 * k) (off + (3 * k + 1)) g) f

theorem casFold_succ (off n : Nat) (f : Nat → Bool) :
    casFold off (n + 1) f = cxA (off + 3 * n) (off + (3 * n + 1)) (casFold off n f) := by
  unfold casFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem casFold_target (off n : Nat) (f : Nat → Bool) (j : Nat) (hj : j < n) :
    casFold off n f (off + 3 * j + 1) = xor (f (off + 3 * j + 1)) (f (off + 3 * j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [casFold_succ]
    by_cases hjn : j = n
    · subst hjn
      rw [show off + 3 * j + 1 = off + (3 * j + 1) by ring, cxA_eq]
      have h1 : casFold off j f (off + (3 * j + 1)) = f (off + (3 * j + 1)) :=
        casFold_off off j f _ (fun i hi ↦ by omega)
      have h2 : casFold off j f (off + 3 * j) = f (off + 3 * j) :=
        casFold_off off j f _ (fun i hi ↦ by omega)
      rw [h1, h2]
    · rw [cxA_ne _ _ _ _ (by omega)]
      exact ih (by omega)
where
  casFold_off (off n : Nat) (f : Nat → Bool) (w : Nat)
      (hw : ∀ i, i < n → w ≠ off + (3 * i + 1)) :
      casFold off n f w = f w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [casFold_succ, cxA_ne _ _ _ _ (hw n (by omega))]
      exact ih (fun i hi ↦ hw i (by omega))

theorem casFold_other (off n : Nat) (f : Nat → Bool) (w : Nat)
    (hw : ∀ i, i < n → w ≠ off + 3 * i + 1) : casFold off n f w = f w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [casFold_succ, cxA_ne _ _ _ _ (by have := hw n (by omega); omega)]
    exact ih (fun i hi ↦ hw i (by omega))

/-- the label after the forward sweep (`J + 1` cells) and the cascade (`J + 2` `CX`s) -/
structure CasProps (off J : Nat) (f g : Nat → Bool) : Prop where
  carry : ∀ j, j ≤ J → g (off + 3 * j + 2) = carryOf off f (j + 1)
  top : g (off + 3 * (J + 1) + 2) = false
  read : ∀ j, j ≤ J + 1 → g (off + 3 * j) = xor (f (off + 3 * j)) (carryOf off f j)
  target : ∀ j, j ≤ J + 1 →
    g (off + 3 * j + 1) = xor (f (off + 3 * j)) (f (off + 3 * j + 1))
  rest : ∀ w,
    (∀ j, j ≤ J + 1 → w ≠ off + 3 * j ∧ w ≠ off + 3 * j + 1 ∧ w ≠ off + 3 * j + 2) →
    g w = f w

theorem cas_props (off J : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) :
    CasProps off J f (casFold off (J + 2) (fwdFold off (J + 1) f)) := by
  have hf := fwd_props off (J + 1) f (fun j hj ↦ hclean j (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [casFold_other _ _ _ _ (fun i hi ↦ by omega)]
    exact hf.carry j (by omega)
  · rw [casFold_other _ _ _ _ (fun i hi ↦ by omega),
      hf.rest _ (fun j hj ↦ by omega) (fun j hj ↦ by omega)]
    exact hclean (J + 1) le_rfl
  · intro j hj
    rw [casFold_other _ _ _ _ (fun i hi ↦ by omega)]
    exact hf.read j hj
  · intro j hj
    rw [casFold_target _ _ _ _ (by omega), hf.read j hj, hf.target j hj]
    cases f (off + 3 * j) <;> cases f (off + 3 * j + 1) <;> cases carryOf off f j <;> rfl
  · intro w hw
    rw [casFold_other _ _ _ _ (fun i hi ↦ (hw i (by omega)).2.1)]
    exact hf.rest w (fun j hj ↦ (hw j (by omega)).2.2)
      (fun j hj ↦ ⟨(hw j hj).1, (hw j hj).2.1⟩)

/-! ## §5 THE MEASURED REVERSE -/

/-- the three `CX`s of the interior reverse cell at position `I ≥ 1`, before its release
(`maIntRevComAt dim off I CB`) -/
def revPreI (off I : Nat) (f : Nat → Bool) : Nat → Bool :=
  cxA (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))
    (cxA (off + (3 * I + 2)) (off + (3 * (I + 1)))
      (cxA (off + (3 * I + 2)) (off + (3 * (I + 1) + 1)) f))

/-- the interior cell's label action: the three `CX`s, then the release of the carry -/
def revActI (off I : Nat) (f : Nat → Bool) : Nat → Bool :=
  relA (off + (3 * I + 2)) (revPreI off I f)

/-- the two `CX`s of the first reverse cell (position `0`, `maFirstRevComAt dim off CB`) -/
def revPre0 (off : Nat) (f : Nat → Bool) : Nat → Bool :=
  cxA (off + 2) (off + 3) (cxA (off + 2) (off + 4) f)

def revAct0 (off : Nat) (f : Nat → Bool) : Nat → Bool := relA (off + 2) (revPre0 off f)

/-- reverse cell `k` of an adder of width `J + 2` (position `J - k`) -/
def revAct (off J k : Nat) (f : Nat → Bool) : Nat → Bool :=
  if J - k = 0 then revAct0 off f else revActI off (J - k) f

def revFold (off J n : Nat) (f : Nat → Bool) : Nat → Bool :=
  (List.range n).foldl (fun g k ↦ revAct off J k g) f

theorem revFold_zero (off J : Nat) (f : Nat → Bool) : revFold off J 0 f = f := rfl
theorem revFold_succ (off J n : Nat) (f : Nat → Bool) :
    revFold off J (n + 1) f = revAct off J n (revFold off J n f) := by
  unfold revFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem revAct_int (off J k : Nat) (hk : k < J) (f : Nat → Bool) :
    revAct off J k f = revActI off (J - k) f := by
  unfold revAct; rw [if_neg (by omega)]

theorem revAct_first (off J : Nat) (f : Nat → Bool) : revAct off J J f = revAct0 off f := by
  unfold revAct; rw [if_pos (by omega)]

/-- the label after `k` reverse cells (positions `J, J-1, …, J+1-k` released), from the input
label `f` of the whole adder -/
structure RevProps (off J k : Nat) (f g : Nat → Bool) : Prop where
  released : ∀ I, J + 1 - k ≤ I → I ≤ J → g (off + 3 * I + 2) = false
  pending : ∀ I, I < J + 1 - k → g (off + 3 * I + 2) = carryOf off f (I + 1)
  top : g (off + 3 * (J + 1) + 2) = false
  readDone : ∀ j, J + 2 - k ≤ j → j ≤ J + 1 → g (off + 3 * j) = f (off + 3 * j)
  readPend : ∀ j, j < J + 2 - k → g (off + 3 * j) = xor (f (off + 3 * j)) (carryOf off f j)
  targetDone : ∀ j, J + 2 - k ≤ j → j ≤ J + 1 →
    g (off + 3 * j + 1) = xor (xor (f (off + 3 * j)) (f (off + 3 * j + 1))) (carryOf off f j)
  targetPend : ∀ j, j < J + 2 - k →
    g (off + 3 * j + 1) = xor (f (off + 3 * j)) (f (off + 3 * j + 1))
  rest : ∀ w,
    (∀ j, j ≤ J + 1 → w ≠ off + 3 * j ∧ w ≠ off + 3 * j + 1 ∧ w ≠ off + 3 * j + 2) →
    g w = f w

theorem rev_props_zero (off J : Nat) (f g : Nat → Bool) (h : CasProps off J f g) :
    RevProps off J 0 f g where
  released := fun I h1 h2 ↦ by omega
  pending := fun I hI ↦ h.carry I (by omega)
  top := h.top
  readDone := fun j h1 h2 ↦ by omega
  readPend := fun j hj ↦ h.read j (by omega)
  targetDone := fun j h1 h2 ↦ by omega
  targetPend := fun j hj ↦ h.target j (by omega)
  rest := h.rest

/-- ★ the release invariant of the interior cell `k < J` (position `I = J - k ≥ 1`): after its
three `CX`s the carry wire reads `read ∧ ¬target` -/
theorem rev_release_int (off J k : Nat) (f g : Nat → Bool) (h : RevProps off J k f g)
    (hk : k < J) :
    revPreI off (J - k) g (off + (3 * (J - k) + 2)) =
      (revPreI off (J - k) g (off + 3 * (J - k)) &&
        !revPreI off (J - k) g (off + (3 * (J - k) + 1))) := by
  obtain ⟨m, hm⟩ : ∃ m, J - k = m + 1 := ⟨J - k - 1, by omega⟩
  rw [hm]
  have hcI : g (off + (3 * (m + 1) + 2)) = carryOf off f (m + 1 + 1) := by
    have := h.pending (m + 1) (by omega)
    rwa [show off + (3 * (m + 1) + 2) = off + 3 * (m + 1) + 2 by ring]
  have hcI1 : g (off + (3 * (m + 1 - 1) + 2)) = carryOf off f (m + 1) := by
    have := h.pending m (by omega)
    rwa [show off + (3 * (m + 1 - 1) + 2) = off + 3 * m + 2 by omega]
  have hrI : g (off + 3 * (m + 1)) = xor (f (off + 3 * (m + 1))) (carryOf off f (m + 1)) :=
    h.readPend (m + 1) (by omega)
  have htI : g (off + (3 * (m + 1) + 1)) =
      xor (f (off + 3 * (m + 1))) (f (off + 3 * (m + 1) + 1)) := by
    have := h.targetPend (m + 1) (by omega)
    rwa [show off + (3 * (m + 1) + 1) = off + 3 * (m + 1) + 1 by ring]
  simp (disch := omega) only [revPreI, cxA, upd_eq, update_neq]
  rw [hcI, hcI1, hrI, htI, carryOf_succ off f (m + 1)]
  exact maj_release _ _ _

/-- ★ the release invariant of the first cell (position `0`) -/
theorem rev_release_first (off J : Nat) (f g : Nat → Bool) (h : RevProps off J J f g) :
    revPre0 off g (off + 2) = (revPre0 off g (off + 0) && !revPre0 off g (off + 1)) := by
  have hc0 : g (off + 2) = carryOf off f 1 := by
    have := h.pending 0 (by omega); simpa using this
  have hr0 : g (off + 0) = f (off + 0) := by
    have := h.readPend 0 (by omega); rw [carryOf_zero, Bool.xor_false] at this; simpa using this
  have ht0 : g (off + 1) = xor (f (off + 0)) (f (off + 1)) := by
    have := h.targetPend 0 (by omega); simpa using this
  simp (disch := omega) only [revPre0, cxA, upd_eq, update_neq]
  rw [hc0, hr0, ht0, carryOf_succ, carryOf_zero]
  cases f (off + 0) <;> cases f (off + 1) <;> rfl

/-- one interior reverse cell advances the props -/
theorem rev_step_int (off J k : Nat) (f g : Nat → Bool) (h : RevProps off J k f g) (hk : k < J) :
    RevProps off J (k + 1) f (revActI off (J - k) g) := by
  obtain ⟨m, hm⟩ : ∃ m, J - k = m + 1 := ⟨J - k - 1, by omega⟩
  rw [hm]
  have hcI : g (off + (3 * (m + 1) + 2)) = carryOf off f (m + 1 + 1) := by
    have := h.pending (m + 1) (by omega)
    rwa [show off + (3 * (m + 1) + 2) = off + 3 * (m + 1) + 2 by ring]
  have hr1 : g (off + 3 * (m + 1 + 1)) =
      xor (f (off + 3 * (m + 1 + 1))) (carryOf off f (m + 1 + 1)) :=
    h.readPend (m + 1 + 1) (by omega)
  have ht1 : g (off + (3 * (m + 1 + 1) + 1)) =
      xor (f (off + 3 * (m + 1 + 1))) (f (off + 3 * (m + 1 + 1) + 1)) := by
    have := h.targetPend (m + 1 + 1) (by omega)
    rwa [show off + (3 * (m + 1 + 1) + 1) = off + 3 * (m + 1 + 1) + 1 by ring]
  -- a read at any wire other than the three the cell writes
  have hother : ∀ w, w ≠ off + 3 * (m + 1) + 2 → w ≠ off + 3 * (m + 1 + 1) →
      w ≠ off + 3 * (m + 1 + 1) + 1 → revActI off (m + 1) g w = g w := by
    intro w h1 h2 h3
    simp (disch := omega) only [revActI, revPreI, cxA, relA, upd_eq, update_neq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I h1 h2
    by_cases hII : I = m + 1
    · rw [hII]
      simp (disch := omega) only [revActI, relA, upd_eq]
    · rw [hother _ (by omega) (by omega) (by omega)]
      exact h.released I (by omega) h2
  · intro I hI
    rw [hother _ (by omega) (by omega) (by omega)]
    exact h.pending I (by omega)
  · rw [hother _ (by omega) (by omega) (by omega)]; exact h.top
  · intro j h1 h2
    by_cases hj : j = m + 1 + 1
    · rw [hj]
      simp (disch := omega) only [revActI, revPreI, cxA, relA, upd_eq, update_neq]
      rw [hr1, hcI]
      cases f (off + 3 * (m + 1 + 1)) <;> cases carryOf off f (m + 1 + 1) <;> rfl
    · rw [hother _ (by omega) (by omega) (by omega)]
      exact h.readDone j (by omega) h2
  · intro j hj
    rw [hother _ (by omega) (by omega) (by omega)]
    exact h.readPend j (by omega)
  · intro j h1 h2
    by_cases hj : j = m + 1 + 1
    · rw [hj]
      simp (disch := omega) only [revActI, revPreI, cxA, relA, upd_eq, update_neq]
      rw [ht1, hcI]
    · rw [hother _ (by omega) (by omega) (by omega)]
      exact h.targetDone j (by omega) h2
  · intro j hj
    rw [hother _ (by omega) (by omega) (by omega)]
    exact h.targetPend j (by omega)
  · intro w hw
    rw [hother _ (by have := (hw (m + 1) (by omega)).2.2; omega)
      (by have := (hw (m + 1 + 1) (by omega)).1; omega)
      (by have := (hw (m + 1 + 1) (by omega)).2.1; omega)]
    exact h.rest w hw

/-- the first reverse cell (the last one run) advances the props to `J + 1` -/
theorem rev_step_first (off J : Nat) (f g : Nat → Bool) (h : RevProps off J J f g) :
    RevProps off J (J + 1) f (revAct0 off g) := by
  have hc0 : g (off + 2) = carryOf off f 1 := by
    have := h.pending 0 (by omega); simpa using this
  have hr1 : g (off + 3 * 1) = xor (f (off + 3 * 1)) (carryOf off f 1) := h.readPend 1 (by omega)
  have ht1 : g (off + 3 * 1 + 1) = xor (f (off + 3 * 1)) (f (off + 3 * 1 + 1)) :=
    h.targetPend 1 (by omega)
  have hother : ∀ w, w ≠ off + 2 → w ≠ off + 3 → w ≠ off + 4 →
      revAct0 off g w = g w := by
    intro w h1 h2 h3
    simp (disch := omega) only [revAct0, revPre0, cxA, relA, upd_eq, update_neq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I h1 h2
    by_cases hI : I = 0
    · rw [hI]
      simp (disch := omega) only [revAct0, relA, upd_eq]
    · rw [hother _ (by omega) (by omega) (by omega)]
      exact h.released I (by omega) h2
  · intro I hI; omega
  · rw [hother _ (by omega) (by omega) (by omega)]; exact h.top
  · intro j h1 h2
    by_cases hj : j = 1
    · rw [hj]
      simp (disch := omega) only [revAct0, revPre0, cxA, relA, upd_eq, update_neq]
      rw [show off + 3 = off + 3 * 1 by ring, hr1, hc0]
      cases f (off + 3 * 1) <;> cases carryOf off f 1 <;> rfl
    · rw [hother _ (by omega) (by omega) (by omega)]
      exact h.readDone j (by omega) h2
  · intro j hj
    have : j = 0 := by omega
    rw [this, hother _ (by omega) (by omega) (by omega)]
    exact h.readPend 0 (by omega)
  · intro j h1 h2
    by_cases hj : j = 1
    · rw [hj]
      simp (disch := omega) only [revAct0, revPre0, cxA, relA, upd_eq, update_neq]
      rw [show off + 4 = off + 3 * 1 + 1 by ring, ht1, hc0]
    · rw [hother _ (by omega) (by omega) (by omega)]
      exact h.targetDone j (by omega) h2
  · intro j hj
    have : j = 0 := by omega
    rw [this, hother _ (by omega) (by omega) (by omega)]
    exact h.targetPend 0 (by omega)
  · intro w hw
    rw [hother _ (by have := (hw 0 (by omega)).2.2; omega) (by have := (hw 1 (by omega)).1; omega)
      (by have := (hw 1 (by omega)).2.1; omega)]
    exact h.rest w hw

/-- the props after `k ≤ J + 1` reverse cells, from the cascade's -/
theorem rev_props (off J : Nat) (f g : Nat → Bool) (h : CasProps off J f g) :
    ∀ k, k ≤ J + 1 → RevProps off J k f (revFold off J k g) := by
  intro k
  induction k with
  | zero => intro _; exact rev_props_zero off J f g h
  | succ k ih =>
    intro hk
    rw [revFold_succ]
    by_cases hkJ : k < J
    · rw [revAct_int off J k hkJ]
      exact rev_step_int off J k f _ (ih (by omega)) hkJ
    · have hkeq : k = J := by omega
      rw [hkeq, revAct_first]
      have := ih (by omega)
      rw [hkeq] at this
      exact rev_step_first off J f _ this

/-! ## §6 THE WHOLE ACTION AND ITS VALUES -/

/-- the adder's label action: forward sweep, cascade, measured reverse -/
def addAct (off J : Nat) (f : Nat → Bool) : Nat → Bool :=
  revFold off J (J + 1) (casFold off (J + 2) (fwdFold off (J + 1) f))

theorem add_props (off J : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) :
    RevProps off J (J + 1) f (addAct off J f) :=
  rev_props off J f _ (cas_props off J f hclean) (J + 1) le_rfl

theorem final_carry (off J : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) (j : Nat) (hj : j ≤ J + 1) :
    addAct off J f (off + 3 * j + 2) = false := by
  have h := add_props off J f hclean
  by_cases hjJ : j ≤ J
  · exact h.released j (by omega) hjJ
  · have : j = J + 1 := by omega
    subst this; exact h.top

theorem final_read (off J : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) (j : Nat) (hj : j ≤ J + 1) :
    addAct off J f (off + 3 * j) = f (off + 3 * j) := by
  have h := add_props off J f hclean
  by_cases hj0 : j = 0
  · subst hj0
    have := h.readPend 0 (by omega)
    rw [carryOf_zero, Bool.xor_false] at this
    exact this
  · exact h.readDone j (by omega) hj

theorem final_target (off J : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) (j : Nat) (hj : j ≤ J + 1) :
    addAct off J f (off + 3 * j + 1) =
      xor (xor (f (off + 3 * j)) (f (off + 3 * j + 1))) (carryOf off f j) := by
  have h := add_props off J f hclean
  by_cases hj0 : j = 0
  · subst hj0
    have := h.targetPend 0 (by omega)
    rw [carryOf_zero, Bool.xor_false]
    exact this
  · exact h.targetDone j (by omega) hj

theorem final_rest (off J : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) (w : Nat)
    (hw : ∀ j, j ≤ J + 1 →
      w ≠ off + 3 * j ∧ w ≠ off + 3 * j + 1 ∧ w ≠ off + 3 * j + 2) :
    addAct off J f w = f w :=
  (add_props off J f hclean).rest w hw

/-- ★ the target rail carries the sum: on a label reading `a` and `b`, bit `j` of `(a + b)` -/
theorem final_target_sum (off J : Nat) (f : Nat → Bool)
    (hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false) (a b : Nat)
    (ha : ∀ j, j ≤ J + 1 → f (off + 3 * j) = a.testBit j)
    (hb : ∀ j, j ≤ J + 1 → f (off + 3 * j + 1) = b.testBit j) (j : Nat) (hj : j ≤ J + 1) :
    addAct off J f (off + 3 * j + 1) = (a + b).testBit j := by
  rw [final_target off J f hclean j hj, ha j hj, hb j hj, ← Adder.sumfb_eq_testBit_add]
  have hc : carryOf off f j =
      Adder.carry false j (fun k ↦ a.testBit k) (fun k ↦ b.testBit k) := by
    unfold carryOf
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Adder.carry]
      rw [ih (by omega), ha j (by omega), hb j (by omega)]
  rw [hc]
  show xor (xor (a.testBit j) (b.testBit j))
      (Adder.carry false j (fun k ↦ a.testBit k) (fun k ↦ b.testBit k)) =
    xor (xor (Adder.carry false j (fun k ↦ a.testBit k) (fun k ↦ b.testBit k)) (a.testBit j))
      (b.testBit j)
  cases a.testBit j <;> cases b.testBit j <;>
    cases Adder.carry false j (fun k ↦ a.testBit k) (fun k ↦ b.testBit k) <;> rfl

#verify_clean fwd_props
#verify_clean cas_props
#verify_clean rev_release_int
#verify_clean rev_release_first
#verify_clean rev_props
#verify_clean final_target_sum

end FormalRV.Audit.Gidney2025.HoareAddNoCarryLabels
