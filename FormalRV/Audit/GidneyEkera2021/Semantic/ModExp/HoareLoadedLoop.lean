import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedArithmetic

/-!
# The multiplication-pass invariant of the loaded-cell action

This module proves the multiplication-pass invariant for the loaded-cell data action. Each source window
is unchanged by an accumulator update (`loaded_decode_off`, `decoded_window_of_word`), so the exact
output word is the sum of the table entries modulo the physical target word size (`loaded_fold_word`,
`loaded_fold_values`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedLoop

open FormalRV.Arithmetic
open FormalRV.Audit.GidneyEkera2021.HoareLoadedArithmetic
open Finset
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (maBody maStride)

/-- Reading a source band disjoint from the accumulator is unchanged by a loaded addition. -/
theorem loaded_decode_off (we wm n es ss rb tOff base len : Nat) (T : Nat → Nat)
    (hdisj : ∀ i, i < len → ¬ (rb ≤ base + i ∧ base + i < rb + n)) (f : Nat → Bool) :
    decodeReg (fun i => base + i) len (loadedAddAction we wm n es ss rb tOff T f) =
      decodeReg (fun i => base + i) len f := by
  apply decodeReg_congr
  intro i hi
  exact if_neg (hdisj i hi)

/-- The target decoder sees precisely the fixed-width addition established by the cell. -/
theorem loaded_decode_target (we wm n es ss rb tOff : Nat) (T : Nat → Nat)
    (f : Nat → Bool) :
    decodeReg (fun i => rb + i) n (loadedAddAction we wm n es ss rb tOff T f) =
      (decodeReg (fun i => rb + i) n f + T (tOff +
        (decodeReg (fun i => es + i) we f + 2 ^ we * decodeReg (fun i => ss + i) wm f))) %
          2 ^ n := by
  have h := FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit (fun i => rb + i) n
    ((decodeReg (fun i => rb + i) n f + T (tOff +
      (decodeReg (fun i => es + i) we f + 2 ^ we * decodeReg (fun i => ss + i) wm f))) % 2 ^ n)
    (loadedAddAction we wm n es ss rb tOff T f) (by
      intro i hi
      unfold loadedAddAction
      dsimp only
      rw [if_pos (by omega), Nat.add_sub_cancel_left])
  simpa only [Nat.mod_mod] using h

/-- Exact loop invariant; every addend is evaluated on the original, preserved sources.
The fold is the data action extracted from the actual source-bound cell theorem. -/
theorem loaded_fold_word (we wm n es src rb count : Nat) (off : Nat → Nat) (T : Nat → Nat)
    (he : ∀ i, i < we → ¬ (rb ≤ es + i ∧ es + i < rb + n))
    (hs : ∀ k, k < count → ∀ i, i < wm →
      ¬ (rb ≤ src + k * wm + i ∧ src + k * wm + i < rb + n))
    (f : Nat → Bool) :
    ∀ k, k ≤ count →
      (List.range k).foldl (fun g j => loadedAddAction we wm n es (src + j * wm) rb (off j) T g) f =
        (fun q => if rb ≤ q ∧ q < rb + n then
          ((decodeReg (fun i => rb + i) n f +
            ∑ j ∈ range k, T (off j + (decodeReg (fun i => es + i) we f +
              2 ^ we * decodeReg (fun i => src + j * wm + i) wm f))) % 2 ^ n).testBit (q - rb)
          else f q) := by
  intro k
  induction k with
  | zero =>
      intro _
      funext q
      simp only [List.range_zero, List.foldl_nil, range_zero, sum_empty, Nat.add_zero]
      by_cases hq : rb ≤ q ∧ q < rb + n
      · rw [if_pos hq, Nat.mod_eq_of_lt (FormalRV.Arithmetic.decodeReg_lt_two_pow _ _ _)]
        have h := FormalRV.Arithmetic.decodeReg_testBit (fun i => rb + i) n f (q - rb) (by omega)
        simpa only [Nat.add_sub_of_le hq.1] using h.symm
      · rw [if_neg hq]
  | succ k ih =>
      intro hk
      have hk' : k < count := by omega
      let G := (List.range k).foldl
        (fun g j => loadedAddAction we wm n es (src + j * wm) rb (off j) T g) f
      have hg := ih (by omega)
      have hread (base len : Nat)
          (hd : ∀ i, i < len → ¬ (rb ≤ base + i ∧ base + i < rb + n)) :
          decodeReg (fun i => base + i) len G = decodeReg (fun i => base + i) len f := by
        apply decodeReg_congr
        intro i hi
        change ((List.range k).foldl _ f) (base + i) = _
        rw [hg]
        exact if_neg (hd i hi)
      have ht : decodeReg (fun i => rb + i) n G =
          (decodeReg (fun i => rb + i) n f +
            ∑ j ∈ range k, T (off j + (decodeReg (fun i => es + i) we f +
              2 ^ we * decodeReg (fun i => src + j * wm + i) wm f))) % 2 ^ n := by
        apply FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit
        intro i hi
        change ((List.range k).foldl _ f) (rb + i) = _
        rw [hg]
        dsimp only
        rw [if_pos (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.testBit_mod_two_pow, hi, decide_true,
          Bool.true_and]
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      change loadedAddAction we wm n es (src + k * wm) rb (off k) T G = _
      funext q
      unfold loadedAddAction
      rw [ht, hread es we he, hread (src + k * wm) wm (hs k hk'), sum_range_succ]
      by_cases hq : rb ≤ q ∧ q < rb + n
      · rw [if_pos hq, if_pos hq]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
      · rw [if_neg hq, if_neg hq]
        change ((List.range k).foldl _ f) q = _
        rw [hg]
        exact if_neg hq

/-- A physical source window reads the corresponding slice of the declared source word.
The caller's full-register writer also supplies zero padding beyond the significant bits. -/
theorem decoded_window_of_word (wm src k y : Nat) (f : Nat → Bool)
    (hbits : ∀ i, i < (k + 1) * wm → f (src + i) = y.testBit i) :
    decodeReg (fun i => src + k * wm + i) wm f = (y >>> (k * wm)) % 2 ^ wm := by
  apply FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit
  intro i hi
  have hb := hbits (k * wm + i) (by nlinarith)
  simpa only [Nat.add_assoc, Nat.testBit_shiftRight, Nat.add_comm, Nat.add_left_comm] using hb

/-- The final invariant uses the packed table addresses of the source pass,
including a partial last source window. -/
theorem loaded_fold_values (we wm n es src rb count e y : Nat)
    (off : Nat → Nat) (T : Nat → Nat)
    (he : ∀ i, i < we → ¬ (rb ≤ es + i ∧ es + i < rb + n))
    (hs : ∀ k, k < count → ∀ i, i < wm →
      ¬ (rb ≤ src + k * wm + i ∧ src + k * wm + i < rb + n))
    (f : Nat → Bool) (heb : e < 2 ^ we)
    (hebits : ∀ i, i < we → f (es + i) = e.testBit i)
    (hybits : ∀ i, i < count * wm → f (src + i) = y.testBit i) :
    (List.range count).foldl
      (fun g j => loadedAddAction we wm n es (src + j * wm) rb (off j) T g) f =
      (fun q => if rb ≤ q ∧ q < rb + n then
        ((decodeReg (fun i => rb + i) n f +
          ∑ j ∈ range count, T (off j + e + 2 ^ we * ((y >>> (j * wm)) % 2 ^ wm))) %
            2 ^ n).testBit (q - rb) else f q) := by
  have heRead : decodeReg (fun i => es + i) we f = e := by
    rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ _ _ _ hebits, Nat.mod_eq_of_lt heb]
  have hsum : (∑ j ∈ range count, T (off j + (decodeReg (fun i => es + i) we f +
      2 ^ we * decodeReg (fun i => src + j * wm + i) wm f))) =
      ∑ j ∈ range count, T (off j + e + 2 ^ we * ((y >>> (j * wm)) % 2 ^ wm)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [heRead, decoded_window_of_word wm src j y f (by
      intro i hi
      apply hybits i
      exact hi.trans_le (Nat.mul_le_mul_right wm (by simpa using Finset.mem_range.mp hj))),
      Nat.add_assoc]
  have h := loaded_fold_word we wm n es src rb count off T he hs f count le_rfl
  rw [hsum] at h
  exact h

#verify_clean loaded_decode_off
#verify_clean loaded_decode_target
#verify_clean loaded_fold_word
#verify_clean decoded_window_of_word
#verify_clean loaded_fold_values

end FormalRV.Audit.GidneyEkera2021.HoareLoadedLoop
