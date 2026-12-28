import FormalRV.QEC.FrontendAlgebraic
import FormalRV.QEC.GF2Tabulate
import FormalRV.Verifier.ProofGate

/-!
# The CSS condition of every bivariate-bicycle code

A bivariate-bicycle code has the checks `H_X = [A | B]` and `H_Z = [Bᵀ | Aᵀ]`, where `A` and `B`
are GF(2) sums of monomials `x ^ i * y ^ j` in two commuting cyclic shifts. This module proves
`bivariateBicycle_css_condition`: `H_X H_Zᵀ = A B + B A = 0` for every size `l`, `m` and every
pair of term lists, with no computation on a matrix.

The proof reads each matrix as the table of its entry function (`biCirculant_eq_tabulate`). A
monomial is a permutation matrix: row `i` holds its one in column `monomialTarget l m t i`
(`monomialEntry_eq`). The product of two sums of monomials is therefore a double GF(2) sum of
indicators of composed targets (`xorSum_biCirculant_mul`). Two monomials reach the same target in
either order (`monomialTarget_comm`), so the two halves of `H_X H_Zᵀ` are equal and cancel.
-/

namespace FormalRV.QEC.Algebraic

open FormalRV.Framework.LDPC

/-! ## §1. Kronecker products and sums of tables -/

/-- The Kronecker product of two tables is the table of the products of their entries. -/
theorem kron_tabulate (l m : Nat) (f g : Nat → Nat → Bool) :
    kron (tabulate l f) (tabulate m g) =
      tabulate (l * m) (fun i j => f (i / m) (j / m) && g (i % m) (j % m)) := by
  simp only [kron, tabulate, List.flatMap_map, List.map_map, Function.comp_def, flatMap_range_map]

/-- The entrywise sum of two tables is the table of the sums of their entries. -/
theorem matXor_tabulate (n : Nat) (f g : Nat → Nat → Bool) :
    matXor (tabulate n f) (tabulate n g) = tabulate n (fun i j => xor (f i j) (g i j)) := by
  simp only [matXor, tabulate, List.zip_map', List.map_map, Function.comp_def]

/-! ## §2. Monomials -/

/-- The entry of the monomial `x ^ t.1 * y ^ t.2` in row `i`, column `j`. -/
def monomialEntry (l m : Nat) (t : Nat × Nat) (i j : Nat) : Bool :=
  decide (j / m = (i / m + t.1) % l) && decide (j % m = (i % m + t.2) % m)

/-- The column in which row `i` of the monomial `x ^ t.1 * y ^ t.2` holds its one. -/
def monomialTarget (l m : Nat) (t : Nat × Nat) (i : Nat) : Nat :=
  (i / m + t.1) % l * m + (i % m + t.2) % m

/-- Folding monomials into a table adds the GF(2) sum of their entries to each entry. -/
theorem biCirculant_fold (l m : Nat) (ts : List (Nat × Nat)) (f : Nat → Nat → Bool) :
    ts.foldl (fun acc t => matXor acc (kron (shiftPow l t.1) (shiftPow m t.2)))
        (tabulate (l * m) f) =
      tabulate (l * m) (fun i j => xor (f i j) (xorSum ts (fun t => monomialEntry l m t i j))) := by
  induction ts generalizing f with
  | nil => simp [tabulate]
  | cons t ts ih =>
    have hk : kron (shiftPow l t.1) (shiftPow m t.2) =
        tabulate (l * m) (fun i j => monomialEntry l m t i j) :=
      kron_tabulate l m (fun i j => decide (j = (i + t.1) % l))
        (fun i j => decide (j = (i + t.2) % m))
    rw [List.foldl_cons, hk, matXor_tabulate, ih]
    simp only [xorSum_cons, Bool.xor_assoc]

/-- A sum of monomials is the table of the GF(2) sums of their entries. -/
theorem biCirculant_eq_tabulate (l m : Nat) (ts : List (Nat × Nat)) :
    biCirculant l m ts =
      tabulate (l * m) (fun i j => xorSum ts (fun t => monomialEntry l m t i j)) := by
  have h := biCirculant_fold l m ts (fun _ _ => false)
  simp only [Bool.false_xor] at h
  exact h

/-- A monomial is a permutation matrix: its entry is the indicator of the target column. -/
theorem monomialEntry_eq (l m : Nat) (hm : 0 < m) (t : Nat × Nat) (i j : Nat) :
    monomialEntry l m t i j = decide (j = monomialTarget l m t i) := by
  have hy : (i % m + t.2) % m < m := Nat.mod_lt _ hm
  unfold monomialEntry monomialTarget
  generalize (i / m + t.1) % l = x
  generalize (i % m + t.2) % m = y at hy
  rw [← Bool.decide_and, decide_eq_decide]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2]
    exact (Nat.div_add_mod' j m).symm
  · rintro rfl
    exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hy, Nat.add_zero],
      by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩

/-- The target column of a monomial lies inside the matrix. -/
theorem monomialTarget_lt (l m : Nat) (hl : 0 < l) (hm : 0 < m) (t : Nat × Nat) (i : Nat) :
    monomialTarget l m t i < l * m := by
  unfold monomialTarget
  have hx : (i / m + t.1) % l < l := Nat.mod_lt _ hl
  have hy : (i % m + t.2) % m < m := Nat.mod_lt _ hm
  calc (i / m + t.1) % l * m + (i % m + t.2) % m
      < (i / m + t.1) % l * m + m := Nat.add_lt_add_left hy _
    _ = ((i / m + t.1) % l + 1) * m := (Nat.succ_mul _ _).symm
    _ ≤ l * m := Nat.mul_le_mul_right m hx

/-- Two monomials move a row to the same column in either order. -/
theorem monomialTarget_comm (l m : Nat) (hm : 0 < m) (s t : Nat × Nat) (i : Nat) :
    monomialTarget l m t (monomialTarget l m s i) =
      monomialTarget l m s (monomialTarget l m t i) := by
  have hdiv : ∀ u : Nat × Nat, monomialTarget l m u i / m = (i / m + u.1) % l := fun u => by
    unfold monomialTarget
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), Nat.add_zero]
  have hmod : ∀ u : Nat × Nat, monomialTarget l m u i % m = (i % m + u.2) % m := fun u => by
    unfold monomialTarget
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
  show (monomialTarget l m s i / m + t.1) % l * m + (monomialTarget l m s i % m + t.2) % m =
    (monomialTarget l m t i / m + s.1) % l * m + (monomialTarget l m t i % m + s.2) % m
  rw [hdiv s, hdiv t, hmod s, hmod t, Nat.mod_add_mod, Nat.mod_add_mod, Nat.mod_add_mod,
    Nat.mod_add_mod, Nat.add_right_comm (i / m), Nat.add_right_comm (i % m)]

/-! ## §3. The CSS condition -/

/-- Row `i` of one sum of monomials against column `k` of another: the GF(2) sum, over the pairs
of terms, of the indicators that the two monomials in turn move `i` to `k`. -/
theorem xorSum_biCirculant_mul (l m : Nat) (hl : 0 < l) (hm : 0 < m) (a b : List (Nat × Nat))
    (i k : Nat) :
    xorSum (List.range (l * m)) (fun j =>
        xorSum a (fun s => monomialEntry l m s i j) &&
          xorSum b (fun t => monomialEntry l m t j k)) =
      xorSum a (fun s => xorSum b (fun t =>
        decide (k = monomialTarget l m t (monomialTarget l m s i)))) := by
  simp only [← xorSum_and_right]
  refine (xorSum_comm _ _ _).trans (xorSum_congr _ _ _ fun s _ => ?_)
  simp only [monomialEntry_eq l m hm]
  exact xorSum_range_select _ _ (monomialTarget_lt l m hl hm s i) _

/-- **Every bivariate-bicycle code satisfies the CSS condition**: `H_X H_Zᵀ = A B + B A = 0`, at
every size and for every pair of term lists. -/
theorem bivariateBicycle_css_condition (l m : Nat) (a b : List (Nat × Nat)) :
    (bivariateBicycle l m a b).css_condition = true := by
  show orthogonal (hcat (biCirculant l m a) (biCirculant l m b))
    (hcat (transpose (biCirculant l m b) (l * m)) (transpose (biCirculant l m a) (l * m))) = true
  rw [biCirculant_eq_tabulate, biCirculant_eq_tabulate, transpose_tabulate, transpose_tabulate,
    hcat_tabulate, hcat_tabulate, orthogonal_iff]
  intro ra hra rb hrb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hra
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hrb
  have hlm : 0 < l * m := Nat.lt_of_le_of_lt (Nat.zero_le i) (List.mem_range.mp hi)
  have hl : 0 < l := Nat.pos_of_mul_pos_right hlm
  have hm : 0 < m := Nat.pos_of_mul_pos_left hlm
  have e : xorSum b (fun t => xorSum a (fun s =>
        decide (k = monomialTarget l m s (monomialTarget l m t i)))) =
      xorSum a (fun s => xorSum b (fun t =>
        decide (k = monomialTarget l m t (monomialTarget l m s i)))) :=
    (xorSum_comm _ _ _).trans (xorSum_congr _ _ _ fun s _ => xorSum_congr _ _ _ fun t _ => by
      rw [monomialTarget_comm l m hm s t i])
  rw [dotBit_append _ _ _ _ (by simp), dotBit_map, dotBit_map,
    xorSum_biCirculant_mul l m hl hm a b i k, xorSum_biCirculant_mul l m hl hm b a i k, e,
    Bool.xor_self]

#verify_clean bivariateBicycle_css_condition

end FormalRV.QEC.Algebraic
