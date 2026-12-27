import FormalRV.Shor.EkeraHastad.Recover
import FormalRV.Shor.EkeraHastad.OffsetReduction

/-!
# Factoring from several Ekerå–Håstad samples

Ekerå's post-processing (DCC 2020) takes `s + 1` or more samples `(j, k)`, each with a small argument
`{dj + 2^m k}_{2^{ℓ+m}}`, and finds `d` as a short lattice point. This module separates the two things
that claim contains.

**Correctness needs no lattice.** A sample is compatible with a candidate `d'` when its argument for
`d'` is below `A` (`Compatible`). The candidates of a list of samples are the values below `2^m`
compatible with all of them (`candidates`); the true logarithm is among them as soon as its samples are
good (`mem_candidates`). A candidate is tested by trying to factor: `p + q = 2(d' + 2^m + 1)` and
`pq = N` determine the two factors (`factorTest`), and the test can only accept real factors
(`factorTest_sound`) and does accept the true logarithm (`factorTest_true`). So `recover`, the first
accepted candidate, returns the factors from *any* list of good samples (`recover_factors`), and
`recoverAny`, which tries every sublist of `k` samples, returns them from any list holding `k` good
samples among bad ones (`recoverAny_factors`). This is what "a few runs for the bad ones" buys.

**The classical cost is the premise.** Exhaustive candidates take `2^m` tests. That the candidates of
`s + 1` good samples are few and can be listed quickly is the published lattice claim: reduction in
dimension `s + 2` and enumeration of a short vector's neighbourhood (`EkeraEnumeration`, a named
structure, not an axiom). `recover_within` shows what it adds: the same factors within `B` tests. It
does not change the quantum runtime or the number of runs.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.MultiRun

open scoped BigOperators
open Classical
open FormalRV.Shor.EkeraHastad.Recover (Recoverable)
open FormalRV.Shor.EkeraHastad.TailBound (arg)

/-- A sample `(j, k)` is **compatible** with a candidate logarithm when its argument for that
candidate is below `A`. -/
def Compatible (ℓ m A d' : ℕ) (s : ℕ × ℕ) : Prop := |arg ℓ m d' s.1 s.2| < A

/-- A recoverable outcome is compatible with the true logarithm. -/
theorem compatible_of_recoverable {ℓ m d A r₀ j k : ℕ} (h : Recoverable ℓ m d A r₀ j k) :
    Compatible ℓ m A d (j, k) := h.1

/-- The candidates of a list of samples: the values below `2^m` compatible with every one. -/
noncomputable def candidates (ℓ m A : ℕ) (runs : List (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter fun d' ↦ ∀ s ∈ runs, Compatible ℓ m A d' s

/-- **The true logarithm is a candidate of its good samples.** -/
theorem mem_candidates {ℓ m A d : ℕ} {runs : List (ℕ × ℕ)} (hd : d < 2 ^ m)
    (h : ∀ s ∈ runs, Compatible ℓ m A d s) : d ∈ candidates ℓ m A runs :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, h⟩

/-! ## Testing a candidate by factoring -/

/-- The factor test of a candidate: from `S = 2(d' + 2^m + 1)` and `N`, the two roots of
`X² − S·X + N`, kept if they multiply to `N` and neither is `1`. -/
def factorTest (m N d' : ℕ) : Option (ℕ × ℕ) :=
  let S := 2 * (d' + 2 ^ m + 1)
  let r := Nat.sqrt (S ^ 2 - 4 * N)
  let a := (S - r) / 2
  let b := (S + r) / 2
  if a * b = N ∧ 1 < a ∧ 1 < b then some (a, b) else none

/-- **The test accepts only factors.** -/
theorem factorTest_sound {m N d' a b : ℕ} (h : factorTest m N d' = some (a, b)) :
    a * b = N ∧ 1 < a ∧ 1 < b := by
  unfold factorTest at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact hc

/-- **The test accepts the true logarithm.** For `N = pq` with `1 < p ≤ q` and
`p + q = 2(d + 2^m + 1)`, the test of `d` returns `(p, q)`. -/
theorem factorTest_true {m N d p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (hN : N = p * q)
    (hS : 2 * (d + 2 ^ m + 1) = p + q) : factorTest m N d = some (p, q) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hdisc : (2 * (d + 2 ^ m + 1)) ^ 2 - 4 * N = t * t := by
    rw [hS, hN]
    have : (p + (p + t)) ^ 2 = 4 * (p * (p + t)) + t * t := by ring
    omega
  have hr : Nat.sqrt ((2 * (d + 2 ^ m + 1)) ^ 2 - 4 * N) = t := by
    rw [hdisc]; exact Nat.sqrt_eq t
  have ha : (2 * (d + 2 ^ m + 1) - t) / 2 = p := by rw [hS]; omega
  have hb : (2 * (d + 2 ^ m + 1) + t) / 2 = p + t := by rw [hS]; omega
  unfold factorTest
  dsimp only
  rw [hr, ha, hb, ite_eq_left ⟨hN.symm, hp, by omega⟩]

/-! ## Recovery -/

/-- The first candidate the factor test accepts. -/
noncomputable def recover (ℓ m A N : ℕ) (runs : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  (candidates ℓ m A runs).toList.findSome? (factorTest m N)

/-- Whatever `recover` returns is a factorisation. -/
theorem recover_sound {ℓ m A N a b : ℕ} {runs : List (ℕ × ℕ)}
    (h : recover ℓ m A N runs = some (a, b)) : a * b = N ∧ 1 < a ∧ 1 < b := by
  obtain ⟨d', -, hd'⟩ := List.exists_of_findSome?_eq_some h
  exact factorTest_sound hd'

/-- **Good samples give the factors.** From any list of samples good for the true logarithm,
however few, `recover` returns a factorisation of `N`. -/
theorem recover_factors {ℓ m A N d p q : ℕ} {runs : List (ℕ × ℕ)} (hp : 1 < p) (hpq : p ≤ q)
    (hN : N = p * q) (hS : 2 * (d + 2 ^ m + 1) = p + q) (hd : d < 2 ^ m)
    (h : ∀ s ∈ runs, Compatible ℓ m A d s) :
    ∃ a b, recover ℓ m A N runs = some (a, b) ∧ a * b = N ∧ 1 < a ∧ 1 < b := by
  have hmem : d ∈ (candidates ℓ m A runs).toList := Finset.mem_toList.mpr (mem_candidates hd h)
  have hsome : ((candidates ℓ m A runs).toList.findSome? (factorTest m N)).isSome := by
    rw [List.findSome?_isSome_iff]
    exact ⟨d, hmem, by rw [factorTest_true hp hpq hN hS]; rfl⟩
  obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨a, b, hab, recover_sound hab⟩

/-- `recover` over every sublist of `k` samples: the first that returns. -/
noncomputable def recoverAny (ℓ m A N k : ℕ) (runs : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  (runs.sublistsLen k).findSome? (recover ℓ m A N)

/-- Whatever `recoverAny` returns is a factorisation. -/
theorem recoverAny_sound {ℓ m A N k a b : ℕ} {runs : List (ℕ × ℕ)}
    (h : recoverAny ℓ m A N k runs = some (a, b)) : a * b = N ∧ 1 < a ∧ 1 < b := by
  obtain ⟨l, -, hl⟩ := List.exists_of_findSome?_eq_some h
  exact recover_sound hl

/-- **`k` good samples among bad ones give the factors.** A list of runs of which at least `k`
are good for the true logarithm, the others anything, yields a factorisation. -/
theorem recoverAny_factors {ℓ m A N k d p q : ℕ} {runs : List (ℕ × ℕ)} (hp : 1 < p) (hpq : p ≤ q)
    (hN : N = p * q) (hS : 2 * (d + 2 ^ m + 1) = p + q) (hd : d < 2 ^ m)
    (hk : k ≤ (runs.filter fun s ↦ decide (Compatible ℓ m A d s)).length) :
    ∃ a b, recoverAny ℓ m A N k runs = some (a, b) ∧ a * b = N ∧ 1 < a ∧ 1 < b := by
  set good := runs.filter fun s ↦ decide (Compatible ℓ m A d s) with hgood
  have hsub : (good.take k).Sublist runs := (List.take_sublist k good).trans (List.filter_sublist)
  have hlen : (good.take k).length = k := by rw [List.length_take]; omega
  have hmem : good.take k ∈ runs.sublistsLen k := List.mem_sublistsLen.mpr ⟨hsub, hlen⟩
  have hall : ∀ s ∈ good.take k, Compatible ℓ m A d s := by
    intro s hs
    have := (List.mem_filter.mp (List.mem_of_mem_take hs)).2
    simpa using! this
  obtain ⟨a, b, hab, -⟩ := recover_factors (ℓ := ℓ) (A := A) hp hpq hN hS hd hall
  have hsome : ((runs.sublistsLen k).findSome? (recover ℓ m A N)).isSome := by
    rw [List.findSome?_isSome_iff]
    exact ⟨_, hmem, by rw [hab]; rfl⟩
  obtain ⟨⟨a', b'⟩, hab'⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨a', b', hab', recoverAny_sound hab'⟩

/-! ## The classical cost, as a named premise -/

/-- **Ekerå's enumeration, the published classical claim** (DCC 2020, Sect. 4-6): at `k` samples,
good samples leave at most `B` candidates, listed by a procedure polynomial in `m`. A premise, used
only by `recover_within`; correctness (`recover_factors`) does not rest on it. -/
structure EkeraEnumeration (ℓ m A k B : ℕ) where
  /-- the lattice enumeration -/
  enum : List (ℕ × ℕ) → List ℕ
  /-- it lists every candidate -/
  lists : ∀ runs : List (ℕ × ℕ), runs.length = k → ∀ d' ∈ candidates ℓ m A runs, d' ∈ enum runs
  /-- and few, on samples good for a logarithm below `2^m` -/
  few : ∀ (runs : List (ℕ × ℕ)) (d : ℕ), runs.length = k → d < 2 ^ m →
    (∀ s ∈ runs, Compatible ℓ m A d s) → (enum runs).length ≤ B

/-- **With the enumeration, `k` good samples give the factors within `B` tests**: at most `B`
listed candidates, one of which the factor test accepts. -/
theorem recover_within {ℓ m A k B N d p q : ℕ} (E : EkeraEnumeration ℓ m A k B)
    {runs : List (ℕ × ℕ)} (hk : runs.length = k) (hp : 1 < p) (hpq : p ≤ q) (hN : N = p * q)
    (hS : 2 * (d + 2 ^ m + 1) = p + q) (hd : d < 2 ^ m) (h : ∀ s ∈ runs, Compatible ℓ m A d s) :
    (E.enum runs).length ≤ B ∧ ∃ d' ∈ E.enum runs, factorTest m N d' = some (p, q) :=
  ⟨E.few runs d hk hd h, d, E.lists runs hk d (mem_candidates hd h),
    factorTest_true hp hpq hN hS⟩

#verify_clean compatible_of_recoverable
#verify_clean mem_candidates
#verify_clean factorTest_sound
#verify_clean factorTest_true
#verify_clean recover_sound
#verify_clean recover_factors
#verify_clean recoverAny_sound
#verify_clean recoverAny_factors
#verify_clean recover_within

end FormalRV.Shor.EkeraHastad.MultiRun
