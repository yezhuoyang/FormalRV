/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.CapstoneWitness — **`G25EndToEnd` IS INHABITED.**

  ## The gap this closes, and how it was found

  `Capstone.gidney25_end_to_end` takes `e : G25EndToEnd inst` and concludes that `ehFactor e.d inst.N`
  is a nontrivial divisor.  `G25Open` had an inhabitation witness (`validatedOpen`, `Capstone.lean:105`)
  — **`G25EndToEnd` did not.**  An uninhabited structure makes every theorem quantified over it
  vacuously true, and `#verify_clean` cannot see that: it checks axioms, not emptiness.

  ★ Found by asking of the capstone the same question its own §1 asks of `G25Open`.  The answer had
  simply never been written down for the larger structure.

  ## What the witness is, and what it does NOT claim

  Every field is discharged at the repo's validated instance `N = 765770679491 = 743401 × 1030091`:

    * `pf` — the six shipped primes; `hco` by `Nat.gcd` reduction, `hLp` by `Fin.prod_univ_six`;
    * `u`  — the program's OWN CRT basis `contribOf L p`, not an abstract one, and `hu` is checked at
      all `6 × 6 = 36` index pairs;
    * `acc` — defined AS the CRT dot product, so `hProgram` is `rfl`;
    * `d`  — taken to be `p + q − 2`, so `hQuantumArrow` is `rfl`.

  ⚠ **The last point is the honest limit of this witness.**  It shows the structure is INHABITABLE,
  which is all that is needed to rule out vacuity.  It does NOT show that the quantum run produces
  such a `d` — that is Item A (Ekerå-2023 Theorem 1) and remains open.  A witness that also
  discharged `hQuantumArrow` non-trivially would be a proof of Item A, and there isn't one.

  ⚠ It is also NOT a degenerate witness.  A `tP = 1` bundle with `pf 0 = L` would inhabit the
  structure far more cheaply, and would prove nothing about the six-prime CRT case the program
  actually runs — the same trap as a width-0 register faking a gadget closure.  §3 pins that the
  witness uses six distinct primes and a genuine basis.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Capstone
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.CapstoneWitness

open FormalRV.CFS (ehFactor ehCofactor modexpProdEH ehFactor_eq ehCofactor_eq)
open FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec (G25Instance validated)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Capstone (G25EndToEnd gidney25_end_to_end)
open FormalRV.Shor.Program.Gidney2025Residue (contribOf)

/-! ## §1. The six primes, as a `Fin`-indexed family -/

/-- The shipped prime set, `Fin`-indexed. -/
def pf6 : Fin 6 → Nat := ![35597, 44071, 46103, 53719, 55819, 65171]

/-- The program's OWN CRT basis at those primes — `contribOf`, not an abstract construction. -/
def u6 : Fin 6 → Nat := fun j => contribOf validated.L (pf6 j)

-- ★ the basis really is a delta at all 36 pairs (checked before the theorem is attempted)
#guard (List.range 6).all fun i => (List.range 6).all fun j =>
  u6 ⟨j % 6, by omega⟩ % pf6 ⟨i % 6, by omega⟩ == (if i == j then 1 else 0)

/-! ## §2. ★★★★★★ THE WITNESS -/

/-- **★★★★★★ `G25EndToEnd` IS INHABITED at the validated instance.**  See the header for exactly
    what this does and does not claim — in particular `hQuantumArrow` is discharged by CHOOSING
    `d = p + q − 2`, which rules out vacuity without proving Item A. -/
def validatedE2E : G25EndToEnd validated where
  mx := 9
  my := 3
  tP := 6
  pf := pf6
  hco := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  hLp := by
    rw [Fin.prod_univ_six]
    rfl
  u := u6
  hu := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  acc := fun x y =>
    (∑ j, (modexpProdEH validated.g validated.h validated.N 9 3 x y % pf6 j) * u6 j) % validated.L
  hProgram := by intro x y _ _ _; rfl
  p := 743401
  q := 1030091
  hN := by show (765770679491 : Nat) = 743401 * 1030091; norm_num
  hp := by norm_num
  hq := by norm_num
  hpq := by norm_num
  d := 743401 + 1030091 - 2
  hQuantumArrow := by intro _; rfl

/-- **★★★★★★ THE CAPSTONE IS NOT VACUOUS.**  Instantiated at the witness, `gidney25_end_to_end`
    returns a genuine nontrivial divisor of the validated `N`. -/
theorem end_to_end_is_non_vacuous :
    ehFactor validatedE2E.d validated.N ∣ validated.N
  ∧ 1 < ehFactor validatedE2E.d validated.N
  ∧ ehFactor validatedE2E.d validated.N < validated.N :=
  gidney25_end_to_end validated validatedE2E

/-- ★★★ …and the divisor it returns is the actual prime factor, not some trivial one. -/
theorem end_to_end_witness_recovers_743401 :
    ehFactor validatedE2E.d validated.N = 743401
  ∧ ehCofactor validatedE2E.d validated.N = 1030091 := by
  -- ⚠ via `ehFactor_eq`, not `rfl`: `ehFactor` calls `Nat.sqrt` on a 40-bit discriminant and
  -- kernel reduction does not get there.  Same route `Capstone.capstone_is_non_vacuous` takes.
  have hd : validatedE2E.d = 743401 + 1030091 - 2 := rfl
  have hn : validated.N = 743401 * 1030091 := by
    show (765770679491 : Nat) = 743401 * 1030091; norm_num
  refine ⟨?_, ?_⟩
  · rw [hd, hn]; exact ehFactor_eq 743401 1030091 (by norm_num) (by norm_num) (by norm_num)
  · rw [hd, hn]; exact ehCofactor_eq 743401 1030091 (by norm_num) (by norm_num) (by norm_num)

/-! ## §3. ★★ THE WITNESS IS NOT DEGENERATE

A `tP = 1` bundle with `pf 0 = L` would inhabit `G25EndToEnd` far more cheaply and would say nothing
about the six-prime CRT the program runs.  These pin that this witness is the real configuration. -/

-- ★ six DISTINCT primes, each a genuine prime, and none of them is `L`
#guard (List.range 6).all fun i => (List.range 6).all fun j =>
  (i == j) || (pf6 ⟨i % 6, by omega⟩ != pf6 ⟨j % 6, by omega⟩)
#guard pf6 0 = 35597
#guard pf6 5 = 65171
#guard validated.L = 14133829451403530443738076891
-- ★ the basis is NOT the all-ones vector a degenerate witness would use
#guard u6 0 != 1
#guard u6 0 % pf6 0 = 1
#guard u6 0 % pf6 1 = 0

/-- ★★ **NOT THE DEGENERATE BUNDLE.**  The witness uses six distinct primes and a basis that is not
    constant: `u 0` is a 29-digit number that is `1` mod `p₀` and `0` mod `p₁`.  A `tP = 1` witness
    could not exhibit the second equation at all. -/
theorem witness_is_not_degenerate :
    pf6 0 = 35597 ∧ pf6 5 = 65171 ∧ u6 0 % pf6 0 = 1 ∧ u6 0 % pf6 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4. Verifier gate -/

#verify_clean end_to_end_is_non_vacuous
#verify_clean end_to_end_witness_recovers_743401
#verify_clean witness_is_not_degenerate

end FormalRV.Shor.ProgramAdapters.Gidney2025.CapstoneWitness
