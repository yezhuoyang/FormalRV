/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec — **LAYER I of the Gidney-2025
  specification: the ARITHMETIC INSTANCE.**

  ## Why this file exists

  `Gidney2025/Program/Spec.lean` is 3767 lines, 12 structures and 8 `Valid` predicates, and **every
  clause of every one of them is layout** — `base`, `count`, `stride`, `Disj`, `hi`, `span`,
  `footprint`, `window`.  It never mentions `N`, the prime set `P`, the generator `g`, the
  truncation `t`, or any computed value.  (Its `mem_residue` / `not_mem_both_of_residue` /
  `keystoneFlag_residue` are about `w % r.stride`, a WIRE-INDEX residue.  The word collides.)

  ⇒ **The existing spec says where the registers sit; it never says what the circuit computes.**

  The 2026-08-03 directive was to lift the load-bearing classical arithmetic INTO the spec, ahead of
  any proof.  Doing so immediately exposed a live defect that every existing guard is blind to (§3).

  ## What Layer I fixes

  It names the arithmetic instance and its obligations as FIELDS, so a downstream claim cannot be
  stated without them.  Two of the fields did not previously exist anywhere in the repo:

    * `hMfits`  — the accumulator must be wide enough to hold the truncated modulus `N >>> t`;
    * `hDeltaL` — Gidney's **Assumption 1**, carried explicitly rather than assumed silently.

  ## Anti-vacuity, in the same increment (`validate-core-objects-before-building`)

  §2 exhibits a witness at the repo's own validated instance, and §4 exhibits the paper's own
  negative control — a prime set that satisfies every STRUCTURAL clause and fails `hDeltaL`.  A
  structure nothing satisfies blocks defects by blocking everything; a structure everything
  satisfies blocks nothing.  Both directions are pinned.
-/
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Shor.Program.Gidney2025Residue

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec

open FormalRV.Shor.Program.Gidney2025Residue (bitLen powMod devNum approxModexp contribOf)

/-! ## §1. The instance spec -/

/-- **LAYER I — the arithmetic instance of the Gidney-2025 algorithm.**

    Pure number theory: no circuit, no layout, no wires.  Every field is an obligation that the
    downstream chain genuinely consumes, and every one of them was previously either implicit in a
    `#guard` or absent altogether. -/
structure G25Instance where
  /-- the modulus to factor -/
  N : Nat
  /-- the base; Ekerå–Håstad's second base is `h = g^(N−1) mod N` -/
  g : Nat
  /-- the accumulator's value width -/
  f : Nat
  /-- the truncation shift -/
  t : Nat
  /-- the residue-number-system prime set -/
  P : List Nat
  hN      : 2 ≤ N
  hPrime  : ∀ p ∈ P, Nat.Prime p
  hCop    : P.Pairwise Nat.Coprime
  /-- the truncation is tied to the modulus and the accumulator width -/
  ht      : t = bitLen N - f
  /-- eq:bound-L — the no-wraparound budget the CRT reconstruction needs -/
  hL2     : N ^ 2 ≤ P.prod
  /-- **Gidney's ASSUMPTION 1**, carried explicitly: the RNS modulus is close to a multiple of `N`.
      This is the criterion the paper's prime search exists to meet, and §4 proves it is
      load-bearing rather than decorative. -/
  hDeltaL : P.prod % N < N >>> f
  /-- ⚠ **NEW (defect D1).** The accumulator must be able to HOLD the truncated modulus.  Nothing in
      the repo stated this, and `smallD` violates it. -/
  hMfits  : N >>> t ≤ 2 ^ f

namespace G25Instance

/-- `L = ∏ P` — the RNS modulus. -/
def L (c : G25Instance) : Nat := c.P.prod

/-- `M = N >>> t` — the truncated modulus the accumulator works in.  ★ THIS is the modulus the
    loop4 constants are reduced by, and therefore the one the accumulator must use. -/
def M (c : G25Instance) : Nat := c.N >>> c.t

/-- Ekerå–Håstad's second base. -/
def h (c : G25Instance) : Nat := powMod c.g (c.N - 1) c.N

theorem L_pos (c : G25Instance) (hP : ∀ p ∈ c.P, 0 < p) : 0 < c.L :=
  List.prod_pos hP

end G25Instance

/-! ## §2. ★ THE WITNESS — the repo's own validated instance -/

open FormalRV.Shor.Program.Gidney2025Residue in
/-- The validated instance of `Gidney2025Residue.lean:118-125`: a 40-bit `N`, six 16-bit primes,
    `f = 20`.  Every field discharged; no `decide` in tactic position. -/
def validated : G25Instance where
  N := 765770679491
  g := 2
  f := 20
  t := 20
  P := [35597, 44071, 46103, 53719, 55819, 65171]
  hN      := by norm_num
  hPrime  := by
    intro p hp
    fin_cases hp <;> norm_num
  hCop    := by
    unfold Nat.Coprime
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)))))
      <;> intro b hb <;> fin_cases hb <;> rfl
  ht      := by rfl
  hL2     := by norm_num
  hDeltaL := by norm_num [Nat.shiftRight_eq_div_pow]
  hMfits  := by norm_num [Nat.shiftRight_eq_div_pow]

/-- ★ The witness's derived quantities, pinned so a later edit cannot drift them silently. -/
theorem validated_numbers :
    validated.L = 14133829451403530443738076891 ∧
    validated.M = 730295 ∧
    validated.N >>> validated.f = 730295 := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-! ## §3. ⚠⚠ DEFECT D1 — PINNED AS A THEOREM

`lookup4Val` (`Gidney2025Direct.lean:560-569`) HARDWIRES this instance and reduces every loop4
constant modulo `M = N >>> t`.  The circuit then ACCUMULATES modulo the environment variable
`trunc` (`lookup4`/`biasTo` :571, `pyLoop4` :2196).  For the paper's arithmetic those must be the
same modulus.

**In neither shipped environment are they.**  `smallD` (:1620) has `trunc = 733`; `rsaD` (:1720)
has `trunc = 2^33 − 5`; `M = 730295`.

⚠ Why no existing guard catches it: the end-to-end `#guard` (:3005) compares the circuit against
`pyApproxModexp`, which accumulates mod `trunc` TOO.  The oracle restates the input.

Measured cost (`.recycle_design/validate_g25_frozen_weld.py` §F): at `Q = M` the deviation from
`g^e mod N` is 8 / 1048451 / 4189391 for `g = 2 / 5 / 17`, all within the paper's allowance
210325198; at the shipped `Q = 733` it is 476053496 / 442498947 / 629140687, all OUTSIDE. -/

/-- The instance's truncated modulus, by kernel reduction. -/
theorem instance_modulus_is_730295 : validated.M = 730295 := by rfl

/-- ⚠ **`smallD`'s accumulator modulus is NOT the instance's.** -/
theorem smallD_trunc_is_not_the_instance_modulus : (733 : Nat) ≠ validated.M := by
  rw [instance_modulus_is_730295]; omega

/-- ⚠ **`rsaD`'s accumulator modulus is NOT the instance's either.** -/
theorem rsaD_trunc_is_not_the_instance_modulus : (2 ^ 33 - 5 : Nat) ≠ validated.M := by
  rw [instance_modulus_is_730295]; norm_num

/-- ⚠⚠ **AND `smallD` CANNOT BE REPAIRED BY CHOOSING A DIFFERENT `trunc`.**  Its `f = 10` gives an
    `f+1 = 11`-bit accumulator, which cannot hold `M = 730295` (a 20-bit number) at all.  So
    `hMfits` is violated at `smallD` for structural reasons, not by a bad constant.

    ⇒ The end-to-end `#guard` at `Gidney2025Direct.lean:3005` exercises the PLUMBING of the frozen
    program at a toy modulus.  It does not exercise this instance's arithmetic, and cannot. -/
theorem smallD_cannot_represent_the_instance_modulus :
    ¬ (validated.M ≤ 2 ^ 10) := by
  rw [instance_modulus_is_730295]; norm_num

/-- ★ ...and the obligation is not vacuous: the validated instance's own `f = 20` DOES satisfy it,
    so `hMfits` discriminates between `smallD` and a correct environment rather than always
    failing. -/
theorem hMfits_discriminates : validated.M ≤ 2 ^ validated.f ∧ ¬ (validated.M ≤ 2 ^ 10) :=
  ⟨validated.hMfits, smallD_cannot_represent_the_instance_modulus⟩

/-! ## §4. ★★ NEGATIVE CONTROL — Assumption 1 is load-bearing

`Gidney2025Residue.lean:202` replaces one prime, `35597 → 35603`.  `L` is still squarefree, still
`≥ N²`, still a product of 16-bit primes — every STRUCTURAL clause of `G25Instance` still holds.
Only `hDeltaL` fails.  This is what makes §2 evidence rather than coincidence. -/

/-- The perturbed prime set still satisfies the structural budget `N² ≤ L`. -/
theorem badPrimes_still_satisfy_the_structural_clause :
    (765770679491 : Nat) ^ 2 ≤ ([35603, 44071, 46103, 53719, 55819, 65171] : List Nat).prod := by
  norm_num

/-- ⚠ ...**but it FAILS `hDeltaL`** — the one clause the paper's prime search exists to meet.
    ⇒ No `G25Instance` can be built on it, which is exactly the intended behaviour. -/
theorem badPrimes_violate_assumption_one :
    ¬ (([35603, 44071, 46103, 53719, 55819, 65171] : List Nat).prod % 765770679491
        < 765770679491 >>> 20) := by
  norm_num [Nat.shiftRight_eq_div_pow]

/-! ## §5. Verifier gate -/

#verify_clean G25Instance.L_pos
#verify_clean validated_numbers
#verify_clean instance_modulus_is_730295
#verify_clean smallD_trunc_is_not_the_instance_modulus
#verify_clean rsaD_trunc_is_not_the_instance_modulus
#verify_clean smallD_cannot_represent_the_instance_modulus
#verify_clean hMfits_discriminates
#verify_clean badPrimes_still_satisfy_the_structural_clause
#verify_clean badPrimes_violate_assumption_one

end FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec
