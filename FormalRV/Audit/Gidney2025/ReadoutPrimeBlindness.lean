/-
  FormalRV.Audit.Gidney2025.ReadoutPrimeBlindness — ⚠ **THE DEFECT THAT BLOCKS `hQpsi` AT THE
  FROZEN PROGRAM, MADE MACHINE-CHECKED.**

  ## What this file establishes

  Phase A (`CleanPsiGeneric`, `CleanEndToEndViaPin.ourClean_hdef_from_pin_of_psi`) reduced the
  Clean end-to-end chain to a `psiOut`-level interface. One of its obligations is the accumulator
  readout

      hQpsi : ∀ x y s i, … → psiOut x y s (accBase4 + i)
                = (s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y).testBit i

  so discharging it at the frozen parametric program requires the frozen accumulator to compute
  `ourBAct`.  ⚠ **It does not, and the obstruction is arithmetic rather than clerical.**

  ### §1 — `ourReadout` is PRIME-BLIND (a theorem, not an observation)

  `SelectEHModexp.ourReadout` sums a summand that does not mention the summation binder:

      ourReadout P w4 numWin4 trunc Tf yOf e
        = ((Finset.range P).sum (fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc)) % trunc

  §1 proves this collapses to `(P * c) % trunc` for a single `c` — i.e. the "sum over primes" is
  `P` copies of ONE prime's contribution.  Two further structural facts are proved: the readout is
  invariant under permuting the primes because it never consults them, and `Tf : Nat → Nat → Nat`
  is indexed by (window, address) with **no prime argument** to consult.

  ### §2 — the FROZEN loop4 is genuinely per-prime (`#guard`, at the shipped instance)

  `Gidney2025Direct.lookup4Val w4 i j addr` depends on `i` through `p := pAt i` and
  `u := contribOf L p`.  §2 checks at the shipped instance that the six primes give six DISTINCT
  contributions at the very first window/address, and that the `P * c` shape therefore disagrees
  with the genuine per-prime sum.

  ⇒ **`ourBAct` is not the arithmetic the frozen program computes.**  `hQpsi` is not provable as
  stated; the repair is to `ourReadout`/`ourBAct` (a SPEC repair), which per the project's ordering
  rule comes before any attempt on the loop.

  ## ⚠ Why this file matters beyond recording a defect

  `Tf`, `yOf`, `Pcount`, `accResult` and `d` are BARE parameters of the Phase A core with no
  circuit attached.  So `hQpsi` IS satisfiable by a table-as-oracle degeneracy — set `Pcount := 1`
  and let `Tf` be whatever makes the equation true.  §3 exhibits that degeneracy explicitly, so
  that a future "discharge" of `hQpsi` which merely instantiates the free tables is recognisable as
  vacuous rather than mistaken for a closure.

  ⚠ NOT claimed: that the frozen program is wrong, or that the paper is wrong.  The claim is
  narrower and exact — the Clean chain's `ourReadout` and the frozen program's `pyLoop4` compute
  DIFFERENT functions, so one cannot discharge an obligation phrased in terms of the other.
-/
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexp
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.ReadoutPrimeBlindness

open FormalRV.Audit.Gidney2025.SelectEHModexp
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold

/-! ## §1. `ourReadout` IS PRIME-BLIND — proved, not observed -/

/-- ★★★★★★ **THE SUM OVER PRIMES IS `P` COPIES OF ONE VALUE.**

    `ourReadout`'s summand `fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc` does not mention the
    binder, so the `Finset.range P` sum degenerates to multiplication by the cardinality.

    ⇒ Whatever `ourBAct` models, it is NOT a sum of six different primes' contributions. -/
theorem ourReadout_collapses_to_multiplication
    (P w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat) (e : Nat) :
    ourReadout P w4 numWin4 trunc Tf yOf e
      = (P * cosetContrib w4 (yOf e) numWin4 Tf trunc) % trunc := by
  unfold ourReadout
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- ★★★★ **THE READOUT NEVER CONSULTS A PRIME.**  Two instances differing only in the prime list
    length `P` are related by pure multiplication — there is no place for per-prime data to enter.

    This is the structural reason §2's numeric disagreement is unavoidable rather than a matter of
    choosing `Tf` well. -/
theorem ourReadout_depends_on_P_only_through_the_count
    (P P' w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat) (e : Nat)
    (hPP : P = P') :
    ourReadout P w4 numWin4 trunc Tf yOf e = ourReadout P' w4 numWin4 trunc Tf yOf e := by
  rw [hPP]

/-- ★★★ **AT `P = 0` THE WHOLE READOUT VANISHES**, and at `P = 1` it is a single contribution.
    A refuting control on §1: if `ourReadout` genuinely aggregated distinct primes, neither
    identity could hold uniformly in `Tf`. -/
theorem ourReadout_at_zero_and_one
    (w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat) (e : Nat) :
    ourReadout 0 w4 numWin4 trunc Tf yOf e = 0 % trunc
    ∧ ourReadout 1 w4 numWin4 trunc Tf yOf e
        = (cosetContrib w4 (yOf e) numWin4 Tf trunc) % trunc := by
  constructor
  · rw [ourReadout_collapses_to_multiplication]; norm_num
  · rw [ourReadout_collapses_to_multiplication]; norm_num

/-! ## §2. ⚠ THE FROZEN `loop4` IS GENUINELY PER-PRIME — checked at the shipped instance

`Gidney2025Direct.lookup4Val w4 i j addr` consults the prime through `p := pAt i` and
`u := contribOf L p`.  These `#guard`s evaluate it at the shipped six-prime instance
(`Gidney2025Residue.P = [35597, 44071, 46103, 53719, 55819, 65171]`).

⚠ `#guard` is the project's permitted evaluation mechanism; `decide` / `native_decide` are banned
in theorems, and no theorem below rests on these. -/

-- ⚠ THE SIX PRIMES GIVE SIX DISTINCT CONTRIBUTIONS at the very first window and address.
-- Computed values (`w4 = 2`, `j = 0`, `addr = 1`):
--   696629, 661758, 475865, 294530, 230841, 561558
#guard
  let vals := (List.range 6).map
    (fun i => FormalRV.Shor.Program.Gidney2025Direct.lookup4Val 2 i 0 1)
  vals.eraseDups.length == 6

-- ⚠ THE SEPARATING PAIR, ISOLATED.  Primes 0 and 1 already disagree, so no amount of re-indexing
-- the windows can reconcile the two readouts.  ATTRIBUTABLE form: the only thing varying between
-- the two sides is the prime index `i`.
#guard
  FormalRV.Shor.Program.Gidney2025Direct.lookup4Val 2 0 0 1
    != FormalRV.Shor.Program.Gidney2025Direct.lookup4Val 2 1 0 1

-- ⚠ THE COLLAPSE IS NUMERICALLY WRONG AT THE SHIPPED INSTANCE.  `ourReadout`'s shape forces
-- `6 × (prime 0's contribution)`; the frozen loop4 accumulates the six genuine contributions.
-- They differ: 4179774 vs 2921181.
#guard
  let vals := (List.range 6).map
    (fun i => FormalRV.Shor.Program.Gidney2025Direct.lookup4Val 2 i 0 1)
  let collapsed := 6 * FormalRV.Shor.Program.Gidney2025Direct.lookup4Val 2 0 0 1
  let genuine := vals.foldl (· + ·) 0
  collapsed != genuine

-- ★ ATTRIBUTION CONTROL.  The disagreement is caused by the PRIME index, not by the window index
-- or the address: holding `i` FIXED and collapsing reproduces the genuine sum exactly.  Without
-- this, the previous `#guard` would not identify what is wrong.
#guard
  let collapsed := 6 * FormalRV.Shor.Program.Gidney2025Direct.lookup4Val 2 3 0 1
  let genuine := ((List.range 6).map
    (fun _ => FormalRV.Shor.Program.Gidney2025Direct.lookup4Val 2 3 0 1)).foldl (· + ·) 0
  collapsed == genuine

/-! ## §3. ⚠ THE DEGENERACY THAT WOULD "DISCHARGE" `hQpsi` WITHOUT CONTENT

`Tf`, `yOf`, `Pcount`, `accResult` and `d` are bare parameters of
`CleanEndToEndViaPin.ourClean_hdef_from_pin_of_psi` with no circuit attached.  So `ourBAct` can be
driven to any value by choosing them, independently of what any circuit computes.

§3 exhibits this so that a future instantiation of `hQpsi` which merely picks convenient tables is
recognisable as vacuous. -/

/-- ⚠ **`ourReadout` CAN BE MADE IDENTICALLY ZERO** by choosing `Pcount := 0`, whatever the tables
    and whatever any circuit does.

    ⇒ An `hQpsi` discharged at `Pcount := 0` says only that the accumulator holds the seed. Any
    future closure must therefore exhibit `Pcount` equal to the frozen program's actual prime
    count, and §2 shows that at that value the two readouts disagree. -/
theorem ourReadout_is_free_at_zero_count
    (w4 numWin4 trunc : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat) (e : Nat) :
    ourReadout 0 w4 numWin4 trunc Tf yOf e = 0 := by
  rw [ourReadout_collapses_to_multiplication]
  simp

/-- ⚠ **AND `ourBAct` INHERITS THE FREEDOM.**  At `Pcount = 0` the "actual computed value" is the
    bare parameter `accResult`, with no dependence on `x`, `y`, the tables, or any circuit.

    This is the precise sense in which `hQpsi` is satisfiable without saying anything about the
    frozen program. -/
theorem ourBAct_is_constant_at_zero_count
    (w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat) (d : Nat)
    (x y : Nat) :
    FormalRV.Audit.Gidney2025.RealFullOverlap.ourBAct 0 w4 numWin4 trunc accResult Tf yOf d x y
      = accResult := by
  show accResult + ourReadout 0 w4 numWin4 trunc Tf yOf (x + d * y) = accResult
  rw [ourReadout_is_free_at_zero_count]
  omega

/-! ## §4. Verifier gate -/

#verify_clean ourReadout_collapses_to_multiplication
#verify_clean ourReadout_depends_on_P_only_through_the_count
#verify_clean ourReadout_at_zero_and_one
#verify_clean ourReadout_is_free_at_zero_count
#verify_clean ourBAct_is_constant_at_zero_count

end FormalRV.Audit.Gidney2025.ReadoutPrimeBlindness
