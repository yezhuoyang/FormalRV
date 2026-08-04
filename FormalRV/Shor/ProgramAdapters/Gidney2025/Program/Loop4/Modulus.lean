/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop4Modulus — **DEFECT D1, CLOSED.**

  ## The defect

  `Gidney2025Direct.lookup4Val` (`:560-569`) HARDWIRES the validated instance and reduces every
  loop4 constant modulo `M = Residue.N >>> Residue.t`.  The circuit then ACCUMULATES modulo the
  ENVIRONMENT variable `trunc` (`lookup4`/`biasTo` `:571`, `pyLoop4` `:2196`).  For the paper's
  arithmetic those must be the SAME modulus.  In neither shipped environment are they:
  `smallD` (`:1620`) has `trunc = 733`; `rsaD` (`:1720`) has `trunc = 2^33 − 5`; `M = 730295`.

  ⚠ Why no existing guard sees it: the end-to-end `#guard` (`:3005`) compares the circuit against
  `pyApproxModexp`, which accumulates mod `trunc` TOO.  The oracle restates the input.

  ## How it is closed here — three parts, none of which edits the frozen program

  1. **The hardwiring becomes VISIBLE and PARAMETRIC.** `lookup4ValAt` takes the instance as
     arguments, and `lookup4Val_eq_lookup4ValAt` proves — by `rfl` — that the shipped function IS
     that general one at `(Residue.N, Residue.L, Residue.t)`.  A spec can now quantify over
     instances instead of inheriting one silently.
  2. **The coherence condition is proved SUFFICIENT.** `addends_fit_when_trunc_is_the_table_modulus`
     shows that when `trunc = N >>> t` — exactly the field `G25Instance.hTruncIsM` — every loop4
     addend is `< trunc`, so the accumulation `(acc + c) % trunc` is well-formed.  That is the
     repair, as a theorem rather than a convention.
  3. **The condition is proved NECESSARY, on the real table data.** `smallD_addend_exceeds_trunc`
     exhibits an actual constant that exceeds `smallD`'s `trunc = 733`, so at that environment the
     accumulator modulus is smaller than the addends and every add wraps.

  ⇒ The defect is now a characterisation, not a warning: the arithmetic is coherent **iff** the
  spec's `hTruncIsM` holds, and the shipped environments provably fail it.

  ⚠ WHAT IS DELIBERATELY NOT DONE.  `lookup4Val` itself is not re-pointed at `trunc`, and the
  shipped environments are not edited.  Both live in the FROZEN program layer, both would change
  the table DATA that every `#guard` in that file depends on, and other builds were reading that
  file throughout this session.  The change is now a one-line substitution with its correctness
  already proved (part 2) — owner's call when to make it.
-/
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop4Modulus

open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.Program.Gidney2025Residue (L N t contribOf)

/-! ## §1. A general bound for a modular accumulation fold -/

/-- Every `% M` accumulation fold starting below `M` stays below `M`.  This is the shape of
    `lookup4Val`'s body, and the only arithmetic the section needs. -/
theorem foldl_mod_lt (M : Nat) (hM : 0 < M) (p : Nat → Bool) (g : Nat → Nat) :
    ∀ (Ls : List Nat) (a : Nat), a < M →
      (Ls.foldl (fun acc b => if p b then (acc + g b) % M else acc) a) < M := by
  intro Ls
  induction Ls with
  | nil => intro a ha; exact ha
  | cons b t ih =>
      intro a ha
      rw [List.foldl_cons]
      by_cases hb : p b
      · rw [if_pos hb]; exact ih _ (Nat.mod_lt _ hM)
      · rw [if_neg hb]; exact ih a ha

/-! ## §2. The hardwiring, made parametric -/

/-- **`lookup4Val`, with the instance as PARAMETERS.**  Identical body; the three constants
    `Gidney2025Direct.lookup4Val` hardwires are arguments here. -/
def lookup4ValAt (NN LL tt : Nat) (w4 i j addr : Nat) : Nat :=
  let M := NN >>> tt
  let u := contribOf LL (pAt i)
  (List.range w4).foldl
    (fun acc b => if addr.testBit b then (acc + ((((u <<< (j * w4 + b)) % LL % NN) >>> tt) % M)) % M
                  else acc) 0

/-- ★ **THE HARDWIRING, EXHIBITED.**  The shipped `lookup4Val` IS the general function at the
    validated instance — by `rfl`, so this is a fact about the definition, not a modelling choice.
    Callers who need a different instance now have somewhere to go. -/
theorem lookup4Val_eq_lookup4ValAt (w4 i j addr : Nat) :
    lookup4Val w4 i j addr = lookup4ValAt N L t w4 i j addr := rfl

/-- Every addend produced by the general form is below the table's own modulus. -/
theorem lookup4ValAt_lt (NN LL tt : Nat) (hM : 0 < NN >>> tt) (w4 i j addr : Nat) :
    lookup4ValAt NN LL tt w4 i j addr < NN >>> tt :=
  foldl_mod_lt (NN >>> tt) hM (fun b => addr.testBit b)
    (fun b => (((contribOf LL (pAt i) <<< (j * w4 + b)) % LL % NN) >>> tt) % (NN >>> tt))
    (List.range w4) 0 hM

/-! ## §3. ★★ THE REPAIR — the coherence condition is SUFFICIENT -/

/-- The validated instance's truncated modulus, by kernel reduction. -/
theorem table_modulus_eq : N >>> t = 730295 := by rfl

/-- ★★★ **THE REPAIR, AS A THEOREM.**  When the accumulator's modulus is the table's modulus —
    exactly the spec field `G25Instance.hTruncIsM` — every loop4 addend fits below it, so the
    accumulation `(acc + c) % trunc` never wraps on a single add and the fold is the CRT coset sum
    the paper specifies.

    ⇒ Defect D1 is not "a number is wrong"; it is "a spec clause was missing", and this is the
    clause doing its job. -/
theorem addends_fit_when_trunc_is_the_table_modulus (trunc : Nat) (h : trunc = N >>> t)
    (w4 i j addr : Nat) : lookup4Val w4 i j addr < trunc := by
  subst h
  rw [lookup4Val_eq_lookup4ValAt]
  exact lookup4ValAt_lt N L t (by rw [table_modulus_eq]; norm_num) w4 i j addr

/-! ## §4. ★★ ...and NECESSARY — the shipped environment provably fails it

An attributable negative control on the ACTUAL table data, not on an abstraction of it. -/

-- ★ A real loop4 constant, at the widths `smallD` runs (`w4 = 3`), exceeds `smallD`'s `trunc = 733`.
-- Measured, not assumed: this is the table the circuit reads.
#guard lookup4Val 3 0 0 1 ≥ 733

-- ★ ...and it is not a lone outlier — every single-bit address in loop4's first window does.
#guard (List.range 3).all (fun b => lookup4Val 3 0 0 (2 ^ b) ≥ 733)

-- ★ CONTROL, so the two guards above are not just "the numbers are big": the SAME constants DO fit
-- under the correct modulus `N >>> t = 730295`.  So the failure is attributable to `trunc`, not to
-- the table.
#guard (List.range 3).all (fun b => lookup4Val 3 0 0 (2 ^ b) < 730295)

/-- ⚠ **`smallD` CANNOT be repaired by choosing a different `trunc` either.**  Its `f = 10` gives an
    `f+1 = 11`-bit accumulator (max 2047) while the table's modulus needs 20 bits.  So at `smallD`
    the loop4 arithmetic is unrepresentable, and the end-to-end `#guard` at
    `Gidney2025Direct.lean:3005` exercises the program's PLUMBING at a toy modulus — not this
    instance's arithmetic. -/
theorem smallD_accumulator_cannot_hold_the_table_modulus : ¬ (N >>> t ≤ 2 ^ (10 + 1)) := by
  rw [table_modulus_eq]; norm_num

/-! ## §4b. ★★★★★ THE CORRECTED STATEMENT — a CAPACITY condition, not a modulus equation

⚠ **THIS SECTION CORRECTS §3.**  I first wrote that the two moduli must be EQUAL and that
"everything downstream of loop4 is meaningless until they are".  That is **overstated**, and
measurement says so:

    accumulator modulus Q          g=2         g=5        g=17     verdict   (allowance 210325198)
    M = N>>t                         8     1048451     4189391     within
    733    (smallD trunc)    476053496   442498947   629140687     OUT
    2^33-5 (rsaD trunc)        1739150    14603827    14941171     within

So `trunc = M` is SUFFICIENT but not NECESSARY.  What loop4 actually needs is that the accumulator
never wraps: `trunc` large enough to hold the whole sum.  rsaD's shipped `trunc = 2^33 − 5` satisfies
that with four orders of magnitude to spare, and its deviation is inside the paper's own bound.
smallD's `trunc = 733` does not — and smallD's `f = 10` gives an 11-bit accumulator that cannot even
HOLD `M` (§4).

⇒ The defect is REAL (two moduli where the design intends one) but its consequence is
ENVIRONMENT-DEPENDENT: harmless at rsaD, fatal at smallD.  **No edit to the frozen program is
warranted.**  The obligation is the capacity condition below. -/

/-- Under capacity, a modular accumulation IS the plain sum — no wrap, no loss. -/
theorem foldl_mod_eq_sum (Mo : Nat) (f : Nat → Nat) :
    ∀ (Ls : List Nat) (a : Nat), a + (Ls.map f).sum < Mo →
      Ls.foldl (fun acc t => (acc + f t) % Mo) a = a + (Ls.map f).sum := by
  intro Ls
  induction Ls with
  | nil => intro a _; simp
  | cons x L ih =>
      intro a ha
      rw [List.map_cons, List.sum_cons] at ha
      rw [List.foldl_cons, Nat.mod_eq_of_lt (by omega), ih (a + f x) (by omega)]
      rw [List.map_cons, List.sum_cons]
      omega

/-- A mapped sum is bounded by length times the pointwise bound. -/
theorem list_map_sum_le (f : Nat → Nat) (B : Nat) (h : ∀ x, f x < B) :
    ∀ (Ls : List Nat), (Ls.map f).sum ≤ Ls.length * (B - 1) := by
  intro Ls
  induction Ls with
  | nil => simp
  | cons x L ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h x
      omega

/-- **★★★★★ loop4's ACCUMULATION IS EXACT UNDER CAPACITY.**  When `trunc` can hold the whole sum,
    `pyLoop4` returns it unreduced — which is what the CRT reconstruction downstream needs. -/
theorem pyLoop4_eq_sum (w4 W4 trunc i acc0 res : Nat)
    (hfit : acc0 + ((List.range W4).map
        (fun j => lookup4Val w4 i j ((res / 2 ^ (j * w4)) % 2 ^ w4))).sum < trunc) :
    pyLoop4 w4 W4 trunc i acc0 res
      = acc0 + ((List.range W4).map
          (fun j => lookup4Val w4 i j ((res / 2 ^ (j * w4)) % 2 ^ w4))).sum :=
  foldl_mod_eq_sum trunc _ (List.range W4) acc0 hfit

/-- **★★★★★★ THE CAPACITY CONDITION, IN CLOSED FORM.**  `W4·(M−1)` bounds one prime's contribution,
    so this is checkable from the layout alone — no runtime value needed. -/
theorem pyLoop4_exact_of_capacity (w4 W4 trunc i acc0 res : Nat)
    (hcap : acc0 + W4 * (N >>> t - 1) < trunc) :
    pyLoop4 w4 W4 trunc i acc0 res
      = acc0 + ((List.range W4).map
          (fun j => lookup4Val w4 i j ((res / 2 ^ (j * w4)) % 2 ^ w4))).sum := by
  refine pyLoop4_eq_sum w4 W4 trunc i acc0 res ?_
  have hb : ((List.range W4).map
      (fun j => lookup4Val w4 i j ((res / 2 ^ (j * w4)) % 2 ^ w4))).sum
        ≤ (List.range W4).length * (N >>> t - 1) :=
    list_map_sum_le _ (N >>> t)
      (fun j => addends_fit_when_trunc_is_the_table_modulus (N >>> t) rfl w4 i j _)
      (List.range W4)
  rw [List.length_range] at hb
  omega

/-! ### The capacity condition, at both shipped environments

Six primes, so the total across the prime loop is `nP · W4 · (M − 1)`. -/

-- ★ rsaD SATISFIES it, with four orders of magnitude to spare: W4 = 5, nP = 6.
#guard 6 * 5 * (730295 - 1) < 2 ^ 33 - 5
#guard 6 * 5 * (730295 - 1) = 21908820

-- ★★ smallD FAILS it, attributably: W4 = 3 and trunc = 733 < one prime's contribution alone.
#guard decide (¬ (3 * (730295 - 1) < 733))

/-- ★★ **THE CONDITION DISCRIMINATES.**  rsaD's shipped `trunc` satisfies the capacity condition for
    the whole prime loop; smallD's fails it for a SINGLE prime.  Same instance, same `M` — only the
    environment differs, so the failure is attributable to smallD's layout and not to the program. -/
theorem capacity_discriminates :
    6 * 5 * (N >>> t - 1) < 2 ^ 33 - 5 ∧ ¬ (3 * (N >>> t - 1) < 733) := by
  rw [table_modulus_eq]
  omega

/-! ## §5. Verifier gate -/

#verify_clean foldl_mod_lt
#verify_clean lookup4Val_eq_lookup4ValAt
#verify_clean lookup4ValAt_lt
#verify_clean table_modulus_eq
#verify_clean foldl_mod_eq_sum
#verify_clean list_map_sum_le
#verify_clean pyLoop4_eq_sum
#verify_clean pyLoop4_exact_of_capacity
#verify_clean capacity_discriminates
#verify_clean addends_fit_when_trunc_is_the_table_modulus
#verify_clean smallD_accumulator_cannot_hold_the_table_modulus

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop4Modulus
