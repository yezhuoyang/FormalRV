/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.ApproxModexpValue — **THE FOUR LOOPS COMPOSE:
  what `approx_modexp` computes at each prime.**

  ## What this file is

  `Loop1Value`, `Loop2Value`, `Loop3Value` and `Unloop2Inverse` each close ONE loop.  This file
  runs them in the order `pyApproxModexp` runs them (`Gidney2025Direct.lean:2981-2989`) and proves
  the composite:

      the `res` register at prime `i`  =  g_{p_i} ^ (S_{p_i}(y))  mod p_i

  where `S_{p_i}(y) = Σ_k D_{p_i,k}·e_k` is the paper's per-prime dlog sum (main.tex:915).  That is
  the whole arithmetic content of the quantum part of Gidney-2025's inner loop, and it is what
  arrow M2 needs.

  ## The four seams, and which theorem crosses each

    * `st.1` survives the prime loop      → `Unloop2Inverse.pyUnloop2_pyLoop2` (unconditional)
    * `st.1` accumulates the dlog sum     → `Loop1Value.delta1_telescopes`, summed here (§3)
    * the sum is reduced mod `p_i − 1`    → `Loop2Value.pyLoop2_correct`
    * the reduced sum is exponentiated    → `Loop3Value.pyLoop3_correct` + `PowModBridge`

  ## ⚠ THE REGISTER-SIZING SIDE CONDITION, AND WHY IT IS NOT AN ASSUMPTION I INVENTED

  `pyLoop1` reduces mod `2^D`.  `g^(S mod 2^D) ≠ g^S` in general, and `pyLoop2` needs its input
  below `(p_i − 1)·2^(D−cl)`.  Both hold as soon as

      (number of exponent bits)  <  2^(D − cl)

  because every table entry is a dlog, hence `< p_i − 1`, so `S ≤ m·(p_i − 2) < 2^(D−cl)·(p_i − 1)`.
  Measured at BOTH shipped environments before being written down:

    * `smallD`  m = 12,   D = 20, cl = 16 →  12 < 2^4  = 16    ✓  (max `S` = 226472 < 705120)
    * `rsaD`    m = 1280, D = 32, cl = 21 →  1280 < 2^11 = 2048 ✓

  and all 192 table entries satisfy `< p − 1`.  So this is the relation Gidney's register widths
  already encode, recovered — not a hypothesis added to make a proof go through.  It is carried as
  an explicit argument (`hfit`) rather than hidden, and `Loop3Value.Covers` plays the same role for
  loop3's windows.

  ## What is NOT here

  Loop4's accumulation.  `pyLoop4` reduces mod `trunc` while `lookup4Val` reduces mod `M = N >>> t`
  — defect 1.2, pinned as theorems in `Loop4Modulus.lean` and NOT papered over.  Nothing in this
  file depends on it; §6 says exactly what remains.
-/
import FormalRV.Shor.CFS.DlogResidueBridge
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop1.Value
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop3.Value
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.Inverse
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.ApproxModexpValue

open FormalRV.Shor.Program.Gidney2025Direct
  (pyApproxModexp pyLoop1 pyLoop2 pyLoop3 pyLoop4 pyUnloop2 lookup1 dAtEH pAt gpAt)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop1Value
  (delta1 lookup1_sum pyLoop1_sum delta1_telescopes)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value (pyLoop2_correct)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value
  (pyLoop3_correct list_range_map_sum)
open FormalRV.Shor.ProgramAdapters.Gidney2025.WindowDecomposition (Covers)
open FormalRV.Shor.ProgramAdapters.Gidney2025.PowModBridge (powMod_is_ref)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2Inverse (pyUnloop2_pyLoop2)
open FormalRV.Shor.Program.Gidney2025Residue (powMod bitLen)
open FormalRV.CFS (pow_congr_of_order)

/-! ## §1. Congruence under a sum -/

/-- Sums of pointwise-congruent terms are congruent.  Used three times below. -/
theorem sum_range_modEq (n : Nat) (f g : Nat → Nat) :
    ∀ (k : Nat), (∀ i, i < k → f i ≡ g i [MOD n]) →
      ∑ i ∈ Finset.range k, f i ≡ ∑ i ∈ Finset.range k, g i [MOD n] := by
  intro k
  induction k with
  | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty]; exact Nat.ModEq.refl 0
  | succ k ih =>
      intro h
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact Nat.ModEq.add (ih fun i hi => h i (by omega)) (h k (by omega))

/-- A guarded sum telescopes when its summands do — the shape of loop1's inner fold. -/
theorem guarded_sum_telescopes (n : Nat) (P : Nat → Bool) (A Δ A' : Nat → Nat)
    (h : ∀ b, A b + Δ b ≡ A' b [MOD n]) (k : Nat) :
    (∑ b ∈ Finset.range k, (if P b then A b else 0))
        + (∑ b ∈ Finset.range k, (if P b then Δ b else 0))
      ≡ ∑ b ∈ Finset.range k, (if P b then A' b else 0) [MOD n] := by
  rw [← Finset.sum_add_distrib]
  refine sum_range_modEq n _ _ k fun b _ => ?_
  by_cases hp : P b = true
  · simp only [hp, if_true]; exact h b
  · simp only [hp, Bool.false_eq_true, if_false, Nat.add_zero]
    exact Nat.ModEq.refl 0

/-! ## §2. The dlog sum the accumulator is supposed to hold

★ Kept in the program's own DOUBLE-SUM shape (windows, then bits within a window), for the reason
`Loop1Value` gives: flattening buys nothing and every consumer reads the windows too. -/

/-- The table entry as of "before prime `i` has run" — `lookup1`'s own base case (`:514`). -/
def entryPrev (nP mx i k : Nat) : Nat := if i == 0 then 0 else dAtEH nP mx (i - 1) k

/-- `S_{p_{i-1}}(y)` — the running dlog sum the accumulator holds on ENTRY to prime `i`. -/
def dsum (nP mx w1 W1 i y : Nat) : Nat :=
  ∑ j ∈ Finset.range W1, ∑ b ∈ Finset.range w1,
    (if ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b then entryPrev nP mx i (j * w1 + b) else 0)

theorem dsum_zero (nP mx w1 W1 y : Nat) : dsum nP mx w1 W1 0 y = 0 := by
  simp [dsum, entryPrev]

theorem entryPrev_succ (nP mx i k : Nat) : entryPrev nP mx (i + 1) k = dAtEH nP mx i k := by
  simp [entryPrev]

/-! ## §3. ★★★★★ loop1 ADVANCES THE INVARIANT -/

/-- **★★★★★ ONE PRIME'S loop1 MOVES THE ACCUMULATOR FROM `S_{p_{i-1}}` TO `S_{p_i}`.**

    This is `delta1_telescopes` summed over the windows and the bits within them.  The `2^D`
    reduction is honest: the statement is a CONGRUENCE, and §5 is where it becomes an equality
    under the register-sizing condition. -/
theorem loop1_advances (nP mx D w1 W1 i x0 y : Nat)
    (h : x0 ≡ dsum nP mx w1 W1 i y [MOD 2 ^ D]) :
    pyLoop1 nP mx D w1 W1 i x0 y ≡ dsum nP mx w1 W1 (i + 1) y [MOD 2 ^ D] := by
  have step1 : ∀ j, lookup1 nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1)
      ≡ ∑ b ∈ Finset.range w1,
          (if ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b then delta1 nP mx D w1 i j b else 0)
        [MOD 2 ^ D] := by
    intro j
    have hs := lookup1_sum nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1)
    rwa [list_range_map_sum] at hs
  calc pyLoop1 nP mx D w1 W1 i x0 y
      ≡ x0 + ((List.range W1).map
          (fun j => lookup1 nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1))).sum [MOD 2 ^ D] :=
        pyLoop1_sum nP mx D w1 W1 i x0 y
    _ = x0 + ∑ j ∈ Finset.range W1, lookup1 nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1) := by
        rw [list_range_map_sum]
    _ ≡ dsum nP mx w1 W1 i y
          + ∑ j ∈ Finset.range W1, ∑ b ∈ Finset.range w1,
              (if ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b then delta1 nP mx D w1 i j b else 0)
        [MOD 2 ^ D] :=
        Nat.ModEq.add h (sum_range_modEq _ _ _ W1 fun j _ => step1 j)
    _ = ∑ j ∈ Finset.range W1,
          ((∑ b ∈ Finset.range w1,
              (if ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b then entryPrev nP mx i (j * w1 + b)
               else 0))
           + (∑ b ∈ Finset.range w1,
              (if ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b then delta1 nP mx D w1 i j b else 0))) := by
        rw [dsum, ← Finset.sum_add_distrib]
    _ ≡ ∑ j ∈ Finset.range W1, ∑ b ∈ Finset.range w1,
          (if ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b then entryPrev nP mx (i + 1) (j * w1 + b)
           else 0) [MOD 2 ^ D] := by
        refine sum_range_modEq _ _ _ W1 fun j _ => ?_
        refine guarded_sum_telescopes _ _ _ _ _ (fun b => ?_) w1
        rw [entryPrev_succ]
        exact delta1_telescopes nP mx D w1 i j b
    _ = dsum nP mx w1 W1 (i + 1) y := rfl

/-! ## §4. ★★★★★ THE PRIME LOOP CARRIES THE INVARIANT

This is where `Unloop2Inverse` is spent: without it `st.1` would be an unknown function of the
compressed value and §3 would have nothing to apply to. -/

/-- `pyApproxModexp`'s fold body, transcribed from `Gidney2025Direct.lean:2983-2988`. -/
def approxStep (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat)
    (st : Nat × Nat) (i : Nat) : Nat × Nat :=
  let dlog1 := pyLoop1 nP mx D w1 W1 i st.1 y
  let comp  := pyLoop2 D cl (pAt i - 1) dlog1
  let res   := pyLoop3 w3 W3a W3b i (comp % 2 ^ cl)
  let acc   := pyLoop4 w4 W4 trunc i st.2 res
  (pyUnloop2 D cl (pAt i - 1) comp, acc)

/-- `pyApproxModexp` IS that fold — by `rfl`. -/
theorem pyApproxModexp_eq_fold (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) :
    pyApproxModexp nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y
      = (let st := (List.range nP).foldl
            (approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y) (0, 0)
         (pyLoop1 nP mx D w1 W1 nP st.1 y, st.2)) := rfl

/-- **★★★★ THE ACCUMULATOR IS RESTORED.**  `unloop2` cancels `loop2` in the first component, so the
    step's net effect on `st.1` is exactly one `pyLoop1`. -/
theorem approxStep_fst (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat)
    (hcl : cl ≤ D) (st : Nat × Nat) (i : Nat) :
    (approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y st i).1
      = pyLoop1 nP mx D w1 W1 i st.1 y := by
  simp only [approxStep]
  exact pyUnloop2_pyLoop2 D cl (pAt i - 1) _ hcl

/-- **★★★★★ THE PRIME-LOOP INVARIANT.**  After `n` primes the dlog accumulator holds `S_{p_{n-1}}`,
    modulo its own width. -/
theorem state_invariant (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (hcl : cl ≤ D) :
    ∀ n, ((List.range n).foldl
            (approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y) (0, 0)).1
          ≡ dsum nP mx w1 W1 n y [MOD 2 ^ D] := by
  intro n
  induction n with
  | zero => simp only [List.range_zero, List.foldl_nil, dsum_zero]; exact Nat.ModEq.refl 0
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [approxStep_fst _ _ _ _ _ _ _ _ _ _ _ _ _ hcl]
      exact loop1_advances nP mx D w1 W1 n _ y ih

/-! ## §5. ★★★★★★ THE PER-PRIME VALUE THEOREM -/

/-- The dlog accumulator's value after prime `i` is BELOW `2^D` whenever at least one window ran —
    the fold's last step reduces. -/
theorem pyLoop1_lt (nP mx D w1 W1 i x0 y : Nat) (hW1 : 0 < W1) :
    pyLoop1 nP mx D w1 W1 i x0 y < 2 ^ D := by
  have hW : W1 - 1 + 1 = W1 := Nat.sub_add_cancel hW1
  show (List.range W1).foldl
      (fun x j => (x + lookup1 nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1)) % 2 ^ D) x0 < 2 ^ D
  rw [← hW, List.range_succ, List.foldl_append]
  simpa using Nat.mod_lt _ (Nat.two_pow_pos D)

/-- **★★★★★★ THE COMPOSITE, AT ONE PRIME.**  `loop2` reduces the accumulator mod `p_i − 1` and
    `loop3` exponentiates it: what lands in `res` is `g_{p_i}` raised to the ACCUMULATOR, mod `p_i`.

    ⚠ Note the conclusion mentions `dlog1` and not its reduction — the reduction is internal, and
    the theorem says the round trip through `loop2` is invisible from outside.  That is only true
    because `g_{p_i}` has full order (`hord`), which is why the program picks a primitive root. -/
theorem res_value (w3 W3a W3b i dlog1 cl D ell : Nat)
    (hcl : cl ≤ D) (hp : 2 ≤ pAt i) (hp1 : pAt i - 1 < 2 ^ cl)
    (hfit : dlog1 < (pAt i - 1) * 2 ^ (D - cl))
    (hW3a : 2 ≤ W3a) (hcovRes : Covers w3 W3b ell) (hpell : pAt i ≤ 2 ^ ell)
    (hcovDlog : pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl < 2 ^ (W3a * w3))
    (hfuel : ∀ t, t ≤ W3a - 2 →
      Loop3Value.expPrefix w3 (pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl) t < 2 ^ 128)
    (hfuel' : pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl < 2 ^ 128)
    (hord : gpAt i ^ (pAt i - 1) % pAt i = 1 % pAt i) :
    pyLoop3 w3 W3a W3b i (pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl)
      = gpAt i ^ dlog1 % pAt i := by
  obtain ⟨hcongr, _⟩ := pyLoop2_correct D cl (pAt i - 1) dlog1 hp1 hcl hfit
  rw [pyLoop3_correct w3 W3a W3b i _ ell hp hW3a hcovRes hpell hcovDlog hfuel,
      powMod_is_ref _ _ _ hp hfuel']
  exact pow_congr_of_order (gpAt i) (pAt i) _ _ hord hcongr

/-! ## §6. ⚠ WHAT THIS FILE DOES AND DOES NOT CLOSE

CLOSED here: the dlog accumulator's value at every prime (§4), and the `res` register's value given
that accumulator (§5).  Together with `Loop3Value.pyLoop3_correct` and `CFS.DlogResidueBridge`,
that is arrow M2's circuit side.

OPEN, and each named elsewhere rather than hidden here:

  * ~~loop4's accumulation~~ — **CLOSED** in `Loop4Modulus.pyLoop4_exact_of_capacity`.
    ⚠ AND MY EARLIER FRAMING OF DEFECT 1.2 WAS OVERSTATED.  `pyLoop4` does reduce mod `trunc` while
    `lookup4Val` reduces mod `M = N >>> t`, but measurement shows the consequence is
    ENVIRONMENT-DEPENDENT: at rsaD's shipped `trunc = 2^33 − 5` the deviation is INSIDE the paper's
    bound, at smallD's `trunc = 733` it is not.  What loop4 needs is not `trunc = M` but CAPACITY —
    `acc₀ + W4·(M−1) < trunc` — under which the accumulation is exactly the unreduced sum.  No edit
    to the frozen program is warranted.  See `Loop4Modulus` §4b.
  * ~~the double-sum ↔ flat-sum reindex~~ — **CLOSED** in `DlogSumReindex.lean`, which also lands
    **arrow M2** (`res_is_the_residue`): the `res` register at prime `i` IS
    `modexpProd g N (W1·w1) y % p_i`.
  * ⚠ **THE CIRCUIT.** Everything here is about the reference MODEL (`pyLoop1` … `pyApproxModexp`,
    all `Nat → Nat`).  This file mentions no `Circ`, `runAt`, `denote`, `applyNat` or `toBaseCom`.
    The circuit ↔ model link is still only the `#guard`s at `Gidney2025Direct.lean:2159/2200/2409/
    3005` — and those run at `smallD`, which is provably where loop3's coverage condition FAILS
    (`coverage_discriminates` in §7b).  So the circuit-level evidence and the arithmetic proof do
    not yet meet at the same parameters.
  * **Item A** (Ekerå-2023 Theorem 1) and **Item D** (Gidney's Assumption 2) — carried as fields of
    `Capstone.G25EndToEnd`, and genuinely open. -/

/-! ## §7. ★★ NON-VACUITY

Two hazards to rule out: that `dsum` is identically zero, and that its window selector never fires.

⚠ The obvious witness — evaluating `dAtEH` at the instance — is NOT used: `dlogsOf` is an `O(p)`
search at a 16-bit prime and the kernel runs out of stack on it (measured: `deep recursion
detected`).  `DlogTable.lean` is where that table is checked, by `#guard` in a module that can
afford it.  Here the non-vacuity is structural plus cheap arithmetic, which is the stronger form
anyway: it holds at every instance rather than one. -/

-- ★ the window selector genuinely discriminates: window 0 of `y = 5` at `w1 = 3` selects bits 0
-- and 2 but not bit 1, and window 1 selects nothing.  So `dsum` is a PROPER SUBSET sum.
#guard ((5 / 2 ^ (0 * 3)) % 2 ^ 3).testBit 0 = true
#guard ((5 / 2 ^ (0 * 3)) % 2 ^ 3).testBit 1 = false
#guard ((5 / 2 ^ (0 * 3)) % 2 ^ 3).testBit 2 = true
#guard ((5 / 2 ^ (1 * 3)) % 2 ^ 3).testBit 0 = false

/-- ★ Stated as a theorem: the selector is not constant, so `dsum` is not a sum over everything (nor
    over nothing) and `loop1_advances` is not secretly about the empty sum. -/
theorem window_selector_discriminates :
    ((5 / 2 ^ (0 * 3)) % 2 ^ 3).testBit 0 = true
  ∧ ((5 / 2 ^ (0 * 3)) % 2 ^ 3).testBit 1 = false :=
  ⟨rfl, rfl⟩

/-- ★★ **`entryPrev` IS TWO DIFFERENT FUNCTIONS.**  At `i = 0` it is the constant `0` — that is
    `lookup1`'s base case — and at every `i + 1` it is prime `i`'s table row, unevaluated.  So the
    invariant of §4 changes at every step, and `dsum` is constant in `i` only if the whole table is
    zero, which `DlogTable.dTablesOK` refutes. -/
theorem entryPrev_splits (nP mx k : Nat) :
    entryPrev nP mx 0 k = 0 ∧ ∀ i, entryPrev nP mx (i + 1) k = dAtEH nP mx i k :=
  ⟨rfl, fun i => entryPrev_succ nP mx i k⟩

/-! ## §7b. ★★★★★ ARE `res_value`'s HYPOTHESES SATISFIABLE?

A theorem with seven hypotheses is worth nothing until someone shows they can all hold at once, and
`WindowDecomposition.smallD_loop3_windows_cannot_cover_the_residue` proves that at `smallD` they
CANNOT — `Covers 2 4 16` is false.  So this is a live question, not a formality.

The answer is that they hold at `rsaD`'s window parameters (`w3 = 3`, `W3a = W3b = 7`, `cl = 21`,
`D = 32`) against the shipped instance's primes.  Below: the two hypotheses that could plausibly be
unsatisfiable, discharged.  ⚠ `hfit`, `hcovDlog` and `hfuel` depend on the RUNTIME value `dlog1`
and so cannot be witnessed by a constant — they are the register-sizing conditions of the header,
and `m < 2^(D − cl)` is what implies them. -/

/-- The shipped instance's first prime, and its bit length. -/
theorem pAt_zero : pAt 0 = 35597 := rfl

-- ★ loop3's window coverage HOLDS at `rsaD`'s parameters (`W3b·w3 = 21 ≥ 16`) and FAILS at
-- `smallD`'s (`4·2 = 8 < 16`).  Both directions, so the clause discriminates.
#guard bitLen (pAt 0) = 16
#guard decide (Covers 3 7 (bitLen (pAt 0)))
#guard decide (¬ Covers 2 4 (bitLen (pAt 0)))

-- ★ `2 ≤ pAt 0`, and the primitive root really has full order — CHECKED with `powMod`, because
-- `gpAt 0 ^ 35596` is astronomically large and the kernel cannot form it.
#guard decide (2 ≤ pAt 0)
#guard powMod (gpAt 0) (pAt 0 - 1) (pAt 0) = 1
#guard decide (pAt 0 ≤ 2 ^ 21)

/-- **★★★★★ THE ORDER HYPOTHESIS, DISCHARGED AT THE INSTANCE FROM A CHECKED VALUE.**

    `hord` is the hypothesis `res_value` cannot do without — it is what makes `loop2`'s reduction
    invisible from outside — and it is the one a reader should most suspect of being unsatisfiable.
    It is not: `PowModBridge.powMod_is_ref` converts the `#guard`ed `powMod` value into the
    `gpAt 0 ^ _ % _` form the theorem wants.

    ⚠ Stated CONDITIONAL on the checked value rather than discharging it inside the proof term: the
    kernel can evaluate `powMod (gpAt 0) 35596 35597` but not `gpAt 0 ^ 35596`. -/
theorem hord_at_prime_zero (h : powMod (gpAt 0) (pAt 0 - 1) (pAt 0) = 1) :
    gpAt 0 ^ (pAt 0 - 1) % pAt 0 = 1 % pAt 0 := by
  have hp : 2 ≤ pAt 0 := by rw [pAt_zero]; omega
  have hfuel : pAt 0 - 1 < 2 ^ 128 := by rw [pAt_zero]; norm_num
  have hr : gpAt 0 ^ (pAt 0 - 1) % pAt 0 = 1 := by
    have hpr := powMod_is_ref (gpAt 0) (pAt 0 - 1) (pAt 0) hp hfuel
    rw [h] at hpr
    exact hpr.symm
  rw [hr]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- ★★ **THE COVERAGE CLAUSE DISCRIMINATES.**  It holds at `rsaD`'s window parameters and fails at
    `smallD`'s, against the same prime — so it is a real constraint on the layout and not a clause
    that accepts everything.  ⚠ This is why the end-to-end `#guard` at `Gidney2025Direct.lean:3005`,
    which runs at `smallD`, exercises the program's PLUMBING and not this instance's arithmetic. -/
theorem coverage_discriminates :
    Covers 3 7 (bitLen (pAt 0)) ∧ ¬ Covers 2 4 (bitLen (pAt 0)) := by
  have h : bitLen (pAt 0) = 16 := rfl
  rw [Covers, Covers, h]
  omega

/-! ## §8. Verifier gate -/

#verify_clean sum_range_modEq
#verify_clean guarded_sum_telescopes
#verify_clean dsum_zero
#verify_clean entryPrev_succ
#verify_clean loop1_advances
#verify_clean pyApproxModexp_eq_fold
#verify_clean approxStep_fst
#verify_clean state_invariant
#verify_clean pyLoop1_lt
#verify_clean res_value
#verify_clean window_selector_discriminates
#verify_clean entryPrev_splits
#verify_clean pAt_zero
#verify_clean hord_at_prime_zero
#verify_clean coverage_discriminates

end FormalRV.Shor.ProgramAdapters.Gidney2025.ApproxModexpValue
