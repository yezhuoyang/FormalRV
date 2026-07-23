/-
  FormalRV.Audit.GidneyEkera2021.EHMulPass — the hbits-free variable-MULTIPLICATION-window
  reduced pass (Deliverables A + B + C).

  This is the multiplication-window analogue of `EHPartialWindow`'s variable-EXPONENT-window reduced
  pass, built on the Round-74 engine `EHMulStep.expWindowStepOfAtMul_branch_step` (the bits-wide
  variable-mul step, NO `hbits : numWin*wM = bits`).  The multiplication register is tiled by
  `mulWidths bits wMmax` into `mulNumWin bits wMmax` VARIABLE-width windows summing to EXACTLY `bits`
  (`prefixW_mulWidths`), so `numWin*wM = bits` never appears.

    • [A] `expWindowStepOfAtMul_reducedRow_branch_step` — the reduced-table step: the accumulator advances
      by the canonical `< N` reduced multiplicand `(g_k^(windowV w e k)·2^(prefixW mulWidths j)·windowV
      mulWidths y j) % N`, discharged from the R74 branch step by `expTableModNMul_row_actual`.
    • [B] `expWindowPassOfAtMul` (fold over `j < mulNumWin bits wMmax`) + `expWindowStepOfAtMul_fold_acc`
      (generic branch-sum) + `expWindowPassOfAtMul_decode_branch_sum_acc` (augend readout), and the reduced
      wrapper `ehWindowPassReducedAtMul` + `_wellTyped` (via `wellTyped_foldl_seq_range`) +
      `_decode_branch_sum_acc` (running sum of the reduced per-mul-window constants).
    • [C] `mulReducedSum_residue` — the residue collapse: `(∑_{l<mulNumWin} (g_k^(windowV w e k)·
      2^(prefixW mulWidths l)·windowV mulWidths y l) % N) % N = (g_k^(windowV w e k)·y) % N`, via
      `mulWindowedExpansion` + `Finset.sum_nat_mod` (REPLACES the fixed-width `(2^wM)^numWin = 2^bits`).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulStep
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulFootprint
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulPartialWindow
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHPartialWindow
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulPass

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (decodeAccOf lookupAddAtOf_cuccaro_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulStep
  (ExpStepInvVMul ExpStepInvVMul_init expWindowStepOfAtMul_branch_step)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint
  (expWindowStepOfAtMul expWindowStepOfAtMul_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
  (mulWidths mulNumWin prefixW_mulWidths mulDigit_lt mulWindowedExpansion
   expTableModNMul expTableModNMul_row_actual)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW windowV windowV_lt)

/-! ### Deliverable A — the reduced-table variable-multiplication step. -/

/-- **★ Deliverable A — the CONCRETE variable-MULTIPLICATION-width reduced-row step.**  The corollary of
    `expWindowStepOfAtMul_branch_step` at the reduced table `expTableModNMul g_k N (mulWidths j) (prefixW
    mulWidths j) (w k)`: the accumulator advances by the exact reduced multiplicand `(g_k^(windowV w e k)·
    2^(prefixW mulWidths j)·windowV mulWidths y j) % N` (the variable-width exponent digit `windowV w e k`
    selected from the FIXED-footprint lookup).  Row discharged by `expTableModNMul_row_actual`.  NO
    `hbits : numWin*wM = bits`.  Direct port of `EHPartialWindow.expWindowStepOfAt_reducedRow_branch_step`. -/
theorem expWindowStepOfAtMul_reducedRow_branch_step (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wMmax bits g_k N Le y e k : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (j : Nat) (hj : j < mulNumWin bits wMmax)
    (s : Nat) (g : Nat → Bool) (hg : ExpStepInvVMul A wEmax wMmax bits Le y e s g) :
    ExpStepInvVMul A wEmax wMmax bits Le y e
      (s + (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) j
              * windowV (mulWidths bits wMmax) y j) % N)
      (Gate.applyNat
        (expWindowStepOfAtMul A wEmax wMmax (w k) ((mulWidths bits wMmax) j)
          (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)) bits
          (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + A.span bits)
          (1 + 2 * (wEmax + wMmax) + A.span bits + bits) (prefixW w k)
          (prefixW (mulWidths bits wMmax) j)) g) :=
  expWindowStepOfAtMul_branch_step A w wEmax wMmax bits
    ((g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) j
        * windowV (mulWidths bits wMmax) y j) % N)
    Le y e k j
    (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
    hwMmax hj hwk hkfit
    (expTableModNMul_row_actual g_k N bits wMmax j w y e k) s g hg

/-! ### Deliverable B — the variable-multiplication PASS fold + reduced wrapper. -/

/-- **The variable-multiplication multiply-add pass**: fold the variable-mul step over the mul-windows
    `j < numWin` with per-`j` table `Tfam j`, on the stable `wEmax+wMmax` workspace at the fixed exponent
    window offset `eOff`, splitting the address at the VARIABLE mul width `mulWidths j`.  Port of
    `EHPartialWindow.expWindowPassOfAt`. -/
noncomputable def expWindowPassOfAtMul (A : FormalRV.BQAlgo.Adder) (wEmax wMmax wk bits : Nat)
    (Tfam : Nat → Nat → Nat) (q_start yBase eBase eOff numWin : Nat) : FormalRV.Framework.Gate :=
  (List.range numWin).foldl
    (fun G j => FormalRV.Framework.Gate.seq G
      (expWindowStepOfAtMul A wEmax wMmax wk ((mulWidths bits wMmax) j) (Tfam j) bits
        q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))) FormalRV.Framework.Gate.I

/-- **★★ Deliverable B — the variable-mul pass FOLD (generic branch-sum).**  From ANY `ExpStepInvVMul`
    state with partial sum `acc₀`, running the first `n ≤ mulNumWin bits wMmax` mul-window steps advances
    the accumulator by `∑_{l<n} Tfam l (windowV mulWidths y l + 2^(mulWidths l)·windowV w e k)` — no row
    shape imposed.  Port of `EHPartialWindow.expWindowStepOfAt_fold_acc`, driven by the R74 branch step. -/
theorem expWindowStepOfAtMul_fold_acc (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wMmax bits Le y e k acc₀ : Nat) (Tfam : Nat → Nat → Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (g : Nat → Bool) (hg : ExpStepInvVMul A wEmax wMmax bits Le y e acc₀ g) :
    ∀ n, n ≤ mulNumWin bits wMmax →
      ExpStepInvVMul A wEmax wMmax bits Le y e
        (acc₀ + ∑ l ∈ Finset.range n,
          Tfam l (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k))
        (Gate.applyNat
          (expWindowPassOfAtMul A wEmax wMmax (w k) bits Tfam (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + A.span bits)
            (1 + 2 * (wEmax + wMmax) + A.span bits + bits) (prefixW w k) n)
          g) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.sum_range_zero, Nat.add_zero]
    show ExpStepInvVMul A wEmax wMmax bits Le y e acc₀ (Gate.applyNat Gate.I g)
    rw [Gate.applyNat_I]
    exact hg
  | succ n ih =>
    intro hn
    have hsplit : expWindowPassOfAtMul A wEmax wMmax (w k) bits Tfam (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + A.span bits)
          (1 + 2 * (wEmax + wMmax) + A.span bits + bits) (prefixW w k) (n + 1)
        = Gate.seq
            (expWindowPassOfAtMul A wEmax wMmax (w k) bits Tfam (1 + 2 * (wEmax + wMmax))
              (1 + 2 * (wEmax + wMmax) + A.span bits)
              (1 + 2 * (wEmax + wMmax) + A.span bits + bits) (prefixW w k) n)
            (expWindowStepOfAtMul A wEmax wMmax (w k) ((mulWidths bits wMmax) n) (Tfam n) bits
              (1 + 2 * (wEmax + wMmax))
              (1 + 2 * (wEmax + wMmax) + A.span bits)
              (1 + 2 * (wEmax + wMmax) + A.span bits + bits) (prefixW w k)
              (prefixW (mulWidths bits wMmax) n)) := by
      unfold expWindowPassOfAtMul
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit, Gate.applyNat_seq, Finset.sum_range_succ, ← Nat.add_assoc]
    exact expWindowStepOfAtMul_branch_step A w wEmax wMmax bits
      (Tfam n (windowV (mulWidths bits wMmax) y n + 2 ^ (mulWidths bits wMmax) n * windowV w e k))
      Le y e k n (Tfam n) hwMmax (by omega) hwk hkfit rfl _ _ (ih (by omega))

/-- **★★ Deliverable B — the pass DECODE branch-sum.**  The full variable-mul pass leaves the accumulator
    holding `(acc₀ + ∑_{l<mulNumWin} Tfam l (windowV mulWidths y l + 2^(mulWidths l)·windowV w e k)) mod
    2^bits` — the `.2.2.2` (augend) component of the fold at `n = mulNumWin bits wMmax`. -/
theorem expWindowPassOfAtMul_decode_branch_sum_acc (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wMmax bits Le y e k acc₀ : Nat) (Tfam : Nat → Nat → Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (g : Nat → Bool) (hg : ExpStepInvVMul A wEmax wMmax bits Le y e acc₀ g) :
    decodeAccOf A
        (Gate.applyNat
          (expWindowPassOfAtMul A wEmax wMmax (w k) bits Tfam (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + A.span bits)
            (1 + 2 * (wEmax + wMmax) + A.span bits + bits) (prefixW w k) (mulNumWin bits wMmax))
          g)
        (1 + 2 * (wEmax + wMmax)) bits
      = (acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
          Tfam l (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k))
          % 2 ^ bits := by
  show decodeReg (A.augendIdx (1 + 2 * (wEmax + wMmax))) bits _ = _
  exact (expWindowStepOfAtMul_fold_acc A w wEmax wMmax bits Le y e k acc₀ Tfam
    hwMmax hwk hkfit g hg (mulNumWin bits wMmax) le_rfl).2.2.2

/-- **The variable-mul REDUCED multiply-add pass**: the variable-mul pass with the reduced table
    `expTableModNMul g_k N (mulWidths j) (prefixW mulWidths j) wk` — each mul-window adds the reduced
    multiplicand `(g_k^(exp digit)·2^(prefixW mulWidths j)·windowV mulWidths y j) % N`. -/
noncomputable def ehWindowPassReducedAtMul (A : FormalRV.BQAlgo.Adder) (wEmax wMmax wk g_k N bits eOff : Nat) :
    FormalRV.Framework.Gate :=
  expWindowPassOfAtMul A wEmax wMmax wk bits
    (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) wk)
    (1 + 2 * (wEmax + wMmax))
    (1 + 2 * (wEmax + wMmax) + A.span bits)
    (1 + 2 * (wEmax + wMmax) + A.span bits + bits) eOff (mulNumWin bits wMmax)

/-- **★ Deliverable B — the reduced pass is WELL-TYPED**, reduced to per-step well-typedness via the shared
    fold-well-typedness engine `wellTyped_foldl_seq_range`. -/
theorem ehWindowPassReducedAtMul_wellTyped (A : FormalRV.BQAlgo.Adder)
    (wEmax wMmax wk g_k N bits eOff dim : Nat) (h0 : 0 < dim)
    (hstep : ∀ j, j < mulNumWin bits wMmax → Gate.WellTyped dim
      (expWindowStepOfAtMul A wEmax wMmax wk ((mulWidths bits wMmax) j)
        (expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) wk) bits
        (1 + 2 * (wEmax + wMmax))
        (1 + 2 * (wEmax + wMmax) + A.span bits)
        (1 + 2 * (wEmax + wMmax) + A.span bits + bits) eOff (prefixW (mulWidths bits wMmax) j))) :
    Gate.WellTyped dim (ehWindowPassReducedAtMul A wEmax wMmax wk g_k N bits eOff) := by
  unfold ehWindowPassReducedAtMul expWindowPassOfAtMul
  exact FormalRV.BQAlgo.WindowedModNShor.wellTyped_foldl_seq_range _ (mulNumWin bits wMmax) dim h0 hstep

/-- **★★★ Deliverable B — the reduced pass DECODE branch-sum.**  The reduced variable-mul pass leaves the
    accumulator at the running sum of the reduced per-mul-window constants
    `(acc₀ + ∑_{l<mulNumWin} (g_k^(windowV w e k)·2^(prefixW mulWidths l)·windowV mulWidths y l) % N) mod
    2^bits`.  NO `hbits`. -/
theorem ehWindowPassReducedAtMul_decode_branch_sum_acc (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wMmax bits g_k N Le y e k acc₀ : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (g : Nat → Bool) (hg : ExpStepInvVMul A wEmax wMmax bits Le y e acc₀ g) :
    decodeAccOf A
        (Gate.applyNat (ehWindowPassReducedAtMul A wEmax wMmax (w k) g_k N bits (prefixW w k)) g)
        (1 + 2 * (wEmax + wMmax)) bits
      = (acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
          (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
            * windowV (mulWidths bits wMmax) y l) % N) % 2 ^ bits := by
  unfold ehWindowPassReducedAtMul
  rw [expWindowPassOfAtMul_decode_branch_sum_acc A w wEmax wMmax bits Le y e k acc₀
        (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k))
        hwMmax hwk hkfit g hg,
      Finset.sum_congr rfl (fun l _ => expTableModNMul_row_actual g_k N bits wMmax l w y e k)]

/-! ### Deliverable C — the residue collapse (REPLACES the fixed-width `(2^wM)^numWin = 2^bits`). -/

/-- **★★★ Deliverable C — the reduced running-sum RESIDUE collapse (arbitrary constant multiplier `C`).**
    The running sum of the reduced per-mul-window constants collapses mod `N` to `(C·y) % N`, for any
    `y < 2^bits` and `0 < wMmax`.  Proof: drop each inner `% N` via `Finset.sum_nat_mod`, factor `C` out of
    the sum, and recognise `∑_l windowV mulWidths y l · 2^(prefixW mulWidths l) = y` by
    `mulWindowedExpansion`.  This REPLACES the fixed-width `(2^wM)^numWin = 2^bits` normalization with the
    variable-width windowed expansion — NO `hbits : numWin*wM = bits`.  (The exponent-addressed case
    `C = g_k^(windowV w e k)` is `mulReducedSum_residue` below; the negated-inverse case `C = N − g_kinv^…`
    is used by the in-place clearing residue.) -/
theorem constReducedSum_residue (C N bits wMmax : Nat) (y : Nat)
    (hwMmax : 0 < wMmax) (hy : y < 2 ^ bits) :
    (∑ l ∈ Finset.range (mulNumWin bits wMmax),
        (C * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) y l) % N) % N
      = (C * y) % N := by
  rw [← Finset.sum_nat_mod]
  congr 1
  conv_rhs => rw [mulWindowedExpansion bits wMmax hwMmax y hy, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by ring)

/-- **★★★ Deliverable C — the reduced running-sum RESIDUE collapse (exponent-addressed).**  The running sum
    of the reduced per-mul-window constants collapses mod `N` to the honest multiplicand `(g_k^(windowV w e k)
    ·y) % N`, for any `y < 2^bits` and `0 < wMmax`.  Specialization of `constReducedSum_residue` at
    `C = g_k^(windowV w e k)`.  NO `hbits`. -/
theorem mulReducedSum_residue (g_k N bits wMmax : Nat) (w : Nat → Nat) (y e k : Nat)
    (hwMmax : 0 < wMmax) (hy : y < 2 ^ bits) :
    (∑ l ∈ Finset.range (mulNumWin bits wMmax),
        (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) y l) % N) % N
      = (g_k ^ windowV w e k * y) % N :=
  constReducedSum_residue (g_k ^ windowV w e k) N bits wMmax y hwMmax hy

/-- **★★★ Deliverable C — the reduced pass decode residue.**  Composing the pass decode branch-sum (B) with
    the residue collapse (C) and a coset-0 input (`acc₀ % N = 0`), the pass accumulator (taken mod `2^bits`
    then mod `N`) is EXACTLY the honest multiplicand `(g_k^(windowV w e k)·y) % N`, provided the running
    sum fits below `2^bits` (so the `% 2^bits` is transparent).  NO `hbits`. -/
theorem ehWindowPassReducedAtMul_decode_residue (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wMmax bits g_k N Le y e k acc₀ : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hy : y < 2 ^ bits) (hacc0 : acc₀ % N = 0)
    (hfit : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax),
        (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) l
          * windowV (mulWidths bits wMmax) y l) % N < 2 ^ bits)
    (g : Nat → Bool) (hg : ExpStepInvVMul A wEmax wMmax bits Le y e acc₀ g) :
    decodeAccOf A
        (Gate.applyNat (ehWindowPassReducedAtMul A wEmax wMmax (w k) g_k N bits (prefixW w k)) g)
        (1 + 2 * (wEmax + wMmax)) bits % N
      = (g_k ^ windowV w e k * y) % N := by
  rw [ehWindowPassReducedAtMul_decode_branch_sum_acc A w wEmax wMmax bits g_k N Le y e k acc₀
        hwMmax hwk hkfit g hg,
      Nat.mod_eq_of_lt hfit, Nat.add_mod, hacc0, Nat.zero_add, Nat.mod_mod,
      mulReducedSum_residue g_k N bits wMmax w y e k hwMmax hy]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.expWindowStepOfAtMul_reducedRow_branch_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.expWindowStepOfAtMul_fold_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.expWindowPassOfAtMul_decode_branch_sum_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.ehWindowPassReducedAtMul_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.ehWindowPassReducedAtMul_decode_branch_sum_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.constReducedSum_residue
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.mulReducedSum_residue
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPass.ehWindowPassReducedAtMul_decode_residue

end FormalRV.Audit.GidneyEkera2021.EHMulPass
