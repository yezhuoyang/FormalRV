/-
  FormalRV.Audit.GidneyEkera2021.EHWindowPassBabbush
  ──────────────────────────────────────────────────
  G2.2b — the PASS-FOLD.  Fold the closed Babbush per-window branch step
  `EHWindowStepBabbush.expWindowStepOfAtMulBabbush_branch_step` over the mul-windows
  `j = 0 … mulNumWin bits wMmax − 1`, threading the EXTENDED invariant
  `ExpStepInvVMulBabbush` (fold invariant + tree-anc clean + root true) and
  accumulating the modular row-sum, so the (lookup-agnostic) EH oracle fold can ride
  the Babbush construction.

  This is the EXACT analogue of the UNARY pass-fold
  `EHMulPass.expWindowStepOfAtMul_fold_acc` (which folds the unary
  `EHMulStep.expWindowStepOfAtMul_branch_step`), on the Babbush step.  The tree
  ancillas `anc` and root `root` are RE-USED across all windows — each branch step
  restores them (`clean_anc` / `root = true` conjuncts of `ExpStepInvVMulBabbush`),
  so the same wires thread the whole fold and `ExpStepInvVMulBabbush` is the loop
  invariant.

  ## The one honest difference from the unary fold — the no-overflow `hfit`.

  The unary lookup-add wraps `s ↦ s + r` mod `2^bits` automatically, so the unary
  fold `expWindowStepOfAtMul_fold_acc` needs NO overflow hypothesis and accumulates
  the RAW running sum `acc₀ + ∑ …`.  The Babbush step uses a physical Cuccaro adder,
  so `expWindowStepOfAtMulBabbush_branch_step` genuinely requires the per-window
  no-overflow `s % 2^bits + r < 2^bits` (with `r < 2^bits`).

  We discharge this honestly by threading the SAME hypothesis the unary decode-residue
  step already carries — the TOTAL-sum fit `htotfit : acc₀ + ∑_{l < mulNumWin} T(concat l)
  < 2^bits` (cf. `EHMulPass.ehWindowPassReducedAtMul_decode_residue`'s `hfit`).  Under
  the total fit, every partial sum `s_n = acc₀ + ∑_{l<n} T(concat l)` also fits below
  `2^bits`, so `s_n % 2^bits = s_n` (no wrap) and `s_n % 2^bits + T(concat n) = s_{n+1}
  ≤ total < 2^bits` — the per-window `hfit` follows uniformly.  This does NOT weaken the
  conclusion: the accumulated value is the SAME raw running sum `acc₀ + ∑ …` the unary
  fold produces, in the SAME shape the outer exponent fold consumes.  (For the reduced
  table each row is `< N ≤ 2^bits`, and the GE2021 padding makes the total fit; this is
  exactly the fit `ehWindowPassReducedAtMul_decode_residue` already assumes.)

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHWindowStepBabbush
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulPass
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowPassBabbush

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.BQAlgo.BabbushQROM (ancCount)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW windowV)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepBabbush
  (ExpStepInvVMulBabbush BabbushWireSetup expWindowStepOfAtMulBabbush
   expWindowStepOfAtMulBabbush_branch_step)

/-! ## §1. The Babbush multiply-add PASS gate.

Fold the Babbush window step over the mul-windows `j < numWin` with the SINGLE
shared table `T`, the SHARED tree ancillas `anc`, and the SHARED root `root`
(re-used across windows), on the stable `wEmax+wMmax` workspace at the fixed
exponent-window offset `eOff`, splitting the address at the VARIABLE mul width
`mulWidths j`.  Port of `EHMulPass.expWindowPassOfAtMul` (which folds the unary
step over the same windows) with the unary lookup replaced by the Babbush read. -/
noncomputable def expWindowPassOfAtMulBabbush (wEmax wMmax wk bits : Nat)
    (T : Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (q_start yBase eBase eOff numWin : Nat) : FormalRV.Framework.Gate :=
  (List.range numWin).foldl
    (fun G j => FormalRV.Framework.Gate.seq G
      (expWindowStepOfAtMulBabbush wEmax wMmax wk ((mulWidths bits wMmax) j) T anc root bits
        q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))) FormalRV.Framework.Gate.I

/-- Abbreviation for the concatenated address row at window `l` — the address the
    two window-copies load and the table `T` is read at (same shape the branch step's
    `hrow` names, so `hrow := rfl`). -/
noncomputable abbrev babbushRow (bits wMmax : Nat) (T : Nat → Nat) (w : Nat → Nat) (y e k l : Nat) : Nat :=
  T (windowV (mulWidths bits wMmax) y l + 2 ^ (mulWidths bits wMmax) l * windowV w e k)

/-! ## §2. The Babbush pass FOLD (the deliverable).

Fold `expWindowStepOfAtMulBabbush_branch_step` over the first `n ≤ mulNumWin`
windows on the extended invariant `ExpStepInvVMulBabbush`, accumulating the raw
running row-sum `acc₀ + ∑_{l<n} T(concat l)` — the EXACT analogue of the unary
`EHMulPass.expWindowStepOfAtMul_fold_acc`.  The per-window no-overflow `hfit` is
threaded from the total-sum fit `htotfit` (see the header), and the tree
ancillas / root are re-used across windows (restored each step by the invariant). -/

/-- **★★★ G2.2b HEADLINE — the Babbush EH mul-window PASS fold.**  From ANY
    `ExpStepInvVMulBabbush` state with partial sum `acc₀`, running the first
    `n ≤ mulNumWin bits wMmax` Babbush mul-window steps advances the accumulator by
    `∑_{l<n} T(windowV mulWidths y l + 2^(mulWidths l)·windowV w e k)` and
    re-establishes the extended invariant `ExpStepInvVMulBabbush` (fold invariant +
    tree-anc clean + root true).  The tree ancillas `anc`/root `root` are shared
    across all windows.  Direct Babbush analogue of
    `EHMulPass.expWindowStepOfAtMul_fold_acc`, driven by
    `expWindowStepOfAtMulBabbush_branch_step`; the per-window overflow is discharged
    uniformly from the total-sum fit `htotfit` (the shape the unary decode-residue
    already assumes). -/
theorem expWindowPassOfAtMulBabbush_fold_acc (w : Nat → Nat)
    (wEmax wMmax bits dim Le y e k acc₀ : Nat) (T : Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hrowlt : ∀ l, l < mulNumWin bits wMmax → babbushRow bits wMmax T w y e k l < 2 ^ bits)
    (L : BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun jj => (1 + 2 * (wEmax + wMmax)) + 2 * jj + 2) anc root)
    (W : BabbushWireSetup wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le) anc root)
    (g : Nat → Bool) (hg : ExpStepInvVMulBabbush wEmax wMmax bits Le y e acc₀ anc root g)
    (htotfit : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l
                 < 2 ^ bits) :
    ∀ n, n ≤ mulNumWin bits wMmax →
      ExpStepInvVMulBabbush wEmax wMmax bits Le y e
        (acc₀ + ∑ l ∈ Finset.range n, babbushRow bits wMmax T w y e k l) anc root
        (Gate.applyNat
          (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits T anc root
            (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) n)
          g) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.sum_range_zero, Nat.add_zero]
    show ExpStepInvVMulBabbush wEmax wMmax bits Le y e acc₀ anc root (Gate.applyNat Gate.I g)
    rw [Gate.applyNat_I]
    exact hg
  | succ n ih =>
    intro hn
    -- split the pass into (first n windows) ; (window n step)
    have hsplit : expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits T anc root
          (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (n + 1)
        = Gate.seq
            (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits T anc root
              (1 + 2 * (wEmax + wMmax))
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) n)
            (expWindowStepOfAtMulBabbush wEmax wMmax (w k) ((mulWidths bits wMmax) n) T anc root bits
              (1 + 2 * (wEmax + wMmax))
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
              (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
              (prefixW (mulWidths bits wMmax) n)) := by
      unfold expWindowPassOfAtMulBabbush
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    -- the running accumulator BEFORE window n
    set sn : Nat := acc₀ + ∑ l ∈ Finset.range n, babbushRow bits wMmax T w y e k l with hsn
    -- the per-window no-overflow, from the total fit
    have hrn_lt : babbushRow bits wMmax T w y e k n < 2 ^ bits := hrowlt n (by omega)
    -- every partial sum ≤ the total sum (monotone in n)
    have hpartial_le : sn + babbushRow bits wMmax T w y e k n
        ≤ acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l := by
      rw [hsn, Nat.add_assoc, ← Finset.sum_range_succ]
      refine Nat.add_le_add_left ?_ acc₀
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)
    have hsn_fit : sn < 2 ^ bits := by
      have h1 := hpartial_le; have h2 := htotfit; omega
    have hfit : sn % 2 ^ bits + babbushRow bits wMmax T w y e k n < 2 ^ bits := by
      rw [Nat.mod_eq_of_lt hsn_fit]
      have h1 := hpartial_le; have h2 := htotfit; omega
    rw [hsplit, Gate.applyNat_seq, Finset.sum_range_succ, ← Nat.add_assoc]
    exact expWindowStepOfAtMulBabbush_branch_step w wEmax wMmax bits dim
      (babbushRow bits wMmax T w y e k n) Le y e k n T anc root
      hwMmax (by omega) hwk hkfit rfl hrn_lt L W sn _ hfit (ih (by omega))

/-! ## §3. The FULL-pass round-trip (the shape the outer exponent fold consumes).

The whole Babbush multiply-add pass at `n = mulNumWin bits wMmax`: from an
`ExpStepInvVMulBabbush` state at `acc₀`, the pass advances the accumulator by the
FULL modular row-sum `∑_{l<mulNumWin} T(concat l)` and re-establishes
`ExpStepInvVMulBabbush`.  This is the exact endpoint of the fold (`le_rfl`), the
Babbush analogue of the unary full-pass endpoint the outer exponent fold
`EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_pmDist_le` ultimately consumes
(via `EHMulInPlace.expWindowPassOfAtMul_expMulInputAccOfVMul_roundTrip`). -/
theorem expWindowPassOfAtMulBabbush_roundTrip (w : Nat → Nat)
    (wEmax wMmax bits dim Le y e k acc₀ : Nat) (T : Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hrowlt : ∀ l, l < mulNumWin bits wMmax → babbushRow bits wMmax T w y e k l < 2 ^ bits)
    (L : BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun jj => (1 + 2 * (wEmax + wMmax)) + 2 * jj + 2) anc root)
    (W : BabbushWireSetup wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le) anc root)
    (g : Nat → Bool) (hg : ExpStepInvVMulBabbush wEmax wMmax bits Le y e acc₀ anc root g)
    (htotfit : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l
                 < 2 ^ bits) :
    ExpStepInvVMulBabbush wEmax wMmax bits Le y e
      (acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l) anc root
      (Gate.applyNat
        (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits T anc root
          (1 + 2 * (wEmax + wMmax))
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
          (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
          (mulNumWin bits wMmax))
        g) :=
  expWindowPassOfAtMulBabbush_fold_acc w wEmax wMmax bits dim Le y e k acc₀ T anc root
    hwMmax hwk hkfit hrowlt L W g hg htotfit (mulNumWin bits wMmax) le_rfl

/-- **★★ The Babbush pass DECODE branch-sum.**  The full Babbush multiply-add pass
    leaves the accumulator (the augend register) holding
    `(acc₀ + ∑_{l<mulNumWin} T(concat l)) mod 2^bits` — the augend (`.1.2.2.2`)
    component of the full-pass round-trip.  Exact Babbush analogue of
    `EHMulPass.expWindowPassOfAtMul_decode_branch_sum_acc`. -/
theorem expWindowPassOfAtMulBabbush_decode_branch_sum_acc (w : Nat → Nat)
    (wEmax wMmax bits dim Le y e k acc₀ : Nat) (T : Nat → Nat) (anc : Nat → Nat) (root : Nat)
    (hwMmax : 0 < wMmax) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (hrowlt : ∀ l, l < mulNumWin bits wMmax → babbushRow bits wMmax T w y e k l < 2 ^ bits)
    (L : BabbushQROM.Layout (wEmax + wMmax) bits dim ulookup_address_idx
      (fun jj => (1 + 2 * (wEmax + wMmax)) + 2 * jj + 2) anc root)
    (W : BabbushWireSetup wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le) anc root)
    (g : Nat → Bool) (hg : ExpStepInvVMulBabbush wEmax wMmax bits Le y e acc₀ anc root g)
    (htotfit : acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l
                 < 2 ^ bits) :
    FormalRV.Shor.WindowedCircuit.decodeAccOf cuccaroAdder
        (Gate.applyNat
          (expWindowPassOfAtMulBabbush wEmax wMmax (w k) bits T anc root
            (1 + 2 * (wEmax + wMmax))
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
            (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k)
            (mulNumWin bits wMmax))
          g)
        (1 + 2 * (wEmax + wMmax)) bits
      = (acc₀ + ∑ l ∈ Finset.range (mulNumWin bits wMmax), babbushRow bits wMmax T w y e k l)
          % 2 ^ bits := by
  show decodeReg (cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax))) bits _ = _
  exact (expWindowPassOfAtMulBabbush_roundTrip w wEmax wMmax bits dim Le y e k acc₀ T anc root
    hwMmax hwk hkfit hrowlt L W g hg htotfit).1.2.2.2

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowPassBabbush.expWindowPassOfAtMulBabbush_fold_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowPassBabbush.expWindowPassOfAtMulBabbush_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowPassBabbush.expWindowPassOfAtMulBabbush_decode_branch_sum_acc

end FormalRV.Audit.GidneyEkera2021.EHWindowPassBabbush
