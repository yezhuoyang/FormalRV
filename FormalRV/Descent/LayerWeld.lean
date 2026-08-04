import FormalRV.Descent.LadderIdentify
import FormalRV.Descent.RealDictionary
import FormalRV.Verifier.ProofGate

/-!
# `FormalRV.Descent.LayerWeld` — the banded inverse-QFT layer as an ACTUAL CIRCUIT

## The stand-in this file removes

`FormalRV.Descent.LadderIdentify.real_QFTinv_layer_banded_error` compares

    uc_eval (SQIRPort.real_QFTinv_layer n)      -- a real circuit
    approxCountdownMat n c n * uc_eval (bit_reversal_swaps n)

where `approxCountdownMat` is a **file-local `noncomputable def : Nat → Square n`** — a MATRIX
RECURSION, not a `BaseUCom n`.  So the headline said "a matrix recursion written in that file
approximates the real layer", which is strictly weaker than "the compiler's OUTPUT CIRCUIT
approximates the real layer".  The same defect affects
`RealDictionary.real_QFTinv_layer_dictionary` through `countdownLSB` / `ladderFoldLSB`.

This file supplies the missing circuit and welds it:

* `bandedQFTinvLayer n c : BaseUCom n` — an ACTUAL circuit, built only out of
  `SQIRPort.bit_reversal_swaps`, `BaseUCom.H` and `AQFTCompile.compileLadder`, mirroring
  `SQIRPort.real_QFTinv_layer`'s own `UCom.seq (bit_reversal_swaps n) (countdown n n)` structure
  target by target;
* `uc_eval_bandedQFTinvLayer` — **THE WELD**: its `uc_eval` IS
  `approxCountdownMat n c n * uc_eval (bit_reversal_swaps n)`, so every result already proved
  about the matrix recursion is now a result about a circuit;
* `real_QFTinv_layer_banded_error_circuit` — the headline restated with a **real `BaseUCom n` on
  BOTH sides**;
* `real_QFTinv_layer_dictionary_circuit` — the D-side, likewise: the LSB-convention matrix
  recursion `countdownLSB` is within `n · 2π/2^c` of a real circuit.

`bandedQFTinvLayer` is a new definition, and that is unavoidable — it is the COMPILER'S OUTPUT,
which had no name in the repo.  What is NOT new is the exact side: it stays
`FormalRV.SQIRPort.real_QFTinv_layer`, verbatim.

## The Clifford+T / accuracy tension (§4, stated as a theorem, not as prose)

`AQFTCompile.compileLadder_isCliffordT` needs `c ≤ 2`; the layer error bound `n · 2π/2^c` only
falls below the trivial two-unitary ceiling `2` once `n · π < 2^c`, i.e. `c ≳ log₂ n + 2`.  For
`n ≥ 2` these two regimes are **provably disjoint** (`cliffordT_and_informative_incompatible`):
the exactly-Clifford+T compilation of this layer is never accuracy-informative at width ≥ 2.
Closing that gap needs a rotation synthesis step (Solovay–Kitaev or a repeat-until-success
gadget), which this repo deliberately does not axiomatise — so it is recorded here as a NAMED
GAP rather than papered over.

## Numeric validation (§0), run BEFORE the proofs

`uc_eval` is `noncomputable`, so the matrices cannot be `#eval`'d.  What a wrong orientation or a
wrong countdown order would break is the ORDER OF THE FACTORS, and that IS computable: §0 mirrors
`bandedQFTinvLayer` and `approxCountdownMat` into the free non-commutative monoid `List String`
(`uc_eval (seq a b) = uc_eval b * uc_eval a` becomes `word (seq a b) = word b ++ word a`) and
`#guard`s the weld there at `n = 1, 2, 3, 4` and `c = 1, 2, 3, 4, 5`.  Concatenation of lists is
genuinely non-commutative, so a flipped `seq` or a reversed countdown cannot pass.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace FormalRV.Descent.LayerWeld

open FormalRV.Descent
open FormalRV.Framework
open FormalRV.Framework.AQFTCompile
open FormalRV.Framework.CliffordTRotations (IsCliffordT)
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

/-! ## §0. NUMERIC VALIDATION OF THE ORIENTATION — before any proof.

The only thing that can be wrong in the definition below is the ORDER in which the factors are
composed: `UCom.seq` reads left-to-right while `uc_eval` multiplies right-to-left
(`LadderProd.uc_eval_seq : uc_eval (seq a b) = uc_eval b * uc_eval a`), and the countdown runs
DOWN from `n - 1` to `0`.  Both are checked here in a computable non-commutative monoid. -/

/-- A computable skeleton of exactly the `BaseUCom` constructors this file uses. -/
inductive Skel where
  | skip : Skel
  | gate : String → Skel
  | seq  : Skel → Skel → Skel
  deriving DecidableEq, Repr

/-- **The free non-commutative model of `uc_eval`.**  `uc_eval (UCom.seq a b) = uc_eval b *
uc_eval a` (`LadderProd.uc_eval_seq`, proved by `rfl` there), and `uc_eval SKIP = 1`; writing a
matrix product as concatenation of words, that is exactly `word (seq a b) = word b ++ word a` and
`word skip = []`. -/
def word : Skel → List String
  | .skip => []
  | .gate g => [g]
  | .seq a b => word b ++ word a

/-- Skeleton of `LadderIdentify.ladderRots n t` (control, target, depth). -/
def skelLadderRots (n t : Nat) : List (Nat × Nat × Nat) :=
  (List.range' (t + 1) (n - (t + 1))).map (fun k => (k, t, k - t))

/-- Skeleton of `AQFTCompile.compileRot`: keep below the cutoff, `SKIP` above it. -/
def skelCompileRot (c : Nat) (r : Nat × Nat × Nat) : Skel :=
  if r.2.2 < c then .gate s!"cRz({r.1}->{r.2.1};{r.2.2})" else .skip

/-- Skeleton of `AQFTCompile.compileLadder` — same `foldr`, same `seq` nesting. -/
def skelCompileLadder (c : Nat) (rs : List (Nat × Nat × Nat)) : Skel :=
  rs.foldr (fun r acc => .seq (skelCompileRot c r) acc) .skip

/-- Skeleton of `bandedLadder` (§1): the compiled ladder, THEN the Hadamard. -/
def skelBandedLadder (n c t : Nat) : Skel :=
  .seq (skelCompileLadder c (skelLadderRots n t)) (.gate s!"H{t}")

/-- Skeleton of `bandedCountdown` (§1). -/
def skelBandedCountdown (n c : Nat) : Nat → Skel
  | 0 => .skip
  | k + 1 => .seq (skelBandedLadder n c k) (skelBandedCountdown n c k)

/-- Skeleton of `bandedQFTinvLayer` (§1). -/
def skelBandedLayer (n c : Nat) : Skel :=
  .seq (.gate "BR") (skelBandedCountdown n c n)

/-- The word of `LadderIdentify.approxCountdownMat`, read STRAIGHT OFF ITS OWN RECURSION
`k+1 ↦ approxCountdownMat n c k * (uc_eval (H k) * uc_eval (compileLadder c (ladderRots n k)))`
— left factor first. -/
def wordApproxCountdownMat (n c : Nat) : Nat → List String
  | 0 => []
  | k + 1 => wordApproxCountdownMat n c k
      ++ (s!"H{k}" :: word (skelCompileLadder c (skelLadderRots n k)))

/-- The word of `approxCountdownMat n c n * uc_eval (bit_reversal_swaps n)`. -/
def wordApproxLayer (n c : Nat) : List String :=
  wordApproxCountdownMat n c n ++ ["BR"]

/-! ### ★ THE VALIDATION.  `word (skelBandedLayer n c) = wordApproxLayer n c` at every
`n ≤ 4`, `c ≤ 5`.  A flipped `uc_eval_seq` orientation, or a countdown running UP instead of
DOWN, changes the word and fails these. -/

#guard word (skelBandedLayer 1 1) = wordApproxLayer 1 1
#guard word (skelBandedLayer 1 2) = wordApproxLayer 1 2
#guard word (skelBandedLayer 2 1) = wordApproxLayer 2 1
#guard word (skelBandedLayer 2 2) = wordApproxLayer 2 2
#guard word (skelBandedLayer 2 3) = wordApproxLayer 2 3
#guard word (skelBandedLayer 3 1) = wordApproxLayer 3 1
#guard word (skelBandedLayer 3 2) = wordApproxLayer 3 2
#guard word (skelBandedLayer 3 3) = wordApproxLayer 3 3
#guard word (skelBandedLayer 3 4) = wordApproxLayer 3 4
#guard word (skelBandedLayer 4 1) = wordApproxLayer 4 1
#guard word (skelBandedLayer 4 2) = wordApproxLayer 4 2
#guard word (skelBandedLayer 4 5) = wordApproxLayer 4 5

/-! ### The words themselves, spelled out — so the ORDER is on the record, not merely equal to
another expression that could share the same bug. -/

-- `n = 1`: no rotations at all, one Hadamard, then the (empty) bit reversal marker.
#guard word (skelBandedLayer 1 3) = ["H0", "BR"]

-- `n = 3`, cutoff `3` (nothing dropped).  Reading LEFT to RIGHT is the MATRIX product order,
-- i.e. the REVERSE of the circuit's execution order: `BR` is applied FIRST and appears LAST.
#guard word (skelBandedLayer 3 3)
     = ["H0", "cRz(2->0;2)", "cRz(1->0;1)", "H1", "cRz(2->1;1)", "H2", "BR"]

-- `n = 3`, cutoff `2`: the depth-2 rotation `cRz(2->0;2)` is DROPPED.  The compiler is genuinely
-- doing something; this is the non-vacuity of the whole exercise, measured.
#guard word (skelBandedLayer 3 2)
     = ["H0", "cRz(1->0;1)", "H1", "cRz(2->1;1)", "H2", "BR"]

-- and at cutoff `1` only the depth-0 rotations survive — there are none, so ONLY Hadamards remain.
#guard word (skelBandedLayer 3 1) = ["H0", "H1", "H2", "BR"]

-- `n = 4`, cutoff `2`: 6 rotations exist, 3 survive (depths 1,1,1), 3 are dropped (2,2,3).
#guard (word (skelBandedLayer 4 4)).length = 4 + 6 + 1
#guard (word (skelBandedLayer 4 2)).length = 4 + 3 + 1

/-! ### Cutoff saturation — the measurement behind §5's exactness theorem.

The deepest rotation in `ladderRots n t` has depth `n − 1 − t < n`, so cutoff `n` already drops
NOTHING and raising it further changes nothing.  Measured before `bandedQFTinvLayer_exact_at_full_cutoff`
is proved. -/
#guard word (skelBandedLayer 4 4) = word (skelBandedLayer 4 12)
#guard word (skelBandedLayer 5 5) = word (skelBandedLayer 5 40)
#guard word (skelBandedLayer 4 3) ≠ word (skelBandedLayer 4 4)

/-! ## §1. ★ THE CIRCUIT.

Mirrors `FormalRV.SQIRPort.real_QFTinv_layer` constructor for constructor:

    real_QFTinv_layer n            = UCom.seq (bit_reversal_swaps n) (countdown n n)
    countdown n 0                  = SKIP
    countdown n (k+1)              = UCom.seq (inverse_qft_phase_ladder n k) (countdown n k)

with the ONE replacement `inverse_qft_phase_ladder n k ↝ bandedLadder n c k`.  The bit-reversal
cascade is carried EXACTLY (it contains no rotations, so the compiler does not touch it). -/

/-- **The banded replacement for one exact ladder.**  `inverse_qft_phase_ladder n t` is its
rotation ladder followed by `H t` (`ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold`);
this is the cutoff-`c` compiled ladder followed by the SAME `H t`. -/
noncomputable def bandedLadder (n c t : Nat) : BaseUCom n :=
  UCom.seq (compileLadder c (LadderIdentify.ladderRots n t)) (BaseUCom.H t)

/-- **The banded countdown**, mirroring `SQIRPort.real_QFTinv_layer.countdown`. -/
noncomputable def bandedCountdown (n c : Nat) : Nat → BaseUCom n
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (bandedLadder n c k) (bandedCountdown n c k)

/-- **★★★ THE BANDED INVERSE-QFT LAYER, AS AN ACTUAL CIRCUIT.**

A genuine `BaseUCom n` term, built only from repo objects: `SQIRPort.bit_reversal_swaps`,
`BaseUCom.H`, and `AQFTCompile.compileLadder` applied to `LadderIdentify.ladderRots`.  This is
the object `LadderIdentify.approxCountdownMat` was standing in for. -/
noncomputable def bandedQFTinvLayer (n c : Nat) : BaseUCom n :=
  UCom.seq (FormalRV.SQIRPort.bit_reversal_swaps n) (bandedCountdown n c n)

/-! ## §2. ★ THE WELD. -/

/-- One ladder: `uc_eval (bandedLadder n c t) = uc_eval (H t) * uc_eval (compileLadder …)` — the
factor `approxCountdownMat` multiplies in at step `t`.  True by `rfl` through
`LadderProd.uc_eval_seq`; the identification is DEFINITIONAL once the `seq` orientation is right,
which is exactly what §0 measured. -/
theorem uc_eval_bandedLadder (n c t : Nat) :
    (uc_eval (bandedLadder n c t) : Square n)
      = (uc_eval (BaseUCom.H t : BaseUCom n) : Square n)
        * uc_eval (compileLadder c (LadderIdentify.ladderRots n t) : BaseUCom n) :=
  LadderProd.uc_eval_seq _ _

/-- **★★★ THE WELD PATTERN, ABSTRACTED — `uc_eval_seqFold`.**

This is the reusable content of the whole file.  The defect it repairs is generic: a proof is
easier to write against a MATRIX RECURSION `M (k+1) = M k * f k` than against a CIRCUIT
RECURSION `C (k+1) = UCom.seq (g k) (C k)`, and the two are then never welded, so the headline
silently degrades from "a circuit approximates X" to "a matrix expression approximates X".

The weld is *always* available and is *always* this lemma: given a `SKIP`-seeded circuit
recursion, a `1`-seeded matrix recursion, and per-step agreement, `uc_eval C k = M k`.  The only
content is that `uc_eval (UCom.seq a b) = uc_eval b * uc_eval a` puts the NEW factor on the
RIGHT, so the matrix recursion must multiply on the right too — the orientation §0 measures.

Nothing here mentions the QFT, `compileLadder`, a cutoff, or an error bound: any per-step
replacement inside any `seq`-fold instantiates it. -/
theorem uc_eval_seqFold {n : Nat} (hn : 0 < n)
    (C : Nat → BaseUCom n) (M : Nat → Square n) (g : Nat → BaseUCom n)
    (hC0 : C 0 = BaseUCom.SKIP) (hCs : ∀ k, C (k + 1) = UCom.seq (g k) (C k))
    (hM0 : M 0 = 1) (hMs : ∀ k, M (k + 1) = M k * (uc_eval (g k) : Square n)) :
    ∀ k, (uc_eval (C k) : Square n) = M k := by
  intro k
  induction k with
  | zero => rw [hC0, hM0, uc_eval_SKIP_eq_one hn]
  | succ k ih => rw [hCs, LadderProd.uc_eval_seq, ih, hMs]

/-- **★★ The countdown weld — INSTANCE 1 of `uc_eval_seqFold`.**  The banded countdown CIRCUIT's
semantics IS the matrix recursion `LadderIdentify.approxCountdownMat`, at every `k` (no `k ≤ n`
needed). -/
theorem uc_eval_bandedCountdown (n c : Nat) (hn : 0 < n) :
    ∀ k, (uc_eval (bandedCountdown n c k) : Square n)
        = LadderIdentify.approxCountdownMat n c k :=
  uc_eval_seqFold hn (bandedCountdown n c) (LadderIdentify.approxCountdownMat n c)
    (bandedLadder n c) rfl (fun _ => rfl) rfl
    (fun k => by rw [uc_eval_bandedLadder]; rfl)

/-- **★★★ THE WELD.**  The banded layer CIRCUIT's semantics is exactly the matrix expression
`LadderIdentify.real_QFTinv_layer_banded_error` compares against.  From here every theorem about
`approxCountdownMat n c n * uc_eval (bit_reversal_swaps n)` is a theorem about a CIRCUIT. -/
theorem uc_eval_bandedQFTinvLayer (n c : Nat) (hn : 0 < n) :
    (uc_eval (bandedQFTinvLayer n c) : Square n)
      = LadderIdentify.approxCountdownMat n c n
          * uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n) := by
  show (uc_eval (UCom.seq (FormalRV.SQIRPort.bit_reversal_swaps n)
      (bandedCountdown n c n)) : Square n) = _
  rw [LadderProd.uc_eval_seq, uc_eval_bandedCountdown n c hn n]

/-! ## §3. ★★★ THE HEADLINE, RESTATED WITH A REAL CIRCUIT ON BOTH SIDES. -/

/-- **★★★ CLAIM C, CIRCUIT-TO-CIRCUIT.**

    ‖uc_eval (SQIRPort.real_QFTinv_layer n) − uc_eval (bandedQFTinvLayer n c)‖ ≤ n · 2π/2^c

Both sides are `BaseUCom n` terms.  The left one is the repo's REAL inverse-QFT layer, untouched;
the right one is the cutoff-`c` compiler's OUTPUT, assembled in §1 from `bit_reversal_swaps`,
`H` and `compileLadder` alone.  No matrix stand-in appears in the statement.

Honest reading of the constant: `n · 2π/2^c` beats the trivial two-unitary ceiling `2` only once
`n · π < 2^c` (`banded_bound_informative`), i.e. `c ≳ log₂ n + 2`.  §4 records that this regime
is disjoint from the exactly-Clifford+T regime `c ≤ 2` for every `n ≥ 2`. -/
theorem real_QFTinv_layer_banded_error_circuit (n c : Nat) (hn : 0 < n) (hc : 1 ≤ c) :
    ‖(uc_eval (FormalRV.SQIRPort.real_QFTinv_layer n : BaseUCom n) : Square n)
        - uc_eval (bandedQFTinvLayer n c)‖
      ≤ (n : ℝ) * (2 * Real.pi / 2 ^ c) := by
  rw [uc_eval_bandedQFTinvLayer n c hn]
  exact LadderIdentify.real_QFTinv_layer_banded_error n c hn hc

/-- The banded layer is a contraction (`‖·‖ ≤ 1`), through the weld — no separate unitarity
argument for the compiled circuit is needed. -/
theorem norm_uc_eval_bandedQFTinvLayer_le_one (n c : Nat) (hn : 0 < n) :
    ‖(uc_eval (bandedQFTinvLayer n c) : Square n)‖ ≤ 1 := by
  rw [uc_eval_bandedQFTinvLayer n c hn]
  refine le_trans (norm_mul_le _ _) ?_
  have h1 := LadderIdentify.norm_approxCountdownMat_le_one n c hn n le_rfl
  have h2 : ‖(uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n) : Square n)‖ ≤ 1 :=
    UnitaryNorm.norm_uc_eval_le_one _ (FormalRV.SQIRPort.bit_reversal_swaps_well_typed n hn)
  nlinarith [norm_nonneg (LadderIdentify.approxCountdownMat n c n),
    norm_nonneg (uc_eval (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n) : Square n)]

/-! ## §4. Clifford+T, and the NAMED tension with the error bound. -/

/-- `SWAP = CNOT ; CNOT ; CNOT` is Clifford+T. -/
theorem swap_isCliffordT {dim : Nat} (a b : Nat) :
    IsCliffordT (BaseUCom.SWAP a b : BaseUCom dim) := by
  unfold BaseUCom.SWAP BaseUCom.CNOT
  exact IsCliffordT.seq IsCliffordT.cnot (IsCliffordT.seq IsCliffordT.cnot IsCliffordT.cnot)

/-- The bit-reversal cascade's loop is Clifford+T (every leaf is a `SWAP`, the tail is `SKIP`).
Well-founded induction on the fuel `n − i`, mirroring
`GidneyEkera2021.…EHSemiClassicalQFTToffoli.tGateCount_bit_reversal_swaps_loop`. -/
theorem bit_reversal_swaps_loop_isCliffordT (n : Nat) :
    ∀ i, IsCliffordT (FormalRV.SQIRPort.bit_reversal_swaps.loop n i) := by
  intro i
  induction hk : (n - i) using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    unfold FormalRV.SQIRPort.bit_reversal_swaps.loop
    split
    · rename_i h
      exact IsCliffordT.seq (swap_isCliffordT _ _) (ih (n - (i + 1)) (by omega) (i + 1) rfl)
    · exact skip_isCliffordT

/-- The repo's real bit-reversal SWAP cascade is Clifford+T. -/
theorem bit_reversal_swaps_isCliffordT (n : Nat) :
    IsCliffordT (FormalRV.SQIRPort.bit_reversal_swaps n : BaseUCom n) :=
  bit_reversal_swaps_loop_isCliffordT n 0

/-- One banded ladder is Clifford+T at cutoff `c ≤ 2`
(`AQFTCompile.compileLadder_isCliffordT` plus the Hadamard). -/
theorem bandedLadder_isCliffordT (n c t : Nat) (hc : c ≤ 2) :
    IsCliffordT (bandedLadder n c t) :=
  IsCliffordT.seq (compileLadder_isCliffordT c hc _) (IsCliffordT.gate1 (Or.inl rfl))

/-- The banded countdown is Clifford+T at cutoff `c ≤ 2`. -/
theorem bandedCountdown_isCliffordT (n c : Nat) (hc : c ≤ 2) :
    ∀ k, IsCliffordT (bandedCountdown n c k) := by
  intro k
  induction k with
  | zero => exact skip_isCliffordT
  | succ k ih => exact IsCliffordT.seq (bandedLadder_isCliffordT n c k hc) ih

/-- **★★ THE COMPILED LAYER IS EXACTLY CLIFFORD+T** for cutoff `c ≤ 2`: the bit-reversal cascade
is three CNOTs per swap, each surviving ladder rotation has depth `0` or `1` (i.e. is `CZ` or
controlled-`S†`), and every dropped rotation is `SKIP`.  No Solovay–Kitaev, no synthesis axiom. -/
theorem bandedQFTinvLayer_isCliffordT (n c : Nat) (hc : c ≤ 2) :
    IsCliffordT (bandedQFTinvLayer n c) :=
  IsCliffordT.seq (bit_reversal_swaps_isCliffordT n) (bandedCountdown_isCliffordT n c hc n)

/-- The error bound of §3 is informative (beats the trivial ceiling `‖U − V‖ ≤ 2` for two
contractions) exactly when `n · π < 2^c`. -/
theorem banded_bound_informative (n c : Nat) (h : (n : ℝ) * Real.pi < 2 ^ c) :
    (n : ℝ) * (2 * Real.pi / 2 ^ c) < 2 := by
  have hpow : (0 : ℝ) < 2 ^ c := by positivity
  have key : (n : ℝ) * (2 * Real.pi / 2 ^ c) = 2 * ((n : ℝ) * Real.pi) / 2 ^ c := by ring
  rw [key, div_lt_iff₀ hpow]
  linarith

/-- **★★ THE NAMED GAP.**  The two regimes are DISJOINT at width `n ≥ 2`:

* `bandedQFTinvLayer_isCliffordT` needs `c ≤ 2`;
* `banded_bound_informative` needs `n · π < 2^c`.

For `n ≥ 2` and `c ≤ 2` we have `n · π ≥ 2π > 6 > 4 ≥ 2^c`, so the hypotheses cannot both hold.
In words: **the exactly-Clifford+T compilation of this layer is never accuracy-informative at
width ≥ 2.**  Closing that needs rotation synthesis (Solovay–Kitaev / repeat-until-success),
which this repo deliberately declines to axiomatise (`Core/CliffordTRotations.lean`, the NOTE).
Recorded as a theorem so the tension cannot be forgotten. -/
theorem cliffordT_and_informative_incompatible (n c : Nat) (hc : c ≤ 2) (hn : 2 ≤ n) :
    ¬ ((n : ℝ) * Real.pi < 2 ^ c) := by
  intro h
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ c ≤ 2 ^ 2 := by
    exact pow_le_pow_right₀ (by norm_num) hc
  have : (6 : ℝ) < (n : ℝ) * Real.pi := by nlinarith
  norm_num at hpow
  linarith

/-! ## §5. ★ THE ANTI-ERASURE ANCHOR: at the lossless cutoff the compiled circuit IS the layer.

`uc_eval_seqFold` was written without mentioning the QFT, and this section is the evidence that
this was not decorative: it is instantiated a SECOND time, on a DIFFERENT circuit family — the
repo's own EXACT `SQIRPort.real_QFTinv_layer.countdown`, whose `hC0`/`hCs` come from the repo's
`countdown_zero` / `countdown_succ` rather than from a definition of ours.  The abstraction
needed no change to accommodate it.

The payoff is the anchor.  A compiler that ERASES (`compileLadder := SKIP`) satisfies every
well-formedness and Clifford+T claim in §4, and even satisfies §3's bound vacuously at large `c`
if the bound were the only requirement.  It cannot satisfy this: at cutoff `c = n` the compiled
circuit's semantics is EXACTLY the real layer's, and the right-hand side is computed from the
SOURCE circuit. -/

/-- The exact countdown's matrix recursion — the `c → ∞` shadow of `approxCountdownMat`. -/
noncomputable def exactCountdownMat (n : Nat) : Nat → Square n
  | 0 => 1
  | k + 1 => exactCountdownMat n k
      * (uc_eval (FormalRV.SQIRPort.inverse_qft_phase_ladder n k : BaseUCom n) : Square n)

/-- **INSTANCE 2 of `uc_eval_seqFold`** — on the repo's REAL exact countdown.  Different circuit
family, different step gate, unchanged abstraction; `hC0` and `hCs` are the repo's own
`countdown_zero` / `countdown_succ`. -/
theorem uc_eval_exactCountdown (n : Nat) (hn : 0 < n) :
    ∀ k, (uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n k : BaseUCom n) : Square n)
        = exactCountdownMat n k :=
  uc_eval_seqFold hn (FormalRV.SQIRPort.real_QFTinv_layer.countdown n) (exactCountdownMat n)
    (fun k => FormalRV.SQIRPort.inverse_qft_phase_ladder n k)
    (FormalRV.SQIRPort.countdown_zero n) (FormalRV.SQIRPort.countdown_succ n)
    rfl (fun _ => rfl)

/-- At cutoff `n` nothing is dropped (the deepest depth in `ladderRots n k` is `n − 1 − k < n`),
so the two recursions coincide. -/
theorem approxCountdownMat_full_cutoff (n : Nat) (hn : 0 < n) :
    ∀ k, LadderIdentify.approxCountdownMat n n k = exactCountdownMat n k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show LadderIdentify.approxCountdownMat n n k
          * ((uc_eval (BaseUCom.H k : BaseUCom n) : Square n)
              * uc_eval (compileLadder n (LadderIdentify.ladderRots n k) : BaseUCom n))
        = exactCountdownMat n k
          * (uc_eval (FormalRV.SQIRPort.inverse_qft_phase_ladder n k : BaseUCom n) : Square n)
      rw [ih, LadderIdentify.inverse_qft_phase_ladder_eq_H_mul_compileLadder n k n hn
        (Nat.sub_le n k)]

/-- **★★★ THE ANCHOR.**  At the lossless cutoff `c = n` the compiled circuit is not merely
*close* to the real inverse-QFT layer — its semantics IS the real layer's:

    uc_eval (bandedQFTinvLayer n n) = uc_eval (SQIRPort.real_QFTinv_layer n).

The right-hand side is the SOURCE circuit, so no compiler that discards its input can satisfy
this, however well it scores on well-typedness, Clifford+T-ness, or a loose error bound.  It also
certifies that `bandedQFTinvLayer` really is a compilation OF THIS LAYER rather than an unrelated
circuit that happens to sit within `n · 2π/2^c` of it. -/
theorem bandedQFTinvLayer_exact_at_full_cutoff (n : Nat) (hn : 0 < n) :
    (uc_eval (bandedQFTinvLayer n n) : Square n)
      = uc_eval (FormalRV.SQIRPort.real_QFTinv_layer n : BaseUCom n) := by
  rw [uc_eval_bandedQFTinvLayer n n hn, approxCountdownMat_full_cutoff n hn n,
      ← uc_eval_exactCountdown n hn n, FormalRV.SQIRPort.real_QFTinv_layer_decomp,
      LadderProd.uc_eval_seq]

/-! ## §6. The D side — `RealDictionary.countdownLSB` welded to the same real circuit.

`RealDictionary.real_QFTinv_layer_dictionary` has the same shape of defect: its right-hand side
`(√2/2)^n • (revPerm n * countdownLSB n n)` is a MATRIX RECURSION.  `revPerm n` is already a real
circuit's semantics (`RealDictionary.bit_reversal_swaps_eq_revPerm`); `countdownLSB` is not, and
identifying it with a circuit would need an LSB-convention rotation IR that does not exist in the
repo (named, not hidden: `PauliRotation.hadSum` and `Dictionary.cphaseLSB` are raw matrices).

What CAN be closed here, and is, is the weld in the useful direction: the LSB matrix recursion is
within `n · 2π/2^c` of an ACTUAL circuit — the same `bandedQFTinvLayer` as the C side. -/

/-- **★★ THE D-SIDE WELD.**  The LSB-convention matrix recursion `RealDictionary.countdownLSB`,
scaled and bit-reversed as `real_QFTinv_layer_dictionary` says, is within `n · 2π/2^c` of the
REAL CIRCUIT `bandedQFTinvLayer n c`.  So `countdownLSB` is no longer only related to another
matrix expression: it is pinned, with an explicit error, to a `BaseUCom n` term. -/
theorem real_QFTinv_layer_dictionary_circuit (n c : Nat) (hn : 0 < n) (hc : 1 ≤ c) :
    ‖(Real.sqrt 2 / 2 : ℂ) ^ n
          • (Dictionary.revPerm n * RealDictionary.countdownLSB n n)
        - uc_eval (bandedQFTinvLayer n c)‖
      ≤ (n : ℝ) * (2 * Real.pi / 2 ^ c) := by
  rw [← RealDictionary.real_QFTinv_layer_dictionary n hn]
  exact real_QFTinv_layer_banded_error_circuit n c hn hc

/-! ## §7. Non-vacuity.

`#verify_clean` sees axioms, not satisfiability.  §0's `#guard`s already exhibit a cutoff at which
rotations are genuinely DROPPED; here is the joint witness as a Prop, at `n = 3`, `c = 2`, where
`bandedQFTinvLayer 3 2` is simultaneously Clifford+T AND a strict approximation (the depth-2
rotation of target `0` is dropped). -/

/-- Joint witness at `n = 3`, `c = 2`: the hypotheses of §3 (`0 < n`, `1 ≤ c`) and of §4
(`c ≤ 2`) all hold, and the cutoff genuinely drops a rotation — the compiled ladder for target `0`
keeps only the depth-1 rotation out of the two the exact ladder has. -/
theorem layer_weld_hypotheses_witness :
    (0 : ℕ) < 3 ∧ (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 2 ∧
    (LadderIdentify.ladderRots 3 0).map (fun r => r.m) = [1, 2] ∧
    ((LadderIdentify.ladderRots 3 0).filter (fun r => decide (¬ r.m < 2))).length = 1 ∧
    word (skelBandedLayer 3 2) ≠ word (skelBandedLayer 3 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩

/-! ## §8. Gates. -/

#verify_clean FormalRV.Descent.LayerWeld.uc_eval_seqFold
#verify_clean FormalRV.Descent.LayerWeld.uc_eval_exactCountdown
#verify_clean FormalRV.Descent.LayerWeld.approxCountdownMat_full_cutoff
#verify_clean FormalRV.Descent.LayerWeld.bandedQFTinvLayer_exact_at_full_cutoff
#verify_clean FormalRV.Descent.LayerWeld.uc_eval_bandedLadder
#verify_clean FormalRV.Descent.LayerWeld.uc_eval_bandedCountdown
#verify_clean FormalRV.Descent.LayerWeld.uc_eval_bandedQFTinvLayer
#verify_clean FormalRV.Descent.LayerWeld.real_QFTinv_layer_banded_error_circuit
#verify_clean FormalRV.Descent.LayerWeld.norm_uc_eval_bandedQFTinvLayer_le_one
#verify_clean FormalRV.Descent.LayerWeld.swap_isCliffordT
#verify_clean FormalRV.Descent.LayerWeld.bit_reversal_swaps_loop_isCliffordT
#verify_clean FormalRV.Descent.LayerWeld.bit_reversal_swaps_isCliffordT
#verify_clean FormalRV.Descent.LayerWeld.bandedLadder_isCliffordT
#verify_clean FormalRV.Descent.LayerWeld.bandedCountdown_isCliffordT
#verify_clean FormalRV.Descent.LayerWeld.bandedQFTinvLayer_isCliffordT
#verify_clean FormalRV.Descent.LayerWeld.banded_bound_informative
#verify_clean FormalRV.Descent.LayerWeld.cliffordT_and_informative_incompatible
#verify_clean FormalRV.Descent.LayerWeld.real_QFTinv_layer_dictionary_circuit
#verify_clean FormalRV.Descent.LayerWeld.layer_weld_hypotheses_witness

end FormalRV.Descent.LayerWeld
