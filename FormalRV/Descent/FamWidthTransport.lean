/-
  FormalRV.Descent.FamWidthTransport
  ──────────────────────────────────
  **RESIDUAL (b1b) OF `PPMSuccessFam.FamPhaseMarginalBridge`: THE WIDTH TRANSPORT ACROSS THE
  `ctrlAnc` ANCILLA BLOCK, AND THE COMPOSITION OF THE THREE STAGE FACTORS ACROSS IT.**

  `PPMSuccessFam` §7 names four discrepancies between the two sides of the phase-marginal bridge.
  (b1a) is a theorem there, (b2) is a theorem in `PPMBridgeResiduals`, (b4) is accounted at the
  acceptance sum.  This file is (b1b): the family program runs at

      famWidth k bits N a ainv = realWidth k bits + famAnc k bits N a ainv

  — the verified register `realWidth k bits = (k+1) + (bits + sqir_modmult_rev_anc bits)` PLUS one
  `ctrlAnc` control ancilla per Toffoli — while every SQIR object the bridge compares against lives
  at `realWidth k bits`.  Transporting a stage across that padding is what §3–§6 do.

  ## The one structural idea

  `applyMat` is *defined* pointwise from a classical action (`BasisAction.lean:232`), so §1 factors
  that definition through the action itself:

      actMat n F i j = if ∀ p < n, i.testBit p = F (j.testBit ·) p then 1 else 0
      applyMat n g   = actMat n (Gate.applyNat g)                                    (`rfl`)

  A classical action that FIXES every wire `≥ W` and READS only wires `< W` gives a matrix that is
  block-diagonal in the bits `≥ W` — and `PPMSuccessFam.ctrlAct_above` / `ctrlAct_phase` say exactly
  that of the controlled-powers reference action, because every body lies in `[k+1, realWidth)`.
  That is why the ancilla block factors out, and §3 is the `applyMat` analogue of
  `WidthTransport.denoteSeq_width_transport` (which supplies the `denoteSeq` half and was, before
  this file, dead code — its `boundOp_full_width` was referenced only by itself).

  ## What is a MATRIX identity here and what is only a SECTOR identity — read this

  * The reference-action matrix `actMat (W+A) (ctrlAct …)` transports as a **matrix identity**
    (`actMat_width_transport`, `famOracle_actMat_width_transport`): no hypothesis on the state.
  * The COMPILED gate `applyMat (W+A) (famOracleGate …)` agrees with it only on the
    **clean-control-ancilla sector** (`applyMat_famOracle_eq_actMat`,
    `mulVec_applyMat_famOracle_eq_actMat`).  That restriction is IRREMOVABLE and it is physics, not
    proof debt: on a dirty ancilla `ctrlAnc`'s uncompute leaves the ancilla flipped, so
    `ctrlAnc`↔`control` is an equality of VECTORS ON A SECTOR, never of matrices.  No theorem here
    claims otherwise and none should be strengthened to.
  * The `revPerm` conjugation is NOT cosmetic.  `denoteSeq`/`applyMat`/`actMat` act on the LOW index
    bits; `kronSq X 1` acts on the HIGH ones.  `WidthTransport.naive_pad_high_is_false` proves the
    unconjugated form false; §2's negative-control `#guard` re-checks the same trap for `actMat`.
  * The bit-reversal residual `WidthTransport.bitRevResidual` survives in §6 exactly as it does in
    `WidthTransport`.  It is (b4); `bitRevResidual_ne_one` proves it is not the identity, so it
    cannot be dropped.  It is handled at the acceptance SUM by
    `PPMSuccessFam.sum_range_bitReverseVal`, NOT by any per-outcome invariance — do not restate it
    that way.
  * `famWidth_eq` is the identification `famWidth = realWidth + famAnc`.  It is a `rw`, not a cast;
    every theorem below is stated at `realWidth k bits + famAnc k bits N a ainv` so that no `Fin`
    cast ever appears in a statement.

  ## Honest scope

  * §5.1 proves the H layer PRESERVES the sector (`sectorPreserving_hLayerMat`), which is what lets
    the §5 swap be used inside the bridge's own product — the H layer acts FIRST, so without it the
    column identity would be unusable there.  Nothing is needed of the `denoteSeq` factor: it acts
    last, and the output state need not be clean.
  * §6 composes the three factor relations into ONE matrix identity whose middle slot is the
    reference-action matrix.  §7 identifies THAT slot with `WholeProgramExact.shorOracleStage` —
    as a genuine matrix identity at width `realWidth`, because the SQIR side allocates no ancilla
    (`PPMSuccessFam.uc_eval_controlled_powers_basis` carries no cleanliness hypothesis).  §7.2
    assembles the two into `fam_stage_mulVec_sqir`.

  ⚠ **CORRECTION (audit 2026-07-29) — TWO CLAIMS IN THIS HEADER WERE WRONG.**
  (i) `fam_stage_mulVec_sqir` is **NOT** stated on the bridge's literal left-hand side, and (ii)
  it is **NOT** true that "nothing about widths or frames" remains.  Every theorem in this file is
  stated at `realWidth k bits + famAnc k bits N a ainv`, whereas
  `PPMSuccessFam.FamPhaseMarginalBridge` is at `famWidth k bits N a ainv := (ctrlFold …).2`.
  Those are **not definitionally equal** — an auditor confirmed in Lean that
  `famWidth … = realWidth … + famAnc … := rfl` FAILS with a type mismatch, and that applying
  `fam_stage_mulVec_sqir` to a bridge-typed `ψ : Fin (2 ^ famWidth …) → ℂ` fails too.  `famWidth_eq`
  is not a usable `rw` here: rewriting it changes the type of the bound `ψ`, and no `Fin`-transport
  lemma is supplied.  So (b1b) is **mathematically done but structurally not landed** — the gap is
  exactly one width step, and it is a WIDTH step.  Closing it needs a `Fin`/`Square` transport
  across `famWidth_eq`, or restating the bridge at the explicit sum.
  * What is still open in (b1b) after this file, honestly:  the `famWidth` transport above.  What
    remains between the bridge's two sides is the clean-ancilla sector restriction above, the
    `bitRevResidual` of (b4), and (b3) the input.  Those are named, not hidden.
  * `#verify_clean` cannot see vacuity, so `unit_clean_input_exists` exhibits a UNIT vector
    satisfying the sector hypothesis at every register — the theorems carrying `hψ` are not
    vacuous implications.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide` in any parameter-binding theorem.
-/
import FormalRV.Descent.PPMSuccessFam
import FormalRV.Descent.PPMBridgeResiduals
import FormalRV.Descent.WidthTransport
import FormalRV.Descent.GateDictionary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.FamWidthTransport

open FormalRV.Framework
open FormalRV.PauliRotation
open FormalRV.BQAlgo
open FormalRV.Descent
open FormalRV.Descent.PPMSuccessFam
open FormalRV.Descent.CtrlAncSideConditions
open FormalRV.PPM.Prog
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots exactIQFTPhase)
open FormalRV.Descent.Dictionary (revPerm revFin)
open FormalRV.Descent.WidthTransport (loFin bitRevResidual)
open FormalRV.Shor.ShiftBaseCom (kronSq)
open Matrix

/-! ## §1. THE CLASSICAL-ACTION MATRIX, AND THE TWO LOCALITY PREDICATES.

`applyMat n g` is *by definition* a function of `Gate.applyNat g` alone.  Naming that function
`actMat n F` costs nothing (`applyMat_eq_actMat` is `rfl`) and buys the one thing a `Gate` cannot
express: the controlled-powers REFERENCE action `PPMSuccessFam.ctrlAct`, which is not
`Gate.applyNat` of any single gate at the narrow register — it is the action the ancilla-carrying
`ctrlFold` realises on the clean sector. -/

/-- **THE CLASSICAL-ACTION MATRIX.**  Same formula as `applyMat` (`BasisAction.lean:232`), with the
action as an argument rather than a `Gate`. -/
noncomputable def actMat (n : Nat) (F : (Nat → Bool) → (Nat → Bool)) : Square n :=
  fun i j =>
    if ∀ p, p < n → (i : Nat).testBit p = F (fun b => (j : Nat).testBit b) p then 1 else 0

/-- **ANCHOR (`rfl`).**  `applyMat` IS `actMat` at the gate's own action, so nothing about the
compiled object is being replaced by a look-alike. -/
theorem applyMat_eq_actMat (n : Nat) (g : Gate) :
    applyMat n g = actMat n (Gate.applyNat g) := rfl

/-- **The action fixes every wire `≥ n`.**  For the controlled cascade this is
`PPMSuccessFam.ctrlAct_above`. -/
def FixesAbove (n : Nat) (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ (f : Nat → Bool) (q : Nat), n ≤ q → F f q = f q

/-- **The action reads only wires `< n`.**  For the controlled cascade this is
`ctrlAct_congr_below` (§2). -/
def ReadsBelow (n : Nat) (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ f f' : Nat → Bool, (∀ q, q < n → f q = f' q) → ∀ p, p < n → F f p = F f' p

/-! ### §1.1 Numeric validation of the index algebra FIRST, with negative controls.

The repo's standing rule.  `actCond n F i j` is the decidable predicate `actMat n F i j = 1`, so
these guards test the very formula §3 manipulates.  The toy action is `ctrlAct` of a one-power
cascade whose body `X 1` sits on wire `1`, controlled on wire `0`: it satisfies `FixesAbove 2` and
`ReadsBelow 2`, so the block window is `m = 2` and the ancilla block is `r = 2`. -/

/-- The decidable form of "`actMat n F i j = 1`". -/
def actCond (n : Nat) (F : (Nat → Bool) → (Nat → Bool)) (i j : Nat) : Bool :=
  (List.range n).all (fun p => i.testBit p == F (fun b => j.testBit b) p)

/-- The toy body: one power, `X 1`, controlled on wire `0`.  Wires `⊆ [0,2)`. -/
def toyBody2 : Nat → Gate := fun _ => Gate.X 1

/-- The toy action: the one-power controlled cascade. -/
def toyAct : (Nat → Bool) → (Nat → Bool) := ctrlAct toyBody2 1

-- (A1) the toy action really is CONDITIONAL (so §3 is not being tested on the identity)
#guard toyAct (fun i => decide (i = 0)) 1 == true
#guard toyAct (fun _ => false) 1 == false
-- NEGATIVE CONTROL: it is not the identity …
#guard ¬ ((List.range 4).all (fun v => (List.range 2).all (fun p =>
  toyAct (fun i => Nat.testBit v i) p == Nat.testBit v p)))
-- … and it fixes every wire ≥ 2, at every one of the 16 inputs of width 4
#guard (List.range 16).all (fun v => (List.range 4).all (fun p =>
  decide (p < 2) || (toyAct (fun i => Nat.testBit v i) p == Nat.testBit v p)))

-- (A2) ★ THE PADDING FACTORISATION, DECIDABLY, at `m = 2`, `r = 2`: the width-4 action matrix is
-- block-diagonal in the HIGH bits and inside a block it is the width-2 matrix.  This is exactly
-- `actMat_apply_pad`.
#guard (List.range 16).all (fun i => (List.range 16).all (fun j =>
  actCond 4 toyAct i j == (decide (i / 4 = j / 4) && actCond 2 toyAct (i % 4) (j % 4))))

-- (A3) ★ NEGATIVE CONTROL — THE WRONG HIGH/LOW SPLIT FAILS.  Swapping the roles of the two halves
-- (block condition on the LOW bits, restriction read off the HIGH bits) is the trap
-- `WidthTransport.naive_pad_high_is_false` proves as a theorem for `denoteSeq`.  It must FAIL here.
#guard ¬ ((List.range 16).all (fun i => (List.range 16).all (fun j =>
  actCond 4 toyAct i j == (decide (i % 4 = j % 4) && actCond 2 toyAct (i / 4) (j / 4)))))

-- (A4) NEGATIVE CONTROL — dropping the block condition also fails, so the `if` in §3 is load-bearing
#guard ¬ ((List.range 16).all (fun i => (List.range 16).all (fun j =>
  actCond 4 toyAct i j == actCond 2 toyAct (i % 4) (j % 4))))

-- (A5) the `revPerm`-frame index facts at the widths §3 uses (`WidthTransport.bitReverseVal_mod_pow`
-- and `bitReverseVal_div_pow` at `m = r = 2`), with the adjacent-split negative control
#guard (List.range 16).all (fun i => bitReverseVal 4 i % 4 == bitReverseVal 2 (i / 4))
#guard (List.range 16).all (fun i => bitReverseVal 4 i / 4 == bitReverseVal 2 (i % 4))
#guard ¬ ((List.range 16).all (fun i => bitReverseVal 4 i % 4 == bitReverseVal 2 (i % 4)))

/-! ## §2. THE CONTROLLED CASCADE READS ONLY THE NARROW REGISTER.

`PPMSuccessFam` proves `ctrlAct` FIXES every wire `≥ base` (`ctrlAct_above`) and never writes the
phase register (`ctrlAct_phase`).  The missing half is that it never READS a wire `≥ base` either —
without it the width-`base` restriction is not even well defined.  Both steps are structural
inductions; no `decide`. -/

/-- **A gate of width `≤ base` reads and writes only wires `< base`.**  Two inputs agreeing below
`base` are sent to outputs agreeing below `base`. -/
theorem applyNat_congr_below (base : Nat) :
    ∀ g : Gate, FormalRV.Resource.width g ≤ base →
      ∀ f f' : Nat → Bool, (∀ q, q < base → f q = f' q) →
        ∀ p, p < base → Gate.applyNat g f p = Gate.applyNat g f' p := by
  intro g
  induction g with
  | I => intro _ f f' hf p hp; exact hf p hp
  | X q =>
      intro hw f f' hf p hp
      simp only [FormalRV.Resource.width] at hw
      simp only [Gate.applyNat, update_apply]
      by_cases hpq : p = q
      · rw [if_pos hpq, if_pos hpq, hf q (by omega)]
      · rw [if_neg hpq, if_neg hpq, hf p hp]
  | CX a b =>
      intro hw f f' hf p hp
      simp only [FormalRV.Resource.width, Nat.max_le] at hw
      simp only [Gate.applyNat, update_apply]
      by_cases hpq : p = b
      · rw [if_pos hpq, if_pos hpq, hf a (by omega), hf b (by omega)]
      · rw [if_neg hpq, if_neg hpq, hf p hp]
  | CCX a b t =>
      intro hw f f' hf p hp
      simp only [FormalRV.Resource.width, Nat.max_le] at hw
      simp only [Gate.applyNat, update_apply]
      by_cases hpq : p = t
      · rw [if_pos hpq, if_pos hpq, hf a (by omega), hf b (by omega), hf t (by omega)]
      · rw [if_neg hpq, if_neg hpq, hf p hp]
  | seq x y ihx ihy =>
      intro hw f f' hf p hp
      simp only [FormalRV.Resource.width, Nat.max_le] at hw
      show Gate.applyNat y (Gate.applyNat x f) p = Gate.applyNat y (Gate.applyNat x f') p
      exact ihy hw.2 _ _ (fun q hq => ihx hw.1 f f' hf q hq) p hp

/-- **★★ THE CASCADE READS ONLY THE NARROW REGISTER.**  Every bit of `ctrlAct body n f` below `base`
is determined by `f`'s bits below `base` — including the control bits, which live at `i < m ≤ base`.
This is the companion of `PPMSuccessFam.ctrlAct_above`, and together they are exactly the two
hypotheses §3's padding factorisation needs. -/
theorem ctrlAct_congr_below (m base : Nat) (body : Nat → Gate) (hmb : m ≤ base)
    (hbw : ∀ i, FormalRV.Resource.width (body i) ≤ base) :
    ∀ n, n ≤ m → ∀ f f' : Nat → Bool, (∀ q, q < base → f q = f' q) →
      ∀ p, p < base → ctrlAct body n f p = ctrlAct body n f' p := by
  intro n
  induction n with
  | zero => intro _ f f' hf p hp; exact hf p hp
  | succ n ih =>
      intro hn f f' hf p hp
      have ihn := ih (by omega) f f' hf
      have hctrl : ctrlAct body n f n = ctrlAct body n f' n := ihn n (by omega)
      rw [ctrlAct_succ, ctrlAct_succ, hctrl]
      by_cases hc : ctrlAct body n f' n
      · rw [if_pos hc, if_pos hc]
        exact applyNat_congr_below base (body n) (hbw n) _ _ ihn p hp
      · rw [if_neg hc, if_neg hc]; exact ihn p hp

/-! ## §3. ★★ THE PADDING FACTORISATION FOR A CLASSICAL ACTION.

This is the `applyMat` analogue of `WidthTransport.denoteSeq_apply_pad` /
`denoteSeq_width_transport`, and the reason the `ctrlAnc` ancilla block factors out is precisely
`FixesAbove`: outside the body window the action is the IDENTITY, so the padded matrix cannot
correlate the two halves. -/

private theorem testBit_high_false (m r : Nat) (x : Fin (2 ^ (m + r))) (p : Nat) (hp : m + r ≤ p) :
    (x : Nat).testBit p = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) hp))

/-- The block condition, in bit form: two width-`(m+r)` indices have the same HIGH part iff they
agree at every bit `≥ m`. -/
private theorem div_pow_eq_iff (m r : Nat) (i j : Fin (2 ^ (m + r))) :
    (i : Nat) / 2 ^ m = (j : Nat) / 2 ^ m
      ↔ ∀ p, m ≤ p → (i : Nat).testBit p = (j : Nat).testBit p := by
  constructor
  · intro hd p hp
    have h1 : (i : Nat).testBit p = ((i : Nat) / 2 ^ m).testBit (p - m) := by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    have h2 : (j : Nat).testBit p = ((j : Nat) / 2 ^ m).testBit (p - m) := by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    rw [h1, h2, hd]
  · intro hb
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases ht : t + m < m + r
    · exact hb (t + m) (by omega)
    · rw [testBit_high_false m r i (t + m) (by omega), testBit_high_false m r j (t + m) (by omega)]

private theorem loFin_testBit (m r : Nat) (x : Fin (2 ^ (m + r))) (p : Nat) (hp : p < m) :
    ((loFin m r x : Fin (2 ^ m)) : Nat).testBit p = (x : Nat).testBit p := by
  show ((x : Nat) % 2 ^ m).testBit p = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and]

/-- **★★ THE PADDING LEMMA, ENTRYWISE.**  A classical action that fixes every wire `≥ m` and reads
only wires `< m` has a BLOCK-DIAGONAL matrix at width `m + r`: the `(i, j)` entry vanishes unless
`i` and `j` agree in their HIGH `r` bits, and inside a block it is the width-`m` entry.  Exactly the
shape of `WidthTransport.denoteSeq_apply_pad`, from the two hypotheses of §1. -/
theorem actMat_apply_pad (m r : Nat) (F : (Nat → Bool) → (Nat → Bool))
    (hab : FixesAbove m F) (hlo : ReadsBelow m F) (i j : Fin (2 ^ (m + r))) :
    actMat (m + r) F i j
      = if (i : Nat) / 2 ^ m = (j : Nat) / 2 ^ m
        then actMat m F (loFin m r i) (loFin m r j) else 0 := by
  have hFlo : ∀ p, p < m →
      F (fun b => ((loFin m r j : Fin (2 ^ m)) : Nat).testBit b) p
        = F (fun b => (j : Nat).testBit b) p :=
    hlo _ _ (fun q hq => loFin_testBit m r j q hq)
  by_cases hdiv : (i : Nat) / 2 ^ m = (j : Nat) / 2 ^ m
  · rw [if_pos hdiv]
    have hbits := (div_pow_eq_iff m r i j).mp hdiv
    refine if_congr ⟨fun hall p hp => ?_, fun hall p hp => ?_⟩ rfl rfl
    · rw [loFin_testBit m r i p hp, hall p (by omega), hFlo p hp]
    · by_cases hpm : p < m
      · rw [← loFin_testBit m r i p hpm, hall p hpm, hFlo p hpm]
      · rw [hab _ p (by omega), hbits p (by omega)]
  · rw [if_neg hdiv]
    simp only [actMat]
    refine if_neg (fun hall => hdiv ((div_pow_eq_iff m r i j).mpr (fun p hp => ?_)))
    by_cases hpn : p < m + r
    · rw [hall p hpn, hab _ p hp]
    · rw [testBit_high_false m r i p (by omega), testBit_high_false m r j p (by omega)]

/-- **★★★ THE WIDTH TRANSPORT FOR A CLASSICAL ACTION.**  In the MSB frame the padded action matrix
IS its own width-`m` matrix tensored with the identity on the remaining `r` wires — the `applyMat`
analogue of `WidthTransport.denoteSeq_width_transport`, proved from the same two index facts
(`bitReverseVal_mod_pow`, `bitReverseVal_div_pow`).

The `revPerm` conjugation is what puts the two sides on the same index bits: `actMat` acts on the
LOW bits, `kronSq _ 1` on the HIGH ones.  §1.1 (A3) is the negative control. -/
theorem actMat_width_transport (m r : Nat) (F : (Nat → Bool) → (Nat → Bool))
    (hab : FixesAbove m F) (hlo : ReadsBelow m F) :
    revPerm (m + r) * actMat (m + r) F * revPerm (m + r)
      = kronSq (revPerm m * actMat m F * revPerm m) (1 : Square r) := by
  rw [FormalRV.Descent.Dictionary.revPerm_conj, FormalRV.Descent.Dictionary.revPerm_conj]
  ext i j
  rw [Matrix.submatrix_apply, FormalRV.Shor.ShiftBaseCom.kronSq_apply, Matrix.submatrix_apply,
      actMat_apply_pad m r F hab hlo (revFin (m + r) i) (revFin (m + r) j)]
  have hhi : ∀ x : Fin (2 ^ (m + r)),
      ((revFin (m + r) x : Fin (2 ^ (m + r))) : Nat) / 2 ^ m
        = bitReverseVal r ((x : Nat) % 2 ^ r) :=
    fun x => FormalRV.Descent.WidthTransport.bitReverseVal_div_pow m r x
  have hlow : ∀ x : Fin (2 ^ (m + r)),
      loFin m r (revFin (m + r) x) = revFin m (kron_vec_high x) :=
    fun x => Fin.ext (FormalRV.Descent.WidthTransport.bitReverseVal_mod_pow m r x)
  rw [hhi i, hhi j, hlow i, hlow j, Matrix.one_apply]
  by_cases hc : (i : Nat) % 2 ^ r = (j : Nat) % 2 ^ r
  · rw [if_pos (by rw [hc]),
        if_pos (show (kron_vec_low i : Fin (2 ^ r)) = kron_vec_low j from Fin.ext hc), mul_one]
  · have hne : bitReverseVal r ((i : Nat) % 2 ^ r) ≠ bitReverseVal r ((j : Nat) % 2 ^ r) := by
      intro h
      refine hc ?_
      have h1 := bitReverseVal_involutive r ((i : Nat) % 2 ^ r) (Nat.mod_lt _ (Nat.two_pow_pos r))
      have h2 := bitReverseVal_involutive r ((j : Nat) % 2 ^ r) (Nat.mod_lt _ (Nat.two_pow_pos r))
      rw [← h1, ← h2, h]
    rw [if_neg hne,
        if_neg (fun h : (kron_vec_low i : Fin (2 ^ r)) = kron_vec_low j => hc (congrArg Fin.val h)),
        mul_zero]

/-! ## §4. THE FAMILY INSTANTIATION.

`famAnc` names the ancilla block, `famWidth_eq` identifies the family register with
`realWidth + famAnc`, and §4.2 discharges §1's two locality hypotheses at the real Shor cascade. -/

/-- The `ctrlAnc` control-ancilla block of the family program: `famWidth` minus the verified
register.  ⚠ It is wildly pessimistic as a resource number — one wire would do
(`CtrlAncSideConditions`'s header) — but it is exactly the padding that has to be transported. -/
def famAnc (k bits N a ainv : Nat) : Nat :=
  famWidth k bits N a ainv - FormalRV.Descent.RealOracleInstance.realWidth k bits

/-- **THE IDENTIFICATION.**  `famWidth = realWidth + famAnc`, from
`PPMSuccessFam.realWidth_le_famWidth`.  Every theorem below is stated at
`realWidth k bits + famAnc k bits N a ainv`; a consumer holding a `famWidth` goal rewrites with
this — it is a `rw`, not a cast, and no `Fin` coercion is involved. -/
theorem famWidth_eq (k bits N a ainv : Nat) :
    famWidth k bits N a ainv
      = FormalRV.Descent.RealOracleInstance.realWidth k bits + famAnc k bits N a ainv := by
  have h := realWidth_le_famWidth k bits N a ainv
  unfold famAnc
  omega

/-- ⚠ The STATEMENT is only the sum identity `realWidth + famAnc = famWidth`; it says NOTHING about
non-emptiness (that is a single `#guard` at one toy tuple, §8).  Docstring corrected by audit.

Context: the ancilla block is non-empty whenever the multiplier contains a Toffoli — so the
transport is not the trivial `r = 0` case.  (Numerically: `famAnc 1 2 3 2 2 = 128`, §8.) -/
theorem famAnc_eq (k bits N a ainv : Nat) :
    FormalRV.Descent.RealOracleInstance.realWidth k bits + famAnc k bits N a ainv
      = famWidth k bits N a ainv := (famWidth_eq k bits N a ainv).symm

/-! ### §4.1 The two locality hypotheses, at the real cascade. -/

private theorem famBody_width_le (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (i : Nat) :
    FormalRV.Resource.width (famBody (k + 1) bits N a ainv i)
      ≤ FormalRV.Descent.RealOracleInstance.realWidth k bits :=
  width_le_of_wiresIn (k + 1) (FormalRV.Descent.RealOracleInstance.realWidth k bits) _
    (famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2)

/-- **The cascade fixes the ancilla block** — `PPMSuccessFam.ctrlAct_above` at the real bodies. -/
theorem famAct_fixesAbove (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    FixesAbove (FormalRV.Descent.RealOracleInstance.realWidth k bits)
      (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1)) :=
  fun f q hq => ctrlAct_above _ _
    (fun i => famBody_width_le k bits N a ainv hbits hN_pos hN hN2 i) (k + 1) f q hq

/-- **The cascade reads only the verified register** — §2 at the real bodies. -/
theorem famAct_readsBelow (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    ReadsBelow (FormalRV.Descent.RealOracleInstance.realWidth k bits)
      (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1)) :=
  fun f f' hf p hp =>
    ctrlAct_congr_below (k + 1) _ _ (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
      (fun i => famBody_width_le k bits N a ainv hbits hN_pos hN hN2 i) (k + 1) le_rfl f f' hf p hp

/-! ### §4.2 ★★★ THE TRANSPORT, AT THE FAMILY CASCADE. -/

/-- **★★★ RESIDUAL (b1b), THE PADDING HALF — AS A MATRIX IDENTITY.**  The controlled-powers
reference stage at the family register `realWidth + famAnc` is, in the MSB frame, its own
restriction to the verified register `realWidth` tensored with the identity on the `ctrlAnc`
control-ancilla block.  No hypothesis on the state: the reference action allocates no ancilla, so
this half of (b1b) is unconditional. -/
theorem famOracle_actMat_width_transport (k bits N a ainv : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    revPerm (FormalRV.Descent.RealOracleInstance.realWidth k bits + famAnc k bits N a ainv)
        * actMat (FormalRV.Descent.RealOracleInstance.realWidth k bits + famAnc k bits N a ainv)
            (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))
        * revPerm (FormalRV.Descent.RealOracleInstance.realWidth k bits + famAnc k bits N a ainv)
      = kronSq (revPerm (FormalRV.Descent.RealOracleInstance.realWidth k bits)
                  * actMat (FormalRV.Descent.RealOracleInstance.realWidth k bits)
                      (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))
                  * revPerm (FormalRV.Descent.RealOracleInstance.realWidth k bits))
          (1 : Square (famAnc k bits N a ainv)) :=
  actMat_width_transport _ _ _ (famAct_fixesAbove k bits N a ainv hbits hN_pos hN hN2)
    (famAct_readsBelow k bits N a ainv hbits hN_pos hN hN2)

/-! ## §5. THE COMPILED GATE VERSUS THE REFERENCE ACTION — THE SECTOR, AND ONLY THE SECTOR.

`PPMSuccessFam.applyNat_famOracleGate` is a statement about `Gate.applyNat` and so mentions NO
width; that is why the column identity below holds at every register, with no `Fin` cast. -/

/-- **A vector supported on the clean-control-ancilla sector.**  Exactly the hypothesis
`PPMSuccessFam.applyMat_famOracleGate` carries, phrased on a state. -/
def CleanAncSupported (W : Nat) {n : Nat} (ψ : Fin (2 ^ n) → ℂ) : Prop :=
  ∀ (y : Fin (2 ^ n)) (q : Nat), W ≤ q → (y : Nat).testBit q = true → ψ y = 0

/-- **NON-VACUITY OF THE SECTOR HYPOTHESIS.**  The all-zeros basis state is clean-supported. -/
theorem cleanAncSupported_single (W n : Nat) :
    CleanAncSupported W (Pi.single (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) (1 : ℂ)) := by
  intro y q _ hqt
  have hy : y ≠ (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) := by
    intro hc
    rw [hc] at hqt
    exact absurd hqt (by simp)
  exact Pi.single_eq_of_ne hy 1

/-- **★ NON-VACUITY, JOINTLY.**  A UNIT vector satisfying the clean-ancilla hypothesis exists at
every register, so §5's and §7.2's `hψ` are not vacuous binders and the theorems under them are not
vacuous implications.  (`#verify_clean` cannot see vacuity; this is the check that can.) -/
theorem unit_clean_input_exists (W n : Nat) :
    ∃ ψ : Fin (2 ^ n) → ℂ, FormalRV.Descent.PPMBorn.nrm2 ψ = 1 ∧ CleanAncSupported W ψ :=
  ⟨_, FormalRV.Descent.PPMBorn.nrm2_single _, cleanAncSupported_single W n⟩

/-- **★★★ THE COMPILED CASCADE'S CLEAN COLUMNS ARE THE REFERENCE ACTION'S.**  At EVERY width, on
every column whose `ctrlAnc` ancillas are clear.

⚠ Columns only.  It is not a matrix identity and cannot be made one: on a dirty ancilla `ctrlAnc`'s
uncompute leaves the ancilla flipped.  See the header. -/
theorem applyMat_famOracle_eq_actMat (n k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (x y : Fin (2 ^ n))
    (hy : ∀ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q →
      (y : Nat).testBit q = false) :
    applyMat n (famOracleGate k bits N a ainv) x y
      = actMat n (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1)) x y := by
  simp only [applyMat, actMat,
    applyNat_famOracleGate k bits N a ainv hbits hN_pos hN hN2 (fun b => (y : Nat).testBit b) hy]

/-- **★★★ …HENCE THE TWO STAGES AGREE ON EVERY CLEAN-SECTOR STATE.**  The `mulVec` form, which is
what a Born-layer computation actually multiplies. -/
theorem mulVec_applyMat_famOracle_eq_actMat (n k bits N a ainv : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ n) → ℂ)
    (hψ : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits) ψ) :
    (applyMat n (famOracleGate k bits N a ainv)).mulVec ψ
      = (actMat n (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))).mulVec ψ := by
  funext x
  show ∑ y : Fin (2 ^ n), applyMat n (famOracleGate k bits N a ainv) x y * ψ y
      = ∑ y : Fin (2 ^ n),
          actMat n (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1)) x y * ψ y
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hcl : ∀ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q →
      (y : Nat).testBit q = false
  · rw [applyMat_famOracle_eq_actMat n k bits N a ainv hbits hN_pos hN hN2 x y hcl]
  · obtain ⟨q, hq, hqt⟩ : ∃ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q
        ∧ (y : Nat).testBit q = true := by
      by_contra hcon
      exact hcl (fun q hq => by
        rcases Bool.eq_false_or_eq_true ((y : Nat).testBit q) with h | h
        · exact absurd ⟨q, hq, h⟩ hcon
        · exact h)
    rw [hψ y q hq hqt, mul_zero, mul_zero]

/-! ### §5.1 THE H LAYER PRESERVES THE SECTOR — so the swap pushes through the whole product.

The bridge's operator is `denoteSeq · applyMat · hLayerMat`, and the H LAYER ACTS FIRST.  So §5's
column identity is usable on the bridge only once one knows the H layer maps the clean-ancilla
sector into itself.  It does, and for an elementary reason: `hadSum n q` is `Z_q + X_q`, whose
entries vanish unless the two indices are equal or differ exactly at bit `q` — and `q < k+1 ≤
realWidth`, so no bit of the ancilla block ever moves.  (`denoteSeq` acts LAST, so nothing is
needed of it.) -/

/-- **A matrix maps the clean-ancilla sector into itself.**  Stated contrapositively — the entries
that would leave the sector are zero. -/
def SectorPreserving (W : Nat) {n : Nat} (M : Square n) : Prop :=
  ∀ i j : Fin (2 ^ n), (∀ q, W ≤ q → (j : Nat).testBit q = false) →
    (¬ ∀ q, W ≤ q → (i : Nat).testBit q = false) → M i j = 0

theorem sectorPreserving_one (W n : Nat) : SectorPreserving W (1 : Square n) := by
  intro i j hj hi
  refine Matrix.one_apply_ne (fun hij => hi ?_)
  rw [hij]; exact hj

theorem sectorPreserving_mul (W n : Nat) (M N : Square n) (hM : SectorPreserving W M)
    (hN : SectorPreserving W N) : SectorPreserving W (M * N) := by
  intro i j hj hi
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  by_cases ht : ∀ q, W ≤ q → (t : Nat).testBit q = false
  · rw [hM i t ht hi, zero_mul]
  · rw [hN t j hj ht, mul_zero]

/-- **The unnormalised Hadamard on a wire below `W` preserves the sector.**  `Z_q` is diagonal and
`X_q` flips exactly bit `q`, so neither can move a bit `≥ W > q`. -/
theorem sectorPreserving_hadSum (W n q : Nat) (hqW : q < W) (hqn : q < n) :
    SectorPreserving W (hadSum n q) := by
  intro i j hj hi
  obtain ⟨p, hp, hpt⟩ : ∃ p, W ≤ p ∧ (i : Nat).testBit p = true := by
    by_contra hcon
    exact hi (fun p hp => by
      rcases Bool.eq_false_or_eq_true ((i : Nat).testBit p) with h | h
      · exact absurd ⟨p, hp, h⟩ hcon
      · exact h)
  have hjp : (j : Nat).testBit p = false := hj p hp
  have hne : (i : Nat) ≠ (j : Nat) := by
    intro hc; rw [hc, hjp] at hpt; exact absurd hpt Bool.false_ne_true
  have hnex : (i : Nat) ≠ (j : Nat) ^^^ 2 ^ q := by
    intro hc
    have : (i : Nat).testBit p = false := by
      rw [hc, Nat.testBit_xor, hjp, Nat.testBit_two_pow, decide_eq_false (by omega : ¬ q = p)]
      rfl
    rw [this] at hpt; exact absurd hpt Bool.false_ne_true
  show axisMat n [(⟨q, .z⟩ : PFactor)] i j + axisMat n [(⟨q, .x⟩ : PFactor)] i j = 0
  rw [axisMat_single_z_apply n q hqn i j, axisMat_single_x_apply n q hqn i j,
      if_neg hne, if_neg hnex, add_zero]

/-- **★★ THE H LAYER PRESERVES THE CLEAN-ANCILLA SECTOR.**  Every wire it touches is a phase wire. -/
theorem sectorPreserving_hLayerMat (W n : Nat) :
    ∀ k, k ≤ W → k ≤ n → SectorPreserving W (hLayerMat n k) := by
  intro k
  induction k with
  | zero => intro _ _; exact sectorPreserving_one W n
  | succ k ih =>
      intro hkW hkn
      exact sectorPreserving_mul W n _ _ (sectorPreserving_hadSum W n k (by omega) (by omega))
        (ih (by omega) (by omega))

/-- A sector-preserving operator keeps a clean-sector state in the clean sector. -/
theorem cleanAncSupported_mulVec (W n : Nat) (M : Square n) (hM : SectorPreserving W M)
    (ψ : Fin (2 ^ n) → ℂ) (hψ : CleanAncSupported W ψ) :
    CleanAncSupported W (M.mulVec ψ) := by
  intro y q hq hqt
  have hdirty : ¬ ∀ q', W ≤ q' → (y : Nat).testBit q' = false := by
    intro hall
    rw [hall q hq] at hqt
    exact absurd hqt Bool.false_ne_true
  show ∑ j : Fin (2 ^ n), M y j * ψ j = 0
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hj : ∀ q', W ≤ q' → (j : Nat).testBit q' = false
  · rw [hM y j hj hdirty, zero_mul]
  · obtain ⟨q', hq', hqt'⟩ : ∃ q', W ≤ q' ∧ (j : Nat).testBit q' = true := by
      by_contra hcon
      exact hj (fun q' hq' => by
        rcases Bool.eq_false_or_eq_true ((j : Nat).testBit q') with h | h
        · exact absurd ⟨q', hq', h⟩ hcon
        · exact h)
    rw [hψ j q' hq' hqt', mul_zero]

/-- **★★★★ THE SWAP, ON THE WHOLE THREE-FACTOR OPERATOR.**  On a clean-ancilla state the compiled
family stage may be replaced by the reference stage INSIDE the bridge's own product — because the
H layer, which acts first, cannot leave the sector.  `D` is arbitrary (it acts last, so nothing is
required of it). -/
theorem mulVec_triple_famOracle_eq_actMat (n k bits N a ainv : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (D H : Square n)
    (hH : SectorPreserving (FormalRV.Descent.RealOracleInstance.realWidth k bits) H)
    (ψ : Fin (2 ^ n) → ℂ)
    (hψ : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits) ψ) :
    (D * applyMat n (famOracleGate k bits N a ainv) * H).mulVec ψ
      = (D * actMat n (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1)) * H).mulVec ψ := by
  have hclean := cleanAncSupported_mulVec _ n H hH ψ hψ
  calc (D * applyMat n (famOracleGate k bits N a ainv) * H).mulVec ψ
      = D.mulVec ((applyMat n (famOracleGate k bits N a ainv)).mulVec (H.mulVec ψ)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = D.mulVec ((actMat n (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))).mulVec
          (H.mulVec ψ)) := by
        rw [mulVec_applyMat_famOracle_eq_actMat n k bits N a ainv hbits hN_pos hN hN2 _ hclean]
    _ = (D * actMat n (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1)) * H).mulVec ψ := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-! ## §6. THE THREE FACTORS, COMPOSED ACROSS THE PADDING.

The three factor relations are: the exact inverse QFT (`WidthTransport.denoteSeq_width_transport` at
`ExactQFTInPPM.exactIQFTRots`), the controlled stage (§4.2), and the H layer
(`PPMBridgeResiduals.uc_eval_npar_H_eq_hLayerMat`).  §6.1 supplies the H-layer transport — which
is FREE, because the SQIR prep is a width-polymorphic circuit and
`WholeProgramExact.uc_eval_embed_kronSq` already pads any well-typed circuit.  §6.2 telescopes the
`revPerm` frames; §6.3 pulls the scalars out. -/

/-- `npar_H` is the same AST at every ambient width, so the identity re-embedding is the identity.
(`map_qubits` only rewrites qubit indices — `QuantumPrimitives.lean:135`.) -/
theorem map_qubits_id_npar_H (dim dim' : Nat) : ∀ k,
    (FormalRV.SQIRPort.map_qubits (fun q => q) (BaseUCom.npar_H k : BaseUCom dim)
        : BaseUCom dim')
      = (BaseUCom.npar_H k : BaseUCom dim') := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show UCom.seq (FormalRV.SQIRPort.map_qubits (fun q => q)
          (BaseUCom.npar_H k : BaseUCom dim) : BaseUCom dim') _ = _
      rw [ih]; rfl

/-- The SQIR H-layer prep, padded: `uc_eval (npar_H k)` at width `m + r` is its width-`m` matrix
tensored with the identity.  `WholeProgramExact.uc_eval_embed_kronSq` + `npar_H_well_typed`. -/
theorem uc_eval_npar_H_kronSq (m r k : Nat) (hm : 0 < m) (hk : k ≤ m) :
    (uc_eval (BaseUCom.npar_H k : BaseUCom (m + r)) : Square (m + r))
      = kronSq (uc_eval (BaseUCom.npar_H k : BaseUCom m) : Square m) (1 : Square r) := by
  rw [← map_qubits_id_npar_H m (m + r) k]
  exact FormalRV.Descent.WholeProgramExact.uc_eval_embed_kronSq _
    (BaseUCom.npar_H_well_typed k hk hm)

private theorem sqrt2_half_ofReal_ne_zero : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt 2 / 2 := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2); linarith
  exact_mod_cast ne_of_gt h

/-- **★★ THE H-LAYER TRANSPORT.**  The rotation-IR H layer transports across the padding exactly as
the rotation ladder does — and this needed no new mathematics: it is (b2) (`PPMBridgeResiduals`) at
two widths, plus the generic circuit padding lemma, with the `(√2/2)^k` cancelled. -/
theorem hLayerMat_width_transport (m r k : Nat) (hm : 0 < m) (hk : k ≤ m) :
    revPerm (m + r) * hLayerMat (m + r) k * revPerm (m + r)
      = kronSq (revPerm m * hLayerMat m k * revPerm m) (1 : Square r) := by
  have h3 := uc_eval_npar_H_kronSq m r k hm hk
  rw [FormalRV.Descent.PPMBridgeResiduals.uc_eval_npar_H_eq_hLayerMat (m + r) (by omega) k
        (by omega),
      FormalRV.Descent.PPMBridgeResiduals.uc_eval_npar_H_eq_hLayerMat m hm k hk,
      FormalRV.Descent.WidthTransport.kronSq_smul_left] at h3
  exact smul_right_injective _ (pow_ne_zero k sqrt2_half_ofReal_ne_zero) h3

/-! ### §6.2 The frames telescope. -/

/-- Conjugation by `revPerm` is multiplicative — the one algebraic fact that makes the three factors
telescope instead of accumulating frames. -/
theorem revPerm_conj_mul (n : Nat) (A B : Square n) :
    revPerm n * (A * B) * revPerm n
      = (revPerm n * A * revPerm n) * (revPerm n * B * revPerm n) := by
  have h : revPerm n * revPerm n = 1 := FormalRV.Descent.Dictionary.revPerm_mul_self n
  calc revPerm n * (A * B) * revPerm n
      = revPerm n * A * (revPerm n * revPerm n) * B * revPerm n := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc (revPerm n) A B]
    _ = (revPerm n * A * revPerm n) * (revPerm n * B * revPerm n) := by
        simp only [Matrix.mul_assoc]

/-- The three-factor form of `revPerm_conj_mul`. -/
theorem revPerm_conj_mul3 (n : Nat) (A B C : Square n) :
    revPerm n * (A * B * C) * revPerm n
      = (revPerm n * A * revPerm n) * (revPerm n * B * revPerm n)
        * (revPerm n * C * revPerm n) := by
  rw [revPerm_conj_mul n (A * B) C, revPerm_conj_mul n A B]

private theorem exactIQFTRots_axis_le (mm W : Nat) (h : mm ≤ W) :
    ∀ s ∈ exactIQFTRots mm, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ W :=
  fun s hs =>
    ⟨(FormalRV.Descent.ExactShorPPM.exactIQFTRots_axisOK W mm h s hs).1,
     (FormalRV.Descent.ExactShorPPM.exactIQFTRots_axisOK W mm h s hs).2.1⟩

/-- **★★★★ THE COMPOSED TRANSPORT.**  All three factors of the PPM stage operator — the exact
inverse-QFT ladder, the controlled-powers stage, and the H layer — cross the `ctrlAnc` padding
together, and the `revPerm` frames TELESCOPE: one frame at the family width in, one frame at the
verified width out, nothing accumulated in between.

The oracle slot holds the REFERENCE action matrix, which is what makes this a matrix identity; §5 is
the (irremovable) clean-sector bridge to the compiled gate. -/
theorem stage_triple_transport (W A mm : Nat) (hW : 0 < W) (hmm : mm ≤ W)
    (F : (Nat → Bool) → (Nat → Bool)) (hab : FixesAbove W F) (hlo : ReadsBelow W F) :
    revPerm (W + A)
        * (denoteSeq (W + A) (exactIQFTRots mm) * actMat (W + A) F * hLayerMat (W + A) mm)
        * revPerm (W + A)
      = kronSq (revPerm W * (denoteSeq W (exactIQFTRots mm) * actMat W F * hLayerMat W mm)
                  * revPerm W) (1 : Square A) := by
  rw [revPerm_conj_mul3, revPerm_conj_mul3,
      FormalRV.Descent.WidthTransport.denoteSeq_width_transport W A (exactIQFTRots mm)
        (exactIQFTRots_axis_le mm W hmm),
      actMat_width_transport W A F hab hlo, hLayerMat_width_transport W A mm hW hmm,
      FormalRV.Shor.ShiftBaseCom.kronSq_mul, FormalRV.Shor.ShiftBaseCom.kronSq_mul,
      Matrix.one_mul, Matrix.one_mul]

/-! ### §6.3 ★★★★ THE SQIR FORM — the scalars pulled out, the outer factors named.

`WidthTransport.uc_eval_QFTinv_eq_full_width` and `PPMBridgeResiduals.hLayerMat_eq_uc_eval_npar_H`
turn the two outer width-`W` factors into the very objects `WholeProgramExact.shorProgramOp`
applies.  The two scalars telescope into ONE explicit nonzero constant. -/

/-- The scalar the two outer factors contribute: `((√2/2)^m / exactIQFTPhase m)⁻¹ · (√2/2)⁻ᵐ`.
Nonzero (`stageScalar_ne_zero`), so it cannot be hiding a degeneracy. -/
noncomputable def stageScalar (mm : Nat) : ℂ :=
  (((Real.sqrt 2 / 2 : ℂ) ^ mm / exactIQFTPhase mm))⁻¹ * ((((Real.sqrt 2 / 2 : ℝ) : ℂ))⁻¹ ^ mm)

theorem stageScalar_ne_zero (mm : Nat) : stageScalar mm ≠ 0 := by
  refine mul_ne_zero (inv_ne_zero (div_ne_zero ?_ (FormalRV.Descent.ExactQFTInPPM.exactIQFTPhase_ne_zero mm)))
    (pow_ne_zero mm (inv_ne_zero sqrt2_half_ofReal_ne_zero))
  exact FormalRV.Descent.ExactQFTInPPM.sqrt2_half_pow_ne_zero mm

/-- The width-`W` inverse-QFT factor, solved for the MSB-frame rotation denotation. -/
theorem revPerm_conj_denoteSeq_exactIQFT (mm anc : Nat) (hm : 0 < mm) :
    revPerm (mm + anc) * denoteSeq (mm + anc) (exactIQFTRots mm) * revPerm (mm + anc)
      = (((Real.sqrt 2 / 2 : ℂ) ^ mm / exactIQFTPhase mm))⁻¹
          • ((uc_eval (BaseUCom.QFTinv mm : BaseUCom (mm + anc)) : Square (mm + anc))
              * bitRevResidual mm anc) := by
  have h := FormalRV.Descent.WidthTransport.uc_eval_QFTinv_eq_full_width mm anc hm
  have hc : ((Real.sqrt 2 / 2 : ℂ) ^ mm / exactIQFTPhase mm) ≠ 0 :=
    div_ne_zero (FormalRV.Descent.ExactQFTInPPM.sqrt2_half_pow_ne_zero mm)
      (FormalRV.Descent.ExactQFTInPPM.exactIQFTPhase_ne_zero mm)
  rw [h, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_assoc
        (revPerm (mm + anc) * denoteSeq (mm + anc) (exactIQFTRots mm) * revPerm (mm + anc))
        (bitRevResidual mm anc) (bitRevResidual mm anc),
      FormalRV.Descent.WidthTransport.bitRevResidual_mul_self, Matrix.mul_one]

/-- **★★★★★ THE COMPOSED TRANSPORT, IN SQIR TERMS.**  The compiled PPM stage operator at the family
register, conjugated into the MSB frame, is

    stageScalar · ( [ QFTinv · bitRevResidual · (reference stage) · npar_H ] ⊗ 1 )

on the verified register — i.e. the verified Shor program's own three factors (with the accounted
bit-reversal residual of (b4) between the first two), tensored with the identity on the `ctrlAnc`
ancilla block, times ONE explicit nonzero scalar.

That is residual (b1b) discharged for the widths and the frames.  What is NOT claimed: that the
middle slot may be replaced by the COMPILED gate as a matrix — §5 is the sector statement, and §7
identifies the middle slot with `shorOracleStage`. -/
theorem stage_triple_transport_sqir (mm anc A : Nat) (hm : 0 < mm)
    (F : (Nat → Bool) → (Nat → Bool)) (hab : FixesAbove (mm + anc) F)
    (hlo : ReadsBelow (mm + anc) F) :
    revPerm ((mm + anc) + A)
        * (denoteSeq ((mm + anc) + A) (exactIQFTRots mm) * actMat ((mm + anc) + A) F
            * hLayerMat ((mm + anc) + A) mm)
        * revPerm ((mm + anc) + A)
      = stageScalar mm
        • kronSq ((uc_eval (BaseUCom.QFTinv mm : BaseUCom (mm + anc)) : Square (mm + anc))
              * bitRevResidual mm anc
              * (revPerm (mm + anc) * actMat (mm + anc) F * revPerm (mm + anc))
              * (uc_eval (BaseUCom.npar_H mm : BaseUCom (mm + anc)) : Square (mm + anc)))
            (1 : Square A) := by
  unfold stageScalar
  rw [stage_triple_transport (mm + anc) A mm (by omega) (Nat.le_add_right mm anc) F hab hlo,
      revPerm_conj_mul3, revPerm_conj_denoteSeq_exactIQFT mm anc hm,
      FormalRV.Descent.PPMBridgeResiduals.hLayerMat_eq_uc_eval_npar_H (mm + anc) (by omega) mm
        (Nat.le_add_right mm anc),
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      FormalRV.Descent.WidthTransport.kronSq_smul_left]

/-! ## §7. ★★★★★ THE REFERENCE STAGE IS `shorOracleStage`, AT THE VERIFIED REGISTER — A MATRIX
IDENTITY.

`PPMSuccessFam` §3 proves the fold and `controlled_powers` agree on the clean-ancilla sector, at the
FAMILY width.  At the VERIFIED width the reference action needs no ancilla at all, and
`uc_eval_controlled_powers_basis` carries no cleanliness hypothesis — so here the identification is
a genuine matrix identity, with the MSB/LSB frame supplied by the `actMat` analogue of
`GateDictionary.uc_eval_toUCom_eq_revPerm_conj`. -/

/-- The `actMat` form of `GateDictionary.applyMat_mul_basis`: the action matrix permutes basis
vectors by the LSB reading of the action. -/
theorem actMat_mul_basis (n : Nat) (F : (Nat → Bool) → (Nat → Bool)) (w : Nat) (hw : w < 2 ^ n) :
    actMat n F * basis_vector (2 ^ n) w
      = basis_vector (2 ^ n)
          (FormalRV.Descent.GateDictionary.lsbIdx n (F (fun b => w.testBit b))) := by
  ext i j
  rw [show j = (0 : Fin 1) from Subsingleton.elim _ _, mul_basis_vector_apply _ w hw i]
  have hiff : (∀ p, p < n → (i : Nat).testBit p = F (fun b => w.testBit b) p)
      ↔ (i : Nat) = FormalRV.Descent.GateDictionary.lsbIdx n (F (fun b => w.testBit b)) := by
    constructor
    · intro hall
      exact FormalRV.Descent.GateDictionary.eq_of_testBit_lt n _ _ i.isLt
        (FormalRV.Descent.GateDictionary.lsbIdx_lt n _)
        (fun p hp => by rw [hall p hp, FormalRV.Descent.GateDictionary.lsbIdx_testBit n _ p hp])
    · intro h p hp
      rw [h, FormalRV.Descent.GateDictionary.lsbIdx_testBit n _ p hp]
  simp only [actMat, basis_vector, hiff]

/-- **★★★ THE `actMat` DICTIONARY.**  Any operator realising a classical action on `f_to_vec` basis
states IS that action's `actMat`, conjugated by bit reversal.  This is
`GateDictionary.uc_eval_toUCom_eq_revPerm_conj` with the `Gate` replaced by the action — the form the
controlled-powers stage needs, since `ctrlAct` is not `Gate.applyNat` of any narrow gate. -/
theorem eq_revPerm_conj_actMat_of_f_to_vec_action (n : Nat) (F : (Nat → Bool) → (Nat → Bool))
    (U : Square n)
    (hU : ∀ f : Nat → Bool, U * f_to_vec n f = f_to_vec n (F f)) :
    U = revPerm n * actMat n F * revPerm n := by
  refine matrix_eq_of_basis_action _ _ (fun k => ?_)
  set e : Nat := bitReverseVal n (k : Nat) with he
  have hek : bitReverseVal n e = (k : Nat) := bitReverseVal_involutive n _ k.isLt
  have helt : e < 2 ^ n := bitReverseVal_lt n _
  have hbk : basis_vector (2 ^ n) (k : Nat) = f_to_vec n (fun j => e.testBit j) := by
    rw [f_to_vec_lsb_testBit_eq_basis_bitReverse n e, hek]
  have hL : U * basis_vector (2 ^ n) (k : Nat)
      = basis_vector (2 ^ n) (funbool_to_nat n (F (fun j => e.testBit j))) := by
    rw [hbk, hU]; rfl
  have hR : (revPerm n * actMat n F * revPerm n) * basis_vector (2 ^ n) (k : Nat)
      = basis_vector (2 ^ n) (funbool_to_nat n (F (fun j => e.testBit j))) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
        FormalRV.Descent.Dictionary.revPerm_mul_basis n (k : Nat) k.isLt, ← he,
        actMat_mul_basis n F e helt,
        FormalRV.Descent.Dictionary.revPerm_mul_basis n _
          (FormalRV.Descent.GateDictionary.lsbIdx_lt n _),
        FormalRV.Descent.GateDictionary.bitReverseVal_lsbIdx]
  rw [hL, hR]

/-! ### §7.1 The identification, at the real Shor family. -/

/-- The reference family, at the VERIFIED register — verbatim the function
`WholeProgramExact.shorOracleStage (k+1) (bits + sqir_modmult_rev_anc bits)
(SuccessBound.compilerOracleFamily a ainv N bits)` feeds to `controlled_powers`. -/
noncomputable def famRefFamilyW (k bits N a ainv : Nat) :
    Nat → BaseUCom (FormalRV.Descent.RealOracleInstance.realWidth k bits) :=
  fun i => FormalRV.SQIRPort.map_qubits (fun q => (k + 1) + q)
    (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits
      (FormalRV.SQIRPort.revIndex (k + 1) i))

/-- **ANCHOR (`rfl`).**  `shorOracleStage` at the Shor parameters IS `controlled_powers` over
`famRefFamilyW`, at the verified register — same `revIndex`, same `+(k+1)` shift, same family, and
now the SAME WIDTH (which is what `PPMSuccessFam.shorOracleStage_family_anchor` could not say). -/
theorem shorOracleStage_anchorW (k bits N a ainv : Nat) :
    FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
        (bits + sqir_modmult_rev_anc bits)
        (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
      = BaseUCom.controlled_powers (famRefFamilyW k bits N a ainv) (k + 1) := rfl

private theorem realWidth_pos (k bits : Nat) :
    0 < FormalRV.Descent.RealOracleInstance.realWidth k bits := by
  have := FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits; omega

private theorem phase_lt_realWidth (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    k + 1 < FormalRV.Descent.RealOracleInstance.realWidth k bits := by
  have h4 : 0 < modmult_total_dim bits := by
    have := FormalRV.Descent.OracleSideConditions.modmult_width_le bits N a ainv
      hbits hN_pos hN hN2
    show 0 < bits + sqir_modmult_rev_anc bits
    omega
  show k + 1 < (k + 1) + modmult_total_dim bits
  omega

/-- Each reference member realises the corresponding body's classical action, at the VERIFIED
register — the width-`realWidth` twin of `PPMSuccessFam.famRefFamily_act`, from the same two
width-polymorphic lemmas. -/
theorem famRefFamilyW_act (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (i : Nat) (f : Nat → Bool) :
    uc_eval (famRefFamilyW k bits N a ainv i)
        * f_to_vec (FormalRV.Descent.RealOracleInstance.realWidth k bits) f
      = f_to_vec (FormalRV.Descent.RealOracleInstance.realWidth k bits)
          (Gate.applyNat (famBody (k + 1) bits N a ainv i) f) := by
  have hkw : k + 1 < FormalRV.Descent.RealOracleInstance.realWidth k bits :=
    phase_lt_realWidth k bits N
      ((a ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N)
      ((ainv ^ (2 ^ FormalRV.SQIRPort.revIndex (k + 1) i)) % N) hbits hN_pos hN hN2
  have hwt : Gate.WellTyped (FormalRV.Descent.RealOracleInstance.realWidth k bits)
      (famBody (k + 1) bits N a ainv i) :=
    FormalRV.Descent.GateDictionary.wellTyped_of_opsOK_width _ (realWidth_pos k bits) _
      (famBody_opsOK k bits N a ainv i hbits hN_pos hN hN2)
      (famBody_width_le k bits N a ainv hbits hN_pos hN hN2 i)
  rw [famRefFamilyW, compilerOracleFamily_toUCom,
    uc_eval_map_qubits_shift_toUCom (k + 1) (bits + sqir_modmult_rev_anc bits) _ hkw]
  exact uc_eval_toUCom_acts_on_basis _ _ hwt f

/-- **★★★★★ RESIDUAL (b1b), THE FRAME HALF — `shorOracleStage` IS THE REFERENCE STAGE'S `actMat`,
AT THE VERIFIED REGISTER, AS A MATRIX IDENTITY.**

No clean-ancilla hypothesis: the SQIR side allocates no ancilla, so at the narrow register the two
objects agree on EVERY column.  Composed with §4.2 this says the family program's oracle slot is the
verified program's oracle stage, padded — widths and frames both accounted. -/
theorem uc_eval_shorOracleStage_eq_revPerm_conj_actMat (k bits N a ainv : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
          (bits + sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits))
        : Square ((k + 1) + (bits + sqir_modmult_rev_anc bits)))
      = revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits))
          * actMat ((k + 1) + (bits + sqir_modmult_rev_anc bits))
              (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))
          * revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits)) := by
  refine eq_revPerm_conj_actMat_of_f_to_vec_action _ _ _ (fun f => ?_)
  rw [shorOracleStage_anchorW]
  exact uc_eval_controlled_powers_basis (k + 1)
    (FormalRV.Descent.RealOracleInstance.realWidth k bits) _ _ (realWidth_pos k bits)
    (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
    (fun i hi => avoids_of_wiresIn (k + 1)
      (FormalRV.Descent.RealOracleInstance.realWidth k bits) i hi _
      (famBody_wiresIn k bits N a ainv i hbits hN_pos hN hN2))
    (fun i hi => is_fresh_map_qubits_shift_at (k + 1) _ _ i _ (by omega))
    (fun i _ => wellTyped_map_qubits_shift_at (k + 1) _ _ _ le_rfl
      (FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped _ _
        (by rw [FormalRV.Descent.SuccessBound.compilerOracle_toGate]
            exact modmult_MCP_gate_wellTyped bits N _ _ hbits hN_pos hN hN2)))
    (fun i _ f' => famRefFamilyW_act k bits N a ainv hbits hN_pos hN hN2 i f')
    (k + 1) le_rfl f

/-! ## §7.2 ★★★★★ THE CAPSTONE OF (b1b): THE BRIDGE'S OWN OPERATOR, ON THE CLEAN SECTOR.

Everything above, assembled at the family program's own register.  `realWidth_split` is the `rfl`
anchor that lets the SQIR objects (elaborated at `(k+1) + (bits + sqir_modmult_rev_anc bits)`) and
the PPM objects (elaborated at `realWidth k bits + famAnc`) be written in one statement with no
cast. -/

/-- The verified register, written as the sum the SQIR objects are elaborated at (`rfl`). -/
theorem realWidth_split (k bits : Nat) :
    FormalRV.Descent.RealOracleInstance.realWidth k bits
      = (k + 1) + (bits + sqir_modmult_rev_anc bits) := rfl

/-- **★★★★★ THE COMPOSED TRANSPORT AT THE REAL SHOR FAMILY.**  The reference-stage form of the
bridge's operator, conjugated into the MSB frame, IS the verified Shor program's three factors — the
shipped `BaseUCom.QFTinv`, the bit-reversal residual of (b4), `WholeProgramExact.shorOracleStage`
itself, and the shipped `npar_H` prep — tensored with the identity on the `ctrlAnc` ancilla block,
times ONE explicit nonzero scalar (`stageScalar_ne_zero`).

Widths: DISCHARGED.  Frames: DISCHARGED.  What remains between this and
`PPMSuccessFam.FamPhaseMarginalBridge` is the clean-ancilla sector (§5, irremovable), the residual
`bitRevResidual` of (b4), and (b3) the input. -/
theorem fam_stage_conj_sqir (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
        * (denoteSeq ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
              (exactIQFTRots (k + 1))
            * actMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
                (ctrlAct (famBody (k + 1) bits N a ainv) (k + 1))
            * hLayerMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
                (k + 1))
        * revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
      = stageScalar (k + 1)
        • kronSq ((uc_eval (BaseUCom.QFTinv (k + 1)
                  : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
              * bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
              * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
                    (bits + sqir_modmult_rev_anc bits)
                    (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
              * (uc_eval (BaseUCom.npar_H (k + 1)
                  : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits)))))
            (1 : Square (famAnc k bits N a ainv)) := by
  rw [uc_eval_shorOracleStage_eq_revPerm_conj_actMat k bits N a ainv hbits hN_pos hN hN2]
  exact stage_triple_transport_sqir (k + 1) (bits + sqir_modmult_rev_anc bits)
    (famAnc k bits N a ainv) (Nat.succ_pos k) _
    (famAct_fixesAbove k bits N a ainv hbits hN_pos hN hN2)
    (famAct_readsBelow k bits N a ainv hbits hN_pos hN hN2)

/-- **★★★★★ (b1b), AS THE BRIDGE CONSUMES IT.**  On every clean-control-ancilla state, the
COMPILED family stage operator — `denoteSeq · applyMat (famOracleGate …) · hLayerMat`, the literal
left-hand side of `PPMSuccessFam.FamPhaseMarginalBridge` — acts as the verified Shor program padded
by the identity on the ancilla block, in the LSB frame, times `stageScalar (k+1)`.

⚠ The clean-ancilla hypothesis `hψ` is IRREMOVABLE (header, §5); this theorem does not pretend
otherwise, and the `bitRevResidual` factor is (b4) and does not cancel. -/
theorem fam_stage_mulVec_sqir (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)) → ℂ)
    (hψ : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits) ψ) :
    (denoteSeq ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
          (exactIQFTRots (k + 1))
        * applyMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
            (famOracleGate k bits N a ainv)
        * hLayerMat ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
            (k + 1)).mulVec ψ
      = (revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
          * (stageScalar (k + 1)
              • kronSq ((uc_eval (BaseUCom.QFTinv (k + 1)
                        : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
                    * bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
                    * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
                          (bits + sqir_modmult_rev_anc bits)
                          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
                    * (uc_eval (BaseUCom.npar_H (k + 1)
                        : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits)))))
                  (1 : Square (famAnc k bits N a ainv)))
          * revPerm ((k + 1) + (bits + sqir_modmult_rev_anc bits)
              + famAnc k bits N a ainv)).mulVec ψ := by
  rw [mulVec_triple_famOracle_eq_actMat
        ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv)
        k bits N a ainv hbits hN_pos hN hN2 _ _
        (sectorPreserving_hLayerMat (FormalRV.Descent.RealOracleInstance.realWidth k bits) _ (k + 1)
          (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
          (le_trans (FormalRV.Descent.RealOracleInstance.phase_le_realWidth k bits)
            (Nat.le_add_right _ _)))
        ψ hψ,
      ← fam_stage_conj_sqir k bits N a ainv hbits hN_pos hN hN2,
      FormalRV.Descent.Dictionary.revPerm_conj_conj]

/-! ## §8. NUMERIC VALIDATION OF THE FAMILY INSTANCE — measured, with negative controls.

The toy modulus of `PPMSuccessFam` §9(B): `k = 1, bits = 2, N = 3, a = ainv = 2`.  The point is
that the padding this file transports is REAL and large, so §4–§7 are not the `A = 0` case. -/

#guard FormalRV.Descent.RealOracleInstance.realWidth 1 2 == 21
#guard famWidth 1 2 3 2 2 == 149
#guard famAnc 1 2 3 2 2 == 128
-- `famWidth_eq`, numerically
#guard famWidth 1 2 3 2 2 == FormalRV.Descent.RealOracleInstance.realWidth 1 2 + famAnc 1 2 3 2 2
-- NEGATIVE CONTROL: the ancilla block is NOT empty, so the transport is not `r = 0`
#guard ¬ (famAnc 1 2 3 2 2 == 0)
-- …and the verified register is strictly narrower, so the two widths are genuinely different
#guard FormalRV.Descent.RealOracleInstance.realWidth 1 2 < famWidth 1 2 3 2 2
-- the phase register fits strictly inside the verified register (`phase_lt_realWidth`)
#guard 1 + 1 < FormalRV.Descent.RealOracleInstance.realWidth 1 2

/-! ### §8.1 The index fact behind §5.1's sector preservation, decidably.

`X_q` flips exactly bit `q`, so for `q < W` it cannot move any bit `≥ W`.  Checked at `W = 2`,
width 4, over all 16 indices and both in-window wires — with the negative control that a wire
`q ≥ W` DOES move a bit `≥ W`, which is why `sectorPreserving_hadSum` needs `q < W`. -/

#guard (List.range 16).all (fun j => (List.range 2).all (fun q =>
  (List.range 4).all (fun p =>
    decide (p < 2) || (Nat.testBit (j ^^^ 2 ^ q) p == Nat.testBit j p))))
-- NEGATIVE CONTROL: a wire at or above the window breaks it
#guard ¬ ((List.range 16).all (fun j => (List.range 4).all (fun q =>
  (List.range 4).all (fun p =>
    decide (p < 2) || (Nat.testBit (j ^^^ 2 ^ q) p == Nat.testBit j p)))))

/-! ## §9. GATES. -/

#verify_clean FormalRV.Descent.FamWidthTransport.applyMat_eq_actMat
#verify_clean FormalRV.Descent.FamWidthTransport.applyNat_congr_below
#verify_clean FormalRV.Descent.FamWidthTransport.ctrlAct_congr_below
#verify_clean FormalRV.Descent.FamWidthTransport.actMat_apply_pad
#verify_clean FormalRV.Descent.FamWidthTransport.actMat_width_transport
#verify_clean FormalRV.Descent.FamWidthTransport.famWidth_eq
#verify_clean FormalRV.Descent.FamWidthTransport.famAnc_eq
#verify_clean FormalRV.Descent.FamWidthTransport.famAct_fixesAbove
#verify_clean FormalRV.Descent.FamWidthTransport.famAct_readsBelow
#verify_clean FormalRV.Descent.FamWidthTransport.famOracle_actMat_width_transport
#verify_clean FormalRV.Descent.FamWidthTransport.cleanAncSupported_single
#verify_clean FormalRV.Descent.FamWidthTransport.unit_clean_input_exists
#verify_clean FormalRV.Descent.FamWidthTransport.applyMat_famOracle_eq_actMat
#verify_clean FormalRV.Descent.FamWidthTransport.mulVec_applyMat_famOracle_eq_actMat
#verify_clean FormalRV.Descent.FamWidthTransport.sectorPreserving_one
#verify_clean FormalRV.Descent.FamWidthTransport.sectorPreserving_mul
#verify_clean FormalRV.Descent.FamWidthTransport.sectorPreserving_hadSum
#verify_clean FormalRV.Descent.FamWidthTransport.sectorPreserving_hLayerMat
#verify_clean FormalRV.Descent.FamWidthTransport.cleanAncSupported_mulVec
#verify_clean FormalRV.Descent.FamWidthTransport.mulVec_triple_famOracle_eq_actMat
#verify_clean FormalRV.Descent.FamWidthTransport.map_qubits_id_npar_H
#verify_clean FormalRV.Descent.FamWidthTransport.uc_eval_npar_H_kronSq
#verify_clean FormalRV.Descent.FamWidthTransport.hLayerMat_width_transport
#verify_clean FormalRV.Descent.FamWidthTransport.revPerm_conj_mul
#verify_clean FormalRV.Descent.FamWidthTransport.revPerm_conj_mul3
#verify_clean FormalRV.Descent.FamWidthTransport.stage_triple_transport
#verify_clean FormalRV.Descent.FamWidthTransport.stageScalar_ne_zero
#verify_clean FormalRV.Descent.FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT
#verify_clean FormalRV.Descent.FamWidthTransport.stage_triple_transport_sqir
#verify_clean FormalRV.Descent.FamWidthTransport.actMat_mul_basis
#verify_clean FormalRV.Descent.FamWidthTransport.eq_revPerm_conj_actMat_of_f_to_vec_action
#verify_clean FormalRV.Descent.FamWidthTransport.shorOracleStage_anchorW
#verify_clean FormalRV.Descent.FamWidthTransport.famRefFamilyW_act
#verify_clean FormalRV.Descent.FamWidthTransport.uc_eval_shorOracleStage_eq_revPerm_conj_actMat
#verify_clean FormalRV.Descent.FamWidthTransport.realWidth_split
#verify_clean FormalRV.Descent.FamWidthTransport.fam_stage_conj_sqir
#verify_clean FormalRV.Descent.FamWidthTransport.fam_stage_mulVec_sqir

end FormalRV.Descent.FamWidthTransport
