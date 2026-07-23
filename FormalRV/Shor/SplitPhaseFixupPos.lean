/-
  FormalRV.Shor.SplitPhaseFixupPos — the SPLIT `2^(w/2)` phase-lookup fixup with
  an ARBITRARY one-hot POSITION MAP `posSel : Nat → Nat`.

  ## Why this file exists

  `FormalRV.Shor.SplitPhaseFixup` hardcodes the SELECT one-hot register to the
  CONTIGUOUS positions `base + h` (`h < 2^w1`).  In the R4 windowed layout the
  freed lookup-output ("word"/addend) register — which the paper's
  measurement-based unlookup (main.tex:594–598) reuses AS the one-hot SELECT
  register with ZERO extra ancillae — is STRIDE-2 (`addendIdx q_start j =
  q_start + 2j + 2`).  To point the one-hot at those non-contiguous positions we
  need the Stage-2 one-hot machinery parametrised by an ARBITRARY position map.

  This file PORTS the Stage-2 (SELECT one-hot / CZ-leaf) machinery of
  `SplitPhaseFixup` to an arbitrary `posSel : Nat → Nat`.  The ONLY change is
  the mechanical substitution

      contiguous `base + h`   ⟶   arbitrary `posSel h`,

  plus the explicit hypotheses that were previously discharged by `omega` from
  the contiguity assumptions `parent < base` / `base + m ≤ dim`:

    * range          `hpos : ∀ h, h < 2^w1 → posSel h < dim`
    * parent-disjoint `hpar : ∀ h, h < 2^w1 → parent ≠ posSel h`
    * injectivity    `hposSel_inj : ∀ h k, h < 2^w1 → k < 2^w1 → posSel h = posSel k → h = k`
    * dimension      `parent < dim` (positivity of `dim`, previously from `parent < base ≤ dim`)

  The Gray-walk Stage 1/3 (`grayWalk`) is ALREADY parametric in its position map
  (`SplitPhaseFixup.grayWalk pos …`), so it is reused verbatim and NOT re-ported.

  The phase SEMANTICS are IDENTICAL to `SplitPhaseFixup`: the same phase function
  `F`, the same diagonal conclusion `(−1)^(ctrl ∧ F(decAddr f))` — only the wires
  the one-hot lands on change.  Every proof MIRRORS its `SplitPhaseFixup`
  counterpart, swapping the one-hot indexing and threading the extra hyps.

  ## Deliverables

  * `oneHotReadPos` — Stage 1/3 read on `posSel` (`grayWalk posSel …`), with its
    word / frame / involution facts.
  * `czRowPos` / `hotParityPos` / `hotParityPos_single` — the CZ-row and its
    Boolean parity on `posSel` positions.
  * `czRowPos_diagonal`, `czPhaseWalkPos_diagonal` — ports of `czRow_diagonal` /
    `czPhaseWalk_diagonal`.
  * `splitPhaseLookupPos` / `splitPhaseLookupPos_diagonal` — the full three-stage
    split lookup with the one-hot on `posSel`, and its diagonal headline.
  * `phaseupPos` / `phaseupPos_diagonal` — the phaseup wrapper (mirror of
    `Arithmetic.Phaseup.phaseup` / `phaseup_diagonal`).
  * `SplitGoodStatePos` — the `Good` predicate with the one-hot on `posSel`.
  * A concrete non-vacuity example with a genuine stride-2 map (the R4 shape).
-/
import FormalRV.Shor.SplitPhaseFixup

namespace FormalRV.Shor.SplitPhaseFixupPos

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.MeasuredLookupUncompute
open FormalRV.Shor.PhaseLookupFixup
open FormalRV.Shor.SplitPhaseFixup
open Matrix

noncomputable section

/-! ## §1. Stage 1/3: the ONE-HOT read on the `posSel` positions.

`grayWalk` is already parametric in its position map, so the one-hot read on
`posSel` is literally `grayWalk posSel (2^w1) (oneHotTable w2) w1 w2 ctrl 0`.
We surface its word-action / frame / involution facts with `posSel` in place of
`fun h => base + h`, mirroring `oneHotRead_word` / `oneHotRead_frame` /
`oneHotRead_involution_at` but taking the range / injectivity / parent hyps
explicitly (no contiguity `omega`). -/

/-- **Stage 1/3 circuit** with an arbitrary one-hot position map. -/
def oneHotReadPos (w1 w2 : Nat) (posSel : Nat → Nat) : Gate :=
  grayWalk posSel (2 ^ w1) (oneHotTable w2) w1 w2 ulookup_ctrl_idx 0

/-- The `posSel` one-hot read is well-typed. -/
theorem oneHotReadPos_wellTyped (dim w1 w2 : Nat) (posSel : Nat → Nat)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ h, h < 2 ^ w1 → posSel h < dim ∧ 2 * (w1 + w2) < posSel h) :
    Gate.WellTyped dim (oneHotReadPos w1 w2 posSel) := by
  have hctrl0 : ulookup_ctrl_idx = 0 := rfl
  exact grayWalk_wellTyped dim posSel (2 ^ w1) (oneHotTable w2) w1 w2
    ulookup_ctrl_idx 0 (by omega) (by omega)
    (fun j hj => by have := hpos j hj; omega)

/-- **Stage-1 word action** (mirror of `oneHotRead_word`) with an arbitrary
    injective one-hot map: the read XORs `ctrl ∧ [addr_hi = h]` into wire
    `posSel h`. -/
theorem oneHotReadPos_word (w1 w2 : Nat) (posSel : Nat → Nat) (f : Nat → Bool)
    (h : Nat)
    (hpos : ∀ h', h' < 2 ^ w1 → 2 * (w1 + w2) < posSel h')
    (hposSel_inj : ∀ h' k, h' < 2 ^ w1 → k < 2 ^ w1 → posSel h' = posSel k → h' = k)
    (hh : h < 2 ^ w1)
    (hand : ∀ ℓ, w2 ≤ ℓ → ℓ < w1 + w2 → f (ulookup_and_idx ℓ) = false) :
    Gate.applyNat (oneHotReadPos w1 w2 posSel) f (posSel h)
      = xor (f (posSel h))
            (f ulookup_ctrl_idx && decide (decHi w1 w2 f = h)) := by
  obtain ⟨hhiV, hhi, hvsplit⟩ := decHi_facts w1 w2 f
  have hctrl0 : ulookup_ctrl_idx = 0 := rfl
  have hsel := grayWalk_selects_word posSel (2 ^ w1)
    (oneHotTable w2) (decAddr (w1 + w2) f)
    (fun j k hj hk hjk => hposSel_inj j k hj hk hjk)
    h hh w1 w2 ulookup_ctrl_idx 0 f (by omega)
    (fun ℓ h1 h2 => (decAddr_testBit (w1 + w2) f ℓ (by omega)).symm)
    (fun ℓ h1 h2 => hand ℓ h1 (by omega))
    (fun k hk => by have := hpos k hk; omega)
  have hsel' : Gate.applyNat (oneHotReadPos w1 w2 posSel) f (posSel h)
      = xor (f (posSel h))
            (f ulookup_ctrl_idx
              && (oneHotTable w2
                    (0 + grayMidBits (decAddr (w1 + w2) f) w2 w1)).testBit h) :=
    hsel
  rw [hsel', Nat.zero_add]
  have hgm : grayMidBits (decAddr (w1 + w2) f) w2 w1
      = 2 ^ w2 * decHi w1 w2 f := by
    rw [← decAddrFrom_eq_grayMidBits f (decAddr (w1 + w2) f) w1 w2
          (fun ℓ h1 h2 => (decAddr_testBit (w1 + w2) f ℓ (by omega)).symm)]
    exact hhiV
  rw [hgm, oneHotTable, Nat.mul_div_cancel_left _ (Nat.two_pow_pos w2),
      Nat.testBit_two_pow]

/-- **Stage-1 frame** (mirror of `oneHotRead_frame`): every wire NOT of the form
    `posSel h` (`h < 2^w1`) is untouched. -/
theorem oneHotReadPos_frame (w1 w2 : Nat) (posSel : Nat → Nat) (f : Nat → Bool)
    (p : Nat)
    (hpos : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < posSel h)
    (hp : ∀ h, h < 2 ^ w1 → p ≠ posSel h) :
    Gate.applyNat (oneHotReadPos w1 w2 posSel) f p = f p := by
  have hctrl0 : ulookup_ctrl_idx = 0 := rfl
  exact grayWalk_frame posSel (2 ^ w1) (oneHotTable w2) w1 w2
    ulookup_ctrl_idx 0 f p (by omega)
    (fun k hk => by have := hpos k hk; omega)
    (fun k hk => hp k hk)

/-- Stage 1/3 is an involution (mirror of `oneHotRead_involution_at`). -/
theorem oneHotReadPos_involution_at (w1 w2 : Nat) (posSel : Nat → Nat)
    (f : Nat → Bool)
    (hpos : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < posSel h)
    (hposSel_inj : ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → posSel h = posSel k → h = k)
    (hand : ∀ ℓ, w2 ≤ ℓ → ℓ < w1 + w2 → f (ulookup_and_idx ℓ) = false)
    (p : Nat) :
    Gate.applyNat (oneHotReadPos w1 w2 posSel)
        (Gate.applyNat (oneHotReadPos w1 w2 posSel) f) p = f p := by
  have hctrl0 : ulookup_ctrl_idx = 0 := rfl
  by_cases hp : ∀ h, h < 2 ^ w1 → p ≠ posSel h
  · rw [oneHotReadPos_frame w1 w2 posSel _ p hpos hp,
        oneHotReadPos_frame w1 w2 posSel f p hpos hp]
  · -- p is a one-hot wire: the second read XORs the same selection bit again.
    push Not at hp
    obtain ⟨h, hh, hpeq⟩ := hp
    subst hpeq
    have hgframe : ∀ q, (∀ k, k < 2 ^ w1 → q ≠ posSel k) →
        Gate.applyNat (oneHotReadPos w1 w2 posSel) f q = f q := fun q hq =>
      oneHotReadPos_frame w1 w2 posSel f q hpos hq
    have hand_g : ∀ ℓ, w2 ≤ ℓ → ℓ < w1 + w2 →
        Gate.applyNat (oneHotReadPos w1 w2 posSel) f (ulookup_and_idx ℓ) = false := by
      intro ℓ h1 h2
      rw [hgframe _ (fun k hk => by
        have e1 : ulookup_and_idx ℓ = 1 + 2 * ℓ + 1 := rfl
        have := hpos k hk
        omega)]
      exact hand ℓ h1 h2
    have hctrl : Gate.applyNat (oneHotReadPos w1 w2 posSel) f ulookup_ctrl_idx
        = f ulookup_ctrl_idx :=
      hgframe _ (fun k hk => by have := hpos k hk; omega)
    have hdec : decHi w1 w2 (Gate.applyNat (oneHotReadPos w1 w2 posSel) f)
        = decHi w1 w2 f := by
      rw [decHi, decHi]
      congr 1
      exact decAddrFrom_congr _ _ (w1 + w2) 0 (fun ℓ h1 h2 =>
        hgframe _ (fun k hk => by
          have e1 : ulookup_address_idx ℓ = 1 + 2 * ℓ := rfl
          have := hpos k hk
          omega))
    rw [oneHotReadPos_word w1 w2 posSel _ h hpos hposSel_inj hh hand_g, hctrl,
        hdec, oneHotReadPos_word w1 w2 posSel f h hpos hposSel_inj hh hand]
    simp

/-! ## §2. Stage 2 leaf: the table-driven CZ row on `posSel` positions.

Mirror of `SplitPhaseFixup.czRow` / `hotParity` / `hotParity_single` /
`czRow_diagonal`, with `base + m` ⟶ `posSel m`.  The distinctness the CZ needs
(`parent ≠ posSel m`, `posSel m < dim`) is passed explicitly, since it no
longer follows by `omega` from contiguity; `dim` positivity comes from the
explicit `parent < dim`. -/

/-- The CZ fan-out over the one-hot block: `CZ parent (posSel h)` for each
    `h < m` with `G h` set. -/
def czRowPos (dim parent : Nat) (posSel : Nat → Nat) (G : Nat → Bool) :
    Nat → BaseUCom dim
  | 0 => BaseUCom.ID 0
  | m + 1 =>
      UCom.seq (czRowPos dim parent posSel G m)
        (if G m then BaseUCom.CZ parent (posSel m) else BaseUCom.ID 0)

/-- The row parity `⊕_{h < m} (G h ∧ f (posSel h))`. -/
def hotParityPos (posSel : Nat → Nat) (G : Nat → Bool) (f : Nat → Bool) :
    Nat → Bool
  | 0 => false
  | m + 1 => xor (hotParityPos posSel G f m) (G m && f (posSel m))

/-- `hotParityPos` only reads the one-hot wires (mirror of `hotParity_congr`). -/
theorem hotParityPos_congr (posSel : Nat → Nat) (G : Nat → Bool)
    (f g : Nat → Bool) (m : Nat)
    (h : ∀ h', h' < m → f (posSel h') = g (posSel h')) :
    hotParityPos posSel G f m = hotParityPos posSel G g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [hotParityPos]
      rw [ih (fun h' hh' => h h' (by omega)), h m (by omega)]

/-- **One-hot collapse** (mirror of `hotParity_single`): on a state whose
    one-hot wires hold the pattern `c ∧ [h₀ = ·]`, the row parity collapses to
    the single addressed table bit `c ∧ G h₀`.  Uses only INDEX trichotomy
    (`h0` vs `m`) — no positional injectivity, exactly as the contiguous
    version. -/
theorem hotParityPos_single (posSel : Nat → Nat) (G : Nat → Bool)
    (f : Nat → Bool) (c : Bool) (h0 : Nat) (m : Nat)
    (hf : ∀ h', h' < m → f (posSel h') = (c && decide (h0 = h'))) :
    hotParityPos posSel G f m = (c && (decide (h0 < m) && G h0)) := by
  induction m with
  | zero => simp [hotParityPos]
  | succ m ih =>
      simp only [hotParityPos]
      rw [ih (fun h' hh' => hf h' (by omega)), hf m (by omega)]
      rcases Nat.lt_trichotomy h0 m with hlt | heq | hgt
      · have e1 : decide (h0 < m) = true := decide_eq_true hlt
        have e2 : decide (h0 < m + 1) = true := decide_eq_true (by omega)
        have e3 : decide (h0 = m) = false := decide_eq_false (by omega)
        rw [e1, e2, e3]
        cases c <;> cases G h0 <;> simp
      · subst heq
        have e1 : decide (h0 < h0) = false := decide_eq_false (by omega)
        have e2 : decide (h0 < h0 + 1) = true := decide_eq_true (by omega)
        rw [e1, e2, decide_eq_true (rfl : h0 = h0)]
        cases c <;> cases G h0 <;> simp
      · have e1 : decide (h0 < m) = false := decide_eq_false (by omega)
        have e2 : decide (h0 < m + 1) = false := decide_eq_false (by omega)
        have e3 : decide (h0 = m) = false := decide_eq_false (by omega)
        rw [e1, e2, e3]
        simp

/-- **The CZ row is diagonal** on every basis state (mirror of `czRow_diagonal`).
    The contiguity facts `parent < base` / `base + m ≤ dim` are replaced by the
    explicit `parent < dim` (dim positivity), per-index range `hpos` and
    parent-disjointness `hpar`. -/
theorem czRowPos_diagonal (dim parent : Nat) (posSel : Nat → Nat) (G : Nat → Bool)
    (hpardim : parent < dim) (f : Nat → Bool) :
    ∀ m,
      (∀ h, h < m → posSel h < dim) →
      (∀ h, h < m → parent ≠ posSel h) →
      uc_eval (czRowPos dim parent posSel G m) * f_to_vec dim f
        = (if f parent && hotParityPos posSel G f m then (-1 : ℂ) else 1)
            • f_to_vec dim f := by
  intro m
  induction m with
  | zero =>
      intro hpos hpar
      simp only [czRowPos, hotParityPos, Bool.and_false, Bool.false_eq_true,
        if_false, uc_eval_ID_eq_one (show 0 < dim by omega), Matrix.one_mul,
        one_smul]
  | succ m ih =>
      intro hpos hpar
      have hposm : posSel m < dim := hpos m (by omega)
      have hparm : parent ≠ posSel m := hpar m (by omega)
      simp only [czRowPos, hotParityPos, uc_eval_seq_mul]
      rw [ih (fun h hh => hpos h (by omega)) (fun h hh => hpar h (by omega)),
          Matrix.mul_smul]
      rcases Bool.eq_false_or_eq_true (G m) with hG | hG
      · -- G m = true: the CZ fires.
        simp only [hG, if_true, Bool.true_and]
        rw [f_to_vec_CZ dim parent (posSel m) hpardim hposm hparm f, smul_smul]
        rcases Bool.eq_false_or_eq_true (f parent) with hp | hp <;>
          rcases Bool.eq_false_or_eq_true (hotParityPos posSel G f m) with hq | hq <;>
            rcases Bool.eq_false_or_eq_true (f (posSel m)) with hr | hr <;>
              simp [hp, hq, hr]
      · -- G m = false: the slot is an identity.
        simp [hG, uc_eval_ID_eq_one (show 0 < dim by omega)]

/-! ## §3. Stage 2: the CZ-leaf phase walk over the LO address levels
(mirror of `czPhaseWalk_diagonal`).

Same ENTER / SWITCH / EXIT recursion as `czPhaseWalk`, with the one-hot CZ leaf
`czRowPos` on `posSel` positions.  The one-hot facts (`posSel h < dim`,
`parent ≠ posSel h`, positivity via `ctrl < dim`) are threaded as explicit
per-index hypotheses.  Note: the CZ-row parent is the LEAF's ladder wire, which
IS distinct from every `posSel h` provided the one-hot block sits ABOVE the
ladder — captured by `hpos_high : ∀ h < nH, 2*(i+d) < posSel h` (so every
ladder wire `≤ 2*(i+d)` is below the one-hot). -/

/-- **The CZ-leaf phase walk on `posSel`** — mirror of `czPhaseWalk`. -/
def czPhaseWalkPos (dim : Nat) (F : Nat → Bool) (w2 : Nat) (posSel : Nat → Nat)
    (nH : Nat) : Nat → Nat → Nat → Nat → BaseUCom dim
  | 0, _, parent, vPrefix =>
      czRowPos dim parent posSel (fun h => F (h * 2 ^ w2 + vPrefix)) nH
  | d + 1, i, parent, vPrefix =>
      UCom.seq (UCom.seq (UCom.seq (UCom.seq
        (Gate.toUCom dim (enterSeg i parent))
        (czPhaseWalkPos dim F w2 posSel nH d (i + 1) (ulookup_and_idx i) vPrefix))
        (Gate.toUCom dim (Gate.CX parent (ulookup_and_idx i))))
        (czPhaseWalkPos dim F w2 posSel nH d (i + 1) (ulookup_and_idx i)
          (vPrefix + 2 ^ i)))
        (Gate.toUCom dim
          (Gate.CCX parent (ulookup_address_idx i) (ulookup_and_idx i)))

/-- **Diagonal action of the `posSel` CZ-leaf walk** (mirror of
    `czPhaseWalk_diagonal`): on any basis state whose LO ladder wires are clean,
    the walk is diagonal with phase
    `(−1)^(parent ∧ hotParityPos(column at the decoded lo-value))`.

    The one-hot block sits ABOVE the ladder: `hpos_high : ∀ h < nH,
    2*(i+d) < posSel h` (mirrors the contiguous `2*(i+d) < base`).  Range and
    positivity: `hpos : ∀ h < nH, posSel h < dim` and `hpardim : parent < dim`
    — but `parent` is the *evolving* ladder wire, so we instead carry
    `2*(i+d) < dim` and derive `parent ≤ 2*i < dim`. -/
theorem czPhaseWalkPos_diagonal (dim : Nat) (F : Nat → Bool) (w2 : Nat)
    (posSel : Nat → Nat) (nH : Nat) (d : Nat) :
    ∀ (i parent vPrefix : Nat) (f : Nat → Bool),
      parent ≤ 2 * i →
      2 * (i + d) < dim →
      (∀ h, h < nH → posSel h < dim) →
      (∀ h, h < nH → 2 * (i + d) < posSel h) →
      (∀ ℓ, i ≤ ℓ → ℓ < i + d → f (ulookup_and_idx ℓ) = false) →
      uc_eval (czPhaseWalkPos dim F w2 posSel nH d i parent vPrefix)
          * f_to_vec dim f
        = (if f parent
              && hotParityPos posSel
                   (fun h => F (h * 2 ^ w2 + (vPrefix + decAddrFrom f i d)))
                   f nH
           then (-1 : ℂ) else 1) • f_to_vec dim f := by
  induction d with
  | zero =>
      intro i parent vPrefix f hpar hdim hpos hpos_high _
      simp only [czPhaseWalkPos, decAddrFrom, Nat.add_zero]
      exact czRowPos_diagonal dim parent posSel _ (by omega) f nH hpos
        (fun h hh => by have := hpos_high h hh; omega)
  | succ d ih =>
      intro i parent vPrefix f hpar hdim hpos hpos_high hand
      have hA : ulookup_address_idx i = 1 + 2 * i := rfl
      have hC : ulookup_and_idx i = 1 + 2 * i + 1 := rfl
      have hfc : f (ulookup_and_idx i) = false := hand i (Nat.le_refl i) (by omega)
      have hPC : parent ≠ ulookup_and_idx i := by omega
      have hAC : ulookup_address_idx i ≠ ulookup_and_idx i := by omega
      have hdim' : 2 * (i + (d + 1)) < dim := by omega
      -- well-typedness of the three classical segments
      have hwtE : Gate.WellTyped dim (enterSeg i parent) := by
        simp only [enterSeg, Gate.WellTyped]; omega
      have hwtS : Gate.WellTyped dim (Gate.CX parent (ulookup_and_idx i)) := by
        simp only [Gate.WellTyped]; omega
      have hwtX : Gate.WellTyped dim
          (Gate.CCX parent (ulookup_address_idx i) (ulookup_and_idx i)) := by
        simp only [Gate.WellTyped]; omega
      -- the one-hot facts survive the level bump (the block is above the ladder)
      have hpos_high' : ∀ h, h < nH → 2 * ((i + 1) + d) < posSel h :=
        fun h hh => by have := hpos_high h hh; omega
      -- the two intermediate ladder states
      set g3 : Nat → Bool :=
        update f (ulookup_and_idx i)
          (f parent && !f (ulookup_address_idx i)) with hg3
      set g5 : Nat → Bool :=
        update f (ulookup_and_idx i)
          (f parent && f (ulookup_address_idx i)) with hg5
      have hg3_C : g3 (ulookup_and_idx i)
          = (f parent && !f (ulookup_address_idx i)) := update_eq _ _ _
      have hg3_par : g3 parent = f parent := update_neq _ _ _ _ hPC
      have hg5_C : g5 (ulookup_and_idx i)
          = (f parent && f (ulookup_address_idx i)) := update_eq _ _ _
      have hg5_par : g5 parent = f parent := update_neq _ _ _ _ hPC
      have hg5_A : g5 (ulookup_address_idx i) = f (ulookup_address_idx i) := by
        rw [hg5, update_neq _ _ _ _ hAC]
      have hand3 : ∀ ℓ, i + 1 ≤ ℓ → ℓ < (i + 1) + d →
          g3 (ulookup_and_idx ℓ) = false := by
        intro ℓ h1 h2
        have e1 : ulookup_and_idx ℓ = 1 + 2 * ℓ + 1 := rfl
        rw [hg3, update_neq _ _ _ _ (by omega)]
        exact hand ℓ (by omega) (by omega)
      have hand5 : ∀ ℓ, i + 1 ≤ ℓ → ℓ < (i + 1) + d →
          g5 (ulookup_and_idx ℓ) = false := by
        intro ℓ h1 h2
        have e1 : ulookup_and_idx ℓ = 1 + 2 * ℓ + 1 := rfl
        rw [hg5, update_neq _ _ _ _ (by omega)]
        exact hand ℓ (by omega) (by omega)
      -- the decoder never reads the ladder wires
      have hdec3 : decAddrFrom g3 (i + 1) d = decAddrFrom f (i + 1) d := by
        refine decAddrFrom_congr _ _ d (i + 1) (fun ℓ h1 h2 => ?_)
        have e1 : ulookup_address_idx ℓ = 1 + 2 * ℓ := rfl
        rw [hg3, update_neq _ _ _ _ (by omega)]
      have hdec5 : decAddrFrom g5 (i + 1) d = decAddrFrom f (i + 1) d := by
        refine decAddrFrom_congr _ _ d (i + 1) (fun ℓ h1 h2 => ?_)
        have e1 : ulookup_address_idx ℓ = 1 + 2 * ℓ := rfl
        rw [hg5, update_neq _ _ _ _ (by omega)]
      -- the row parity never reads the ladder wires (the one-hot block is above)
      have hhot3 : ∀ G : Nat → Bool,
          hotParityPos posSel G g3 nH = hotParityPos posSel G f nH := fun G =>
        hotParityPos_congr posSel G g3 f nH (fun h' hh' => by
          have := hpos_high h' hh'
          rw [hg3, update_neq _ _ _ _ (by omega)])
      have hhot5 : ∀ G : Nat → Bool,
          hotParityPos posSel G g5 nH = hotParityPos posSel G f nH := fun G =>
        hotParityPos_congr posSel G g5 f nH (fun h' hh' => by
          have := hpos_high h' hh'
          rw [hg5, update_neq _ _ _ _ (by omega)])
      -- EXIT clears the ladder wire back to `f`
      have hclear : update g5 (ulookup_and_idx i) false = f := by
        rw [hg5, update_idem, ← hfc, update_self]
      -- the five-stage pipeline
      simp only [czPhaseWalkPos, uc_eval_seq_mul]
      -- ENTER
      rw [uc_eval_toUCom_acts_on_basis dim _ hwtE f,
          enterSeg_applyNat i parent hpar f, hfc, Bool.false_xor, ← hg3]
      -- 0-subtree (IH at parent' = the ladder wire, prefix unchanged)
      rw [ih (i + 1) (ulookup_and_idx i) vPrefix g3 (by omega) (by omega)
            hpos hpos_high' hand3]
      simp only [hg3_C, hdec3, hhot3, Matrix.mul_smul]
      -- SWITCH (the sawtooth CX)
      rw [uc_eval_toUCom_acts_on_basis dim _ hwtS g3, Gate.applyNat_CX,
          hg3_C, hg3_par, phase_switch, hg3, update_idem, ← hg5]
      -- 1-subtree (IH at prefix + 2^i)
      rw [ih (i + 1) (ulookup_and_idx i) (vPrefix + 2 ^ i) g5 (by omega)
            (by omega) hpos hpos_high' hand5]
      simp only [hg5_C, hdec5, hhot5, Matrix.mul_smul]
      -- EXIT
      rw [uc_eval_toUCom_acts_on_basis dim _ hwtX g5, Gate.applyNat_CCX,
          hg5_C, hg5_par, hg5_A, Bool.xor_self, hclear]
      -- combine the two ±1 phases: exactly one subtree was selected
      simp only [decAddrFrom]
      rcases Bool.eq_false_or_eq_true (f (ulookup_address_idx i)) with hbv | hbv <;>
        simp [hbv, Nat.add_assoc]

/-! ## §4. The three-stage composition with the one-hot on `posSel`
(mirror of `splitPhaseLookup_diagonal`). -/

/-- **Stage 2 packaged** on `posSel`: the CZ-leaf walk over the LO levels. -/
def czPhaseLoLookupPos (dim : Nat) (F : Nat → Bool) (w1 w2 : Nat)
    (posSel : Nat → Nat) : BaseUCom dim :=
  czPhaseWalkPos dim F w2 posSel (2 ^ w1) w2 0 ulookup_ctrl_idx 0

/-- **THE SPLIT PHASE LOOKUP with the one-hot on `posSel`**: one-hot the hi
    half onto `posSel`, CZ-leaf walk the lo half, un-one-hot. -/
def splitPhaseLookupPos (dim : Nat) (F : Nat → Bool) (w1 w2 : Nat)
    (posSel : Nat → Nat) : BaseUCom dim :=
  UCom.seq (UCom.seq
    (Gate.toUCom dim (oneHotReadPos w1 w2 posSel))
    (czPhaseLoLookupPos dim F w1 w2 posSel))
    (Gate.toUCom dim (oneHotReadPos w1 w2 posSel))

/-- **HEADLINE (diagonal action, decoder form)** — same statement shape as
    `splitPhaseLookup_diagonal`, one-hot on `posSel`: on EVERY basis state whose
    AND-ladder and one-hot ancillas (at `posSel h`) are clean, the split lookup
    is diagonal with phase `(−1)^(ctrl ∧ F(decAddr f))`.

    The contiguity hyps `2*(w1+w2) < base` / `base + 2^w1 ≤ dim` become:
      * `hpos     : ∀ h < 2^w1, posSel h < dim`
      * `hpos_high : ∀ h < 2^w1, 2*(w1+w2) < posSel h`  (one-hot above ladder)
      * `hposSel_inj` (injectivity of the one-hot map)
    and the clean-ancilla hyp `hhot` reads `f (posSel h) = false`.  Same phase
    function `F`, same conclusion. -/
theorem splitPhaseLookupPos_diagonal (dim w1 w2 : Nat) (posSel : Nat → Nat)
    (F : Nat → Bool) (f : Nat → Bool)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ h, h < 2 ^ w1 → posSel h < dim)
    (hpos_high : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < posSel h)
    (hposSel_inj : ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → posSel h = posSel k → h = k)
    (hand : ∀ i, i < w1 + w2 → f (ulookup_and_idx i) = false)
    (hhot : ∀ h, h < 2 ^ w1 → f (posSel h) = false) :
    uc_eval (splitPhaseLookupPos dim F w1 w2 posSel) * f_to_vec dim f
      = (if f ulookup_ctrl_idx && F (decAddr (w1 + w2) f) then (-1 : ℂ) else 1)
          • f_to_vec dim f := by
  have hctrl0 : ulookup_ctrl_idx = 0 := rfl
  have hwt : Gate.WellTyped dim (oneHotReadPos w1 w2 posSel) :=
    oneHotReadPos_wellTyped dim w1 w2 posSel hdim
      (fun h hh => ⟨hpos h hh, hpos_high h hh⟩)
  have hand_hi : ∀ ℓ, w2 ≤ ℓ → ℓ < w1 + w2 → f (ulookup_and_idx ℓ) = false :=
    fun ℓ _ h2 => hand ℓ h2
  obtain ⟨hhiV, hhi_lt, hsplit⟩ := decHi_facts w1 w2 f
  -- the pipeline
  simp only [splitPhaseLookupPos, uc_eval_seq_mul]
  -- stage 1: a basis-state permutation
  rw [uc_eval_toUCom_acts_on_basis dim _ hwt f]
  set g : Nat → Bool := Gate.applyNat (oneHotReadPos w1 w2 posSel) f with hg
  -- frame facts about the one-hot-computed state
  have hgframe : ∀ q, (∀ k, k < 2 ^ w1 → q ≠ posSel k) → g q = f q :=
    fun q hq => by rw [hg]; exact oneHotReadPos_frame w1 w2 posSel f q hpos_high hq
  have hctrl_g : g ulookup_ctrl_idx = f ulookup_ctrl_idx :=
    hgframe _ (fun k hk => by have := hpos_high k hk; omega)
  have hdec_g : decAddrFrom g 0 w2 = decAddrFrom f 0 w2 :=
    decAddrFrom_congr g f w2 0 (fun ℓ h1 h2 =>
      hgframe _ (fun k hk => by
        have e1 : ulookup_address_idx ℓ = 1 + 2 * ℓ := rfl
        have := hpos_high k hk
        omega))
  have hone : ∀ h', h' < 2 ^ w1 →
      g (posSel h') = (f ulookup_ctrl_idx && decide (decHi w1 w2 f = h')) := by
    intro h' hh'
    rw [hg, oneHotReadPos_word w1 w2 posSel f h' hpos_high hposSel_inj hh' hand_hi,
        hhot h' hh', Bool.false_xor]
  -- stage 2: diagonal on g (the lo ladder of g is clean, by the frame)
  have hstage2 := czPhaseWalkPos_diagonal dim F w2 posSel (2 ^ w1) w2 0
    ulookup_ctrl_idx 0 g (by omega) (by omega) hpos
    (fun h hh => by have := hpos_high h hh; omega)
    (fun ℓ h1 h2 => by
      rw [hgframe _ (fun k hk => by
        have e1 : ulookup_and_idx ℓ = 1 + 2 * ℓ + 1 := rfl
        have := hpos_high k hk
        omega)]
      exact hand ℓ (by omega))
  rw [czPhaseLoLookupPos, hstage2]
  -- stage 3: inverts stage 1 (the phase factor rides along)
  have hinv : Gate.applyNat (oneHotReadPos w1 w2 posSel) g = f := by
    rw [hg]
    exact funext (oneHotReadPos_involution_at w1 w2 posSel f hpos_high
      hposSel_inj hand_hi)
  rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim _ hwt g, hinv]
  -- collapse the phase: the one-hot pattern selects the single hi row
  have hcollapse := hotParityPos_single posSel
    (fun h => F (h * 2 ^ w2 + (0 + decAddrFrom f 0 w2))) g
    (f ulookup_ctrl_idx) (decHi w1 w2 f) (2 ^ w1) hone
  simp only [hdec_g, hctrl_g, hcollapse, decide_eq_true hhi_lt]
  -- assemble: ctrl ∧ (ctrl ∧ F(hi·2^w2 + lo)) = ctrl ∧ F(addr)
  have haddr_eq : decHi w1 w2 f * 2 ^ w2 + decAddrFrom f 0 w2
      = decAddr (w1 + w2) f := hsplit.symm
  rcases Bool.eq_false_or_eq_true (f ulookup_ctrl_idx) with hc | hc <;>
    simp [hc, haddr_eq]

/-- **HEADLINE (address form)** — mirror of `splitPhaseLookup_diagonal_addr`
    on `posSel`. -/
theorem splitPhaseLookupPos_diagonal_addr (dim w1 w2 : Nat) (posSel : Nat → Nat)
    (F : Nat → Bool) (v : Nat) (f : Nat → Bool)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ h, h < 2 ^ w1 → posSel h < dim)
    (hpos_high : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < posSel h)
    (hposSel_inj : ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → posSel h = posSel k → h = k)
    (hv : v < 2 ^ (w1 + w2))
    (hctrl : f ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w1 + w2 → f (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w1 + w2 → f (ulookup_and_idx i) = false)
    (hhot : ∀ h, h < 2 ^ w1 → f (posSel h) = false) :
    uc_eval (splitPhaseLookupPos dim F w1 w2 posSel) * f_to_vec dim f
      = (if F v then (-1 : ℂ) else 1) • f_to_vec dim f := by
  rw [splitPhaseLookupPos_diagonal dim w1 w2 posSel F f hdim hpos hpos_high
        hposSel_inj hand hhot,
      hctrl, Bool.true_and, decAddr_eq (w1 + w2) f v hv haddr]

/-! ## §5. The `Good` predicate and the phaseup wrapper on `posSel`. -/

/-- The `Good` set for the `posSel` split lookup: ctrl set, AND-ladder clean
    (`GoodState`), and the `2^w1` one-hot ancillas at `posSel h` clean. -/
def SplitGoodStatePos (w1 w2 : Nat) (posSel : Nat → Nat) (f : Nat → Bool) : Prop :=
  GoodState (w1 + w2) f ∧ ∀ h, h < 2 ^ w1 → f (posSel h) = false

/-- **The `hP` discharge (posSel form)** — mirror of
    `splitPhaseLookup_discharges_hP`: on every `SplitGoodStatePos`, the per-bit
    split phase lookup has EXACTLY the diagonal action a QROM word-uncompute's
    `P j` postulates. -/
theorem splitPhaseLookupPos_discharges_hP (dim w1 w2 : Nat) (posSel : Nat → Nat)
    (T : Nat → Nat) (j : Nat)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ h, h < 2 ^ w1 → posSel h < dim)
    (hpos_high : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < posSel h)
    (hposSel_inj : ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → posSel h = posSel k → h = k)
    (f : Nat → Bool) (hf : SplitGoodStatePos w1 w2 posSel f) :
    uc_eval (splitPhaseLookupPos dim (fun v => (T v).testBit j) w1 w2 posSel)
        * f_to_vec dim f
      = (if (T (decAddr (w1 + w2) f)).testBit j then (-1 : ℂ) else 1)
          • f_to_vec dim f := by
  rw [splitPhaseLookupPos_diagonal dim w1 w2 posSel _ f hdim hpos hpos_high
        hposSel_inj hf.1.2 hf.2,
      hf.1.1, Bool.true_and]

/-- **THE phaseup gadget on `posSel`** — mirror of `Arithmetic.Phaseup.phaseup`,
    the √-cost SELECT-SWAP with the one-hot register pointed at `posSel`. -/
def phaseupPos (dim : Nat) (F : Nat → Bool) (w1 w2 : Nat) (posSel : Nat → Nat) :
    BaseUCom dim :=
  splitPhaseLookupPos dim F w1 w2 posSel

/-- **★ HEADLINE — phaseupPos applies the table-indexed phase** — mirror of
    `Arithmetic.Phaseup.phaseup_diagonal` with the one-hot on `posSel`.  SAME
    phase function `F`, SAME diagonal conclusion `(−1)^(ctrl ∧ F(decAddr f))`;
    the contiguous `base`-hyps are replaced by the `posSel` range /
    above-ladder / injectivity hyps. -/
theorem phaseupPos_diagonal (dim w1 w2 : Nat) (posSel : Nat → Nat)
    (F : Nat → Bool) (f : Nat → Bool)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ h, h < 2 ^ w1 → posSel h < dim)
    (hpos_high : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < posSel h)
    (hposSel_inj : ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → posSel h = posSel k → h = k)
    (hand : ∀ i, i < w1 + w2 → f (ulookup_and_idx i) = false)
    (hhot : ∀ h, h < 2 ^ w1 → f (posSel h) = false) :
    uc_eval (phaseupPos dim F w1 w2 posSel) * f_to_vec dim f
      = (if f ulookup_ctrl_idx && F (decAddr (w1 + w2) f) then (-1 : ℂ) else 1)
          • f_to_vec dim f :=
  splitPhaseLookupPos_diagonal dim w1 w2 posSel F f hdim hpos hpos_high
    hposSel_inj hand hhot

/-- **HEADLINE (address form)** — mirror of `phaseup_diagonal_addr` on
    `posSel`. -/
theorem phaseupPos_diagonal_addr (dim w1 w2 : Nat) (posSel : Nat → Nat)
    (F : Nat → Bool) (v : Nat) (f : Nat → Bool)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ h, h < 2 ^ w1 → posSel h < dim)
    (hpos_high : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < posSel h)
    (hposSel_inj : ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → posSel h = posSel k → h = k)
    (hv : v < 2 ^ (w1 + w2))
    (hctrl : f ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w1 + w2 → f (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w1 + w2 → f (ulookup_and_idx i) = false)
    (hhot : ∀ h, h < 2 ^ w1 → f (posSel h) = false) :
    uc_eval (phaseupPos dim F w1 w2 posSel) * f_to_vec dim f
      = (if F v then (-1 : ℂ) else 1) • f_to_vec dim f :=
  splitPhaseLookupPos_diagonal_addr dim w1 w2 posSel F v f hdim hpos hpos_high
    hposSel_inj hv hctrl haddr hand hhot

/-! ## §6. Non-vacuity: a concrete STRIDE-2 one-hot map (the R4 shape).

`posSel h := base + 2*h` — a genuine non-contiguous one-hot (stride 2, exactly
the R4 word/addend register `q_start + 2j + 2` up to the constant), verified to
satisfy range / above-ladder / injectivity, and driving the diagonal phase. -/

/-- The stride-2 one-hot map. -/
def strideSel (base : Nat) : Nat → Nat := fun h => base + 2 * h

/-- Stride-2 map is injective (as required). -/
theorem strideSel_inj (base w1 : Nat) :
    ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → strideSel base h = strideSel base k → h = k := by
  intro h k _ _ hhk
  simp only [strideSel] at hhk
  omega

/-- Phase ON with the STRIDE-2 one-hot: `w1 = w2 = 1`, `base = 5` ⟹ one-hot at
    wires `5, 7` (dim 8); address `v = 2` (lo = 0, hi = 1), `F = [· = 2]` ⟹ `−1`.
    A genuine NON-contiguous one-hot (wires 5 and 7, not 5 and 6). -/
example :
    uc_eval (phaseupPos 8 (fun v => v == 2) 1 1 (strideSel 5))
        * f_to_vec 8 (fun p => p == 0 || p == 3)
      = (-1 : ℂ) • f_to_vec 8 (fun p => p == 0 || p == 3) := by
  have h := phaseupPos_diagonal_addr 8 1 1 (strideSel 5) (fun v => v == 2) 2
    (fun p => p == 0 || p == 3)
    (by norm_num)
    (fun h hh => by simp only [strideSel]; interval_cases h <;> norm_num)
    (fun h hh => by simp only [strideSel]; interval_cases h <;> norm_num)
    (strideSel_inj 5 1)
    (by norm_num) rfl
    (fun i hi => by interval_cases i <;> decide)
    (fun i hi => by interval_cases i <;> decide)
    (fun h hh => by simp only [strideSel]; interval_cases h <;> decide)
  simpa using h

/-- Phase OFF with the STRIDE-2 one-hot: address `v = 1` (lo = 1, hi = 0),
    `F = [· = 2]` ⟹ identity. -/
example :
    uc_eval (phaseupPos 8 (fun v => v == 2) 1 1 (strideSel 5))
        * f_to_vec 8 (fun p => p == 0 || p == 1)
      = f_to_vec 8 (fun p => p == 0 || p == 1) := by
  have h := phaseupPos_diagonal_addr 8 1 1 (strideSel 5) (fun v => v == 2) 1
    (fun p => p == 0 || p == 1)
    (by norm_num)
    (fun h hh => by simp only [strideSel]; interval_cases h <;> norm_num)
    (fun h hh => by simp only [strideSel]; interval_cases h <;> norm_num)
    (strideSel_inj 5 1)
    (by norm_num) rfl
    (fun i hi => by interval_cases i <;> decide)
    (fun i hi => by interval_cases i <;> decide)
    (fun h hh => by simp only [strideSel]; interval_cases h <;> decide)
  simpa using h

/-! ## §7. `#verify_clean` the headline diagonal theorems. -/

#verify_clean czRowPos_diagonal
#verify_clean czPhaseWalkPos_diagonal
#verify_clean splitPhaseLookupPos_diagonal
#verify_clean phaseupPos_diagonal
#verify_clean splitPhaseLookupPos_diagonal_addr
#verify_clean phaseupPos_diagonal_addr
#verify_clean splitPhaseLookupPos_discharges_hP

end -- noncomputable section

end FormalRV.Shor.SplitPhaseFixupPos
