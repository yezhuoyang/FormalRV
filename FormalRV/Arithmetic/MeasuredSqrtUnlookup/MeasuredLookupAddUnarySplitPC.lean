/-
  FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddUnarySplitPC
  ───────────────────────────────────────────────────────────────────────
  ★ THE PAPER-CONSISTENT (ZERO EXTRA ANCILLAE) SELECT-SWAP √-COST DENSITY RELEASE —
  the paper's measurement-based unlookup fixup (Gidney–Ekerå 2021 main.tex:594-598)
  with the SELECT one-hot register REUSING the just-measured word/lookup-output
  positions, NOT a fresh ancilla block.

  ## Why this file exists (paper-consistency of B1)

  `MeasuredLookupAddUnarySplit` (B1) fires the SELECT-SWAP `phaseup` leaf at a FRESH
  contiguous one-hot block `[base, base + 2^w1)`, which it requires to sit BELOW the
  Cuccaro adder (`base + 2^w1 ≤ q_start`) and to be CLEAN on every input branch
  (`hhot : e i (base + h) = false`).  That is an EXTRA `2^w1` ancilla block — NOT the
  paper's construction.  The paper (main.tex:594-598, validated in
  `.recycle_design/validate_select_swap_placement.py`) charges ZERO extra ancillae:
  it MEASURES the `bits`-qubit word register, then REUSES `√(2^g) = 2^w1 ≤ bits` of
  those FREED qubits as the SELECT one-hot register.  So the one-hot positions ARE
  the (just-measured) word positions.

  ## The construction (paper-consistent, zero extra ancillae)

  The release measures all `W = bits` word bits at positions `pos j = addendIdx
  q_start j`; at the LEAF (all word bits measured ⇒ every `pos j` is |0⟩) the fixup is

      phaseupPos dim (combinedPhaseF W T m) w1 w2 posSel   with   posSel h = pos h

  the SELECT-SWAP √-cost `phaseupPos` (`FormalRV.Shor.SplitPhaseFixupPos`) with the
  one-hot register pointed AT THE FIRST `2^w1 ≤ bits` WORD POSITIONS.  The one-hot
  ancilla-clean guard `f (posSel h) = false` holds AT THE LEAF because those word
  bits were JUST MEASURED (the recursion clears `pos k … pos (W-1)` as it descends).
  `phaseupPos` is DIAGONAL, so it restores the word positions to |0⟩ (= `clearWord`).

  So the word positions serve as BOTH the measured register AND the one-hot scratch —
  measured first, then loaded/uncomputed by the diagonal `phaseupPos` back to |0⟩.
  NO fresh base block; the ONLY new hypothesis over the flat release is `2^w1 ≤ bits`
  (paper: `2^w1 = √(2^g) ≤ n = bits`).

  ## What is reused (and what is new)

  The phase-ACCUMULATION recursion is the SAME measurement tree as `SharedFixup` /
  `UnaryLookupAddSplit`, so we REUSE verbatim:
    * `combinedPhaseF_update_split`, `combinedPhaseF_const_false`, `sgn`, `sgn_xor`;
    * `branch_basis`, `branch_superposition` — the per-level meas density reduction;
    * `clearWord_update_comm` — the clearing-order commutation.
  NEW is only the leaf lemma `leaf_cancels_phase_splitPC` (via `phaseupPos_diagonal`
  with `posSel = pos`, threading the JUST-MEASURED word positions as the one-hot
  clean guard) and the recursion around it, which carries a WORD-CLEARED-ABOVE-`k`
  invariant (`pos k … pos (W-1)` already |0⟩) so that at the leaf all `pos h`
  (`h < 2^w1 ≤ W`) are clean.

  ## Deliverables
    D1. `sharedRelAuxSplitPC` / `sharedWordReleaseSplitPC` / `measuredLookupAddUnarySplitPC`
        — the release with the paper-consistent SELECT one-hot on `posSel = pos`.
    D2. `sharedWordReleaseSplitPC_perfect` — SAME `clearWord` channel conclusion.
    D3. `measuredLookupAddUnarySplitPC_channel` — SAME output map (clearWord ∘ cuccaro
        ∘ read); guard = `CleanUnaryLookupInput` + `2^w1 ≤ bits` (NO fresh-block
        `hbaseq`/`hhot`).
    D4. `measuredLookupAddUnarySplitPC_channel_eq_flat` — channel EQUALITY with the
        flat `measuredLookupAddUnary` on the clean family (transport handle).

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
-/
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixupUncompute
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddUnary
import FormalRV.Shor.SplitPhaseFixupPos
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (toffoliCount addendIdx)
open FormalRV.Shor.WindowedLookupAdd
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Shor.MeasuredLookupUncompute (clearWord clearWord_apply_ne)
open FormalRV.Shor.PhaseLookupFixup (decAddr GoodState GoodState_update_word decAddr_eq decAddr_update_word)
open FormalRV.Shor.SplitPhaseFixupPos (phaseupPos phaseupPos_diagonal)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel
open FormalRV.Shor.MeasuredBabbushLookupAddShared (combinedPhaseF)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd
  (CleanUnaryLookupInput measuredLookupAddUnary measuredLookupAddUnary_channel)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup
  (sgn sgn_xor combinedPhaseF_congr combinedPhaseF_update_split combinedPhaseF_const_false
   branch_basis branch_superposition clearWord_update_comm)
open Matrix

noncomputable section

/-! ## §1. D1 — the PAPER-CONSISTENT SELECT-SWAP (√-cost) shared release.

Mirror of `UnaryLookupAddSplit.sharedRelAuxSplit`, but the LEAF is
`phaseupPos dim (combinedPhaseF W T m) w1 w2 posSel` with `posSel = pos` — the SELECT
one-hot register pointed AT THE WORD POSITIONS themselves (zero extra ancillae).  The
measurement TREE (`H ; meas ; X` per word bit `pos k`, recording `mₖ`) is IDENTICAL. -/

/-- The nested measure-all-then-ONE-PAPER-CONSISTENT-SELECT-SWAP-lookup release.  Peels
    word bit `k` (X-measure + reset, recording `mₖ`); at the leaf (all bits measured,
    `m` classical, every `pos j` |0⟩) applies the SINGLE combined SELECT-SWAP fixup
    `phaseupPos(combinedPhaseF W T m) w1 w2 pos` — the paper √-cost unlookup with the
    one-hot on the FREED WORD positions. -/
def sharedRelAuxSplitPC (dim : Nat) (pos : Nat → Nat) (w1 w2 W : Nat) (T : Nat → Nat) :
    Nat → (Nat → Bool) → BaseCom dim
  | 0, m => Com.embedU (phaseupPos dim (combinedPhaseF W T m) w1 w2 pos)
  | k + 1, m =>
      Com.useq (Com.embedU (BaseUCom.H (pos k)))
        (Com.meas (pos k)
          (Com.useq (Com.embedU (BaseUCom.X (pos k)))
            (sharedRelAuxSplitPC dim pos w1 w2 W T k (Function.update m k true)))
          (sharedRelAuxSplitPC dim pos w1 w2 W T k (Function.update m k false)))

/-- **The PAPER-CONSISTENT SELECT-SWAP (√-cost) shared word release** (a `BaseCom`):
    measure all `W` word bits, then ONE combined SELECT-SWAP `phaseupPos` fixup whose
    one-hot register is the FREED WORD positions (`posSel = pos`).  ZERO extra
    ancillae — the paper's construction (main.tex:594-598). -/
def sharedWordReleaseSplitPC (dim : Nat) (pos : Nat → Nat) (w1 w2 W : Nat)
    (T : Nat → Nat) : BaseCom dim :=
  sharedRelAuxSplitPC dim pos w1 w2 W T W (fun _ => false)

/-! ## §2. The leaf: the PAPER-CONSISTENT SELECT-SWAP `phaseupPos` cancels the phase.

The ONLY genuinely new lemma.  At the leaf (all word bits cleared, `m` recorded), the
SELECT-SWAP `phaseupPos(combinedPhaseF W T m) w1 w2 pos` multiplies branch `i` by
`(−1)^{combinedPhaseF W T m (aᵢ)}` — the SAME table phase as the flat `phaseLookup`
(`phaseupPos = splitPhaseLookupPos`, `F = combinedPhaseF`) — exactly the inverse of
the carried phase, restoring `αᵢ`.  Reuses `phaseupPos_diagonal`, threading the
one-hot ancilla-clean guard `hhot` FROM THE JUST-MEASURED WORD POSITIONS
(`f (pos h) = false`). -/

/-- The PAPER-CONSISTENT SELECT-SWAP leaf `phaseupPos` on the phase-carrying
    superposition returns the plain (phase-cancelled) superposition.  Analogue of
    `SharedFixup.leaf_cancels_phase`, with `phaseLookup_diagonal` replaced by
    `phaseupPos_diagonal` (one-hot on `posSel = pos`, SAME table phase
    `F = combinedPhaseF`), the one-hot ancilla-clean guard `hhot` coming FROM THE
    MEASURED WORD positions. -/
theorem leaf_cancels_phase_splitPC {dim : Nat} {ι : Type*} (w1 w2 W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat)
    (hw1 : 2 ^ w1 ≤ W)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * (w1 + w2) < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) (a : ι → Nat) (m : Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState (w1 + w2) (g i))
    (hdec : ∀ i ∈ s, decAddr (w1 + w2) (g i) = a i)
    (hhot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → g i (pos h) = false) :
    uc_eval (phaseupPos dim (combinedPhaseF W T m) w1 w2 pos)
        * (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))
      = ∑ i ∈ s, α i • f_to_vec dim (g i) := by
  -- the one-hot map (= `pos` restricted to `h < 2^w1`) satisfies the `phaseupPos` guards
  have hpos_lt' : ∀ h, h < 2 ^ w1 → pos h < dim := fun h hh => hpos h (lt_of_lt_of_le hh hw1)
  have hpos_high' : ∀ h, h < 2 ^ w1 → 2 * (w1 + w2) < pos h :=
    fun h hh => hpos_high h (lt_of_lt_of_le hh hw1)
  have hinj' : ∀ h k, h < 2 ^ w1 → k < 2 ^ w1 → pos h = pos k → h = k := by
    intro h k hh hk hpk
    by_contra hne
    exact hinj h (lt_of_lt_of_le hh hw1) k (lt_of_lt_of_le hk hw1) hne hpk
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul,
      phaseupPos_diagonal dim w1 w2 pos (combinedPhaseF W T m) (g i) hdim
        hpos_lt' hpos_high' hinj' (hgood i hi).2 (hhot i hi),
      (hgood i hi).1, Bool.true_and, hdec i hi, smul_smul]
  -- diagonal factor = sgn(combinedPhaseF W T m (a i)); carried phase = same ⇒ product 1
  congr 1
  show α i * sgn (combinedPhaseF W T m (a i))
        * (if combinedPhaseF W T m (a i) then (-1:ℂ) else 1) = α i
  cases combinedPhaseF W T m (a i) <;> simp [sgn]

/-! ## §3. D2 — the PAPER-CONSISTENT SELECT-SWAP release's perfect-clear CHANNEL.

The phase-ACCUMULATION recursion, mirroring `SharedFixup.sharedRelAux_perfect`.  The
INDUCTIVE STEP is byte-identical (the measurement tree + word register: both `meas`
branches reduce, via the REUSED `branch_superposition`, to `(√2/2) •` the level-`k`
family at `m[k:=b]`, whose IH output is the SAME plain cleared family).  The carried
`GoodState` + word registers use `GoodState_update_word` / `decAddr_update_word`.

The ONLY structural addition vs the flat recursion: we carry a WORD-CLEARED-ABOVE-`k`
invariant `∀ i ∈ s, ∀ j, k ≤ j → j < W → g i (pos j) = false` — the positions
`pos k … pos (W-1)` already measured to |0⟩.  At the leaf (`k = 0`) this gives every
`pos h` (`h < 2^w1 ≤ W`) clean, which is exactly the one-hot ancilla-clean `hhot`
`phaseupPos_diagonal` needs — WITHOUT any fresh block or input guard. -/

/-- **★ THE CORE PAPER-CONSISTENT SELECT-SWAP RECURSION**.  For every depth `k ≤ W`,
    on a loaded phase-carrying `GoodState` family with word positions `pos 0 … pos
    (k-1)` holding `T[aᵢ]`'s bits AND `pos k … pos (W-1)` already cleared to |0⟩, the
    release sub-tree `sharedRelAuxSplitPC … k m` sends the phase-carrying density to
    the PLAIN cleared density — coefficients + coherences intact.  The branch
    reductions (`branch_superposition`) are REUSED verbatim; only the leaf uses the
    PAPER-CONSISTENT `phaseupPos` (one-hot on the FREED word positions). -/
theorem sharedRelAuxSplitPC_perfect {dim : Nat} {ι : Type*} (w1 w2 W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat)
    (hw1 : 2 ^ w1 ≤ W)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * (w1 + w2) < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (a : ι → Nat) :
    ∀ (k : Nat), k ≤ W → ∀ (m : Nat → Bool), (∀ j, j < k → m j = false) →
      ∀ (g : ι → Nat → Bool),
        (∀ i ∈ s, GoodState (w1 + w2) (g i)) →
        (∀ i ∈ s, decAddr (w1 + w2) (g i) = a i) →
        (∀ i ∈ s, ∀ j, j < k → g i (pos j) = (T (a i)).testBit j) →
        (∀ i ∈ s, ∀ j, k ≤ j → j < W → g i (pos j) = false) →
        c_eval (sharedRelAuxSplitPC dim pos w1 w2 W T k m)
            ((∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))
              * (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))ᴴ)
          = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (g i)))
              * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (g i)))ᴴ := by
  intro k
  induction k with
  | zero =>
      intro _ m _ g hgood hdec _ hcleared
      -- leaf: the PAPER-CONSISTENT phaseupPos cancels the carried phase; word cleared.
      -- the one-hot ancilla-clean guard is the JUST-MEASURED word positions (k=0).
      have hhot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → g i (pos h) = false := fun i hi h hh =>
        hcleared i hi h (Nat.zero_le h) (lt_of_lt_of_le hh hw1)
      simp only [sharedRelAuxSplitPC, clearWord, c_eval_embedU]
      rw [conj_outer_product (uc_eval (phaseupPos dim (combinedPhaseF W T m) w1 w2 pos))
            (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i)),
          leaf_cancels_phase_splitPC w1 w2 W pos T hw1 hdim hpos hpos_high hinj s α g a m
            hgood hdec hhot]
  | succ k ih =>
      intro hkW m hmzero g hgood hdec hload hcleared
      have hk_lt : k < W := hkW
      have hk_le : k ≤ W := Nat.le_of_lt hkW
      -- unfold one level of the tree
      simp only [sharedRelAuxSplitPC, c_eval_useq, c_eval_meas, c_eval_embedU]
      set qk := pos k with hqk_def
      have hqk : qk < dim := hpos k hk_lt
      have hqk_high : 2 * (w1 + w2) < qk := hpos_high k hk_lt
      have hmk : m k = false := hmzero k (Nat.lt_succ_self k)
      have hbitk : ∀ i ∈ s, g i qk = (T (a i)).testBit k := fun i hi =>
        hload i hi k (Nat.lt_succ_self k)
      -- abbreviations for the carried-phase family at outcome record m'
      set Φ : (Nat → Bool) → Matrix (Fin (2^dim)) (Fin 1) ℂ :=
        fun m' => ∑ i ∈ s, (α i * sgn (combinedPhaseF W T m' (a i))) • f_to_vec dim (g i)
        with hΦ_def
      -- the level-k cleared family (bit qk cleared) for outcome record m'
      set Φb : (Nat → Bool) → Matrix (Fin (2^dim)) (Fin 1) ℂ :=
        fun m' => ∑ i ∈ s, (α i * sgn (combinedPhaseF W T m' (a i)))
          • f_to_vec dim (update (g i) qk false) with hΦb_def
      -- the PLAIN cleared target at level k+1
      set Ψ : Matrix (Fin (2^dim)) (Fin 1) ℂ :=
        ∑ i ∈ s, α i • f_to_vec dim (clearWord pos (k + 1) (g i)) with hΨ_def
      -- both branches: (X if b)·(P_b·(H·Φ m)) = (√2/2)• Φb (m[k:=b])  (REUSED branch lemma)
      have hbr1 : uc_eval (BaseUCom.X qk : BaseUCom dim)
          * (proj qk dim true * (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m))
          = (Real.sqrt 2 / 2 : ℂ) • Φb (Function.update m k true) := by
        have := branch_superposition W T qk k hqk hk_lt true s α g a m hmk hbitk
        simpa only [if_pos rfl, hΦ_def, hΦb_def] using this
      have hbr0 : proj qk dim false * (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m)
          = (Real.sqrt 2 / 2 : ℂ) • Φb (Function.update m k false) := by
        have := branch_superposition W T qk k hqk hk_lt false s α g a m hmk hbitk
        simpa only [if_neg (by decide : ¬ (false = true)), Matrix.one_mul, hΦ_def, hΦb_def] using this
      -- IH prerequisites (shared across b): GoodState / decAddr / load / cleared preserved
      have hgood_b : ∀ i ∈ s, GoodState (w1 + w2) (update (g i) qk false) := fun i hi =>
        GoodState_update_word (w1 + w2) (g i) qk (by omega) false (hgood i hi)
      have hdec_b : ∀ i ∈ s, decAddr (w1 + w2) (update (g i) qk false) = a i := fun i hi => by
        rw [decAddr_update_word (w1 + w2) (g i) qk hqk_high false]
        exact hdec i hi
      have hload_b : ∀ i ∈ s, ∀ j, j < k → update (g i) qk false (pos j) = (T (a i)).testBit j :=
        fun i hi j hj => by
          have hjW : j < W := lt_of_lt_of_le hj hk_le
          have hpjne : pos j ≠ qk := hinj j hjW k hk_lt (by omega)
          rw [update_neq _ _ _ _ hpjne]
          exact hload i hi j (Nat.lt_succ_of_lt hj)
      -- the WORD-CLEARED-ABOVE-k invariant descends: clearing `pos k` adds it to the set
      have hcleared_b : ∀ i ∈ s, ∀ j, k ≤ j → j < W → update (g i) qk false (pos j) = false :=
        fun i hi j hjk hjW => by
          by_cases hjeqk : j = k
          · subst hjeqk; rw [update_eq]
          · have hpjne : pos j ≠ qk := hinj j hjW k hk_lt (fun h => hjeqk h)
            rw [update_neq _ _ _ _ hpjne]
            exact hcleared i hi j (by omega) hjW
      -- IH applied at m[k:=b] on the cleared family gives the SAME plain Ψ
      have hclear_eq : ∀ i, clearWord pos k (update (g i) qk false) = clearWord pos (k + 1) (g i) := by
        intro i
        show clearWord pos k (update (g i) qk false) = update (clearWord pos k (g i)) (pos k) false
        rw [clearWord_update_comm pos k (g i) qk false
              (fun j hj => hinj j (lt_of_lt_of_le hj hk_le) k hk_lt (by omega))]
      have hIHb : ∀ (b : Bool),
          c_eval (sharedRelAuxSplitPC dim pos w1 w2 W T k (Function.update m k b))
            (Φb (Function.update m k b) * (Φb (Function.update m k b))ᴴ) = Ψ * Ψᴴ := by
        intro b
        have hmzero_b : ∀ j, j < k → (Function.update m k b) j = false := by
          intro j hj
          rw [Function.update_of_ne (by omega : j ≠ k)]; exact hmzero j (Nat.lt_succ_of_lt hj)
        have hih := ih hk_le (Function.update m k b) hmzero_b (fun i => update (g i) qk false)
          hgood_b hdec_b hload_b hcleared_b
        have hsum : (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (update (g i) qk false))) = Ψ := by
          rw [hΨ_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hclear_eq i]
        rw [hΦb_def, hih, hsum]
      -- assemble the density: each branch contributes (1/2)•ΨΨᴴ, summing to ΨΨᴴ
      rw [conj_outer_product (uc_eval (BaseUCom.H qk)) (Φ m),
          conj_outer_product (proj qk dim true) (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m),
          conj_outer_product (uc_eval (BaseUCom.X qk))
            (proj qk dim true * (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m)),
          conj_outer_product (proj qk dim false) (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m),
          hbr1, hbr0,
          FormalRV.Shor.MeasuredANDUncompute.smul_outer_product,
          FormalRV.Shor.MeasuredANDUncompute.smul_outer_product,
          FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star,
          c_eval_smul, c_eval_smul, hIHb true, hIHb false, ← add_smul]
      norm_num

/-- **★ D2 — THE PAPER-CONSISTENT SELECT-SWAP (√-cost) WORD-UNCOMPUTE CHANNEL ★.**
    SAME `clearWord` conclusion as `SharedFixup.sharedWordRelease_perfect`, but the
    leaf is the SELECT-SWAP `phaseupPos` with the one-hot register on the FREED WORD
    positions (`posSel = pos`, ZERO extra ancillae — the paper's construction).  On
    every lookup-computed `GoodState` family (ctrl set, AND-ladder clean, word bit
    `pos j` holding `T[aᵢ].bit j`, `aᵢ = decAddr`), the SELECT-SWAP release CLEARS the
    whole word register to |0…0⟩ — coefficients + ALL coherences intact — at the
    paper's √-cost, with the one-hot reusing the just-measured word qubits.

    Top-level instance of `sharedRelAuxSplitPC_perfect` at `k = W`, `m ≡ false`: the
    word-bits-hold-`T[a]` hypothesis gives the loaded invariant, the cleared-above-`W`
    invariant is vacuous at `k = W`, `combinedPhaseF_const_false` makes the carried
    phase trivial, and the SELECT-SWAP leaf (on the just-measured positions) cancels
    the accumulated measurement phase.  Requires ONLY the extra `2^w1 ≤ W = bits`. -/
theorem sharedWordReleaseSplitPC_perfect {dim : Nat} {ι : Type*} (w1 w2 W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat) (a : ι → Nat)
    (hw1 : 2 ^ w1 ≤ W)
    (hdim : 2 * (w1 + w2) < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * (w1 + w2) < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState (w1 + w2) (g i))
    (hdec : ∀ i ∈ s, decAddr (w1 + w2) (g i) = a i)
    (hword : ∀ i ∈ s, ∀ j, j < W → g i (pos j) = (T (a i)).testBit j) :
    c_eval (sharedWordReleaseSplitPC dim pos w1 w2 W T)
        ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))
          * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))ᴴ := by
  have hcore := sharedRelAuxSplitPC_perfect w1 w2 W pos T hw1 hdim hpos hpos_high hinj s α a
    W (le_refl W) (fun _ => false) (fun _ _ => rfl) g hgood hdec hword
    (fun i _ j _ hjW => absurd hjW (by omega))
  -- the all-`false` outcome makes the carried phase trivial: sgn(false) = 1.
  have hphase : ∀ i, (α i * sgn (combinedPhaseF W T (fun _ => false) (a i))) = α i := fun i => by
    rw [combinedPhaseF_const_false W T (a i)]; simp [sgn]
  simp only [hphase] at hcore
  exact hcore

/-! ## §4. D3 (def) — the PAPER-CONSISTENT SELECT-SWAP measured lookup-add gadget. -/

/-- **★ THE PAPER-CONSISTENT (√-cost) MEASURED LOOKUP-ADD gadget** (a `BaseCom dim`).
    Same self-clean coherent read + Cuccaro add as
    `UnaryLookupAdd.measuredLookupAddUnary`, but the word release is the
    PAPER-CONSISTENT SELECT-SWAP √-cost `sharedWordReleaseSplitPC` whose one-hot
    register REUSES the freed word positions (`posSel = addendIdx q_start`, ZERO extra
    ancillae).  Runs `babbushReadInPlaceCoh ; embedU(cuccaro) ;
    sharedWordReleaseSplitPC`. -/
def measuredLookupAddUnarySplitPC (w1 w2 bits q_start : Nat) (T : Nat → Nat) (dim : Nat) :
    BaseCom dim :=
  Com.useq (Com.useq
    (babbushReadInPlaceCoh dim (w1 + w2) (addendIdx q_start) bits T)
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (sharedWordReleaseSplitPC dim (addendIdx q_start) w1 w2 bits T)

/-! ## §5. D3 (channel) — the net density channel (PAPER-CONSISTENT SELECT-SWAP release).

Same conclusion (byte-identical output map `clearWord ∘ cuccaro ∘ read`) as
`UnaryLookupAdd.measuredLookupAddUnary_channel`; the proof MIRRORS it, using
`sharedWordReleaseSplitPC_perfect` (D2).  The read + add stages are IDENTICAL; the
release clears the word to the SAME `clearWord` map.  The ONLY new hypothesis over the
flat channel is `2^w1 ≤ bits` (paper: `√(2^g) ≤ n`) — NO fresh-block `hbaseq`, NO
one-hot-clean input guard `hhot` (the one-hot lands on the JUST-MEASURED word). -/

/-- **★ D3 — THE PAPER-CONSISTENT SELECT-SWAP MEASURED LOOKUP-ADD NET DENSITY CHANNEL ★.**
    On a clean superposition (`CleanUnaryLookupInput` at address `a i`), the
    PAPER-CONSISTENT SELECT-SWAP measured lookup-add acts as `clearWord ∘ cuccaro ∘
    read` — BYTE-IDENTICAL RHS to `UnaryLookupAdd.measuredLookupAddUnary_channel` (only
    the LHS `BaseCom` differs: PAPER-CONSISTENT SELECT-SWAP √-release, one-hot on the
    freed word positions, vs FLAT release).  `read` is the reversible twin
    `babbushReadInPlaceRev`.  Guard = `CleanUnaryLookupInput` + `2^w1 ≤ bits` — ZERO
    extra ancillae, NO fresh-block guard. -/
theorem measuredLookupAddUnarySplitPC_channel
    {dim : Nat} {ι : Type*} (w1 w2 bits q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hw1 : 2 ^ w1 ≤ bits)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hclean : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (e i)) :
    c_eval (measuredLookupAddUnarySplitPC w1 w2 bits q_start T dim)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim
            (clearWord (addendIdx q_start) bits
              (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
                (Gate.applyNat (babbushReadInPlaceRev (w1 + w2) (addendIdx q_start) bits T)
                  (e i)))))
          * (∑ i ∈ s, α i • f_to_vec dim
            (clearWord (addendIdx q_start) bits
              (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
                (Gate.applyNat (babbushReadInPlaceRev (w1 + w2) (addendIdx q_start) bits T)
                  (e i)))))ᴴ := by
  set w := w1 + w2 with hwdef
  -- ── addend (word) position facts ──
  have hpos_lt : ∀ j, j < bits → addendIdx q_start j < dim := fun j hj => by
    unfold addendIdx; omega
  have hpos_high : ∀ j, j < bits → 2 * w < addendIdx q_start j := fun j _ => by
    unfold addendIdx; omega
  have hinj : ∀ j, j < bits → ∀ k, k < bits → j ≠ k →
      addendIdx q_start j ≠ addendIdx q_start k := fun j _ k _ hjk h => by
    unfold addendIdx at h; omega
  -- disjointness of the addend from ctrl / address / AND-ladder (all below q_start)
  have hctrl_ne : ∀ k, k < bits → ulookup_ctrl_idx ≠ addendIdx q_start k := fun k _ => by
    unfold ulookup_ctrl_idx addendIdx; omega
  have haddr_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_address_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_address_idx addendIdx; omega
  have hand_ne : ∀ i, i < w → ∀ k, k < bits → ulookup_and_idx i ≠ addendIdx q_start k :=
    fun i _ k _ => by unfold ulookup_and_idx addendIdx; omega
  -- ── well-typedness ──
  have hwt_readRev : Gate.WellTyped dim (babbushReadInPlaceRev w (addendIdx q_start) bits T) :=
    babbushReadInPlaceRev_wellTyped w bits (addendIdx q_start) T dim hw (by omega)
      (fun j hj => ⟨hpos_lt j hj, hpos_high j hj⟩)
  have hwt_add : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits q_start) :=
    cuccaro_n_bit_adder_full_wellTyped bits q_start dim (by omega)
  -- ── the two per-block intermediate superposition families ──
  set g1 : ι → Nat → Bool :=
    fun i => Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) with hg1
  set g2 : ι → Nat → Bool :=
    fun i => Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) with hg2
  -- ── g1 register facts (the reversible read agrees with the measured self-clean read) ──
  have hg1_eq : ∀ i ∈ s,
      g1 i = EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i) := fun i hi => by
    simp only [hg1]
    exact babbushReadInPlaceRev_agrees w bits (addendIdx q_start) T (e i)
      (fun j _ => hpos_high j (by omega))
      (fun k hk => (hclean i hi).hand k hk)
  have hsel1 : ∀ i ∈ s,
      (∀ j, j < bits → EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i)
          (addendIdx q_start j) = xor (e i (addendIdx q_start j)) ((T (a i)).testBit j))
      ∧ (∀ p, (∀ j, j < bits → p ≠ addendIdx q_start j) →
          EGate.applyNat (babbushReadInPlace w (addendIdx q_start) bits T) (e i) p = e i p) :=
    fun i hi => babbushReadInPlace_selects w bits T (addendIdx q_start) (e i) (a i) hw
      (hclean i hi).ha (hclean i hi).hctrl (hclean i hi).haddr (hclean i hi).hand
      (fun j _ => hpos_high j (by omega))
      (fun j k hj hk h => by unfold addendIdx at h; omega)
  have hg1_ctrl : ∀ i ∈ s, g1 i ulookup_ctrl_idx = true := fun i hi => by
    rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun k hk => hctrl_ne k hk)]; exact (hclean i hi).hctrl
  have hg1_addr : ∀ i ∈ s, ∀ k, k < w → g1 i (ulookup_address_idx k) = (a i).testBit k :=
    fun i hi k hk => by
      rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun l hl => haddr_ne k hk l hl)]
      exact (hclean i hi).haddr k hk
  have hg1_and : ∀ i ∈ s, ∀ k, k < w → g1 i (ulookup_and_idx k) = false := fun i hi k hk => by
    rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun l hl => hand_ne k hk l hl)]
    exact (hclean i hi).hand k hk
  have hg1_addend : ∀ i ∈ s, ∀ j, j < bits → g1 i (addendIdx q_start j) = (T (a i)).testBit j :=
    fun i hi j hj => by
      rw [hg1_eq i hi, (hsel1 i hi).1 j hj, (hclean i hi).hword j hj, Bool.false_xor]
  -- ── g2 register facts (Cuccaro frames the read registers below q_start, preserves addend) ──
  have hg2_ctrl : ∀ i ∈ s, g2 i ulookup_ctrl_idx = true := fun i hi => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
      (by simp only [ulookup_ctrl_idx]; omega)]
    exact hg1_ctrl i hi
  have hg2_addr : ∀ i ∈ s, ∀ k, k < w → g2 i (ulookup_address_idx k) = (a i).testBit k :=
    fun i hi k hk => by
      simp only [hg2]
      rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
        (by simp only [ulookup_address_idx]; omega)]
      exact hg1_addr i hi k hk
  have hg2_and : ∀ i ∈ s, ∀ k, k < w → g2 i (ulookup_and_idx k) = false := fun i hi k hk => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _
      (by simp only [ulookup_and_idx]; omega)]
    exact hg1_and i hi k hk
  have hg2_addend : ∀ i ∈ s, ∀ j, j < bits → g2 i (addendIdx q_start j) = (T (a i)).testBit j :=
    fun i hi j hj => by
      simp only [hg2]
      show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) (q_start + 2 * j + 2) = _
      rw [(cuccaro_n_bit_adder_full_correct bits q_start (g1 i)).2.2 j hj]
      exact hg1_addend i hi j hj
  -- ── g2 is a GoodState w whose word holds T[a i], with decAddr w (g2 i) = a i ──
  have hgood2 : ∀ i ∈ s, GoodState w (g2 i) := fun i hi => ⟨hg2_ctrl i hi, hg2_and i hi⟩
  have hdec2 : ∀ i ∈ s, decAddr w (g2 i) = a i := fun i hi =>
    decAddr_eq w (g2 i) (a i) (hclean i hi).ha (fun t ht => hg2_addr i hi t ht)
  have hdim_w : 2 * w < dim := by omega
  -- ══════════════ THE FOLD ══════════════
  unfold measuredLookupAddUnarySplitPC
  simp only [c_eval_useq]
  -- self-clean coherent read (channel = reversible twin's conjugation) → superposition g1
  rw [babbushReadInPlace_channel w bits (addendIdx q_start) T s α e hw (by omega) hpos_lt
        hpos_high (fun i hi k hk => (hclean i hi).hand k hk),
      conj_push (babbushReadInPlaceRev w (addendIdx q_start) bits T) hwt_readRev s α e]
  have hf1 : ∀ i, Gate.applyNat (babbushReadInPlaceRev w (addendIdx q_start) bits T) (e i) = g1 i :=
    fun _ => rfl
  simp only [hf1]
  -- add (unitary push) → superposition g2
  rw [embedU_gate_on_superposition (cuccaro_n_bit_adder_full bits q_start) hwt_add s α g1]
  have hf2 : ∀ i, Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) = g2 i := fun _ => rfl
  simp only [hf2]
  -- PAPER-CONSISTENT SELECT-SWAP √-release clears the word on the loaded g2 family
  rw [sharedWordReleaseSplitPC_perfect w1 w2 bits (addendIdx q_start) T a hw1 hdim_w
        hpos_lt hpos_high hinj s α g2 hgood2 hdec2 (fun i hi J hJ => hg2_addend i hi J hJ)]

/-! ## §6. D4 — the channel-EQUALITY handle (PAPER-CONSISTENT SELECT-SWAP = FLAT).

Both the PAPER-CONSISTENT SELECT-SWAP release (D3) and the FLAT release
(`UnaryLookupAdd.measuredLookupAddUnary_channel`) clear the word to the SAME
`clearWord ∘ cuccaro ∘ read` output density on the clean family.  So the two channels
are EQUAL on the clean input — the transport handle for the next round. -/

/-- **★ D4 — THE CHANNEL EQUALITY ★.**  On the clean family, the PAPER-CONSISTENT
    SELECT-SWAP measured lookup-add (D3) has the SAME channel as the FLAT one
    (`UnaryLookupAdd.measuredLookupAddUnary`): both equal the same
    `clearWord ∘ cuccaro ∘ read` output density.  The handle the next round uses to
    transport the R4 success chain onto the PAPER-CONSISTENT √-cost object.  Guard =
    `CleanUnaryLookupInput` + `2^w1 ≤ bits` — ZERO extra ancillae. -/
theorem measuredLookupAddUnarySplitPC_channel_eq_flat
    {dim : Nat} {ι : Type*} (w1 w2 bits q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hw1 : 2 ^ w1 ≤ bits)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hclean : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (e i)) :
    c_eval (measuredLookupAddUnarySplitPC w1 w2 bits q_start T dim)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = c_eval (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary
            (w1 + w2) w1 w2 bits q_start T dim)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ) := by
  rw [measuredLookupAddUnarySplitPC_channel w1 w2 bits q_start T s α e a hw hq hw1 hdim hclean,
      FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary_channel
        w1 w2 bits q_start T s α e a hw hq hdim hclean]

/-! ## §7. Non-vacuity — a concrete small clean input with `T[addr] ≠ 0`.

The one-hot register REUSES the word positions, so there is no separate one-hot-clean
guard to satisfy — only `CleanUnaryLookupInput` and `2^w1 ≤ bits`. -/

/-- **Non-vacuity of the PAPER-CONSISTENT SELECT-SWAP channel** (with a NONZERO
    looked-up value).  Layout `w1 = 1`, `w2 = 1` (so `w = 2`), `bits = 2`
    (`2^w1 = 2 ≤ bits`), address value `a = 0`, table `T ≡ 1` (so `T[a] = 1 ≠ 0`),
    Cuccaro at `q_start = 6` (`> 2·w = 4`).  The all-|0⟩-but-ctrl state satisfies
    `CleanUnaryLookupInput`, so `measuredLookupAddUnarySplitPC_channel` / `_eq_flat`
    are NOT vacuous.  NO one-hot-clean guard is needed (the one-hot is the word). -/
example :
    CleanUnaryLookupInput 2 2 6 (fun _ => 1) 0 (fun p => decide (p = ulookup_ctrl_idx)) := by
  refine
    { hctrl := by simp
      haddr := ?_
      hand := ?_
      hword := ?_
      ha := by decide }
  · intro k hk
    interval_cases k <;>
      simp only [ulookup_address_idx, ulookup_ctrl_idx] <;> decide
  · intro k hk
    interval_cases k <;>
      simp only [ulookup_and_idx, ulookup_ctrl_idx] <;> decide
  · intro j hj
    interval_cases j <;>
      simp only [addendIdx, ulookup_ctrl_idx] <;> decide

/-- The `2^w1 ≤ bits` guard is genuinely satisfiable at the witness layout (`2 ≤ 2`)
    and at the RSA-2048 layout (`2^5 = 32 ≤ 2048`) — the paper's `√(2^g) ≤ n`. -/
example : (2 : Nat) ^ 1 ≤ 2 := by norm_num
example : (2 : Nat) ^ 5 ≤ 2048 := by norm_num

end -- noncomputable section

/-! ## §8. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.leaf_cancels_phase_splitPC
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedRelAuxSplitPC_perfect
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.sharedWordReleaseSplitPC_perfect
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.measuredLookupAddUnarySplitPC_channel
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC.measuredLookupAddUnarySplitPC_channel_eq_flat

end FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplitPC
