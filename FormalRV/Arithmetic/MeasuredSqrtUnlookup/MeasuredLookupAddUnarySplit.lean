/-
  FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddUnarySplit
  ─────────────────────────────────────────────────────────────────────
  ★ THE SELECT-SWAP (√-cost) DENSITY RELEASE — the paper's measurement-based unlookup
  fixup (Gidney–Ekerå 2021 main.tex:594-597; estimate_costs.py:293
  `unlookup_depth = 2·√(2^g − 1)`) rebuilt at the DENSITY layer, replacing the FLAT
  `phaseLookup` (O(2^g)) leaf of `SharedFixupUncompute.sharedWordRelease` with the
  SELECT-SWAP `phaseup` (= `splitPhaseLookup`, `4·(2^w1−1) + 2·(2^w2−1)` Toffoli, the
  paper √-count).

  ## Why this file exists

  The route-B density release `SharedFixup.sharedWordRelease` fires a FLAT
  `phaseLookup(combinedPhaseF W T m)` at each measurement leaf — an O(2^g) fixup,
  ~1.35× the paper cost (validate_select_swap_unlookup.py, (B)).  The PAPER charges a
  SELECT-SWAP √-cost fixup.  NUMERICS (.recycle_design/validate_select_swap_unlookup.py,
  (A)) confirm the select-swap circuit computes the IDENTICAL parity phase
  `F_m(a) = ⟨m, T[a]⟩ mod 2` for every `(m, a)` — so swapping the FLAT leaf for the
  SELECT-SWAP leaf changes ONLY the cost, never the phase, hence never the `clearWord`
  channel.

  ## What is mirrored (and what is genuinely reused)

  The phase-ACCUMULATION induction of `SharedFixupUncompute` is entirely about the
  measurement TREE (`H ; meas ; X` per word bit) and the carried phase
  `sgn(combinedPhaseF W T m)` — it is phaseup-AGNOSTIC.  Only the LEAF cancellation
  changes: the flat `phaseLookup_diagonal` is replaced by the SELECT-SWAP
  `phaseup_diagonal`, and since BOTH stamp the SAME table phase
  `(−1)^(ctrl ∧ combinedPhaseF W T m (addr))` (`phaseup = splitPhaseLookup`,
  `phaseLookup = flat`, SAME `F = combinedPhaseF`), the accumulated measurement phase
  cancels IDENTICALLY at the leaf.

  So this file REUSES verbatim (from `SharedFixup`):
    * `combinedPhaseF_update_split`, `combinedPhaseF_const_false`, `sgn`, `sgn_xor`
      — the phase algebra;
    * `branch_basis`, `branch_superposition` — the per-level meas density reduction
      (both about the tree + word register, no leaf/`GoodState` reference);
    * `clearWord_update_comm` — the clearing-order commutation.
  and re-derives ONLY the new leaf lemma (`leaf_cancels_phase_split`, via
  `phaseup_diagonal`) and the recursion around it (`sharedRelAuxSplit_perfect`),
  substituting `SplitGoodState`/`SplitGoodState_update_word` for
  `GoodState`/`GoodState_update_word` and threading the one-hot ancilla-clean guard
  `hhot` (the extra frame the SELECT-SWAP one-hot block needs).

  ## Deliverables

    D1. `sharedRelAuxSplit` / `sharedWordReleaseSplit` — the release with the
        SELECT-SWAP `phaseup` leaf (extra `w1 w2 base` params).
    D2. `sharedWordReleaseSplit_perfect` — SAME `clearWord` channel conclusion, for
        the SELECT-SWAP release.
    D3. `measuredLookupAddUnarySplit` — `read ; add ; sharedWordReleaseSplit`.
    D4. `measuredLookupAddUnarySplit_channel` — SAME conclusion as
        `UnaryLookupAdd.measuredLookupAddUnary_channel` (byte-identical output map,
        only the LHS `BaseCom` differs — SELECT-SWAP release).
    D5. `measuredLookupAddUnarySplit_channel_eq_flat` — the channel-EQUALITY handle:
        `c_eval (…Split…) ρ = c_eval (…flat…) ρ` on the clean family (both = the same
        `clearWord` output density).

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
-/
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixupUncompute
import FormalRV.Arithmetic.MeasuredSqrtUnlookup.MeasuredLookupAddUnary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplit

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
open FormalRV.Shor.PhaseLookupFixup (decAddr GoodState decAddr_eq)
open FormalRV.Shor.SplitPhaseFixup (SplitGoodState SplitGoodState_update_word)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel
open FormalRV.Shor.MeasuredBabbushLookupAddShared (combinedPhaseF)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd
  (CleanUnaryLookupInput measuredLookupAddUnary measuredLookupAddUnary_channel)
open FormalRV.Arithmetic.Phaseup (phaseup phaseup_diagonal phaseupSkeleton)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup
  (sgn sgn_xor combinedPhaseF_congr combinedPhaseF_update_split combinedPhaseF_const_false
   branch_basis branch_superposition clearWord_update_comm)
open Matrix

noncomputable section

/-! ## §1. D1 — the SELECT-SWAP (√-cost) shared release.

Mirror of `SharedFixup.sharedRelAux` / `sharedWordRelease`, but the LEAF is the
SELECT-SWAP `phaseup dim (combinedPhaseF W T m) w1 w2 base` (`= splitPhaseLookup`,
the paper √-fixup) instead of the FLAT `phaseLookup dim w (combinedPhaseF W T m)`.
The measurement TREE (`H ; meas ; X` per word bit `pos k`, recording `mₖ`) is
IDENTICAL; only the leaf fixup differs.  Extra params `w1 w2 base` thread the split
select-swap layout. -/

/-- The nested measure-all-then-ONE-SELECT-SWAP-lookup release.  Peels word bit `k`
    (X-measure + reset, recording `mₖ`); at the leaf (all bits measured, `m`
    classical) applies the SINGLE combined SELECT-SWAP fixup
    `phaseup(combinedPhaseF W T m) w1 w2 base` — the √-cost paper unlookup. -/
def sharedRelAuxSplit (dim : Nat) (pos : Nat → Nat) (w1 w2 base W : Nat) (T : Nat → Nat) :
    Nat → (Nat → Bool) → BaseCom dim
  | 0, m => Com.embedU (phaseup dim (combinedPhaseF W T m) w1 w2 base)
  | k + 1, m =>
      Com.useq (Com.embedU (BaseUCom.H (pos k)))
        (Com.meas (pos k)
          (Com.useq (Com.embedU (BaseUCom.X (pos k)))
            (sharedRelAuxSplit dim pos w1 w2 base W T k (Function.update m k true)))
          (sharedRelAuxSplit dim pos w1 w2 base W T k (Function.update m k false)))

/-- **The SELECT-SWAP (√-cost) shared word release** (a `BaseCom`): measure all `W`
    word bits, then ONE combined SELECT-SWAP `phaseup` fixup.  The paper's √-cost
    (`4·(2^w1−1) + 2·(2^w2−1)`) unlookup, vs `SharedFixup.sharedWordRelease`'s FLAT
    `O(2^g)` fixup. -/
def sharedWordReleaseSplit (dim : Nat) (pos : Nat → Nat) (w1 w2 base W : Nat)
    (T : Nat → Nat) : BaseCom dim :=
  sharedRelAuxSplit dim pos w1 w2 base W T W (fun _ => false)

/-! ## §2. The leaf: the SELECT-SWAP `phaseup` fixup cancels the carried phase.

The ONLY genuinely new lemma.  At the leaf (all word bits cleared, `m` recorded),
the SELECT-SWAP `phaseup(combinedPhaseF W T m) w1 w2 base` multiplies branch `i` by
`(−1)^{combinedPhaseF W T m (aᵢ)}` — the SAME table phase as the flat
`phaseLookup`, `phaseup = splitPhaseLookup`, `F = combinedPhaseF` — exactly the
inverse of the carried phase `sgn(combinedPhaseF W T m aᵢ)`, restoring `αᵢ`.
Reuses `phaseup_diagonal` (the SELECT-SWAP diagonal), threading the one-hot
ancilla-clean guard `hhot`. -/

/-- The SELECT-SWAP leaf `phaseup` on the phase-carrying superposition returns the
    plain (phase-cancelled) superposition.  Direct analogue of
    `SharedFixup.leaf_cancels_phase`, with `phaseLookup_diagonal` replaced by
    `phaseup_diagonal` (SAME table phase `F = combinedPhaseF`), plus the one-hot
    ancilla-clean guard `hhot`. -/
theorem leaf_cancels_phase_split {dim : Nat} {ι : Type*} (w1 w2 base W : Nat)
    (T : Nat → Nat)
    (hbase : 2 * (w1 + w2) < base) (hdim : base + 2 ^ w1 ≤ dim)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) (a : ι → Nat) (m : Nat → Bool)
    (hgood : ∀ i ∈ s, SplitGoodState w1 w2 base (g i))
    (hdec : ∀ i ∈ s, decAddr (w1 + w2) (g i) = a i) :
    uc_eval (phaseup dim (combinedPhaseF W T m) w1 w2 base)
        * (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))
      = ∑ i ∈ s, α i • f_to_vec dim (g i) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul,
      phaseup_diagonal dim w1 w2 base (combinedPhaseF W T m) (g i) hbase hdim
        (hgood i hi).1.2 (hgood i hi).2,
      (hgood i hi).1.1, Bool.true_and, hdec i hi, smul_smul]
  -- diagonal factor = sgn(combinedPhaseF W T m (a i)); carried phase = same ⇒ product 1
  congr 1
  show α i * sgn (combinedPhaseF W T m (a i))
        * (if combinedPhaseF W T m (a i) then (-1:ℂ) else 1) = α i
  cases combinedPhaseF W T m (a i) <;> simp [sgn]

/-! ## §3. D2 — the SELECT-SWAP release's perfect-clear CHANNEL.

The phase-ACCUMULATION recursion, mirroring `SharedFixup.sharedRelAux_perfect`.  The
INDUCTIVE STEP is byte-identical (it is about the measurement tree + word register:
the two `meas` branches BOTH reduce, via the REUSED `branch_superposition`, to
`(√2/2) •` the level-`k` family at `m[k:=b]`, whose IH output is the SAME plain
cleared family) — the only substitution is `SplitGoodState_update_word` for
`GoodState_update_word` (word register above the one-hot block, `hpos_high` now
`base + 2^w1 ≤ pos j`) and the extra `hhot` frame.  The BASE case swaps
`leaf_cancels_phase` for `leaf_cancels_phase_split`. -/

/-- **★ THE CORE SELECT-SWAP RECURSION** (mirror of `SharedFixup.sharedRelAux_perfect`).
    For every depth `k ≤ W`, on a loaded phase-carrying `SplitGoodState` family, the
    SELECT-SWAP release sub-tree `sharedRelAuxSplit … k m` sends the phase-carrying
    density to the PLAIN cleared density — coefficients + coherences intact.  Same
    proof shape as the flat recursion; the branch reductions (`branch_superposition`)
    are REUSED verbatim, and only the leaf uses the SELECT-SWAP `phaseup`. -/
theorem sharedRelAuxSplit_perfect {dim : Nat} {ι : Type*} (w1 w2 base W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat)
    (hbase : 2 * (w1 + w2) < base) (hdim : base + 2 ^ w1 ≤ dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → base + 2 ^ w1 ≤ pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (a : ι → Nat) :
    ∀ (k : Nat), k ≤ W → ∀ (m : Nat → Bool), (∀ j, j < k → m j = false) →
      ∀ (g : ι → Nat → Bool),
        (∀ i ∈ s, SplitGoodState w1 w2 base (g i)) →
        (∀ i ∈ s, decAddr (w1 + w2) (g i) = a i) →
        (∀ i ∈ s, ∀ j, j < k → g i (pos j) = (T (a i)).testBit j) →
        c_eval (sharedRelAuxSplit dim pos w1 w2 base W T k m)
            ((∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))
              * (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))ᴴ)
          = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (g i)))
              * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (g i)))ᴴ := by
  -- a word position is high enough that the address decoder ignores it (2*(w1+w2) < pos j)
  have hpos_addr_high : ∀ j, j < W → 2 * (w1 + w2) < pos j := fun j hj => by
    have h1 := hpos_high j hj
    have h2 : 0 ≤ (2:Nat) ^ w1 := Nat.zero_le _
    omega
  intro k
  induction k with
  | zero =>
      intro _ m _ g hgood hdec _
      -- leaf: the SELECT-SWAP phaseup cancels the carried phase; word already cleared.
      simp only [sharedRelAuxSplit, clearWord, c_eval_embedU]
      rw [conj_outer_product (uc_eval (phaseup dim (combinedPhaseF W T m) w1 w2 base))
            (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i)),
          leaf_cancels_phase_split w1 w2 base W T hbase hdim s α g a m hgood hdec]
  | succ k ih =>
      intro hkW m hmzero g hgood hdec hload
      have hk_lt : k < W := hkW
      have hk_le : k ≤ W := Nat.le_of_lt hkW
      -- unfold one level of the tree
      simp only [sharedRelAuxSplit, c_eval_useq, c_eval_meas, c_eval_embedU]
      set qk := pos k with hqk_def
      have hqk : qk < dim := hpos k hk_lt
      have hqk_high : 2 * (w1 + w2) < qk := hpos_addr_high k hk_lt
      have hqk_hot_high : base + 2 ^ w1 ≤ qk := hpos_high k hk_lt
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
      -- IH prerequisites (shared across b): SplitGoodState / decAddr / load preserved on update _ qk false
      have hgood_b : ∀ i ∈ s, SplitGoodState w1 w2 base (update (g i) qk false) := fun i hi =>
        SplitGoodState_update_word w1 w2 base (g i) qk hbase hqk_hot_high false (hgood i hi)
      have hdec_b : ∀ i ∈ s, decAddr (w1 + w2) (update (g i) qk false) = a i := fun i hi => by
        rw [FormalRV.Shor.PhaseLookupFixup.decAddr_update_word (w1 + w2) (g i) qk hqk_high false]
        exact hdec i hi
      have hload_b : ∀ i ∈ s, ∀ j, j < k → update (g i) qk false (pos j) = (T (a i)).testBit j :=
        fun i hi j hj => by
          have hjW : j < W := lt_of_lt_of_le hj hk_le
          have hpjne : pos j ≠ qk := hinj j hjW k hk_lt (by omega)
          rw [update_neq _ _ _ _ hpjne]
          exact hload i hi j (Nat.lt_succ_of_lt hj)
      -- IH applied at m[k:=b] on the cleared family gives the SAME plain Ψ
      have hclear_eq : ∀ i, clearWord pos k (update (g i) qk false) = clearWord pos (k + 1) (g i) := by
        intro i
        show clearWord pos k (update (g i) qk false) = update (clearWord pos k (g i)) (pos k) false
        rw [clearWord_update_comm pos k (g i) qk false
              (fun j hj => hinj j (lt_of_lt_of_le hj hk_le) k hk_lt (by omega))]
      have hIHb : ∀ (b : Bool),
          c_eval (sharedRelAuxSplit dim pos w1 w2 base W T k (Function.update m k b))
            (Φb (Function.update m k b) * (Φb (Function.update m k b))ᴴ) = Ψ * Ψᴴ := by
        intro b
        have hmzero_b : ∀ j, j < k → (Function.update m k b) j = false := by
          intro j hj
          rw [Function.update_of_ne (by omega : j ≠ k)]; exact hmzero j (Nat.lt_succ_of_lt hj)
        have hih := ih hk_le (Function.update m k b) hmzero_b (fun i => update (g i) qk false)
          hgood_b hdec_b hload_b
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

/-- **★ D2 — THE SELECT-SWAP (√-cost) WORD-UNCOMPUTE CHANNEL ★.**  SAME `clearWord`
    conclusion as `SharedFixup.sharedWordRelease_perfect`, but the leaf is the
    SELECT-SWAP `phaseup` (`splitPhaseLookup`, the paper √-fixup), not the FLAT
    `phaseLookup`.  On every lookup-computed `SplitGoodState` family (ctrl set,
    AND-ladder + one-hot ancillas clean, word bit `pos j` holding `T[aᵢ].bit j`,
    `aᵢ = decAddr`), the SELECT-SWAP release CLEARS the whole word register to
    |0…0⟩ — coefficients + ALL coherences intact — at the paper's √-cost.

    Top-level instance of `sharedRelAuxSplit_perfect` at `k = W`, `m ≡ false`:
    `combinedPhaseF_const_false` makes the carried phase trivial, so the input is the
    plain family and the SELECT-SWAP leaf cancels the accumulated measurement phase. -/
theorem sharedWordReleaseSplit_perfect {dim : Nat} {ι : Type*} (w1 w2 base W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat) (a : ι → Nat)
    (hbase : 2 * (w1 + w2) < base) (hdim : base + 2 ^ w1 ≤ dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → base + 2 ^ w1 ≤ pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, SplitGoodState w1 w2 base (g i))
    (hdec : ∀ i ∈ s, decAddr (w1 + w2) (g i) = a i)
    (hword : ∀ i ∈ s, ∀ j, j < W → g i (pos j) = (T (a i)).testBit j) :
    c_eval (sharedWordReleaseSplit dim pos w1 w2 base W T)
        ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))
          * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))ᴴ := by
  have hcore := sharedRelAuxSplit_perfect w1 w2 base W pos T hbase hdim hpos hpos_high hinj s α a
    W (le_refl W) (fun _ => false) (fun _ _ => rfl) g hgood hdec hword
  -- the all-`false` outcome makes the carried phase trivial: sgn(false) = 1.
  have hphase : ∀ i, (α i * sgn (combinedPhaseF W T (fun _ => false) (a i))) = α i := fun i => by
    rw [combinedPhaseF_const_false W T (a i)]; simp [sgn]
  simp only [hphase] at hcore
  exact hcore

/-! ## §4. D3 — the SELECT-SWAP measured lookup-add gadget. -/

/-- **★ D3 — THE SELECT-SWAP (√-cost) MEASURED LOOKUP-ADD gadget** (a `BaseCom dim`).
    Same self-clean coherent read + Cuccaro add as
    `UnaryLookupAdd.measuredLookupAddUnary`, but the word release is the SELECT-SWAP
    √-cost `sharedWordReleaseSplit` (paper unlookup) instead of the FLAT
    `sharedWordRelease`.  Runs `babbushReadInPlaceCoh ; embedU(cuccaro) ;
    sharedWordReleaseSplit`. -/
def measuredLookupAddUnarySplit (w1 w2 bits base q_start : Nat) (T : Nat → Nat) (dim : Nat) :
    BaseCom dim :=
  Com.useq (Com.useq
    (babbushReadInPlaceCoh dim (w1 + w2) (addendIdx q_start) bits T)
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (sharedWordReleaseSplit dim (addendIdx q_start) w1 w2 base bits T)

/-! ## §5. D4 — the net density channel (SELECT-SWAP release).

Same conclusion (byte-identical output map `clearWord ∘ cuccaro ∘ read`) as
`UnaryLookupAdd.measuredLookupAddUnary_channel`; the proof MIRRORS it, using
`sharedWordReleaseSplit_perfect` (D2) in place of `sharedWordRelease_perfect`.  The
read + add stages are IDENTICAL; the release clears the word to the SAME `clearWord`
map, so the output map — hence the whole RHS — is byte-identical.

The extra hypotheses vs the flat channel are exactly the SELECT-SWAP layout guards:
`hbase`, `hdim` (`base + 2^w1 ≤ dim`), `hpos_high` (word above the one-hot block),
and `hhot` (one-hot ancillas clean on every branch, preserved by read + add). -/

/-- **★ D4 — THE SELECT-SWAP MEASURED LOOKUP-ADD NET DENSITY CHANNEL ★.**  On a clean
    superposition (`CleanUnaryLookupInput` at address `a i`, PLUS the one-hot
    ancillas clean on every branch), the SELECT-SWAP measured lookup-add acts as
    `clearWord ∘ cuccaro ∘ read` — BYTE-IDENTICAL RHS to
    `UnaryLookupAdd.measuredLookupAddUnary_channel` (only the LHS `BaseCom` differs:
    SELECT-SWAP √-release vs FLAT release).  `read` is the reversible twin
    `babbushReadInPlaceRev`. -/
theorem measuredLookupAddUnarySplit_channel
    {dim : Nat} {ι : Type*} (w1 w2 bits base q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hbase : 2 * (w1 + w2) < base)
    (hbaseq : base + 2 ^ w1 ≤ q_start)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hclean : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (e i))
    (hhot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → e i (base + h) = false) :
    c_eval (measuredLookupAddUnarySplit w1 w2 bits base q_start T dim)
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
  -- word register sits ABOVE the one-hot block (`base + 2^w1 ≤ q_start ≤ addend`).
  have hbits_high : ∀ j, j < bits → base + 2 ^ w1 ≤ addendIdx q_start j := fun j _ => by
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
  -- one-hot block [base, base+2^w1) sits BELOW q_start (`base + 2^w1 ≤ q_start`), so it is
  -- distinct from the addend (which is ≥ q_start+2) AND below the Cuccaro adder's wires.
  have hhot_ne : ∀ h, h < 2 ^ w1 → ∀ k, k < bits → base + h ≠ addendIdx q_start k := fun h hh k _ => by
    unfold addendIdx; omega
  have hhot_below : ∀ h, h < 2 ^ w1 → base + h < q_start := fun h hh => by omega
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
  have hg1_hot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → g1 i (base + h) = false := fun i hi h hh => by
    rw [hg1_eq i hi, (hsel1 i hi).2 _ (fun k hk => hhot_ne h hh k hk)]
    exact hhot i hi h hh
  have hg1_addend : ∀ i ∈ s, ∀ j, j < bits → g1 i (addendIdx q_start j) = (T (a i)).testBit j :=
    fun i hi j hj => by
      rw [hg1_eq i hi, (hsel1 i hi).1 j hj, (hclean i hi).hword j hj, Bool.false_xor]
  -- ── g2 register facts (Cuccaro frames the read registers below q_start, preserves the addend) ──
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
  have hg2_hot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → g2 i (base + h) = false := fun i hi h hh => by
    simp only [hg2]
    rw [cuccaro_n_bit_adder_full_frame_below bits q_start (g1 i) _ (hhot_below h hh)]
    exact hg1_hot i hi h hh
  have hg2_addend : ∀ i ∈ s, ∀ j, j < bits → g2 i (addendIdx q_start j) = (T (a i)).testBit j :=
    fun i hi j hj => by
      simp only [hg2]
      show Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) (g1 i) (q_start + 2 * j + 2) = _
      rw [(cuccaro_n_bit_adder_full_correct bits q_start (g1 i)).2.2 j hj]
      exact hg1_addend i hi j hj
  -- ── g2 is a SplitGoodState whose word holds T[a i], with decAddr w (g2 i) = a i ──
  have hgood2 : ∀ i ∈ s, SplitGoodState w1 w2 base (g2 i) := fun i hi =>
    ⟨⟨hg2_ctrl i hi, hg2_and i hi⟩, hg2_hot i hi⟩
  have hdec2 : ∀ i ∈ s, decAddr w (g2 i) = a i := fun i hi =>
    decAddr_eq w (g2 i) (a i) (hclean i hi).ha (fun t ht => hg2_addr i hi t ht)
  -- ══════════════ THE FOLD ══════════════
  unfold measuredLookupAddUnarySplit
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
  -- SELECT-SWAP √-release clears the word on the loaded g2 family
  have hdimbase : base + 2 ^ w1 ≤ dim := by omega
  rw [sharedWordReleaseSplit_perfect w1 w2 base bits (addendIdx q_start) T a hbase hdimbase
        hpos_lt hbits_high hinj s α g2 hgood2 hdec2 (fun i hi J hJ => hg2_addend i hi J hJ)]

/-! ## §6. D5 — the channel-EQUALITY handle (SELECT-SWAP = FLAT on the clean family).

Both the SELECT-SWAP release (D4) and the FLAT release
(`UnaryLookupAdd.measuredLookupAddUnary_channel`) clear the word to the SAME
`clearWord ∘ cuccaro ∘ read` output density on the clean family — the whole point of
the numeric channel-preservation (validate_select_swap_unlookup.py, (A)).  So the two
channels are EQUAL on the clean input, which is the handle the next round uses to
transport the R4 success chain from the flat object onto the SELECT-SWAP object. -/

/-- **★ D5 — THE CHANNEL EQUALITY ★.**  On the clean family, the SELECT-SWAP measured
    lookup-add (D3) has the SAME channel as the FLAT one
    (`UnaryLookupAdd.measuredLookupAddUnary`): both equal the same
    `clearWord ∘ cuccaro ∘ read` output density.  The handle the next round uses to
    transport the R4 success chain onto the √-cost object. -/
theorem measuredLookupAddUnarySplit_channel_eq_flat
    {dim : Nat} {ι : Type*} (w1 w2 bits base q_start : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool) (a : ι → Nat)
    (hw : 0 < w1 + w2) (hq : 2 * (w1 + w2) < q_start)
    (hbase : 2 * (w1 + w2) < base)
    (hbaseq : base + 2 ^ w1 ≤ q_start)
    (hdim : q_start + 2 * bits + 1 ≤ dim)
    (hclean : ∀ i ∈ s, CleanUnaryLookupInput (w1 + w2) bits q_start T (a i) (e i))
    (hhot : ∀ i ∈ s, ∀ h, h < 2 ^ w1 → e i (base + h) = false) :
    c_eval (measuredLookupAddUnarySplit w1 w2 bits base q_start T dim)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = c_eval (FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary
            (w1 + w2) w1 w2 bits q_start T dim)
          ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ) := by
  rw [measuredLookupAddUnarySplit_channel w1 w2 bits base q_start T s α e a hw hq hbase hbaseq
        hdim hclean hhot,
      FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd.measuredLookupAddUnary_channel
        w1 w2 bits q_start T s α e a hw hq hdim hclean]

/-! ## §7. Non-vacuity — a concrete small clean input with `T[addr] ≠ 0`, one-hot clean. -/

/-- **Non-vacuity of the SELECT-SWAP channel** (with a NONZERO looked-up value).
    Layout `w1 = 1`, `w2 = 1` (so `w = 2`), `bits = 1`, address value `a = 0`, table
    `T ≡ 1` (so `T[a] = 1 ≠ 0`), one-hot block at `base = 5` (`> 2·w = 4`), Cuccaro at
    `q_start = 8` (`base + 2^w1 = 7 ≤ 8`, one-hot below the adder + addend).  The
    all-|0⟩-but-ctrl state satisfies `CleanUnaryLookupInput` and the one-hot clean
    guard, so `measuredLookupAddUnarySplit_channel` / `_eq_flat` are NOT vacuous. -/
example :
    CleanUnaryLookupInput 2 1 8 (fun _ => 1) 0 (fun p => decide (p = ulookup_ctrl_idx)) := by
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
  · intro j hj; obtain rfl : j = 0 := by omega
    simp only [addendIdx, ulookup_ctrl_idx]; decide

/-- The one-hot ancillas of the non-vacuity witness are clean (base = 5, above the
    ctrl wire = 0), so the SELECT-SWAP `hhot` guard is met. -/
example : ∀ h, h < 2 ^ 1 → (fun p => decide (p = ulookup_ctrl_idx)) (5 + h) = false := by
  intro h hh; interval_cases h <;> simp only [ulookup_ctrl_idx] <;> decide

end -- noncomputable section

/-! ## §8. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplit.leaf_cancels_phase_split
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplit.sharedRelAuxSplit_perfect
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplit.sharedWordReleaseSplit_perfect
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplit.measuredLookupAddUnarySplit_channel
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplit.measuredLookupAddUnarySplit_channel_eq_flat

end FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAddSplit
