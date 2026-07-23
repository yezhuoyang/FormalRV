/-
  FormalRV.Shor.SharedReleaseChannel — discharging `SharedReleasePerfectClear`
  (the shared single-lookup release's perfect-clear channel, obligation 7.5b of
  `FormalRV.Shor.MeasuredBabbushLookupAddShared`).

  ## What is proved

  `sharedWordRelease dim pos w W T` measures all `W` word bits of a QROM-loaded
  register (each bit `pos j` holding `T[addr].bit j`) WITHOUT the per-bit inline
  fixup of `measWordUncompute`, deferring ALL phase corrections to ONE combined
  leaf `phaseLookup(combinedPhaseF W T m)`.  The obligation is that this channel
  is the PERFECT uncompute on a loaded family — same conclusion as
  `measWordUncompute_qrom`, at one lookup instead of `W`.

  ## The proof idea (a DIRECT density induction, phase THREADED into the target)

  The module docstring of `MeasuredBabbushLookupAddShared` warns that this is
  "fundamentally harder" than the per-bit case because the measurement phase
  `(-1)^(<m,x>)` accumulates and is cancelled only at the leaf.  The resolution:
  we do NOT wait until the leaf — we THREAD the leaf phase into the target
  vector of the induction.  Concretely we prove, by induction on the number `k`
  of remaining word bits and for an arbitrary partial measurement string `m`:

      c_eval (sharedRelAux dim pos w W T k m) (psi * psiᴴ) = phiVec k m * (phiVec k m)ᴴ

  where `phiVec k m = Σ_i α_i · (-1)^(combinedPhaseF W T m (decAddr w (g i)))
                                 · |clear the first k word bits of g i>`.

  * BASE (`k = 0`): `sharedRelAux .. 0 m = embedU (phaseLookup .. (combinedPhaseF W T m))`;
    on a GoodState family the phase lookup is DIAGONAL (`phaseLookup_diagonal`),
    so the channel just conjugates by that diagonal, producing `phiVec 0 m`.

  * STEP (`k+1`): peel bit `k` with `H ; meas ; X` (NO inline fixup).  The KEY
    cancellation: outcome 1 carries the state phase `(-1)^(g_i bit k)` but recurses
    with `update m k true` (leaf phase includes bit k), outcome 0 carries `+1` and
    recurses with `update m k false`.  Since `g_i (pos k) = T[addr].bit k`
    (the lookup constraint), BOTH branches land on the SAME phase-threaded target
    `(√2/2) • phiVec k (update m k false)` — so `measBitUncompute_pure_step`
    (from `MeasuredLookupUncompute`) applies verbatim and the intermediate density
    is NEVER mixed at the level of the threaded target.  This is exactly why the
    single leaf fixup suffices, made into a Lean induction.

  Finally the top-level call is `k = W`, `m = fun _ => false`, whose leaf phase is
  `combinedPhaseF W T (fun _ => false) = false` (an empty parity) — so `phiVec W (fun _ => false)`
  is the plain word-cleared family, matching `clearWord`, and we recover the exact
  statement of `SharedReleasePerfectClear`.

  Reused, unmodified: `measBitUncompute_pure_step`, `measAND_branch0`,
  `clearWord`, `clearWord_apply_ne`, `conj_outer_product`, `smul_outer_product`,
  `sqrt2_half_mul_star` (channel plumbing); `phaseLookup_diagonal`,
  `decAddr`, `decAddr_update_word`, `GoodState`, `GoodState_update_word`
  (the phase-lookup diagonal action and its GoodState frame).

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.MeasuredBabbushLookupAddShared

namespace FormalRV.Shor.SharedReleaseChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.MeasuredLookupUncompute
open FormalRV.Shor.PhaseLookupFixup
open FormalRV.Shor.MeasuredBabbushLookupAddShared
open Matrix

noncomputable section

/-! ## §1. The combined phase table under a single-bit measurement update. -/

/-- The natural back-recurrence of `combinedPhaseF`: peeling the top word bit `W`. -/
theorem combinedPhaseF_succ (W : Nat) (T : Nat → Nat) (m : Nat → Bool) (v : Nat) :
    combinedPhaseF (W + 1) T m v
      = xor (combinedPhaseF W T m v) (m W && (T v).testBit W) := by
  unfold combinedPhaseF
  rw [List.range_succ, List.foldl_append]
  simp

/-- `combinedPhaseF` is unchanged by updating `m` at an index `k ≥ W` outside the
    folded range: the fold only reads `m 0, …, m (W-1)`. -/
theorem combinedPhaseF_update_ge (W : Nat) (T : Nat → Nat) (m : Nat → Bool) (v : Nat)
    (k : Nat) (hk : W ≤ k) (b : Bool) :
    combinedPhaseF W T (Function.update m k b) v = combinedPhaseF W T m v := by
  induction W with
  | zero => rfl
  | succ W ih =>
      rw [combinedPhaseF_succ, combinedPhaseF_succ, ih (by omega),
          Function.update_of_ne (by omega : W ≠ k)]

/-- `combinedPhaseF` toggles exactly the `k`-th contribution when `m k` flips.
    For `k < W`, updating `m` at `k` XORs in `b && (T v).testBit k` on top of the
    `m k = false` value. -/
theorem combinedPhaseF_update (W : Nat) (T : Nat → Nat) (m : Nat → Bool) (v : Nat)
    (k : Nat) (hk : k < W) (b : Bool) :
    combinedPhaseF W T (Function.update m k b) v
      = xor (combinedPhaseF W T (Function.update m k false) v) (b && (T v).testBit k) := by
  induction W with
  | zero => omega
  | succ W ih =>
      rw [combinedPhaseF_succ, combinedPhaseF_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · -- k < W: recurse on the head fold; the top bit W is untouched by update at k
        rw [ih hlt, Function.update_of_ne (by omega : W ≠ k),
            Function.update_of_ne (by omega : W ≠ k)]
        cases b <;> cases (T v).testBit k <;> cases (T v).testBit W <;>
          cases combinedPhaseF W T (Function.update m k false) v <;>
          cases m W <;> rfl
      · -- k = W: the head fold ignores index W, only the top bit toggles
        subst heq
        rw [combinedPhaseF_update_ge k T m v k (Nat.le_refl k) b,
            combinedPhaseF_update_ge k T m v k (Nat.le_refl k) false,
            Function.update_self, Function.update_self]
        cases b <;> cases (T v).testBit k <;>
          cases combinedPhaseF k T m v <;> rfl

/-! ## §2. The phase-threaded target vector of the induction.

    `phiVec k m` is the family after clearing the first `k` word bits, each
    coefficient multiplied by the leaf phase `(-1)^(combinedPhaseF W T m (decAddr addr))`.
    The whole content of the proof is that `sharedRelAux .. k m` sends `ψψᴴ` to
    `phiVec k m * (phiVec k m)ᴴ` — the leaf fixup threaded through the peel. -/

variable {dim : Nat} {ι : Type*}

/-- The phase-threaded, first-`k`-bits-cleared target family. -/
def phiVec (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) (k : Nat) (m : Nat → Bool) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ i ∈ s, α i •
    ((if combinedPhaseF W T m (decAddr w (g i)) then (-1 : ℂ) else 1)
      • f_to_vec dim (clearWord pos k (g i)))

/-! ## §3. The base case: the leaf `phaseLookup` acts as the threaded diagonal. -/

/-- On a GoodState family, the leaf `phaseLookup(combinedPhaseF W T m)` maps
    `Σ α_i |g_i⟩` to `phiVec 0 m` — its diagonal action IS the threaded phase. -/
theorem sharedRelAux_zero_vec (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (hdim : 2 * w < dim)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState w (g i)) (m : Nat → Bool) :
    uc_eval (phaseLookup dim w (combinedPhaseF W T m)) * (∑ i ∈ s, α i • f_to_vec dim (g i))
      = phiVec (dim := dim) w W pos T s α g 0 m := by
  rw [Matrix.mul_sum, phiVec]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul,
      phaseLookup_diagonal dim w (combinedPhaseF W T m) (g i) hdim (hgood i hi).2,
      (hgood i hi).1, Bool.true_and, clearWord, smul_comm]

/-- Base case (`k = 0`): the shared release with 0 remaining word bits is the leaf
    `phaseLookup(combinedPhaseF W T m)`, whose channel conjugation lands on `phiVec 0 m`. -/
theorem sharedRelAux_zero_channel (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (hdim : 2 * w < dim)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState w (g i)) (m : Nat → Bool) :
    c_eval (sharedRelAux dim pos w W T 0 m)
        ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = phiVec (dim := dim) w W pos T s α g 0 m
          * (phiVec (dim := dim) w W pos T s α g 0 m)ᴴ := by
  show c_eval (Com.embedU (phaseLookup dim w (combinedPhaseF W T m))) _ = _
  rw [c_eval_embedU, conj_outer_product,
      sharedRelAux_zero_vec w W pos T hdim s α g hgood m]

/-! ## §4. Structural helpers: clearing the top word bit commutes with the peel. -/

/-- Clearing the first `k` word bits commutes with any update at a position `q`
    disjoint from all of `pos 0, …, pos (k-1)`. -/
theorem clearWord_update_comm (pos : Nat → Nat) (k : Nat) (f : Nat → Bool)
    (q : Nat) (v : Bool) (hq : ∀ j, j < k → q ≠ pos j) :
    clearWord pos k (update f q v) = update (clearWord pos k f) q v := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [clearWord]
      rw [ih (fun j hj => hq j (Nat.lt_succ_of_lt hj)),
          update_comm _ _ _ _ _ (Ne.symm (hq k (Nat.lt_succ_self k)))]

/-- Clearing the first `k` word bits then clearing bit `pos k` = `clearWord pos (k+1)`. -/
theorem clearWord_succ_comm (pos : Nat → Nat) (k : Nat) (f : Nat → Bool)
    (hinj : ∀ j, j < k → pos j ≠ pos k) :
    clearWord pos k (update f (pos k) false) = clearWord pos (k + 1) f := by
  rw [clearWord_update_comm pos k f (pos k) false
        (fun j hj => Ne.symm (hinj j hj))]
  rfl

/-! ## §5. The two measurement branches on one basis state (vector level).

    The outcome-1 branch `X · proj_true · H` carries the deferred state phase
    `(-1)^(f q)` (NO inline fixup — the shared release defers it); the outcome-0
    branch `proj_false · H` is phase-free.  Both reset bit `q` to `0`. -/

/-- Outcome-1 branch (no inline fixup): `X · proj_true · (H |f⟩)` clears bit `q`
    and carries the DEFERRED phase `(-1)^(f q)`. -/
theorem xpt_branch1_basis (q : Nat) (hq : q < dim) (f : Nat → Bool) :
    uc_eval (BaseUCom.X q : BaseUCom dim)
        * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim f))
      = (Real.sqrt 2 / 2 : ℂ)
          • ((if f q then (-1 : ℂ) else 1) • f_to_vec dim (update f q false)) := by
  rw [f_to_vec_H_uc_eval dim q hq f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      proj_true_on_f_to_vec dim q hq, proj_true_on_f_to_vec dim q hq]
  simp only [update_eq, Bool.false_eq_true, if_true, if_false, smul_zero, zero_add]
  rw [Matrix.mul_smul, f_to_vec_X_uc_eval dim q hq (update f q true),
      update_idem, update_eq]
  simp only [Bool.not_true]
  rw [smul_smul, mul_comm]

/-- Outcome-1 branch on a superposition: `X · proj_true · H` clears bit `q` and
    folds the deferred phase `(-1)^(g_i q)` into each coefficient. -/
theorem xpt_branch1 (q : Nat) (hq : q < dim)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) :
    uc_eval (BaseUCom.X q : BaseUCom dim)
        * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim)
          * ∑ i ∈ s, α i • f_to_vec dim (g i)))
      = (Real.sqrt 2 / 2 : ℂ)
          • ∑ i ∈ s, α i • ((if g i q then (-1 : ℂ) else 1)
              • f_to_vec dim (update (g i) q false)) := by
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, xpt_branch1_basis q hq (g i)]
  exact smul_comm _ _ _

/-! ## §6. `phiVec` on the bit-`pos k`-cleared family reindexes to `phiVec (k+1)`.

    The two induction branches both feed the bit-`k`-cleared family into the
    `k`-level recursion; this lemma rewrites the resulting `phiVec k` (on the
    cleared family, with the branch's `update m k b` and the branch's phase
    coefficients) back to the plain `phiVec (k+1) m` on the original family. -/

/-- Branch-0 reindex: the outcome-0 recursion output is `phiVec (k+1) m`.
    Uses `m k = false` (so `update m k false = m`), disjoint clear/decAddr framing. -/
theorem phiVec_branch0_reindex (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (k : Nat)
    (hposhigh : 2 * w < pos k)
    (hinj : ∀ j, j < k → pos j ≠ pos k)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (m : Nat → Bool) (hmk : m k = false) :
    phiVec (dim := dim) w W pos T s α (fun i => update (g i) (pos k) false) k
        (Function.update m k false)
      = phiVec (dim := dim) w W pos T s α g (k + 1) m := by
  unfold phiVec
  refine Finset.sum_congr rfl fun i _ => ?_
  have hupd : Function.update m k false = m := by
    funext j; by_cases h : j = k
    · subst h; rw [Function.update_self, hmk]
    · rw [Function.update_of_ne h]
  rw [hupd,
      decAddr_update_word w (g i) (pos k) hposhigh false,
      clearWord_update_comm pos k (g i) (pos k) false (fun j hj => Ne.symm (hinj j hj))]
  rfl

/-- Branch-1 reindex: the outcome-1 recursion output (carrying the deferred phase
    `(-1)^(g_i (pos k))` in the coefficients) also equals `phiVec (k+1) m` — the
    KEY phase cancellation `(-1)^(g_i(pos k)) · toggle = identity` when
    `g_i (pos k) = T[addr].bit k` (the lookup constraint). -/
theorem phiVec_branch1_reindex (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (k : Nat) (hkW : k < W)
    (hposhigh : 2 * w < pos k)
    (hinj : ∀ j, j < k → pos j ≠ pos k)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (m : Nat → Bool) (hmk : m k = false)
    (hword : ∀ i ∈ s, g i (pos k) = (T (decAddr w (g i))).testBit k) :
    (∑ i ∈ s, (α i * (if g i (pos k) then (-1 : ℂ) else 1)) •
        ((if combinedPhaseF W T (Function.update m k true)
                (decAddr w (update (g i) (pos k) false)) then (-1 : ℂ) else 1)
          • f_to_vec dim (clearWord pos k (update (g i) (pos k) false))))
      = phiVec (dim := dim) w W pos T s α g (k + 1) m := by
  have hupd : Function.update m k false = m := by
    funext j; by_cases h : j = k
    · subst h; rw [Function.update_self, hmk]
    · rw [Function.update_of_ne h]
  unfold phiVec
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [decAddr_update_word w (g i) (pos k) hposhigh false,
      clearWord_update_comm pos k (g i) (pos k) false (fun j hj => Ne.symm (hinj j hj)),
      combinedPhaseF_update W T m (decAddr w (g i)) k hkW true, hupd, hword i hi,
      smul_smul]
  -- the phase (-1)^(bit k) cancels the toggle in combinedPhaseF(update m k true)
  have hcw : update (clearWord pos k (g i)) (pos k) false = clearWord pos (k + 1) (g i) := rfl
  rw [hcw]
  set b := (T (decAddr w (g i))).testBit k with hb
  set c := combinedPhaseF W T m (decAddr w (g i)) with hc
  cases hbv : b <;> cases hcv : c <;> simp

/-! ## §7. THE MAIN INDUCTION: `sharedRelAux .. k m` is `phiVec k m`'s channel.

    For every partial measurement string `m` whose unpeeled bits are `false`
    (`hmz`), on a GoodState family holding the lookup bits `[0,k)` on the support,
    the shared release of the first `k` word bits sends `ψψᴴ` to
    `phiVec k m · (phiVec k m)ᴴ`.  Induction on `k`; the strong IH is quantified
    over the family/coefficients (`generalizing`), so the two measurement branches
    can each feed their own bit-`k`-cleared family into the `k`-level recursion. -/
theorem sharedRelAux_phiVec (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (hdim : 2 * w < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hposhigh : ∀ j, j < W → 2 * w < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l) :
    ∀ (k : Nat) (hkW : k ≤ W) (m : Nat → Bool) (hmz : ∀ j, j < k → m j = false)
      (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
      (hgood : ∀ i ∈ s, GoodState w (g i))
      (hword : ∀ i ∈ s, ∀ j, j < k → g i (pos j) = (T (decAddr w (g i))).testBit j),
      c_eval (sharedRelAux dim pos w W T k m)
          ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
        = phiVec (dim := dim) w W pos T s α g k m
            * (phiVec (dim := dim) w W pos T s α g k m)ᴴ := by
  intro k
  induction k with
  | zero =>
      intro _ m _ s α g hgood _
      exact sharedRelAux_zero_channel w W pos T hdim s α g hgood m
  | succ k ih =>
      intro hkW m hmz s α g hgood hword
      have hkW' : k < W := Nat.lt_of_succ_le hkW
      have hposk_lt : pos k < dim := hpos k hkW'
      have hposk_high : 2 * w < pos k := hposhigh k hkW'
      have hinjk : ∀ j, j < k → pos j ≠ pos k :=
        fun j hj => hinj j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt hkW')) k hkW' (Nat.ne_of_lt hj)
      have hmk : m k = false := hmz k (Nat.lt_succ_self k)
      -- ═══ unfold one peel step ═══
      show c_eval (Com.useq (Com.embedU (BaseUCom.H (pos k)))
            (Com.meas (pos k)
              (Com.useq (Com.embedU (BaseUCom.X (pos k)))
                (sharedRelAux dim pos w W T k (Function.update m k true)))
              (sharedRelAux dim pos w W T k (Function.update m k false)))) _ = _
      rw [c_eval_useq, c_eval_embedU, c_eval_meas, c_eval_useq, c_eval_embedU]
      rw [conj_outer_product (uc_eval (BaseUCom.H (pos k)))
            (∑ i ∈ s, α i • f_to_vec dim (g i))]
      -- ═══ the two projected branches ═══
      rw [conj_outer_product (proj (pos k) dim true)
            (uc_eval (BaseUCom.H (pos k)) * ∑ i ∈ s, α i • f_to_vec dim (g i)),
          conj_outer_product (proj (pos k) dim false)
            (uc_eval (BaseUCom.H (pos k)) * ∑ i ∈ s, α i • f_to_vec dim (g i)),
          conj_outer_product (uc_eval (BaseUCom.X (pos k)))
            (proj (pos k) dim true
              * (uc_eval (BaseUCom.H (pos k)) * ∑ i ∈ s, α i • f_to_vec dim (g i)))]
      -- ═══ branch-1 vector (deferred phase), branch-0 vector (phase-free) ═══
      rw [xpt_branch1 (pos k) hposk_lt s α g, measAND_branch0 (pos k) hposk_lt s α g]
      -- ═══ pull out the 1/2 from each branch, apply IH via c_eval_smul ═══
      rw [smul_outer_product, smul_outer_product, sqrt2_half_mul_star, c_eval_smul, c_eval_smul]
      -- families fed to the two recursions
      set g' : ι → Nat → Bool := fun i => update (g i) (pos k) false with hg'
      set α1 : ι → ℂ := fun i => α i * (if g i (pos k) then (-1 : ℂ) else 1) with hα1
      -- GoodState + lookup-constraint framing for the cleared family
      have hgood' : ∀ i ∈ s, GoodState w (g' i) := fun i hi =>
        GoodState_update_word w (g i) (pos k) hposk_high false (hgood i hi)
      have hdecw : ∀ i, decAddr w (g' i) = decAddr w (g i) := fun i =>
        decAddr_update_word w (g i) (pos k) hposk_high false
      have hword' : ∀ i ∈ s, ∀ j, j < k →
          g' i (pos j) = (T (decAddr w (g' i))).testBit j := by
        intro i hi j hj
        show update (g i) (pos k) false (pos j) = (T (decAddr w (g' i))).testBit j
        rw [hdecw i, update_neq (g i) (pos k) (pos j) false (hinjk j hj)]
        exact hword i hi j (Nat.lt_succ_of_lt hj)
      have hmz1 : ∀ j, j < k → (Function.update m k true) j = false := fun j hj => by
        rw [Function.update_of_ne (by omega : j ≠ k)]; exact hmz j (Nat.lt_succ_of_lt hj)
      have hmz0 : ∀ j, j < k → (Function.update m k false) j = false := fun j hj => by
        rw [Function.update_of_ne (by omega : j ≠ k)]; exact hmz j (Nat.lt_succ_of_lt hj)
      -- align the branch sums with the (α1, g') / (α, g') families
      have hsumB : (∑ i ∈ s, α i • ((if g i (pos k) then (-1 : ℂ) else 1)
              • f_to_vec dim (update (g i) (pos k) false)))
          = ∑ i ∈ s, α1 i • f_to_vec dim (g' i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hα1, hg', smul_smul]
      have hsumA : (∑ i ∈ s, α i • f_to_vec dim (update (g i) (pos k) false))
          = ∑ i ∈ s, α i • f_to_vec dim (g' i) := rfl
      rw [hsumB, hsumA]
      -- apply IH to branch 1 (coeffs α1, family g') and branch 0 (coeffs α, family g')
      rw [ih (Nat.le_of_lt hkW') (Function.update m k true) hmz1 s α1 g' hgood' hword',
          ih (Nat.le_of_lt hkW') (Function.update m k false) hmz0 s α g' hgood' hword']
      -- reindex both recursion outputs to phiVec (k+1) m
      have hB : phiVec (dim := dim) w W pos T s α1 g' k (Function.update m k true)
          = phiVec (dim := dim) w W pos T s α g (k + 1) m := by
        rw [← phiVec_branch1_reindex w W pos T k hkW' hposk_high hinjk s α g m hmk
              (fun i hi => hword i hi k (Nat.lt_succ_self k))]
        unfold phiVec
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hα1, hg', smul_smul]
      have hA : phiVec (dim := dim) w W pos T s α g' k (Function.update m k false)
          = phiVec (dim := dim) w W pos T s α g (k + 1) m := by
        rw [← phiVec_branch0_reindex w W pos T k hposk_high hinjk s α g m hmk]
      rw [hB, hA, ← add_smul]
      norm_num

/-! ## §8. Collapsing the leaf phase at the top call: the all-false string. -/

/-- The combined phase of the empty (all-`false`) measurement string is `false`
    (the empty parity) — so the top-call leaf fixup is a pure identity phase. -/
theorem combinedPhaseF_allfalse (W : Nat) (T : Nat → Nat) (v : Nat) :
    combinedPhaseF W T (fun _ => false) v = false := by
  induction W with
  | zero => rfl
  | succ W ih => rw [combinedPhaseF_succ, ih]; simp

/-- At the top call (`m = fun _ => false`), `phiVec W` is the plain word-cleared
    family — the leaf phase is trivial. -/
theorem phiVec_allfalse (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) :
    phiVec (dim := dim) w W pos T s α g W (fun _ => false)
      = ∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)) := by
  unfold phiVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [combinedPhaseF_allfalse W T (decAddr w (g i))]
  simp

/-! ## §9. ★ THE MAIN THEOREM ★ — `SharedReleasePerfectClear` discharged. -/

/-- **★ `SharedReleasePerfectClear` — DISCHARGED ★.**  Gidney's SHARED single-lookup
    release (measure all `W` word bits WITHOUT inline fixups, then ONE combined
    `phaseLookup(combinedPhaseF W T m)` at the leaf) is the PERFECT uncompute on
    every loaded family: coefficients intact, the whole word register released as
    `|0…0⟩`, at ONE lookup instead of `W`.  Same conclusion as the per-bit
    `measWordUncompute_qrom`, on the deferral-based shared release.

    Hypotheses: the same GoodState + lookup-constraint family conditions the
    per-bit release needs (`hword` — each word bit `pos j` holds `T[addr].bit j`
    on the support, `decAddr` reading the address wires), the address decoder
    being word-independent (built into `decAddr`), the word positions distinct,
    high (`2*w < pos j`, disjoint from the phase-lookup wires) and in range.

    Proof: the direct phase-threaded density induction `sharedRelAux_phiVec`
    specialised to `k = W`, `m = fun _ => false`; the empty leaf phase collapses
    `phiVec W (fun _ => false)` to the plain word-cleared family. -/
theorem our_sharedReleasePerfectClear (w W : Nat) (pos : Nat → Nat) (T : Nat → Nat)
    (hdim : 2 * w < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hposhigh : ∀ j, j < W → 2 * w < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState w (g i))
    (hword : ∀ i ∈ s, ∀ j, j < W → g i (pos j) = (T (decAddr w (g i))).testBit j) :
    SharedReleasePerfectClear (dim := dim) w W pos T s α g := by
  unfold SharedReleasePerfectClear
  show c_eval (sharedRelAux dim pos w W T W (fun _ => false)) _ = _
  rw [sharedRelAux_phiVec w W pos T hdim hpos hposhigh hinj W (Nat.le_refl W)
        (fun _ => false) (fun _ _ => rfl) s α g hgood hword,
      phiVec_allfalse w W pos T s α g]

end -- noncomputable section

/-! ## Kernel-cleanliness gates. -/

#verify_clean combinedPhaseF_update
#verify_clean sharedRelAux_zero_channel
#verify_clean sharedRelAux_phiVec
#verify_clean phiVec_allfalse
#verify_clean our_sharedReleasePerfectClear

end FormalRV.Shor.SharedReleaseChannel
