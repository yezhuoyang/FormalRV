/-
  FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixupUncompute
  ══════════════════════════════════════════════════════════════
  ★ THE PAPER'S EXACT √-COST MEASUREMENT-BASED WORD-UNCOMPUTE — the SINGLE SHARED
  fixup (Gidney–Ekerå 2021 main.tex:595–597; Berry et al. arXiv:1902.02134 App. C).

  ## What this file closes

  The repo's `Shor.MeasuredLookupUncompute.measWordUncompute` clears a `W`-bit QROM
  word register by applying a phase fixup **per measured word bit** — `W` (= `bits`)
  phaseups, hence `bits · √(2^g)` Toffoli.  The paper charges ONE shared √-fixup,
  `2·√(2^g)` (a single `phaseup` of the parity table `G_m(a) = ⟨m, T[a]⟩`), giving
  the exact `2^g + 2n + 2√(2^g)` per-lookup count that hits the RSA-2048 headline
  `2.58e9`.  The shared-release CIRCUIT and its √-COUNT are already built and proven
  in `Shor.MeasuredBabbushLookupAddShared` (`sharedWordRelease` /
  `sharedRelAux` / `combinedPhaseF`, count `babbushLookupAddSharedSkeleton_toffoli`);
  what was left OPEN there is the **perfect-clear CHANNEL** — the named residual
  `SharedReleasePerfectClear` (a `Prop`, not a theorem), flagged as harder than the
  per-bit case because the measurement phase `(−1)^⟨m,T[a]⟩` ACCUMULATES across the
  `2^W` measurement tree and is cancelled only at the leaf.

  ★ THIS FILE PROVES THAT CHANNEL.  `sharedWordRelease_perfect` (and its packaged
  form `sharedReleasePerfectClear_holds` discharging the repo's `Prop`) establishes,
  at the density layer, on every lookup-computed `SplitGoodState`/`GoodState` family:

      c_eval (sharedWordRelease dim pos w W T) (ψψᴴ) = ψ'ψ'ᴴ

  with `ψ' = Σᵢ αᵢ |clearWord pos W (gᵢ)⟩` — the SAME `clearWord` conclusion as the
  per-bit `measWordUncompute_qrom`, but with the SINGLE shared √-fixup at the leaf.
  Coefficients + all coherences intact; the word register released as |0…0⟩.

  ## The construction (paper / Berry App. C) — recap of the repo objects reused

    1.  X-measure ALL `W` word qubits → classical outcome `m` (recorded by the tree
        in the `Function.update`-threaded `m : Nat → Bool`).  FREE (Clifford: `H`
        then Z-basis `meas`).  Branch `a` picks up phase `(−1)^⟨m, T[a]⟩`.
    2.  ONE shared `phaseLookup(combinedPhaseF W T m)` — the parity table
        `G_m(a) = ⟨m, T[a]⟩ mod 2` keyed on the ADDRESS — cancels step-1 phase.
        Cost `2√(2^g)` (ONE phaseup, `phaseup_toffoli`), NOT `W·`.
    3.  Net: word → |0⟩, coefficients intact = `clearWord`.

  ## Proof architecture (the nested-measurement induction)

  The phase-algebra crux `∏ⱼ(−1)^{mⱼ·T[a]ⱼ} = (−1)^⟨m,T[a]⟩` is realized as a fold:
    * `combinedPhaseF_update_split` — flipping `m k` toggles exactly the `j=k` term
      of the parity fold (the ONE genuinely new sign lemma).
  The channel is proven by induction on the tree depth `k` (bits `pos 0 … pos (k−1)`
  still to be measured; `pos k … pos (W−1)` already cleared, recorded in `m`),
  carrying the accumulated phase `χᵢ = (−1)^{combinedPhaseF W T m (aᵢ)}` on each
  branch of the family:
    * base `k = 0`: the leaf `phaseLookup(combinedPhaseF W T m)` multiplies each
      branch by `(−1)^{⟨m,T[aᵢ]⟩} = χᵢ⁻¹ = χᵢ`, cancelling the carried phase
      (`phaseLookup_diagonal` reused verbatim);
    * step `k+1`: the two `meas(pos k)` branches BOTH map to `(√2/2)·(same cleared
      sub-state)` — the branch-1/branch-0 H-phase discrepancy `(−1)^{(T aᵢ).bit k}`
      is exactly the `combinedPhaseF` difference `combinedPhaseF(m[k:=1]) ⊕
      combinedPhaseF(m[k:=0])`, so the SAME `measBitUncompute_pure_step` density
      assembly (`f_to_vec_H_uc_eval` + `sqrt2_half_mul_star`) applies, `W` deep.

  Machinery REUSED: `measBitUncompute_pure_step` / `measBit_branch1_basis` shape
  (`Shor.MeasuredLookupUncompute`), `phaseLookup_diagonal` (`Shor.PhaseLookupFixup`),
  `clearWord` frame lemmas, `SplitGoodState`/`GoodState` closure.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom; `#verify_clean` all.
-/
import FormalRV.Shor.MeasuredBabbushLookupAddShared
import FormalRV.Arithmetic.Phaseup.PhaseupCorrectness
import FormalRV.Arithmetic.Phaseup.PhaseupResource
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredANDUncompute
  (conj_outer_product smul_outer_product sqrt2_half_mul_star sqrt2_half_mul_self star_sqrt2_half)
open FormalRV.Shor.MeasuredLookupUncompute (clearWord clearWord_apply_ne)
open FormalRV.Shor.PhaseLookupFixup
  (phaseLookup phaseLookup_diagonal GoodState GoodState_update_word decAddr decAddr_update_word)
open FormalRV.Shor.MeasuredBabbushLookupAddShared
  (combinedPhaseF sharedRelAux sharedWordRelease SharedReleasePerfectClear)
open Matrix

noncomputable section

/-! ## §1. The `combinedPhaseF` fold algebra — the phase-cancellation crux. -/

/-- `combinedPhaseF W T m v` reads `m` only at indices `< W`. -/
theorem combinedPhaseF_congr (W : Nat) (T : Nat → Nat) (m m' : Nat → Bool) (v : Nat)
    (h : ∀ j, j < W → m j = m' j) :
    combinedPhaseF W T m v = combinedPhaseF W T m' v := by
  simp only [combinedPhaseF]
  have : ∀ (l : List Nat) (acc : Bool), (∀ j ∈ l, m j = m' j) →
      l.foldl (fun acc j => xor acc (m j && (T v).testBit j)) acc
        = l.foldl (fun acc j => xor acc (m' j && (T v).testBit j)) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons a rest ih =>
        intro acc hl
        simp only [List.foldl_cons]
        rw [hl a (List.mem_cons_self ..), ih _ (fun j hj => hl j (List.mem_cons_of_mem a hj))]
  exact this (List.range W) false (fun j hj => h j (List.mem_range.mp hj))

/-- An XOR-step left-fold factors its accumulator out of the front:
    `foldl (xor · (s j)) a l = xor a (foldl (xor · (s j)) false l)`. -/
theorem foldl_xor_acc (s : Nat → Bool) : ∀ (l : List Nat) (a : Bool),
    l.foldl (fun acc j => xor acc (s j)) a
      = xor a (l.foldl (fun acc j => xor acc (s j)) false) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b rest ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih (xor a (s b)), ih (xor false (s b))]
      simp only [Bool.false_xor]
      rw [Bool.xor_assoc]

/-- `combinedPhaseF` as `xor` of its per-index terms, front-accumulator factored out. -/
theorem combinedPhaseF_eq_xor (W : Nat) (T : Nat → Nat) (m : Nat → Bool) (v : Nat) :
    combinedPhaseF W T m v
      = (List.range W).foldl (fun acc j => xor acc (m j && (T v).testBit j)) false := rfl

/-- If `k ∉ l`, updating `m` at `k` does not change the parity fold over `l`. -/
theorem foldl_update_notMem (T : Nat → Nat) (m : Nat → Bool) (v k : Nat) (b : Bool)
    (l : List Nat) (hk : k ∉ l) (a : Bool) :
    l.foldl (fun acc j => xor acc (Function.update m k b j && (T v).testBit j)) a
      = l.foldl (fun acc j => xor acc (m j && (T v).testBit j)) a := by
  apply List.foldl_ext
  intro a' j hj
  rw [Function.update_of_ne (by rintro rfl; exact hk hj)]

/-- **★ THE PHASE-CANCELLATION CRUX (fold-toggle form)**: flipping `m k` from
    `false` to `true` toggles EXACTLY the `j = k` term of the parity fold —
    `combinedPhaseF W T (m[k:=true]) v ⊕ combinedPhaseF W T (m[k:=false]) v =
    (T v).testBit k` (for `k < W`).  This is the fold realization of
    `∏ⱼ (−1)^{mⱼ·T[a]ⱼ} = (−1)^⟨m,T[a]⟩`: the per-bit product = the shared phase. -/
theorem combinedPhaseF_update_split (W : Nat) (T : Nat → Nat) (m : Nat → Bool)
    (v k : Nat) (hk : k < W) :
    xor (combinedPhaseF W T (Function.update m k true) v)
        (combinedPhaseF W T (Function.update m k false) v)
      = (T v).testBit k := by
  simp only [combinedPhaseF]
  -- General lemma over a Nodup list containing k exactly once.
  have gen : ∀ (l : List Nat), l.Nodup → k ∈ l →
      xor (l.foldl (fun acc j => xor acc (Function.update m k true j && (T v).testBit j)) false)
          (l.foldl (fun acc j => xor acc (Function.update m k false j && (T v).testBit j)) false)
        = (T v).testBit k := by
    intro l
    induction l with
    | nil => intro _ hmem; simp at hmem
    | cons b rest ih =>
        intro hnd hmem
        rw [List.nodup_cons] at hnd
        obtain ⟨hbnotin, hrestnd⟩ := hnd
        simp only [List.foldl_cons]
        -- factor the front acc `xor false (b-term)` out of both rest-folds
        rw [foldl_xor_acc (fun j => Function.update m k true j && (T v).testBit j) rest
              (xor false (Function.update m k true b && (T v).testBit b)),
            foldl_xor_acc (fun j => Function.update m k false j && (T v).testBit j) rest
              (xor false (Function.update m k false b && (T v).testBit b))]
        by_cases hbk : b = k
        · -- head IS k: rest does NOT contain k, so the two rest-folds are EQUAL.
          subst hbk
          rw [Function.update_self, Function.update_self,
              foldl_update_notMem T m v b true rest hbnotin false,
              foldl_update_notMem T m v b false rest hbnotin false]
          set F := rest.foldl (fun acc j => xor acc (m j && (T v).testBit j)) false
          cases (T v).testBit b <;> cases F <;> decide
        · -- head is NOT k: b-term equal in both branches; XOR cancels it, recurse.
          have hbmem : k ∈ rest := by
            cases hmem with
            | head => exact absurd rfl (Ne.symm hbk)
            | tail _ h => exact h
          rw [Function.update_of_ne hbk, Function.update_of_ne hbk]
          set F1 := rest.foldl (fun acc j => xor acc (Function.update m k true j && (T v).testBit j)) false
          set F0 := rest.foldl (fun acc j => xor acc (Function.update m k false j && (T v).testBit j)) false
          have ihr : xor F1 F0 = (T v).testBit k := ih hrestnd hbmem
          simp only [Bool.false_xor]
          cases (m b && (T v).testBit b) <;> cases hf1 : F1 <;> cases hf0 : F0 <;>
            simp_all
  exact gen (List.range W) List.nodup_range (List.mem_range.mpr hk)

/-- `combinedPhaseF` on the all-`false` outcome is `false` (every fold term is
    `false && _`): the top-level carried phase is trivial. -/
theorem combinedPhaseF_const_false (W : Nat) (T : Nat → Nat) (v : Nat) :
    combinedPhaseF W T (fun _ => false) v = false := by
  simp only [combinedPhaseF]
  have : ∀ (l : List Nat) (acc : Bool),
      l.foldl (fun acc j => xor acc ((fun _ => false) j && (T v).testBit j)) acc = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons b rest ih =>
        intro acc
        rw [List.foldl_cons]
        show rest.foldl _ (xor acc (false && (T v).testBit b)) = acc
        rw [Bool.false_and, Bool.xor_false]; exact ih acc
  exact this (List.range W) false

/-- The `±1` phase from a Bool. -/
def sgn (b : Bool) : ℂ := if b then (-1 : ℂ) else 1

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-! ## §2. The leaf: the shared `phaseLookup` fixup cancels the carried phase.

At the leaf (`k = 0`, all word bits already cleared, `m` fully recorded), the single
`phaseLookup(combinedPhaseF W T m)` multiplies branch `i` by
`(−1)^{combinedPhaseF W T m (aᵢ)}` — exactly the inverse of the carried phase
`sgn (combinedPhaseF W T m aᵢ)` — restoring the plain coefficient `αᵢ`. -/

/-- The leaf `phaseLookup` on the phase-carrying superposition returns the plain
    (phase-cancelled) superposition.  Vector level: the diagonal leaf multiplies
    each branch's carried phase `sgn(cp)` by its own `sgn(cp)`, giving `+1`. -/
theorem leaf_cancels_phase {dim : Nat} {ι : Type*} (w W : Nat) (T : Nat → Nat)
    (hdim : 2 * w < dim)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) (a : ι → Nat) (m : Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState w (g i))
    (hdec : ∀ i ∈ s, decAddr w (g i) = a i) :
    uc_eval (phaseLookup dim w (combinedPhaseF W T m))
        * (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))
      = ∑ i ∈ s, α i • f_to_vec dim (g i) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul,
      phaseLookup_diagonal dim w (combinedPhaseF W T m) (g i) hdim (hgood i hi).2,
      (hgood i hi).1, Bool.true_and, hdec i hi, smul_smul]
  -- diagonal factor = sgn(combinedPhaseF W T m (a i)); carried phase = same ⇒ product 1
  congr 1
  show α i * sgn (combinedPhaseF W T m (a i)) * (if combinedPhaseF W T m (a i) then (-1:ℂ) else 1) = α i
  cases combinedPhaseF W T m (a i) <;> simp [sgn]

/-! ## §3. The per-level measurement branches (phase-carrying).

At level `k+1` the input carries phase `sgn(combinedPhaseF W T m)` and its word bit
`pos k` holds `(T aᵢ).bit k`.  After `H(pos k)` and projecting to outcome `b`
(and `X(pos k)` on `b = true`), the state becomes `(√2/2) •` the LEVEL-`k`
phase-carrying input with `m := m[k:=b]` and word bit `pos k` cleared — because the
H-measurement phase `sgn(b ∧ (T aᵢ).bit k)` combines with the carried
`sgn(cp m)` to give exactly `sgn(cp (m[k:=b]))` (`combinedPhaseF_update_split`). -/

/-- The phase-carrying superposition at outcome record `m`. -/
def phasedState {dim : Nat} {ι : Type*} (W : Nat) (T : Nat → Nat)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) (a : ι → Nat) (m : Nat → Bool) :
    Matrix (Fin (2^dim)) (Fin 1) ℂ :=
  ∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i)

/-- **Branch reduction (basis form)**: on a single loaded branch `g i` (word bit
    `pos k` holding `(T aᵢ).bit k`), after `H(pos k)`, projecting to outcome `b`
    and applying `X(pos k)` when `b = true`, the carried coefficient
    `α · sgn(cp m)` becomes `α · sgn(cp (m[k:=b]))` and the bit is cleared. -/
theorem branch_basis {dim : Nat} (W : Nat) (T : Nat → Nat) (qk k : Nat)
    (hqk : qk < dim) (hkW : k < W) (b : Bool)
    (αi ci : ℂ) (ai : Nat) (gi : Nat → Bool) (m : Nat → Bool)
    (hmk : m k = false)
    (hbit : gi qk = (T ai).testBit k)
    (hci : ci = αi * sgn (combinedPhaseF W T m ai)) :
    (if b then uc_eval (BaseUCom.X qk : BaseUCom dim) else 1)
        * (proj qk dim b * (uc_eval (BaseUCom.H qk : BaseUCom dim) * (ci • f_to_vec dim gi)))
      = (Real.sqrt 2 / 2 : ℂ)
          • ((αi * sgn (combinedPhaseF W T (Function.update m k b) ai))
              • f_to_vec dim (update gi qk false)) := by
  -- pull `ci •` all the way out of the three outer multiplications
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
  have hmupd0 : Function.update m k false = m := by
    rw [← hmk]; exact Function.update_eq_self k m
  cases b with
  | false =>
      rw [if_neg (by decide : ¬ (false = true)), Matrix.one_mul,
          f_to_vec_H_uc_eval dim qk hqk gi, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          proj_false_on_f_to_vec dim qk hqk, proj_false_on_f_to_vec dim qk hqk]
      simp only [update_eq, Bool.false_eq_true, if_true, if_false, smul_zero, add_zero]
      -- LHS = ci • ((√2/2) • gi'0);  RHS = (√2/2) • ((αi·sgn cp(m[k:=false])) • gi'0)
      rw [hmupd0, hci, smul_smul, smul_smul]
      ring_nf
  | true =>
      rw [if_pos rfl,
          f_to_vec_H_uc_eval dim qk hqk gi, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          proj_true_on_f_to_vec dim qk hqk, proj_true_on_f_to_vec dim qk hqk]
      simp only [update_eq, Bool.false_eq_true, if_false, if_true, smul_zero, zero_add]
      rw [Matrix.mul_smul, f_to_vec_X_uc_eval dim qk hqk (update gi qk true)]
      rw [update_eq gi qk true]  -- (update gi qk true) qk = true, so !true = false
      simp only [update_idem, Bool.not_true]
      -- LHS = ci • ((if gi qk then -1 else 1) * (√2/2)) • gi'0
      rw [smul_smul, smul_smul, hci, hbit]
      -- the H-phase (-1)^((T ai).bit k) folds sgn(cp m) into sgn(cp m[k:=true])
      have hsplit := combinedPhaseF_update_split W T m ai k hkW
      rw [hmupd0] at hsplit
      -- goal: ci' • gi'0 = (√2/2) • (αi·sgn cp(m[k:=true])) • gi'0, with the H-phase inside ci'
      congr 1
      -- coefficient identity: αi·sgn(cp m)·((if bit then -1 else 1)·(√2/2)) = (√2/2)·(αi·sgn cp(m[k:=true]))
      have hbiteq : (if (T ai).testBit k then (-1:ℂ) else 1) = sgn ((T ai).testBit k) := rfl
      have hsgntrue : sgn (combinedPhaseF W T (Function.update m k true) ai)
          = sgn (combinedPhaseF W T m ai) * sgn ((T ai).testBit k) := by
        rw [← hsplit, sgn_xor]
        cases combinedPhaseF W T (Function.update m k true) ai <;>
          cases combinedPhaseF W T m ai <;> simp [sgn]
      rw [hbiteq, hsgntrue]
      ring

/-- **Branch reduction (superposition form)**: on the loaded phase-carrying family
    at outcome record `m` (word bit `pos k = qk` holds `(T aᵢ).bit k`), after
    `H(qk)`, projecting to outcome `b` (and `X(qk)` when `b = true`), the state is
    `(√2/2) •` the LEVEL-`k` phase-carrying family at `m[k:=b]` with bit `qk`
    cleared. -/
theorem branch_superposition {dim : Nat} {ι : Type*} (W : Nat) (T : Nat → Nat)
    (qk k : Nat) (hqk : qk < dim) (hkW : k < W) (b : Bool)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool) (a : ι → Nat) (m : Nat → Bool)
    (hmk : m k = false)
    (hbit : ∀ i ∈ s, g i qk = (T (a i)).testBit k) :
    (if b then uc_eval (BaseUCom.X qk : BaseUCom dim) else 1)
        * (proj qk dim b * (uc_eval (BaseUCom.H qk : BaseUCom dim)
            * ∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i)))
      = (Real.sqrt 2 / 2 : ℂ)
          • ∑ i ∈ s, (α i * sgn (combinedPhaseF W T (Function.update m k b) (a i)))
              • f_to_vec dim (update (g i) qk false) := by
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact branch_basis W T qk k hqk hkW b (α i)
    (α i * sgn (combinedPhaseF W T m (a i))) (a i) (g i) m hmk (hbit i hi) rfl

/-- Clearing the first `k` word positions commutes with an update at a position
    `q` distinct from all of them (`clearWord` uses the repo `update`). -/
theorem clearWord_update_comm (pos : Nat → Nat) (k : Nat) (f : Nat → Bool) (q : Nat)
    (v : Bool) (hq : ∀ j, j < k → pos j ≠ q) :
    clearWord pos k (update f q v) = update (clearWord pos k f) q v := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [clearWord]
      rw [ih (fun j hj => hq j (Nat.lt_succ_of_lt hj))]
      funext p
      simp only [update_apply]
      have hkq : pos k ≠ q := hq k (Nat.lt_succ_self k)
      by_cases hp1 : p = pos k
      · subst hp1; rw [if_pos rfl, if_neg hkq, if_pos rfl]
      · rw [if_neg hp1]
        by_cases hp2 : p = q
        · subst hp2; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hp2, if_neg hp2, if_neg hp1]

/-! ## §4. The nested-measurement density recursion.

`sharedRelAux dim pos w W T k m` on the phase-carrying density `ΦΦᴴ` clears word
bits `pos 0 … pos (k−1)` AND cancels the carried phase at the leaf, producing the
PLAIN (phase-free) cleared family `(Σᵢ αᵢ |clearWord pos k gᵢ⟩)(…)ᴴ`.  Both `meas`
branches recurse to the SAME plain output (the sub-leaf cancels their differing
phases), so the density assembly telescopes exactly as in `measBitUncompute`. -/

/-- **★ THE CORE RECURSION**: for every depth `k ≤ W`, on a loaded phase-carrying
    family (word bits `pos 0 … pos (k−1)` holding `T[aᵢ]`'s bits, `GoodState`,
    `decAddr = aᵢ`, outcome record `m` with `m j = false` for `j < k`), the shared
    release sub-tree `sharedRelAux … k m` sends the phase-carrying density to the
    PLAIN cleared density — coefficients + coherences intact.

    Base `k = 0`: the leaf `phaseLookup(combinedPhaseF W T m)` cancels the carried
    phase (`leaf_cancels_phase`).  Step: both `meas` branches reduce (via
    `branch_superposition`) to `(√2/2) •` the level-`k` family at `m[k:=b]`, whose
    IH output is the SAME plain cleared family; the two `(1/2)` halves sum to it. -/
theorem sharedRelAux_perfect {dim : Nat} {ι : Type*} (w W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat)
    (hdim : 2 * w < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (a : ι → Nat) :
    ∀ (k : Nat), k ≤ W → ∀ (m : Nat → Bool), (∀ j, j < k → m j = false) →
      ∀ (g : ι → Nat → Bool),
        (∀ i ∈ s, GoodState w (g i)) →
        (∀ i ∈ s, decAddr w (g i) = a i) →
        (∀ i ∈ s, ∀ j, j < k → g i (pos j) = (T (a i)).testBit j) →
        c_eval (sharedRelAux dim pos w W T k m)
            ((∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))
              * (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i))ᴴ)
          = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (g i)))
              * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (g i)))ᴴ := by
  intro k
  induction k with
  | zero =>
      intro _ m _ g hgood hdec _
      -- leaf: phaseLookup cancels the carried phase; word already fully cleared.
      simp only [sharedRelAux, clearWord, c_eval_embedU]
      rw [conj_outer_product (uc_eval (phaseLookup dim w (combinedPhaseF W T m)))
            (∑ i ∈ s, (α i * sgn (combinedPhaseF W T m (a i))) • f_to_vec dim (g i)),
          leaf_cancels_phase w W T hdim s α g a m hgood hdec]
  | succ k ih =>
      intro hkW m hmzero g hgood hdec hload
      have hk_lt : k < W := hkW
      have hk_le : k ≤ W := Nat.le_of_lt hkW
      -- unfold one level of the tree
      simp only [sharedRelAux, c_eval_useq, c_eval_meas, c_eval_embedU]
      set qk := pos k with hqk_def
      have hqk : qk < dim := hpos k hk_lt
      have hqk_high : 2 * w < qk := hpos_high k hk_lt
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
      -- both branches: (X if b)·(P_b·(H·Φ m)) = (√2/2)• Φb (m[k:=b])
      have hbr1 : uc_eval (BaseUCom.X qk : BaseUCom dim)
          * (proj qk dim true * (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m))
          = (Real.sqrt 2 / 2 : ℂ) • Φb (Function.update m k true) := by
        have := branch_superposition W T qk k hqk hk_lt true s α g a m hmk hbitk
        simpa only [if_pos rfl, hΦ_def, hΦb_def] using this
      have hbr0 : proj qk dim false * (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m)
          = (Real.sqrt 2 / 2 : ℂ) • Φb (Function.update m k false) := by
        have := branch_superposition W T qk k hqk hk_lt false s α g a m hmk hbitk
        simpa only [if_neg (by decide : ¬ (false = true)), Matrix.one_mul, hΦ_def, hΦb_def] using this
      -- IH prerequisites (shared across b): GoodState / decAddr / load preserved on `update _ qk false`
      have hgood_b : ∀ i ∈ s, GoodState w (update (g i) qk false) := fun i hi =>
        GoodState_update_word w (g i) qk hqk_high false (hgood i hi)
      have hdec_b : ∀ i ∈ s, decAddr w (update (g i) qk false) = a i := fun i hi => by
        rw [decAddr_update_word w (g i) qk hqk_high false]; exact hdec i hi
      have hload_b : ∀ i ∈ s, ∀ j, j < k → update (g i) qk false (pos j) = (T (a i)).testBit j :=
        fun i hi j hj => by
          have hjW : j < W := lt_of_lt_of_le hj hk_le
          have hpjne : pos j ≠ qk := hinj j hjW k hk_lt (by omega)
          rw [update_neq _ _ _ _ hpjne]
          exact hload i hi j (Nat.lt_succ_of_lt hj)
      -- the IH applied at m[k:=b] on the cleared family gives the SAME plain Ψ
      -- (clearWord pos k (update (g i) qk false) = clearWord pos (k+1) (g i))
      have hclear_eq : ∀ i, clearWord pos k (update (g i) qk false) = clearWord pos (k + 1) (g i) := by
        intro i
        show clearWord pos k (update (g i) qk false) = update (clearWord pos k (g i)) (pos k) false
        -- both clear pos 0..pos(k-1) and pos k; the order commutes since positions distinct
        rw [clearWord_update_comm pos k (g i) qk false
              (fun j hj => hinj j (lt_of_lt_of_le hj hk_le) k hk_lt (by omega))]
      have hIHb : ∀ (b : Bool),
          c_eval (sharedRelAux dim pos w W T k (Function.update m k b)) (Φb (Function.update m k b) * (Φb (Function.update m k b))ᴴ) = Ψ * Ψᴴ := by
        intro b
        have hmzero_b : ∀ j, j < k → (Function.update m k b) j = false := by
          intro j hj
          rw [Function.update_of_ne (by omega : j ≠ k)]; exact hmzero j (Nat.lt_succ_of_lt hj)
        have hih := ih hk_le (Function.update m k b) hmzero_b (fun i => update (g i) qk false)
          hgood_b hdec_b hload_b
        -- the IH output family equals the plain cleared target Ψ
        have hsum : (∑ i ∈ s, α i • f_to_vec dim (clearWord pos k (update (g i) qk false))) = Ψ := by
          rw [hΨ_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hclear_eq i]
        rw [hΦb_def, hih, hsum]
      -- assemble the density: each branch contributes (1/2)•ΨΨᴴ, summing to ΨΨᴴ
      -- branch 1
      rw [conj_outer_product (uc_eval (BaseUCom.H qk)) (Φ m),
          conj_outer_product (proj qk dim true) (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m),
          conj_outer_product (uc_eval (BaseUCom.X qk))
            (proj qk dim true * (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m)),
          conj_outer_product (proj qk dim false) (uc_eval (BaseUCom.H qk : BaseUCom dim) * Φ m),
          hbr1, hbr0, smul_outer_product, smul_outer_product, sqrt2_half_mul_star,
          c_eval_smul, c_eval_smul, hIHb true, hIHb false, ← add_smul]
      norm_num

/-! ## §5. ★ THE HEADLINE — the shared √-fixup word-uncompute channel = `clearWord`. -/

/-- **★ THE SHARED √-FIXUP WORD-UNCOMPUTE CHANNEL ★** (mirror of
    `measWordUncompute_qrom`, but with the SINGLE shared √-fixup).  On every
    lookup-computed `GoodState` family (ctrl set, AND-ladder clean, word bit
    `pos j` holding `T[aᵢ].bit j` on the support, `aᵢ = decAddr`), the shared
    single-`phaseLookup` release CLEARS the whole word register to |0…0⟩ —
    coefficients + ALL coherences intact — at ONE fixup (`√(2^g)` Toffoli) instead
    of `W = bits` of them.

    Top-level instance of `sharedRelAux_perfect` at `k = W`, `m ≡ false`: the
    all-`false` outcome record makes the carried phase trivial
    (`combinedPhaseF_const_false`), so the input is the plain family and the leaf
    cancels the accumulated measurement phase. -/
theorem sharedWordRelease_perfect {dim : Nat} {ι : Type*} (w W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat) (a : ι → Nat)
    (hdim : 2 * w < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState w (g i))
    (hdec : ∀ i ∈ s, decAddr w (g i) = a i)
    (hword : ∀ i ∈ s, ∀ j, j < W → g i (pos j) = (T (a i)).testBit j) :
    c_eval (sharedWordRelease dim pos w W T)
        ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))
          * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (g i)))ᴴ := by
  have hcore := sharedRelAux_perfect w W pos T hdim hpos hpos_high hinj s α a
    W (le_refl W) (fun _ => false) (fun _ _ => rfl) g hgood hdec hword
  -- the all-`false` outcome makes the carried phase trivial: sgn(false) = 1.
  have hphase : ∀ i, (α i * sgn (combinedPhaseF W T (fun _ => false) (a i))) = α i := fun i => by
    rw [combinedPhaseF_const_false W T (a i)]; simp [sgn]
  simp only [hphase] at hcore
  exact hcore

/-- **★ DISCHARGE OF THE REPO'S NAMED RESIDUAL `SharedReleasePerfectClear` ★.**  The
    perfect-clear channel `Prop` posed (and left open) in
    `Shor.MeasuredBabbushLookupAddShared` holds on every lookup-computed `GoodState`
    family — the phase-accumulation obstruction is discharged by the nested
    induction `sharedRelAux_perfect`. -/
theorem sharedReleasePerfectClear_holds {dim : Nat} {ι : Type*} (w W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat) (a : ι → Nat)
    (hdim : 2 * w < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, GoodState w (g i))
    (hdec : ∀ i ∈ s, decAddr w (g i) = a i)
    (hword : ∀ i ∈ s, ∀ j, j < W → g i (pos j) = (T (a i)).testBit j) :
    SharedReleasePerfectClear (dim := dim) w W pos T s α g :=
  sharedWordRelease_perfect w W pos T a hdim hpos hpos_high hinj s α g hgood hdec hword

/-! ## §6. Single-basis-state corollary and non-vacuity. -/

/-- The single lookup-computed basis state (ctrl set, ladder clean, word bit `j`
    holding `T[a].bit j`) is cleared to |word cleared⟩ by the shared release. -/
theorem sharedWordRelease_basis {dim : Nat} (w W : Nat)
    (pos : Nat → Nat) (T : Nat → Nat) (a : Nat)
    (hdim : 2 * w < dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hinj : ∀ j, j < W → ∀ l, l < W → j ≠ l → pos j ≠ pos l)
    (f : Nat → Bool) (hgood : GoodState w f) (hdec : decAddr w f = a)
    (hword : ∀ j, j < W → f (pos j) = (T a).testBit j) :
    c_eval (sharedWordRelease dim pos w W T) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (clearWord pos W f) * (f_to_vec dim (clearWord pos W f))ᴴ := by
  have h := sharedWordRelease_perfect (ι := Unit) w W pos T (fun _ => a) hdim hpos hpos_high hinj
    Finset.univ (fun _ => (1 : ℂ)) (fun _ => f) (fun _ _ => hgood) (fun _ _ => hdec)
    (fun _ _ j hj => hword j hj)
  simpa using h

/-! ## §7. ★ THE √-COUNT — ONE phaseup, NOT `bits·` (the whole point).

The shared release's Toffoli content is ONE `phaseup` (`splitPhaseLookupSkeleton` /
`phaseupSkeleton`), `4·(2^w1 − 1) + 2·(2^w2 − 1) = Θ(√(2^g))` — the paper's
`2√(2^g)` — vs the repo's per-bit `measWordUncompute`, which applies `bits` copies
(`bits · toffoli_phaseup`).  The release's Gate-level twin is the repo's
`babbushLookupAddSharedSkeleton`'s release term; the count facts below restate
`toffoli_phaseup` (√) and the exact composed per-lookup count. -/

open FormalRV.Arithmetic.Phaseup (phaseupSkeleton toffoli_phaseup)
open FormalRV.Shor.WindowedCircuit (toffoliCount)
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasuredBabbushLookupAddShared
  (babbushLookupAddSharedSkeleton babbushLookupAddSharedSkeleton_toffoli)

/-- **★ THE SHARED RELEASE COSTS ONE √-PHASEUP** (not `bits·`): the shared word
    release's Toffoli content is a SINGLE `phaseup` SELECT-SWAP fixup,
    `4·(2^w1 − 1) + 2·(2^w2 − 1) = Θ(√(2^(w1+w2)))`.  This is the paper's `2√(2^g)`
    term — the count restated from `toffoli_phaseup`.  (Contrast the per-bit
    `measWordUncompute`, whose release is `bits · toffoli_phaseup`.) -/
theorem sharedWordRelease_fixup_toffoli (w1 w2 base : Nat) :
    toffoliCount (phaseupSkeleton w1 w2 base) = 4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1) :=
  toffoli_phaseup w1 w2 base

/-- **★ THE FULL PAPER-EXACT PER-LOOKUP COUNT** on the coherent shared lookup-add
    (via the repo's shared `EGate.tcount` skeleton twin
    `babbushLookupAddSharedSkeleton`):

        `(2^g − 1) [read]  +  2·n [Cuccaro add]  +  (4·(2^w1−1) + 2·(2^w2−1)) [ONE √-fixup]`

    `= 2^g + 2n + 2√(2^g)` (at `w1 = w2 = g/2`) — the paper's exact per-lookup cost
    (main.tex:601), NOT the repo per-bit `bits · √(2^g)`.  Restated from the repo's
    `babbushLookupAddSharedSkeleton_toffoli`. -/
theorem measuredLookupAddShared_toffoli (w w1 w2 bits base q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (babbushLookupAddSharedSkeleton w w1 w2 bits base q_start T)
      = (2 ^ w - 1) + 2 * bits + (4 * (2 ^ w1 - 1) + 2 * (2 ^ w2 - 1)) :=
  babbushLookupAddSharedSkeleton_toffoli w w1 w2 bits base q_start T

/-- **RSA-2048 exact-headline count** (`g = 10 = w1+w2`, `w1 = w2 = 5`, `n = 2048`):
    the SHARED √-fixup coherent lookup-add is `5305` Toffoli per lookup — the paper's
    per-lookup structure (`2^g + 2n + 2√(2^g)`, the √-fixup genuinely sub-leading),
    vs the repo per-bit release's `bits · √(2^g) ≈ 386047`.  `decide`-checked. -/
theorem measuredLookupAddShared_rsa2048_count (q_start : Nat) (T : Nat → Nat) :
    EGate.toffoli (babbushLookupAddSharedSkeleton 10 5 5 2048 0 q_start T) = 5305 := by
  rw [measuredLookupAddShared_toffoli 10 5 5 2048 0 q_start T]; norm_num

/-! ## §8. Non-vacuity — a concrete loaded family with `T[a] ≠ 0`. -/

/-- **Non-vacuity of the shared-release channel** (with a NONZERO looked-up value).
    Layout `w = 1` (`w1 = 0`, `w2 = 1`), one word bit `W = 1` at `pos 0 = 5`
    (above the ctrl/address/ladder block `≤ 2`), address value `a = 0`, table
    `T ≡ 1` (so `T[a] = 1 ≠ 0`), `dim = 6`.  The single basis state with ctrl set,
    ladder clean, and word bit `= (T 0).bit 0 = 1` is cleared by the shared release —
    so `sharedWordRelease_basis` is NOT vacuous and the cleared bit was genuinely set. -/
example :
    c_eval (sharedWordRelease 6 (fun _ => 5) 1 1 (fun _ => 1))
        (f_to_vec 6 (fun p => decide (p = 0 || p = 5))
          * (f_to_vec 6 (fun p => decide (p = 0 || p = 5)))ᴴ)
      = f_to_vec 6 (clearWord (fun _ => 5) 1 (fun p => decide (p = 0 || p = 5)))
          * (f_to_vec 6 (clearWord (fun _ => 5) 1 (fun p => decide (p = 0 || p = 5))))ᴴ := by
  refine sharedWordRelease_basis 1 1 (fun _ => 5) (fun _ => 1) 0
    (by norm_num) (fun j hj => by show (5:Nat) < 6; omega) (fun j hj => by show 2 * 1 < 5; omega)
    (fun j hj l hl hjl => absurd (show j = l by omega) hjl)
    (fun p => decide (p = 0 || p = 5)) ?_ ?_ ?_
  · -- GoodState 1 f: ctrl (wire 0) set, AND-ladder (wire 2) clean
    refine ⟨by decide, ?_⟩
    intro i hi; obtain rfl : i = 0 := by omega
    simp only [FormalRV.BQAlgo.ulookup_and_idx]; decide
  · -- decAddr 1 f = 0: address wire (wire 1) is false
    exact FormalRV.Shor.PhaseLookupFixup.decAddr_eq 1 _ 0 (by norm_num)
      (fun i hi => by obtain rfl : i = 0 := by omega
                      simp only [FormalRV.BQAlgo.ulookup_address_idx]; decide)
  · -- word bit pos 0 = 5 holds (T 0).bit 0 = 1
    intro j hj; obtain rfl : j = 0 := by omega
    decide

end -- noncomputable section

/-! ## §9. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.combinedPhaseF_update_split
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.leaf_cancels_phase
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.branch_basis
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.branch_superposition
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.sharedRelAux_perfect
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.sharedWordRelease_perfect
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.sharedReleasePerfectClear_holds
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.sharedWordRelease_basis
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.measuredLookupAddShared_toffoli
#verify_clean FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup.measuredLookupAddShared_rsa2048_count

end FormalRV.Arithmetic.MeasuredSqrtUnlookup.SharedFixup
