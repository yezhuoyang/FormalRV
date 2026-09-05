/-
  FormalRV.Examples.Grover.L2 — ★★★★★ **L2: STATE ⟶ AMPLITUDES.**  The missing middle level of
  `grover_S`.

  L1 (`GroverIterate.lean`, now UNCONDITIONAL via `GroverBandSpan.bandSpan_holds`) says one Grover
  iterate maps `superOf S α F ↦ superOf S α' F`.  L3 (`GroverClosedForm.lean`) gives the closed
  form of the two-real recurrence.  **L2 is the bridge, and it did not exist.**

  ⚠ `GroverClosedForm.lean:350` describes `L2Shim` as "a verbatim copy of
  `L2_recurrence.lean:145-153`".  **THAT FILE DOES NOT EXIST IN THIS REPO** — checked.  So the shim
  was the only copy and "land L2" meant PROVE it, not move it.
-/
/-
  FormalRV.Examples.Grover.L2 (merged section, formerly named `GroverTwoReal`)
  — **`grover_S` LEVEL 2: STATE → AMPLITUDES.**
  ══════════════════════════════════════════════════════════════════════════════════════════

  ## WHAT WAS MISSING

  `GroverClosedForm.lean` (L3) §7 says its `L2Shim` is "a verbatim copy of
  `L2_recurrence.lean:145-153`".  ⚠ **THAT FILE DOES NOT EXIST.**  So the two-real recurrence
  `rawStep` was ASSERTED to be the Grover iterate and never certified — `L3.rawStep_apply` is a
  `ring` restatement of `rawStep`'s own definition, as its docstring admits.

  L1 (`GroverIterate.lean` + `GroverBandSpan.lean`) gives, for an ARBITRARY amplitude vector
  `α : ℕ → ℂ`, that one iterate maps `superOf S α F ↦ superOf S α' F` with

      α₁ x = if mark (maskPerm …) then -(α x) else α x
      α' x = α₁ x − 2·(∑_{y ∈ range (2ⁿ)} α₁ y)/2ⁿ.

  **THIS FILE IS THE MISSING MIDDLE LEVEL.**  It proves:

  1. `l1Update_twoVal` — if `α` is constant on the marked set and constant on the unmarked set,
     then so is `α'`.  ★ The marked set is the SINGLETON `{s}`, so the unmarked set has `2ⁿ − 1`
     elements and `∑ α₁ = −a + (2ⁿ − 1)·b`.  That `2ⁿ − 1` is the whole arithmetic content;
     `sum_twoVal` proves it and `control_sum_count_is_not_two_pow` shows `2ⁿ` there is FALSE.
  2. `l1Update_twoValR` — on real two-valued amplitudes the pair `(marked, unmarked)` evolves by
     **exactly `L3.rawStep`**, up to a GLOBAL sign that `L1.superOf_neg` cancels.
  3. `iterate_of_l1Step` / `from_uniform_of_l1Step` — the `k`-fold composite: after `k` iterates
     from the uniform state the marked amplitude is `(L3.groverAmp n k).1`, by induction on `k`.
  4. `prob_of_l1Step` — its square is the SHIPPED `FormalRV.Examples.Grover.Spec.groverProb n k`, via L3's
     `groverProb_eq_sq_of_ne_zero`.  That is the reference value inside `groverS`.

  ## ⚠ WHAT IS STILL NOT DISCHARGED — READ BEFORE QUOTING

  * `grover_S` is NOT proved.  `grover_S` quantifies over the PROGRAM's own lowering
    (`FormalRV.QParamSpec.Programs.grover` → `toBaseCom`) and reads a Born probability off `c_eval`; this file
    stops at `superOf`.  The circuit→state arrow is L1's, and L1's third residual — "nothing says
    the program's lowering IS these matrices" (`GroverIterate.lean:46`) — is untouched here.
  * The interface consumed is `L1Step` (§4), one matrix `G` whose conjugation is L1's update.
    It is inhabited TWICE and both inhabitants are real:
      - `l1Step_groverG` — from L1's abstract `hD`/`hDmid`.  ⚠ `hDmid` is the FULL `MidSpec`, which
        `GroverDiffusion.mcz_masked_body_is_not_a_MidSpec` proves NO ancilla gadget can meet, so
        this one is inhabited by language gates only at band width ≤ 2 (`nonvacuous_at_n2`).
      - `mcz_l1Step` — ∀ `n ≥ 2`, from the `mcz` GADGET's own lowering, via
        `GroverBandSpan.grover_iterate_mcz_forall_n_unconditional`.  ★ This is the one that
        matters; it needed the `M`/`U` uniqueness argument (`Option.some.inj`) to lift the `∃`
        outside the `∀ α` so that `k` iterates use the SAME unitary.
  * No `sorry`, no `decide`, no `native_decide`.  Every control is a theorem.  Compiled with a
    deliberately failing `SENTINEL` in the same compilation unit; the sentinel errored.
-/
import FormalRV.Examples.Grover.BandSpan
import FormalRV.Verifier.ProofGate
import FormalRV.Examples.Grover.ClosedForm
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisTransport

set_option autoImplicit false

namespace FormalRV.Examples.Grover.Spec.L2

open FormalRV.Framework
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParam.Ex1 (bandMat bandAssign)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary)
open FormalRV.Examples.Grover.Spec (groverGenv)
open FormalRV.Examples.Grover.Spec.L1
open Matrix

/-! ## §1.  TWO-VALUED AMPLITUDE VECTORS

The ONLY shape L2 claims is preserved: `a` at the single marked label `s`, `b` at every other
label.  ⚠ `s` is a SINGLETON and the unmarked set has `2ⁿ − 1` elements — the recorded failure
mode on this lane is getting that count wrong, and `n = 2` (where `groverAmp 2 1 = (1,0)`) does not
detect it.  `§6` therefore controls at `n = 3`. -/

/-- `twoVal s a b` — the amplitude vector that is `a` at `s` and `b` elsewhere. -/
noncomputable def twoVal (s : Nat) (a b : ℂ) : Nat → ℂ := fun x => if x = s then a else b

/-- The real two-valued amplitude vector carried by a pair, cast into ℂ.  This is the object that
`L3.rawStep` moves. -/
noncomputable def twoValR (s : Nat) (p : ℝ × ℝ) : Nat → ℂ :=
  twoVal s ((p.1 : ℝ) : ℂ) ((p.2 : ℝ) : ℂ)

/-- ★★ **THE COUNT.**  `∑_{y < M} twoVal s a b y = a + (M − 1)·b` whenever `s < M`.  With
`M = 2ⁿ` this is the `2ⁿ − 1` that L1's mean divides by `2ⁿ`. -/
theorem sum_twoVal (s M : Nat) (hs : s < M) (a b : ℂ) :
    ∑ y ∈ Finset.range M, twoVal s a b y = a + ((M : ℂ) - 1) * b := by
  have h : ∀ y ∈ Finset.range M, twoVal s a b y = (if y = s then a - b else 0) + b := by
    intro y _
    by_cases hy : y = s <;> simp [twoVal, hy]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_ite_eq' (Finset.range M) s (fun _ => a - b),
    if_pos (Finset.mem_range.mpr hs)]
  ring

/-! ## §2.  L1's AMPLITUDE UPDATE ON A TWO-VALUED VECTOR -/

/-- ★ **L1's AMPLITUDE UPDATE, VERBATIM.**  This is the amplitude function on the right-hand side
of `GroverBandSpan.grover_iterate_mcz_forall_n_unconditional`, character for character; §3 proves
it is also the right-hand side of `grover_iterate_on_superOf_unconditional` once the mark is known
to be the singleton `{s}`. -/
noncomputable def l1Update (n s : Nat) (α : Nat → ℂ) : Nat → ℂ :=
  fun x => (if x = s then -(α x) else α x)
    - 2 * ((∑ y ∈ Finset.range (2 ^ n), (if y = s then -(α y) else α y)) / ((2 : ℂ) ^ n))

/-- The ORACLE half alone already preserves two-valuedness: it negates the marked value. -/
theorem oracle_twoVal (s : Nat) (a b : ℂ) (y : Nat) :
    (if y = s then -(twoVal s a b y) else twoVal s a b y) = twoVal s (-a) b y := by
  by_cases hy : y = s <;> simp [twoVal, hy]

/-- ★★★★★ **L2's CONTENT, HALF ONE — TWO-VALUEDNESS IS PRESERVED, AND THE NEW PAIR IS EXPLICIT.**

`μ = (−a + (2ⁿ − 1)·b)/2ⁿ` is the mean AFTER the sign flip, over the whole index set: one marked
label at `−a` and `2ⁿ − 1` unmarked labels at `b`.  The output is again two-valued, at
`(2μ + a, 2μ − b)` up to the global sign. -/
theorem l1Update_twoVal (n s : Nat) (hs : s < 2 ^ n) (a b : ℂ) :
    l1Update n s (twoVal s a b)
      = fun x => -(twoVal s (2 * ((-a + ((2:ℂ)^n - 1) * b) / (2:ℂ)^n) + a)
                            (2 * ((-a + ((2:ℂ)^n - 1) * b) / (2:ℂ)^n) - b) x) := by
  have hsum : (∑ y ∈ Finset.range (2 ^ n),
      (if y = s then -(twoVal s a b y) else twoVal s a b y)) = -a + ((2:ℂ)^n - 1) * b := by
    rw [Finset.sum_congr rfl (fun y _ => oracle_twoVal s a b y), sum_twoVal s (2 ^ n) hs (-a) b]
    push_cast
    ring
  funext x
  simp only [l1Update, hsum]
  by_cases hx : x = s
  · simp only [twoVal, if_pos hx]; ring
  · simp only [twoVal, if_neg hx]; ring

/-- ★★★★★★ **L2's CONTENT, HALF TWO — THE PAIR EVOLVES BY EXACTLY `L3.rawStep`.**

This is the certification `L3.rawStep_apply` does NOT supply.  The `-(…)` is a GLOBAL sign and
`L1.superOf_neg` cancels it at the state level (`l1Step` below); it is not a discrepancy. -/
theorem l1Update_twoValR (n s : Nat) (hs : s < 2 ^ n) (p : ℝ × ℝ) :
    l1Update n s (twoValR s p) = fun x => -(twoValR s (L3.rawStep ((2:ℝ) ^ n) p) x) := by
  rw [twoValR, l1Update_twoVal n s hs]
  funext x
  simp only [twoValR, twoVal, L3.rawStep]
  by_cases hx : x = s
  · simp only [if_pos hx]; push_cast; ring
  · simp only [if_neg hx]; push_cast; ring

/-! ## §3.  THE MARK IS THE SINGLETON -/

/-- Amplitudes that agree on the index set give the same `superOf`.  (A `Finset.sum_congr` on
`superOf`'s OWN double sum — no new object.) -/
theorem superOf_congr (dim : Nat) {ι : Type} (S : Finset ι) (α β : ι → ℂ) (F : ι → (Nat → Bool))
    (h : ∀ x ∈ S, α x = β x) : superOf dim S α F = superOf dim S β F := by
  show (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y)) = _
  exact Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => by
    rw [h x hx, h y hy]))

/-- L1's `mark ∘ maskPerm` is the singleton `{s}` — `GroverIterate.masked_marks_exactly_one`
transported through `hmark`. -/
theorem masked_mark_singleton {base n s : Nat} {mark : (Nat → Bool) → Bool}
    (hmark : ∀ g, mark g = true ↔ (∀ i, i < n → g (base + i) = true))
    (hs : s < 2 ^ n) {x : Nat} (hx : x < 2 ^ n) :
    mark (maskPerm base (Nat.testBit s) n (bandAssign base n x)) = true ↔ x = s := by
  rw [hmark]
  exact masked_marks_exactly_one base n s x hs hx

/-- L1's amplitude function IS `l1Update`, on the index set. -/
theorem l1_amp_eq_l1Update {base n s : Nat} {mark : (Nat → Bool) → Bool}
    (hmark : ∀ g, mark g = true ↔ (∀ i, i < n → g (base + i) = true))
    (hs : s < 2 ^ n) (α : Nat → ℂ) {x : Nat} (hx : x < 2 ^ n) :
    (if mark (maskPerm base (Nat.testBit s) n (bandAssign base n x)) then -(α x) else α x)
        - 2 * ((∑ y ∈ Finset.range (2 ^ n),
            (if mark (maskPerm base (Nat.testBit s) n (bandAssign base n y))
              then -(α y) else α y)) / ((2:ℂ) ^ n))
      = l1Update n s α x := by
  have hpt : ∀ y ∈ Finset.range (2 ^ n),
      (if mark (maskPerm base (Nat.testBit s) n (bandAssign base n y)) then -(α y) else α y)
        = (if y = s then -(α y) else α y) := by
    intro y hy
    by_cases hys : y = s
    · rw [if_pos ((masked_mark_singleton hmark hs (Finset.mem_range.mp hy)).mpr hys), if_pos hys]
    · rw [if_neg (fun hc => hys ((masked_mark_singleton hmark hs (Finset.mem_range.mp hy)).mp hc)),
        if_neg hys]
  simp only [l1Update]
  rw [Finset.sum_congr rfl hpt, hpt x (Finset.mem_range.mpr hx)]

/-! ## §4.  THE INTERFACE L2 CONSUMES -/

/-- Conjugation by one matrix.  Notation only — `conjBy_mul` is the `rfl`-level bridge to the
`Dif * (Orc * ρ * Orcᴴ) * Difᴴ` shape L1 states its theorems in. -/
noncomputable def conjBy {dim : Nat} (G : Square dim) : Square dim → Square dim :=
  fun ρ => G * ρ * Gᴴ

theorem conjBy_mul {dim : Nat} (A B ρ : Square dim) :
    conjBy (A * B) ρ = A * (B * ρ * Bᴴ) * Aᴴ := by
  simp only [conjBy, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- ★★ **THE L2 INTERFACE.**  One matrix `G` whose conjugation implements L1's amplitude update on
the band, for EVERY amplitude vector.  ⚠ The `∀ α` is what makes iteration legal: the same `G` at
every step. -/
def L1Step {dim : Nat} (G : Square dim) (base n s : Nat) : Prop :=
  ∀ α : Nat → ℂ,
    conjBy G (superOf dim (Finset.range (2 ^ n)) α (bandAssign base n))
      = superOf dim (Finset.range (2 ^ n)) (l1Update n s α) (bandAssign base n)

/-- ★★★★★ **ONE ITERATE ON A TWO-REAL STATE** — L1's update, restricted to the two-valued shape,
IS `L3.rawStep` on the pair. -/
theorem l1Step_twoValR {dim : Nat} {G : Square dim} {base n s : Nat} (hs : s < 2 ^ n)
    (hG : L1Step G base n s) (p : ℝ × ℝ) :
    conjBy G (superOf dim (Finset.range (2 ^ n)) (twoValR s p) (bandAssign base n))
      = superOf dim (Finset.range (2 ^ n))
          (twoValR s (L3.rawStep ((2:ℝ) ^ n) p)) (bandAssign base n) := by
  rw [hG, l1Update_twoValR n s hs]
  exact superOf_neg dim _ _ _

/-- ★★★★★★ **THE `k`-FOLD COMPOSITE.**  Induction on `k`. -/
theorem iterate_of_l1Step {dim : Nat} {G : Square dim} {base n s : Nat} (hs : s < 2 ^ n)
    (hG : L1Step G base n s) (p : ℝ × ℝ) (k : Nat) :
    (conjBy G)^[k] (superOf dim (Finset.range (2 ^ n)) (twoValR s p) (bandAssign base n))
      = superOf dim (Finset.range (2 ^ n))
          (twoValR s ((L3.rawStep ((2:ℝ) ^ n))^[k] p)) (bandAssign base n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact l1Step_twoValR hs hG _

/-! ## §5.  FROM THE UNIFORM STATE -/

/-- The uniform amplitude vector on the band — L1's input state. -/
noncomputable def uniformAmp (n : Nat) : Nat → ℂ := fun _ => ((1 / Real.sqrt ((2:ℝ) ^ n) : ℝ) : ℂ)

theorem twoValR_start (n s : Nat) :
    twoValR s (1 / Real.sqrt ((2:ℝ) ^ n), 1 / Real.sqrt ((2:ℝ) ^ n)) = uniformAmp n := by
  funext x
  simp only [twoValR, twoVal, uniformAmp]
  by_cases hx : x = s <;> simp [hx]

/-- ★★★★★★★ **L1 ∘ L2 ∘ L3 — `k` ITERATES FROM UNIFORM LAND AT `L3.groverAmp n k`.** -/
theorem from_uniform_of_l1Step {dim : Nat} {G : Square dim} {base n s : Nat} (hs : s < 2 ^ n)
    (hG : L1Step G base n s) (k : Nat) :
    (conjBy G)^[k] (superOf dim (Finset.range (2 ^ n)) (uniformAmp n) (bandAssign base n))
      = superOf dim (Finset.range (2 ^ n))
          (twoValR s (L3.groverAmp n k)) (bandAssign base n) := by
  rw [← twoValR_start n s, iterate_of_l1Step hs hG _ k, L3.groverAmp]

theorem marked_amp_eq (n s k : Nat) :
    twoValR s (L3.groverAmp n k) s = (((L3.groverAmp n k).1 : ℝ) : ℂ) := by
  simp [twoValR, twoVal]

theorem unmarked_amp_eq {s x : Nat} (hx : x ≠ s) (p : ℝ × ℝ) :
    twoValR s p x = ((p.2 : ℝ) : ℂ) := by
  simp [twoValR, twoVal, hx]

/-- ★★★ **THE SQUARE OF THE MARKED AMPLITUDE IS THE SHIPPED `groverProb`** — L3's
`groverProb_eq_sq_of_ne_zero`, now attached to the state L1 actually produces. -/
theorem prob_of_l1Step {dim : Nat} {G : Square dim} {base n s : Nat} (hn : n ≠ 0) (hs : s < 2 ^ n)
    (hG : L1Step G base n s) (k : Nat) :
    (conjBy G)^[k] (superOf dim (Finset.range (2 ^ n)) (uniformAmp n) (bandAssign base n))
        = superOf dim (Finset.range (2 ^ n))
            (twoValR s (L3.groverAmp n k)) (bandAssign base n)
      ∧ ((twoValR s (L3.groverAmp n k) s).re) ^ 2 = groverProb n k := by
  refine ⟨from_uniform_of_l1Step hs hG k, ?_⟩
  rw [marked_amp_eq, Complex.ofReal_re]
  exact (L3.groverProb_eq_sq_of_ne_zero hn k).symm

/-! ## §6.  INHABITANT 1 — L1's ABSTRACT ORACLE/DIFFUSION PAIR -/

noncomputable def groverG {dim : Nat} (base n s : Nat) (D Dmid : Square dim) : Square dim :=
  (bandMat dim base n * Dmid * bandMat dim base n)
    * (maskMat dim base (Nat.testBit s) n * D * maskMat dim base (Nat.testBit s) n)

/-- ★★ `L1Step` from `grover_iterate_on_superOf_unconditional`.  ⚠ `hDmid` here is the FULL
`MidSpec`; `GroverDiffusion.mcz_masked_body_is_not_a_MidSpec` shows no ancilla gadget meets it, so
`nonvacuous_at_n2` is the honest witness for THIS inhabitant.  §7 is the ∀-`n` one. -/
theorem l1Step_groverG
    (dim base n : Nat) (hfit : base + n ≤ dim) (s : Nat) (hs : s < 2 ^ n)
    {D : Square dim} {mark : (Nat → Bool) → Bool} (hD : BasisAct dim D (signFlip mark) id)
    (hmark : ∀ g, mark g = true ↔ (∀ i, i < n → g (base + i) = true))
    (Dmid : Square dim)
    (hDmid : ∀ g : Nat → Bool, Dmid * f_to_vec dim g
      = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g) :
    L1Step (groverG base n s D Dmid) base n s := by
  intro α
  rw [groverG, conjBy_mul]
  refine (FormalRV.Examples.Grover.Spec.L1.BandSpanProof.grover_iterate_on_superOf_unconditional
    dim base n hfit (Nat.testBit s) hD Dmid hDmid α).trans ?_
  exact superOf_congr dim _ _ (l1Update n s α) _
    (fun x hx => l1_amp_eq_l1Update hmark hs α (Finset.mem_range.mp hx))

/-- ★ **NON-VACUITY.**  At band width 2 all three hypotheses are met by REAL language gates
(`CZ`, X-masked — `GroverIterate.midSpec_two` / `BasisAct.langCZ`), so §5's chain is inhabited. -/
theorem nonvacuous_at_n2 (dim base : Nat) (hfit : base + 2 ≤ dim) (s : Nat) (hs : s < 2 ^ 2)
    (k : Nat) :
    ∃ D Dmid : Square dim,
      (conjBy (groverG base 2 s D Dmid))^[k]
          (superOf dim (Finset.range (2 ^ 2)) (uniformAmp 2) (bandAssign base 2))
        = superOf dim (Finset.range (2 ^ 2))
            (twoValR s (L3.groverAmp 2 k)) (bandAssign base 2)
      ∧ ((twoValR s (L3.groverAmp 2 k) s).re) ^ 2 = groverProb 2 k := by
  obtain ⟨Dmid, hDmid⟩ := midSpec_two dim base hfit
  refine ⟨_, Dmid, prob_of_l1Step (by norm_num) hs
    (l1Step_groverG dim base 2 hfit s hs
      (BasisAct.langCZ dim base (base + 1) (by omega) (by omega) (by omega)) ?_ Dmid hDmid) k⟩
  intro g
  constructor
  · intro h i hi
    rw [Bool.and_eq_true] at h
    interval_cases i
    · rw [Nat.add_zero]; exact h.1
    · exact h.2
  · intro h
    rw [Bool.and_eq_true]
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    exact ⟨h0, h 1 (by omega)⟩

/-! ## §7.  INHABITANT 2 — THE `mcz` GADGET'S OWN LOWERING, ∀ `n ≥ 2`

`GroverBandSpan.grover_iterate_mcz_forall_n_unconditional` puts the `∃ M U` OUTSIDE the amplitude
vector `α`, so its `U` may a priori depend on `α` — which would forbid iterating.  It does not:
`toBaseCom … = some M` and `comUnitary M = some U` determine `M` and `U` uniquely by
`Option.some.inj`.  `mcz_l1Step` performs that lift, and only then is `L1Step` available. -/

noncomputable def mczG {dim : Nat} (base n s : Nat) (U : Square dim) : Square dim :=
  (bandMat dim base n
      * (maskMat dim base (fun _ => false) n * U * maskMat dim base (fun _ => false) n)
      * bandMat dim base n)
    * (maskMat dim base (Nat.testBit s) n * U * maskMat dim base (Nat.testBit s) n)

/-- ★★★★★★ **`L1Step` FROM THE `mcz` GADGET, ∀ `n ≥ 2`, with the `∃` LIFTED OUT OF `∀ α`.** -/
theorem mcz_l1Step {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu base : Nat)
    (nE ancE : GExpr) (s : Nat)
    (h2 : 2 ≤ nE.eval env aenv) (hna : nE.eval env aenv ≤ ancE.eval env aenv)
    (hdim : base + ancE.eval env aenv + nE.eval env aenv < dim)
    (hs : s < 2 ^ nE.eval env aenv) :
    ∃ (M : BaseCom dim) (U : BaseUCom dim),
      (elabAt groverGenv aenv (fu + 9) env
          (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL base = some M
      ∧ comUnitary M = some U
      ∧ L1Step (mczG base (nE.eval env aenv) s (uc_eval U)) base (nE.eval env aenv) s := by
  obtain ⟨M, U, hM, hU, _⟩ :=
    FormalRV.Examples.Grover.Spec.L1.BandSpanProof.grover_iterate_mcz_forall_n_unconditional
      aenv env envL fu base nE ancE s h2 hna hdim hs (fun _ => 0)
  refine ⟨M, U, hM, hU, fun α => ?_⟩
  obtain ⟨M', U', hM', hU', heq⟩ :=
    FormalRV.Examples.Grover.Spec.L1.BandSpanProof.grover_iterate_mcz_forall_n_unconditional
      aenv env envL fu base nE ancE s h2 hna hdim hs α
  have hMM : M' = M := Option.some.inj (hM'.symm.trans hM)
  subst hMM
  have hUU : U' = U := Option.some.inj (hU'.symm.trans hU)
  subst hUU
  rw [mczG, conjBy_mul]
  exact heq

/-- ★★★★★★★ **THE HEADLINE ON THE REAL GADGET, ∀ `n ≥ 2`.**  `k` iterates of the `mcz`-built
oracle+diffusion on the uniform band state give the two-real state whose marked amplitude squared
is the shipped `groverProb n k`. -/
theorem mcz_from_uniform {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu base : Nat)
    (nE ancE : GExpr) (s : Nat)
    (h2 : 2 ≤ nE.eval env aenv) (hna : nE.eval env aenv ≤ ancE.eval env aenv)
    (hdim : base + ancE.eval env aenv + nE.eval env aenv < dim)
    (hs : s < 2 ^ nE.eval env aenv) (k : Nat) :
    ∃ (M : BaseCom dim) (U : BaseUCom dim),
      (elabAt groverGenv aenv (fu + 9) env
          (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL base = some M
      ∧ comUnitary M = some U
      ∧ (conjBy (mczG base (nE.eval env aenv) s (uc_eval U)))^[k]
            (superOf dim (Finset.range (2 ^ nE.eval env aenv)) (uniformAmp (nE.eval env aenv))
              (bandAssign base (nE.eval env aenv)))
          = superOf dim (Finset.range (2 ^ nE.eval env aenv))
              (twoValR s (L3.groverAmp (nE.eval env aenv) k))
              (bandAssign base (nE.eval env aenv))
      ∧ ((twoValR s (L3.groverAmp (nE.eval env aenv) k) s).re) ^ 2
          = groverProb (nE.eval env aenv) k := by
  obtain ⟨M, U, hM, hU, hstep⟩ := mcz_l1Step aenv env envL fu base nE ancE s h2 hna hdim hs
  obtain ⟨h1, h2'⟩ := prob_of_l1Step (by omega) hs hstep k
  exact ⟨M, U, hM, hU, h1, h2'⟩

/-! ## §8.  CONTROLS.

⚠ Every control at `n = 2` is at the DEGENERATE point: `groverAmp 2 1 = (1,0)`, unmarked amplitude
ZERO, so a wrong `2ⁿ − 1` survives it.  The `n = 3` controls are the discriminating ones. -/

/-- ★ THE COUNT AT `n = 3`: the flipped two-valued vector sums to `−a + 7b`, not `−a + 8b`. -/
theorem control_sum_count_three (a b : ℂ) :
    (∑ y ∈ Finset.range (2 ^ 3), (if y = 5 then -(twoVal 5 a b y) else twoVal 5 a b y))
      = -a + 7 * b := by
  rw [Finset.sum_congr rfl (fun y _ => oracle_twoVal 5 a b y),
    sum_twoVal 5 (2 ^ 3) (by norm_num) (-a) b]
  norm_num

/-- ★★ **NEGATIVE CONTROL ON THE DENOMINATOR** — the recorded failure mode of this lane.  Using
`2ⁿ` unmarked labels instead of `2ⁿ − 1` makes the sum FALSE. -/
theorem control_sum_count_is_not_two_pow :
    ¬ (∀ a b : ℂ, (∑ y ∈ Finset.range (2 ^ 3),
        (if y = 5 then -(twoVal 5 a b y) else twoVal 5 a b y)) = -a + 8 * b) := by
  intro h
  have h1 := h 0 1
  rw [control_sum_count_three 0 1] at h1
  norm_num at h1

/-- The `L3` pair after one iterate at `n = 3`, in closed rational-times-`√8` form. -/
theorem control_rawStep_three :
    L3.rawStep ((2:ℝ) ^ (3:Nat))
        (1 / Real.sqrt ((2:ℝ) ^ (3:Nat)), 1 / Real.sqrt ((2:ℝ) ^ (3:Nat)))
      = (5 / (2 * Real.sqrt 8), 1 / (2 * Real.sqrt 8)) := by
  have h := L3.groverAmp_three_one
  rw [L3.groverAmp, Function.iterate_one] at h
  exact h

/-- ★★ **THE L2 MAP, INSTANTIATED WHERE IT DISCRIMINATES.**  `n = 3`, `s = 5`: uniform `1/√8` in,
`(5/(2√8), 1/(2√8))` out — BOTH components nonzero.  A `2ⁿ`-vs-`2ⁿ−1` error changes this. -/
theorem control_l1Update_three :
    l1Update 3 5 (twoValR 5 (1 / Real.sqrt ((2:ℝ) ^ (3:Nat)), 1 / Real.sqrt ((2:ℝ) ^ (3:Nat))))
      = fun x => -(twoValR 5 (5 / (2 * Real.sqrt 8), 1 / (2 * Real.sqrt 8)) x) := by
  rw [l1Update_twoValR 3 5 (by norm_num), control_rawStep_three]

/-- ★ The two-valued vector really is TWO-valued at `n = 2, k = 1` … -/
theorem control_twoVal_moves_two :
    twoValR 3 (L3.groverAmp 2 1) 3 ≠ twoValR 3 (L3.groverAmp 2 1) 0 := by
  simp [twoValR, twoVal, L3.groverAmp_two_one]

/-- ★ … and at `n = 3, k = 1`, where NEITHER component is zero. -/
theorem control_twoVal_moves_three :
    twoValR 5 (L3.groverAmp 3 1) 5 ≠ twoValR 5 (L3.groverAmp 3 1) 0 := by
  have h8 : (0:ℝ) < 2 * Real.sqrt 8 := by positivity
  rw [marked_amp_eq, unmarked_amp_eq (by norm_num : (0:Nat) ≠ 5), L3.groverAmp_three_one]
  intro hc
  rw [Complex.ofReal_inj] at hc
  simp only at hc
  rw [div_eq_div_iff (ne_of_gt h8) (ne_of_gt h8)] at hc
  linarith

theorem twoValR_neg (s : Nat) (p : ℝ × ℝ) :
    (fun x => -(twoValR s p x)) = twoValR s (-p.1, -p.2) := by
  funext x
  by_cases hx : x = s <;> simp [twoValR, twoVal, hx]

theorem twoValR_ne_of_snd_ne {s : Nat} {p q : ℝ × ℝ} (h : p.2 ≠ q.2) :
    twoValR s p ≠ twoValR s q := by
  intro hc
  apply h
  have h2 := congrFun hc (s + 1)
  rw [unmarked_amp_eq (by omega : s + 1 ≠ s) p, unmarked_amp_eq (by omega : s + 1 ≠ s) q] at h2
  exact_mod_cast h2

/-- ★ **NEGATIVE CONTROL — THE L2 MAP IS NOT THE IDENTITY.**  At `n = 2`, `s = 0` the update sends
the uniform vector `(1/2, 1/2)` to `(−1, 0)` (up to the global sign), so no `G` meeting `L1Step`
can act trivially, and `iterate_of_l1Step` is not proving `ρ = ρ`. -/
theorem control_l1Update_not_identity :
    l1Update 2 0 (uniformAmp 2) ≠ uniformAmp 2 := by
  have hsq : Real.sqrt ((2:ℝ) ^ (2:Nat)) = 2 := by
    rw [show ((2:ℝ) ^ (2:Nat)) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hstep : L3.rawStep ((2:ℝ) ^ (2:Nat))
      (1 / Real.sqrt ((2:ℝ) ^ (2:Nat)), 1 / Real.sqrt ((2:ℝ) ^ (2:Nat))) = (1, 0) := by
    have h := L3.groverAmp_two_one
    rw [L3.groverAmp, Function.iterate_one] at h
    exact h
  rw [← twoValR_start 2 0, l1Update_twoValR 2 0 (by norm_num), hstep, twoValR_neg]
  refine twoValR_ne_of_snd_ne ?_
  simp only [hsq]
  norm_num

#verify_clean FormalRV.Examples.Grover.Spec.L2.mcz_l1Step
#verify_clean FormalRV.Examples.Grover.Spec.L2.mcz_from_uniform
#verify_clean FormalRV.Examples.Grover.Spec.L2.control_sum_count_three
#verify_clean FormalRV.Examples.Grover.Spec.L2.control_sum_count_is_not_two_pow
#verify_clean FormalRV.Examples.Grover.Spec.L2.control_rawStep_three
#verify_clean FormalRV.Examples.Grover.Spec.L2.control_l1Update_three
#verify_clean FormalRV.Examples.Grover.Spec.L2.control_l1Update_not_identity

end FormalRV.Examples.Grover.Spec.L2

/-! ## §9.  THE GATE -/

#print axioms FormalRV.Examples.Grover.Spec.L2.sum_twoVal
#print axioms FormalRV.Examples.Grover.Spec.L2.l1Update_twoVal
#print axioms FormalRV.Examples.Grover.Spec.L2.l1Update_twoValR
#print axioms FormalRV.Examples.Grover.Spec.L2.iterate_of_l1Step
#print axioms FormalRV.Examples.Grover.Spec.L2.from_uniform_of_l1Step
#print axioms FormalRV.Examples.Grover.Spec.L2.prob_of_l1Step
#print axioms FormalRV.Examples.Grover.Spec.L2.l1Step_groverG
#print axioms FormalRV.Examples.Grover.Spec.L2.nonvacuous_at_n2
#print axioms FormalRV.Examples.Grover.Spec.L2.mcz_l1Step
#print axioms FormalRV.Examples.Grover.Spec.L2.mcz_from_uniform
#print axioms FormalRV.Examples.Grover.Spec.L2.control_l1Update_three
#print axioms FormalRV.Examples.Grover.Spec.L2.control_l1Update_not_identity
