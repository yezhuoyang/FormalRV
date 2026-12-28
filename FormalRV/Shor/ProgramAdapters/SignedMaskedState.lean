import FormalRV.Shor.ProgramAdapters.SignedRelease

/-!
# The masked pre-measurement state

The setting is Gidney 2025 (arXiv:2505.15917). A phase-clean signed action that adds `V e` into a
masked output register produces the paper's `|ψ̃₁⟩` (`main.tex:478-484`), and grouping that state by
the measured output value gives the paper's `|ψ₂⟩` (`main.tex:515-521`), with equal amplitudes and
equal phases on the set

    R(v) = { e | 0 ≤ (v − V e) mod M < W }

which is the paper's `int(0 ≤ (V − f(e)) mod N < ⌈NS⌉)`.

The paper says of its simulator that it "isn't sufficient to verify interference effects, or to
verify that information wasn't incorrectly revealed (e.g. it can't verify that masking was done
correctly)" (`main.tex:1295`). The two corresponding facts here are:

* no interference: the map `s ↦ (s + V e) mod M` is injective on `[0, W)` when `W ≤ M`
  (`output_fibre_inj`), so no two mask values reach the same output and no amplitudes add;
* masking: the surviving set is `R(v)`, and every survivor carries the same coefficient (§3).

`preparesMaskedState_of_phaseClean` takes as hypotheses the circuit's signed action
(`SignedBasisAction`), its value map (`hval`) and phase-cleanliness on the support (`hclean`). These
are obligations about a program and are not discharged here. `W ≤ M` is the paper's condition that
the mask fits.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. The fibre is a singleton — no two mask values collide

This is the anti-interference fact.  If two distinct mask values `s ≠ s'` produced the same output
`(s + V e) mod M`, their amplitudes would add and the state would not be uniform. -/

/-- **No interference.**  On `[0, W)` with `W ≤ M`, offsetting by `a` and reducing mod `M` is
injective.  This is what makes the masked output register carry each branch exactly once. -/
theorem output_fibre_inj (W M a : Nat) (hWM : W ≤ M) {s s' : Nat}
    (hs : s < W) (hs' : s' < W) (h : (s + a) % M = (s' + a) % M) : s = s' := by
  have hsM : s < M := lt_of_lt_of_le hs hWM
  have hs'M : s' < M := lt_of_lt_of_le hs' hWM
  have hmod : s % M = s' % M := by
    have := (Nat.ModEq.add_right_cancel' a (h : (s + a) ≡ (s' + a) [MOD M]))
    exact this
  rwa [Nat.mod_eq_of_lt hsM, Nat.mod_eq_of_lt hs'M] at hmod

/-- The paper's window membership, `main.tex:519`, in the form the fibre gives it. -/
def InWindow (W M : Nat) (a v : Nat) : Prop := ∃ s, s < W ∧ (s + a) % M = v

instance (W M a v : Nat) : Decidable (InWindow W M a v) := by
  unfold InWindow
  exact decidable_of_iff (∃ s ∈ Finset.range W, (s + a) % M = v) (by simp)

/-! ## §2. The pre-measurement state — `|ψ̃₁⟩`

`enc e s` is the machine's basis state with exponent `e` and output register `s`. It is a parameter,
so the theorems hold for every layout. -/

/-- The initial state: uniform over exponents and over the mask.  `main.tex:466-473`. -/
noncomputable def maskedInit (dim : Nat) (enc : Nat → Nat → (Nat → Bool))
    (E W : Nat) (c : ℂ) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ p ∈ Finset.range E ×ˢ Finset.range W, c • f_to_vec dim (enc p.1 p.2)

/-- The target: the masked pre-measurement state `|ψ̃₁⟩`.  `main.tex:478-484`. -/
noncomputable def maskedFinal (dim : Nat) (enc : Nat → Nat → (Nat → Bool))
    (E W M : Nat) (V : Nat → Nat) (c : ℂ) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ p ∈ Finset.range E ×ˢ Finset.range W, c • f_to_vec dim (enc p.1 ((p.2 + V p.1) % M))

/-- **`u` prepares the masked state**: it carries `maskedInit` to
`maskedFinal`, with every amplitude preserved — no relative phase anywhere. -/
def PreparesMaskedState {dim : Nat} (u : BaseUCom dim) (enc : Nat → Nat → (Nat → Bool))
    (E W M : Nat) (V : Nat → Nat) (c : ℂ) : Prop :=
  uc_eval u * maskedInit dim enc E W c = maskedFinal dim enc E W M V c

/-- **Preparation of the masked state.**  A signed action that (i) computes the masked sum on the
support and
(ii) is phase-clean there, prepares the masked state.

The two hypotheses are the obligations about the program:
* `hval` — the value obligation: the bit-value map adds `V e` into the output register mod `M`.
* `hclean` — the phase obligation: every deferred correction has been discharged on the support.
  `SignedRelease.release_then_correction_is_phase_clean` is how a release site contributes to it. -/
theorem preparesMaskedState_of_phaseClean {dim : Nat} {u : BaseUCom dim} {σ π}
    (h : SignedBasisAction u σ π) (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat)
    (V : Nat → Nat) (c : ℂ)
    (hval : ∀ p ∈ Finset.range E ×ˢ Finset.range W,
      π (enc p.1 p.2) = enc p.1 ((p.2 + V p.1) % M))
    (hclean : PhaseCleanOn σ (Finset.range E ×ˢ Finset.range W) (fun p => enc p.1 p.2)) :
    PreparesMaskedState u enc E W M V c := by
  unfold PreparesMaskedState maskedInit maskedFinal
  rw [signed_superposition_of_phaseClean h _ _ _ hclean]
  exact Finset.sum_congr rfl (fun p hp => by rw [hval p hp])

/-! ## §3. The post-measurement state — `|ψ₂⟩`

Grouping `maskedFinal` by the measured output value. By `main.tex:1295` the paper's simulator cannot
check this statement. -/

/-- The paper's `R(v)` — the exponents consistent with measuring `v`.  `main.tex:519, 528`. -/
def consistentSet (E W M : Nat) (V : Nat → Nat) (v : Nat) : Finset Nat :=
  (Finset.range E).filter (fun e => InWindow W M (V e) v)

/-- The mask value that produced output `v` at exponent-offset `a`.  Well defined by
`output_fibre_inj`; `0` off the window, where it is never used. -/
noncomputable def windowPre (W M a v : Nat) : Nat :=
  if h : InWindow W M a v then h.choose else 0

theorem windowPre_lt {W M a v : Nat} (h : InWindow W M a v) : windowPre W M a v < W := by
  rw [windowPre, dite_eq_left h]; exact h.choose_spec.1

theorem windowPre_spec {W M a v : Nat} (h : InWindow W M a v) :
    (windowPre W M a v + a) % M = v := by
  rw [windowPre, dite_eq_left h]; exact h.choose_spec.2

/-- **`|ψ̃₁⟩` regrouped by output value — the paper's `|ψ₂⟩` fibres.**

    maskedFinal = ∑_{(v,e) : e ∈ R(v)} c • |enc e v⟩

Every surviving branch carries the same coefficient `c`.  Two facts make that true and both are
theorems, not assumptions: no two mask values collide into one output (`output_fibre_inj`, which is
where `W ≤ M` is used), and the state arrived here with no relative phase
(`preparesMaskedState_of_phaseClean`).  Projecting the output register onto a measured `v` therefore
leaves `c • ∑_{e ∈ R(v)} |enc e v⟩` — exactly `|ψ₂⟩`, `main.tex:532-538`. -/
theorem maskedFinal_regrouped (dim : Nat) (enc : Nat → Nat → (Nat → Bool))
    (E W M : Nat) (V : Nat → Nat) (c : ℂ) (hM : 0 < M) (hWM : W ≤ M) :
    maskedFinal dim enc E W M V c
      = ∑ q ∈ (Finset.range M ×ˢ Finset.range E).filter (fun q => InWindow W M (V q.2) q.1),
          c • f_to_vec dim (enc q.2 q.1) := by
  classical
  unfold maskedFinal
  refine Finset.sum_nbij' (i := fun p => ((p.2 + V p.1) % M, p.1))
    (j := fun q => (q.2, windowPre W M (V q.2) q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨Nat.mod_lt _ hM, hp.1⟩, ⟨p.2, hp.2, rfl⟩⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    exact ⟨hq.1.2, windowPre_lt hq.2⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hw : InWindow W M (V p.1) ((p.2 + V p.1) % M) := ⟨p.2, hp.2, rfl⟩
    have := windowPre_spec hw
    have := output_fibre_inj W M (V p.1) hWM (windowPre_lt hw) hp.2 this
    simp [this]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    simp [windowPre_spec hq.2]
  · intro p _; rfl

/-- The per-outcome form: for each measured value `v`, the surviving exponents are exactly the
paper's `R(v)`, all with coefficient `c`. -/
theorem maskedFinal_by_outcome (dim : Nat) (enc : Nat → Nat → (Nat → Bool))
    (E W M : Nat) (V : Nat → Nat) (c : ℂ) (hM : 0 < M) (hWM : W ≤ M) :
    maskedFinal dim enc E W M V c
      = ∑ v ∈ Finset.range M, ∑ e ∈ consistentSet E W M V v, c • f_to_vec dim (enc e v) := by
  classical
  rw [maskedFinal_regrouped dim enc E W M V c hM hWM, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [consistentSet, Finset.sum_filter]

/-! ## §4. Non-vacuity and a negative control -/

/-- Non-vacuity: `R(v)` is inhabited where the paper needs it — at `v = V e` every exponent whose
window starts there survives, for any positive mask width. -/
theorem consistentSet_nonvacuous (E W M : Nat) (V : Nat → Nat) (e : Nat)
    (hE : e < E) (hW : 0 < W) (hV : V e < M) :
    e ∈ consistentSet E W M V (V e) := by
  simp only [consistentSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨hE, ⟨0, hW, by simp [Nat.mod_eq_of_lt hV]⟩⟩

/-- **Negative control: `W ≤ M` is necessary.**  At `M = 2`, `W = 3` the mask values `0` and `2`
land on the same output, so their amplitudes would add and the state would not be uniform. -/
theorem output_fibre_not_inj_without_hWM :
    ¬ (∀ s s' : Nat, s < 3 → s' < 3 → (s + 0) % 2 = (s' + 0) % 2 → s = s') := by
  intro h
  exact absurd (h 0 2 (by norm_num) (by norm_num) rfl) (by norm_num)

#verify_clean output_fibre_inj
#verify_clean preparesMaskedState_of_phaseClean
#verify_clean maskedFinal_regrouped
#verify_clean maskedFinal_by_outcome
#verify_clean consistentSet_nonvacuous
#verify_clean output_fibre_not_inj_without_hWM

end FormalRV.Shor.ProgramAdapters.SignedBasis
