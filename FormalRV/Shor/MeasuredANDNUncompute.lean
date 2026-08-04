/-
  FormalRV.Shor.MeasuredANDNUncompute — the NEGATED-second-input measured-AND
  uncompute channel and its OFF-DIAGONAL density theorem.

  `measANDNUncompute dim r t c = H c ; meas c (X t ; CZ r t ; X t ; X c) cskip`
  is the perfect phase fixup for an ancilla `c` holding `f r ∧ ¬(f t)` — the
  physically correct fixup for the measured Gidney adder's carry sites.  At fire
  time each carry holds `read ∧ ¬target` (NOT `read ∧ target`): after the
  final-CX cascade the target register holds `a ⊕ b`, and the MAJ identity
  `maj(a,b,c) ⊕ c = (a ⊕ c) ∧ (b ⊕ c)` evaluates on the CURRENT wires as
  `read ∧ ¬target`.  The plain `measANDUncompute` wire model therefore does NOT
  apply at those sites; the fixup phase is `(-1)^{r ∧ ¬t}`, implemented
  Clifford-ly as `X t ; CZ r t ; X t` (no Z gate needed).

  OFF-DIAGONAL headline (`measANDNUncompute_outer`): the channel preserves the
  outer product `|f₁⟩⟨f₂|`, mapping it to `|update f₁ c 0⟩⟨update f₂ c 0|`,
  provided EACH branch independently satisfies `f_k c = f_k r ∧ ¬(f_k t)` —
  with NO requirement that the two branches agree on the measured carry `c`
  (coherence survives because the classically-controlled `X t ; CZ r t ; X t`
  fixup makes BOTH measurement outcomes land on the same cleaned state).

  This is a Gidney-based fill-in component (arXiv:1709.06648 temporary AND;
  arXiv:1905.07682 measured adder), mirroring
  `FormalRV.Shor.MeasuredANDUncompute` (plain-AND channel) and
  `FormalRV.Shor.MeasuredStageCoherence` §10 (off-diagonal assembly).
  No `sorry`, no `native_decide`, no axioms beyond the prelude
  (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredANDNUncompute

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredANDUncompute (sqrt2_half_mul_star f_to_vec_CZ measAND_branch0_basis)
open FormalRV.Shor.MeasuredStageCoherence (conj_outer_product₂ smul_outer_product₂)
open Matrix

noncomputable section

/-! ## The channel

    `H c ; meas c (X t ; CZ r t ; X t ; X c) skip` — X-measure the ANDN ancilla
    `c` (holding `f r ∧ ¬(f t)`); on outcome 1 apply the `(-1)^{r ∧ ¬t}` phase
    fixup `X t ; CZ r t ; X t` and reset `c` with `X c`; on outcome 0 do
    nothing.  All Clifford, no T gates, no Z gate needed. -/

/-- The measured ANDN-uncompute (negated-second-input measured-AND uncompute)
    as a `Com` program: `H c ; meas c (X t ; CZ r t ; X t ; X c) skip`. -/
def measANDNUncompute (dim r t c : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H c))
    (Com.meas c
      (Com.useq (Com.embedU (BaseUCom.X t))
        (Com.useq (Com.embedU (BaseUCom.CZ r t))
          (Com.useq (Com.embedU (BaseUCom.X t)) (Com.embedU (BaseUCom.X c)))))
      Com.cskip)

/-! ## Branch 1 on a single computed basis state — the new mathematics

    Branch 0 is REUSED from the plain-AND file (`measAND_branch0_basis` is
    generic in `f`: projecting the Hadamard-rotated ancilla onto `|0⟩` already
    yields the cleaned state, independent of any fixup). -/

/-- **Branch 1 (outcome 1, `X t ; CZ r t ; X t ; X c` fixup)**: projecting onto
    `|1⟩` leaves the phase `(-1)^{f c} = (-1)^{f r ∧ ¬(f t)}` (this is where
    the ANDN constraint enters); the classically-controlled `X t ; CZ r t ; X t`
    walk applies exactly `(-1)^{f r ∧ ¬(f t)}` — cancelling it — and `X c`
    resets the ancilla: net result the same cleaned state with amplitude
    `√2/2`. -/
theorem measANDN_branch1_basis {dim : Nat} (r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c)
    (f : Nat → Bool) (hf : f c = (f r && !(f t))) :
    uc_eval (BaseUCom.X c : BaseUCom dim)
        * (uc_eval (BaseUCom.X t : BaseUCom dim)
          * (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
            * (uc_eval (BaseUCom.X t : BaseUCom dim)
              * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * f_to_vec dim f)))))
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f c false) := by
  -- The trailing trivial t-update collapses: `update (update f c true) t (f t)
  -- = update f c true` (since `(update f c true) t = f t` as `t ≠ c`).
  have hcollapse : update (update f c true) t (f t) = update f c true := by
    have h := update_self (update f c true) t
    rwa [update_neq f c t true htc] at h
  -- (a) Hadamard + projection onto |1⟩: state ∝ |update f c true⟩.
  rw [f_to_vec_H_uc_eval dim c hc f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      proj_true_on_f_to_vec dim c hc, proj_true_on_f_to_vec dim c hc]
  simp only [update_eq, Bool.false_eq_true, if_true, if_false, smul_zero, zero_add]
  -- (b) first `X t`: flip the target wire to `!(f t)`.
  simp only [Matrix.mul_smul]
  rw [f_to_vec_X_uc_eval dim t ht (update f c true)]
  simp only [update_neq _ c t _ htc]
  -- (c) `CZ r t` on the flipped wires: phase `(-1)^{f r ∧ ¬(f t)}`.
  rw [f_to_vec_CZ dim r t hr ht hrt (update (update f c true) t (!(f t)))]
  simp only [Matrix.mul_smul]
  simp only [update_neq _ t r _ hrt, update_neq _ c r _ hrc, update_eq]
  -- (d) second `X t`: restore the target wire to `f t`.
  rw [f_to_vec_X_uc_eval dim t ht (update (update f c true) t (!(f t)))]
  simp only [update_idem, update_eq, Bool.not_not]
  rw [hcollapse]
  -- (e) `X c`: reset the measured ancilla to |0⟩.
  rw [f_to_vec_X_uc_eval dim c hc (update f c true)]
  simp only [update_idem, update_eq, Bool.not_true]
  -- (f) the two `(-1)^{f r ∧ ¬(f t)}` phases cancel.
  rw [hf, smul_smul]
  cases h : f r && !(f t) <;> simp

/-! ## Off-diagonal density assembly — mirror of `MeasuredStageCoherence` §10 -/

/-- **Off-diagonal channel plumbing** — if BOTH measurement branches send
    `ψ₁ ↦ (√2/2)ψ₁'` and `ψ₂ ↦ (√2/2)ψ₂'`, then the measured-ANDN-uncompute
    channel sends the OUTER product `ψ₁ψ₂ᴴ` to `ψ₁'ψ₂'ᴴ` — with NO requirement
    that `ψ₁, ψ₂` share the measured value.  Cross-branch analogue of
    `MeasuredStageCoherence.measANDUncompute_pure_step₂`, with the true branch
    extended from two conjugation layers to four (`X t ; CZ r t ; X t ; X c`). -/
theorem measANDNUncompute_pure_step₂ {dim : Nat} (r t c : Nat)
    (ψ₁ ψ₂ ψ₁' ψ₂' : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h0₁ : proj c dim false * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h1₁ : uc_eval (BaseUCom.X c : BaseUCom dim)
            * (uc_eval (BaseUCom.X t : BaseUCom dim)
              * (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
                * (uc_eval (BaseUCom.X t : BaseUCom dim)
                  * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁)))))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h0₂ : proj c dim false * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂')
    (h1₂ : uc_eval (BaseUCom.X c : BaseUCom dim)
            * (uc_eval (BaseUCom.X t : BaseUCom dim)
              * (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
                * (uc_eval (BaseUCom.X t : BaseUCom dim)
                  * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂)))))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂') :
    c_eval (measANDNUncompute dim r t c) (ψ₁ * ψ₂ᴴ) = ψ₁' * ψ₂'ᴴ := by
  simp only [measANDNUncompute, c_eval_useq, c_eval_meas, c_eval_embedU, c_eval_skip]
  rw [conj_outer_product₂ (uc_eval (BaseUCom.H c : BaseUCom dim)) ψ₁ ψ₂,
      conj_outer_product₂ (proj c dim true)
        (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁)
        (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂),
      conj_outer_product₂ (proj c dim false)
        (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁)
        (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂),
      conj_outer_product₂ (uc_eval (BaseUCom.X t : BaseUCom dim))
        (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁))
        (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂)),
      conj_outer_product₂ (uc_eval (BaseUCom.CZ r t : BaseUCom dim))
        (uc_eval (BaseUCom.X t : BaseUCom dim)
          * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁)))
        (uc_eval (BaseUCom.X t : BaseUCom dim)
          * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂))),
      conj_outer_product₂ (uc_eval (BaseUCom.X t : BaseUCom dim))
        (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
          * (uc_eval (BaseUCom.X t : BaseUCom dim)
            * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁))))
        (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
          * (uc_eval (BaseUCom.X t : BaseUCom dim)
            * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂)))),
      conj_outer_product₂ (uc_eval (BaseUCom.X c : BaseUCom dim))
        (uc_eval (BaseUCom.X t : BaseUCom dim)
          * (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
            * (uc_eval (BaseUCom.X t : BaseUCom dim)
              * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₁)))))
        (uc_eval (BaseUCom.X t : BaseUCom dim)
          * (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
            * (uc_eval (BaseUCom.X t : BaseUCom dim)
              * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim) * ψ₂))))),
      h0₁, h0₂, h1₁, h1₂, smul_outer_product₂, sqrt2_half_mul_star, ← add_smul]
  norm_num

/-- **★ THE OFF-DIAGONAL PHASE-PERFECT MEASURED-ANDN SLICE ★** — the
    negated-second-input measured-AND uncompute preserves the off-diagonal
    outer product `|f₁⟩⟨f₂|`, mapping it to `|update f₁ c 0⟩⟨update f₂ c 0|`,
    provided EACH branch independently satisfies its ANDN constraint
    `f_k c = f_k r ∧ ¬(f_k t)` — with NO requirement that `f₁ c = f₂ c`.
    The measured carry may hold DIFFERENT values on the two branches, yet
    coherence survives because the classically-controlled `X t ; CZ r t ; X t`
    fixup makes BOTH measurement outcomes land on the same cleaned state.
    This is the physically correct off-diagonal model for the measured Gidney
    adder's carry sites, where each carry fires as `read ∧ ¬target` after the
    final-CX cascade. -/
theorem measANDNUncompute_outer {dim : Nat} (r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c)
    (f₁ f₂ : Nat → Bool)
    (hf₁ : f₁ c = (f₁ r && !(f₁ t))) (hf₂ : f₂ c = (f₂ r && !(f₂ t))) :
    c_eval (measANDNUncompute dim r t c) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update f₁ c false) * (f_to_vec dim (update f₂ c false))ᴴ :=
  measANDNUncompute_pure_step₂ r t c (f_to_vec dim f₁) (f_to_vec dim f₂)
    (f_to_vec dim (update f₁ c false)) (f_to_vec dim (update f₂ c false))
    (measAND_branch0_basis c hc f₁)
    (measANDN_branch1_basis r t c hr ht hc hrt hrc htc f₁ hf₁)
    (measAND_branch0_basis c hc f₂)
    (measANDN_branch1_basis r t c hr ht hc hrt hrc htc f₂ hf₂)

/-! ## ★★★★★ THE ∀-SUPERPOSITION LADDER — added 2026-07-30

  ## Why this section exists

  Until now this file topped out at `measANDNUncompute_outer`: a TWO-BRANCH statement over two
  hypotheses `f₁ f₂ : Nat → Bool`.  Its sibling `MeasuredANDUncompute` has the full
  `Finset`-family ladder — `measAND_branch0` / `measAND_branch1` over an arbitrary index type, and
  `measANDUncompute_perfect`.

  ⚠ **That asymmetry had a consequence, not just an aesthetic cost.**  The QROM read's defective
  Z-basis release could be replaced by a corrected twin (`GidneyPrograms.unaryQROMSegCoh`) precisely
  because `measANDUncompute_perfect` existed to back it.  The measured Gidney adder's carry release
  has the SAME defect and could NOT be corrected, because the negated-input channel had no
  ∀-superposition theorem to rest on.  This section removes that blocker.

  ## What was actually missing

  Only ONE rung.  Branch 0 needs nothing new — `MeasuredANDUncompute.measAND_branch0` is already
  generic in the state family and says nothing about the fixup, so it is REUSED verbatim (this file
  already reuses its basis-level twin, see the note at the top of the branch-1 section).  And the
  diagonal channel plumbing is subsumed by `measANDNUncompute_pure_step₂`, whose off-diagonal form
  specialises to `ψ₁ = ψ₂`.

  ⇒ The gap was `measANDN_branch1` — the `Finset`-family lift of `measANDN_branch1_basis` — plus the
  two headline theorems it unlocks. -/

/-- **★★★★ OUTCOME-1 BRANCH ON A COMPUTED SUPERPOSITION (negated input).**

`(X t ; CZ r t ; X t ; X c) (P₁ (H_c ψ)) = (√2/2) • ψ'` for every finite superposition whose ancilla
satisfies the ANDN constraint on the support.

Mirrors `MeasuredANDUncompute.measAND_branch1`; the only difference is depth — the negated fixup is a
four-layer walk (`X t ; CZ r t ; X t ; X c`) where the plain one is two (`CZ a b ; X c`), so the sum
and scalar distributions run six deep instead of four. -/
theorem measANDN_branch1 {dim : Nat} {ι : Type*} (r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hANDN : ∀ i ∈ s, g i c = (g i r && !(g i t))) :
    uc_eval (BaseUCom.X c : BaseUCom dim)
        * (uc_eval (BaseUCom.X t : BaseUCom dim)
          * (uc_eval (BaseUCom.CZ r t : BaseUCom dim)
            * (uc_eval (BaseUCom.X t : BaseUCom dim)
              * (proj c dim true * (uc_eval (BaseUCom.H c : BaseUCom dim)
                  * ∑ i ∈ s, α i • f_to_vec dim (g i))))))
      = (Real.sqrt 2 / 2 : ℂ) • ∑ i ∈ s, α i • f_to_vec dim (update (g i) c false) := by
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum,
      Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul,
      measANDN_branch1_basis r t c hr ht hc hrt hrc htc (g i) (hANDN i hi)]
  exact smul_comm _ _ _

/-- **★★★★★ HEADLINE — THE NEGATED-INPUT MEASURED UNCOMPUTE IS PERFECT ON THE COMPUTED FAMILY.**

For every finite superposition `ψ = Σ_{i ∈ s} αᵢ |g i⟩` whose ancilla bit satisfies
`g i c = g i r ∧ ¬(g i t)` on the support,

    c_eval (measANDNUncompute dim r t c) (ψψᴴ) = ψ'ψ'ᴴ

with `ψ' = Σ αᵢ |g i with bit c cleared⟩`: the data register is untouched (every `αᵢ` intact) and the
ancilla is released as `|0⟩`, with no Toffoli and no T gate.

⇒ This is the exact negated-input counterpart of `MeasuredANDUncompute.measANDUncompute_perfect`, and
it is what a CORRECTED measured Gidney adder must rest on — the theorem whose absence is why the
adder's `Circ.mz` carry release has no repaired twin while the QROM read does. -/
theorem measANDNUncompute_perfect {dim : Nat} {ι : Type*} (r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hANDN : ∀ i ∈ s, g i c = (g i r && !(g i t))) :
    c_eval (measANDNUncompute dim r t c)
        ((∑ i ∈ s, α i • f_to_vec dim (g i))
          * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (update (g i) c false))
          * (∑ i ∈ s, α i • f_to_vec dim (update (g i) c false))ᴴ :=
  measANDNUncompute_pure_step₂ r t c _ _ _ _
    (FormalRV.Shor.MeasuredANDUncompute.measAND_branch0 c hc s α g)
    (measANDN_branch1 r t c hr ht hc hrt hrc htc s α g hANDN)
    (FormalRV.Shor.MeasuredANDUncompute.measAND_branch0 c hc s α g)
    (measANDN_branch1 r t c hr ht hc hrt hrc htc s α g hANDN)

/-- **★★★★★ …AND IT PRESERVES COHERENCE BETWEEN TWO DIFFERENT SUPERPOSITIONS.**

The strongest form: two INDEPENDENT computed families, over possibly different index types, with no
requirement that they agree anywhere — in particular not on the measured ancilla.  The channel carries
`ψ₁ψ₂ᴴ` to `ψ₁'ψ₂'ᴴ`.

⇒ Off-diagonal preservation is what "the measurement does not decohere the register" actually means,
and it is the hypothesis shape a composed gadget needs.  `measANDNUncompute_outer` is this at the two
single-basis-state families; this is the general case. -/
theorem measANDNUncompute_coherent {dim : Nat} {ι κ : Type*} (r t c : Nat)
    (hr : r < dim) (ht : t < dim) (hc : c < dim)
    (hrt : r ≠ t) (hrc : r ≠ c) (htc : t ≠ c)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (u : Finset κ) (β : κ → ℂ) (h : κ → Nat → Bool)
    (hANDN₁ : ∀ i ∈ s, g i c = (g i r && !(g i t)))
    (hANDN₂ : ∀ j ∈ u, h j c = (h j r && !(h j t))) :
    c_eval (measANDNUncompute dim r t c)
        ((∑ i ∈ s, α i • f_to_vec dim (g i))
          * (∑ j ∈ u, β j • f_to_vec dim (h j))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (update (g i) c false))
          * (∑ j ∈ u, β j • f_to_vec dim (update (h j) c false))ᴴ :=
  measANDNUncompute_pure_step₂ r t c _ _ _ _
    (FormalRV.Shor.MeasuredANDUncompute.measAND_branch0 c hc s α g)
    (measANDN_branch1 r t c hr ht hc hrt hrc htc s α g hANDN₁)
    (FormalRV.Shor.MeasuredANDUncompute.measAND_branch0 c hc u β h)
    (measANDN_branch1 r t c hr ht hc hrt hrc htc u β h hANDN₂)

/-- ⚠★★★ **THE CONSTRAINT IS NOT VACUOUS, AND IT IS NOT THE PLAIN AND.**

At `f r = true`, `f t = false` the ANDN constraint forces the ancilla to `true` while the PLAIN AND
constraint forces it to `false`.  ⇒ The two channels are about genuinely different ancilla contents,
so `measANDUncompute_perfect` cannot be substituted for `measANDNUncompute_perfect` at a carry site —
which is exactly the substitution `MeasuredAdderDef.lean:32-45` warns against. -/
theorem andn_constraint_differs_from_and :
    ((true && !false) = true) ∧ ((true && false) = false) := ⟨rfl, rfl⟩

end -- noncomputable section

end FormalRV.Shor.MeasuredANDNUncompute

-- ✅ ★ branch 1 (the new mathematics): the classically-controlled `X t ; CZ r t ; X t ; X c` walk
--    cancels the leftover `(-1)^{f r ∧ ¬(f t)}` phase and resets the ancilla:
#verify_clean FormalRV.Shor.MeasuredANDNUncompute.measANDN_branch1_basis
-- ✅ ★ THE OFF-DIAGONAL PHASE-PERFECT MEASURED-ANDN SLICE: measANDNUncompute preserves |f₁⟩⟨f₂| even
--    when the measured carry holds DIFFERENT values on the two branches — the physically correct
--    model for the measured Gidney adder's `read ∧ ¬target` carry sites:
#verify_clean FormalRV.Shor.MeasuredANDNUncompute.measANDNUncompute_outer
-- ✅ ★★★★★ THE ∀-SUPERPOSITION LADDER (2026-07-30) — the rung whose absence blocked any corrected
--    measured Gidney adder, and the two headline theorems it unlocks:
#verify_clean FormalRV.Shor.MeasuredANDNUncompute.measANDN_branch1
#verify_clean FormalRV.Shor.MeasuredANDNUncompute.measANDNUncompute_perfect
#verify_clean FormalRV.Shor.MeasuredANDNUncompute.measANDNUncompute_coherent
#verify_clean FormalRV.Shor.MeasuredANDNUncompute.andn_constraint_differs_from_and
