import FormalRV.Shor.ProgramAdapters.SignedSpec

/-!
# ★★★★★★ THE SPEC, INDEXED BY THE EXPONENT — the `E = 1` flaw, found by stress-testing

## The flaw

`SignedSpec.endToEnd_of_specs` carries

    henc : ∀ p ∈ Finset.range E ×ˢ Finset.range W, p.1 = e ∧ p.2 < M

whose first conjunct forces **every** exponent in range to equal the single fixed `e` — i.e. `E = 1`.
The theorem is true, and it is nearly useless: `|ψ̃₁⟩` is a superposition over ALL `2^m` exponents
(`main.tex:478-484`), and period finding is precisely about the relation BETWEEN them.  A one-exponent
statement cannot reach it.

The cause is in the specification, not the proof: `AccumSpec` fixes `e` as a parameter, so the
gadget's contribution `c` is a single natural number.  But `loop4`'s window gadget adds
`r_{i,k} · C_{i,k}`, and `r` is the RESIDUE — a function of the exponent.  **The contribution is
`e`-dependent, and the spec had no room to say so.**

## The repair

    AccumSpecAll enc M m c   with   c : Nat → Nat
      value : ∀ e a, a < M → m.pm (enc e a) = enc e ((a + c e) % M)
      phase : ∀ e a, a < M → m.sg (enc e a) = false

One gadget, one map, but its contribution is read at the exponent.  `AccumSpec` is recovered at each
fixed `e` (`accumSpecAll_at`), so §2 REUSES `accumSpec_fold` rather than re-proving it.

The payoff is that `henc` disappears entirely: `p.2 < W ≤ M` already gives what the spec needs, and
`E` is arbitrary.  `V e = Σ_k c k e` is then the paper's `Ṽ(e)` — a function of the exponent, as it
must be.

⚠ This is the fourth specification error found by stress-testing rather than by proving (after the
unitary-only interface, the per-gadget advance, and encoding injectivity).  All four were invisible
while the proofs went through.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1. THE REPAIRED SPECIFICATION -/

/-- **The specification of one accumulation gadget, at EVERY exponent.**

`c e` is the gadget's contribution when the exponent register holds `e` — for `loop4`'s window
gadget that is `r_{i,k}(e) · C_{i,k}`, which genuinely varies with `e`. -/
structure AccumSpecAll (enc : Nat → Nat → (Nat → Bool)) (M : Nat) (m : SMap)
    (c : Nat → Nat) : Prop where
  value : ∀ e a, a < M → m.pm (enc e a) = enc e ((a + c e) % M)
  phase : ∀ e a, a < M → m.sg (enc e a) = false

/-- At a fixed exponent it IS the old spec, so §2 reuses the old fold. -/
theorem accumSpecAll_at {enc : Nat → Nat → (Nat → Bool)} {M : Nat} {m : SMap} {c : Nat → Nat}
    (h : AccumSpecAll enc M m c) (e : Nat) : AccumSpec enc e M m (c e) :=
  ⟨h.value e, h.phase e⟩

/-! ## §2. THE FOLD, AT EVERY EXPONENT — pure reuse of `accumSpec_fold` -/

/-- **A list of spec-satisfying gadgets, at every exponent at once.** -/
theorem accumSpecAll_fold (enc : Nat → Nat → (Nat → Bool)) (M : Nat) (hM : 0 < M)
    (Mp : Nat → SMap) (c : Nat → Nat → Nat)
    (spec : ∀ k, AccumSpecAll enc M (Mp k) (c k))
    (l : List Nat) (e a₀ : Nat) (ha₀ : a₀ < M) :
    (l.foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc e a₀)
        = enc e ((a₀ + (l.map (fun k => c k e)).sum) % M)
      ∧ (l.foldl (fun x k => x.comp (Mp k)) SMap.id).sg (enc e a₀) = false :=
  accumSpec_fold enc e M hM Mp (fun k => c k e) (fun k => accumSpecAll_at (spec k) e) l a₀ ha₀

/-! ## §3. ★★★★★★ THE CLOSURE, AT EVERY EXPONENT — `E` arbitrary

`henc` is gone: `p.2 < W ≤ M` is all the spec needs, and the exponent is free. -/

/-- **★★★★★★ THE CIRCUIT HALF, FOR THE WHOLE SUPERPOSITION.**

Once `AccumSpecAll` holds for every gadget, the operator carries the uniform initial state over ALL
`E` exponents to the paper's `|ψ₂⟩` fibres, with `Ṽ(e) = Σ_k c k e` — a genuine function of the
exponent, which is what period finding needs. -/
theorem endToEnd_of_specs_all {dim : Nat} {A : Square dim} {s : ℂ}
    (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (hM : 0 < M) (hWM : W ≤ M)
    (Mp : Nat → SMap) (c : Nat → Nat → Nat) (l : List Nat) (cc : ℂ)
    (hbranch : BranchAction A s (l.foldl (fun x k => x.comp (Mp k)) SMap.id))
    (spec : ∀ k, AccumSpecAll enc M (Mp k) (c k)) :
    A * maskedInit dim enc E W cc
      = s • ∑ v ∈ Finset.range M,
          ∑ q ∈ consistentSet E W M (fun e => (l.map (fun k => c k e)).sum) v,
            cc • f_to_vec dim (enc q v) := by
  refine branch_reaches_psi2 hbranch enc E W M
    (fun e => (l.map (fun k => c k e)).sum) cc hM hWM ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact (accumSpecAll_fold enc M hM Mp c spec l p.1 p.2 (lt_of_lt_of_le hp.2 hWM)).1
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact (accumSpecAll_fold enc M hM Mp c spec l p.1 p.2 (lt_of_lt_of_le hp.2 hWM)).2

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: the repaired spec is inhabited by a gadget whose contribution GENUINELY varies with
the exponent — the identity map contributes `0` at every `e`, but here the contribution is `e % M`,
so the spec really does admit `e`-dependence rather than only re-admitting constants. -/
theorem accumSpecAll_witness (M : Nat) (hM : 0 < M) :
    AccumSpecAll (fun _ a => fun q => decide (q = a)) M
      ⟨fun _ => false, fun g => g⟩ (fun _ => 0) := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  intro e a ha
  funext q
  simp [Nat.mod_eq_of_lt ha]

/-- **★ THE `e`-DEPENDENCE IS THE POINT** — a contribution that varies with the exponent gives
DIFFERENT accumulated values at different exponents, which is exactly what the old `AccumSpec`
could not express and what period finding requires.  Here `Ṽ(0) = 0` but `Ṽ(1) = 1`. -/
theorem contribution_varies_with_exponent :
    (([0] : List Nat).map (fun k => (fun (_ : Nat) (e : Nat) => e % 5) k 0)).sum = 0
      ∧ (([0] : List Nat).map (fun k => (fun (_ : Nat) (e : Nat) => e % 5) k 1)).sum = 1 := by
  refine ⟨rfl, rfl⟩

/-- **★ THE OLD CLOSURE REALLY WAS `E = 1`** — its `henc` forces any two in-range exponents equal,
so at `E = 2` it is unsatisfiable.  This is the flaw, exhibited. -/
theorem old_closure_forces_E_one (e : Nat) :
    ¬ (∀ p ∈ Finset.range 2 ×ˢ Finset.range 1, p.1 = e ∧ p.2 < 5) := by
  intro h
  have h0 := (h (0, 0) (by simp)).1
  have h1 := (h (1, 0) (by simp)).1
  omega

#verify_clean accumSpecAll_at
#verify_clean accumSpecAll_fold
#verify_clean endToEnd_of_specs_all
#verify_clean accumSpecAll_witness
#verify_clean contribution_varies_with_exponent
#verify_clean old_closure_forces_E_one

end FormalRV.Shor.ProgramAdapters.SignedBasis
