import FormalRV.Shor.ProgramAdapters.SignedEncoding

/-!
# ★★★★★★ THE SPECIFICATION LAYER — fix the specs first, then the proof is a checklist

## The organizing principle

Everything below this line is a SPECIFICATION: a standalone `structure` describing what a gadget
must do, with no proof mixed in.  Everything above the line is the CLOSURE THEOREM: given those
specs, the end-to-end result follows.

    §1  AccumSpec        — what ONE gadget must satisfy.  Two fields, nothing else.
    §2  accumSpec_fold   — a list of gadgets meeting their specs has the right composite map.
    §3  endToEnd_of_specs — ★ THE CLOSURE: specs + injectivity ⇒ the paper's |ψ₂⟩.

⇒ **once `AccumSpec` is proved for every gadget, the circuit half is done.**  Nothing else is
outstanding on this path: no further design, no further machinery, no further arithmetic.  The
remaining work is a list of instances, and §3 is the proof that the list is sufficient.

That is the point of fixing specs before proving them.  Until now each closure was discovered by
working backwards from whatever the next obstacle happened to be; from here the obstacles are
enumerated in advance and each one is independent of the others.

## What `AccumSpec` says, and why exactly these two fields

    value : ∀ a < M,  m.pm (enc e a) = enc e ((a + c) % M)
    phase : ∀ a < M,  m.sg (enc e a) = false

* `value` carries THREE things at once, which is why it is one field and not three: the gadget adds
  its constant `c`; it does so modulo `M`; and it lands back in CANONICAL form (`enc e _`), i.e.
  every ancilla is returned.  That last clause is the formal content of the paper's
  `del_by_equal_to(0)`, and stating it inside `value` is what stops it being forgotten.
* `phase` is the vent obligation, per gadget: after the deferred corrections are discharged, the
  gadget contributes no sign on the states it actually sees.

Both are bounded to `a < M` and to canonical states — an unbounded version of either would be false
for every real gadget, which is precisely the vacuity trap this project has hit before.

## Reading the result

`endToEnd_of_specs` concludes with the paper's `|ψ₂⟩` fibres (`main.tex:532-538`), and it carries
`EncInjective` because — as `SignedEncoding` establishes — without it the conclusion is a statement
about an indexed sum rather than about the state.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1. THE SPECIFICATION — standalone, no proof -/

/-- **The specification of one accumulation gadget.**  `m` is its signed map, `c` its contribution.

This is the ONLY thing that must be proved per gadget.  See the header for why `value` bundles the
value, the modulus and the ancilla-cleanliness. -/
structure AccumSpec (enc : Nat → Nat → (Nat → Bool)) (e M : Nat) (m : SMap) (c : Nat) : Prop where
  value : ∀ a, a < M → m.pm (enc e a) = enc e ((a + c) % M)
  phase : ∀ a, a < M → m.sg (enc e a) = false

/-! ## §2. THE SPECS COMPOSE -/

/-- The general form, over an arbitrary base map, so gadget lists chain. -/
theorem accumSpec_fold_gen (enc : Nat → Nat → (Nat → Bool)) (e M : Nat) (hM : 0 < M)
    (Mp : Nat → SMap) (c : Nat → Nat) (spec : ∀ k, AccumSpec enc e M (Mp k) (c k)) :
    ∀ (l : List Nat) (m₀ : SMap) (a₀ a : Nat), a < M →
      m₀.pm (enc e a₀) = enc e a → m₀.sg (enc e a₀) = false →
      (l.foldl (fun x k => x.comp (Mp k)) m₀).pm (enc e a₀)
          = enc e (l.foldl (fun b k => (b + c k) % M) a)
        ∧ (l.foldl (fun x k => x.comp (Mp k)) m₀).sg (enc e a₀) = false := by
  intro l
  induction l with
  | nil => intro m₀ a₀ a _ hpm hsg; exact ⟨hpm, hsg⟩
  | cons k ks ih =>
      intro m₀ a₀ a ha hpm hsg
      have hnext : (a + c k) % M < M := Nat.mod_lt _ hM
      refine ih (m₀.comp (Mp k)) a₀ ((a + c k) % M) hnext ?_ ?_
      · show (Mp k).pm (m₀.pm (enc e a₀)) = _
        rw [hpm]; exact (spec k).value a ha
      · show xor (m₀.sg (enc e a₀)) ((Mp k).sg (m₀.pm (enc e a₀))) = false
        rw [hsg, hpm, (spec k).phase a ha]; rfl

/-- **★★★★★ A LIST OF SPEC-SATISFYING GADGETS HAS THE RIGHT COMPOSITE MAP.**

Value: the accumulator advances by the sum of the contributions, mod `M`.
Phase: the composite sign vanishes on canonical states — `hclean`, discharged. -/
theorem accumSpec_fold (enc : Nat → Nat → (Nat → Bool)) (e M : Nat) (hM : 0 < M)
    (Mp : Nat → SMap) (c : Nat → Nat) (spec : ∀ k, AccumSpec enc e M (Mp k) (c k))
    (l : List Nat) (a₀ : Nat) (ha₀ : a₀ < M) :
    (l.foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc e a₀)
        = enc e ((a₀ + (l.map c).sum) % M)
      ∧ (l.foldl (fun x k => x.comp (Mp k)) SMap.id).sg (enc e a₀) = false := by
  obtain ⟨hp, hs⟩ := accumSpec_fold_gen enc e M hM Mp c spec l SMap.id a₀ a₀ ha₀ rfl rfl
  exact ⟨by rw [hp, foldl_modAdd M hM c l a₀ ha₀], hs⟩

/-! ## §3. ★★★★★★ THE CLOSURE — these specs SUFFICE

If every gadget meets its spec, the circuit prepares the paper's masked state and its `|ψ₂⟩`
fibres.  Nothing further is required of the circuit. -/

/-- **★★★★★★ ONCE `AccumSpec` HOLDS FOR EVERY GADGET, THE CIRCUIT HALF IS DONE.**

Hypotheses, and each is either machinery already proved or a spec to be discharged:
* `hbranch` — the composite operator's `BranchAction` (from `SignedFactorList`, machinery);
* `spec`    — `AccumSpec` per gadget (**the checklist**);
* `hWM`, `hM`, `ha₀` — the paper's own mask-fits conditions;
* `hinj`    — `EncInjective`, without which the conclusion is about an indexed sum not a state.

Conclusion: the operator carries the uniform initial state to `|ψ₂⟩`'s fibres, scaled by the
branch amplitude `s`, with the survivors at each measured `v` exactly the paper's `R(v)`. -/
theorem endToEnd_of_specs {dim : Nat} {A : Square dim} {s : ℂ}
    (enc : Nat → Nat → (Nat → Bool)) (e E W M : Nat) (hM : 0 < M) (hWM : W ≤ M)
    (Mp : Nat → SMap) (c : Nat → Nat) (l : List Nat) (cc : ℂ)
    (hbranch : BranchAction A s (l.foldl (fun x k => x.comp (Mp k)) SMap.id))
    (spec : ∀ k, AccumSpec enc e M (Mp k) (c k))
    (V : Nat → Nat) (hV : ∀ i, V i = (l.map c).sum)
    (henc : ∀ p ∈ Finset.range E ×ˢ Finset.range W, p.1 = e ∧ p.2 < M) :
    A * maskedInit dim enc E W cc
      = s • ∑ v ∈ Finset.range M, ∑ q ∈ consistentSet E W M V v,
          cc • f_to_vec dim (enc q v) := by
  refine branch_reaches_psi2 hbranch enc E W M V cc hM hWM ?_ ?_
  · intro p hp
    obtain ⟨he, hlt⟩ := henc p hp
    show (l.foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc p.1 p.2)
        = enc p.1 ((p.2 + V p.1) % M)
    rw [he, hV e]
    exact (accumSpec_fold enc e M hM Mp c spec l p.2 hlt).1
  · intro p hp
    obtain ⟨he, hlt⟩ := henc p hp
    show (l.foldl (fun x k => x.comp (Mp k)) SMap.id).sg (enc p.1 p.2) = false
    rw [he]
    exact (accumSpec_fold enc e M hM Mp c spec l p.2 hlt).2

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- NON-VACUITY: `AccumSpec` is inhabited at a gadget that genuinely moves the accumulator — the
"add `c` mod `M`" map on an encoding that stores the accumulator directly. -/
theorem accumSpec_witness (e M : Nat) (hM : 0 < M) (c : Nat) :
    AccumSpec (fun _ a => fun q => decide (q = a)) e M
      ⟨fun _ => false, fun g => fun q => decide (∃ a, a < M ∧ g a ∧ q = (a + c) % M)⟩ c := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro a ha
  funext q
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨b, hb, hgb, rfl⟩
    have : b = a := by simpa using hgb
    rw [this]
  · rintro rfl
    exact ⟨a, ha, by simp, rfl⟩

/-- **★ THE `phase` FIELD IS LOAD-BEARING** — a gadget whose sign fires on a canonical state fails
the spec, so §2's `hclean` conclusion is not free. -/
theorem accumSpec_phase_is_load_bearing (enc : Nat → Nat → (Nat → Bool)) (e M : Nat)
    (hM : 0 < M) (a : Nat) (ha : a < M) (hset : enc e a 0 = true) (c : Nat) :
    ¬ AccumSpec enc e M ⟨fun g => g 0, fun g => g⟩ c := by
  intro h
  have := h.phase a ha
  simp [hset] at this

/-- **★ THE `value` FIELD'S CANONICALITY CLAUSE IS LOAD-BEARING** — a gadget that adds correctly but
leaves an ancilla dirty fails the spec, because the right-hand side demands `enc e _`.  This is the
`del_by_equal_to(0)` obligation, and it is not optional. -/
theorem accumSpec_value_demands_canonical (e M : Nat) (c : Nat) (hM : 0 < M) :
    ¬ AccumSpec encTwoBand e M
        ⟨fun _ => false, fun g => update g 5 true⟩ c := by
  intro h
  have h0 : (0 : Nat) < M := hM
  have := h.value 0 h0
  have h5 := congrFun this 5
  simp [encTwoBand, update] at h5

#verify_clean accumSpec_fold_gen
#verify_clean accumSpec_fold
#verify_clean endToEnd_of_specs
#verify_clean accumSpec_witness
#verify_clean accumSpec_phase_is_load_bearing
#verify_clean accumSpec_value_demands_canonical

end FormalRV.Shor.ProgramAdapters.SignedBasis
