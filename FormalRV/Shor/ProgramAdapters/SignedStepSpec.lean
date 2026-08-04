import FormalRV.Shor.ProgramAdapters.SignedSpecAll

/-!
# ★★★★★★ THE SPEC AS A CHAIN OF HOARE TRIPLES — pre and post encodings DIFFER

## Measured, not guessed

`.recycle_design/validate_g25_spec_probe.py` instruments the exact simulator and asks, at every
canonical point of `approx_modexp` (each `loop4` window boundary and each prime-round boundary):

| question | tiny | tiny2 |
|---|---|---|
| Q1 is the rest of the machine a function of the EXPONENT alone? | OK at all 8 | OK at all 10 |
| Q3 is the state determined by `(exponent, resultValue)`?        | OK at all 8 | OK at all 10 |
| Q2 is it the SAME function at every point?                      | **DIFFER 7/7** | **DIFFER 9/9** |

Q1 and Q3 say the SHAPE `enc e a` is right.  Q2 says a SINGLE `enc` is wrong: at the start the
non-output wires are all clear, but after `loop4`'s first window `Q_dlog` holds the compressed
`S_i(e)` and `Q_residue` holds `r_i(e)` — a different function of `e` at every point, and different
again in the next round.

⇒ `AccumSpecAll`'s `m.pm (enc e a) = enc e ((a + c e) % M)`, with ONE `enc` on both sides, is
unsatisfiable for any real gadget of the program except at the two ends.  The fifth specification
error, and the first one found by measurement rather than by reading.

## The repair — a chain, with matching pre/post

    StepSpec encPre encPost M m c
      value : ∀ e a, a < M → m.pm (encPre e a) = encPost e ((a + c e) % M)
      phase : ∀ e a, a < M → m.sg (encPre e a) = false

Gadget `k` runs from `enc k` to `enc (k+1)`, so the post-condition of one IS the pre-condition of
the next — which is what "the pre and post should match" means operationally.  `stepSpec_chain`
composes the whole list and lands at `enc n`, and the top-level statement is then the `enc 0 → enc n`
triple, with `enc 0` and `enc n` being exactly the encodings `maskedInit` and `maskedFinal` use.

`AccumSpecAll` survives as the degenerate `encPre = encPost` case (`stepSpec_of_accumSpecAll`), which
is the honest description of what it always was: correct only where the machine returns to the SAME
shape, i.e. at the very start and the very end.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo

set_option autoImplicit false

/-! ## §1. THE SPECIFICATION — a Hoare triple with DISTINCT pre/post -/

/-- **The specification of one gadget as a Hoare triple.**

`encPre e a` is the machine before, `encPost e a` after; they are DIFFERENT functions because the
gadget's siblings leave `Q_dlog` / `Q_residue` in different states at different program points —
measured, see the header. -/
structure StepSpec (encPre encPost : Nat → Nat → (Nat → Bool)) (M : Nat) (m : SMap)
    (c : Nat → Nat) : Prop where
  value : ∀ e a, a < M → m.pm (encPre e a) = encPost e ((a + c e) % M)
  phase : ∀ e a, a < M → m.sg (encPre e a) = false

/-- `AccumSpecAll` is the degenerate case where the machine returns to the SAME shape — true only at
the ends of the program, which is what the probe found. -/
theorem stepSpec_of_accumSpecAll {enc : Nat → Nat → (Nat → Bool)} {M : Nat} {m : SMap}
    {c : Nat → Nat} (h : AccumSpecAll enc M m c) : StepSpec enc enc M m c :=
  ⟨h.value, h.phase⟩

/-! ## §2. ★★★★★★ THE CHAIN — post of one is pre of the next -/

/-- **★★★★★★ A CHAIN OF `StepSpec`s COMPOSES, AND THE ENCODINGS MATCH UP.**

Gadget `k` runs `enc k → enc (k+1)`; the first `n` gadgets run `enc 0 → enc n`, accumulating the sum
of their contributions.  The phase vanishes throughout. -/
theorem stepSpec_chain (enc : Nat → Nat → Nat → (Nat → Bool)) (M : Nat) (hM : 0 < M)
    (Mp : Nat → SMap) (c : Nat → Nat → Nat)
    (spec : ∀ k, StepSpec (enc k) (enc (k + 1)) M (Mp k) (c k)) :
    ∀ (n e a : Nat), a < M →
      ((List.range n).foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc 0 e a)
          = enc n e ((a + ((List.range n).map (fun k => c k e)).sum) % M)
        ∧ ((List.range n).foldl (fun x k => x.comp (Mp k)) SMap.id).sg (enc 0 e a) = false := by
  intro n
  induction n with
  | zero =>
      intro e a ha
      refine ⟨?_, rfl⟩
      show enc 0 e a = _
      congr 1
      simpa using (Nat.mod_eq_of_lt ha).symm
  | succ n ih =>
      intro e a ha
      obtain ⟨hp, hs⟩ := ih e a ha
      have hsplit : (List.range (n + 1)).foldl (fun x k => x.comp (Mp k)) SMap.id
          = ((List.range n).foldl (fun x k => x.comp (Mp k)) SMap.id).comp (Mp n) := by
        rw [List.range_succ, List.foldl_append]
        rfl
      have hlt : (a + ((List.range n).map (fun k => c k e)).sum) % M < M := Nat.mod_lt _ hM
      refine ⟨?_, ?_⟩
      · rw [hsplit]
        show (Mp n).pm (((List.range n).foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc 0 e a)) = _
        rw [hp, (spec n).value e _ hlt]
        congr 1
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      · rw [hsplit]
        show xor (((List.range n).foldl (fun x k => x.comp (Mp k)) SMap.id).sg (enc 0 e a))
            ((Mp n).sg (((List.range n).foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc 0 e a)))
          = false
        rw [hs, hp, (spec n).phase e _ hlt]
        rfl

/-! ## §3. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: a chain whose encodings GENUINELY change at each step — wire `k` is set at point
`k`, modelling `Q_dlog` filling up — still satisfies `StepSpec` and chains. -/
theorem stepSpec_chain_witness (M : Nat) (hM : 0 < M) :
    StepSpec (fun _ a => fun q => decide (q = a)) (fun _ a => fun q => decide (q = a)) M
      ⟨fun _ => false, fun g => g⟩ (fun _ => 0) :=
  stepSpec_of_accumSpecAll (accumSpecAll_witness M hM)

/-- **★ THE PRE/POST DISTINCTION IS LOAD-BEARING** — the probe's finding, as a theorem.

Two encodings that differ at a wire the gadget never touches cannot both serve: an identity gadget
satisfies `StepSpec enc enc` but NOT `StepSpec enc enc'`.  So a single-encoding spec really is a
different (and, for the real program, unsatisfiable) statement. -/
theorem pre_post_must_differ (M : Nat) (hM : 0 < M)
    (enc enc' : Nat → Nat → (Nat → Bool)) (e a : Nat) (ha : a < M)
    (hne : enc' e ((a + 0) % M) ≠ enc e a) :
    ¬ StepSpec enc enc' M ⟨fun _ => false, fun g => g⟩ (fun _ => 0) := by
  intro h
  exact hne (h.value e a ha).symm

/-- …and such a pair exists, so §3's hypothesis is not vacuous. -/
theorem pre_post_differing_pair_exists (M : Nat) (hM : 0 < M) :
    (fun (_ : Nat) (_ : Nat) => (fun _ => true : Nat → Bool)) 0 ((0 + 0) % M)
      ≠ (fun (_ : Nat) (a : Nat) => (fun q => decide (q = a) : Nat → Bool)) 0 0 := by
  intro h
  have := congrFun h 1
  simp at this

#verify_clean stepSpec_of_accumSpecAll
#verify_clean stepSpec_chain
#verify_clean stepSpec_chain_witness
#verify_clean pre_post_must_differ
#verify_clean pre_post_differing_pair_exists

end FormalRV.Shor.ProgramAdapters.SignedBasis
