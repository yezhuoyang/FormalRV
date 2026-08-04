import FormalRV.Shor.ProgramAdapters.SignedFactorList

/-!
# ★★★★★★ THE WELD POINT — the interface the REAL program can actually satisfy

## A design flaw, found before it was paid for

`SignedMaskedState.PreparesMaskedState` is

    uc_eval u * maskedInit = maskedFinal

i.e. it is about a UNITARY `u`.  But `gApproxModexp` contains measurements — 29 of its 41 gadgets do
(measured over `envD`) — so **no such `u` exists for the whole program**, and that interface could
never have welded to the real circuit.  Left alone it would have been discovered only at the very
last step, after everything below it was built to fit.

The repair is forced by `BranchAction`, and it is small: carry the branch's SCALE.

    PreparesMaskedStateUpTo A s   :=   A * maskedInit = s • maskedFinal

`s` is branch-uniform — a product of `1`s (blocks) and `√2/2`s (releases) — so it is a global
amplitude, never a relative phase.  That is exactly the physics: each measurement-outcome branch of
the real circuit carries its own amplitude, and the STATE inside the branch is the masked state.

`PreparesMaskedState` is the `s = 1` special case (`preparesMaskedState_iff_upTo_one`), so nothing
built on the old interface is orphaned — it welds in as the measurement-free case.

## The pre/post conditions, matched end to end

| stage | pre | post |
|---|---|---|
| circuit | `maskedInit` = uniform over `(e, s)` — `main.tex:466-473` | `s • maskedFinal` = `|ψ̃₁⟩` scaled |
| regroup | `maskedFinal` | `∑_v ∑_{e ∈ R(v)} c • |enc e v⟩` = `|ψ₂⟩` — `main.tex:532-538` |
| analysis | `|ψ₂⟩` | period finding (⚠ still blocked on P3, absent from the repo) |

The middle row is `maskedFinal_by_outcome`, already proved, and it is stated about `maskedFinal`
itself — so it consumes this module's output unchanged, at any scale.

## Non-vacuity is proved jointly, not per hypothesis

§3 exhibits ONE witness satisfying `BranchAction`, `hval` and `hclean` SIMULTANEOUSLY, at a gadget
that genuinely moves the value (`Gate.X 0` adding `1 mod 2` into a one-bit output register).  A
per-hypothesis satisfiability check would not rule out the bundle being jointly unsatisfiable —
which is the failure that cost this repo three build cycles once already.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1. THE BRANCH-AWARE INTERFACE -/

/-- **The interface the real program can satisfy.**  On a measurement-outcome branch with amplitude
`s`, the operator carries the uniform initial state to the masked state, scaled by `s`. -/
def PreparesMaskedStateUpTo {dim : Nat} (A : Square dim) (s : ℂ)
    (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (c : ℂ) : Prop :=
  A * maskedInit dim enc E W c = s • maskedFinal dim enc E W M V c

/-- **★★★★★★ THE WELD.**  A `BranchAction` that is value-correct and phase-clean on the support
prepares the masked state up to its branch amplitude.

The two hypotheses are the SAME `hval` and `hclean` as before — the interface changed, the
obligations did not. -/
theorem preparesMaskedStateUpTo_of_branch {dim : Nat} {A : Square dim} {s : ℂ} {m : SMap}
    (h : BranchAction A s m) (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (c : ℂ)
    (hval : ∀ p ∈ Finset.range E ×ˢ Finset.range W,
      m.pm (enc p.1 p.2) = enc p.1 ((p.2 + V p.1) % M))
    (hclean : PhaseCleanOn m.sg (Finset.range E ×ˢ Finset.range W) (fun p => enc p.1 p.2)) :
    PreparesMaskedStateUpTo A s enc E W M V c := by
  unfold PreparesMaskedStateUpTo maskedInit maskedFinal
  rw [branchAction_superposition_of_phaseClean h _ _ _ hclean, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [hval p hp, smul_smul]

/-- The old interface is the `s = 1` case, so everything built on it welds in here. -/
theorem preparesMaskedState_iff_upTo_one {dim : Nat} (u : BaseUCom dim)
    (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (c : ℂ) :
    PreparesMaskedState u enc E W M V c
      ↔ PreparesMaskedStateUpTo (uc_eval u) 1 enc E W M V c := by
  unfold PreparesMaskedState PreparesMaskedStateUpTo
  rw [one_smul]

/-! ## §2. THE POST-CONDITION, MATCHED TO THE NEXT STAGE

`maskedFinal_by_outcome` is stated about `maskedFinal` itself, so it consumes §1's output at ANY
scale without modification — which is the point of putting the scale on the outside. -/

/-- **★★★★★ THE CIRCUIT HALF, END TO END, ON A BRANCH.**

From the uniform initial state to `|ψ₂⟩`'s fibres: for every measured output value `v` the surviving
exponents are exactly the paper's `R(v)`, all with the SAME coefficient `s * c`. -/
theorem branch_reaches_psi2 {dim : Nat} {A : Square dim} {s : ℂ} {m : SMap}
    (h : BranchAction A s m) (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (c : ℂ)
    (hM : 0 < M) (hWM : W ≤ M)
    (hval : ∀ p ∈ Finset.range E ×ˢ Finset.range W,
      m.pm (enc p.1 p.2) = enc p.1 ((p.2 + V p.1) % M))
    (hclean : PhaseCleanOn m.sg (Finset.range E ×ˢ Finset.range W) (fun p => enc p.1 p.2)) :
    A * maskedInit dim enc E W c
      = s • ∑ v ∈ Finset.range M, ∑ e ∈ consistentSet E W M V v, c • f_to_vec dim (enc e v) := by
  rw [preparesMaskedStateUpTo_of_branch h enc E W M V c hval hclean,
    maskedFinal_by_outcome dim enc E W M V c hM hWM]

/-! ## §3. ★★★★★ JOINT NON-VACUITY — one witness for ALL THREE hypotheses at once

A per-hypothesis check would not rule out the bundle being jointly unsatisfiable.  This exhibits a
single instance satisfying `BranchAction`, `hval` and `hclean` simultaneously, at a gadget that
genuinely MOVES the value. -/

/-- The witness gadget: `Gate.X 0`, which adds `1 mod 2` into the one-bit output register `encBit`.
`hval_witness` (`SignedGateValue`) is exactly its value obligation, and it is not an identity. -/
theorem endToEnd_hypotheses_jointly_satisfiable (dim : Nat)
    (hwt : Gate.WellTyped dim (Gate.X 0)) (c : ℂ) :
    BranchAction (uc_eval (Gate.toUCom dim (Gate.X 0))) 1
        ⟨fun _ => false, Gate.applyNat (Gate.X 0)⟩
      ∧ (∀ p ∈ Finset.range 1 ×ˢ Finset.range 2,
          (⟨fun _ => false, Gate.applyNat (Gate.X 0)⟩ : SMap).pm (encBit p.1 p.2)
            = encBit p.1 ((p.2 + 1) % 2))
      ∧ PhaseCleanOn (⟨fun _ => false, Gate.applyNat (Gate.X 0)⟩ : SMap).sg
          (Finset.range 1 ×ˢ Finset.range 2) (fun p => encBit p.1 p.2)
      ∧ PreparesMaskedStateUpTo (uc_eval (Gate.toUCom dim (Gate.X 0))) 1 encBit 1 2 2
          (fun _ => 1) c := by
  refine ⟨branchAction_of_signed (signedBy_of_gate dim (Gate.X 0) hwt), hval_witness,
    fun _ _ => rfl, ?_⟩
  exact preparesMaskedStateUpTo_of_branch
    (branchAction_of_signed (signedBy_of_gate dim (Gate.X 0) hwt)) encBit 1 2 2 (fun _ => 1) c
    hval_witness (fun _ _ => rfl)

/-- …and the witness is NOT degenerate: the gadget really changes the output register, so the
conclusion above is not `maskedInit = maskedInit` in disguise. -/
theorem endToEnd_witness_moves_the_value :
    encBit 0 0 ≠ encBit 0 ((0 + 1) % 2) := by
  intro h
  have := congrFun h 0
  simp [encBit, update] at this

/-! ## §4. THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- **★ `hclean` IS LOAD-BEARING in the weld.**

Take the same shape but with a release's `−`-branch sign instead of `fun _ => false`: on a state
whose released wire is set, the sign fires, `PhaseCleanOn` fails, and
`preparesMaskedStateUpTo_of_branch` does not apply.  So the phase hypothesis is not decoration —
drop it and the weld breaks. -/
theorem endToEnd_hclean_is_load_bearing (j : Nat) (x : Nat → (Nat → Bool))
    (hx : (x 0) j = true) :
    ¬ PhaseCleanOn (releaseMap j true).sg (Finset.range 1 ×ˢ Finset.range 1)
        (fun _ => x 0) := by
  intro h
  have := h (0, 0) (by simp)
  simp [releaseMap, hx] at this

#verify_clean preparesMaskedStateUpTo_of_branch
#verify_clean preparesMaskedState_iff_upTo_one
#verify_clean branch_reaches_psi2
#verify_clean endToEnd_hypotheses_jointly_satisfiable
#verify_clean endToEnd_witness_moves_the_value
#verify_clean endToEnd_hclean_is_load_bearing

end FormalRV.Shor.ProgramAdapters.SignedBasis
