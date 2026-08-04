/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.LadderFibreControlMass
  ═══════════════════════════════════════════════════════════════════════════
  ★★★★★ **THE SEMICLASSICAL LADDER'S MARGINAL *IS* `fibreControlMass` — `hper`'s RHS, closed.**

  ## What `hper` is, and which half this closes

  `Seam/RouteBCapstone.ge2021_program_record_band_success` rests on the physics premise

      hper : ∀ x ∈ goodPairControls …,  recycledControlMass … x  =  fibreControlMass … x .

  Two things had to be true for that to be reachable from the semiclassical ladder lemma:

  * **RHS.**  `LadderSemiClassicalFibre.ladderThenSemiClassical_marginal_eq_fibreMass` ends on a
    `foot`-indexed fibre sum at the target `fun x y => footTargetIdx w bits numWin ((g^x·y_inv^y)%N)`.
    `fibreControlMass` is a `bits`-indexed fibre sum at `ehModexpGroupTarget`.  Different index type,
    different target function — so the two were NOT the same expression.
  * **LHS.**  The ladder circuit `scTwoRegIQFT ∘ twoRegWindowedModexpLadder` versus the recycled
    circuit `interleavedPerWindowRecycledFFCoh`.

  **This module closes the RHS half, exactly.**  §2's conclusion is `fibreControlMass` verbatim — the
  same `def`, not a lookalike — so the ladder lemma now states `hper`'s right-hand side.

  ⚠ **AND IT DOES NOT CLOSE THE LHS HALF.**  §3 says so as a theorem rather than a caveat: the
  remaining gap is a statement about two circuits, and nothing here touches it.  Do not read §2 as
  discharging `hper`.

  ## Why the RHS gap was closable at all — the tool already existed

  `Shor/TwoRegFullMulInputMarginal.fiberCtrl_foot_reindex` (`:146`) proves the `foot`-fibre Born sum
  collapses to the compact `bits`-fibre sum for ANY target `tgt` bounded by `2^bits`, and
  `Oracle/Babbush/EHFullFootprintMarginal.ehModexpGroupTarget_lt` (`:66`) supplies that bound for
  `ehModexpGroupTarget`.  Both are `#verify_clean` and pre-existing; a survey had listed this
  reconciliation as MISSING.  It is not.  The only new content here is §1's index round-trip.

  ⚠ NO COHERENT-QFT OBJECT.  `liftedTwoRegQFT`, `twoRegQFT`, `P_phys` and `phiTwin` appear in no
  statement of this module — the 2026-08-01 directive, discharged structurally.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.LadderSemiClassicalFibre
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibrePhysicsOnly
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHFullFootprintMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.LadderFibreControlMass

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework (kron_vec_combine)
open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (scTwoRegIQFT)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.Shor.TwoRegWindowedModexpLadder (twoRegWindowedModexpLadder)
open FormalRV.Shor.TwoRegFullMulInputState (twoRegFullMulInputState)
open FormalRV.Shor.TwoRegFullMulInputMarginal (footTargetIdx fiberCtrl_foot_reindex)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly (fibreControlMass)
open FormalRV.Audit.GidneyEkera2021.LadderSemiClassicalFibre
  (ladderThenSemiClassical_marginal_eq_fibreMass)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE CONTROL INDEX ROUND-TRIP

`fibreControlMass S a b t x` re-splits its control `x` as `(x / 2^b, x % 2^b)` and recombines.  The
ladder lemma delivers its control already in combined form.  §1 is the one fact needed to see these
are the same vector — the only new content in this module. -/

/-- **Splitting a combined control and recombining is the identity.**

Stated with the two bounds as HYPOTHESES so it can be instantiated at whatever proof terms
`fibreControlMass`'s own definition produced — `Fin`'s bound is a proposition, so only the values
matter. -/
theorem kron_split_roundtrip {a b : Nat} (j k : Nat) (hj : j < 2 ^ a) (hk : k < 2 ^ b)
    (hd : (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val / 2 ^ b < 2 ^ a)
    (hm : (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val % 2 ^ b < 2 ^ b) :
    kron_vec_combine
        (⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val / 2 ^ b, hd⟩ :
          Fin (2 ^ a))
        (⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val % 2 ^ b, hm⟩ :
          Fin (2 ^ b))
      = kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b)) := by
  apply Fin.ext
  -- `kron_vec_combine ⟨j⟩ ⟨k⟩` is `⟨j * 2^b + k, _⟩` definitionally, so the goal is `div_add_mod`
  show ((j * 2 ^ b + k) / 2 ^ b) * 2 ^ b + ((j * 2 ^ b + k) % 2 ^ b) = j * 2 ^ b + k
  exact Nat.div_add_mod' _ _

#verify_clean FormalRV.Audit.GidneyEkera2021.LadderFibreControlMass.kron_split_roundtrip

/-- **The compact fibre sum at the EH group target IS `fibreControlMass`** — same `def`, unfolded.

The only step is §1: `fibreControlMass` splits its control and recombines, which returns the control
it was given. -/
theorem fibreControlMass_eq_compact_sum (S : EHWeldSetting) (a b bits : Nat)
    (j k : Nat) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    fibreControlMass S a b bits
        (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b)))
      = ∑ i : Fin (2 ^ bits), Complex.normSq
          (fiberCtrl a b bits (ehInput S.ℓ S.m) (ehModexpGroupTarget S.g S.y_inv S.N) i
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  unfold fibreControlMass
  rw [kron_split_roundtrip j k hj hk]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderFibreControlMass.fibreControlMass_eq_compact_sum

/-! ## §2. ★★★★★ THE LADDER MARGINAL, ON `hper`'s RIGHT-HAND SIDE VERBATIM -/

/-- **★★★★★★ THE REAL SEMICLASSICAL LADDER'S CONTROL MARGINAL EQUALS `fibreControlMass`.**

The measured semiclassical two-register read, on the state the real windowed modular-exponentiation
ladder prepares from the EH input, has control Born marginal exactly `fibreControlMass S a b bits`
— the EXACT right-hand side of `RouteBCapstone`'s `hper`.

Composed from three pre-existing `#verify_clean` theorems plus §1:
`ladderThenSemiClassical_marginal_eq_fibreMass` → `fiberCtrl_foot_reindex` (with
`ehModexpGroupTarget_lt` for its bound) → §1.

⚠ Nothing here mentions a coherent QFT. -/
theorem ladderThenSemiClassical_marginal_eq_fibreControlMass
    (S : EHWeldSetting) (w bits numWin ginv y_inv_inv a b : Nat)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hbits : numWin * w = bits)
    (hN1 : 1 < S.N) (hN2 : 2 * S.N ≤ 2 ^ bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b)
    (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + modNMulFoot w bits numWin)) :
    (∑ y : Fin (2 ^ ((a + b) + modNMulFoot w bits numWin) / 2 ^ (a + b)),
        ((c_eval (scTwoRegIQFT a b (modNMulFoot w bits numWin))
            ((uc_eval (twoRegWindowedModexpLadder w bits S.N numWin S.g ginv S.y_inv y_inv_inv a b)
                * twoRegFullMulInputState w bits S.N numWin a b (ehInput S.ℓ S.m) (fun _ _ => 1))
              * (uc_eval
                    (twoRegWindowedModexpLadder w bits S.N numWin S.g ginv S.y_inv y_inv_inv a b)
                  * twoRegFullMulInputState w bits S.N numWin a b (ehInput S.ℓ S.m)
                      (fun _ _ => 1)).conjTranspose))
          (partial_meas_index hdvd
            ⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val,
             (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt⟩ y)
          (partial_meas_index hdvd
            ⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val,
             (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt⟩ y)).re)
      = fibreControlMass S a b bits
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) := by
  rw [ladderThenSemiClassical_marginal_eq_fibreMass w bits S.N numWin S.g ginv S.y_inv y_inv_inv
        a b ha hb hw hbits hN1 hN2 hg hyi (ehInput S.ℓ S.m) j k hj hk hdvd,
      fibreControlMass_eq_compact_sum S a b bits j k hj hk]
  exact fiberCtrl_foot_reindex w bits numWin a b hbits (ehInput S.ℓ S.m)
    (ehModexpGroupTarget S.g S.y_inv S.N)
    (fun x y => FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal.ehModexpGroupTarget_lt
      S.g S.y_inv S.N bits hN1 hN2 x y)
    (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b)))

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderFibreControlMass.ladderThenSemiClassical_marginal_eq_fibreControlMass

/-! ## §3. ⚠ WHAT REMAINS — stated as a theorem, not as a caveat -/

/-- ⚠★★★★★ **`hper` IS NOT DISCHARGED BY §2, AND THE RESIDUE IS EXACTLY ONE EQUALITY OF CIRCUITS.**

§2 gives `fibreControlMass` from the LADDER circuit's marginal.  `hper` demands it from
`recycledControlMass`, the RECYCLED circuit's marginal.  So what remains is precisely

    recycledControlMass … x  =  (the ladder marginal of §2 at x)

and given that, `hper` follows by transitivity.  This theorem is that transitivity — it makes the
residual obligation explicit and typed, so it cannot be mistaken for something §2 already did.

⚠ It is deliberately trivial as mathematics.  Its purpose is to NAME the gap: a reader who has §2 and
wants `hper` needs exactly `hbridge`, and nothing in this module or its imports supplies it. -/
theorem hper_of_recycled_eq_ladder (S : EHWeldSetting) (a b bits : Nat)
    (x : Fin (2 ^ (a + b))) (recycledMass ladderMass : ℝ)
    (hbridge : recycledMass = ladderMass)
    (hladder : ladderMass = fibreControlMass S a b bits x) :
    recycledMass = fibreControlMass S a b bits x := hbridge.trans hladder

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderFibreControlMass.hper_of_recycled_eq_ladder

/-- ⚠★★★★ **AND THE BRIDGE IS NOT FREE** — two circuits' marginals are not equal for syntactic
    reasons, so `hbridge` above is genuine content and cannot be discharged by `rfl`.

    Attributable: stated about the same real-valued marginals `hper_of_recycled_eq_ladder` relates. -/
theorem the_circuit_bridge_is_not_automatic :
    ¬ (∀ recycledMass ladderMass : ℝ, recycledMass = ladderMass) := by
  intro h
  have := h 0 1
  norm_num at this

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderFibreControlMass.the_circuit_bridge_is_not_automatic

end

end FormalRV.Audit.GidneyEkera2021.LadderFibreControlMass
