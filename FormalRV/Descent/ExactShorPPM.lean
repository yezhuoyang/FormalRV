/-
  FormalRV.Descent.ExactShorPPM
  ─────────────────────────────
  **ONE OBJECT THAT IS BOTH A `PPMProg` AND EXACT: the whole Shor/QPE program compiled to PPM
  with the UNBANDED inverse QFT.**

  Two previous rounds ended with two DIFFERENT objects:

  * `Descent/ShorCapstone.shorPPM` — a genuine `PPMProg`, well-formed and semantically
    characterised, but its stage-3 inverse QFT is `aqft2Rots` (BANDED, cutoff 2), so it carries an
    approximation budget and cannot reach `κ/(log₂N)⁴` with no error term.
  * `Descent/WholeProgramExact.exactPPMShor_succeeds_relaxed` — the EXACT rotation-level inverse
    QFT `ExactQFTInPPM.exactIQFTRots m` and the ε = 0 success bound, but no `PPMProg` anywhere:
    `ToPPM/Lowering.lean:91 lowerRot` had no arm above depth 3.

  `Descent/LowerRotN.lean` supplied the missing arm (the adaptive teleport CASCADE, exact at every
  depth, one `PPMProg`).  This module supplies the two things that were still missing:

    1. **`lowerFlatN`** — the SEQUENCING of a whole `List RotN` (`LowerRotN` lowers ONE rotation),
       with its well-formedness and its per-branch denotation theorem (§4–§6).
    2. **`exactShorPPM`** — `ShorCapstone.shorPPM` with `aqft2Rots` replaced by `exactIQFTRots`,
       a genuine parametric `PPMProg`, well-formed at every width, whose per-branch denotation is
       the QPE closed form with the EXACT inverse-QFT factor and NO band and NO ε (§7–§9).

  ## §A. WHAT IS PROVED, and in what shape

  | § | theorem | content |
  |---|---------|---------|
  | 1 | `lowerFlatN`, `lowerFlatN_wfFrom` | the sequencing layer, and parametric `wf` with nothing `decide`d |
  | 3 | `denoteSeq_tensorHigh` | the extended IR acts on the innermost factor — "the stage touches only the low wires", as a theorem |
  | 4 | `cascTail_flat_denote` | the cascade *followed by a continuation* — the induction that lets a deep rotation be SEQUENCED |
  | 5 | `lowerFlatN_denote` | ★ every `List RotN` lowers semantics-preservingly, at EVERY depth |
  | 6–7 | `exactQpeRotsN`, `exactShorPPM`, `exactShorPPM_wf` | ★ the parametric program and its well-formedness |
  | 8 | `exactShorProgram_compiles_and_realizes_exactly` | ★★★ the per-branch capstone, `denoteSeq n (exactIQFTRots (k+1))` literal |
  | 9 | `exactShorPPM_wf_exact_conj_bound` | wf + exact denotation of the `PPMProg`, CONJOINED (not derived) with the operator-level bound |
  | 10 | `exactShorPPM_witness_at_15` | ★★ the hypothesis-free `N = 15, m = 8, bits = 5` witness |
  | 11 | `exactShorPPM_magic_is_not_all_T`, `exact_stage_is_exact_but_not_cliffordT` | ★ the honest resource note |

  ## §B. ⚠ HONEST SCOPE — read this before citing anything here

  1. **PER-BRANCH, NOT BORN.**  Every denotation theorem is `progDenote … ω …`, the branch operator
     for ONE outcome function.  There is no sum over `ω`, no norm, no probability.  The success
     bound of §9 is the repo's own analytic result about the *unitary* program; §9 does NOT derive
     it from the `PPMProg`'s branch operators.
  2. **★ THE ONE JOINT THAT IS SYNTACTIC, NOT SEMANTIC.**  §8 characterises the `PPMProg` at the
     FULL register width `n`, so its inverse-QFT factor is `denoteSeq n (exactIQFTRots (k+1))`.
     §9's bound (inherited from `WholeProgramExact`) is about `denoteSeq (k+1) (exactIQFTRots (k+1))`
     — the SAME rotation list at ITS OWN width.  The two are joined by the fact that
     `exactShorPPM` lowers *that list* (`exactShorPPM_qft_segment`, `rfl`) and by
     `denoteSeq_tensorHigh` (§3: the stage acts only on the low wires).  What is **NOT** proved
     here is the `kronSq` width-transport in the `Framework` (MSB-first) convention — that is the
     `Descent/Dictionary` MSB/LSB bridge, and it is a NAMED GAP, not a step that was skipped.
     So §9 is a CONJUNCTION whose two halves share a syntactic object; it is not an implication
     from the program's branch operators to the probability.
  3. **THE BIT-REVERSAL SWAP CASCADE IS STILL A PERMUTATION MATRIX**, not a rotation — inherited
     verbatim from `ExactQFTInPPM` §C.  `exactIQFTRots m` is the countdown half of
     `real_QFTinv_layer`; the leading `bit_reversal_swaps m` is the `revPerm m` factor.
  4. **★ EXPRESSIBILITY IS EXACT AND FREE; FAULT TOLERANCE IS PRICED.**  The depth-`e` blocks for
     `e ≥ 4` consume magic states `|m_{π/2^e}⟩` that are **NOT T states**.  `Resource.countMagicT`
     counts `useT` occurrences only, and `lowerRotN` (honestly) emits `useT` only for the terminal
     `π/8` block — so `countMagicT (exactShorPPM …)` is a TRUE T-count and therefore an
     UNDER-COUNT of the total magic consumption.  §11 states this, quantifies the deficit
     (`deepMagicCount`), and connects it to
     `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`, which is exactly why those states
     cannot be T states.  **Nothing here makes the exact QFT cheap.**
  5. **`hk` (axes are `Z`/`X`-only)** is inherited from the T-block (`TBlock.lean:66`) through
     `LowerRotN`.  §7 discharges it for the exact QPE ladder (`kinds_exactQpe`).
  6. **The oracle is a `Gate` parameter**, exactly as in `ShorCapstone`: this module does not
     re-derive the stage-2 compilation and inherits `ShorCapstone` §D.6's named gap unchanged.
  7. **This is a leaf.**  Not added to `FormalRV.lean`; anyone wiring it must wire
     `AngleDepth → RotN → ExactQFTInPPM → LowerRotN → ExactShorPPM` together.

  ## §C. REUSE (file:line)

  `LowerRotN.lean:207,187,196` `lowerRotN`/`rotAncN`/`rotSlotsN`; `:496` `lowerRotN_wf`;
  `:1173` `lowerRotN_denote_deep`; `:1051` `cascTail_denote`; `:698` `headBlock_denote`;
  `:778,791,824,842` the four conditional-block lemmas; `:883,888,931,941` `tTheta`/`tAmps`/
  `tailScal`/`tailOut`; `:361,371` `condBlock_low`/`headBlock_low`; `:440` `lowerRotN_magicT`.
  `Induction.lean:30,37,84,115,133,190,219,228,237,242,263,276,287,330` the whole preservation
  layer, `lowerFlat_denote` INCLUDED (the depth-≤3 arms of §6 are its four arms, re-run at `RotN`).
  `RotStep.lean:54,61,70,149,225` `ancInAmp`/`ancOutAmp`/`rotScalar`/`lowerRot_denote_eighth`/
  `lowerRot_denote_quarter`.  `ExactQFTInPPM.lean:170,551,562,629,664` the exact IQFT and its
  depth.  `WholeProgramExact.lean:325,358` the ε = 0 success bound and its `N = 15` witness.
  `MeasureStage.lean:201,274` `wf_append_sweep`/`progDenote_append_sweep_mulVec` (both GENERIC in
  the prefix program — reused, not re-proved).  `ShorCapstone.lean:305,388,457` the three
  side-condition helpers `isEmpty_eq_false_of_ne`/`hLayerRots_forall`/`gateRots_ne` (its
  `RotOK`, `:275`, is the shape `RotOKN` mirrors).  `QPEBounds.lean:39,96` `hGate_bnd`/`hLayer_bnd`.
  `GadgetLowering.lean:29,75,165` `kinds_hGate`/`gateRots_kinds`/`kinds_hLayer`.
  `DepthPrice.lean:283,299` `isDeep`/`deepCount` — the price ledger, reused not re-invented.
  `ExactSynthesisImpossible.lean:466` `QFTinv_not_exactly_cliffordT`.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.  Every theorem is `#verify_clean`-gated.
-/
import FormalRV.Descent.LowerRotN
import FormalRV.Descent.ExactQFTInPPM
import FormalRV.Descent.WholeProgramExact
import FormalRV.Descent.ShorCapstone
import FormalRV.Descent.DepthPrice
import FormalRV.Descent.ExactSynthesisImpossible
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.ExactShorPPM

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.BQCode
open FormalRV.Resource
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denote denoteSeq denoteSeq_append denoteSeq_ofRot_map denote_ofRot)
open FormalRV.Descent.ExactQFTInPPM
open Matrix

/-! ## §1. THE SEQUENCING LAYER — `lowerFlatN` and its bookkeeping.

`LowerRotN` lowers ONE `RotN`.  Everything in this section is the `List RotN` analogue of
`Lowering.lean:107 lowerFlat` and `Induction.lean:219,228,237` (`ancAmps`, `ancOutAmps`,
`branchScalar`), with the per-rotation tables split off so that the depth-`≤ 3` entries are
LITERALLY the existing ones (`ancInAmp`, `ancOutAmp`, `rotScalar`) and only the depth-`≥ 4`
entries are new (`LowerRotN`'s `tAmps`, `tailOut`, `tailScal`). -/

/-- The magic-ancilla INPUT amplitudes one extended rotation consumes.  Depth `2`/`3` are the
repo's own `ancInAmp` (`RotStep.lean:54`); depth `e ≥ 4` is the shared `|0⟩` FLAG (the `0`) followed
by the cascade's `e − 2` magic states, deepest first (`LowerRotN.tAmps`). -/
noncomputable def rotAmpsN (r : RotN) : List ℂ :=
  match r.angle.exp with
  | 0 => []
  | 1 => []
  | 2 => [ancInAmp (⟨r.neg, RAngle.piQuarter, r.axis⟩ : Rot)]
  | 3 => [ancInAmp (⟨r.neg, RAngle.piEighth, r.axis⟩ : Rot)]
  | (k + 4) => 0 :: tAmps r.neg (k + 2)

/-- The COLLAPSED magic-ancilla amplitudes, branch by branch. -/
noncomputable def rotOutAmpsN (ω : Nat → Bool) (r : RotN) (c : Nat) : List ℂ :=
  match r.angle.exp with
  | 0 => []
  | 1 => []
  | 2 => [ancOutAmp (⟨r.neg, RAngle.piQuarter, r.axis⟩ : Rot) (ω c) (ω (c + 1))]
  | 3 => [ancOutAmp (⟨r.neg, RAngle.piEighth, r.axis⟩ : Rot) (ω c) (ω (c + 1))]
  | (k + 4) => 0 :: tailOut r.neg ω (k + 2) c true

/-- The branch scalar of ONE extended rotation.  Depth `≤ 3` is the repo's `rotScalar`
(`RotStep.lean:70`), read off at the corresponding `RAngle`; depth `≥ 4` is the cascade's
`tailScal`. -/
noncomputable def rotScalN (ω : Nat → Bool) (r : RotN) (c : Nat) : ℂ :=
  match r.angle.exp with
  | 0 => rotScalar (⟨r.neg, RAngle.pi, r.axis⟩ : Rot) (ω c) (ω (c + 1))
  | 1 => rotScalar (⟨r.neg, RAngle.piHalf, r.axis⟩ : Rot) (ω c) (ω (c + 1))
  | 2 => rotScalar (⟨r.neg, RAngle.piQuarter, r.axis⟩ : Rot) (ω c) (ω (c + 1))
  | 3 => rotScalar (⟨r.neg, RAngle.piEighth, r.axis⟩ : Rot) (ω c) (ω (c + 1))
  | (k + 4) => tailScal r.neg ω (k + 2) c true

/-- **THE SEQUENCING.**  Exactly `Lowering.lean:107 lowerFlat` with `lowerRot`/`rotAnc`/`rotSlots`
replaced by their depth-parametric extensions. -/
def lowerFlatN (a c : Nat) : List RotN → PPMProg
  | []      => []
  | r :: rs => lowerRotN a c r ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rs

/-- The whole list's input ancilla amplitudes, in allocation order. -/
noncomputable def ancAmpsN : List RotN → List ℂ
  | []      => []
  | r :: rs => rotAmpsN r ++ ancAmpsN rs

/-- The whole list's collapsed ancilla amplitudes. -/
noncomputable def ancOutAmpsN (ω : Nat → Bool) : List RotN → Nat → List ℂ
  | [],      _ => []
  | r :: rs, c => rotOutAmpsN ω r c ++ ancOutAmpsN ω rs (c + rotSlotsN r)

/-- The whole list's branch scalar. -/
noncomputable def branchScalarN (ω : Nat → Bool) : List RotN → Nat → ℂ
  | [],      _ => 1
  | r :: rs, c => rotScalN ω r c * branchScalarN ω rs (c + rotSlotsN r)

/-! ### §1.1 The conservative-extension checks.

`LowerRotN.lowerRotN_ofRot` says the ONE-rotation lowering agrees with `lowerRot` on the image of
`ofRot`.  The three lemmas below lift that to the whole sequencing layer, so `lowerFlatN` is the
existing compiler on existing input and nothing about `ShorCapstone` changes. -/

theorem lowerFlatN_ofRot_map (a c : Nat) :
    ∀ (rs : List Rot), lowerFlatN a c (rs.map ofRot) = lowerFlat a c rs
  | []      => rfl
  | r :: rs => by
      show lowerRotN a c (ofRot r)
          ++ lowerFlatN (a + rotAncN (ofRot r)) (c + rotSlotsN (ofRot r)) (rs.map ofRot) = _
      rw [lowerRotN_ofRot, rotAncN_ofRot, rotSlotsN_ofRot, lowerFlatN_ofRot_map]
      rfl

theorem ancAmpsN_ofRot_map :
    ∀ (rs : List Rot), ancAmpsN (rs.map ofRot) = ancAmps rs
  | []      => rfl
  | r :: rs => by
      obtain ⟨neg, ang, ax⟩ := r
      show rotAmpsN (ofRot ⟨neg, ang, ax⟩) ++ ancAmpsN (rs.map ofRot) = _
      rw [ancAmpsN_ofRot_map rs]
      cases ang <;> rfl

theorem branchScalarN_ofRot_map (ω : Nat → Bool) :
    ∀ (rs : List Rot) (c : Nat), branchScalarN ω (rs.map ofRot) c = branchScalar ω rs c
  | [],      _ => rfl
  | r :: rs, c => by
      obtain ⟨neg, ang, ax⟩ := r
      show rotScalN ω (ofRot ⟨neg, ang, ax⟩) c
          * branchScalarN ω (rs.map ofRot) (c + rotSlotsN (ofRot ⟨neg, ang, ax⟩)) = _
      rw [rotSlotsN_ofRot, branchScalarN_ofRot_map ω rs]
      cases ang <;> cases neg <;> rfl

/-! ### §1.2 Slot and magic bookkeeping. -/

theorem lowerFlatN_cwidth (a c : Nat) :
    ∀ (rs : List RotN), PPMProg.cwidth (lowerFlatN a c rs) = (rs.map rotSlotsN).sum
  | []      => rfl
  | r :: rs => by
      show PPMProg.cwidth (lowerRotN a c r
          ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [PPMProg.cwidth_append, lowerRotN_cwidth, lowerFlatN_cwidth]
      rfl

/-- **THE T-COUNT IS HONEST**: one `useT` per rotation of depth `≥ 3`, at EVERY depth — the deeper
magic states are NOT counted here, on purpose (§B.4, and `LowerRotN`'s own scope note). -/
theorem lowerFlatN_magicT (a c : Nat) :
    ∀ (rs : List RotN),
      countMagicT (lowerFlatN a c rs) = rs.countP (fun r => decide (3 ≤ r.angle.exp))
  | []      => rfl
  | r :: rs => by
      show countMagicT (lowerRotN a c r
          ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [countMagicT_append, lowerRotN_magicT, lowerFlatN_magicT,
          List.countP_cons]
      by_cases h : 3 ≤ r.angle.exp <;> simp only [h, if_true, if_false, decide_true,
        decide_false, Bool.false_eq_true] <;> omega

/-! ### §1.3 Well-formedness, parametric in the depth. -/

/-- The per-rotation obligation, the `RotN` twin of `ShorCapstone.RotOK` (`ShorCapstone.lean:275`). -/
def RotOKN (a : Nat) (r : RotN) : Prop :=
  sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ a ∧ r.axis ≠ []

theorem RotOKN.mono {a b : Nat} {r : RotN} (h : RotOKN a r) (hab : a ≤ b) : RotOKN b r :=
  ⟨h.1, Nat.le_trans h.2.1 hab, h.2.2⟩

/-- **★ THE LOWERED SEQUENCE IS A WELL-FORMED `PPMProg`, AT EVERY DEPTH.**  Slots bind
sequentially, every selector and correction reads an already-bound slot, every emitted Pauli
product is canonical and nonempty.  Proved by induction on the list and (inside `lowerRotN_wf`) on
the depth — nothing is `decide`d. -/
theorem lowerFlatN_wfFrom :
    ∀ (rs : List RotN) (a c : Nat), (∀ r ∈ rs, RotOKN a r) →
      PPMProg.wfFrom c (lowerFlatN a c rs) = true
  | [],      _, _, _ => rfl
  | r :: rs, a, c, h => by
      obtain ⟨hs, hw, hne⟩ := h r (List.mem_cons_self ..)
      show PPMProg.wfFrom c (lowerRotN a c r
          ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rs) = true
      rw [PPMProg.wfFrom_append, lowerRotN_cwidth,
          lowerRotN_wf a c r hs (FormalRV.Descent.ShorCapstone.isEmpty_eq_false_of_ne hne) hw,
          lowerFlatN_wfFrom rs (a + rotAncN r) (c + rotSlotsN r)
            (fun r' hr' => (h r' (List.mem_cons_of_mem _ hr')).mono (Nat.le_add_right _ _)),
          Bool.and_self]

theorem lowerFlatN_wf (rs : List RotN) (a : Nat) (h : ∀ r ∈ rs, RotOKN a r) :
    PPMProg.wf (lowerFlatN a 0 rs) = true :=
  lowerFlatN_wfFrom rs a 0 h

/-! ## §2. NUMERIC VALIDATION — structure first, with negative controls.

Per the standing rule.  `lowerFlat`/`lowerFlatN` are not tail-recursive, so the guards run on the
small exact ladders (`exactIQFTRots 2 … 4`), which is exactly where the depth threshold sits
(`ExactQFTInPPM` §1: `m ≤ 2` stays inside the four-angle IR, `m ≥ 3` does not). -/

/-- A demo QPE-shaped list: H layer on 3 wires, a tiny Toffoli-class oracle, exact IQFT on 3. -/
private def demoRots : List RotN :=
  (hLayerRots 3).map ofRot ++ ((gateRots (.seq (.CCX 3 4 5) (.CX 3 4))).map ofRot
    ++ exactIQFTRots 3)

-- the lowered demo is a well-formed PPM program, and it is NOT the banded one
#guard PPMProg.wf (lowerFlatN 6 0 demoRots) = true
#guard PPMProg.wf (lowerFlatN 6 0 ((hLayerRots 3).map ofRot
        ++ ((gateRots (.seq (.CCX 3 4 5) (.CX 3 4))).map ofRot ++ (aqft2Rots 3).map ofRot))) = true
-- the EXACT ladder is strictly DEEPER than the banded one at `m = 3`
#guard (exactIQFTRots 3).length == 18
#guard (aqft2Rots 3).length == 24
#guard magicDepth (exactIQFTRots 3) == 4
#guard magicDepth ((aqft2Rots 3).map ofRot) == 3
-- ⚠ HONEST: the LISTS are not comparable by length or by slot count, because `aqft2Rots` also
-- carries the bit-reversal SWAP cascade that `exactIQFTRots` leaves outside as `revPerm`
-- (`ExactQFTInPPM` §C).  The banded list is LONGER (24 vs 18) and its lowering binds MORE slots
-- (48 vs 42).  What separates them is the DEPTH and the deep-rotation count, below.
#guard PPMProg.cwidth (lowerFlatN 6 0 (exactIQFTRots 3)) == 42
#guard PPMProg.cwidth (lowerFlatN 6 0 ((aqft2Rots 3).map ofRot)) == 48
-- NEGATIVE CONTROL: at `m = 2` the exact and banded ladders have the SAME depth, so the depth
-- separation is a threshold and not an artefact of the two objects differing everywhere.
#guard magicDepth (exactIQFTRots 2) == 3
#guard magicDepth ((aqft2Rots 2).map ofRot) == 3
-- the conservative-extension check, on actual programs
#guard lowerFlatN 6 0 ((aqft2Rots 3).map ofRot) == lowerFlat 6 0 (aqft2Rots 3)
#guard lowerFlatN 6 0 ((hLayerRots 3).map ofRot) == lowerFlat 6 0 (hLayerRots 3)
-- NEGATIVE CONTROL on that check: the exact ladder is NOT in the image of `lowerFlat`
#guard (toRots? (exactIQFTRots 3)).isSome == false
#guard (toRots? ((aqft2Rots 3).map ofRot)).isSome == true
-- slot bookkeeping closed form
#guard PPMProg.cwidth (lowerFlatN 6 0 demoRots) == ((demoRots.map rotSlotsN).sum)
-- honest T-count: one `useT` per depth-≥3 rotation, and the deep ones are NOT T states
#guard countMagicT (lowerFlatN 6 0 (exactIQFTRots 3))
        == (exactIQFTRots 3).countP (fun r => decide (3 ≤ r.angle.exp))
#guard (exactIQFTRots 3).countP (fun r => decide (4 ≤ r.angle.exp)) == 3
#guard (exactIQFTRots 4).countP (fun r => decide (4 ≤ r.angle.exp)) == 9
#guard ((aqft2Rots 3).map ofRot).countP (fun r => decide (4 ≤ r.angle.exp)) == 0

/-! ## §3. THE ROTATION LAYER'S SEMANTICS PASSES THROUGH AN ANCILLA SPLIT.

`Induction.lean:190 seqDenote_tensorHigh` is this statement for `List Rot`.  The extended IR needs
it too — a rotation sequence supported on the low wires acts on the innermost tensor factor — and
it is the one place where "the exact inverse-QFT stage touches only the phase register" is a
THEOREM rather than a remark (§B.2). -/

theorem denoteSeq_tensorHigh (n : Nat) :
    ∀ (rs : List RotN),
      (∀ r ∈ rs, sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ n) →
      ∀ (α β : ℂ) (ψ : Fin (2 ^ n) → ℂ),
        (denoteSeq (n + 1) rs).mulVec (tensorHigh n α β ψ)
          = tensorHigh n α β ((denoteSeq n rs).mulVec ψ)
  | [], _, α, β, ψ => by
      show (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ).mulVec _ = _
      rw [Matrix.one_mulVec]
      show _ = tensorHigh n α β ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).mulVec ψ)
      rw [Matrix.one_mulVec]
  | r :: rs, hyp, α, β, ψ => by
      show (denoteSeq (n + 1) rs * denote (n + 1) r).mulVec _ = _
      rw [← Matrix.mulVec_mulVec,
          show denote (n + 1) r = rotOf r.theta (axisMat (n + 1) r.axis) from rfl,
          rotOf_mulVec_tensorHigh n r.theta r.axis
            (hyp r List.mem_cons_self).1 (hyp r List.mem_cons_self).2 α β ψ,
          denoteSeq_tensorHigh n rs
            (fun s hs => hyp s (List.mem_cons_of_mem _ hs)) α β _]
      show _ = tensorHigh n α β ((denoteSeq n rs * denote n r).mulVec ψ)
      rw [← Matrix.mulVec_mulVec]
      rfl

/-! ### §3.1 The depth-`≤ 3` view: `RotN.denote` at the four old angles. -/

theorem denote_exp_zero (m : Nat) (neg : Bool) (ax : PauliProduct) :
    denote m (⟨neg, ⟨0⟩, ax⟩ : RotN) = Rot.denote m (⟨neg, RAngle.pi, ax⟩ : Rot) :=
  denote_ofRot m (⟨neg, RAngle.pi, ax⟩ : Rot)

theorem denote_exp_one (m : Nat) (neg : Bool) (ax : PauliProduct) :
    denote m (⟨neg, ⟨1⟩, ax⟩ : RotN) = Rot.denote m (⟨neg, RAngle.piHalf, ax⟩ : Rot) :=
  denote_ofRot m (⟨neg, RAngle.piHalf, ax⟩ : Rot)

theorem denote_exp_two (m : Nat) (neg : Bool) (ax : PauliProduct) :
    denote m (⟨neg, ⟨2⟩, ax⟩ : RotN) = Rot.denote m (⟨neg, RAngle.piQuarter, ax⟩ : Rot) :=
  denote_ofRot m (⟨neg, RAngle.piQuarter, ax⟩ : Rot)

theorem denote_exp_three (m : Nat) (neg : Bool) (ax : PauliProduct) :
    denote m (⟨neg, ⟨3⟩, ax⟩ : RotN) = Rot.denote m (⟨neg, RAngle.piEighth, ax⟩ : Rot) :=
  denote_ofRot m (⟨neg, RAngle.piEighth, ax⟩ : Rot)

/-! ## §4. ★ THE CASCADE, FOLLOWED BY A CONTINUATION.

This is the one genuinely new induction the sequencing layer needs, and the reason `lowerFlatN`
was not a five-line corollary of `LowerRotN`.

`stateOver` (`Induction.lean:37`) is indexed by `ampsWidth m skel`, which recurses ONE ancilla at a
time.  A depth-`≤ 3` rotation allocates at most ONE ancilla, so `lowerFlat_denote`'s induction
descends one definitional step per rotation and the tail's induction hypothesis applies directly.
A depth-`e` rotation allocates `e − 1` ancillas — a SYMBOLIC number — so there is no definitional
descent to the width at which the tail runs, and `ampsWidth m (as ++ bs) = ampsWidth (ampsWidth m as) bs`
is only PROPOSITIONAL, hence unusable as a rewrite inside the dependent index.

The fix: do the descent inside the CASCADE's own induction, carrying the continuation as a
hypothesis at a FIXED final width `W` together with the equation `n + k = W`.  Every step of the
cascade peels exactly one ancilla (`tAmps neg (k+2) ++ S ≡ amp :: (tAmps neg (k+1) ++ S)`,
definitional), `n` grows by one, `k` drops by one, and `W` never moves — so no cast is ever
needed.  `LowerRotN.cascTail_denote` is the `rs = []` shape of this; the proof below is its
induction with the tail's program threaded through. -/

theorem cascTail_flat_denote
    (neg : Bool) (P : PauliProduct) (hs : sortedStrict P = true)
    (hkk : ∀ f ∈ P, f.kind = PKind.z ∨ f.kind = PKind.x)
    (g : Nat) (hwg : PauliProduct.width P ≤ g)
    (ω : Nat → Bool) (W : Nat) (rs : List RotN)
    (hrs : ∀ r ∈ rs, sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ g)
    (hQ : ∀ (o : List Bool) (χ : Fin (2 ^ W) → ℂ),
        (progDenote (ampsWidth W (ancAmpsN rs)) ω o (lowerFlatN W o.length rs)).mulVec
            (stateOver (ancAmpsN rs) (ancAmpsN rs) W χ)
          = branchScalarN ω rs o.length
              • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs o.length) W
                  ((denoteSeq W rs).mulVec χ)) :
    ∀ (k n : Nat), g < n → n + k = W →
      ∀ (Φ : Fin (2 ^ n) → ℂ), (axisMat n [(⟨g, .z⟩ : PFactor)]).mulVec Φ = Φ →
      ∀ (outs : List Bool) (s : Nat), s < outs.length →
        (progDenote (ampsWidth n (tAmps neg k ++ ancAmpsN rs)) ω outs
            (cascTail neg P g k n s outs.length
              ++ lowerFlatN W (outs.length + 2 * k) rs)).mulVec
          (stateOver (tAmps neg k ++ ancAmpsN rs) (tAmps neg k ++ ancAmpsN rs) n Φ)
        = (tailScal neg ω k outs.length (outs.getD s false)
            * branchScalarN ω rs (outs.length + 2 * k))
          • stateOver (tAmps neg k ++ ancAmpsN rs)
              (tailOut neg ω k outs.length (outs.getD s false)
                ++ ancOutAmpsN ω rs (outs.length + 2 * k)) n
              ((denoteSeq n rs).mulVec
                ((rotOf (if outs.getD s false then tTheta neg k else 0)
                    (axisMat n P)).mulVec Φ))
  | 0, n, hgn, hW, Φ, hΦ, outs, s, hs2 => by
      have hn : W = n := by omega
      subst hn
      show (progDenote (ampsWidth W (ancAmpsN rs)) ω outs (lowerFlatN W outs.length rs)).mulVec
            (stateOver (ancAmpsN rs) (ancAmpsN rs) W Φ)
          = ((1 : ℂ) * branchScalarN ω rs outs.length)
            • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs outs.length) W
                ((denoteSeq W rs).mulVec
                  ((rotOf (if outs.getD s false then tTheta neg 0 else 0)
                      (axisMat W P)).mulVec Φ))
      rw [one_mul,
          show (if outs.getD s false then tTheta neg 0 else 0) = (0 : ℝ) from by
            cases outs.getD s false <;> rfl,
          rotOf_zero, Matrix.one_mulVec]
      exact hQ outs Φ
  | 1, n, hgn, hW, Φ, hΦ, outs, s, hs2 => by
      have hn : W = n + 1 := by omega
      subst hn
      have hwn : PauliProduct.width P ≤ n := le_trans hwg (Nat.le_of_lt hgn)
      have hlen : (extendTrace ω outs 2).length = outs.length + 2 :=
        extendTrace_length ω 2 outs
      have hb : ∀ r ∈ rs, sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ n :=
        fun r hr => ⟨(hrs r hr).1, le_trans (hrs r hr).2 (Nat.le_of_lt hgn)⟩
      show (progDenote (ampsWidth (n + 1) (ancAmpsN rs)) ω outs
              (condTail neg P g n s outs.length
                ++ lowerFlatN (n + 1) (outs.length + 2) rs)).mulVec
            (stateOver (ancAmpsN rs) (ancAmpsN rs) (n + 1)
              (tensorHigh n 1 (phaseC (2 * tTheta neg 1)) Φ))
          = _
      rw [progDenote_append',
          show PPMProg.cwidth (condTail neg P g n s outs.length) = 2 from rfl,
          ← Matrix.mulVec_mulVec,
          progDenote_stateOver (ancAmpsN rs) (ancAmpsN rs) (n + 1)
            (condTail neg P g n s outs.length)
            (condTail_low neg P g n s outs.length hgn hs hwn) ω outs
            (tensorHigh n 1 (phaseC (2 * tTheta neg 1)) Φ),
          condTail_denote neg n g hgn P hs hwn hkk Φ hΦ ω outs s hs2,
          stateOver_smul, Matrix.mulVec_smul, ← hlen,
          hQ (extendTrace ω outs 2) _, hlen,
          denoteSeq_tensorHigh n rs hb 1 _ _, smul_smul]
      show _ = ((tailScal neg ω 1 outs.length (outs.getD s false)
            * branchScalarN ω rs (outs.length + 2))
          • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs (outs.length + 2)) (n + 1)
              (tensorHigh n 1 (List.headD (tailOut neg ω 1 outs.length (outs.getD s false)) 0)
                ((denoteSeq n rs).mulVec
                  ((rotOf (if outs.getD s false then tTheta neg 1 else 0)
                      (axisMat n P)).mulVec Φ))))
      rfl
  | (k + 2), n, hgn, hW, Φ, hΦ, outs, s, hs2 => by
      have hwn : PauliProduct.width P ≤ n := le_trans hwg (Nat.le_of_lt hgn)
      have hbelow : ∀ f ∈ P, f.qubit < g :=
        fun f hf => Nat.lt_of_lt_of_le (qubit_lt_width P f hf) hwg
      have hlen : (extendTrace ω outs 2).length = outs.length + 2 :=
        extendTrace_length ω 2 outs
      have hb : ∀ r ∈ rs, sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ n :=
        fun r hr => ⟨(hrs r hr).1, le_trans (hrs r hr).2 (Nat.le_of_lt hgn)⟩
      show (progDenote (ampsWidth (n + 1) (tAmps neg (k + 1) ++ ancAmpsN rs)) ω outs
              ((condBlock P g n s outs.length
                  ++ cascTail neg P g (k + 1) (n + 1) outs.length (outs.length + 2))
                ++ lowerFlatN W (outs.length + 2 * (k + 2)) rs)).mulVec
            (stateOver (tAmps neg (k + 1) ++ ancAmpsN rs) (tAmps neg (k + 1) ++ ancAmpsN rs)
              (n + 1) (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ))
          = _
      rw [List.append_assoc,
          show outs.length + 2 * (k + 2) = outs.length + 2 + 2 * (k + 1) from by omega,
          progDenote_append',
          show PPMProg.cwidth (condBlock P g n s outs.length) = 2 from rfl,
          ← Matrix.mulVec_mulVec,
          progDenote_stateOver (tAmps neg (k + 1) ++ ancAmpsN rs)
            (tAmps neg (k + 1) ++ ancAmpsN rs) (n + 1) (condBlock P g n s outs.length)
            (condBlock_low P g n s outs.length hgn hs hwn) ω outs
            (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ)]
      cases hsel : outs.getD s false
      · rw [condBlock_denote_skip n g hgn P _ Φ hΦ s ω outs hs2 hsel, stateOver_smul,
            Matrix.mulVec_smul]
        have hPhi : (axisMat (n + 1) [(⟨g, .z⟩ : PFactor)]).mulVec
              (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ)
            = tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2))) Φ :=
          zflag_lift n g hgn _ Φ hΦ
        rw [← hlen,
            cascTail_flat_denote neg P hs hkk g hwg ω W rs hrs hQ (k + 1) (n + 1) (by omega)
              (by omega) _ hPhi (extendTrace ω outs 2) outs.length (by omega),
            extendTrace_two_self, hlen]
        cases ho₁ : ω outs.length
        · rw [show (if (false : Bool) then tTheta neg (k + 1) else 0) = (0 : ℝ) from rfl,
              rotOf_zero, Matrix.one_mulVec,
              denoteSeq_tensorHigh n rs hb 1 _ _, smul_smul]
          show _ = ((skipScal ω outs.length * tailScal neg ω (k + 1) (outs.length + 2) false
                * branchScalarN ω rs (outs.length + 2 + 2 * (k + 1)))
              • stateOver (tAmps neg (k + 1) ++ ancAmpsN rs)
                  (tailOut neg ω (k + 1) (outs.length + 2) false
                    ++ ancOutAmpsN ω rs (outs.length + 2 + 2 * (k + 1))) (n + 1)
                  (tensorHigh n 1 (phaseC (2 * tTheta neg (k + 2)))
                    ((denoteSeq n rs).mulVec ((rotOf 0 (axisMat n P)).mulVec Φ))))
          rw [rotOf_zero, Matrix.one_mulVec, mul_assoc]
        · have hz : skipScal ω outs.length = 0 := by
            simp only [skipScal, ho₁, Bool.true_or, if_true]
          have hz2 : tailScal neg ω (k + 2) outs.length false = 0 := by
            show skipScal ω outs.length * tailScal neg ω (k + 1) (outs.length + 2) false = 0
            rw [hz, zero_mul]
          rw [hz, zero_smul, hz2, zero_mul, zero_smul]
          rfl
      · rw [condBlock_progDenote_run n g s P ω outs hs2 hsel,
            headBlock_denote n (tTheta neg (k + 2)) P hs hwn hkk ω outs Φ,
            stateOver_smul, Matrix.mulVec_smul, ← hlen,
            cascTail_flat_denote neg P hs hkk g hwg ω W rs hrs hQ (k + 1) (n + 1) (by omega)
              (by omega) _
              (zflag_lift n g hgn _ _ (zflag_rot n g _ P hbelow Φ hΦ))
              (extendTrace ω outs 2) outs.length (by omega),
            extendTrace_two_self, hlen,
            rotOf_mulVec_tensorHigh n _ P hs hwn, Matrix.mulVec_mulVec,
            rotOf_mul_same (axisMat_mul_self n P),
            denoteSeq_tensorHigh n rs hb 1 _ _, smul_smul]
        show _ = ((xScal (tTheta neg (k + 2)) (ω outs.length) (ω (outs.length + 1))
              * tailScal neg ω (k + 1) (outs.length + 2) (ω outs.length)
              * branchScalarN ω rs (outs.length + 2 + 2 * (k + 1)))
            • stateOver (tAmps neg (k + 1) ++ ancAmpsN rs)
                (tailOut neg ω (k + 1) (outs.length + 2) (ω outs.length)
                  ++ ancOutAmpsN ω rs (outs.length + 2 + 2 * (k + 1))) (n + 1)
                (tensorHigh n 1 (xAncOut (ω (outs.length + 1)))
                  ((denoteSeq n rs).mulVec
                    ((rotOf (tTheta neg (k + 2)) (axisMat n P)).mulVec Φ))))
        rw [mul_assoc]
        cases ho₁ : ω outs.length
        · simp only [Bool.false_eq_true, if_false, xTheta]
          rw [show (0 : ℝ) + tTheta neg (k + 2) = tTheta neg (k + 2) from by ring]
        · simp only [if_true, xTheta]
          rw [show tTheta neg (k + 1) + -tTheta neg (k + 2) = tTheta neg (k + 2) from by
                rw [← tTheta_double neg k]; ring]

/-! ## §5. ★★★ THE SEQUENCING THEOREM — every `List RotN` lowers exactly.

The `RotN` twin of `Induction.lean:330 lowerFlat_denote`.  The four depth-`≤ 3` arms are that
theorem's four arms re-run at the extended IR (`lowerRotN` IS `lowerRot` there,
`LowerRotN.lowerRotN_ofRot`); the depth-`≥ 4` arm is §4. -/

theorem lowerFlatN_denote :
    ∀ (rs : List RotN) (m : Nat) (ψ : Fin (2 ^ m) → ℂ)
      (ω : Nat → Bool) (outs : List Bool),
      (∀ r ∈ rs, sortedStrict r.axis = true) →
      (∀ r ∈ rs, PauliProduct.width r.axis ≤ m) →
      (∀ r ∈ rs, ∀ f ∈ r.axis, f.kind = PKind.z ∨ f.kind = PKind.x) →
      (progDenote (ampsWidth m (ancAmpsN rs)) ω outs (lowerFlatN m outs.length rs)).mulVec
          (stateOver (ancAmpsN rs) (ancAmpsN rs) m ψ)
        = branchScalarN ω rs outs.length
            • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs outs.length) m
                ((denoteSeq m rs).mulVec ψ)
  | [], m, ψ, ω, outs, _, _, _ => by
      show (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ).mulVec ψ
          = (1 : ℂ) • ((1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ).mulVec ψ)
      rw [one_smul]
  | r :: rs, m, ψ, ω, outs, h1, h2, h3 => by
      obtain ⟨rneg, ⟨e⟩, rax⟩ := r
      have hs : sortedStrict rax = true := h1 _ List.mem_cons_self
      have hw : PauliProduct.width rax ≤ m := h2 _ List.mem_cons_self
      have hk : ∀ f ∈ rax, f.kind = PKind.z ∨ f.kind = PKind.x := h3 _ List.mem_cons_self
      have h1' := fun s hs' => h1 s (List.mem_cons_of_mem _ hs')
      have h2' := fun s hs' => h2 s (List.mem_cons_of_mem _ hs')
      have h3' := fun s hs' => h3 s (List.mem_cons_of_mem _ hs')
      have hlen : (extendTrace ω outs 2).length = outs.length + 2 :=
        extendTrace_length ω 2 outs
      have hb : ∀ r' ∈ rs, sortedStrict r'.axis = true ∧ PauliProduct.width r'.axis ≤ m :=
        fun r' hr' => ⟨h1' r' hr', h2' r' hr'⟩
      match e with
      | 0 =>
          show (progDenote (ampsWidth m (ancAmpsN rs)) ω outs
                (lowerFlatN m outs.length rs)).mulVec
                (stateOver (ancAmpsN rs) (ancAmpsN rs) m ψ) = _
          rw [lowerFlatN_denote rs m ψ ω outs h1' h2' h3']
          show _ = (rotScalar (⟨rneg, RAngle.pi, rax⟩ : Rot) (ω outs.length)
                (ω (outs.length + 1)) * branchScalarN ω rs outs.length)
              • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs outs.length) m
                  ((denoteSeq m rs * denote m (⟨rneg, ⟨0⟩, rax⟩ : RotN)).mulVec ψ)
          rw [denote_exp_zero,
              show rotScalar (⟨rneg, RAngle.pi, rax⟩ : Rot) (ω outs.length)
                  (ω (outs.length + 1)) = -1 from rfl,
              ← Matrix.mulVec_mulVec]
          cases rneg <;>
            [rw [show Rot.denote m (⟨false, RAngle.pi, rax⟩ : Rot)
                  = rotOf Real.pi (axisMat m rax) from by
                unfold Rot.denote Rot.theta
                simp [RAngle.val],
              rotOf_pi];
             rw [show Rot.denote m (⟨true, RAngle.pi, rax⟩ : Rot)
                  = rotOf (-Real.pi) (axisMat m rax) from by
                unfold Rot.denote Rot.theta
                simp [RAngle.val],
              rotOf_neg_pi]] <;>
            rw [show (-1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
                  = -(1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) from rfl,
                Matrix.neg_mulVec, Matrix.one_mulVec,
                show -ψ = (-1 : ℂ) • ψ from by funext x; simp,
                Matrix.mulVec_smul, stateOver_smul, smul_smul] <;>
            congr 1 <;>
            ring
      | 1 =>
          show (progDenote (ampsWidth m (ancAmpsN rs)) ω outs
                ([PPMStmt.frame rax] ++ lowerFlatN m outs.length rs)).mulVec
                (stateOver (ancAmpsN rs) (ancAmpsN rs) m ψ) = _
          rw [progDenote_append',
              show PPMProg.cwidth [PPMStmt.frame rax] = 0 from rfl,
              show extendTrace ω outs 0 = outs from rfl,
              ← Matrix.mulVec_mulVec,
              progDenote_stateOver (ancAmpsN rs) (ancAmpsN rs) m [PPMStmt.frame rax]
                (by
                  intro st hst
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
                  subst hst
                  simp only [stmtLow, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hs, hw⟩) ω outs ψ,
              show progDenote m ω outs [PPMStmt.frame rax]
                = (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
                    * stmtDenote m outs (ω outs.length) (PPMStmt.frame rax) from rfl,
              Matrix.one_mul,
              show stmtDenote m outs (ω outs.length) (PPMStmt.frame rax)
                = axisMat m rax from rfl,
              lowerFlatN_denote rs m ((axisMat m rax).mulVec ψ) ω outs h1' h2' h3']
          show _ = (rotScalar (⟨rneg, RAngle.piHalf, rax⟩ : Rot) (ω outs.length)
                (ω (outs.length + 1)) * branchScalarN ω rs outs.length)
              • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs outs.length) m
                  ((denoteSeq m rs * denote m (⟨rneg, ⟨1⟩, rax⟩ : RotN)).mulVec ψ)
          rw [denote_exp_one, ← Matrix.mulVec_mulVec]
          cases rneg <;>
            [rw [show rotScalar (⟨false, RAngle.piHalf, rax⟩ : Rot) (ω outs.length)
                  (ω (outs.length + 1)) = Complex.I from rfl,
              show Rot.denote m (⟨false, RAngle.piHalf, rax⟩ : Rot)
                  = rotOf (Real.pi / 2) (axisMat m rax) from by
                unfold Rot.denote Rot.theta
                simp [RAngle.val],
              rotOf_pi_div_two];
             rw [show rotScalar (⟨true, RAngle.piHalf, rax⟩ : Rot) (ω outs.length)
                  (ω (outs.length + 1)) = -Complex.I from rfl,
              show Rot.denote m (⟨true, RAngle.piHalf, rax⟩ : Rot)
                  = rotOf (-(Real.pi / 2)) (axisMat m rax) from by
                unfold Rot.denote Rot.theta
                simp [RAngle.val],
              rotOf_neg_pi_div_two]] <;>
            rw [smul_mulVec, Matrix.mulVec_smul, stateOver_smul, smul_smul] <;>
            congr 1 <;>
            ring_nf <;>
            (try simp only [Complex.I_sq]) <;>
            (try ring)
      | 2 =>
          show (progDenote (ampsWidth (m + 1) (ancAmpsN rs)) ω outs
                (lowerRotN m outs.length (⟨rneg, ⟨2⟩, rax⟩ : RotN)
                  ++ lowerFlatN (m + 1) (outs.length + 2) rs)).mulVec
                (stateOver (ancAmpsN rs) (ancAmpsN rs) (m + 1)
                  (tensorHigh m 1 (ancInAmp (⟨rneg, RAngle.piQuarter, rax⟩ : Rot)) ψ)) = _
          rw [show lowerRotN m outs.length (⟨rneg, ⟨2⟩, rax⟩ : RotN)
                = lowerRot m outs.length (⟨rneg, RAngle.piQuarter, rax⟩ : Rot) from
              lowerRotN_ofRot m outs.length (⟨rneg, RAngle.piQuarter, rax⟩ : Rot),
              progDenote_append',
              show PPMProg.cwidth
                  (lowerRot m outs.length (⟨rneg, RAngle.piQuarter, rax⟩ : Rot)) = 2 from by
                rw [lowerRot_cwidth]; rfl,
              ← Matrix.mulVec_mulVec,
              progDenote_stateOver (ancAmpsN rs) (ancAmpsN rs) (m + 1) _
                (lowerRot_low m outs.length (⟨rneg, RAngle.piQuarter, rax⟩ : Rot) hs hw) ω outs _,
              lowerRot_denote_quarter m (⟨rneg, RAngle.piQuarter, rax⟩ : Rot) rfl hs hw hk ω
                outs ψ,
              stateOver_smul, Matrix.mulVec_smul, ← hlen,
              lowerFlatN_denote rs (m + 1) _ ω (extendTrace ω outs 2)
                h1' (fun s hs' => Nat.le_succ_of_le (h2' s hs')) h3',
              denoteSeq_tensorHigh m rs hb 1 _ _, Matrix.mulVec_mulVec, smul_smul, hlen]
          show _ = (rotScalar (⟨rneg, RAngle.piQuarter, rax⟩ : Rot) (ω outs.length)
                (ω (outs.length + 1)) * branchScalarN ω rs (outs.length + 2))
              • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs (outs.length + 2)) (m + 1)
                  (tensorHigh m 1
                    (ancOutAmp (⟨rneg, RAngle.piQuarter, rax⟩ : Rot) (ω outs.length)
                      (ω (outs.length + 1)))
                    ((denoteSeq m rs * denote m (⟨rneg, ⟨2⟩, rax⟩ : RotN)).mulVec ψ))
          rw [denote_exp_two]
      | 3 =>
          show (progDenote (ampsWidth (m + 1) (ancAmpsN rs)) ω outs
                (lowerRotN m outs.length (⟨rneg, ⟨3⟩, rax⟩ : RotN)
                  ++ lowerFlatN (m + 1) (outs.length + 2) rs)).mulVec
                (stateOver (ancAmpsN rs) (ancAmpsN rs) (m + 1)
                  (tensorHigh m 1 (ancInAmp (⟨rneg, RAngle.piEighth, rax⟩ : Rot)) ψ)) = _
          rw [show lowerRotN m outs.length (⟨rneg, ⟨3⟩, rax⟩ : RotN)
                = lowerRot m outs.length (⟨rneg, RAngle.piEighth, rax⟩ : Rot) from
              lowerRotN_ofRot m outs.length (⟨rneg, RAngle.piEighth, rax⟩ : Rot),
              progDenote_append',
              show PPMProg.cwidth
                  (lowerRot m outs.length (⟨rneg, RAngle.piEighth, rax⟩ : Rot)) = 2 from by
                rw [lowerRot_cwidth]; rfl,
              ← Matrix.mulVec_mulVec,
              progDenote_stateOver (ancAmpsN rs) (ancAmpsN rs) (m + 1) _
                (lowerRot_low m outs.length (⟨rneg, RAngle.piEighth, rax⟩ : Rot) hs hw) ω outs _,
              lowerRot_denote_eighth m (⟨rneg, RAngle.piEighth, rax⟩ : Rot) rfl hs hw hk ω
                outs ψ,
              stateOver_smul, Matrix.mulVec_smul, ← hlen,
              lowerFlatN_denote rs (m + 1) _ ω (extendTrace ω outs 2)
                h1' (fun s hs' => Nat.le_succ_of_le (h2' s hs')) h3',
              denoteSeq_tensorHigh m rs hb 1 _ _, Matrix.mulVec_mulVec, smul_smul, hlen]
          show _ = (rotScalar (⟨rneg, RAngle.piEighth, rax⟩ : Rot) (ω outs.length)
                (ω (outs.length + 1)) * branchScalarN ω rs (outs.length + 2))
              • stateOver (ancAmpsN rs) (ancOutAmpsN ω rs (outs.length + 2)) (m + 1)
                  (tensorHigh m 1
                    (ancOutAmp (⟨rneg, RAngle.piEighth, rax⟩ : Rot) (ω outs.length)
                      (ω (outs.length + 1)))
                    ((denoteSeq m rs * denote m (⟨rneg, ⟨3⟩, rax⟩ : RotN)).mulVec ψ))
          rw [denote_exp_three]
      | (k + 4) =>
          have hw1 : PauliProduct.width rax ≤ m + 1 := by omega
          have hbelow : ∀ f ∈ rax, f.qubit < m :=
            fun f hf => Nat.lt_of_lt_of_le (qubit_lt_width rax f hf) hw
          have hb1 : ∀ r' ∈ rs, sortedStrict r'.axis = true
              ∧ PauliProduct.width r'.axis ≤ m + 1 :=
            fun r' hr' => ⟨h1' r' hr', by have := h2' r' hr'; omega⟩
          rw [show denoteSeq m ((⟨rneg, ⟨k + 4⟩, rax⟩ : RotN) :: rs)
                = denoteSeq m rs * rotOf (tTheta rneg (k + 2)) (axisMat m rax) from by
              show denoteSeq m rs * denote m (⟨rneg, ⟨k + 4⟩, rax⟩ : RotN) = _
              rw [RotN_denote_deep rneg rax k m],
              ← Matrix.mulVec_mulVec]
          show (progDenote (ampsWidth (m + 2) (tAmps rneg (k + 1) ++ ancAmpsN rs)) ω outs
                ((headBlock rax (m + 1) outs.length
                    ++ cascTail rneg rax m (k + 1) (m + 2) outs.length (outs.length + 2))
                  ++ lowerFlatN (m + (k + 3)) (outs.length + 2 * (k + 2)) rs)).mulVec
                (stateOver (tAmps rneg (k + 1) ++ ancAmpsN rs)
                  (tAmps rneg (k + 1) ++ ancAmpsN rs) (m + 2)
                  (tensorHigh (m + 1) 1 (phaseC (2 * tTheta rneg (k + 2)))
                    (tensorHigh m 1 0 ψ))) = _
          rw [List.append_assoc,
              show outs.length + 2 * (k + 2) = outs.length + 2 + 2 * (k + 1) from by omega,
              progDenote_append',
              show PPMProg.cwidth (headBlock rax (m + 1) outs.length) = 2 from rfl,
              ← Matrix.mulVec_mulVec,
              progDenote_stateOver (tAmps rneg (k + 1) ++ ancAmpsN rs)
                (tAmps rneg (k + 1) ++ ancAmpsN rs) (m + 2)
                (headBlock rax (m + 1) outs.length)
                (headBlock_low rax (m + 1) outs.length hs hw1) ω outs
                (tensorHigh (m + 1) 1 (phaseC (2 * tTheta rneg (k + 2))) (tensorHigh m 1 0 ψ)),
              headBlock_denote (m + 1) (tTheta rneg (k + 2)) rax hs hw1 hk ω outs
                (tensorHigh m 1 0 ψ),
              stateOver_smul, Matrix.mulVec_smul, ← hlen,
              cascTail_flat_denote rneg rax hs hk m hw ω (m + (k + 3)) rs hb
                (fun o χ => lowerFlatN_denote rs (m + (k + 3)) χ ω o h1'
                  (fun s hs' => le_trans (h2' s hs') (by omega)) h3')
                (k + 1) (m + 2) (by omega) (by omega) _
                (zflag_lift (m + 1) m (by omega) _ _
                  (zflag_rot (m + 1) m _ rax hbelow (tensorHigh m 1 0 ψ) (zflag_base m ψ)))
                (extendTrace ω outs 2) outs.length (by omega),
              extendTrace_two_self, hlen,
              show outs.length + 2 + 2 * (k + 1) = outs.length + 2 * (k + 2) from by omega,
              rotOf_mulVec_tensorHigh (m + 1) _ rax hs hw1, Matrix.mulVec_mulVec,
              rotOf_mul_same (axisMat_mul_self (m + 1) rax),
              rotOf_mulVec_tensorHigh m _ rax hs hw,
              denoteSeq_tensorHigh (m + 1) rs hb1 1 _ _,
              denoteSeq_tensorHigh m rs hb 1 0 _, smul_smul]
          show _ = ((xScal (tTheta rneg (k + 2)) (ω outs.length) (ω (outs.length + 1))
                * tailScal rneg ω (k + 1) (outs.length + 2) (ω outs.length)
                * branchScalarN ω rs (outs.length + 2 * (k + 2)))
              • stateOver (tAmps rneg (k + 1) ++ ancAmpsN rs)
                  (tailOut rneg ω (k + 1) (outs.length + 2) (ω outs.length)
                    ++ ancOutAmpsN ω rs (outs.length + 2 * (k + 2))) (m + 2)
                  (tensorHigh (m + 1) 1 (xAncOut (ω (outs.length + 1)))
                    (tensorHigh m 1 0
                      ((denoteSeq m rs).mulVec
                        ((rotOf (tTheta rneg (k + 2)) (axisMat m rax)).mulVec ψ)))))
          rw [mul_assoc]
          cases ho₁ : ω outs.length
          · simp only [Bool.false_eq_true, if_false, xTheta]
            rw [show (0 : ℝ) + tTheta rneg (k + 2) = tTheta rneg (k + 2) from by ring]
          · simp only [if_true, xTheta]
            rw [show tTheta rneg (k + 1) + -tTheta rneg (k + 2) = tTheta rneg (k + 2) from by
                  rw [← tTheta_double rneg k]; ring]

/-! ## §6. THE EXACT QPE ROTATION SEQUENCE.

`QFTLadder.lean:132 qpeRots k oracle = hLayerRots k ++ (oracle ++ aqft2Rots k)` — the last factor
BANDED.  Replacing it by `ExactQFTInPPM.exactIQFTRots k` is the whole point of this file; the H
layer and the oracle are carried through `ofRot` unchanged, so the ONLY thing that differs from
`ShorCapstone`'s object is stage 3. -/

/-- **THE EXACT QPE ROTATION SEQUENCE.**  Stage 1 (`hLayerRots`) and stage 2 (the oracle) embedded
by `ofRot`; stage 3 the EXACT, unbanded inverse QFT. -/
def exactQpeRotsN (k : Nat) (oracle : List Rot) : List RotN :=
  (hLayerRots k).map ofRot ++ (oracle.map ofRot ++ exactIQFTRots k)

/-- Everything §1.3 and §5 need of one rotation, in one predicate. -/
def AxisOK (n : Nat) (r : RotN) : Prop :=
  sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ n ∧ r.axis ≠ []
    ∧ ∀ f ∈ r.axis, f.kind = PKind.z ∨ f.kind = PKind.x

theorem AxisOK.toRotOKN {n : Nat} {r : RotN} (h : AxisOK n r) : RotOKN n r :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- `ofRot` preserves the axis, so the whole predicate transfers from the old IR verbatim. -/
theorem axisOK_ofRot_map {n : Nat} {L : List Rot}
    (hb : ∀ s ∈ L, sortedStrict s.axis = true ∧ PauliProduct.width s.axis ≤ n)
    (hne : ∀ s ∈ L, s.axis ≠ [])
    (hkk : ∀ s ∈ L, ∀ f ∈ s.axis, f.kind = PKind.z ∨ f.kind = PKind.x) :
    ∀ r ∈ L.map ofRot, AxisOK n r := by
  intro r hr
  obtain ⟨s, hs, hrs⟩ := List.mem_map.mp hr
  subst hrs
  exact ⟨(hb s hs).1, (hb s hs).2, hne s hs, hkk s hs⟩

theorem hLayer_axisOK (k n : Nat) (hk : k ≤ n) :
    ∀ r ∈ (hLayerRots k).map ofRot, AxisOK n r :=
  axisOK_ofRot_map (QPEBounds.hLayer_bnd k n hk)
    (FormalRV.Descent.ShorCapstone.hLayerRots_forall
      FormalRV.Descent.ShorCapstone.hGate_ne k)
    (kinds_hLayer k)

theorem gateRots_axisOK (g : FormalRV.Framework.Gate) (hops : opsOK g = true) (n : Nat)
    (hw : FormalRV.Resource.width g ≤ n) :
    ∀ r ∈ (gateRots g).map ofRot, AxisOK n r :=
  axisOK_ofRot_map
    (fun s hs => ⟨(gateRots_bounded g hops s hs).1,
      le_trans (gateRots_bounded g hops s hs).2 hw⟩)
    (FormalRV.Descent.ShorCapstone.gateRots_ne g) (gateRots_kinds g)

/-- The exact ladder's rungs are `Z`-only two-wire products with the control strictly above the
target — canonical, nonempty, inside the register. -/
theorem cpRungRots_axisOK (n d x y : Nat) (hxy : x < y) (hy : y < n) :
    ∀ r ∈ cpRungRots d x y, AxisOK n r := by
  intro r hr
  simp only [cpRungRots, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · refine ⟨rfl, ?_, by simp, ?_⟩
    · show max (x + 1) 0 ≤ n
      omega
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; exact Or.inl rfl
  · refine ⟨rfl, ?_, by simp, ?_⟩
    · show max (y + 1) 0 ≤ n
      omega
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; exact Or.inl rfl
  · refine ⟨?_, ?_, by simp, ?_⟩
    · show (decide (x < y) && sortedStrict [(⟨y, PKind.z⟩ : PFactor)]) = true
      rw [decide_eq_true hxy]; rfl
    · show max (x + 1) (max (y + 1) 0) ≤ n
      omega
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Or.inl rfl

theorem cpLadderRots_axisOK (n q t : Nat) (hq : q ≤ n) :
    ∀ r ∈ cpLadderRots q t, AxisOK n r := by
  intro r hr
  rw [cpLadderRots, List.mem_flatMap] at hr
  obtain ⟨j, hj, hrj⟩ := hr
  rw [List.mem_range'_1] at hj
  exact cpRungRots_axisOK n (j - t) t j (by omega) (by omega) r hrj

theorem hRots_axisOK (n t : Nat) (ht : t < n) : ∀ r ∈ hRots t, AxisOK n r :=
  axisOK_ofRot_map (QPEBounds.hGate_bnd t n ht)
    (FormalRV.Descent.ShorCapstone.hGate_ne t) (kinds_hGate t)

theorem exactLadderRots_axisOK (n q t : Nat) (hq : q ≤ n) (ht : t < q) :
    ∀ r ∈ exactLadderRots q t, AxisOK n r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact cpLadderRots_axisOK n q t hq r h
  · exact hRots_axisOK n t (by omega) r h

theorem exactCountdownRots_axisOK (n q : Nat) (hq : q ≤ n) :
    ∀ (j : Nat), j ≤ q → ∀ r ∈ exactCountdownRots q j, AxisOK n r
  | 0,     _,  r, hr => by cases hr
  | j + 1, hj, r, hr => by
      rcases List.mem_append.mp hr with h | h
      · exact exactLadderRots_axisOK n q j hq (by omega) r h
      · exact exactCountdownRots_axisOK n q hq j (by omega) r h

theorem exactIQFTRots_axisOK (n q : Nat) (hq : q ≤ n) : ∀ r ∈ exactIQFTRots q, AxisOK n r :=
  exactCountdownRots_axisOK n q hq q le_rfl

/-- **★ THE SIDE CONDITIONS, PARAMETRICALLY.**  Every rotation of the EXACT QPE sequence is
canonical, inside the register, nonempty and `Z`/`X`-only — from the oracle's `opsOK`/`width`
alone.  Nothing is `decide`d. -/
theorem exactQpeRotsN_axisOK (k n : Nat) (hk : k + 1 ≤ n) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    ∀ r ∈ exactQpeRotsN (k + 1) (gateRots g), AxisOK n r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hLayer_axisOK (k + 1) n hk r h
  · rcases List.mem_append.mp h with h' | h'
    · exact gateRots_axisOK g hops n hw r h'
    · exact exactIQFTRots_axisOK n (k + 1) hk r h'

/-! ### §6.1 The closed form — the EXACT inverse-QFT factor, with no band and no ε. -/

/-- **★★ THE EXACT QPE CLOSED FORM.**  The `ShorEndToEnd.lean:185 shorQPE_rots_denote` statement
with the banded `iqftPhase k • iqftMat n k` replaced by the LITERAL `denoteSeq n (exactIQFTRots (k+1))`.
There is no error term because nothing is approximated: `denoteSeq_append` and
`denoteSeq_ofRot_map` carry the H layer and the oracle across verbatim. -/
theorem denoteSeq_exactQpeRotsN (n k : Nat) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n) :
    denoteSeq n (exactQpeRotsN (k + 1) (gateRots g))
      = (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        • (denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g * hLayerMat n (k + 1)) := by
  show denoteSeq n ((hLayerRots (k + 1)).map ofRot
      ++ ((gateRots g).map ofRot ++ exactIQFTRots (k + 1))) = _
  rw [denoteSeq_append, denoteSeq_append, denoteSeq_ofRot_map, denoteSeq_ofRot_map,
      gateRots_denote_applyNat n g hops hw, hLayer_denote n (k + 1) hk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-! ## §7. ★★ THE PROGRAM. -/

/-- **★★★ THE EXACT COMPILED SHOR/QPE PROGRAM, AS A `PPMProg`.**  Same shape as
`ShorCapstone.shorPPM` (`ShorCapstone.lean:508`) — stages 1–3 lowered, then stage 4's
measure-and-reset sweep at the slot base the prefix leaves behind — with `lowerFlat`/`qpeRots`
replaced by `lowerFlatN`/`exactQpeRotsN`.  Parametric in `n` (register width), `k+1` (phase wires),
`m` (swept wires), `anc` (the sweep's ancilla base) and the oracle `g`. -/
def exactShorPPM (n k m anc : Nat) (g : FormalRV.Framework.Gate) : PPMProg :=
  lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))
    ++ Prims.measurePhasePPM anc
         (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m

/-- The QFT stage of the program is LITERALLY `ExactQFTInPPM.exactIQFTRots (k+1)` — the very list
whose denotation drives §9's success bound.  `rfl`, and stated so that the syntactic joint of §9 is
inspectable rather than asserted (header §B.2). -/
theorem exactShorPPM_qft_segment (n k m anc : Nat) (g : FormalRV.Framework.Gate) :
    exactShorPPM n k m anc g
      = lowerFlatN n 0 ((hLayerRots (k + 1)).map ofRot
            ++ ((gateRots g).map ofRot ++ exactIQFTRots (k + 1)))
          ++ Prims.measurePhasePPM anc
              (PPMProg.cwidth (lowerFlatN n 0 ((hLayerRots (k + 1)).map ofRot
                ++ ((gateRots g).map ofRot ++ exactIQFTRots (k + 1))))) m := rfl

/-- **★★ DELIVERABLE 2 — WELL FORMED AT EVERY WIDTH.**  Every outcome slot binds in order, every
selector and correction reads an already-bound slot, every emitted Pauli product is canonical and
nonempty — across all four stages, at every `n k m anc` and every oracle satisfying the two Gate-IR
side conditions.  Nothing here is `decide`d (matching `ShorCapstone.shorPPM_wf`'s standard). -/
theorem exactShorPPM_wf (n k m anc : Nat) (hk : k + 1 ≤ n) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf (exactShorPPM n k m anc g) = true :=
  MeasureStage.wf_append_sweep _
    (lowerFlatN_wf _ n (fun r hr => (exactQpeRotsN_axisOK k n hk g hops hw r hr).toRotOKN))
    anc m

/-- The slot column: two outcome slots per teleport block plus one per swept phase wire. -/
theorem exactShorPPM_cwidth (n k m anc : Nat) (g : FormalRV.Framework.Gate) :
    PPMProg.cwidth (exactShorPPM n k m anc g)
      = ((exactQpeRotsN (k + 1) (gateRots g)).map rotSlotsN).sum + m := by
  show PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))
      ++ Prims.measurePhasePPM _ _ m) = _
  rw [MeasureStage.append_sweep_cwidth, lowerFlatN_cwidth]

/-- **THE T-COLUMN — AND IT IS AN UNDER-COUNT.**  `countMagicT` counts `useT` markers, i.e. genuine
`|T⟩` states, one per rotation of depth `≥ 3`.  It does NOT count the depth-`≥ 4` magic states the
cascade also consumes; §11 quantifies that and says why they cannot be T states. -/
theorem exactShorPPM_magicT (n k m anc : Nat) (g : FormalRV.Framework.Gate) :
    countMagicT (exactShorPPM n k m anc g)
      = (exactQpeRotsN (k + 1) (gateRots g)).countP (fun r => decide (3 ≤ r.angle.exp)) := by
  show countMagicT (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))
      ++ Prims.measurePhasePPM _ _ m) = _
  rw [MeasureStage.append_sweep_magicT, lowerFlatN_magicT]

/-! ## §8. ★★★ THE PER-BRANCH CAPSTONE — the EXACT inverse QFT, no band, no ε. -/

/-- The unitary stages then the sweep, at an arbitrary trace position — the exact analogue of
`MeasureStage.lowerShorQPE_then_sweep` (`MeasureStage.lean:462`), whose composition lemma
(`progDenote_append_sweep_mulVec`) is GENERIC in the prefix program and is reused unchanged. -/
theorem exactShorQPE_then_sweep (n k m : Nat) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (anc : Nat) (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω outs
        (lowerFlatN n outs.length (exactQpeRotsN (k + 1) (gateRots g))
          ++ Prims.measurePhasePPM anc
              (MeasureStage.afterTrace ω outs
                (lowerFlatN n outs.length (exactQpeRotsN (k + 1) (gateRots g)))).length m)).mulVec
      (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
        (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ)
    = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots g)) outs.length
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω
          (MeasureStage.afterTrace ω outs
            (lowerFlatN n outs.length (exactQpeRotsN (k + 1) (gateRots g))))
          (Prims.measurePhasePPM anc
            (MeasureStage.afterTrace ω outs
              (lowerFlatN n outs.length (exactQpeRotsN (k + 1) (gateRots g)))).length m)).mulVec
        (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
          (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots g)) outs.length) n
          ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
              * hLayerMat n (k + 1)).mulVec ψ)) := by
  have hax := exactQpeRotsN_axisOK k n hk g hops hw
  rw [MeasureStage.progDenote_append_sweep_mulVec,
      lowerFlatN_denote (exactQpeRotsN (k + 1) (gateRots g)) n ψ ω outs
        (fun r hr => (hax r hr).1) (fun r hr => (hax r hr).2.1)
        (fun r hr => (hax r hr).2.2.2),
      denoteSeq_exactQpeRotsN n k g hops hw hk,
      smul_mulVec, stateOver_smul, smul_smul, Matrix.mulVec_smul]

/-- **★★★★ THE CAPSTONE.**  On EVERY measurement branch `ω`, the compiled PPM program of all four
stages — H layer, oracle, **EXACT (unbanded) inverse QFT**, phase-register sweep — applied to
`ψ ⊗ ancillas` equals an explicit branch scalar times the stage-4 operator applied to

    (denoteSeq n (exactIQFTRots (k+1)) · applyMat n g · hLayerMat n (k+1)) · ψ

with the ancilla register in its collapsed configuration.

**Every stage is EXACT.**  Contrast `ShorCapstone.shorProgram_compiles_and_realizes`, whose third
factor is the BANDED `iqftMat n k` and which therefore carries `ShorCapstone` §9's error budget:
here the inverse-QFT factor is `denoteSeq n (exactIQFTRots (k+1))`, the denotation of the FULL
ladder with every rung kept, and there is no `iqftPhase`, no `iqftMat`, no ε and no band parameter
anywhere in the statement.

⚠ Honest scope, unchanged from `ShorCapstone`: this is PER-BRANCH and un-normalised (no Born sum,
no probability), and `g` is a `Gate` parameter — the `applyNat`-faithfulness of the stage-2
compilation is `ShorCapstone` §D.6's named gap and is neither used nor closed here. -/
theorem exactShorProgram_compiles_and_realizes_exactly
    (n k m anc : Nat) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω []
        (exactShorPPM n k m anc g)).mulVec
      (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
        (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ)
    = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots g)) 0
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m)).mulVec
        (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
          (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots g)) 0) n
          ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
              * hLayerMat n (k + 1)).mulVec ψ)) := by
  have h := exactShorQPE_then_sweep n k m g hops hw hk anc ω [] ψ
  rw [MeasureStage.afterTrace_length] at h
  simpa only [List.length_nil, Nat.zero_add, exactShorPPM] using h

/-! ## §9. ★★★★★ THE `PPMProg` AND THE `κ/(log₂N)⁴` BOUND, IN ONE STATEMENT.

⚠ READ §B.2 OF THE HEADER FIRST.  The three conjuncts are: the object is a well-formed `PPMProg`;
its per-branch denotation is the EXACT QPE closed form (no band, no ε); and the Shor success bound
holds with no error term for the whole-program operator whose measurement-basis stage is
`denoteSeq (k+1) (exactIQFTRots (k+1))`.

The two halves are joined by a SYNTACTIC object: `exactShorPPM` lowers exactly the list
`exactIQFTRots (k+1)` (`exactShorPPM_qft_segment`, `rfl`) and the bound's operator is that list's
own denotation at its own width.  The `kronSq` width-transport from `denoteSeq (k+1)` to
`denoteSeq n` in the `Framework` MSB-first convention is NOT proved here — it is the
`Descent/Dictionary` MSB/LSB bridge, and it is a NAMED GAP.  So this theorem does NOT derive the
probability from the program's branch operators.

⚠ **HONEST SCOPE (audit 2026-07-29).**  This is a CONJUNCTION, NOT an implication, and the two
halves are carried by TWO DIFFERENT OBJECTS that share only a syntactic list:

* conjuncts 1–2 are about `exactShorPPM n k (k+1) anc g` — a genuine `PPMProg`; they depend on
  `(n, k, anc, g)`.
* conjunct 3 is about `WholeProgramExact.shorProgramOp` — a SQIR MATRIX, not a `PPMProg`; it
  depends on `(a, ainv, r, N, bits, k)`, and its proof term is literally
  `exactPPMShor_succeeds_relaxed`, i.e. it is PRE-EXISTING content re-exported here.

**Nothing in the statement links `g` to `compilerOracleFamily a ainv N bits`, nor `n` to
`bits + sqir_modmult_rev_anc bits`.**  At the `N = 15` witness the halves are not even on the same
register (390 wires vs 39) and use different oracles (`demoOracle15`, a toy gate, vs the real
modmul family).  An auditor closed conjunct 3 on its own with
`WholeProgramExact.exactPPMShor_succeeds_at_15` as the entire proof term — so the NEW content of
this theorem is exactly conjuncts 1–2.

What IS new and does not exist elsewhere: a parametric `PPMProg` whose QFT stage is the EXACT
(unbanded) ladder, with parametric well-formedness and an exact per-branch denotation carrying no
`ε`.  What is NOT here: any derivation of a success PROBABILITY from that program's own branch
operators — that needs a Born layer over PPM branches, which does not exist in this repo. -/

open FormalRV.Descent.Dictionary (revPerm)

theorem exactShorPPM_wf_exact_conj_bound
    (a ainv r N bits k n anc : Nat) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    PPMProg.wf (exactShorPPM n k (k + 1) anc g) = true
    ∧ (∀ (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ),
        (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω []
            (exactShorPPM n k (k + 1) anc g)).mulVec
          (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ)
        = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots g)) 0
            * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
          • (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω
              (MeasureStage.afterTrace ω []
                (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))))
              (Prims.measurePhasePPM anc
                (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))))
                (k + 1))).mulVec
            (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
              (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots g)) 0) n
              ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
                  * hLayerMat n (k + 1)).mulVec ψ)))
    ∧ FormalRV.Descent.WholeProgramExact.probSuccessOfOp a r N (k + 1) bits
        (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
        (FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
          (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
          (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
            • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1)))))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 :=
  ⟨exactShorPPM_wf n k (k + 1) anc hk g hops hw,
   fun ω ψ => exactShorProgram_compiles_and_realizes_exactly n k (k + 1) anc g hops hw hk ω ψ,
   FormalRV.Descent.WholeProgramExact.exactPPMShor_succeeds_relaxed a ainv r N (k + 1) bits
     (Nat.succ_pos k) h_basic_r h_sizing h_inv⟩

/-! ## §10. ★★ THE NON-DEGENERATE WITNESS — `N = 15`, `m = 8`, `bits = 5`.

`SuccessBound.compilerOracle_success_at_15` is hypothesis-free there, and `m = 8` is the phase
register width `N = 15` actually uses — which is exactly where the exact ladder is DEEP
(`ExactQFTInPPM.exactIQFT_magicDepth 8 = 9`, i.e. rotations at `π/2⁹`, four levels past the
four-angle Clifford+T alphabet).

⚠ HONEST, and it matters: the ORACLE here is the small explicit `Gate`
`CCX 8 9 10 ⨾ CX 8 9` on wires above the phase register, not the compiled `modMulMCP` at `N = 15`.
The oracle enters §7–§9 ONLY through `opsOK g` and `width g ≤ n`, and `ShorCapstone` already
carries the compiled-oracle instance at its own (much smaller) parameters; discharging `decide`
on the `N = 15` modular-multiplication `Gate` is not attempted (`ShorCapstone` §D.9 measured that
cost).  The object under test here is the STAGE-3 REPLACEMENT, and that is at the `N = 15` width. -/

/-- A small explicit Toffoli-class oracle on the data wires `8, 9, 10`, above the eight phase
wires: `opsOK` and width 11, both by `decide` in milliseconds. -/
def demoOracle15 : FormalRV.Framework.Gate :=
  FormalRV.Framework.Gate.seq (FormalRV.Framework.Gate.CCX 8 9 10)
    (FormalRV.Framework.Gate.CX 8 9)

theorem demoOracle15_opsOK : opsOK demoOracle15 = true := by decide

theorem demoOracle15_width : FormalRV.Resource.width demoOracle15 ≤ 11 := by decide

/-- **★★★★ THE WITNESS.**  At `N = 15, m = 8, bits = 5` — `a = 2`, `ainv = 8`, `r = 4` — with
eleven wires and the eight-wire EXACT inverse QFT, ALL THREE conjuncts of §9 hold with NO
hypotheses left.

The `PPMProg` term `exactShorPPM 11 7 8 11 demoOracle15` occurs in the statement, so this is NOT
`rfl`-identical to `SuccessBound.compilerOracle_success_at_15` nor to
`WholeProgramExact.exactPPMShor_succeeds_at_15`: neither of those mentions a `PPMProg`, a
`progDenote`, or a `PPMProg.wf` anywhere, and closing THIS goal with either of them alone does not
typecheck — RUN as a deliberate failure, §12 TEST A.  What IS inherited unchanged is the Shor
ANALYSIS (third conjunct) — as intended; the new content is the first two conjuncts and the fact
that they are about the SAME object.

SIZE, so the reader knows what object this is: the state the branch operator acts on lives on
`ampsWidth 11 (ancAmpsN (exactQpeRotsN 8 (gateRots demoOracle15))) = 390` wires — 11 data plus 379
ancillas (one `|0⟩` flag plus `e−2` magic wires per depth-`e` rotation), which is why Lean emits an
`exponent 390 exceeds the threshold` notice on this statement.  §11.1 has the rest of the ledger. -/
theorem exactShorPPM_witness_at_15 :
    PPMProg.wf (exactShorPPM 11 7 8 11 demoOracle15) = true
    ∧ (∀ (ω : Nat → Bool) (ψ : Fin (2 ^ 11) → ℂ),
        (progDenote (ampsWidth 11 (ancAmpsN (exactQpeRotsN 8 (gateRots demoOracle15)))) ω []
            (exactShorPPM 11 7 8 11 demoOracle15)).mulVec
          (stateOver (ancAmpsN (exactQpeRotsN 8 (gateRots demoOracle15)))
            (ancAmpsN (exactQpeRotsN 8 (gateRots demoOracle15))) 11 ψ)
        = (branchScalarN ω (exactQpeRotsN 8 (gateRots demoOracle15)) 0
            * (gphase demoOracle15
                * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ 8))
          • (progDenote (ampsWidth 11 (ancAmpsN (exactQpeRotsN 8 (gateRots demoOracle15)))) ω
              (MeasureStage.afterTrace ω []
                (lowerFlatN 11 0 (exactQpeRotsN 8 (gateRots demoOracle15))))
              (Prims.measurePhasePPM 11
                (PPMProg.cwidth (lowerFlatN 11 0 (exactQpeRotsN 8 (gateRots demoOracle15))))
                8)).mulVec
            (stateOver (ancAmpsN (exactQpeRotsN 8 (gateRots demoOracle15)))
              (ancOutAmpsN ω (exactQpeRotsN 8 (gateRots demoOracle15)) 0) 11
              ((denoteSeq 11 (exactIQFTRots 8) * applyMat 11 demoOracle15
                  * hLayerMat 11 8).mulVec ψ)))
    ∧ FormalRV.Descent.WholeProgramExact.probSuccessOfOp 2 4 15 8 5
        (FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
        (FormalRV.Descent.WholeProgramExact.shorProgramOp 8
          (5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily 2 8 15 5)
          (((Real.sqrt 2 / 2 : ℂ) ^ 8 / exactIQFTPhase 8)
            • (revPerm 8 * denoteSeq 8 (exactIQFTRots 8))))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  exactShorPPM_wf_exact_conj_bound 2 8 4 15 5 7 11 11 demoOracle15
    demoOracle15_opsOK demoOracle15_width (by omega)
    FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-- **THE WITNESS GENUINELY EXERCISES DEPTH > 3.**  The `m = 8` exact ladder sits at rotation depth
`9`, its deepest angle `π/2⁹` is denoted by NO `RAngle`, and the compiled QPE sequence really does
contain rotations the old four-angle IR cannot name — so `exactShorPPM 11 7 8 11 _` is not the
banded program under a new name.  (`toRots?` is `AngleDepth`'s down-conversion; `isSome = false`
means the whole list does not convert.) -/
theorem exactShorPPM_witness_is_deep_at_15 :
    magicDepth (exactIQFTRots 8) = 9
    ∧ ¬ (magicDepth (exactIQFTRots 8) ≤ 3)
    ∧ (∀ a : RAngle, a.val ≠ Real.pi / 2 ^ 9)
    ∧ (toRots? (exactQpeRotsN 8 (gateRots demoOracle15))).isSome = false
    ∧ 0 < FormalRV.Descent.DepthPrice.deepCount (exactQpeRotsN 8 (gateRots demoOracle15)) := by
  refine ⟨FormalRV.Descent.ExactQFTInPPM.exactIQFT_magicDepth 8 (by norm_num), ?_, ?_,
    by decide, by decide⟩
  · exact (FormalRV.Descent.ExactQFTInPPM.exactIQFT_escapes_RAngle 8 (by norm_num)).1
  · exact (FormalRV.Descent.ExactQFTInPPM.exactIQFT_escapes_RAngle 8 (by norm_num)).2

/-! ## §11. ★ THE HONEST RESOURCE NOTE — expressibility is free, fault tolerance is not.

`Resource.countMagicT` counts `useT` markers.  `LowerRotN` emits `useT` ONLY for the terminal `π/8`
block of a cascade, precisely so that the T-count stays a TRUE T-count.  A depth-`e` rotation with
`e ≥ 4` also consumes one magic state at each of the depths `e, e−1, …, 4`, and those are **not T
states**: `deepMagicCount` is that ledger.  Nothing in this module produces, prices or bounds them;
`Descent/DepthPrice.SynthesisPrice` is the named contract. -/

/-- **THE NON-`T` MAGIC LEDGER.**  Per rotation, the number of consumed magic states BEYOND the one
T state: `exp − 3`, which is `0` at every depth `≤ 3` and `e − 3` at depth `e`.  ⚠ A LEDGER, not a
cost model: it counts states, it does not price them. -/
def deepMagicCount (rs : List RotN) : Nat := (rs.map (fun r => r.angle.exp - 3)).sum

/-- A rotation that `DepthPrice.isDeep` flags contributes at least one non-`T` magic state. -/
theorem deepMagicCount_pos_of_mem {rs : List RotN} {r : RotN} (hr : r ∈ rs)
    (h : FormalRV.Descent.DepthPrice.isDeep r = true) : 0 < deepMagicCount rs := by
  have hexp : 4 ≤ r.angle.exp := by
    have := h
    simp only [FormalRV.Descent.DepthPrice.isDeep, decide_eq_true_eq] at this
    exact this
  have hmem : r.angle.exp - 3 ∈ rs.map (fun r' => r'.angle.exp - 3) :=
    List.mem_map_of_mem hr
  have hle : r.angle.exp - 3 ≤ (rs.map (fun r' => r'.angle.exp - 3)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  show 0 < (rs.map (fun r' => r'.angle.exp - 3)).sum
  omega

/-- **★★ THE HONEST RESOURCE STATEMENT.**  `countMagicT` on the exact program is exactly one `|T⟩`
per rotation of depth `≥ 3` — a TRUE T-count, not an inflated one — and the depth-`≥ 4` rotations
consume `deepMagicCount` FURTHER magic states that this number does not see.  When the QFT stage is
deep (which it is from `m ≥ 3` on) the deficit is strictly positive: `countMagicT` is an
UNDER-COUNT of total magic consumption, by construction and on purpose. -/
theorem exactShorPPM_magic_is_not_all_T (n k m anc : Nat) (g : FormalRV.Framework.Gate)
    {r : RotN} (hr : r ∈ exactQpeRotsN (k + 1) (gateRots g))
    (hdeep : FormalRV.Descent.DepthPrice.isDeep r = true) :
    countMagicT (exactShorPPM n k m anc g)
        = (exactQpeRotsN (k + 1) (gateRots g)).countP (fun r' => decide (3 ≤ r'.angle.exp))
      ∧ 0 < deepMagicCount (exactQpeRotsN (k + 1) (gateRots g)) :=
  ⟨exactShorPPM_magicT n k m anc g, deepMagicCount_pos_of_mem hr hdeep⟩

/-! ### §11.1 THE PRICE, MEASURED AT THE `N = 15` WITNESS — with the banded program as control.

Numbers, not adjectives.  The EXACT `m = 8` QPE sequence versus the BANDED one on the same eleven
wires and the same oracle. -/

private def bandedQpeN15 : List RotN :=
  (hLayerRots 8).map ofRot
    ++ ((gateRots demoOracle15).map ofRot ++ (aqft2Rots 8).map ofRot)

-- the EXACT program: 148 rotations, depth 9, 379 ancilla wires, 632 outcome slots.
#guard (exactQpeRotsN 8 (gateRots demoOracle15)).length == 148
#guard magicDepth (exactQpeRotsN 8 (gateRots demoOracle15)) == 9
#guard ((exactQpeRotsN 8 (gateRots demoOracle15)).map rotAncN).sum == 379
#guard ((exactQpeRotsN 8 (gateRots demoOracle15)).map rotSlotsN).sum == 632
-- ITS MAGIC BILL, split honestly: 91 genuine `|T⟩` (what `countMagicT` sees) and 168 FURTHER
-- magic states at depths 4 … 9 (what it does NOT see), across 63 deep rotations.
#guard (exactQpeRotsN 8 (gateRots demoOracle15)).countP (fun r => decide (3 ≤ r.angle.exp)) == 91
#guard (exactQpeRotsN 8 (gateRots demoOracle15)).countP (fun r => decide (4 ≤ r.angle.exp)) == 63
#guard ((exactQpeRotsN 8 (gateRots demoOracle15)).map (fun r => r.angle.exp - 3)).sum == 168
-- CONTROL — the BANDED program on the same inputs: depth 3, 121 ancillas, 28 T states,
-- and ZERO deep rotations.  The 168 is the price of exactness, and it is not zero.
#guard magicDepth bandedQpeN15 == 3
#guard (bandedQpeN15.map rotAncN).sum == 121
#guard bandedQpeN15.countP (fun r => decide (3 ≤ r.angle.exp)) == 28
#guard bandedQpeN15.countP (fun r => decide (4 ≤ r.angle.exp)) == 0
#guard (bandedQpeN15.map (fun r => r.angle.exp - 3)).sum == 0

open FormalRV.Framework (BaseUCom uc_eval Square)
open FormalRV.Framework.CliffordTRotations (IsCliffordT)

/-- **★★★ WHY THE DEEP STATES CANNOT BE `T` STATES — the two facts side by side.**

For every `q ≥ 4` the width-`q` inverse QFT is (i) EXACTLY the rotation object this module lowers
to a `PPMProg`, up to one explicit nonzero scalar and the MSB/LSB frame, and (ii) NOT the semantics
of any exactly-Clifford+T circuit.  Expressibility in PPM is therefore exact and free; realizing it
FAULT-TOLERANTLY is not, and the gap is not an artefact of this compiler — no compiler can close it.

This is the reason `lowerRotN` must consume `|m_{π/2^e}⟩` rather than `|T⟩` for `e ≥ 4`, hence the
reason `countMagicT` under-counts (§11 above), hence the reason
`Descent/DepthPrice.SynthesisPrice` exists.  **This module does not pay that price.** -/
theorem exact_stage_is_exact_but_not_cliffordT (q : Nat) (hq : 4 ≤ q) :
    (uc_eval (FormalRV.Framework.BaseUCom.QFTinv q : BaseUCom q)
        = ((Real.sqrt 2 / 2 : ℂ) ^ q / exactIQFTPhase q)
            • (revPerm q * denoteSeq q (exactIQFTRots q)))
      ∧ ¬ ∃ Q : BaseUCom q, IsCliffordT Q
            ∧ uc_eval Q = uc_eval (FormalRV.Framework.BaseUCom.QFTinv q : BaseUCom q) :=
  ⟨FormalRV.Descent.ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT q (by omega),
   FormalRV.Descent.ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT q hq⟩

/-! ## §12. FALSIFICATION TESTS — run, not asserted.

Two prior rounds were caught shipping a "witness" that an auditor closed by supplying a
pre-existing result as the entire proof term.  The checks below were RUN as deliberate failures in a
scratch module (`FormalRV/Descent/ESPFalsifyProbe.lean`, built and then deleted).  Verbatim
outcomes:

* **TEST A** — close `PPMProg.wf (exactShorPPM 11 7 8 11 demoOracle15) = true ∧ <the N = 15 bound>`
  with `WholeProgramExact.exactPPMShor_succeeds_at_15` as the ENTIRE proof term:
      `Type mismatch: … has type  probSuccessOfOp … ≥ …  but is expected to have type  … ∧ …`
  i.e. the pre-existing theorem does not even have the right shape — it mentions no `PPMProg`.
* **TEST B** — `exactShorProgram_compiles_and_realizes_exactly`'s statement proved by `rfl`:
      `Not a definitional equality: the left-hand side (progDenote … (exactShorPPM n k m anc g)).mulVec …
       is not definitionally equal to the right-hand side …`
  so §8 is genuine content, not an unfolding.
* **TEST C** — `exactShorPPM 11 7 8 11 demoOracle15 = ShorCapstone.shorPPM 11 7 8 11 demoOracle15`
  by `rfl`:
      `(deterministic) timeout at isDefEq, maximum number of heartbeats (1600000) has been reached`
  — the elaborator cannot identify the exact and the banded programs.  The DECISIVE separation is
  §11.1's `#guard`s: the two rotation lists have magic depths `9` and `3`, and deep-rotation counts
  `63` and `0`.

Reason §8 cannot become definitional by more unfolding: `denoteSeq` bottoms out in
`Real.cos (π/2^e)`, `Real.sin (π/2^e)` and `Real.sqrt 2` (`rotOf`,
`PauliRotation/Semantics/Core.lean:52`), which are noncomputable and irreducible, while
`progDenote` bottoms out in `projHalf`/`axisMat` sums.

**What IS inherited unchanged is the Shor ANALYSIS** — `WholeProgramExact.exactPPMShor_succeeds_relaxed`
is the third component of §9's proof.  That is the intended division of labour, stated here so no
reader has to infer it: this module's content is that a `PPMProg` exists whose stage 3 is the EXACT
ladder and whose per-branch denotation shows it, not a re-derivation of the number theory. -/

/-! ## §13. Gates. -/

#verify_clean FormalRV.Descent.ExactShorPPM.lowerFlatN_ofRot_map
#verify_clean FormalRV.Descent.ExactShorPPM.ancAmpsN_ofRot_map
#verify_clean FormalRV.Descent.ExactShorPPM.branchScalarN_ofRot_map
#verify_clean FormalRV.Descent.ExactShorPPM.lowerFlatN_cwidth
#verify_clean FormalRV.Descent.ExactShorPPM.lowerFlatN_magicT
#verify_clean FormalRV.Descent.ExactShorPPM.RotOKN.mono
#verify_clean FormalRV.Descent.ExactShorPPM.lowerFlatN_wfFrom
#verify_clean FormalRV.Descent.ExactShorPPM.lowerFlatN_wf
#verify_clean FormalRV.Descent.ExactShorPPM.denoteSeq_tensorHigh
#verify_clean FormalRV.Descent.ExactShorPPM.denote_exp_zero
#verify_clean FormalRV.Descent.ExactShorPPM.denote_exp_one
#verify_clean FormalRV.Descent.ExactShorPPM.denote_exp_two
#verify_clean FormalRV.Descent.ExactShorPPM.denote_exp_three
#verify_clean FormalRV.Descent.ExactShorPPM.cascTail_flat_denote
#verify_clean FormalRV.Descent.ExactShorPPM.lowerFlatN_denote
#verify_clean FormalRV.Descent.ExactShorPPM.AxisOK.toRotOKN
#verify_clean FormalRV.Descent.ExactShorPPM.axisOK_ofRot_map
#verify_clean FormalRV.Descent.ExactShorPPM.hLayer_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.gateRots_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.cpRungRots_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.cpLadderRots_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.hRots_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.exactLadderRots_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.exactCountdownRots_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.exactIQFTRots_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.exactQpeRotsN_axisOK
#verify_clean FormalRV.Descent.ExactShorPPM.denoteSeq_exactQpeRotsN
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_qft_segment
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_wf
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_cwidth
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_magicT
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorQPE_then_sweep
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_wf_exact_conj_bound
#verify_clean FormalRV.Descent.ExactShorPPM.demoOracle15_opsOK
#verify_clean FormalRV.Descent.ExactShorPPM.demoOracle15_width
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_witness_at_15
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_witness_is_deep_at_15
#verify_clean FormalRV.Descent.ExactShorPPM.deepMagicCount_pos_of_mem
#verify_clean FormalRV.Descent.ExactShorPPM.exactShorPPM_magic_is_not_all_T
#verify_clean FormalRV.Descent.ExactShorPPM.exact_stage_is_exact_but_not_cliffordT

end FormalRV.Descent.ExactShorPPM

