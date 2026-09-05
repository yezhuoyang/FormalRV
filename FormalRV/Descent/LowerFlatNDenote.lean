import FormalRV.Descent.LowerRotN
import FormalRV.Descent.ExactQFTInPPM
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ EVERY `List RotN` LOWERS EXACTLY — the `RotN` twin of `lowerFlat_denote`

⚠⚠ **THIS WAS STRANDED.**  §1--§5 used to sit inside `Descent/ExactShorPPM.lean`, which imports
`Descent.ShorCapstone` and therefore `Descent.CallInv` — long broken.  Nothing in these sections
touches any of that: they need `LowerRotN` and `ExactQFTInPPM` and nothing else.  The consequence
was that `lowerFlatN_denote`, the ONLY matrix-level lowering theorem for the extended (depth-`k`)
rotation IR, could not be built, and so no caller could cite it.  `Rz` and `ctrl-Rz` live in that
IR, which is exactly why neither had a standalone lowering theorem.

The sections are MOVED, not copied — `ExactShorPPM` imports this file and reads the names through
it, so there is one copy of each.
-/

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

/-! **THE SEQUENCING.**  Exactly `Lowering.lean:107 lowerFlat` with `lowerRot`/`rotAnc`/`rotSlots`
replaced by their depth-parametric extensions.

⚠ THIS WAS A `/-- ... -/` DOCSTRING WITH NOTHING TO DOCUMENT — a PARSE ERROR — from the moment
`lowerFlatN` was de-duplicated out of this file.  It went unseen because this module has not built
since `Descent/CallInv.lean` broke. -/
-- ⚠⚠⚠ `lowerFlatN` WAS DEFINED HERE, and `Descent/CoherentPPM.lean` defined a byte-identical twin
--   in `FormalRV.QParamPPM`.  That is why `lowerFlatN_denote` below — the branch semantics of an
--   arbitrary `List RotN` lowering, at every depth — said NOTHING about the program the emitter
--   actually produces: it named this constant, the emitter named the other one, and two
--   definitionally-equal constants are still two constants.
--   ★ THE ONE COPY IS `FormalRV.Descent.LowerRotN.lowerFlatN`, already `open`ed above (:112), so
--   every use below resolves to it unchanged — and `lowerFlatN_denote` is now a theorem about the
--   function the compiler calls.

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
          lowerRotN_wf a c r hs (isEmpty_eq_false_of_ne hne) hw,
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


end FormalRV.Descent.ExactShorPPM
