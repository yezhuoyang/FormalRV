/-
  FormalRV.Shor.CFS.CoherentResidueClose — Milestone 5b: toward closing GAP 1 by proving the
  residue-stage full-wire equality `CoherentResidueVecEqResidueFoldSeed`.

  The full-wire equality decomposes (funext) into three parts, each routed through the CANONICAL
  `mulInputOf` state (a value match is NOT enough — the STATES must be equal, then decode):
    (a) residue blocks — each block j equals `mulInputOf(modexpProd g N M E % P j)` for BOTH circuits;
    (b) `|e⟩` register — both leave `E`;
    (c) scratch/ancilla — both clean.

  This file builds the "our-side" canonical-form machinery: `blockReady_eq_mulInputOf` (from the
  existing `modNMulReady_eq`) and `coherentResidueVec_block_canonical` (each `coherentResidueVec` block
  = `mulInputOf(residue)`, strengthening M4b's decode to the full canonical state).

  Reuse: `modNMulReady_eq` (`WindowedModNShor.lean:446`), M4b `coherentResidueSeq_correct`/frames/
  gap-independence, `blockReady`/`zeroAbove` (M2).  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.CoherentResidueVecCorrect

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate_at shiftGate_frame)
open FormalRV.BQAlgo.WindowedModNShor (modNMulReady_eq)

/-! ## §1. `blockReady` forces the canonical `mulInputOf` state on the block (reuse `modNMulReady_eq`). -/

/-- **`blockReady` ⇒ canonical `mulInputOf` on the block.**  From the existing
    `modNMulReady_eq : ModNMulReady v g → g = mulInputOf v`, applied to `zeroAbove f` (which agrees with
    `f` below the footprint).  This is the bit-level state equality (a value/decode match is weaker). -/
theorem blockReady_eq_mulInputOf (w bits numWin v : Nat) (f : Nat → Bool)
    (h : blockReady w bits numWin v f) (p : Nat) (hp : p < modNMulFootprint w bits numWin) :
    f p = mulInputOf cuccaroAdder w bits numWin v p := by
  have heq : zeroAbove w bits numWin f = mulInputOf cuccaroAdder w bits numWin v :=
    modNMulReady_eq w bits numWin v (zeroAbove w bits numWin f) h
  have hpt : zeroAbove w bits numWin f p = mulInputOf cuccaroAdder w bits numWin v p := by rw [heq]
  rwa [zeroAbove, if_pos hp] at hpt

/-! ## §2. Each `coherentResidueVec` block is the canonical `mulInputOf(residue)` state.

The fold invariant of M4b (`coherentResidueVecUpto_correct`) is strengthened from the y-register
DECODE to the FULL per-block canonical state.  Same induction shape; the `j=n` case ends in
`blockReady_eq_mulInputOf` instead of `coherentResidueSeq_decode`. -/

theorem coherentResidueVecUpto_canonical (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (E : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1) :
    ∀ n, n ≤ numP →
      (∀ j, j < n → ∀ p, p < modNMulFootprint w bits numWin →
        Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
            (residueVecInitState accBits w bits numWin M numP E)
            (residueBlockBase accBits w bits numWin j + p)
          = mulInputOf cuccaroAdder w bits numWin (modexpProd g N M E % P j) p)
      ∧ (∀ q, residueBlockBase accBits w bits numWin n ≤ q →
          Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
              (residueVecInitState accBits w bits numWin M numP E) q
            = residueVecInitState accBits w bits numWin M numP E q) := by
  have hfoot : modNMulFootprint w bits numWin = residueWidth w bits numWin := rfl
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨fun j hj => absurd hj (by omega), fun q _ => ?_⟩
      show Gate.applyNat Gate.I (residueVecInitState accBits w bits numWin M numP E) q = _
      rw [Gate.applyNat_I]
  | succ n ih =>
      intro hn
      have hnP : n < numP := by omega
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      set bb := residueBlockBase accBits w bits numWin n with hbbdef
      set eB := (numP - n) * residueWidth w bits numWin with heBdef
      have hbbsucc : residueBlockBase accBits w bits numWin (n + 1) = bb + residueWidth w bits numWin := by
        rw [hbbdef]; unfold residueBlockBase; ring
      have heBge : residueWidth w bits numWin ≤ eB := by
        rw [heBdef]; have : 1 * residueWidth w bits numWin ≤ (numP - n) * residueWidth w bits numWin :=
          Nat.mul_le_mul_right _ (by omega); simpa using this
      set cRS := coherentResidueSeq w bits (P n) numWin g N M eB (eB + M) (ainvOf n) with hcRSdef
      have hsplit : coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf (n + 1)
          = Gate.seq (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
              (shiftGate bb cRS) := by
        unfold coherentResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Fn := Gate.applyNat (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
        (residueVecInitState accBits w bits numWin M numP E) with hFndef
      have hlocal : ∀ q', ¬ (modNMulFootprint w bits numWin ≤ q' ∧ q' < eB) →
          Fn (q' + bb) = residueInitState w bits numWin eB M E q' := by
        intro q' hng
        rw [ihB (q' + bb) (by omega), Nat.add_comm q' bb, hbbdef,
            residueVecInitState_local accBits w bits numWin M numP E n q' hnP (by rw [← heBdef]; exact hng),
            ← heBdef]
      have hPn := hP n hnP
      -- block n is the canonical mulInputOf(residue), via shift-transport + gap-independence + blockReady.
      have hblkReady : blockReady w bits numWin (modexpProd g N M E % P n)
          (Gate.applyNat cRS (residueInitState w bits numWin eB M E)) := by
        rw [hcRSdef]
        exact (coherentResidueSeq_correct w bits (P n) numWin g N M eB (eB + M) E (ainvOf n) hw hbits
          hPn.1 hPn.2.1 (by omega) (le_refl _) hPn.2.2).1
      have hcanonN : ∀ p, p < modNMulFootprint w bits numWin →
          Gate.applyNat (shiftGate bb cRS) Fn (bb + p)
            = mulInputOf cuccaroAdder w bits numWin (modexpProd g N M E % P n) p := by
        intro p hp
        rw [Nat.add_comm bb p, applyNat_shiftGate_at bb cRS Fn p]
        have hgap : Gate.applyNat cRS (fun i' => Fn (i' + bb)) p
            = Gate.applyNat cRS (residueInitState w bits numWin eB M E) p :=
          applyNat_eq_of_avoids (fun q' => modNMulFootprint w bits numWin ≤ q' ∧ q' < eB) cRS
            (fun i' => Fn (i' + bb)) (residueInitState w bits numWin eB M E)
            (fun q' hq' => by
              rw [hcRSdef]
              exact coherentResidueSeq_avoids w bits (P n) numWin g N M eB (eB + M) q' (ainvOf n)
                hw hbits hq'.1 (by omega) (fun k => by omega))
            (fun q' hng => hlocal q' hng) p (by rw [hfoot] at hp; omega)
        rw [hgap]
        exact blockReady_eq_mulInputOf w bits numWin (modexpProd g N M E % P n)
          (Gate.applyNat cRS (residueInitState w bits numWin eB M E)) hblkReady p hp
      refine ⟨fun j hj p hp => ?_, fun q hq => ?_⟩
      · rw [hsplit, Gate.applyNat_seq, ← hFndef]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
        · rw [shiftGate_frame bb cRS Fn _ (by
            have hjn' : (j + 1) * residueWidth w bits numWin ≤ n * residueWidth w bits numWin :=
              Nat.mul_le_mul_right _ (by omega)
            have hjid : (j + 1) * residueWidth w bits numWin
                = j * residueWidth w bits numWin + residueWidth w bits numWin := by ring
            have hbbn : bb = accSpan accBits + n * residueWidth w bits numWin := hbbdef
            have hbbj : residueBlockBase accBits w bits numWin j
                = accSpan accBits + j * residueWidth w bits numWin := rfl
            have hp' : p < residueWidth w bits numWin := by rw [hfoot] at hp; exact hp
            rw [hbbn, hbbj]; omega)]
          exact ihA j hjn p hp
        · exact hcanonN p hp
      · rw [hbbsucc] at hq
        rw [hsplit, Gate.applyNat_seq, ← hFndef]
        obtain ⟨r, rfl⟩ : ∃ r, q = r + bb := ⟨q - bb, by omega⟩
        rw [applyNat_shiftGate_at bb cRS Fn r,
            coherentResidueSeq_frame w bits (P n) numWin g N M eB (eB + M) (ainvOf n) hw hbits
              (by omega) (fun k _ => ⟨by omega, by omega⟩) (fun i' => Fn (i' + bb))
              (by show Fn (eB + M + bb) = false
                  rw [hlocal (eB + M) (by omega)]; simp only [residueInitState]
                  rw [if_neg (by omega), if_neg (by omega)])
              r (by omega)]
        exact ihB (r + bb) (by omega)

/-- **★ Each `coherentResidueVec` block is the canonical `mulInputOf(residue)` state (full-wire) ★.** -/
theorem coherentResidueVec_block_canonical (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (E : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (j : Nat) (hj : j < numP) (p : Nat) (hp : p < modNMulFootprint w bits numWin) :
    Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
        (residueVecInitState accBits w bits numWin M numP E)
        (residueBlockBase accBits w bits numWin j + p)
      = mulInputOf cuccaroAdder w bits numWin (modexpProd g N M E % P j) p :=
  (coherentResidueVecUpto_canonical accBits w bits numWin g N M numP P ainvOf E hw hbits hP numP
    (le_refl _)).1 j hj p hp

/-! ## §3. Each `residueFold` block is the canonical `mulInputOf(residue)` state (the SYMMETRIC side).

`residueFold = foldl residueGateAt`; each `residueGateAt b = shiftGate b (windowedModNMulInPlaceSeq …)`,
which on a block-local clean input leaves `ModNMulReady(residue) = mulInputOf(residue)` (via
`windowedModNMulInPlaceSeq_correct` + `modNMulReady_eq`).  Mirrors `residueGateAt_value_local` /
`residueFold_correct` but strengthens the DECODE to the full canonical state. -/

open FormalRV.Arithmetic (applyNat_congr_lt)
open FormalRV.Shor.WindowedCircuit (windowedModNMulInPlaceSeq windowedModNMulInPlaceSeq_correct
  modNMulReady_mulInputOf)

/-- **`residueGateAt` block is canonical (full-wire).**  Strengthens `residueGateAt_value_local`
    (decode) to the full per-position `mulInputOf(residue)`, via `modNMulReady_eq`. -/
theorem residueGateAt_canonical_local (b w bits numWin pj g N e m : Nat) (ainvs : Nat → Nat)
    (F : Nat → Bool) (hw : 0 < w) (hbits : numWin * w = bits) (hpj1 : 1 < pj) (hpj2 : 2 * pj ≤ 2 ^ bits)
    (hinv : ∀ k, k < m → ainvs k < pj ∧ residueConst g N pj e k * ainvs k % pj = 1)
    (hFloc : ∀ p, p < residueWidth w bits numWin → F (p + b) = mulInputOf cuccaroAdder w bits numWin 1 p)
    (p : Nat) (hp : p < residueWidth w bits numWin) :
    Gate.applyNat (residueGateAt b w bits numWin pj (residueConst g N pj e) ainvs m) F (b + p)
      = mulInputOf cuccaroAdder w bits numWin (modexpProd g N m e % pj) p := by
  set G := windowedModNMulInPlaceSeq w bits pj numWin (residueConst g N pj e) ainvs m with hG
  unfold residueGateAt
  rw [← hG, Nat.add_comm b p, applyNat_shiftGate_at b G F p]
  have hwt := windowedModNMulInPlaceSeq_wellTyped w bits pj numWin (residueConst g N pj e) ainvs m
    (residueWidth w bits numWin) hw hbits (by unfold residueWidth; omega)
  rw [applyNat_congr_lt (residueWidth w bits numWin) G hwt (fun j => F (j + b))
        (mulInputOf cuccaroAdder w bits numWin 1) (fun p' hp' => hFloc p' hp') p hp]
  have hcorr := windowedModNMulInPlaceSeq_correct w bits pj numWin (residueConst g N pj e) ainvs 1
    hw hbits (by omega) hpj2 hpj1 _ (modNMulReady_mulInputOf w bits numWin 1) m hinv
  rw [Nat.mul_one, residueConst_prod_collapse] at hcorr
  rw [modNMulReady_eq w bits numWin (modexpProd g N m e % pj)
        (Gate.applyNat G (mulInputOf cuccaroAdder w bits numWin 1)) hcorr]

/-- **★ Each `residueFold` block is the canonical `mulInputOf(residue)` state (full-wire) ★.**
    The symmetric partner of `coherentResidueVec_block_canonical` — same value, same canonical form,
    on the concrete `globalInput`.  Mirrors `residueFold_correct` (decode) but full-state. -/
theorem residueFold_block_canonical (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (w bits numWin g N e m : Nat) (hw : 0 < w) (hbits : numWin * w = bits) :
    ∀ (numP : Nat),
      (∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
        ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1) →
      ∀ j, j < numP → ∀ p, p < residueWidth w bits numWin →
        Gate.applyNat (residueFold P ainvss numP w bits numWin g N e m) (globalInput w bits numWin)
            (j * residueWidth w bits numWin + p)
          = mulInputOf cuccaroAdder w bits numWin (modexpProd g N m e % (P j)) p := by
  intro numP
  induction numP with
  | zero => intro _ j hj; omega
  | succ k ih =>
      intro hP j hj p hp
      have hstep : residueFold P ainvss (k + 1) w bits numWin g N e m
          = Gate.seq (residueFold P ainvss k w bits numWin g N e m)
              (residueGateAt (k * residueWidth w bits numWin) w bits numWin (P k)
                (residueConst g N (P k) e) (ainvss k) m) := by
        rw [residueFold, residueFold, List.range_succ, List.foldl_append]; rfl
      rw [hstep, Gate.applyNat_seq]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · -- j < k: the new register (base k·width) is above block j and fixes it.
        have hidx : j * residueWidth w bits numWin + p < k * residueWidth w bits numWin := by
          calc j * residueWidth w bits numWin + p
              < j * residueWidth w bits numWin + residueWidth w bits numWin := by omega
            _ = (j + 1) * residueWidth w bits numWin := by ring
            _ ≤ k * residueWidth w bits numWin := Nat.mul_le_mul (by omega) (le_refl _)
        rw [show Gate.applyNat (residueGateAt (k * residueWidth w bits numWin) w bits numWin (P k)
                  (residueConst g N (P k) e) (ainvss k) m)
                (Gate.applyNat (residueFold P ainvss k w bits numWin g N e m) (globalInput w bits numWin))
                (j * residueWidth w bits numWin + p)
              = Gate.applyNat (residueFold P ainvss k w bits numWin g N e m) (globalInput w bits numWin)
                (j * residueWidth w bits numWin + p) from by
            unfold residueGateAt; exact shiftGate_frame _ _ _ _ hidx]
        exact ih (fun j' hj' => hP j' (by omega)) j hjk p hp
      · -- j = k: the new register sees globalInput on its own (untouched) block.
        have hjeq : j = k := by omega
        subst hjeq
        obtain ⟨hpj1, hpj2, hinvk⟩ := hP j (by omega)
        exact residueGateAt_canonical_local (j * residueWidth w bits numWin) w bits numWin (P j) g N e m
          (ainvss j) (Gate.applyNat (residueFold P ainvss j w bits numWin g N e m)
            (globalInput w bits numWin)) hw hbits hpj1 hpj2 hinvk
          (fun p' hp' => by
            rw [residueFold_fixes_above P ainvss w bits numWin g N e m hw hbits j
                  (globalInput w bits numWin) (p' + j * residueWidth w bits numWin) (by omega)]
            show globalInput w bits numWin (p' + j * residueWidth w bits numWin)
                = mulInputOf cuccaroAdder w bits numWin 1 p'
            unfold globalInput
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp'])
          p hp

/-! ## §4. Both sides agree on the residue blocks — modulo the exponent SOURCE (the honest gap).

`coherentResidueVec_block_canonical` reads the exponent from `|e⟩` (encoded as `E` in
`residueVecInitState`), and `residueFold_block_canonical` computes at the fold's exponent parameter.
When both are the SAME exponent `E`, the two blocks are bit-for-bit identical — the residue arithmetic
matches.  The remaining GAP-1 obstacle is NOT the residue math but the exponent SOURCE: the physical
seed `selectTruncSeedInput` holds the RAW exponent `e = x + 2^nx·y` (`expBit e`), whereas the target
`residueFold (combinedExp nx d e)` needs `E = x + d·y`.  Bridging them requires a combined-exponent
step `E = x + d·y` (a multiply-add on `|x,y⟩`) that `coherentResidueVec` does not contain.

⚠ CONSEQUENCE — the M5 seed sub-lemma `CoherentResidueVecEqResidueFoldSeed` (CoherentResidueBridge.lean)
is FALSE as stated: `coherentResidueVec` reads its exponent register verbatim, so on the seed it
computes `modexpProd g N M e` (raw `e`), while `residueFold` computes `modexpProd g N M (combinedExp
nx d e)`; these differ whenever `e ≠ combinedExp nx d e` (i.e. generically).  Hence
`ehCoherentModexpOracle_seed_bridge` CANNOT be discharged unconditionally via that sub-lemma.  GAP 1 is
NOT closed; the missing piece is the combined-exponent gate, after which `residueStage_blocks_agree`
(with `E := combinedExp nx d e`) supplies the residue-stage equality.  The two canonical-form lemmas
below are the honest, TRUE residue-stage content (both circuits correct at whatever exponent they read
/ bake); only the exponent alignment remains. -/

/-- **Residue-block agreement at a SHARED exponent `E`.**  With the SAME exponent `E` fed to both
    circuits — `coherentResidueVec` reading `E` from `residueVecInitState`, `residueFold` baking `E`
    into its `residueConst` schedule — the two residue stages produce the IDENTICAL canonical block
    state `mulInputOf(modexpProd g N M E % P j)`.  Each circuit carries its own uncompute inverse table
    (`ainvOf` inverts `Mconst`; `ainvss` inverts the bit-selected `residueConst`), since the two use
    different multiplier schedules.  This isolates the real GAP-1 gap to the exponent SOURCE (the seed
    holds raw `e`, the target needs `E = combinedExp nx d e`), not the residue arithmetic. -/
theorem residueStage_blocks_agree (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf ainvss : Nat → Nat → Nat) (E : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPf : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvss j k < P j ∧ residueConst g N (P j) E k * ainvss j k % (P j) = 1)
    (j : Nat) (hj : j < numP) (p : Nat) (hp : p < residueWidth w bits numWin) :
    Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
        (residueVecInitState accBits w bits numWin M numP E)
        (residueBlockBase accBits w bits numWin j + p)
      = Gate.applyNat (residueFold P ainvss numP w bits numWin g N E M)
        (globalInput w bits numWin) (j * residueWidth w bits numWin + p) := by
  rw [coherentResidueVec_block_canonical accBits w bits numWin g N M numP P ainvOf E hw hbits hP j hj p hp,
      residueFold_block_canonical P ainvss w bits numWin g N E M hw hbits numP hPf j hj p hp]

#verify_clean blockReady_eq_mulInputOf
#verify_clean coherentResidueVec_block_canonical
#verify_clean residueFold_block_canonical
#verify_clean residueStage_blocks_agree

end FormalRV.CFS

#verify_clean FormalRV.CFS.coherentResidueVecUpto_canonical
#verify_clean FormalRV.CFS.residueGateAt_canonical_local
