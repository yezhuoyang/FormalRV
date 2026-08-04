/-
  FormalRV.Shor.CFS.CoherentResidueFold — Milestone 3 of the coherent `|e⟩`-controlled residue
  bridge: the k-fold over the `M` exponent bits computing the per-prime PSEUDO-residue, GROUNDED
  (unconditional) from a concrete initial state.

  ## Scope (semantic bridge = GAP 1; NOT the resource-faithful loop1 = GAP 2)

  This fold is the per-prime residue engine: it iterates the Milestone-2 step `coherentMulStep` once
  per exponent bit, threading the block-local invariant `blockReady`, and lands `residueFold`'s
  PSEUDO-residue `modexpProd g N M E % p_j` (= `residueFold_correct`/`residueGate_verified`'s value;
  NEVER the naïve `g^E mod p_j`) in the residue register.  The initial `blockReady` is DISCHARGED from
  a concrete constructed state (`residueInitState`) — the conclusion is unconditional, closing the
  Milestone-2 "assumed initial invariant" soft spot.  SEMANTIC bridge only; no resource claim.

  ## Reuse

    * `coherentMulStep_correct` (Milestone 2) — applied once per fold step; supplies the conditional
      multiply AND the frame that carries `|e⟩ = E` and `f (eBase+k) = E_k` forward.
    * `modNMulReady_mulInputOf` + `mulInputOf` structure (`encodeReg_high`) — the grounding.
    * `modexpProd`/`Mconst`/`bit` (`ResidueArith.lean`) — the target value; `modNMulReady_decode` — the
      residue read-out.  No arithmetic is re-derived.

  No `sorry`/`admit`/`native_decide`/new axioms.  New file; no existing decl modified.
-/
import FormalRV.Shor.CFS.CoherentResidueStep
import FormalRV.Shor.CFS.ResidueGate
import FormalRV.Arithmetic.Adder.ContiguousTransport

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit

/-! ## §1. Grounding enabler: `mulInputOf` is clean above the footprint. -/

/-- **The deferred Milestone-2 enabler.**  `mulInputOf` (control at 0, `y` encoded in the y-register
    `[1+2w+span, +numWin·w)`) reads `false` at every wire at/above the multiplier footprint. -/
theorem mulInputOf_false_above (w bits numWin y p : Nat)
    (hp : modNMulFootprint w bits numWin ≤ p) :
    mulInputOf cuccaroAdder w bits numWin y p = false := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold mulInputOf
  rw [if_neg (by unfold modNMulFootprint ulookup_ctrl_idx at *; omega)]
  exact encodeReg_high (1 + 2 * w + cuccaroAdder.span bits) (numWin * w) y p
    (by unfold modNMulFootprint at hp; rw [hspan]; omega)

/-- Hence the canonical clean encoding is `blockReady` (the concrete grounding witness). -/
theorem blockReady_mulInputOf (w bits numWin y : Nat) :
    blockReady w bits numWin y (mulInputOf cuccaroAdder w bits numWin y) := by
  have hz : zeroAbove w bits numWin (mulInputOf cuccaroAdder w bits numWin y)
      = mulInputOf cuccaroAdder w bits numWin y := by
    funext p; by_cases hp : p < modNMulFootprint w bits numWin
    · simp only [zeroAbove, if_pos hp]
    · simp only [zeroAbove, if_neg hp]
      exact (mulInputOf_false_above w bits numWin y p (by omega)).symm
  show ModNMulReady w bits numWin y (zeroAbove w bits numWin (mulInputOf cuccaroAdder w bits numWin y))
  rw [hz]; exact modNMulReady_mulInputOf w bits numWin y

/-! ## §2. The concrete initial state: `acc = 1`, `|e⟩ = E`, everything else clean. -/

/-- The fold's concrete initial state: the clean `y = 1` block below the footprint, the exponent `E`
    encoded in `[eBase, eBase+M)` above it, `false` everywhere else. -/
def residueInitState (w bits numWin eBase M E : Nat) : Nat → Bool := fun p =>
  if p < modNMulFootprint w bits numWin then mulInputOf cuccaroAdder w bits numWin 1 p
  else if eBase ≤ p ∧ p < eBase + M then E.testBit (p - eBase)
  else false

/-- **Grounding: the initial state is block-ready for `1 = partialProd 0`.**  Discharged from
    `blockReady_mulInputOf 1` (the init agrees with `mulInputOf 1` below the footprint). -/
theorem residueInitState_blockReady (w bits numWin eBase M E : Nat) :
    blockReady w bits numWin 1 (residueInitState w bits numWin eBase M E) :=
  blockReady_of_zeroAbove_eq w bits numWin 1 _ (mulInputOf cuccaroAdder w bits numWin 1)
    (fun p hp => by simp only [residueInitState, if_pos hp]) (blockReady_mulInputOf w bits numWin 1)

/-- The init encodes `E`: wire `eBase+k` (`k < M`, `eBase ≥ footprint`) reads `E.testBit k`. -/
theorem residueInitState_exp (w bits numWin eBase M E k : Nat)
    (heBase : modNMulFootprint w bits numWin ≤ eBase) (hk : k < M) :
    residueInitState w bits numWin eBase M E (eBase + k) = E.testBit k := by
  simp only [residueInitState]
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  congr 1; omega

/-- The init is clean at any wire at/above `eBase+M` (in particular the control-ancilla). -/
theorem residueInitState_clean (w bits numWin eBase M E q : Nat)
    (heBase : modNMulFootprint w bits numWin ≤ eBase) (hq : eBase + M ≤ q) :
    residueInitState w bits numWin eBase M E q = false := by
  simp only [residueInitState]
  rw [if_neg (by omega), if_neg (by omega)]

/-! ## §3. The classical partial product and its collapse to `modexpProd % p_j`. -/

/-- The value the fold accumulates after `k` steps: `∏_{i<k} (Mconst g N i % pj)^{E_i}` mod `pj`. -/
def partialProd (g N pj E : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if E.testBit k then (Mconst g N k % pj) * partialProd g N pj E k % pj
             else partialProd g N pj E k

theorem partialProd_lt (g N pj E : Nat) (hpj : 1 < pj) : ∀ n, partialProd g N pj E n < pj
  | 0 => hpj
  | n + 1 => by
      simp only [partialProd]
      split
      · exact Nat.mod_lt _ (by omega)
      · exact partialProd_lt g N pj E hpj n

private theorem bit_of_testBit (E n : Nat) :
    bit E n = if E.testBit n then 1 else 0 := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : E / 2 ^ n % 2 = 1
  · simp [h]
  · have : E / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have : E / 2 ^ n % 2 = 0 := by omega
    simp [this]

/-- **The fold's final value IS the pseudo-residue.**  `partialProd` at `M` collapses to
    `modexpProd g N M E % pj` — the exact value `residueFold`/`residueGate_verified` produce. -/
theorem partialProd_eq (g N pj E : Nat) (hpj : 1 < pj) :
    ∀ m, partialProd g N pj E m = modexpProd g N m E % pj
  | 0 => by simp [partialProd, modexpProd, Nat.mod_eq_of_lt hpj]
  | m + 1 => by
      have ih := partialProd_eq g N pj E hpj m
      simp only [partialProd, modexpProd, bit_of_testBit]
      by_cases hb : E.testBit m
      · rw [if_pos hb, if_pos hb, pow_one, ih,
            Nat.mul_comm (Mconst g N m % pj) (modexpProd g N m E % pj), ← Nat.mul_mod]
      · rw [if_neg hb, if_neg hb, pow_zero, Nat.mul_one, ih]

/-! ## §4. The k-fold and its grounded correctness. -/

/-- The fold of the first `n` controlled-multiply steps (step `k` multiplies by `Mconst g N k % pj`
    controlled on `|e⟩` wire `eBase+k`). -/
def coherentResidueSeqUpto (w bits pj numWin g N eBase anc : Nat) (ainv : Nat → Nat) (n : Nat) : Gate :=
  (List.range n).foldl
    (fun G k => Gate.seq G
      (coherentMulStep w bits (Mconst g N k % pj) (ainv k) pj numWin (eBase + k) anc)) Gate.I

/-- **The per-prime coherent residue fold** over all `M` exponent bits. -/
def coherentResidueSeq (w bits pj numWin g N M eBase anc : Nat) (ainv : Nat → Nat) : Gate :=
  coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv M

/-- **★ THE GROUNDED FOLD INVARIANT ★.**  Running the first `n ≤ M` steps on the CONCRETE initial
    state leaves the block ready for `partialProd n`, with every wire at/above the footprint (the
    `|e⟩` register + ancilla) preserved.  Inducts on `n`, applying `coherentMulStep_correct` once per
    step — the initial invariant is discharged (`residueInitState_blockReady`), NOT assumed. -/
theorem coherentResidueSeqUpto_correct (w bits pj numWin g N M eBase anc E : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hpj : 1 < pj) (hpj2 : 2 * pj ≤ 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin ≤ eBase) (hanc : eBase + M ≤ anc)
    (hinv : ∀ k, k < M → ainv k < pj ∧ (Mconst g N k % pj) * ainv k % pj = 1) :
    ∀ n, n ≤ M →
      blockReady w bits numWin (partialProd g N pj E n)
          (Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
            (residueInitState w bits numWin eBase M E))
        ∧ (∀ q, modNMulFootprint w bits numWin ≤ q →
            Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
                (residueInitState w bits numWin eBase M E) q
              = residueInitState w bits numWin eBase M E q) := by
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨?_, fun q _ => ?_⟩
      · show blockReady w bits numWin 1
          (Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv 0) _)
        rw [show coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv 0 = Gate.I from rfl,
            Gate.applyNat_I]
        exact residueInitState_blockReady w bits numWin eBase M E
      · rw [show coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv 0 = Gate.I from rfl,
            Gate.applyNat_I]
  | succ n ih =>
      intro hn
      have hnM : n < M := by omega
      obtain ⟨ihblk, ihfr⟩ := ih (by omega)
      have hsplit : coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1)
          = Gate.seq (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
              (coherentMulStep w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc) := by
        unfold coherentResidueSeqUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set fn := Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
        (residueInitState w bits numWin eBase M E) with hfn
      have hancclean : fn anc = false := by
        rw [ihfr anc (by omega)]
        exact residueInitState_clean w bits numWin eBase M E anc heBase hanc
      obtain ⟨hi1, hi2⟩ := hinv n hnM
      obtain ⟨stpblk, stpfr⟩ := coherentMulStep_correct w bits (Mconst g N n % pj) (ainv n) pj numWin
        (eBase + n) anc (partialProd g N pj E n) hw hbits (by omega) hpj2
        (partialProd_lt g N pj E hpj n) hi1 hi2 (by omega) (by omega) (by omega) fn ihblk hancclean
      have hflag : fn (eBase + n) = E.testBit n := by
        rw [ihfr (eBase + n) (by omega)]
        exact residueInitState_exp w bits numWin eBase M E n heBase hnM
      have happ : ∀ q, Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1))
          (residueInitState w bits numWin eBase M E) q
          = Gate.applyNat (coherentMulStep w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc)
              fn q := by
        intro q; rw [hsplit, Gate.applyNat_seq]
      refine ⟨?_, fun q hq => ?_⟩
      · show blockReady w bits numWin (partialProd g N pj E (n + 1))
          (Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1)) _)
        have : Gate.applyNat (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1))
            (residueInitState w bits numWin eBase M E)
            = Gate.applyNat (coherentMulStep w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc)
                fn := funext happ
        rw [this]
        have hval : partialProd g N pj E (n + 1)
            = if fn (eBase + n) then (Mconst g N n % pj) * partialProd g N pj E n % pj
              else partialProd g N pj E n := by rw [hflag]; rfl
        rw [hval]; exact stpblk
      · rw [happ q, stpfr q hq]; exact ihfr q hq

/-- **★ THE PER-PRIME COHERENT RESIDUE FOLD — GROUNDED, UNCONDITIONAL ★.**  On the concrete initial
    state, the fold leaves the block ready for the PSEUDO-residue `modexpProd g N M E % p_j`, with the
    `|e⟩` register threaded through unchanged.  No assumed initial invariant. -/
theorem coherentResidueSeq_correct (w bits pj numWin g N M eBase anc E : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hpj : 1 < pj) (hpj2 : 2 * pj ≤ 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin ≤ eBase) (hanc : eBase + M ≤ anc)
    (hinv : ∀ k, k < M → ainv k < pj ∧ (Mconst g N k % pj) * ainv k % pj = 1) :
    blockReady w bits numWin (modexpProd g N M E % pj)
        (Gate.applyNat (coherentResidueSeq w bits pj numWin g N M eBase anc ainv)
          (residueInitState w bits numWin eBase M E))
      ∧ (∀ q, modNMulFootprint w bits numWin ≤ q →
          Gate.applyNat (coherentResidueSeq w bits pj numWin g N M eBase anc ainv)
              (residueInitState w bits numWin eBase M E) q
            = residueInitState w bits numWin eBase M E q) := by
  have h := coherentResidueSeqUpto_correct w bits pj numWin g N M eBase anc E ainv hw hbits hpj hpj2
    heBase hanc hinv M (le_refl _)
  rw [partialProd_eq g N pj E hpj M] at h
  exact h

/-! ## §5. Residue read-out and a fully-concrete, unconditional end-to-end witness. -/

/-- **The residue register decodes to the pseudo-residue.**  Reading the y-register off the fold's
    output gives exactly `modexpProd g N M E % p_j`. -/
theorem coherentResidueSeq_decode (w bits pj numWin g N M eBase anc E : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hpj : 1 < pj) (hpj2 : 2 * pj ≤ 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin ≤ eBase) (hanc : eBase + M ≤ anc)
    (hinv : ∀ k, k < M → ainv k < pj ∧ (Mconst g N k % pj) * ainv k % pj = 1) :
    decodeReg (fun i => 1 + 2 * w + (2 * bits + 1) + i) bits
        (Gate.applyNat (coherentResidueSeq w bits pj numWin g N M eBase anc ainv)
          (residueInitState w bits numWin eBase M E))
      = modexpProd g N M E % pj := by
  have hblk := (coherentResidueSeq_correct w bits pj numWin g N M eBase anc E ainv hw hbits hpj hpj2
    heBase hanc hinv).1
  -- decode reads the y-register (< footprint), where `zeroAbove` is the identity.
  have hblk' : ModNMulReady w bits numWin (modexpProd g N M E % pj)
      (zeroAbove w bits numWin (Gate.applyNat (coherentResidueSeq w bits pj numWin g N M eBase anc ainv)
        (residueInitState w bits numWin eBase M E))) := hblk
  have hdec := FormalRV.Shor.WindowedModExpValue.modNMulReady_decode w bits numWin
    (modexpProd g N M E % pj) pj _ hbits (by omega) (Nat.mod_lt _ (by omega)) hblk'
  rw [← hdec]
  exact decodeReg_congr _ _ _ _ _ (fun i hi => by
    simp only [zeroAbove]
    rw [if_pos (show 1 + 2 * w + (2 * bits + 1) + i < modNMulFootprint w bits numWin by
      unfold modNMulFootprint; omega)])

/-- **★ FULLY-CONCRETE, UNCONDITIONAL END-TO-END WITNESS ★.**  `p_j = 5`, residue width `bits = 4`,
    `w = 2`, `numWin = 2`, base `g = 2`, `N = 9`, `M = 3` exponent bits, exponent `E = 5 = 0b101`
    (MIXED bits — the multiply fires at bits 0 and 2, the identity at bit 1), `eBase = 19` (the
    footprint), `anc = 22`, per-bit inverses `ainv = [3,4,3]` (`2·3≡4·4≡7·3≡1 mod 5`).  The decoded
    residue register equals `modexpProd 2 9 3 5 % 5 = 2·1·7 mod 5 = 4` — proven with NO assumed
    hypothesis (every side-condition discharged by `decide`), so the whole chain is non-vacuous. -/
example :
    decodeReg (fun i => 1 + 2 * 2 + (2 * 4 + 1) + i) 4
        (Gate.applyNat (coherentResidueSeq 2 4 5 2 2 9 3 19 22 (fun k => [3, 4, 3].getD k 0))
          (residueInitState 2 4 2 19 3 5))
      = 4 := by
  rw [coherentResidueSeq_decode 2 4 5 2 2 9 3 19 22 5 (fun k => [3, 4, 3].getD k 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  decide

#verify_clean mulInputOf_false_above
#verify_clean blockReady_mulInputOf
#verify_clean residueInitState_blockReady
#verify_clean partialProd_eq
#verify_clean coherentResidueSeqUpto_correct
#verify_clean coherentResidueSeq_correct
#verify_clean coherentResidueSeq_decode

end FormalRV.CFS

#verify_clean FormalRV.CFS.residueInitState_exp
#verify_clean FormalRV.CFS.residueInitState_clean
#verify_clean FormalRV.CFS.partialProd_lt
