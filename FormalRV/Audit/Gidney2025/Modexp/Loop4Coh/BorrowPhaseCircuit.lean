/-
  FormalRV.Audit.Gidney2025.BorrowPhaseCircuit
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE CONCRETE BORROW-COMPARATOR DIAGONAL PHASE
  circuit `borrowPhaseU`, closing the SOLE residual `hP` of `Loop4CohReduce`.

  ## What this file delivers

  `Loop4CohReduce.contigReduceGateCoh_perfect` took an OPEN diagonal-phase fixup
  `P : BaseUCom dim` with a hypothesis
      `hP : uc_eval P |f> = (-1)^(borrowPhase f) |f>`
  where `borrowPhase f = (y + t + (2^(n+1)-trunc)).testBit(n+1)` re-derives the loop4
  borrow (`y = Q_result` at `accBase`, `t = t-register` at `tPos`, both width `n+1`).

  Here we CONSTRUCT that `P` and PROVE its diagonal action, EXACTLY along the
  `FormalRV.Shor.FlagComparePhase.flagComparePhaseU_diagonal` skeleton:

      borrowPhaseU := borrowCompare ; Z (cmpBase+(n+1)) ; reverse borrowCompare

  The forward `borrowCompare` (the PROVEN reversible comparator of
  `ContigReduceFullRev`) loads `y + t + (2^(n+1)-trunc)` into the clean `(n+2)`-bit
  `cmp` accumulator; its bit `n+1` (wire `cmpBase+(n+1)`) is exactly `borrowPhase f`
  (via `borrowCompare_cmp` + `decodeReg_testBit`); the single-qubit `Z` applies the
  `(-1)^(that bit)` phase; the reversed comparator restores every scratch wire
  (`applyNat_reverse_cancel`), so the NET action is the diagonal phase and the frame
  is identity.

  ## The one honest subtlety (scratch-clean restriction)

  `borrowCompare` needs its `cmp`/`cad` scratch (and register-top wires) CLEAN on
  input, and it decodes `y`/`t` over width `n+2` (reading the top wires as `0`), so
  the phase equals `borrowPhase` ONLY on inputs meeting those clean/decode conditions
  -- EXACTLY like `flagComparePhaseU_diagonal`'s `hclean`/`hsrc`/`htgt` hypotheses.
  Hence the diagonal theorem `borrowPhaseU_diagonal` carries those hypotheses.

  To feed this restricted phase into the coherence-preserving uncompute (whose GE2021
  atom `measBitUncompute_perfect` demands `hP` on ALL `f`), we prove a
  FAMILY-RESTRICTED variant of that atom, `measBitUncompute_perfect_restricted`, whose
  `hP` is required ONLY on the states `update (g i) q true` actually consumed
  (`measBit_branch1_basis` applies the fixup at exactly that one point).  The loop4
  family members carry clean comparator scratch, so the restricted `hP` is
  dischargeable by `borrowPhaseU_diagonal`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false
  weld.  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.ContigReduceFullRev

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.BorrowPhaseCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.ContigReduceFullRev
  (borrowCompare borrowCompare_cmp borrowCompare_wellTyped reverse_wellTyped)
open FormalRV.Shor.GidneyInPlace.GateReversible
open FormalRV.Shor.MeasuredLookupUncompute
  (measBitUncompute measBit_branch1_basis measBitUncompute_pure_step)
open FormalRV.Shor.MeasuredANDUncompute (measAND_branch0)
open Matrix

noncomputable section

/-============================================================================
  PART 0 -- THE BORROW PHASE PREDICATE (the loop4 comparator bit).

  Re-declared here (matching `Loop4CohReduce.borrowPhase`) so this file is
  self-contained: `borrowPhase f = (decode y + decode t + (2^(n+1)-trunc)).bit(n+1)`,
  reading `y` at `accBase` (width n+1) and `t` at `tPos` (width n+1).
============================================================================-/

/-- The loop4 borrow-comparator phase predicate (identical to
    `Loop4CohReduce.borrowPhase`): the top bit of `y + t + (2^(n+1)-trunc)`, with
    `y = decodeReg accBase (n+1)` and `t = decodeReg tPos (n+1)`. -/
def borrowPhase (accBase tPos n trunc : Nat) : (Nat → Bool) → Bool :=
  fun f =>
    (decodeReg (fun i => accBase + i) (n + 1) f
        + decodeReg (fun i => tPos + i) (n + 1) f
        + (2 ^ (n + 1) - trunc)).testBit (n + 1)

/-============================================================================
  PART 1 -- THE Z-WIRE VALUE AFTER `borrowCompare` = `borrowPhase f`.

  On a clean-scratch, top-clean input whose Q_result / t-register (width n+1)
  decode to y / t (both `< trunc <= 2^n`), the wire `cmpBase+(n+1)` after
  `borrowCompare` holds exactly `borrowPhase f`.  `borrowCompare_cmp` loads
  `y + t + (2^(n+1)-trunc)` into `cmp` (decoding y,t over width n+2, but the
  top wires are clean so the n+2 decode = the n+1 decode); `decodeReg_testBit`
  reads bit `n+1` off that; and that equals `borrowPhase f`.
============================================================================-/

/-- **The Z wire holds `borrowPhase f` after `borrowCompare`.**  Given clean
    comparator scratch (`cmp`/`cad`), clean register-top wires (`accBase+(n+1)`,
    `accBase+(n+2)`, `tPos+(n+1)`, `tPos+(n+2)`, and the `cmp`/`cad` carries), and
    the width-`(n+1)` decodes `y`/`t` in the arithmetic band, the wire
    `cmpBase+(n+1)` of `borrowCompare f` equals `borrowPhase accBase tPos n trunc f`. -/
theorem borrowCompare_zwire
    (accBase tPos cmpBase cadBase n trunc y t : Nat) (f : Nat → Bool)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat  : accBase + (n + 2) < tPos)
    (htc  : tPos + (n + 2) < cadBase)
    (hy_band : y < trunc) (ht_band : t < trunc)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    -- clean scratch + register-top wires (the borrowCompare_cmp preconditions):
    (hcmp0 : ∀ i, i < n + 2 → f (cmpBase + i) = false)
    (hcad0 : ∀ i, i < n + 2 → f (cadBase + i) = false)
    (hcarry_c : f (cadBase + (n + 2)) = false)
    (hacc_top : f (accBase + (n + 1)) = false)
    (hacc_carry : f (accBase + (n + 2)) = false)
    (ht_top : f (tPos + (n + 1)) = false)
    (ht_carry : f (tPos + (n + 2)) = false)
    -- width-(n+1) decodes:
    (hy1 : decodeReg (fun i => accBase + i) (n + 1) f = y)
    (ht1 : decodeReg (fun i => tPos + i) (n + 1) f = t) :
    Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) f (cmpBase + (n + 1))
      = borrowPhase accBase tPos n trunc f := by
  -- width-(n+2) decodes equal the width-(n+1) decodes (top wires clean).
  have hpow1 : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hy2 : decodeReg (fun i => accBase + i) (n + 2) f = y := by
    rw [decodeReg_succ_eq, hacc_top, if_neg (by simp), Nat.add_zero, hy1]
  have ht2 : decodeReg (fun i => tPos + i) (n + 2) f = t := by
    rw [decodeReg_succ_eq, ht_top, if_neg (by simp), Nat.add_zero, ht1]
  -- cmp bounds for borrowCompare_cmp
  have hy_lt : y < 2 ^ (n + 2) := by
    have : y < 2 ^ n := by omega
    have hmono : (2:Nat) ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ht_lt : t < 2 ^ (n + 2) := by
    have : t < 2 ^ n := by omega
    have hmono : (2:Nat) ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsum_lt : y + t + (2 ^ (n + 1) - trunc) < 2 ^ (n + 2) := by
    have hpow2 : (2 : Nat) ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
    omega
  have hcmp0dec : decodeReg (fun i => cmpBase + i) (n + 2) f = 0 := by
    rw [decodeReg_eq_mod_of_testBit (fun i => cmpBase + i) (n + 2) 0 f
        (fun i hi => by rw [hcmp0 i hi]; simp [Nat.zero_testBit])]
    simp
  -- the borrowCompare loads y+t+C into cmp; read bit n+1 off it.
  have hcmp := borrowCompare_cmp accBase tPos cmpBase cadBase n trunc y t f
    hcma hat htc hacc_carry ht_carry hcarry_c hcmp0dec hy2 ht2 hcad0 hy_lt ht_lt hsum_lt
  have hbit := decodeReg_testBit (fun i => cmpBase + i) (n + 2)
    (Gate.applyNat (borrowCompare accBase tPos cmpBase cadBase n trunc) f) (n + 1) (by omega)
  rw [hcmp] at hbit
  -- hbit : (y+t+C).testBit(n+1) = applyNat borrowCompare f (cmpBase+(n+1))
  rw [← hbit]
  -- goal now: (y+t+C).testBit(n+1) = borrowPhase f;  borrowPhase f = (y1+t1+C).testBit(n+1)
  unfold borrowPhase
  rw [hy1, ht1]

/-============================================================================
  PART 2 -- THE CONCRETE DIAGONAL BORROW-PHASE UNITARY `borrowPhaseU`.

  `borrowPhaseU := borrowCompare ; Z (cmpBase+(n+1)) ; reverse borrowCompare`
  -- the FlagComparePhase `marshal ; CZ ; reverse marshal` skeleton, with the
  single-qubit `Z` replacing the `CZ` (the loop4 phase is UNCONTROLLED: it is
  the diagonal fixup the X-basis measure-uncompute already gates classically).
============================================================================-/

/-- **The concrete borrow-comparator diagonal phase unitary.**  Runs the reversible
    comparator `borrowCompare`, applies a single-qubit `Z` on the borrow wire
    `cmpBase+(n+1)`, then reverses the comparator.  A genuine `BaseUCom dim`; the only
    non-classical gate is the single `Z`. -/
noncomputable def borrowPhaseU (dim accBase tPos cmpBase cadBase n trunc : Nat) :
    BaseUCom dim :=
  UCom.seq (Gate.toUCom dim (borrowCompare accBase tPos cmpBase cadBase n trunc))
    (UCom.seq (BaseUCom.Z (cmpBase + (n + 1)))
      (Gate.toUCom dim (Gate.reverse (borrowCompare accBase tPos cmpBase cadBase n trunc))))

/-- **HEADLINE (scratch-clean-restricted) -- the diagonal borrow-phase theorem.**  On a
    computational basis state `|f>` whose comparator scratch (`cmp`/`cad`) and register-top
    wires are clean and whose `Q_result`/`t-register` (width `n+1`) decode to `y`/`t` in the
    arithmetic band `y,t < trunc <= 2^n`, `borrowPhaseU` applies EXACTLY the diagonal phase
    `(-1)^(borrowPhase f)`:

        borrowPhaseU |f> = (if borrowPhase accBase tPos n trunc f then -1 else 1) |f>.

    Proof skeleton = `FlagComparePhase.flagComparePhaseU_diagonal`: comparator on basis =
    `f_to_vec (borrowCompare f)`; the `Z` at `cmpBase+(n+1)` applies `(-1)^(that wire)`; the
    wire holds `borrowPhase f` (`borrowCompare_zwire`); the reversed comparator restores `f`
    (`applyNat_reverse_cancel`). -/
theorem borrowPhaseU_diagonal
    (dim accBase tPos cmpBase cadBase n trunc y t : Nat) (f : Nat → Bool)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat  : accBase + (n + 2) < tPos)
    (htc  : tPos + (n + 2) < cadBase)
    (hdim : cadBase + (n + 2) + 1 ≤ dim)
    (hy_band : y < trunc) (ht_band : t < trunc)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    (hcmp0 : ∀ i, i < n + 2 → f (cmpBase + i) = false)
    (hcad0 : ∀ i, i < n + 2 → f (cadBase + i) = false)
    (hcarry_c : f (cadBase + (n + 2)) = false)
    (hacc_top : f (accBase + (n + 1)) = false)
    (hacc_carry : f (accBase + (n + 2)) = false)
    (ht_top : f (tPos + (n + 1)) = false)
    (ht_carry : f (tPos + (n + 2)) = false)
    (hy1 : decodeReg (fun i => accBase + i) (n + 1) f = y)
    (ht1 : decodeReg (fun i => tPos + i) (n + 1) f = t) :
    uc_eval (borrowPhaseU dim accBase tPos cmpBase cadBase n trunc) * f_to_vec dim f
      = (if borrowPhase accBase tPos n trunc f then (-1 : ℂ) else 1) • f_to_vec dim f := by
  set B := borrowCompare accBase tPos cmpBase cadBase n trunc with hB
  have hwt : Gate.WellTyped dim B :=
    borrowCompare_wellTyped accBase tPos cmpBase cadBase n trunc dim hcma hat htc hdim
  have hwt_rev : Gate.WellTyped dim (Gate.reverse B) := reverse_wellTyped B dim hwt
  -- the Z wire value after borrowCompare = borrowPhase f
  have hzwire : Gate.applyNat B f (cmpBase + (n + 1))
      = borrowPhase accBase tPos n trunc f :=
    borrowCompare_zwire accBase tPos cmpBase cadBase n trunc y t f hcma hat htc
      hy_band ht_band htrunc_pos htrunc_band hcmp0 hcad0 hcarry_c hacc_top hacc_carry
      ht_top ht_carry hy1 ht1
  show uc_eval (UCom.seq (Gate.toUCom dim B)
        (UCom.seq (BaseUCom.Z (cmpBase + (n + 1)))
          (Gate.toUCom dim (Gate.reverse B)))) * f_to_vec dim f
    = (if borrowPhase accBase tPos n trunc f then (-1 : ℂ) else 1) • f_to_vec dim f
  rw [uc_eval_seq, uc_eval_seq]
  simp only [Matrix.mul_assoc]
  rw [uc_eval_toUCom_acts_on_basis dim B hwt f]
  rw [f_to_vec_Z_uc_eval dim (cmpBase + (n + 1)) (by omega) (Gate.applyNat B f)]
  rw [Matrix.mul_smul]
  rw [uc_eval_toUCom_acts_on_basis dim (Gate.reverse B) hwt_rev (Gate.applyNat B f)]
  rw [applyNat_reverse_cancel B dim hwt f]
  rw [hzwire]

/-============================================================================
  PART 3 -- THE FAMILY-RESTRICTED COHERENCE-PRESERVING UNCOMPUTE.

  `measBitUncompute_perfect` demands the diagonal fixup `P` realise its phase on ALL
  `f` (`hP : forall f, ...`).  Our `borrowPhaseU_diagonal` realises the phase ONLY on
  scratch-clean states.  But the ONLY place `measBitUncompute_perfect`'s proof consumes
  `hP` is `measBit_branch1_basis`, at the SINGLE state `update (g i) q true` per family
  member (the outcome-1 post-measurement branch).  So we re-prove the chain with `hP`
  RESTRICTED to `update (g i) q true`, `i in s` -- a proper strengthening of the
  interface (weaker hypothesis, same conclusion), consuming NO amplitude machinery
  beyond what the shipped chain already uses.
============================================================================-/

/-- **Branch-1 basis step, `hP` restricted to `update f q true`.**  Identical to
    `measBit_branch1_basis`, but the diagonal fixup hypothesis is required ONLY at the
    single state actually consumed. -/
theorem measBit_branch1_basis_restricted {dim : Nat} (q : Nat) (hq : q < dim)
    (P : BaseUCom dim) (phi : (Nat → Bool) → Bool)
    (hphi : ∀ f v, phi (update f q v) = phi f)
    (f : Nat → Bool) (hf : f q = phi f)
    (hP1 : uc_eval P * f_to_vec dim (update f q true)
            = (if phi (update f q true) then (-1 : ℂ) else 1) • f_to_vec dim (update f q true)) :
    uc_eval (BaseUCom.X q : BaseUCom dim)
        * (uc_eval P
          * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim f)))
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f q false) := by
  rw [f_to_vec_H_uc_eval dim q hq f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      proj_true_on_f_to_vec dim q hq, proj_true_on_f_to_vec dim q hq]
  simp only [update_eq, Bool.false_eq_true, if_true, if_false, smul_zero, zero_add]
  rw [Matrix.mul_smul, hP1, hphi f true]
  rw [Matrix.mul_smul, Matrix.mul_smul, f_to_vec_X_uc_eval dim q hq (update f q true)]
  simp only [update_idem, update_eq, Bool.not_true]
  rw [hf, smul_smul]
  cases h : phi f <;> simp

/-- **Branch-1 family step, `hP` restricted per family member.**  `hP1` is required only
    at `update (g i) q true` for `i in s`. -/
theorem measBit_branch1_restricted {dim : Nat} {iota : Type*} (q : Nat) (hq : q < dim)
    (P : BaseUCom dim) (phi : (Nat → Bool) → Bool)
    (hphi : ∀ f v, phi (update f q v) = phi f)
    (s : Finset iota) (alpha : iota → ℂ) (g : iota → Nat → Bool)
    (hbit : ∀ i ∈ s, g i q = phi (g i))
    (hP1 : ∀ i ∈ s, uc_eval P * f_to_vec dim (update (g i) q true)
            = (if phi (update (g i) q true) then (-1 : ℂ) else 1)
                • f_to_vec dim (update (g i) q true)) :
    uc_eval (BaseUCom.X q : BaseUCom dim)
        * (uc_eval P
          * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim)
            * ∑ i ∈ s, alpha i • f_to_vec dim (g i))))
      = (Real.sqrt 2 / 2 : ℂ) • ∑ i ∈ s, alpha i • f_to_vec dim (update (g i) q false) := by
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      measBit_branch1_basis_restricted q hq P phi hphi (g i) (hbit i hi) (hP1 i hi)]
  exact smul_comm _ _ _

/-- **The coherence-preserving single-flag uncompute, `hP` restricted to the family.**
    Identical conclusion to `measBitUncompute_perfect`, but the diagonal fixup hypothesis
    is required ONLY at `update (g i) q true`, `i in s` (the states the branch-1 fixup
    actually touches).  This is the atom the scratch-clean-only `borrowPhaseU_diagonal`
    plugs into. -/
theorem measBitUncompute_perfect_restricted {dim : Nat} {iota : Type*} (q : Nat) (hq : q < dim)
    (P : BaseUCom dim) (phi : (Nat → Bool) → Bool)
    (hphi : ∀ f v, phi (update f q v) = phi f)
    (s : Finset iota) (alpha : iota → ℂ) (g : iota → Nat → Bool)
    (hbit : ∀ i ∈ s, g i q = phi (g i))
    (hP1 : ∀ i ∈ s, uc_eval P * f_to_vec dim (update (g i) q true)
            = (if phi (update (g i) q true) then (-1 : ℂ) else 1)
                • f_to_vec dim (update (g i) q true)) :
    c_eval (measBitUncompute dim q P)
        ((∑ i ∈ s, alpha i • f_to_vec dim (g i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, alpha i • f_to_vec dim (update (g i) q false))
          * (∑ i ∈ s, alpha i • f_to_vec dim (update (g i) q false))ᴴ :=
  measBitUncompute_pure_step q P _ _
    (measAND_branch0 q hq s alpha g)
    (measBit_branch1_restricted q hq P phi hphi s alpha g hbit hP1)

end

/-============================================================================
  VERIFICATION GATES -- all axiom-clean {propext, Classical.choice, Quot.sound}.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.BorrowPhaseCircuit.borrowCompare_zwire
#verify_clean FormalRV.Audit.Gidney2025.BorrowPhaseCircuit.borrowPhaseU_diagonal
#verify_clean FormalRV.Audit.Gidney2025.BorrowPhaseCircuit.measBit_branch1_basis_restricted
#verify_clean FormalRV.Audit.Gidney2025.BorrowPhaseCircuit.measBit_branch1_restricted
#verify_clean FormalRV.Audit.Gidney2025.BorrowPhaseCircuit.measBitUncompute_perfect_restricted

#print axioms FormalRV.Audit.Gidney2025.BorrowPhaseCircuit.borrowPhaseU_diagonal
#print axioms FormalRV.Audit.Gidney2025.BorrowPhaseCircuit.measBitUncompute_perfect_restricted

end FormalRV.Audit.Gidney2025.BorrowPhaseCircuit
