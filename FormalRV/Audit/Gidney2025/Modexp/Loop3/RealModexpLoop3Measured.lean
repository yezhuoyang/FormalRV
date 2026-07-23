/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3Measured
  ==============================================================================
  MILESTONE 3 (MEASURED n-track) -- loop3 as a register-controlled modular
  EXPONENTIATION on the MEASURED / EGate.applyNat track.  (arXiv:2505.15917)

  ## Goal

  loop3 on the measured/EGate track = a fold of CONTROLLED measured multiplies,
  one per exponent bit `k`, each multiplying by the residue constant
  `a_k := Mconst g N k mod N = g^(2^k) mod N` -- so the fold value is
  `g^E mod N`, on the measured object's OWN `EGate.applyNat`, at the measured
  n-track count.

  ## Reuse (do NOT re-prove the per-multiply value)

  The per-step CONTROLLED MEASURED in-place multiply
  `FormalRV.Shor.GidneyControlledEncode.cGcMulEncodeGateControlledLocal`
  is ALREADY value + count verified:
    * ON  (`cval=1`): `x |-> (a*x) mod N`  (`cGcMulEncodeGateControlledLocal_apply_true`)
    * OFF (`cval=0`): identity            (`cGcMulEncodeGateControlledLocal_apply_false`)
  on the canonical CONTROLLED encoding `cGcEncodedState`, and its Toffoli count is
  `toffoli_cGcMulEncodeGateControlledLocal`.  We build the EXPONENTIATION FOLD
  value on top of these round-trip laws, threading the residue invariant exactly as
  the coherent template `CFS.coherentResidueSeqUpto_correct` threads `blockReady`.

  ## The value model (HONEST -- the control-wire threading)

  `cGcMulEncodeGateControlledLocal` conditions on the INTERNAL gadget ancilla
  `cGcLocalCtrl w bits numWin`, and its round-trip laws carry the encoded state's
  fixed control value `cval` UNCHANGED through each step (the OUTPUT `cGcEncodedState
  ... y cval` has the SAME `cval` as the input).  So a pure FOLD of these gates over
  a schedule of multipliers `a` reads the SAME control wire on every step: it
  multiplies by EVERY `a k` when the control is 1, and by NONE when it is 0.  We
  prove EXACTLY that:

      `rowLoop3Measured_value` : on `cGcEncodedState ... x cval`, the fold of the
        first `n` steps lands `cGcEncodedState ... (if cval=1 then foldMulProd*x mod N
        else x) cval`,

  with `foldMulProd g N pj n = (prod_{k<n} a k) mod N`.  For a FULL per-exponent-bit
  exponentiation `g^E = prod_k a_k^{E_k}`, each step k needs a DIFFERENT control =
  `E.testBit k`, on the same wire -- which the fold of `cGcMulEncodeGateControlledLocal`
  gates alone does NOT provide (the control wire is fixed across the fold; the encoded
  state re-presets only its own `cval`, not a per-step bit).  See the HONEST-STOP
  note (`## Exponentiation obstacle`) at the end for the precise missing bridge.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.GidneyControlledEncode
import FormalRV.Shor.CFS.CoherentResidueFold
import FormalRV.Shor.CFS.CoherentDlogResidue

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3Measured

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.BQAlgo.WindowedModNShor
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapModMulInPlace
open FormalRV.Shor.ControlledSwap
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledEncode
open FormalRV.CFS

/-============================================================================
  PART 1 -- The measured loop3 exponentiation fold object.

  A left-fold of the controlled MEASURED in-place multiply
  `cGcMulEncodeGateControlledLocal`, one step per exponent bit `k`, step `k`
  multiplying by the residue constant `a k` (to be instantiated
  `a k := Mconst g N k mod N = g^(2^k) mod N`) with inverse `ainv k`.
============================================================================-/

/-- **The measured loop3 exponentiation fold** (first `n` steps).  Step `k`
    multiplies by `a k` mod `N` (in-place, MEASURED, controlled on the internal
    gadget ancilla `cGcLocalCtrl`), reusing the value+count-verified
    `cGcMulEncodeGateControlledLocal`.  Mirrors `CFS.coherentResidueSeqUpto`'s
    left-fold shape, on the measured `EGate`. -/
def rowLoop3MeasuredUpto (w bits N numWin : Nat) (a ainv : Nat → Nat) (n : Nat) : EGate :=
  (List.range n).foldl
    (fun G k => EGate.seq G
      (cGcMulEncodeGateControlledLocal w bits (a k) (ainv k) N numWin)) (EGate.base Gate.I)

/-- **The measured loop3 exponentiation fold** over all `M` exponent bits. -/
def rowLoop3Measured (w bits N numWin M : Nat) (a ainv : Nat → Nat) : EGate :=
  rowLoop3MeasuredUpto w bits N numWin a ainv M

/-- The fold splits off its last step (the standard `foldl`-over-`range` unfold). -/
private theorem rowLoop3MeasuredUpto_succ (w bits N numWin : Nat) (a ainv : Nat → Nat) (n : Nat) :
    rowLoop3MeasuredUpto w bits N numWin a ainv (n + 1)
      = EGate.seq (rowLoop3MeasuredUpto w bits N numWin a ainv n)
          (cGcMulEncodeGateControlledLocal w bits (a n) (ainv n) N numWin) := by
  unfold rowLoop3MeasuredUpto
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-============================================================================
  PART 2 -- The classical fold-product accumulator and the fold VALUE.

  The value the fold accumulates after `n` steps on a control-ON encoding is the
  running product `foldMulProd n = (prod_{k<n} a k) mod N`; on a control-OFF
  encoding it is the identity (the input value is unchanged).
============================================================================-/

/-- The running product of the first `n` multipliers, reduced mod `N`:
    `foldMulProd n = (prod_{k<n} a k) mod N`.  (For loop3's exponentiation
    schedule `a k := g^(2^k) mod N`, `foldMulProd M` is `g^(2^M - 1) mod N` -- the
    "all bits set" product; the per-bit selection is the missing bridge, see the
    HONEST-STOP note.) -/
def foldMulProd (N : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (a k) * foldMulProd N a k % N

theorem foldMulProd_lt (N : Nat) (a : Nat → Nat) (hN : 1 < N) : ∀ n, foldMulProd N a n < N
  | 0 => hN
  | _ + 1 => Nat.mod_lt _ (by omega)

/-- **THE MEASURED LOOP3 FOLD VALUE (HEADLINE)** on the measured object's OWN
    `EGate.applyNat`.  On the canonical CONTROLLED encoding `cGcEncodedState ... x
    cval`, the fold of the first `n` steps lands
    `cGcEncodedState ... (if cval=1 then foldMulProd n * x mod N else x) cval`:
    when the internal control is ON every step multiplies (giving the running
    product), when it is OFF every step is the identity.  Inducts on `n`, reusing
    `cGcMulEncodeGateControlledLocal_apply_true` / `_apply_false` per step -- the
    per-multiply round-trip transports verbatim, only the fold structure is new. -/
theorem rowLoop3MeasuredUpto_value (w n' N numWin M cval x : Nat) (a ainv : Nat → Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n' + 1)) (hbw : numWin * w = n' + 1)
    (hcv : cval = 0 ∨ cval = 1) (hx : x < N)
    (hinv : ∀ k, k < M → ainv k < N ∧ (a k) * ainv k % N = 1) :
    ∀ n, n ≤ M →
      EGate.applyNat (rowLoop3MeasuredUpto w (n' + 1) N numWin a ainv n)
          (cGcEncodedState w (n' + 1) numWin x cval)
        = cGcEncodedState w (n' + 1) numWin
            (if cval = 1 then foldMulProd N a n * x % N else x) cval := by
  intro n
  induction n with
  | zero =>
      intro _
      show EGate.applyNat (EGate.base Gate.I) (cGcEncodedState w (n' + 1) numWin x cval)
        = cGcEncodedState w (n' + 1) numWin (if cval = 1 then foldMulProd N a 0 * x % N else x) cval
      rw [EGate.applyNat, Gate.applyNat_I]
      rcases hcv with h0 | h1
      · rw [if_neg (by omega)]
      · rw [if_pos h1, show foldMulProd N a 0 = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt hx]
  | succ n ih =>
      intro hn
      have hnM : n < M := by omega
      rw [rowLoop3MeasuredUpto_succ]
      show EGate.applyNat (cGcMulEncodeGateControlledLocal w (n' + 1) (a n) (ainv n) N numWin)
          (EGate.applyNat (rowLoop3MeasuredUpto w (n' + 1) N numWin a ainv n)
            (cGcEncodedState w (n' + 1) numWin x cval))
        = cGcEncodedState w (n' + 1) numWin
            (if cval = 1 then foldMulProd N a (n + 1) * x % N else x) cval
      rw [ih (by omega)]
      obtain ⟨_hainv, hinvn⟩ := hinv n hnM
      rcases hcv with h0 | h1
      · -- control OFF: the step is the identity; the fold value stays `x`.
        rw [if_neg (by omega), if_neg (by omega), h0]
        exact cGcMulEncodeGateControlledLocal_apply_false w n' (a n) (ainv n) N numWin x
          hw hN hN2 hbw hx
      · -- control ON: multiply the running product by `a n`.
        rw [if_pos h1, if_pos h1, h1]
        have hxk : foldMulProd N a n * x % N < N := Nat.mod_lt _ hN
        have hstep := cGcMulEncodeGateControlledLocal_apply_true w n' (a n) (ainv n) N numWin
          (foldMulProd N a n * x % N) hw hN hN2 hbw hxk (hinv n hnM).1 hinvn
        rw [hstep]
        -- `(a n * ((foldMulProd n * x) % N)) % N = ((a n * foldMulProd n % N) * x) % N`
        have harith : (a n) * (foldMulProd N a n * x % N) % N = foldMulProd N a (n + 1) * x % N := by
          rw [show foldMulProd N a (n + 1) = (a n) * foldMulProd N a n % N from rfl]
          have h1 : (a n) * (foldMulProd N a n * x % N) % N = ((a n) * (foldMulProd N a n * x)) % N := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have h2 : ((a n) * foldMulProd N a n % N) * x % N
              = ((a n) * foldMulProd N a n * x) % N := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [h1, h2, Nat.mul_assoc]
        rw [harith]

/-- **HEADLINE (whole-fold value)** -- the measured loop3 fold over all `M`
    steps lands the running product `foldMulProd M` (control ON) or the identity
    (control OFF), on the measured object's OWN `EGate.applyNat`. -/
theorem rowLoop3Measured_value (w n' N numWin M cval x : Nat) (a ainv : Nat → Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n' + 1)) (hbw : numWin * w = n' + 1)
    (hcv : cval = 0 ∨ cval = 1) (hx : x < N)
    (hinv : ∀ k, k < M → ainv k < N ∧ (a k) * ainv k % N = 1) :
    EGate.applyNat (rowLoop3Measured w (n' + 1) N numWin M a ainv)
        (cGcEncodedState w (n' + 1) numWin x cval)
      = cGcEncodedState w (n' + 1) numWin
          (if cval = 1 then foldMulProd N a M * x % N else x) cval := by
  unfold rowLoop3Measured
  exact rowLoop3MeasuredUpto_value w n' N numWin M cval x a ainv hw hN hN2 hbw hcv hx hinv M
    (le_refl M)

/-- **CONTROL-ON specialization** -- from the unit encoding `x = 1`, the measured
    loop3 fold (control ON) computes the product-of-multipliers value
    `foldMulProd M mod N` in the residue register. -/
theorem rowLoop3Measured_value_unit_true (w n' N numWin M : Nat) (a ainv : Nat → Nat)
    (hw : 0 < w) (hN : 1 < N) (hN2 : N ≤ 2 ^ (n' + 1)) (hbw : numWin * w = n' + 1)
    (hinv : ∀ k, k < M → ainv k < N ∧ (a k) * ainv k % N = 1) :
    EGate.applyNat (rowLoop3Measured w (n' + 1) N numWin M a ainv)
        (cGcEncodedState w (n' + 1) numWin 1 1)
      = cGcEncodedState w (n' + 1) numWin (foldMulProd N a M) 1 := by
  have h := rowLoop3Measured_value w n' N numWin M 1 1 a ainv hw (by omega) hN2 hbw
    (Or.inr rfl) (by omega) hinv
  rw [if_pos rfl, Nat.mul_one, Nat.mod_eq_of_lt (foldMulProd_lt N a hN M)] at h
  exact h

/-============================================================================
  PART 3 -- COUNT (HONEST -- the MEASURED n-track).  HEADLINE.

  Each step is one `cGcMulEncodeGateControlledLocal`, of exact Toffoli count
  `toffoli_cGcMulEncodeGateControlledLocal`.  A full exponentiation is `M`
  multiplies, so the fold count is `M *` that -- LARGE (M ~ len of the exponent);
  we do NOT force-carry loop1's numeral `736656750`.
============================================================================-/

private theorem tcount_seq (a b : EGate) :
    EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-- **T-count of the measured loop3 fold** -- `M *` the per-multiply
    `cGcMulEncodeGateControlledLocal` T-count `2*(numWin*(14*(2^w-1)+21*(n'+2)))
    + 7*(n'+1)`.  Inducts across the fold; each step is a multiple of 7 T so no
    rounding is lost. -/
theorem tcount_rowLoop3MeasuredUpto (w n' N numWin : Nat) (a ainv : Nat → Nat) :
    ∀ n, EGate.tcount (rowLoop3MeasuredUpto w (n' + 1) N numWin a ainv n)
      = n * (2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1)) := by
  intro n
  induction n with
  | zero => simp [rowLoop3MeasuredUpto, EGate.tcount, Gate.tcount]
  | succ k ih =>
      rw [rowLoop3MeasuredUpto_succ, tcount_seq, ih]
      -- the per-step T-count (from `toffoli_cGcMulEncodeGateControlledLocal`'s inner `htc`).
      have hstep : EGate.tcount
          (cGcMulEncodeGateControlledLocal w (n' + 1) (a k) (ainv k) N numWin)
          = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1) := by
        have hb := toffoli_cGcMulEncodeGateControlledLocal w n' (a k) (ainv k) N numWin
        -- reconstruct tcount = 7 * toffoli from the divisibility already proven inside.
        unfold EGate.toffoli at hb
        -- `tcount = 7 * (tcount / 7)` because tcount is a multiple of 7 (encode adapters T-free,
        -- inner multiplier T-count is `7 *` its Toffoli).  Prove tcount directly.
        show EGate.tcount (EGate.seq (EGate.base (gcEncodeIn w (n' + 1) numWin))
            (EGate.seq (cGcMulInPlace w (n' + 1) (a k) (ainv k) N numWin)
              (EGate.base (gcEncodeOut w (n' + 1) numWin))))
          = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1)
        rw [tcount_seq, tcount_seq]
        have hin : EGate.tcount (EGate.base (gcEncodeIn w (n' + 1) numWin)) = 0 := by
          show Gate.tcount (gcEncodeIn w (n' + 1) numWin) = 0
          show Gate.tcount (Gate.seq (swapCascade (fun i => (n' + 1) - 1 - i)
              (fun i => gcYBase (n' + 1) + i) (n' + 1)) (Gate.X (gcCtrl w (n' + 1) numWin))) = 0
          show Gate.tcount (swapCascade (fun i => (n' + 1) - 1 - i)
              (fun i => gcYBase (n' + 1) + i) (n' + 1)) + Gate.tcount (Gate.X (gcCtrl w (n' + 1) numWin)) = 0
          rw [tcount_swapCascade]; rfl
        have hout : EGate.tcount (EGate.base (gcEncodeOut w (n' + 1) numWin)) = 0 := by
          show Gate.tcount (gcEncodeOut w (n' + 1) numWin) = 0
          show Gate.tcount (Gate.seq (Gate.X (gcCtrl w (n' + 1) numWin))
              (swapCascade (fun i => (n' + 1) - 1 - i) (fun i => gcYBase (n' + 1) + i) (n' + 1))) = 0
          show Gate.tcount (Gate.X (gcCtrl w (n' + 1) numWin))
              + Gate.tcount (swapCascade (fun i => (n' + 1) - 1 - i)
                  (fun i => gcYBase (n' + 1) + i) (n' + 1)) = 0
          rw [tcount_swapCascade]; rfl
        have hmip : EGate.tcount (cGcMulInPlace w (n' + 1) (a k) (ainv k) N numWin)
            = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1) := by
          show EGate.tcount (cGcMulN w (n' + 1) (a k) N numWin numWin)
              + EGate.tcount (EGate.base (cGcSwap w (n' + 1) numWin))
              + EGate.tcount (cGcMulN w (n' + 1) (N - ainv k) N numWin numWin)
            = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1)
          have hsw : EGate.tcount (EGate.base (cGcSwap w (n' + 1) numWin)) = 7 * (n' + 1) := by
            show Gate.tcount (cSwapCascade (cGcLocalCtrl w (n' + 1) numWin) target_idx
              (fun i => gcYBase (n' + 1) + i) (n' + 1)) = 7 * (n' + 1)
            rw [tcount_cSwapCascade]
          rw [tcount_cGcMulN, tcount_cGcMulN, hsw]; ring
        rw [hin, hout, hmip]; ring
      rw [hstep]; ring

/-- **HEADLINE (COUNT, HONEST MEASURED n-track)** -- closed-form Toffoli count
    of the whole measured loop3 exponentiation fold:

        M * (2 * (numWin * (2 * (2^w - 1) + 3 * (n' + 2))) + (n' + 1)).

    HONEST: this is the MEASURED n-track, CONSERVATIVE (the per-multiply
    `cGcMulEncodeGateControlledLocal` charges TWO Babbush lookups per window -- an
    ~2x over-count vs the paper's single-lookup accounting).  A FULL exponentiation
    is `M` multiplies, so the count is LARGE (M ~ len of the exponent) -- we do NOT
    force-carry loop1's numeral `736656750`. -/
theorem toffoli_rowLoop3Measured (w n' N numWin M : Nat) (a ainv : Nat → Nat) :
    EGate.toffoli (rowLoop3Measured w (n' + 1) N numWin M a ainv)
      = M * (2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n' + 2))) + (n' + 1)) := by
  unfold EGate.toffoli rowLoop3Measured
  rw [tcount_rowLoop3MeasuredUpto,
      show M * (2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1))
        = (M * (2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n' + 2))) + (n' + 1))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-============================================================================
  PART 4 -- Non-vacuity witness (concrete tiny params).
============================================================================-/

/-- *** NON-VACUITY (value).**  A concrete tiny instance discharges ALL hypotheses
    of `rowLoop3Measured_value_unit_true` and checks the fold-product value by
    `decide`.  `w = 1, n' = 1` (so `bits = 2`), `numWin = 2`, `N = 3`, `M = 2`
    multipliers `a = [2, 2]` with inverses `ainv = [2, 2]` (`2*2 = 4 = 1 mod 3`),
    unit input `x = 1`, control ON.  The residue register decodes to
    `foldMulProd 3 [2,2] 2 = (2 * (2 * 1 mod 3) mod 3) = (2 * 2) mod 3 = 1`. -/
theorem rowLoop3Measured_value_witness :
    EGate.applyNat
        (rowLoop3Measured 1 2 3 2 2
          (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0))
        (cGcEncodedState 1 2 2 1 1)
      = cGcEncodedState 1 2 2 (foldMulProd 3 (fun k => [2, 2].getD k 0) 2) 1 :=
  rowLoop3Measured_value_unit_true 1 1 3 2 2
    (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro k hk; interval_cases k <;> exact ⟨by decide, by decide⟩)

/-- The fold-product value at the witness pins concretely: `foldMulProd 3 [2,2] 2 = 1`. -/
theorem foldMulProd_witness_value :
    foldMulProd 3 (fun k => [2, 2].getD k 0) 2 = 1 := by decide

/-- The measured Toffoli count at the witness params pins to a concrete value:
    `M=2, numWin=2, w=1, n'=1` gives
    `2 * (2 * (numWin * (2 * (2^1 - 1) + 3 * (1 + 2))) + (1 + 1))
       = 2 * (2 * (2 * (2*1 + 9)) + 2) = 2 * (2 * 22 + 2) = 2 * 46 = 92`. -/
theorem toffoli_rowLoop3Measured_witness_value :
    EGate.toffoli (rowLoop3Measured 1 (1 + 1) 3 2 2
      (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0)) = 92 := by
  rw [toffoli_rowLoop3Measured 1 1 3 2 2
    (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0)]
  norm_num

/-============================================================================
  PART 5 -- WIRING NOTE (loop2 -> loop3 exponent register) and the EXPONENTIATION
  OBSTACLE (HONEST-STOP).
============================================================================-/

/-! ## Exponent wiring to loop2 (cited, proven UNCONDITIONAL elsewhere)

  The exponent `E` that loop3 exponentiates by is loop2's REDUCED dlog sum,
  routed into a contiguous bit-per-wire block by
  `FormalRV.Shor.CFS.CoherentDlogResidue.routeAccToExp` and the
  reduced-S reconstruction `coherentDlogResidue_reconstruction` (both proven
  UNCONDITIONAL there).  So the exponent-in-register encoding this fold consumes
  (the `|e> = E` register in the coherent template `CFS.residueInitState`, wires
  `[eBase, eBase+M)`) is the SAME object loop2 produces.  We CITE that wiring and
  do NOT re-prove it here.

  ## EXPONENTIATION OBSTACLE (the HONEST-STOP; the value above is a PRODUCT, not a
     per-bit exponentiation)

  The value `rowLoop3Measured_value` is a fold over a schedule of multipliers `a k`,
  controlled by the SINGLE internal ancilla `cGcLocalCtrl w bits numWin`, whose
  value the encoded state `cGcEncodedState ... x cval` presets ONCE (`cval`) and
  which every step's round-trip law
  (`cGcMulEncodeGateControlledLocal_apply_true/false`) carries UNCHANGED to the
  output (`cGcEncodedState ... y cval`).  Therefore:

    * control ON  (`cval=1`): the fold multiplies by EVERY `a k`, landing
      `(prod_{k<M} a k) * x mod N`;
    * control OFF (`cval=0`): the fold is the identity.

  A FULL modular EXPONENTIATION `g^E mod N = prod_k (a k)^{E.testBit k}` (with
  `a k := g^(2^k) mod N`) requires step `k` to fire iff `E.testBit k` -- i.e. a
  DIFFERENT control per step, `E.testBit k`, on the SAME wire.  The precise missing
  bridge is:

    (OBSTACLE) `cGcMulEncodeGateControlledLocal`'s value laws are stated on the
      ENCODED input `cGcEncodedState ... x cval`, whose control is a fixed internal
      ancilla, and are NOT parameterized by an EXTERNAL, per-step exponent-register
      bit `E.testBit k`.  To thread `E`, one would need a variant whose control is
      read from the exponent wire `eBase + k` (like the coherent
      `CFS.coherentMulStep = controlGate flag anc (multiply)`, which conditions on
      the EXTERNAL flag `eBase+k`), together with a measured analogue of
      `controlGate_applyNat` that (a) masks the exponent bit into `cGcLocalCtrl`
      before the multiply and (b) restores `cGcLocalCtrl` clean after -- the
      `gidneyAdderMeasuredControlled = ctrlMaskRead ; gidneyAdderMeasured` masking
      pattern lifted to the WHOLE `cGcMulEncodeGateControlledLocal`.  That routed /
      masked controlled-multiply-on-an-external-bit theorem is NOT provided by
      `cGcMulEncodeGateControlledLocal` (which controls on its own ancilla), so the
      per-bit exponentiation value does NOT thread from the reused pieces alone.

  What IS closed here (all `#verify_clean`): the measured loop3 fold OBJECT
  (`rowLoop3Measured`), its exact measured n-track Toffoli COUNT
  (`toffoli_rowLoop3Measured`), and the fold PRODUCT value on the fixed-control
  encoding (`rowLoop3Measured_value` and its unit specialization) -- the honest
  per-multiply reuse of `cGcMulEncodeGateControlledLocal`, minus the per-bit control
  routing named above. -/

end FormalRV.Audit.Gidney2025.RealModexpLoop3Measured

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.rowLoop3MeasuredUpto_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.rowLoop3Measured_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.rowLoop3Measured_value_unit_true
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.tcount_rowLoop3MeasuredUpto
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.toffoli_rowLoop3Measured
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.rowLoop3Measured_value_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.foldMulProd_witness_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Measured.toffoli_rowLoop3Measured_witness_value
