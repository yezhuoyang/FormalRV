/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3Exp
  ==============================================================================
  MILESTONE 3 (MEASURED n-track) -- loop3 as a REGISTER-CONTROLLED modular
  EXPONENTIATION on the MEASURED / EGate.applyNat track, per-bit CLOSED.
  (arXiv:2505.15917)

  ## Goal (the whole point of this round)

  Close loop3's PER-BIT EXPONENTIATION value: a fold of measured controlled
  multiplies where step `k` fires iff the EXTERNAL exponent bit `E.testBit k`
  (at wire `eBase + k`), NOT a fixed internal ancilla.  So the accumulated value
  is `prod_{k<M} (a k) ^ (E.testBit k)` mod `N` -- the residue `g^E mod N` when
  the schedule is `a k := g^(2^k) mod N` -- on the object's OWN `EGate.applyNat`.

  ## How the last round's OBSTACLE is resolved (RealModexpLoop3Measured.lean Part 5)

  The obstacle was that `cGcMulEncodeGateControlledLocal` conditions on its
  INTERNAL ancilla `cGcLocalCtrl`, preset once by `cGcEncodedState ... x cval` and
  carried unchanged, so a pure fold reads the SAME control every step (a PRODUCT,
  not an exponentiation).  The FIX the last round named -- "mask the external bit
  into the control before each multiply, restore it clean after" -- is EXACTLY the
  already-verified `FormalRV.Shor.GidneyRoutedStage.routedStageAt`:

      routedStageAt m j w bits a ainv N numWin
        = CX(j, m + cGcLocalCtrl) ; shift m (cGcMulEncodeGateControlledLocal)
                                  ; CX(j, m + cGcLocalCtrl)

  The first CX LOADS the external bit at wire `j` into the (clean) local control,
  the shifted multiply fires iff that bit, and the second CX XORs it back CLEAN
  (`routedStageAt_apply`: work register -> `encode (if jval then (a*x)%N else x)`,
  local control RESTORED to 0, and every wire `p < m` PRESERVED).  The two CNOTs
  are Toffoli-FREE.  That is precisely the masked controlled-multiply-on-an-
  external-bit whose ABSENCE was the last round's HONEST-STOP -- it now exists.

  We take `j := eBase + k` (the k-th exponent-bit wire, all inside `[0, m)`) and
  FOLD `routedStageAt` over `k`.  Because each stage PRESERVES the whole exponent
  register `[0, m)` and re-lands the work half-line as a clean `cGcEncodedState`,
  the exponentiation invariant threads exactly as the COHERENT template
  `CFS.coherentResidueSeqUpto_correct` threads it (external per-bit flag + frame).

  ## What is CLOSED here (all `#verify_clean`)

    * `extCtrlMul` / `extCtrlMul_value` -- one masked per-bit step; multiplies by
      `a k` iff `E.testBit k`, restores the control, preserves `[0, m)`.
    * `rowLoop3Exp` / `rowLoop3Exp_value` (HEADLINE) -- the fold's work register =
      `cGcEncodedState (expFold a E N M) 0` = `prod_{k<M} (a k)^{E.testBit k}` mod
      `N`, on the object's OWN `EGate.applyNat`; the exponent register threaded
      unchanged.  This is the PER-BIT EXPONENTIATION -- the last round's PRODUCT is
      now genuinely selected by `E`.
    * `toffoli_rowLoop3Exp` (HONEST count) -- `M *` the per-multiply
      `cGcMulEncodeGateControlledLocal` Toffoli (routing CNOTs free); LARGE, we do
      NOT force-carry loop1's `736656750`.
    * non-vacuity witness (tiny params, mixed exponent bits, `decide`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.GidneyRoutedStage
import FormalRV.Shor.CFS.CoherentResidueFold

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3Exp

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
open FormalRV.Shor.GidneyRoutedStage

/-============================================================================
  PART 1 -- The masked per-bit step and the exponentiation fold object.

  `extCtrlMul` is the masked controlled multiply on the EXTERNAL exponent-bit
  wire `eBase + k` -- literally the verified routed stage with the QPE control
  taken to be the k-th exponent wire.  The work register sits at offset `m`; the
  exponent register `[0, m)` hosts the bit wires `eBase + k`.
============================================================================-/

/-- **One masked per-bit multiply step.**  The verified routed stage
    `routedStageAt` with the routing control taken to be the k-th exponent-bit
    wire `eBase + k` (so `j := eBase + k`).  The two CNOTs mask `E.testBit k` into
    the clean local control, the shifted multiply by `a k` fires iff that bit, and
    the control is restored clean -- exactly the last round's missing bridge. -/
def extCtrlMul (m w bits a ainv N numWin eBase k : Nat) : EGate :=
  routedStageAt m (eBase + k) w bits a ainv N numWin

/-- **The measured loop3 EXPONENTIATION fold** (first `n` steps).  Step `k` masks
    the exponent bit `E.testBit k` (wire `eBase + k`) into the local control and
    multiplies by `a k` mod `N` iff the bit is set.  Left-fold shape, mirroring
    `CFS.coherentResidueSeqUpto`, on the masked measured step. -/
def rowLoop3ExpUpto (m w bits N numWin eBase : Nat) (a ainv : Nat → Nat) (n : Nat) : EGate :=
  (List.range n).foldl
    (fun G k => EGate.seq G
      (extCtrlMul m w bits (a k) (ainv k) N numWin eBase k)) (EGate.base Gate.I)

/-- **The measured loop3 EXPONENTIATION fold** over all `M` exponent bits. -/
def rowLoop3Exp (m w bits N numWin eBase M : Nat) (a ainv : Nat → Nat) : EGate :=
  rowLoop3ExpUpto m w bits N numWin eBase a ainv M

/-- The fold splits off its last step (the standard `foldl`-over-`range` unfold). -/
private theorem rowLoop3ExpUpto_succ (m w bits N numWin eBase : Nat) (a ainv : Nat → Nat) (n : Nat) :
    rowLoop3ExpUpto m w bits N numWin eBase a ainv (n + 1)
      = EGate.seq (rowLoop3ExpUpto m w bits N numWin eBase a ainv n)
          (extCtrlMul m w bits (a n) (ainv n) N numWin eBase n) := by
  unfold rowLoop3ExpUpto
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-============================================================================
  PART 2 -- The classical per-bit exponentiation accumulator.

  `expFold a E N n = (prod_{k<n} (a k)^{E.testBit k}) mod N` -- the running
  per-bit-selected product.  This is `g^E mod N` when `a k := g^(2^k) mod N`
  (each set bit `k` contributes the factor `a k = g^(2^k)`), the genuine
  modular exponentiation, NOT the "all bits set" product of the last round.
============================================================================-/

/-- The running per-bit exponentiation product mod `N`: step `k` multiplies by
    `a k` iff `E.testBit k`, else keeps the accumulator.  Mirrors `partialProd`
    (the coherent template's accumulator) with the schedule `a` abstract. -/
def expFold (N : Nat) (a : Nat → Nat) (E : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if E.testBit k then (a k) * expFold N a E k % N else expFold N a E k

theorem expFold_lt (N : Nat) (a : Nat → Nat) (E : Nat) (hN : 1 < N) : ∀ n, expFold N a E n < N
  | 0 => hN
  | k + 1 => by
      simp only [expFold]
      split
      · exact Nat.mod_lt _ (by omega)
      · exact expFold_lt N a E hN k

/-============================================================================
  PART 3 -- The masked-step VALUE law.

  On a state whose work half-line encodes `x` (control clean) and whose bit wire
  `eBase + k < m` carries `E.testBit k`, the step lands the work register at
  `encode (if E.testBit k then (a k * x)%N else x)` (control restored clean) and
  PRESERVES every wire `p < m` (all the other exponent bits).
============================================================================-/

/-- **ONE MASKED PER-BIT MULTIPLY VALUE** -- pure reuse of the verified
    routed-stage law `routedStageAt_apply`, with the routing control the exponent
    wire `eBase + k`.  When `E.testBit k` the step multiplies the work value by
    `a k` mod `N`; otherwise it is the identity on the work register; either way
    the control is restored clean and every wire `p < m` (all other exponent bits)
    is preserved.  This is the last round's missing external-per-bit control. -/
theorem extCtrlMul_value (m w n N numWin eBase k x : Nat) (a ainv : Nat → Nat) (E : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hx : x < N) (hainv : ainv k < N) (h_inv : (a k) * ainv k % N = 1)
    (g : Nat → Bool) (hjm : eBase + k < m) (hj : g (eBase + k) = E.testBit k)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n + 1) numWin x 0 q) :
    (∀ q, EGate.applyNat (extCtrlMul m w (n + 1) (a k) (ainv k) N numWin eBase k) g (m + q)
        = cGcEncodedState w (n + 1) numWin (if E.testBit k then (a k * x) % N else x) 0 q)
    ∧ (∀ p, p < m →
        EGate.applyNat (extCtrlMul m w (n + 1) (a k) (ainv k) N numWin eBase k) g p = g p) := by
  unfold extCtrlMul
  exact routedStageAt_apply m (eBase + k) w n (a k) (ainv k) N numWin x (E.testBit k)
    hw hN hN2 hbw hx hainv h_inv g hjm hj hg_work

/-============================================================================
  PART 4 -- THE EXPONENTIATION FOLD VALUE (HEADLINE).

  Threading the exponentiation invariant (mirror of `coherentResidueSeqUpto_correct`):
  after `n` steps the work register encodes `expFold a E N n`, the control is
  clean, and every wire `p < m` -- in particular every exponent bit `eBase + k`
  -- is unchanged.  Requires the exponent register to sit below the work offset
  (`eBase + M <= m`) so every bit wire stays inside the preserved `[0, m)`.
============================================================================-/

/-- **THE MEASURED LOOP3 EXPONENTIATION FOLD INVARIANT** on the object's OWN
    `EGate.applyNat`.  Running the first `n <= M` masked steps on a state whose
    work half-line encodes `x0 = 1` (control clean) and whose exponent bits
    `eBase + k` (`k < M`, all `< m`) carry `E.testBit k`, lands the work register
    at `cGcEncodedState (x0-scaled expFold n) 0` and PRESERVES every wire `p < m`.
    Inducts on `n`, applying `extCtrlMul_value` once per step -- the per-bit
    control is genuinely `E.testBit k`, so the product is EXPONENTIATION. -/
theorem rowLoop3ExpUpto_value (m w n' N numWin eBase M x0 : Nat) (a ainv : Nat → Nat) (E : Nat)
    (hw : 0 < w) (hN : 1 < N) (hN2 : N ≤ 2 ^ (n' + 1)) (hbw : numWin * w = n' + 1)
    (hx0 : x0 < N) (heM : eBase + M ≤ m)
    (hinv : ∀ k, k < M → ainv k < N ∧ (a k) * ainv k % N = 1)
    (g : Nat → Bool)
    (hg_exp : ∀ k, k < M → g (eBase + k) = E.testBit k)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n' + 1) numWin x0 0 q) :
    ∀ n, n ≤ M →
      (∀ q, EGate.applyNat (rowLoop3ExpUpto m w (n' + 1) N numWin eBase a ainv n) g (m + q)
          = cGcEncodedState w (n' + 1) numWin (expFold N a E n * x0 % N) 0 q)
      ∧ (∀ p, p < m →
          EGate.applyNat (rowLoop3ExpUpto m w (n' + 1) N numWin eBase a ainv n) g p = g p) := by
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨fun q => ?_, fun p _ => ?_⟩
      · -- 0 steps = identity EGate; work register still encodes `x0 = expFold 0 * x0`.
        show EGate.applyNat (EGate.base Gate.I) g (m + q)
          = cGcEncodedState w (n' + 1) numWin (expFold N a E 0 * x0 % N) 0 q
        rw [EGate.applyNat, Gate.applyNat_I,
            show expFold N a E 0 = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt hx0]
        exact hg_work q
      · show EGate.applyNat (EGate.base Gate.I) g p = g p
        rw [EGate.applyNat, Gate.applyNat_I]
  | succ n ih =>
      intro hn
      have hnM : n < M := by omega
      obtain ⟨ihwork, ihframe⟩ := ih (by omega)
      -- name the after-`n`-steps state
      set fn := EGate.applyNat (rowLoop3ExpUpto m w (n' + 1) N numWin eBase a ainv n) g with hfn
      -- the exponent bit `eBase + n` survives `n` steps (it is `< m`), still `= E.testBit n`
      have hjn : fn (eBase + n) = E.testBit n := by
        rw [ihframe (eBase + n) (by omega)]; exact hg_exp n hnM
      obtain ⟨hi_lt, hi_inv⟩ := hinv n hnM
      -- apply the masked step on `fn` (whose work half-line encodes `expFold n * x0`)
      have hstep := extCtrlMul_value m w n' N numWin eBase n (expFold N a E n * x0 % N) a ainv E
        hw (by omega) hN2 hbw (Nat.mod_lt _ (by omega)) hi_lt hi_inv fn (by omega) hjn ihwork
      obtain ⟨stepwork, stepframe⟩ := hstep
      -- unfold the fold's last step
      have hsucc := rowLoop3ExpUpto_succ m w (n' + 1) N numWin eBase a ainv n
      refine ⟨fun q => ?_, fun p hp => ?_⟩
      · -- work register: multiply by `a n` iff `E.testBit n` -- the exponentiation step
        have hval : EGate.applyNat (rowLoop3ExpUpto m w (n' + 1) N numWin eBase a ainv (n + 1)) g (m + q)
            = EGate.applyNat (extCtrlMul m w (n' + 1) (a n) (ainv n) N numWin eBase n) fn (m + q) := by
          rw [hsucc]; rfl
        rw [hval, stepwork q]
        -- reconcile the classical accumulator: `(if bit then a*(P*x0) else P*x0) = expFold (n+1) * x0`
        congr 2
        by_cases hb : E.testBit n
        · rw [if_pos hb, show expFold N a E (n + 1) = (a n) * expFold N a E n % N from by
                simp only [expFold, if_pos hb]]
          -- `(a n * (expFold n * x0 % N)) % N = ((a n * expFold n % N) * x0) % N`
          rw [Nat.mul_mod (a n) (expFold N a E n * x0 % N) N, Nat.mod_mod,
              ← Nat.mul_mod, Nat.mul_mod ((a n) * expFold N a E n % N) x0 N, Nat.mod_mod,
              ← Nat.mul_mod, Nat.mul_assoc]
        · rw [if_neg hb, show expFold N a E (n + 1) = expFold N a E n from by
                simp only [expFold, if_neg hb]]
      · -- every wire `p < m` preserved (in particular all exponent bits)
        have hval : EGate.applyNat (rowLoop3ExpUpto m w (n' + 1) N numWin eBase a ainv (n + 1)) g p
            = EGate.applyNat (extCtrlMul m w (n' + 1) (a n) (ainv n) N numWin eBase n) fn p := by
          rw [hsucc]; rfl
        rw [hval, stepframe p hp]; exact ihframe p hp

/-- **HEADLINE (whole-fold EXPONENTIATION value)** -- from the unit work
    encoding `x0 = 1`, the measured loop3 fold over all `M` exponent bits lands
    the work register at `cGcEncodedState (expFold a E N M) 0`, i.e. the residue
    `prod_{k<M} (a k)^(E.testBit k)` mod `N` = `g^E mod N` for the schedule
    `a k := g^(2^k) mod N` -- on the object's OWN `EGate.applyNat`, with every
    exponent-bit wire threaded through unchanged.  The PER-BIT EXPONENTIATION. -/
theorem rowLoop3Exp_value (m w n' N numWin eBase M : Nat) (a ainv : Nat → Nat) (E : Nat)
    (hw : 0 < w) (hN : 1 < N) (hN2 : N ≤ 2 ^ (n' + 1)) (hbw : numWin * w = n' + 1)
    (heM : eBase + M ≤ m)
    (hinv : ∀ k, k < M → ainv k < N ∧ (a k) * ainv k % N = 1)
    (g : Nat → Bool)
    (hg_exp : ∀ k, k < M → g (eBase + k) = E.testBit k)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n' + 1) numWin 1 0 q) :
    (∀ q, EGate.applyNat (rowLoop3Exp m w (n' + 1) N numWin eBase M a ainv) g (m + q)
        = cGcEncodedState w (n' + 1) numWin (expFold N a E M) 0 q)
    ∧ (∀ p, p < m → EGate.applyNat (rowLoop3Exp m w (n' + 1) N numWin eBase M a ainv) g p = g p) := by
  unfold rowLoop3Exp
  obtain ⟨hwork, hframe⟩ := rowLoop3ExpUpto_value m w n' N numWin eBase M 1 a ainv E
    hw hN hN2 hbw (by omega) heM hinv g hg_exp hg_work M (le_refl M)
  refine ⟨fun q => ?_, hframe⟩
  rw [hwork q, Nat.mul_one, Nat.mod_eq_of_lt (expFold_lt N a E hN M)]

/-============================================================================
  PART 5 -- COUNT (HONEST -- the MEASURED n-track).  HEADLINE.

  Each masked step is one `routedStageAt`, whose Toffoli count EQUALS the inner
  `cGcMulEncodeGateControlledLocal` (the two routing CNOTs are T-free).  A full
  exponentiation is `M` multiplies, so the fold count is `M *` that -- LARGE; we
  do NOT force-carry loop1's numeral `736656750`.
============================================================================-/

private theorem tcount_seq (a b : EGate) :
    EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-- Per-step T-count: `routedStageAt`'s tcount = `cGcMulEncodeGateControlledLocal`'s
    (routing CNOTs T-free), i.e. `2*(numWin*(14*(2^w-1)+21*(n'+2))) + 7*(n'+1)`. -/
private theorem tcount_extCtrlMul (m w n' N numWin eBase k : Nat) (a ainv : Nat → Nat) :
    EGate.tcount (extCtrlMul m w (n' + 1) (a k) (ainv k) N numWin eBase k)
      = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1) := by
  -- `extCtrlMul = routedStageAt = CX ; shift m mul ; CX`; the two routing CNOTs are T-free,
  -- so its tcount is exactly `shiftEGate m mul`'s tcount = `mul`'s (tcount is shift-invariant).
  show EGate.tcount (routedStageAt m (eBase + k) w (n' + 1) (a k) (ainv k) N numWin)
    = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1)
  show Gate.tcount (Gate.CX (eBase + k) (m + cGcLocalCtrl w (n' + 1) numWin))
      + (EGate.tcount (FormalRV.Shor.EGateShift.shiftEGate m
            (cGcMulEncodeGateControlledLocal w (n' + 1) (a k) (ainv k) N numWin))
        + Gate.tcount (Gate.CX (eBase + k) (m + cGcLocalCtrl w (n' + 1) numWin)))
    = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1)
  rw [FormalRV.Shor.EGateShift.tcount_shiftEGate]
  have hinner : EGate.tcount (cGcMulEncodeGateControlledLocal w (n' + 1) (a k) (ainv k) N numWin)
      = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1) := by
    -- Prove the encode-gate tcount directly via the structural expansion (same shape as the
    -- source file's `htc`); the encode adapters are T-free, the inner multiply is `7 *` its Toffoli.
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
  rw [hinner]; simp [Gate.tcount]

/-- The exponentiation fold T-count: `M *` the per-multiply T-count. -/
theorem tcount_rowLoop3ExpUpto (m w n' N numWin eBase : Nat) (a ainv : Nat → Nat) :
    ∀ n, EGate.tcount (rowLoop3ExpUpto m w (n' + 1) N numWin eBase a ainv n)
      = n * (2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1)) := by
  intro n
  induction n with
  | zero => simp [rowLoop3ExpUpto, EGate.tcount, Gate.tcount]
  | succ k ih =>
      rw [rowLoop3ExpUpto_succ, tcount_seq, ih, tcount_extCtrlMul m w n' N numWin eBase k a ainv]
      ring

/-- **HEADLINE (COUNT, HONEST MEASURED n-track)** -- closed-form Toffoli count
    of the whole measured loop3 EXPONENTIATION fold:

        M * (2 * (numWin * (2 * (2^w - 1) + 3 * (n' + 2))) + (n' + 1)).

    HONEST: the routing CNOTs are Toffoli-FREE, so the per-step cost is exactly
    `cGcMulEncodeGateControlledLocal`'s -- CONSERVATIVE (two Babbush lookups per
    window, ~2x over the paper's single-lookup accounting).  A FULL exponentiation
    is `M` controlled multiplies, so the count is LARGE (M ~ len of the exponent);
    we do NOT force-carry loop1's numeral `736656750`. -/
theorem toffoli_rowLoop3Exp (m w n' N numWin eBase M : Nat) (a ainv : Nat → Nat) :
    EGate.toffoli (rowLoop3Exp m w (n' + 1) N numWin eBase M a ainv)
      = M * (2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n' + 2))) + (n' + 1)) := by
  unfold EGate.toffoli rowLoop3Exp
  rw [tcount_rowLoop3ExpUpto,
      show M * (2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n' + 2))) + 7 * (n' + 1))
        = (M * (2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n' + 2))) + (n' + 1))) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-============================================================================
  PART 6 -- Non-vacuity witness (concrete tiny params, MIXED exponent bits).
============================================================================-/

/-- The concrete tiny witness state: work half-line at offset `m = 8` encodes
    `x0 = 1` (control clean, `cval = 0`), exponent bits at `eBase = 0` carry
    `E = 2 = 0b10` (bit0 = 0, bit1 = 1), everything else `false`. -/
def witnessState : Nat → Bool := fun p =>
  if 8 ≤ p then cGcEncodedState 1 2 2 1 0 (p - 8)
  else (2 : Nat).testBit p

/-- The witness state encodes the work register `x0 = 1` on the whole half-line. -/
private theorem witnessState_work : ∀ q, witnessState (8 + q) = cGcEncodedState 1 2 2 1 0 q := by
  intro q; simp only [witnessState, if_pos (Nat.le_add_right 8 q), Nat.add_sub_cancel_left]

/-- The witness state carries `E = 2`'s bits at `eBase = 0`: wire `k` = `(2).testBit k`. -/
private theorem witnessState_exp : ∀ k, k < 2 → witnessState (0 + k) = (2 : Nat).testBit k := by
  intro k hk
  rw [Nat.zero_add]
  show (if 8 ≤ k then cGcEncodedState 1 2 2 1 0 (k - 8) else (2 : Nat).testBit k) = (2 : Nat).testBit k
  rw [if_neg (by omega)]

/-- *** NON-VACUITY (per-bit exponentiation).**  A concrete tiny instance
    discharges ALL hypotheses of `rowLoop3Exp_value` and pins the work-register
    result.  `w = 1, n' = 1` (`bits = 2`), `numWin = 2`, `N = 3`, `M = 2`, work
    offset `m = 8`, `eBase = 0`, schedule `a = [2, 2]`, inverses `ainv = [2, 2]`
    (`2*2 = 4 = 1 mod 3`), exponent `E = 2 = 0b10` (bit0 = 0, bit1 = 1).  The
    per-bit product is `expFold 3 [2,2] 2 2 = a 1 ^ 1 = 2 mod 3` (ONLY bit 1 fires
    -- genuine per-bit selection, NOT the "all bits" product which would be 1). -/
theorem rowLoop3Exp_value_witness :
    (∀ q, EGate.applyNat
        (rowLoop3Exp 8 1 2 3 2 0 2 (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0))
        witnessState (8 + q)
      = cGcEncodedState 1 2 2 (expFold 3 (fun k => [2, 2].getD k 0) 2 2) 0 q)
    ∧ (∀ p, p < 8 → EGate.applyNat
        (rowLoop3Exp 8 1 2 3 2 0 2 (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0))
        witnessState p = witnessState p) :=
  rowLoop3Exp_value 8 1 1 3 2 0 2
    (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro k hk; interval_cases k <;> exact ⟨by decide, by decide⟩)
    witnessState witnessState_exp witnessState_work

/-- The per-bit exponentiation value at the witness pins concretely: only bit 1 of
    `E = 2` fires, so `expFold 3 [2,2] 2 2 = 2` -- NOT the last round's "all bits
    set" product `foldMulProd 3 [2,2] 2 = 1`.  This is what makes it EXPONENTIATION. -/
theorem expFold_witness_value :
    expFold 3 (fun k => [2, 2].getD k 0) 2 2 = 2 := by decide

/-- The measured Toffoli count at the witness params pins to a concrete value:
    `M = 2, numWin = 2, w = 1, n' = 1` gives
    `2 * (2 * (2 * (2*(2^1-1) + 3*(1+2))) + (1+1)) = 2 * (2*(2*(2+9)) + 2)
       = 2 * (2*22 + 2) = 2 * 46 = 92` (the routing CNOTs add 0 Toffoli). -/
theorem toffoli_rowLoop3Exp_witness_value :
    EGate.toffoli (rowLoop3Exp 8 1 (1 + 1) 3 2 0 2
      (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0)) = 92 := by
  rw [toffoli_rowLoop3Exp 8 1 1 3 2 0 2
    (fun k => [2, 2].getD k 0) (fun k => [2, 2].getD k 0)]
  norm_num

/-============================================================================
  PART 7 -- WIRING NOTE (loop2 -> loop3 exponent register).  The obstacle is CLOSED.
============================================================================-/

/-! ## Exponent wiring to loop2 (cited, proven UNCONDITIONAL elsewhere)

  The exponent `E` that loop3 exponentiates by is loop2's REDUCED dlog sum, routed
  into a contiguous bit-per-wire block by
  `FormalRV.Shor.CFS.CoherentDlogResidue.routeAccToExp` (used in
  `CoherentDlogResidueVec.lean` as `dlogLoop1 ; routeAccToExp ; ...`), which lands
  the exponent bits at wires `[eBase, eBase + M)`.  We CITE that wiring; this file
  consumes exactly that encoding (`hg_exp : g (eBase + k) = E.testBit k`) and does
  NOT re-prove it.

  ## The last round's EXPONENTIATION OBSTACLE is now CLOSED

  Last round (`RealModexpLoop3Measured.lean`) closed only a PRODUCT: a fold of
  `cGcMulEncodeGateControlledLocal` reads its FIXED internal control every step, so
  it multiplies by EVERY `a k` (control 1) or NONE (control 0) -- never a per-bit
  selection.  The HONEST-STOP named the exact missing bridge: "a variant whose
  control is read from the exponent wire `eBase + k`, ... masks the exponent bit
  into `cGcLocalCtrl` before the multiply and restores it clean after -- the
  `gidneyAdderMeasuredControlled = ctrlMaskRead ; ...` masking pattern lifted to the
  WHOLE `cGcMulEncodeGateControlledLocal`."

  That bridge is `FormalRV.Shor.GidneyRoutedStage.routedStageAt` (two CNOTs mask the
  external bit into the local control and un-mask it), verified there
  (`routedStageAt_apply`).  Taking the external bit to be `eBase + k` and folding it
  (`extCtrlMul` / `rowLoop3Exp`) threads the genuine per-bit invariant
  `expFold a E N n = prod_{k<n} (a k)^(E.testBit k) mod N` (`rowLoop3Exp_value`),
  and the witness (`rowLoop3Exp_value_witness` + `expFold_witness_value = 2 <> 1`)
  shows the selection is real.  The per-bit MODULAR EXPONENTIATION is CLOSED on the
  measured object's OWN `EGate.applyNat`, at the honest measured n-track count
  (`toffoli_rowLoop3Exp`).  What remains BEYOND this file: the routed stage keeps
  the CONSERVATIVE two-lookups-per-window count, and the coherent QFT / seed
  transport are separate threads (cited, not in scope here). -/

end FormalRV.Audit.Gidney2025.RealModexpLoop3Exp

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.extCtrlMul_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.rowLoop3ExpUpto_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.rowLoop3Exp_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.tcount_rowLoop3ExpUpto
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.toffoli_rowLoop3Exp
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.rowLoop3Exp_value_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.expFold_witness_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3Exp.toffoli_rowLoop3Exp_witness_value
