/-
  FormalRV.Shor.GidneyRoutedStage — a REAL routed QPE-controlled measured stage: an actual `EGate`
  that routes an external QPE phase qubit `j` into the LOCAL control of the controlled encoded Gidney
  multiplier, applies the (shifted) multiplier, and un-routes the control.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The controlled encoded multiplier `cGcMulEncodeGateControlledLocal` (GidneyControlledEncode) is
  controlled by a LOCAL gadget ancilla `cGcLocalCtrl`, NOT a QPE wire.  A real measured-QPE stage must
  be controlled by an actual QPE phase qubit.  This module builds that stage as the concrete `EGate`

      `routedStageAt m j = CNOT(j, m+cGcLocalCtrl) ; shift m (cGcMulEncodeGateControlledLocal) ; CNOT(j, m+cGcLocalCtrl)`

  where the work register sits at offset `m` (the QPE register is `[0,m)`, the work register
  `[m, m + (bits+cGcAnc))`).  The two CNOTs COPY the QPE bit `j` onto the local control (initially 0)
  and then UN-COPY it (restoring the local control to 0), so the stage:
    • QPE bit `j = 1` ⟹ work register `encode x ↦ encode (a·x)%N`, local control restored to 0;
    • QPE bit `j = 0` ⟹ EXACT identity on the encoded work register, local control restored to 0;
    • the QPE register `[0,m)` is PRESERVED (the CNOTs never write it; the shifted multiplier frames it).

  This is a genuine syntactic `EGate` — NOT an abstract `stageAt`, NOT `.rev.family`, NOT a reversible
  `control`.  All results are BASIS-LEVEL (`EGate.applyNat` on one `f : Nat → Bool`); no channel/density
  claim.  The Toffoli count equals the encoded multiplier's (the two CNOTs are T-free); it stays
  CONSERVATIVE (two lookups per window — not Cain/Xu's single-lookup `2^{q_a}` accounting).

  Uses the reusable `shiftEGate` (constant qubit-offset relabel of a measured `EGate`, lifting
  `Arithmetic.GateShift.shiftGate` through `EGate` with its transport law / frame / well-typedness /
  count-invariance) from `FormalRV.Shor.EGateShift`.  No `sorry`, no `native_decide`, no axioms beyond
  the prelude (`#verify_clean`).
-/
import FormalRV.Shor.GidneyControlledEncode
import FormalRV.Shor.EGateShift

namespace FormalRV.Shor.GidneyRoutedStage

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.Shor.EGateShift
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledEncode

/-! ## §1. `shiftEGate` (relabel a measured `EGate` by `+m`) now lives in `FormalRV.Shor.EGateShift`
    — opened above with its transport law / frame / well-typedness / count invariance. -/

/-! ## §2. Local-control accessors for the CONTROLLED encoded input state. -/

/-- The local-control wire of `cGcEncodedState` carries `decide (cval = 1)`. -/
theorem cGcEncodedState_localCtrl (w bits numWin x cval : Nat) :
    cGcEncodedState w bits numWin x cval (cGcLocalCtrl w bits numWin) = decide (cval = 1) := by
  simp only [cGcEncodedState, update_eq]

/-- Off the local-control wire, `cGcEncodedState` does not depend on `cval`. -/
theorem cGcEncodedState_off (w bits numWin x cval q : Nat) (h : q ≠ cGcLocalCtrl w bits numWin) :
    cGcEncodedState w bits numWin x cval q = cGcEncodedState w bits numWin x 0 q := by
  simp only [cGcEncodedState, update_neq _ _ _ _ h]

/-! ## §3. The REAL routed QPE-controlled stage and its basis-level laws. -/

/-- **The routed QPE-controlled measured stage** (a genuine syntactic `EGate`):
    `CNOT(j, m+cGcLocalCtrl) ; shift m (cGcMulEncodeGateControlledLocal) ; CNOT(j, m+cGcLocalCtrl)`.
    The QPE register is `[0,m)` (control qubit `j`); the work register is `[m, m+(bits+cGcAnc))`. -/
def routedStageAt (m j w bits a ainv N numWin : Nat) : EGate :=
  EGate.seq (EGate.base (Gate.CX j (m + cGcLocalCtrl w bits numWin)))
    (EGate.seq (shiftEGate m (cGcMulEncodeGateControlledLocal w bits a ainv N numWin))
      (EGate.base (Gate.CX j (m + cGcLocalCtrl w bits numWin))))

/-- **The routed-stage CORE.**  Given the work register (whole half-line `[m,∞)`, `0` beyond the
    multiplier footprint) holds `cGcEncodedState x 0`, the QPE bit `j` holds `jval` (`= decide(cval'=1)`),
    and the multiplier maps `cGcEncodedState x cval' ↦ cGcEncodedState result cval'`, the routed stage
    lands `cGcEncodedState result 0` on the work register (local control restored to 0) and PRESERVES
    the whole QPE register `[0,m)`. -/
private theorem routedStageAt_core (m j w n a ainv N numWin x result cval' : Nat) (jval : Bool)
    (g : Nat → Bool) (_hbw : numWin * w = n + 1) (hjm : j < m)
    (hjval : g j = jval) (hjc : jval = decide (cval' = 1))
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n + 1) numWin x 0 q)
    (hmul : EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
        (cGcEncodedState w (n + 1) numWin x cval')
      = cGcEncodedState w (n + 1) numWin result cval') :
    (∀ q, EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g (m + q)
        = cGcEncodedState w (n + 1) numWin result 0 q)
    ∧ (∀ p, p < m → EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g p = g p) := by
  set mul := cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin with hmuldef
  set g1 := EGate.applyNat (EGate.base (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin))) g with hg1eq
  set g2 := EGate.applyNat (shiftEGate m mul) g1 with hg2eq
  have hchain : EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g
      = Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) g2 := rfl
  -- the target of the routing CNOT starts at 0
  have hg_mcLC : g (m + cGcLocalCtrl w (n + 1) numWin) = false := by
    have h := hg_work (cGcLocalCtrl w (n + 1) numWin)
    rw [cGcEncodedState_localCtrl] at h; simpa using h
  -- first CNOT: `g1 = update g (m+cLC) jval`
  have hg1 : g1 = update g (m + cGcLocalCtrl w (n + 1) numWin) jval := by
    rw [hg1eq]
    show Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) g = _
    rw [Gate.applyNat_CX, hg_mcLC, hjval]
    congr 1; cases jval <;> rfl
  -- the down-shifted register fed to the multiplier is exactly `cGcEncodedState x cval'`
  have hdown : (fun q => g1 (q + m)) = cGcEncodedState w (n + 1) numWin x cval' := by
    funext q
    rw [hg1]
    by_cases hq : q = cGcLocalCtrl w (n + 1) numWin
    · rw [hq, show cGcLocalCtrl w (n + 1) numWin + m = m + cGcLocalCtrl w (n + 1) numWin from by omega,
          update_eq, hjc, ← cGcEncodedState_localCtrl]
    · rw [update_neq _ _ _ _ (show q + m ≠ m + cGcLocalCtrl w (n + 1) numWin by omega),
          cGcEncodedState_off w (n + 1) numWin x cval' q hq,
          show q + m = m + q from by omega, hg_work q]
  have hg2_work : ∀ q, g2 (m + q) = cGcEncodedState w (n + 1) numWin result cval' q := by
    intro q
    rw [hg2eq, show m + q = q + m from by omega, applyNat_shiftEGate_at, hdown, hmul]
  have hg2_qpe : ∀ p, p < m → g2 p = g p := by
    intro p hp
    rw [hg2eq, shiftEGate_frame m mul g1 p hp, hg1, update_neq _ _ _ _ (by omega)]
  -- second CNOT restores the control: `g2 (m+cLC) = jval`, `g2 j = jval`, xor = false
  have hg2_mcLC : g2 (m + cGcLocalCtrl w (n + 1) numWin) = jval := by
    rw [hg2_work, cGcEncodedState_localCtrl, ← hjc]
  have hg2_j : g2 j = jval := by rw [hg2_qpe j hjm, hjval]
  have hout : EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g
      = update g2 (m + cGcLocalCtrl w (n + 1) numWin) false := by
    rw [hchain, Gate.applyNat_CX, hg2_mcLC, hg2_j]
    congr 1; cases jval <;> rfl
  refine ⟨fun q => ?_, fun p hp => ?_⟩
  · -- work register ends at `cGcEncodedState result 0`
    rw [hout]
    by_cases hq : q = cGcLocalCtrl w (n + 1) numWin
    · rw [hq, update_eq, cGcEncodedState_localCtrl]; rfl
    · rw [update_neq _ _ _ _ (show m + q ≠ m + cGcLocalCtrl w (n + 1) numWin by omega),
          hg2_work q, cGcEncodedState_off w (n + 1) numWin result cval' q hq]
  · -- QPE register preserved
    rw [hout, update_neq _ _ _ _ (show p ≠ m + cGcLocalCtrl w (n + 1) numWin by omega), hg2_qpe p hp]

/-- **★ ROUTED STAGE, QPE BIT 1 ★** — with the QPE control qubit `j = 1`, the local control initially
    `0`, and the work register encoding `x`, the routed stage maps the work register to `encode (a·x)%N`,
    restores the local control to `0`, and PRESERVES the whole QPE register `[0,m)`. -/
theorem routedStageAt_apply_true (m j w n a ainv N numWin x : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hx : x < N) (hainv : ainv < N) (h_inv : a * ainv % N = 1)
    (g : Nat → Bool) (hjm : j < m) (hj : g j = true)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n + 1) numWin x 0 q) :
    (∀ q, EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g (m + q)
        = cGcEncodedState w (n + 1) numWin ((a * x) % N) 0 q)
    ∧ (∀ p, p < m → EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g p = g p) :=
  routedStageAt_core m j w n a ainv N numWin x ((a * x) % N) 1 true g hbw hjm hj rfl hg_work
    (cGcMulEncodeGateControlledLocal_apply_true w n a ainv N numWin x hw hN hN2 hbw hx hainv h_inv)

/-- **★ ROUTED STAGE, QPE BIT 0 ★** — with the QPE control qubit `j = 0`, the local control initially
    `0`, and the work register encoding `x`, the routed stage is the EXACT identity on the encoded work
    register, restores the local control to `0`, and PRESERVES the whole QPE register `[0,m)`.
    (No `a⁻¹` hypotheses: the multiplier's controlled swap does not fire.) -/
theorem routedStageAt_apply_false (m j w n a ainv N numWin x : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hx : x < N)
    (g : Nat → Bool) (hjm : j < m) (hj : g j = false)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n + 1) numWin x 0 q) :
    (∀ q, EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g (m + q)
        = cGcEncodedState w (n + 1) numWin x 0 q)
    ∧ (∀ p, p < m → EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g p = g p) :=
  routedStageAt_core m j w n a ainv N numWin x x 0 false g hbw hjm hj rfl hg_work
    (cGcMulEncodeGateControlledLocal_apply_false w n a ainv N numWin x hw hN hN2 hbw hx)

/-- **★ ROUTED STAGE, COMBINED if-then (suitable as a `stageAt j`) ★** — with QPE bit `j` holding
    `jval`, the local control initially `0`, and the work register encoding `x`, the routed stage maps
    the work register to `encode (if jval then (a·x)%N else x)`, restores the local control to `0`, and
    PRESERVES the whole QPE register `[0,m)`.  A genuine per-basis-value characterization of the stage. -/
theorem routedStageAt_apply (m j w n a ainv N numWin x : Nat) (jval : Bool)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hx : x < N) (hainv : ainv < N) (h_inv : a * ainv % N = 1)
    (g : Nat → Bool) (hjm : j < m) (hj : g j = jval)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n + 1) numWin x 0 q) :
    (∀ q, EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g (m + q)
        = cGcEncodedState w (n + 1) numWin (if jval then (a * x) % N else x) 0 q)
    ∧ (∀ p, p < m → EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) g p = g p) := by
  cases jval with
  | true =>
      simpa using routedStageAt_apply_true m j w n a ainv N numWin x hw hN hN2 hbw hx hainv h_inv g hjm hj hg_work
  | false =>
      simpa using routedStageAt_apply_false m j w n a ainv N numWin x hw hN hN2 hbw hx g hjm hj hg_work

/-! ## §4. WellTypedAt + the exact (CONSERVATIVE) Toffoli count on the exact routed `EGate`. -/

/-- **Well-typedness** of the routed stage at the full dimension `m + (bits + cGcAnc w bits)`:
    the CNOTs are in range (`j < m`, `cGcLocalCtrl < bits+cGcAnc`), the shifted multiplier is
    well-typed by `shiftEGate_wellTypedAt`. -/
theorem routedStageAt_wellTypedAt (m j w n a ainv N numWin : Nat)
    (hbw : numWin * w = n + 1) (hjm : j < m) :
    EGate.WellTypedAt (m + ((n + 1) + cGcAnc w (n + 1)))
      (routedStageAt m j w (n + 1) a ainv N numWin) := by
  have hcLC_lt : cGcLocalCtrl w (n + 1) numWin < (n + 1) + cGcAnc w (n + 1) := by
    simp only [cGcLocalCtrl, gcCtrl, cGcAnc, gcYBase, adder_n_qubits, hbw]; omega
  have hCX : Gate.WellTyped (m + ((n + 1) + cGcAnc w (n + 1)))
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) :=
    ⟨by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hCX
  · exact shiftEGate_wellTypedAt m ((n + 1) + cGcAnc w (n + 1))
      (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
      (cGcMulEncodeGateControlledLocal_wellTypedAt_canonical w n a ainv N numWin hbw)
  · exact hCX

/-- **★ THE ROUTED-STAGE TOFFOLI COUNT ★** — identical to `cGcMulEncodeGateControlledLocal`
    (the two routing CNOTs are T-free): `2·numWin·(2·(2^w−1)+3·(bits+1)) + bits`.  CONSERVATIVE
    (two lookups per window; NOT Cain/Xu's single-lookup `2^{q_a}` accounting). -/
theorem toffoli_routedStageAt (m j w n a ainv N numWin : Nat) :
    EGate.toffoli (routedStageAt m j w (n + 1) a ainv N numWin)
      = 2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n + 2))) + (n + 1) := by
  have h : EGate.toffoli (routedStageAt m j w (n + 1) a ainv N numWin)
      = EGate.toffoli (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin) := by
    unfold EGate.toffoli
    congr 1
    show Gate.tcount (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin))
        + (EGate.tcount (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin))
          + Gate.tcount (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))
      = EGate.tcount (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
    rw [tcount_shiftEGate]; simp [Gate.tcount]
  rw [h]; exact toffoli_cGcMulEncodeGateControlledLocal w n a ainv N numWin

end FormalRV.Shor.GidneyRoutedStage

-- ✅ (`shiftEGate` transport / frame / well-typedness / count-invariance now verified in
--    `FormalRV.Shor.EGateShift`.)
-- ✅ ★ the REAL routed QPE-controlled measured stage (a genuine EGate) — basis-level value laws:
#verify_clean FormalRV.Shor.GidneyRoutedStage.routedStageAt_apply_true
#verify_clean FormalRV.Shor.GidneyRoutedStage.routedStageAt_apply_false
#verify_clean FormalRV.Shor.GidneyRoutedStage.routedStageAt_apply
-- ✅ well-typedness (at m + (bits+cGcAnc)) and the exact CONSERVATIVE Toffoli count on the routed EGate:
#verify_clean FormalRV.Shor.GidneyRoutedStage.routedStageAt_wellTypedAt
#verify_clean FormalRV.Shor.GidneyRoutedStage.toffoli_routedStageAt
