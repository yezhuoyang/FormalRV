/-
  FormalRV.Audit.GidneyEkera2021.RunwayStateLift
  ════════════════════════════════════════════════════════════════════════════
  RUNWAY QUANTUM DEVIATION — ROUND 2: G1 (the gidney2019 core), first increments.
  The runwayAddK circuit's STATE-LEVEL action, tied to the REAL gate via the standard
  `uc_eval_toUCom_acts_on_basis` bridge — the foundational bricks toward discharging
  `RunwayCircuitRealizesOffset` (RunwayBornWeight.lean, round 1).

  ───────────────────────────────────────────────────────────────────────────
  STEP-0 (what G1 needs, and what EXISTS).  `runwayAddK gSep k : Nat → Gate`
  (KSegment.lean:44) is a PURE REVERSIBLE Gate (`Gate.seq` of per-segment Cuccaro adders
  `segAdd = cuccaro_n_bit_adder_full (gSep+1) (segBase …)`; only X/CX/CCX, no measurement).
  Round 1 flagged it as "only classical `Gate.applyNat`" — but being a well-typed Gate it
  ALSO lifts to a `uc_eval` state action.  The enablers are ALL already proven:
    • `runwayAddK_wellTyped gSep k (0<k) : Gate.WellTyped (runwayWidthK gSep k) (runwayAddK gSep k)`
      (WellTyped.lean:37) — the exact precondition of the bridge.
    • `uc_eval_toUCom_acts_on_basis dim g (h_wt) f : uc_eval (Gate.toUCom dim g) * f_to_vec dim f
        = f_to_vec dim (Gate.applyNat g f)` (Correctness.lean:229) — the generic Gate→state lift.
  So the state-lift is DIRECT (mirrors the coset side's `cosetMulFamily_acts_on_mulInput`,
  WindowedCosetFamily.lean:230, and `ehWindowInPlaceReducedAtMul_on_cosetBandStateTwo` which
  proves the coset oracle's `uc_eval` action DIRECTLY — the honest bar for G1).

  ───────────────────────────────────────────────────────────────────────────
  WHAT THIS FILE DELIVERS (round 2 — two PROVEN circuit-tied bricks + upgraded scaffold).
    • `runwayAddK_acts_on_basis` — **★ THE STATE-LIFT** (the increment the round-2 prompt named):
      `uc_eval (toUCom (runwayAddK)) · |f⟩ = |applyNat (runwayAddK) f⟩` on every basis state,
      via the real gate + its proven well-typedness.  runwayAddK now has genuine QUANTUM state
      semantics, not "only classical applyNat".
    • `runwayAddK_acts_on_superposition` — the LINEAR lift: `uc_eval` distributes over any
      superposition `∑ x, c x · |g x⟩`, sending each basis term to its classical image (exactly
      how the coset side acts on its double-sum coset state).  The second brick.
    • `runwayOutputState` — the ACTUAL circuit output state `uc_eval (toUCom (runwayAddK)) · ψin`.
    • `RunwayOutputRealizesOffset` + `runway_output_realizes_imp_wrapBad` — the UPGRADED,
      circuit-grounded scaffold (replaces round-1's abstract `ψ = runwayOffsetState`): the
      offset-register MARGINAL of the REAL circuit output equals `runwayOffsetState`.  The
      state-lift makes the output CONCRETE; this isolates the remaining gap to the marginal.

  ───────────────────────────────────────────────────────────────────────────
  WHAT REMAINS (G1' — the isolated construction; HONEST gap-map, NO fake theorem).
  Discharging `RunwayOutputRealizesOffset` needs, mirroring the coset side EXACTLY:
    (a) the offset↦footprint injective EMBEDDING (the runway analog of `bandEmbed2AtMul`) and
        the input offset-superposition state over it;
    (b) the offset-register MARGINAL as `bornWeightOn` over that embedding image + a Born-weight
        factorization (the analog of `cosetBandStateTwoAtMul_bornWeightOn_image_factor`) — NOT a
        density partial trace.  ⚠ VERIFIED (STEP-0): DensitySem has NO partial-trace-to-a-subregister
        operator (the DenIII finding), and the coset side needs none — it uses this explicit-embedding
        Born-weight technique.  So G1' is NOT partial-trace-infra-blocked; it is a CONSTRUCTION.
    (c) that `applyNat (runwayAddK)` acts on the offset register as a PERMUTATION (from
        `runwayAddK_exact` / `kRunwayOccupancy`), so the uniform superposition is preserved and the
        wrap lands on the all-ones offset — the genuine gidney2019 approximate-permutation content.
  Substantial (multi-round), but achievable — the coset side is the proof-of-existence.  Round 2
  lands the two state-lift bricks + the upgraded scaffold; (a)–(c) are the next rounds.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.RunwayBornWeight
import FormalRV.Arithmetic.Correctness

namespace FormalRV.Audit.GidneyEkera2021.RunwayStateLift

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
  (runwayAddK runwayWidthK runwayAddK_wellTyped)
open FormalRV.Audit.GidneyEkera2021.RunwayBornWeight
  (runwayOffsetState runwayWrapBad runwayOffsetState_wrapBad_bornWeight)

/-! ## §1. The state-lift — runwayAddK's uc_eval action on a basis state. -/

/-- **★ ROUND-2 INCREMENT — THE STATE-LIFT.**  The runway adder's `uc_eval` matrix acts on
    every basis state exactly as its classical `Gate.applyNat`:
    `uc_eval (toUCom (runwayAddK gSep k)) · |f⟩ = |applyNat (runwayAddK gSep k) f⟩`.
    Proven via the REAL gate and its already-proven well-typedness (`runwayAddK_wellTyped`) through
    the generic bridge `uc_eval_toUCom_acts_on_basis` — the exact analog of the coset side's
    `cosetMulFamily_acts_on_mulInput`.  runwayAddK now has genuine quantum state semantics. -/
theorem runwayAddK_acts_on_basis (gSep k : Nat) (hk : 0 < k) (f : Nat → Bool) :
    uc_eval (Gate.toUCom (runwayWidthK gSep k) (runwayAddK gSep k))
        * f_to_vec (runwayWidthK gSep k) f
      = f_to_vec (runwayWidthK gSep k) (Gate.applyNat (runwayAddK gSep k) f) :=
  uc_eval_toUCom_acts_on_basis (runwayWidthK gSep k) (runwayAddK gSep k)
    (runwayAddK_wellTyped gSep k hk) f

/-! ## §2. The linear lift — runwayAddK's uc_eval action on a superposition. -/

/-- **ROUND-2 INCREMENT — THE SUPERPOSITION LIFT.**  By linearity of `uc_eval`, the runway
    adder sends any superposition `∑ x, c x · |g x⟩` to `∑ x, c x · |applyNat (runwayAddK) (g x)⟩`
    — each basis term to its classical image.  This is exactly how the coset side lifts the oracle
    over its double-sum coset state; the runway analog is generic over the index set. -/
theorem runwayAddK_acts_on_superposition (gSep k : Nat) (hk : 0 < k)
    {ι : Type*} (S : Finset ι) (c : ι → ℂ) (g : ι → Nat → Bool) :
    uc_eval (Gate.toUCom (runwayWidthK gSep k) (runwayAddK gSep k))
        * (∑ x ∈ S, c x • f_to_vec (runwayWidthK gSep k) (g x))
      = ∑ x ∈ S, c x • f_to_vec (runwayWidthK gSep k) (Gate.applyNat (runwayAddK gSep k) (g x)) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_smul, runwayAddK_acts_on_basis gSep k hk (g x)]

/-! ## §3. The upgraded, circuit-grounded realization scaffold (isolates the G1' marginal gap). -/

/-- The **ACTUAL** runway adder output state — `uc_eval (toUCom (runwayAddK gSep k)) · ψin` — for a
    footprint input state `ψin`.  Concrete (not abstract) thanks to §1/§2. -/
noncomputable def runwayOutputState (gSep k : Nat)
    (ψin : Matrix (Fin (2 ^ runwayWidthK gSep k)) (Fin 1) ℂ) :
    Matrix (Fin (2 ^ runwayWidthK gSep k)) (Fin 1) ℂ :=
  -- (this Matrix type is `FormalRV.SQIRPort.QState (2 ^ runwayWidthK gSep k)` unfolded; the raw
  -- form is used so matrix-mult `HMul` synthesises, matching the coset oracle-state convention.)
  uc_eval (Gate.toUCom (runwayWidthK gSep k) (runwayAddK gSep k)) * ψin

/-- **SCAFFOLD (upgraded, circuit-grounded — NOT proven).**  The offset-register MARGINAL `m` of
    the REAL runway-adder output on input `ψin` equals `runwayOffsetState gpad`.  Unlike round-1's
    `RunwayCircuitRealizesOffset` (`ψ = runwayOffsetState` for an UNSPECIFIED ψ), this references
    the actual `uc_eval (toUCom (runwayAddK …))` output (made concrete by §1/§2).  The remaining
    gap (G1', file header) is to CONSTRUCT `m` as the coset-style offset embedding + Born-weight
    marginal and prove this value — no density partial trace (verified absent-but-unneeded).
    Carried as an explicit `Prop`, never asserted proven. -/
def RunwayOutputRealizesOffset (gSep k gpad : Nat)
    (ψin : Matrix (Fin (2 ^ runwayWidthK gSep k)) (Fin 1) ℂ)
    (m : Matrix (Fin (2 ^ runwayWidthK gSep k)) (Fin 1) ℂ → FormalRV.SQIRPort.QState (2 ^ gpad)) :
    Prop :=
  m (runwayOutputState gSep k ψin) = runwayOffsetState gpad

/-- **The proven Born-weight increment discharges the REAL circuit output's wrap weight, GIVEN the
    marginal realization.**  If the offset-marginal of the actual runway-adder output realizes the
    offset state (G1'), its wrap-bad Born weight is `1/2^gpad`.  Honest split: the Born-weight value
    is PROVEN (round 1); the circuit output is CONCRETE (§1/§2); only the marginal (G1') is assumed.
    This upgrades round-1's `runway_circuit_wrapBad_bornWeight` from an abstract ψ to the REAL
    `uc_eval (toUCom (runwayAddK …))` output. -/
theorem runway_output_realizes_imp_wrapBad (gSep k gpad : Nat)
    (ψin : Matrix (Fin (2 ^ runwayWidthK gSep k)) (Fin 1) ℂ)
    (m : Matrix (Fin (2 ^ runwayWidthK gSep k)) (Fin 1) ℂ → FormalRV.SQIRPort.QState (2 ^ gpad))
    (h : RunwayOutputRealizesOffset gSep k gpad ψin m) :
    bornWeightOn (m (runwayOutputState gSep k ψin)) (runwayWrapBad gpad) = 1 / (2 ^ gpad : ℝ) := by
  rw [h]
  exact runwayOffsetState_wrapBad_bornWeight gpad

#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayStateLift.runwayAddK_acts_on_basis
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayStateLift.runwayAddK_acts_on_superposition
#verify_clean FormalRV.Audit.GidneyEkera2021.RunwayStateLift.runway_output_realizes_imp_wrapBad

end FormalRV.Audit.GidneyEkera2021.RunwayStateLift
