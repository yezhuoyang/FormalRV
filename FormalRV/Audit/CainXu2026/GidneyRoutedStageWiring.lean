/-
  FormalRV.Audit.CainXu2026.GidneyRoutedStageWiring — the CONCRETE routed QPE-controlled measured
  Gidney stage for Cain/Xu, as a real `BaseCom` (`EGate.toCom` of the routed `EGate`), with its
  well-typedness and its density-channel = routed-basis-semantics bridge.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `cainxuGidneyRoutedStageAt … m j` is `EGate.toCom` of `GidneyRoutedStage.routedStageAt` at QPE stage
  index `j`, using the Cain/Xu per-oracle multiplier power `a^(2^(revIndex m j)) mod N` (exactly the
  power `cainxuGidneyMeasuredIterate` uses).  It is a GENUINE concrete measured `BaseCom` stage
  CONTROLLED BY the real QPE phase qubit `j` (routed in/out with CNOTs) — NOT `.rev.family`, NOT a
  reversible `control`, NOT an abstract `stageAt`.  `cainxuGidneyRoutedStageAt_channel_basis` shows its
  density channel acts EXACTLY as the routed `EGate`'s Boolean semantics on every basis state (via
  `eGate_toCom_basis`), and `GidneyRoutedStage.routedStageAt_apply` characterizes that semantics
  (QPE bit 1 ↦ multiply, QPE bit 0 ↦ identity, QPE register preserved, local control restored to 0).

  ── THE NAMED MEASURED-QPE FACTORING TRANSPORT (width blocker RESOLVED) ──────────────────────────
  This stage lives at the CONTROLLED work width `(n+1) + cGcAnc w (n+1) = 5·(n+1)+w+9`, WIDER than the
  UNCONTROLLED `cainxuGidneyMeasuredDim = 4·(n+1)+w+7` (it hosts the local control + source register),
  so it cannot use the older `cainxu_gidney_named_measuredQPE_of_output_eq` (hardwired to the narrower
  `cainxuGidneyMeasuredAnc`).  We resolve this DIRECTLY: `cainxu_gidney_routed_named_measuredQPE_of_output_eq`
  instantiates the anc-GENERIC transport `MeasuredQPECircuit.shor_factoring_succeeds_named_measuredQPE_of_output_eq`
  at `cGcAnc w (n+1)`, with the CONCRETE routed measured stage `cainxuGidneyRoutedStageAt` as `stageAt`
  and the reversible `GidneyControlledRevFamily.cGcRevFamily` (a padding of `windowedModNEncodeGate` to
  `cGcAnc`, `.mmi` = arithmetic-derived `ModMulImpl`, NO free oracle) as the modular-multiplier family.
  The probability ranges over the NAMED object; the ONLY remaining semantic hypothesis is `h_output`
  (an OUTPUT-STATE equality on ONE input — NOT a full channel/superoperator equality).

  Discharging `h_output` — the coherent/density proof that the measured routed stages produce the
  reversible QPE final state — is the remaining wall; this is NOT yet type A.  Resource accounting stays
  CONSERVATIVE (two lookups per window; NOT Cain/Xu's single-lookup `2^{q_a}` accounting).

  ── THIS ROUTED STAGE IS A GIDNEY-BASED FILL-IN, NOT A PAPER-FAITHFUL RECONSTRUCTION ────────────────
  QianXu/CainXu (arXiv:2603.28627) specifies the controlled modular multiplier at the algorithm level
  but does NOT pin down a concrete reversible/measured circuit for it (the per-window lookup-add,
  ancilla layout, and controlled-carry uncompute are UNDER-SPECIFIED in the paper).  Everything here is
  therefore a COMPLETION built from Gidney's temporary-AND windowed-multiplier machinery — a Gidney-based
  fill-in of QianXu's under-specified construction, NOT a reconstruction of a circuit the paper actually
  writes down.  Two consequences for how the claims should be read:
    • Every Gidney-derived gadget below (the routed controlled multiplier, the two-lookup Bennett
      cleanup, the measured-carry uncompute) is a fill-in BEYOND what QianXu specifies; do not read it
      as "the paper's circuit, verified."
    • The resource language is deliberately CONSERVATIVE and is NOT paper-resource-faithful: our
      construction reads each window's table TWICE (Bennett uncompute) whereas QianXu's `2^{q_a}`
      accounting assumes a SINGLE lookup per window.  The two-lookup fill-in is not a faithful witness of
      QianXu's cost unless a separate single-lookup-vs-two-lookup resource bridge is proved; none is
      claimed here.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyRoutedStage
import FormalRV.Shor.GidneyControlledRevFamily
import FormalRV.Shor.MeasuredQPECircuit
import FormalRV.Shor.MeasuredQPEOutputDecomp
import FormalRV.Shor.MeasuredQPELadderDecomp
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Shor.MeasuredQPE
import FormalRV.Shor.MeasuredEqRevShorFactoring
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.BQAlgo.MultiplierInstances
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledEncode
open FormalRV.Shor.EGateShift
open FormalRV.Shor.GidneyRoutedStage
open FormalRV.Shor.MeasuredStageCoherence
open FormalRV.BQAlgo.WindowedShorConnection
open FormalRV.Shor.GidneyControlledRevFamily
open FormalRV.Shor.MeasuredEqRevShorFactoring
open FormalRV.Shor.MeasuredQPE
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.Shor.MeasuredQPEOutputDecomp
open FormalRV.Shor.MeasuredQPELadderDecomp
open FormalRV.NumberTheory.ShorFactoring
open VerifiedShor
open Matrix

/-- Total dimension of the routed (CONTROLLED) Cain/Xu stage: the `m` QPE qubits plus the CONTROLLED
    work register `(n+1) + cGcAnc w (n+1)` (wider than the uncontrolled `cainxuGidneyMeasuredDim`). -/
abbrev cainxuGidneyRoutedDim (w n m : Nat) : Nat := m + ((n + 1) + cGcAnc w (n + 1))

/-- The Cain/Xu per-oracle multiplier for QPE stage `j`: `a^(2^(revIndex m j)) mod N` (identical to
    `cainxuGidneyMeasuredIterate`'s per-iterate power, at oracle index `revIndex m j`). -/
def cainxuRoutedPower (N a m j : Nat) : Nat := (a ^ (2 ^ revIndex m j)) % N

/-- **★ THE CONCRETE ROUTED QPE-CONTROLLED MEASURED STAGE (Cain/Xu) ★** — `EGate.toCom` of the real
    routed stage `routedStageAt` at QPE stage `j`, with the per-oracle power `cainxuRoutedPower`
    (inverse `modInv N …` driving the second Bennett pass).  A genuine measured `BaseCom` controlled
    by the REAL QPE phase qubit `j` via routing CNOTs — NO abstract oracle, NO reversible `control`. -/
noncomputable def cainxuGidneyRoutedStageAt (w n numWin N a m j : Nat) :
    BaseCom (cainxuGidneyRoutedDim w n m) :=
  EGate.toCom (cainxuGidneyRoutedDim w n m)
    (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
      (modInv N (a ^ (2 ^ revIndex m j))) N numWin)

/-- **Well-typedness** of the routed `EGate` underlying the Cain/Xu measured stage, at the controlled
    total dimension `m + ((n+1) + cGcAnc w (n+1))`. -/
theorem cainxuGidneyRoutedStageAt_wellTypedAt (w n numWin N a m j : Nat)
    (hbw : numWin * w = n + 1) (hjm : j < m) :
    EGate.WellTypedAt (cainxuGidneyRoutedDim w n m)
      (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
        (modInv N (a ^ (2 ^ revIndex m j))) N numWin) :=
  routedStageAt_wellTypedAt m j w n (cainxuRoutedPower N a m j)
    (modInv N (a ^ (2 ^ revIndex m j))) N numWin hbw hjm

/-- **★ THE ROUTED STAGE'S DENSITY CHANNEL = ITS ROUTED-EGATE BASIS SEMANTICS ★** — for every
    computational basis state `f`, the concrete measured `BaseCom` stage `cainxuGidneyRoutedStageAt`
    sends `|f⟩⟨f|` to `|routedStageAt-output⟩⟨…|`: the measured stage acts EXACTLY as the routed
    `EGate`'s Boolean semantics (via `eGate_toCom_basis`), and that semantics is characterized
    per-basis-value by `GidneyRoutedStage.routedStageAt_apply`.  (Channel-on-DIAGONAL-basis level; the
    named measured-QPE factoring transport IS built — `cainxu_gidney_routed_named_measuredQPE_of_stage_prefix`
    — modulo the per-stage prefix coherence obligation.) -/
theorem cainxuGidneyRoutedStageAt_channel_basis (w n numWin N a m j : Nat)
    (hbw : numWin * w = n + 1) (hjm : j < m) (f : Nat → Bool) :
    c_eval (cainxuGidneyRoutedStageAt w n numWin N a m j)
        (f_to_vec (cainxuGidneyRoutedDim w n m) f
          * (f_to_vec (cainxuGidneyRoutedDim w n m) f)ᴴ)
      = f_to_vec (cainxuGidneyRoutedDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) f)
        * (f_to_vec (cainxuGidneyRoutedDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) f))ᴴ :=
  eGate_toCom_basis (cainxuGidneyRoutedDim w n m) _
    (cainxuGidneyRoutedStageAt_wellTypedAt w n numWin N a m j hbw hjm) f

/-! ## §2. The per-oracle inverse law + the concrete routed-stage basis action for Cain/Xu. -/

/-- **The Cain/Xu routed stage's basis action** — specializes `routedStageAt_apply` to the per-oracle
    power `a^(2^(revIndex m j)) mod N`, discharging the modular-inverse law
    `(a^(2^(revIndex m j)) % N) · modInv N (a^(2^(revIndex m j))) % N = 1` from the base coprimality
    `a·ainv₀ % N = 1` via `mul_pow_mod_one` + `modInv_spec`.  QPE bit `j = 1` ↦ work `encode x`
    multiplies by the per-oracle power; `j = 0` ↦ EXACT identity; QPE register preserved; local control
    restored to 0.  (Basis-level; NO coherence claim — preparation for the future `h_output` proof.) -/
theorem cainxuGidneyRoutedStageAt_apply (w n numWin N a ainv0 m j x : Nat) (jval : Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1))
    (h_inv0 : a * ainv0 % N = 1) (hx : x < N)
    (g : Nat → Bool) (hjm : j < m) (hj : g j = jval)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n + 1) numWin x 0 q) :
    (∀ q, EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) g (m + q)
        = cGcEncodedState w (n + 1) numWin
            (if jval then (cainxuRoutedPower N a m j * x) % N else x) 0 q)
    ∧ (∀ p, p < m → EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) g p = g p) := by
  have hN_pos : 0 < N := by omega
  have hguard : ∃ d, ((a ^ (2 ^ revIndex m j)) * d) % N = 1 :=
    ⟨ainv0 ^ (2 ^ revIndex m j), by
      rw [Nat.mul_mod]; exact mul_pow_mod_one a ainv0 N (2 ^ revIndex m j) hN1 h_inv0⟩
  obtain ⟨h_modinv_lt, h_modinv⟩ := modInv_spec N (a ^ (2 ^ revIndex m j)) hN_pos hguard
  have h_inv' : cainxuRoutedPower N a m j * modInv N (a ^ (2 ^ revIndex m j)) % N = 1 := by
    unfold cainxuRoutedPower; rw [Nat.mod_mul_mod]; exact h_modinv
  exact routedStageAt_apply m j w n (cainxuRoutedPower N a m j) (modInv N (a ^ (2 ^ revIndex m j)))
    N numWin x jval hw hN_pos (by omega) hbw hx h_modinv_lt h_inv' g hjm hj hg_work

/-! ## §3. ★ THE NAMED MEASURED-QPE FACTORING TRANSPORT for the CONCRETE routed Cain/Xu stage ★ —
    at the CONTROLLED work width `cGcAnc`, modulo exactly the output-state equality `h_output`. -/

/-- **★ NAMED measured-QPE object, CONCRETE routed Cain/Xu stage (INTERMEDIATE toward type A) ★** —
    instantiates the anc-generic named-object transport
    `MeasuredQPECircuit.shor_factoring_succeeds_named_measuredQPE_of_output_eq` at the CONTROLLED work
    width `cGcAnc w (n+1)`, with the CONCRETE routed measured stage `cainxuGidneyRoutedStageAt` as the
    `stageAt` (NOT an abstract parameter, NOT `.rev.family`) and the reversible `cGcRevFamily` (padded
    `windowedModNEncodeGate`, arithmetic-derived `ModMulImpl` via `.mmi` — NO free oracle) supplying the
    modular-multiplier contract.  IF the named object's density OUTPUT on the Shor initial state equals
    the reversible QPE's pure final density (`h_output` — an OUTPUT-STATE equality on THIS one input,
    NOT a full channel/superoperator equality), THEN the named measured-QPE object factors `N` with
    density success probability `≥ κ/(log₂N)⁴` and a factor exists.  The probability ranges over the
    NAMED object `measuredQPE_var_lsb_from_stageAt m ((n+1)+cGcAnc w (n+1)) (cainxuGidneyRoutedStageAt …)`.
    `h_output` is the ONLY remaining semantic hypothesis; discharging it (the coherent/density proof
    that the measured routed stages produce the reversible QPE final state) is the remaining wall.
    Resource accounting stays CONSERVATIVE (two lookups per window; NOT Cain/Xu's single-lookup). -/
theorem cainxu_gidney_routed_named_measuredQPE_of_output_eq
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (h_output : c_eval
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcAnc w (n + 1))
            (cainxuGidneyRoutedStageAt w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))
        = pureDensity (SQIRPort.uc_eval
            (QPE_var_lsb m ((n + 1) + cGcAnc w (n + 1))
              (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family)
            (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcAnc w (n + 1))
          (cainxuGidneyRoutedStageAt w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_named_measuredQPE_of_output_eq
    (cainxuGidneyRoutedStageAt w n numWin N a m) h_output h_setting
    (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).mmi
    (fun i _ =>
      (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).wellTyped i)
    hN1 hr_even hgood

/-! ## §4. Reducing `h_output` to the CONTROLLED-POWER LADDER coherence obligation. -/

/-- **★ `h_output` FROM THE LADDER OBLIGATION ★** — specializes the generic output decomposition
    `MeasuredQPEOutputDecomp.measuredQPE_pureDensity_of_ladder_output_eq` to the CONCRETE Cain/Xu routed
    stage `cainxuGidneyRoutedStageAt` and the reversible `cGcRevFamily` family.  Produces EXACTLY the
    `h_output` that `cainxu_gidney_routed_named_measuredQPE_of_output_eq` needs, under the LADDER
    hypothesis `h_ladder`: the measured controlled-power ladder of routed stages agrees with the
    reversible ladder `controlled_powers (qpeOracle …)` AFTER the initial Hadamards, on the Shor initial
    density.  This localizes the remaining gap: `h_output` (a full-circuit output equality) is reduced
    to `h_ladder` (the middle-layer ladder coherence) — the `npar_H`/`QFTinv` layers are peeled off. -/
theorem cainxu_gidney_routed_h_output_of_ladder (w n numWin N a ainv0 m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_ladder : c_eval
          (controlledPowersMeasAt m ((n + 1) + cGcAnc w (n + 1))
            (cainxuGidneyRoutedStageAt w n numWin N a m))
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
            (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))
        = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcAnc w (n + 1))
                (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family) m))
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
            (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))) :
    c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcAnc w (n + 1))
          (cainxuGidneyRoutedStageAt w n numWin N a m))
        (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))
      = pureDensity (SQIRPort.uc_eval
          (QPE_var_lsb m ((n + 1) + cGcAnc w (n + 1))
            (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family)
          (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))) :=
  measuredQPE_pureDensity_of_ladder_output_eq m (n + 1) (cGcAnc w (n + 1))
    (cainxuGidneyRoutedStageAt w n numWin N a m)
    (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family
    (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))
    h_ladder

/-- **★ THE CONCRETE ROUTED MEASURED-QPE FACTORING BOUND, MODULO THE LADDER OBLIGATION ★** — chains
    `cainxu_gidney_routed_h_output_of_ladder` into `cainxu_gidney_routed_named_measuredQPE_of_output_eq`.
    The named measured-QPE object built from the CONCRETE routed Cain/Xu stages factors `N` with density
    success probability `≥ κ/(log₂N)⁴` and a factor exists, MODULO exactly the LADDER coherence
    hypothesis `h_ladder` (in place of the full-circuit `h_output`).  Still NOT type A: `h_ladder` — the
    coherent/density proof that the measured routed controlled-power ladder matches the reversible one —
    is the remaining, now more LOCAL, wall.  Resource accounting stays CONSERVATIVE (two lookups/window;
    NOT Cain/Xu's single-lookup accounting). -/
theorem cainxu_gidney_routed_named_measuredQPE_of_ladder
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (h_ladder : c_eval
          (controlledPowersMeasAt m ((n + 1) + cGcAnc w (n + 1))
            (cainxuGidneyRoutedStageAt w n numWin N a m))
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
            (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))
        = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcAnc w (n + 1))
                (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family) m))
          (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
            (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcAnc w (n + 1))
          (cainxuGidneyRoutedStageAt w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  cainxu_gidney_routed_named_measuredQPE_of_output_eq w n numWin N a ainv0 r m
    hw hbits hN1 hN2 h_inv0 h_setting hr_even hgood
    (cainxu_gidney_routed_h_output_of_ladder w n numWin N a ainv0 m hw hbits hN1 hN2 h_inv0 h_ladder)

/-! ## §5. Localizing the ladder obligation to PER-STAGE, PREFIX-STATE coherence. -/

/-- **★ `h_ladder` FROM PER-STAGE PREFIX COHERENCE ★** — derives the monolithic `h_ladder` from the
    per-stage, prefix-state obligation (via `MeasuredQPELadderDecomp.controlledPowersMeas_eq_of_stage_prefix`):
    each concrete routed measured stage `cainxuGidneyRoutedStageAt … j` agrees with the reversible stage
    `reversibleStageAt … j` on the reversible PREFIX density.  Localizes the whole-ladder box to a
    stage-by-stage obligation. -/
theorem cainxu_gidney_routed_h_ladder_of_stage_prefix (w n numWin N a ainv0 m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_stage : ∀ j, j < m →
      c_eval (cainxuGidneyRoutedStageAt w n numWin N a m j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcAnc w (n + 1))
                (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family) j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))))
        = c_eval (reversibleStageAt m (n + 1) (cGcAnc w (n + 1))
              (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcAnc w (n + 1))
                (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family) j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))))) :
    c_eval (controlledPowersMeasAt m ((n + 1) + cGcAnc w (n + 1))
          (cainxuGidneyRoutedStageAt w n numWin N a m))
        (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))
      = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
            (qpeOracle m (n + 1) (cGcAnc w (n + 1))
              (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family) m))
        (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))) :=
  controlledPowersMeas_eq_of_stage_prefix m (n + 1) (cGcAnc w (n + 1))
    (cainxuGidneyRoutedStageAt w n numWin N a m)
    (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family
    (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
      (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))
    (by simp only [cGcAnc]; omega) h_stage

/-- **★ THE CONCRETE ROUTED MEASURED-QPE FACTORING BOUND, MODULO PER-STAGE PREFIX COHERENCE ★** —
    chains `cainxu_gidney_routed_h_ladder_of_stage_prefix` into
    `cainxu_gidney_routed_named_measuredQPE_of_ladder`.  The named measured-QPE object built from the
    CONCRETE routed Cain/Xu stages factors `N` with density success probability `≥ κ/(log₂N)⁴` and a
    factor exists, MODULO the PER-STAGE PREFIX-STATE coherence obligation `h_stage` (in place of the
    monolithic `h_ladder`).  This is the LOCAL shape for closing the proof: attack the coherent
    measured-Gidney-stage theorem ONE stage at a time.  Still NOT type A.  Resource accounting stays
    CONSERVATIVE (two lookups/window; NOT Cain/Xu's single-lookup accounting). -/
theorem cainxu_gidney_routed_named_measuredQPE_of_stage_prefix
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (h_stage : ∀ j, j < m →
      c_eval (cainxuGidneyRoutedStageAt w n numWin N a m j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcAnc w (n + 1))
                (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family) j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))))
        = c_eval (reversibleStageAt m (n + 1) (cGcAnc w (n + 1))
              (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers
              (qpeOracle m (n + 1) (cGcAnc w (n + 1))
                (cGcRevFamily w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family) j))
            (c_eval (Com.embedU (Framework.BaseUCom.npar_H m))
              (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1))))))) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcAnc w (n + 1))
          (cainxuGidneyRoutedStageAt w n numWin N a m))
          (pureDensity (Shor_initial_state m (n + 1) (cGcAnc w (n + 1)))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  cainxu_gidney_routed_named_measuredQPE_of_ladder w n numWin N a ainv0 r m
    hw hbits hN1 hN2 h_inv0 h_setting hr_even hgood
    (cainxu_gidney_routed_h_ladder_of_stage_prefix w n numWin N a ainv0 m
      hw hbits hN1 hN2 h_inv0 h_stage)

/-! ## §6. Basis-level (diagonal) SANITY: the routed measured stage agrees with the reversible family
    on encoded computational basis states. -/

/-- `cGcEncodedState x 0` (local control off) IS the plain canonical encoding `encodeDataZeroAnc`
    (the single `update` at `cGcLocalCtrl` writes the value the encoding already holds there — `0`). -/
private theorem cGcEncodedState_zero_eq_encode (w bits numWin y : Nat)
    (hbits : numWin * w = bits) (hy : y < 2 ^ bits) :
    cGcEncodedState w bits numWin y 0 = encodeDataZeroAnc bits (cGcAnc w bits) y := by
  have hbits_le : bits ≤ cGcLocalCtrl w bits numWin := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, hbits]; omega
  have hlt : cGcLocalCtrl w bits numWin - bits < cGcAnc w bits := by
    simp only [cGcLocalCtrl, gcCtrl, cGcAnc, gcYBase, adder_n_qubits, hbits]; omega
  have hcLC_false : encodeDataZeroAnc bits (cGcAnc w bits) y (cGcLocalCtrl w bits numWin) = false := by
    have h := encodeDataZeroAnc_anc (n := bits) (anc := cGcAnc w bits) (x := y)
      (j := cGcLocalCtrl w bits numWin - bits) hy hlt
    rwa [Nat.add_sub_cancel' hbits_le] at h
  simp only [cGcEncodedState]
  rw [show (decide ((0 : Nat) = 1)) = false from rfl, ← hcLC_false, update_self]

/-- **★ BASIS-LEVEL SANITY (diagonal/rank-one) ★** — on an encoded computational basis state with the
    QPE control qubit `j = 1` and work register `encode x`, the CONCRETE routed MEASURED stage's work
    output agrees, WIRE-BY-WIRE, with the REVERSIBLE padded family's gate `cGcRevEncode.gate` acting on
    the same encoded input: both produce `encode (a^(2^(revIndex m j)) · x mod N)`.  This checks that the
    measured routed construction uses the SAME per-oracle power (and `revIndex`) as the reversible
    family — catching control-bit / `revIndex` mistakes.

    STRICTLY BASIS-LEVEL / DIAGONAL: it equates the two circuits' basis-state VALUES only.  It does NOT
    prove channel/coherent equality (the measured routed stage and the reversible `windowedModNEncodeGate`
    have DIFFERENT internal structure and off-diagonal action); the coherent per-stage theorem is the
    remaining `h_stage` obligation. -/
theorem cainxuGidneyRoutedStage_value_agrees_rev (w n numWin N a ainv0 m j x : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1))
    (h_inv0 : a * ainv0 % N = 1) (hx : x < N)
    (g : Nat → Bool) (hjm : j < m) (hj : g j = true)
    (hg_work : ∀ q, g (m + q) = cGcEncodedState w (n + 1) numWin x 0 q) :
    ∀ q, EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) g (m + q)
      = Gate.applyNat ((cGcRevEncode w (n + 1) numWin N hw hbits (by omega) hN1 hN2).gate
            (a ^ (2 ^ revIndex m j)))
          (encodeDataZeroAnc (n + 1) (cGcAnc w (n + 1)) x) q := by
  have hN_pos : 0 < N := by omega
  have hguard : ∃ d, ((a ^ (2 ^ revIndex m j)) * d) % N = 1 :=
    ⟨ainv0 ^ (2 ^ revIndex m j), by
      rw [Nat.mul_mod]; exact mul_pow_mod_one a ainv0 N (2 ^ revIndex m j) hN1 h_inv0⟩
  obtain ⟨h_modinv_lt, h_modinv⟩ := modInv_spec N (a ^ (2 ^ revIndex m j)) hN_pos hguard
  have h_inv' : cainxuRoutedPower N a m j * modInv N (a ^ (2 ^ revIndex m j)) % N = 1 := by
    unfold cainxuRoutedPower; rw [Nat.mod_mul_mod]; exact h_modinv
  have hval : (cainxuRoutedPower N a m j * x) % N < 2 ^ (n + 1) :=
    lt_of_lt_of_le (Nat.mod_lt _ hN_pos) (by omega)
  have hveq : (cainxuRoutedPower N a m j * x) % N = (a ^ (2 ^ revIndex m j) * x) % N := by
    unfold cainxuRoutedPower; rw [Nat.mod_mul_mod]
  obtain ⟨happly, _⟩ := routedStageAt_apply_true m j w n (cainxuRoutedPower N a m j)
    (modInv N (a ^ (2 ^ revIndex m j))) N numWin x hw hN_pos (by omega) hbits hx h_modinv_lt h_inv'
    g hjm hj hg_work
  intro q
  rw [happly q,
      cGcEncodedState_zero_eq_encode w (n + 1) numWin ((cainxuRoutedPower N a m j * x) % N) hbits hval,
      hveq,
      (cGcRevEncode w (n + 1) numWin N hw hbits (by omega) hN1 hN2).roundTrip
        (a ^ (2 ^ revIndex m j)) x hx hguard]

/-! ## §7. ★ THE LOCAL COHERENT-STAGE TARGET ★ — the routed measured stage preserves OFF-DIAGONAL
    outer products (cross-branch, `f₁ j ≠ f₂ j` allowed), reduced to ONE inner obligation. -/

/-- **★ THE ROUTED-STAGE COHERENCE SHELL (Cain/Xu) ★** — for ANY two computational basis states
    `f₁, f₂` (in particular with DIFFERENT QPE control bits `f₁ j ≠ f₂ j` — the cross-branch coherence
    QPE actually creates), the concrete routed measured stage `cainxuGidneyRoutedStageAt … j` maps the
    OFF-DIAGONAL outer product `|f₁⟩⟨f₂|` to `|routed f₁⟩⟨routed f₂|` AS SOON AS the shifted local
    controlled multiplier does so on the CNOT-conjugated states (`h_inner`, the ONE remaining inner
    obligation).  The routing CNOTs (`CNOT(j, m+cGcLocalCtrl)` in and out) are pure permutations and are
    discharged automatically (via `MeasuredStageCoherence.eGate_toCom_outer_conj`).

    This is genuine OFF-DIAGONAL coherence (NOT diagonal/basis-only), and it does NOT require
    `f₁ j = f₂ j`.  The remaining inner obligation `h_inner` is that the shifted controlled Gidney
    multiplier preserves the off-diagonal outer product — i.e. `PhasePerfectPreserving` of that
    multiplier.

    ── WHY THE LOOKUP IS **NOT** GENERALLY `MeasCompatible` (corrected analysis, ⚠ the earlier note here
       overstated it) ──────────────────────────────────────────────────────────────────────────────
    The Babbush lookup's `mz` wires are the AND-ancillas, which fire with `root-control ∧ ADDRESS`.
    That value is independent of the LOCAL CONTROL, but it DEPENDS ON THE ADDRESS — and the address
    (`gcAIdxAt`) reads the y/WORK register (the multiplicand `window w y j`).  In full measured QPE the
    work register is ENTANGLED with the phase register (each `control i` welds a phase bit to a
    work-register multiply — that entanglement IS the phase kickback), so distinct-phase-branch pairs
    `|f₁⟩⟨f₂|` in a routed-stage prefix are EXPECTED to carry different work/address values.  It is
    FORMALLY proved that for ANY such address-differing pair the lookup's `mz` measures different values
    ⇒ the lookup is **NOT** `MeasCompatible` (`unaryQROMPos_not_MeasCompatible_of_addr_differ`; `gcAIdxAt`
    = window of `y`, top `mz` fires on `ctrl ∧ aIdx d`).  ⚠ That the actual QPE prefix supplies such
    address-differing pairs is an OPEN structural bridge (not yet formalized).  Either way, for the
    address-differing case the lookup, like the adder, needs a PHASE-PERFECT density fact — not a
    clean-measured agreement.

    The step-level reduction `GidneyControlledStepCoherence.cGcStep_phasePerfect_of_adder_phasePerfect`
    peels BOTH lookups off one `cGcStep` via the Babbush `MeasCompatible` theorem — but ONLY UNDER its
    explicit lookup-wire branch-agreement hypotheses (`h_ctrl`/`h_aIdx`/`h_cIdx` on `gcCtrl`/`gcAIdxAt`/
    `gcCAnc`).  Those hold when the two branches differ ONLY in the local control (the CNOT-conjugated
    case); they are EXPECTED to fail for address-differing routed-QPE prefix pairs (open bridge above).
    So that step reduction does NOT by itself close the lookup for full Shor coherence.  The honest route
    for the address-differing case is the PHASE-PERFECT slice `MeasuredStageCoherence.measANDUncompute_outer`
    (off-diagonal coherence through a measured AND WITHOUT equal measured values) — the correct model for
    both the lookup's data-dependent AND-ancilla AND the adder's carries.
    (The value/basis part is sanity-checked by `cainxuGidneyRoutedStage_value_agrees_rev`.) -/
theorem cainxuGidneyRoutedStageAt_outer_of_inner (w n numWin N a m j : Nat)
    (hbits : numWin * w = n + 1) (hjm : j < m) (f₁ f₂ : Nat → Bool)
    (h_inner : c_eval (EGate.toCom (cainxuGidneyRoutedDim w n m)
          (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin)))
          (f_to_vec (cainxuGidneyRoutedDim w n m)
              (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₁)
            * (f_to_vec (cainxuGidneyRoutedDim w n m)
              (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₂))ᴴ)
        = f_to_vec (cainxuGidneyRoutedDim w n m)
            (EGate.applyNat (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1)
                (cainxuRoutedPower N a m j) (modInv N (a ^ (2 ^ revIndex m j))) N numWin))
              (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₁))
          * (f_to_vec (cainxuGidneyRoutedDim w n m)
            (EGate.applyNat (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1)
                (cainxuRoutedPower N a m j) (modInv N (a ^ (2 ^ revIndex m j))) N numWin))
              (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₂)))ᴴ) :
    c_eval (cainxuGidneyRoutedStageAt w n numWin N a m j)
        (f_to_vec (cainxuGidneyRoutedDim w n m) f₁
          * (f_to_vec (cainxuGidneyRoutedDim w n m) f₂)ᴴ)
      = f_to_vec (cainxuGidneyRoutedDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) f₁)
        * (f_to_vec (cainxuGidneyRoutedDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) f₂))ᴴ := by
  have hcnot : Gate.WellTyped (cainxuGidneyRoutedDim w n m)
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [cainxuGidneyRoutedDim]; omega
    · simp only [cainxuGidneyRoutedDim, cGcLocalCtrl, gcCtrl, cGcAnc, gcYBase, adder_n_qubits, hbits]
      omega
    · simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
  exact eGate_toCom_outer_conj (cainxuGidneyRoutedDim w n m)
    (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin))
    (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin))
    (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) (cainxuRoutedPower N a m j)
      (modInv N (a ^ (2 ^ revIndex m j))) N numWin))
    hcnot hcnot f₁ f₂ h_inner

/-- **★ THE ROUTED-STAGE COHERENCE, ON THE `MeasCompatible` INTERFACE ★** — the same off-diagonal
    coherence as `cainxuGidneyRoutedStageAt_outer_of_inner`, but with the inner obligation packaged as
    a REUSABLE `MeasCompatible` on the shifted controlled multiplier (the official interface): every
    measured (`mz`) wire of `shiftEGate m (cGcMulEncodeGateControlledLocal …)` agrees on the two
    CNOT-conjugated branches at fire time.  The raw `c_eval` inner obligation is discharged internally
    via `MeasuredStageCoherence.eGate_toCom_outer`.

    ⚠ **LEGACY DETOUR — do NOT build on this theorem.**  Its hypothesis `h_mc` is a `MeasCompatible` on
    the WHOLE shifted multiplier, which is STRICTLY STRONGER than the known-real route and is almost
    certainly FALSE: the measured controlled Gidney adder's carries differ across the two branches even
    under the local-control-only difference (add on `cGcLocalCtrl = 1` vs no-add on `0`), so no
    `MeasCompatible` for the whole multiplier can be discharged.  The honest, dischargeable route is the
    per-subgadget one: lookups via the Babbush `MeasCompatible` theorem, adder via a phase-perfect
    density fact.  Kept only because it is `#verify_clean` and records the interface shape; future work
    should use `GidneyControlledStepCoherence.cGcStep_phasePerfect_of_adder_phasePerfect` and
    `MeasuredStageCoherence.measANDUncompute_outer`.

    ── SCOPE OF THE `MeasCompatible` FRONTIER (be precise about which subgadget this can and cannot close)
    The two CNOT-conjugated branches differ ONLY at the routed local control `m + cGcLocalCtrl` (and at
    the external QPE bit `j < m`, which is BELOW the shifted multiplier's frame and hence invisible to
    it).  Against that single branch difference the measured subgadgets split into TWO genuinely
    different regimes:

      • **Babbush / unary lookup** (`unaryQROMPos`): a `MeasCompatible` target FOR THIS LOCAL-CONTROL-ONLY
        difference (and ONLY it).  Its measured (`mz`) AND-ancillas fire with `gcCtrl ∧ aIdx d` — the
        Babbush ROOT control `gcCtrl` and the ADDRESS `aIdx d`; these are independent of the local control
        `cGcLocalCtrl`, so when the branches differ ONLY at `cGcLocalCtrl` the measured wires agree, and
        `MeasuredBabbushCoherence.unaryQROMPos_MeasCompatible` proves it (via
        `MeasCompatible_of_updateAt`; the lookup `AvoidsWire cGcLocalCtrl`).  ⚠ This is NOT expected to
        extend to the routed-stage PREFIX obligation of full QPE: there the pairs `|f₁⟩⟨f₂|` are expected
        to carry different work/ADDRESS values (`aIdx` reads the y-register, entangled with the phase
        register), and it is FORMALLY proved that any address-differing pair makes the lookup NOT
        `MeasCompatible` — needing `measANDUncompute_outer` (phase-perfect), like the adder.  That the QPE
        prefix actually supplies such pairs is an OPEN structural bridge.  See the `_outer_of_inner`
        docstring above.

      • **Measured controlled Gidney adder** (`cGidneyModAddRegMeasured`): this is EXPLICITLY NOT
        expected to be closed by `MeasCompatible`, and it is NOT a bug that it cannot be.  Its measured
        wires are the CARRY ancillas of the temporary-AND uncompute, whose fire-time values DEPEND on
        whether the controlled add fires — i.e. precisely on `cGcLocalCtrl`, the one wire the branches
        differ on.  So on branch `add` vs branch `no-add` those carries genuinely DIFFER, and any
        `MeasCompatible` claim for them would be FALSE under the value-layer `measReset` semantics.
        Preserving the off-diagonal here is a PHASE-PERFECT DENSITY fact (the measured temporary-AND
        uncompute returns the ancilla to `|0⟩` with unit amplitude and no relative phase on either
        branch), which requires an OFF-DIAGONAL phase-perfect density theorem —
        `MeasuredStageCoherence.measANDUncompute_outer` (the two-vector slice, no equal-measured-value
        requirement; the diagonal `MeasuredANDUncompute.measANDUncompute_perfect` alone is a single-family
        `ψψᴴ` and does not give the cross-branch `|f₁⟩⟨f₂|`), NOT a `MeasCompatible` reduction.
        The GENUINE realization of this split is the STEP-LEVEL reduction
        `GidneyControlledStepCoherence.cGcStep_phasePerfect_of_adder_phasePerfect`: it peels BOTH Babbush
        lookups off one `cGcStep` (discharging each via `unaryQROMPos_MeasCompatible_of_ctrl_addr_cidx_agree`
        — the second, post-adder lookup survives because the adder's `frame_ge` preserves the lookup's
        control/address/AND-ancilla wires), leaving ONLY the controlled measured Gidney adder as the
        residual `PhasePerfectPreserving` obligation.  (Lifting that step-level peel through the whole
        `cGcMul` fold + encode to the full shifted multiplier is future work.) -/
theorem cainxuGidneyRoutedStageAt_outer_of_MeasCompatible (w n numWin N a m j : Nat)
    (hbits : numWin * w = n + 1) (hjm : j < m) (f₁ f₂ : Nat → Bool)
    (h_mc : MeasCompatible
        (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) (cainxuRoutedPower N a m j)
          (modInv N (a ^ (2 ^ revIndex m j))) N numWin))
        (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₁)
        (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₂)) :
    c_eval (cainxuGidneyRoutedStageAt w n numWin N a m j)
        (f_to_vec (cainxuGidneyRoutedDim w n m) f₁
          * (f_to_vec (cainxuGidneyRoutedDim w n m) f₂)ᴴ)
      = f_to_vec (cainxuGidneyRoutedDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) f₁)
        * (f_to_vec (cainxuGidneyRoutedDim w n m)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) f₂))ᴴ :=
  cainxuGidneyRoutedStageAt_outer_of_inner w n numWin N a m j hbits hjm f₁ f₂
    (eGate_toCom_outer (cainxuGidneyRoutedDim w n m)
      (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) (cainxuRoutedPower N a m j)
        (modInv N (a ^ (2 ^ revIndex m j))) N numWin))
      (shiftEGate_wellTypedAt m ((n + 1) + cGcAnc w (n + 1))
        (cGcMulEncodeGateControlledLocal w (n + 1) (cainxuRoutedPower N a m j)
          (modInv N (a ^ (2 ^ revIndex m j))) N numWin)
        (cGcMulEncodeGateControlledLocal_wellTypedAt_canonical w n (cainxuRoutedPower N a m j)
          (modInv N (a ^ (2 ^ revIndex m j))) N numWin hbits))
      (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₁)
      (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) f₂)
      h_mc)

-- (The former `cGidneyModAddRegMeasured_measCompatible_frontier` — a whole-shifted-multiplier
-- `PhasePerfectPreserving` wrapper definitionally equal to `cainxuGidneyRoutedStageAt_outer_of_inner`
-- — was REMOVED: it did NOT peel the lookup off (its hypothesis was the whole multiplier) and its name
-- overclaimed an adder-specific frontier.  The genuine lookup-peeling reduction now lives at step
-- granularity as `GidneyControlledStepCoherence.cGcStep_phasePerfect_of_adder_phasePerfect`, whose sole
-- coherence residual is the controlled measured Gidney adder.)

end FormalRV.Audit.CainXu2026

-- ✅ well-typedness of the CONCRETE routed QPE-controlled measured Gidney stage (a real EGate,
--    controlled by the real QPE phase qubit j via routing CNOTs) at the controlled work width:
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAt_wellTypedAt
-- ✅ the concrete measured stage's DENSITY CHANNEL = its routed-EGate basis semantics (via
--    eGate_toCom_basis); routedStageAt_apply characterizes that semantics:
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAt_channel_basis
-- ✅ the Cain/Xu routed stage's per-oracle basis action (inverse law discharged from a·ainv₀%N=1):
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAt_apply
-- ✅ ★ NAMED measured-QPE factoring transport for the CONCRETE routed Cain/Xu stage at the CONTROLLED
--    cGcAnc width: probability over `measuredQPE_var_lsb_from_stageAt m … (cainxuGidneyRoutedStageAt …)`
--    ≥ κ/(log₂N)⁴ ∧ a factor exists, MODULO exactly the OUTPUT-STATE equality `h_output`.  stageAt is
--    CONCRETE (the routed measured stage), ModMulImpl from the reversible cGcRevFamily.mmi (padded
--    windowedModNEncodeGate — NO free oracle).  NOT full type A (h_output undischarged):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_named_measuredQPE_of_output_eq
-- ✅ ★ h_output REDUCED to the controlled-power LADDER obligation for the concrete routed Cain/Xu
--    stage (via the generic output decomposition; npar_H/QFTinv layers peeled):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_h_output_of_ladder
-- ✅ ★ the concrete routed measured-QPE factoring bound MODULO the LADDER obligation h_ladder (chains
--    the decomposition into the named transport): ≥ κ/(log₂N)⁴ ∧ a factor, given h_ladder. NOT type A:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_named_measuredQPE_of_ladder
-- ✅ ★ h_ladder REDUCED to PER-STAGE PREFIX-STATE coherence for the concrete routed Cain/Xu stages
--    (via the ladder decomposition; stage-by-stage obligation, not a whole-ladder box):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_h_ladder_of_stage_prefix
-- ✅ ★ the concrete routed measured-QPE factoring bound MODULO the PER-STAGE PREFIX obligation h_stage
--    (the LOCAL remaining gap; chains the ladder decomposition into the named transport):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_routed_named_measuredQPE_of_stage_prefix
-- ✅ BASIS-LEVEL (diagonal) SANITY: the routed measured stage's work output agrees with the reversible
--    padded family's gate on encoded basis states (same per-oracle power / revIndex) — catches
--    control-bit/revIndex mistakes.  NOT channel/coherent equality:
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStage_value_agrees_rev
-- ✅ ★ OFF-DIAGONAL coherence SHELL: the routed measured stage preserves |f₁⟩⟨f₂| (cross-branch,
--    f₁ j ≠ f₂ j allowed) reduced to ONE inner obligation (shifted controlled multiplier off-diagonal
--    action); routing CNOTs discharged.  Genuine off-diagonal, NOT diagonal-only:
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAt_outer_of_inner
-- ✅ ★ the routed-stage coherence on the REUSABLE MeasCompatible interface (raw c_eval inner obligation
--    discharged via eGate_toCom_outer; the per-subgadget target — cross-branch preserved):
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAt_outer_of_MeasCompatible
