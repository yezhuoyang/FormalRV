/-
  Audit · cain-xu-2026 (arXiv:2603.28627) · GIDNEY-MEASURED-ADDER LOGICAL CAPSTONE
  ════════════════════════════════════════════════════════════════════════════════════════════════
  SCOPE — the highest logical-circuit semantic layer ONLY (no QEC/PPM/LP-BB/surgery/factories/layout).

  WHY THIS FILE EXISTS.  `LogicalCircuitCorrectness.lean` is honest but its syntactic object
  (`babbushMeasWindowedModNEncodeGate`) uses a **Cuccaro** reversible adder + mod-N reduce, NOT the
  paper's measured Gidney ripple adder.  THIS file uses a closer verified surrogate path:
  the Gidney cheap in-place windowed multiplier `gcMulEncodeGate`, whose per-window core `gcStep`
  is the Babbush merged-AND unary lookup (`unaryQROMPos`) followed by the **MEASURED Gidney register
  modular adder** `gidneyModAddRegMeasured` (carries computed by Toffolis, then uncomputed by
  mid-circuit MEASUREMENTS — Gidney arXiv:1709.06648; main.tex ~635).  Thus the syntactic object
  implements the relevant measured-adder and lookup gadget families, unlike the Cuccaro object.  It
  is not the exact Gidney-2025 CFS residue/Ekerå–Håstad circuit selected for the paper's
  space-efficient/balanced estimates, nor the Gidney-2019 coset/runway circuit used as the basis for
  its time-efficient proxy.

  The surrogate's structural count rides the SAME gate: per-iterate Toffoli
  `2·numWin·((2^w−1) + 2·(n+2))`, which equals Gidney-2025's per-gadget `numWin·(lookupCost + addCost)`
  exactly (`GidneyCheapModMulShor.gcStep_eq_gidney2025_loopBody` / `gcMul_count_eq_gidney2025`); the
  `2·(bits+1)` adder term IS Gidney-2025's `addCost`.  (Lookup count convention: `2^w−1` is the
  sharpened merged-AND count, one below the paper's `2^{q_a}` accounting — `q_a = w`, root AND elided
  — see `ResourceCheck.lookup_paper_overcounts_by_one`.)

  ── STILL TYPE B (stated so it cannot be over-read) ──
  The reversible family that literally carries the Shor bound is `gcRevFamily` — the verified windowed
  multiplier `windowedModNEncodeGate` PADDED up to the gcMul ancilla width (so the reversible side is
  itself Cuccaro-based).  The MEASURED Gidney circuit `gcMulEncodeGate` is connected to it ONLY by the
  witness's per-iterate encoded-basis equality (both compute `(a^(2^i)·x) mod N`).  `factoringSuccessProb`
  is therefore a bound on `witness.rev.family`, NOT on a measured-QPE composition of `gcMulEncodeGate`:
  the measured controlled-power ladder / inverse-QFT / measurement / post-processing are NOT composed
  through `EGate.toCom`.  This capstone is stronger than the Cuccaro one with respect to the
  measured-adder gadget (the measured syntactic object genuinely uses the measured Gidney adder and
  carries a shared per-gadget cost formula on the same gate), but it is still the same TYPE-B bridge,
  not full
  measured-QPE syntactic-circuit correctness.  The remaining gap toward the latter is a coherence-level
  measured-channel theory for `gcMulEncodeGate` (cf. `MeasuredCoherentCircuit`), then a measured QPE
  probability composed through `EGate.toCom`.

  NON-VACUOUS / CLEAN.  No free `ModMulImpl`, no free oracle, no free reversible family, no paper
  resource literal disconnected from the circuit — the `ModMulImpl` is the arithmetic-derived
  `witness.rev.mmi`, and the count is the tree-walk `EGate.toffoli` of the very gate the bound rides.
  Only genuine math/preconditions: window sizing, `a·ainv0 ≡ 1 (mod N)`, the Shor setting, even order
  + good base.  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyCheapModMulShor
import FormalRV.Shor.MeasuredEqRevShorFactoring
import FormalRV.Shor.MeasuredQPE
import FormalRV.Shor.MeasuredQPECircuit
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.SQIRPort
open FormalRV.BQAlgo.MultiplierInstances
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapModMulInPlace
open FormalRV.Shor.GidneyCheapModMulShor
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.Shor.MeasuredEqRevShorFactoring
open FormalRV.Shor.MeasuredQPE
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.NumberTheory.ShorFactoring
open VerifiedShor
open Matrix

/-! ## §0. Reusable size / encoding abbreviations for the Gidney-measured path. -/

/-- Data-register width of the Gidney-measured iterate: the paper's `n`-bit modulus needs `n+1`
    value bits (the extra bit hosts the runway/keystone). -/
abbrev cainxuGidneyMeasuredBits (n : Nat) : Nat := n + 1

/-- Ancilla budget of the Gidney-measured iterate: the 3-per-bit Gidney adder layout
    (`3·(n+1)`) + the `w` lookup address wires + `7` (AND ancilla / carry / flag / control). -/
abbrev cainxuGidneyMeasuredAnc (w n : Nat) : Nat := 3 * (n + 1) + w + 7

/-- Total dimension of the Gidney-measured iterate. -/
abbrev cainxuGidneyMeasuredDim (w n : Nat) : Nat := (n + 1) + (3 * (n + 1) + w + 7)

/-- The encoded input basis state `|x⟩_data ⊗ |0⟩_anc` at the Gidney-measured dimension. -/
def cainxuGidneyMeasuredEncode (w n x : Nat) : Nat → Bool :=
  encodeDataZeroAnc (cainxuGidneyMeasuredBits n) (cainxuGidneyMeasuredAnc w n) x

/-! ## §1. The concrete measured-adder SURROGATE per-iterate family and its witness. -/

/-- **The cain-xu Gidney-MEASURED per-iterate gate.**  For QPE iterate `i`, the Gidney cheap in-place
    windowed multiplier by `a^(2^i) mod N` (inverse `modInv N (a^(2^i))` driving the second Bennett
    pass).  Concrete measured `EGate`, whose per-window core `gcStep` = Babbush merged-AND unary
    lookup (`unaryQROMPos`) + the **MEASURED Gidney register modular adder** `gidneyModAddRegMeasured`
    (mid-circuit measured carry uncompute).  This is a concrete surrogate realizing the relevant
    "Gidney measured adder + Babbush lookup" ingredients — NO abstract oracle, but also no theorem
    equating it to either complete circuit family selected by Cain–Xu. -/
noncomputable def cainxuGidneyMeasuredIterate (w n numWin N a i : Nat) : EGate :=
  gcMulEncodeGate w (n + 1) ((a ^ (2 ^ i)) % N) (modInv N (a ^ (2 ^ i))) N numWin

/-- **The cain-xu Gidney-measured witness.**  The `MeasuredEqualsReversibleOnEncoded` bundle
    (`gcMulShorWitness`) pinning the measured `cainxuGidneyMeasuredIterate` family to the verified
    reversible family `gcRevFamily` (the padded windowed multiplier, which carries the Shor bound and
    its own `ModMulImpl`).  Its `eg` field is definitionally `cainxuGidneyMeasuredIterate`; `rev` is
    the concrete verified `VerifiedModMulFamily`.  No free reversible family — `rev` is tied to the
    measured circuit's Boolean action by `egate_matches_rev` (value core `gcMulEncodeGate_apply`). -/
noncomputable def cainxuGidneyMeasuredWitness (w n numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) :
    MeasuredEqualsReversibleOnEncoded a N (cainxuGidneyMeasuredBits n) (cainxuGidneyMeasuredAnc w n)
      (fun i => cainxuGidneyMeasuredIterate w n numWin N a i)
      (fun _ x => cainxuGidneyMeasuredEncode w n x) :=
  gcMulShorWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0

/-! ## §2. Per-iterate facts, each a one-line instantiation of the witness. -/

/-- **(1) Every Gidney-measured iterate is a well-typed measured `EGate`** at the family dimension. -/
theorem cainxuGidneyMeasuredIterate_wellTyped (w n numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) :
    ∀ i, EGate.WellTypedAt (cainxuGidneyMeasuredDim w n)
        (cainxuGidneyMeasuredIterate w n numWin N a i) :=
  (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).eg_wellTyped

/-- **(2, value form) The measured Gidney gate agrees with the reversible unitary on encoded basis
    states.**  On the encoded basis vector `|x⟩ (x < N)`, the reversible verified unitary
    `rev.family i` reproduces the measured Gidney circuit's Boolean output (value core
    `gcMulEncodeGate_apply`, lifted).  Directly the witness's `egate_matches_rev`. -/
theorem cainxuGidneyMeasuredIterate_matches_family (w n numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) :
    ∀ i x, x < N →
      Framework.uc_eval ((cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.family i)
          * f_to_vec (cainxuGidneyMeasuredDim w n) (cainxuGidneyMeasuredEncode w n x)
        = f_to_vec (cainxuGidneyMeasuredDim w n)
            (EGate.applyNat (cainxuGidneyMeasuredIterate w n numWin N a i) (cainxuGidneyMeasuredEncode w n x)) :=
  (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).egate_matches_rev

/-- **(2, channel form) The measured Gidney gate's DENSITY CHANNEL = the reversible unitary channel on
    encoded basis states.**  Per iterate, `c_eval (EGate.toCom _ (cainxuGidneyMeasuredIterate …))` on
    `|x⟩⟨x| (x < N)` equals the reversible unitary channel `ρ ↦ U ρ U†` of `rev.family i` — the
    measured = reversible identity ON THE ENCODED SUBSPACE (per iterate; the full-QPE composition is
    NOT taken — see the module header).  Directly the witness's `channel_eq_unitary_on_encoded`. -/
theorem cainxuGidneyMeasuredIterate_channel_eq_unitary (w n numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (i x : Nat) (hx : x < N) :
    c_eval (EGate.toCom (cainxuGidneyMeasuredDim w n) (cainxuGidneyMeasuredIterate w n numWin N a i))
        (f_to_vec (cainxuGidneyMeasuredDim w n) (cainxuGidneyMeasuredEncode w n x)
          * (f_to_vec (cainxuGidneyMeasuredDim w n) (cainxuGidneyMeasuredEncode w n x))ᴴ)
      = Framework.uc_eval ((cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.family i)
            * (f_to_vec (cainxuGidneyMeasuredDim w n) (cainxuGidneyMeasuredEncode w n x)
              * (f_to_vec (cainxuGidneyMeasuredDim w n) (cainxuGidneyMeasuredEncode w n x))ᴴ)
          * (Framework.uc_eval ((cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.family i))ᴴ :=
  (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).channel_eq_unitary_on_encoded i x hx

/-! ## §3. THE HEADLINE (TYPE B surrogate) — bridge + reversible Shor factoring + measured count. -/

/-- **★ CAIN-XU GIDNEY-MEASURED LOGICAL AUDIT SURROGATE (TYPE B) ★.**  For the concrete
    syntactic per-iterate measured `EGate` family `cainxuGidneyMeasuredIterate` (Babbush merged-AND
    lookup + the MEASURED Gidney register adder `gidneyModAddRegMeasured`) and its verified witness
    `cainxuGidneyMeasuredWitness`, ALL of the following hold in one witness bundle.  The count is on
    its measured `EGate`, while success is on its bridged reversible family; these are not
    syntactically the same circuit.  Preconditions are window sizing, `a·ainv0 ≡ 1`, the Shor
    setting, even order + good base:

    1. every per-iterate gate is a well-typed measured `EGate` at `cainxuGidneyMeasuredDim w n`;
    2. the measured Gidney gate agrees with the verified reversible unitary on every encoded basis
       state `|x⟩ (x < N)` (the per-iterate bridge, value form);
    3. the reversible family the measured circuit implements attains the SQIR Shor FACTORING-success
       bound `≥ κ/(log₂N)⁴` (`factoringSuccessProb` over `witness.rev.family`);
    4. a nontrivial factor of `N` exists;
    5. per-iterate MEASURED Toffoli count `2·numWin·((2^w−1) + 2·(n+2))` on `cainxuGidneyMeasuredIterate`
       (= Gidney-2025's `numWin·(lookupCost + addCost)` per iterate); and
    6. the whole-ladder Toffoli sum over the `m` order-finding iterates.

    TYPE B (see the module header): (3) is a bound on the REVERSIBLE `witness.rev.family` (the padded
    windowed multiplier), reached from the measured Gidney circuit ONLY via the per-iterate bridge
    (2) — the measured QPE composition is NOT taken.  This is closer to the paper's gadget vocabulary
    than `cainxu_logical_circuit_correct`: the syntactic object genuinely uses the measured Gidney
    adder, and a shared Gidney-2025 per-gadget cost formula (5,6) rides that same measured gate.  This
    structural formula match is not a complete-circuit identity.  Conjuncts (3),(4) are
    `shor_factoring_succeeds_good_base_of_measuredEqRev` applied to the
    witness — NO free oracle / `ModMulImpl` / reversible family / paper literal. -/
theorem cainxu_gidney_measured_capstone
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    -- (1) well-typed measured EGate
    (∀ i, EGate.WellTypedAt (cainxuGidneyMeasuredDim w n)
        (cainxuGidneyMeasuredIterate w n numWin N a i))
    -- (2) per-iterate bridge: measured Gidney gate = reversible unitary on encoded basis states
    ∧ (∀ i x, x < N →
        Framework.uc_eval ((cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.family i)
            * f_to_vec (cainxuGidneyMeasuredDim w n) (cainxuGidneyMeasuredEncode w n x)
          = f_to_vec (cainxuGidneyMeasuredDim w n)
              (EGate.applyNat (cainxuGidneyMeasuredIterate w n numWin N a i) (cainxuGidneyMeasuredEncode w n x)))
    -- (3) the REVERSIBLE family the measured circuit implements attains the Shor FACTORING bound
    ∧ factoringSuccessProb a N m (cainxuGidneyMeasuredBits n) (cainxuGidneyMeasuredAnc w n)
          (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.family
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    -- (4) a nontrivial factor of N exists
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (5) per-iterate measured Toffoli count on the SAME gate
    ∧ (∀ i, EGate.toffoli (cainxuGidneyMeasuredIterate w n numWin N a i)
        = 2 * (numWin * ((2 ^ w - 1) + 2 * (n + 2))))
    -- (6) whole-ladder Toffoli sum over the m order-finding iterates
    ∧ (∑ i ∈ Finset.range m, EGate.toffoli (cainxuGidneyMeasuredIterate w n numWin N a i))
        = m * (2 * (numWin * ((2 ^ w - 1) + 2 * (n + 2)))) := by
  obtain ⟨h3, h4⟩ := shor_factoring_succeeds_good_base_of_measuredEqRev
    (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0) h_setting hN1 hr_even hgood
  refine ⟨(cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).eg_wellTyped,
          (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).egate_matches_rev,
          h3, h4, ?_, ?_⟩
  · intro i
    simp only [cainxuGidneyMeasuredIterate]
    exact toffoli_gcMulEncodeGate w n ((a ^ (2 ^ i)) % N) (modInv N (a ^ (2 ^ i))) N numWin
  · simp only [cainxuGidneyMeasuredIterate]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range m) =>
          toffoli_gcMulEncodeGate w n ((a ^ (2 ^ i)) % N) (modInv N (a ^ (2 ^ i))) N numWin),
        Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## §4. Toward type A — CIRCUIT-SHAPED density factoring on the measured Gidney circuit's output.

The capstone above (like `cainxu_logical_circuit_correct`) is TYPE B: (3) bounds the reversible
`.rev.family`.  Instantiating the reusable circuit-shaped transport
`MeasuredQPE.shor_factoring_succeeds_measured_channel`, the theorem below instead states the factoring
bound on the DENSITY OUTPUT `c_eval C ρ₀` of an ACTUAL measured `BaseCom` circuit `C` — MODULO the
single OUTPUT-STATE obligation `h_output` that `C`'s output on the Shor initial density equals the
reversible QPE pure final state (an output-state equality on ONE input, NOT a full superoperator
equality).  It is honestly an INTERMEDIATE: everything is discharged EXCEPT `h_output`, and `C` is
a GENERIC measured circuit here (the NAMED `measuredQPE_var_lsb_from_stageAt` object is used instead
in `cainxu_gidney_named_measuredQPE_of_output_eq` below).  Reaching full type A means (i) a NAMED
measured QPE `BaseCom` (done: `MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt`, with the
reversible-stage sanity guardrail), and (ii) discharging `h_output` for CONCRETE measured controlled
Gidney stages via a coherent channel for `gcMulEncodeGate` (cf. `MeasuredCoherentCircuit` for the
Cuccaro multiplier; ~60–120 lemmas for the Gidney path). -/

/-- **INTERMEDIATE (not yet type A) — the measured circuit's OWN density factoring probability,
    circuit-shaped, modulo the output-state obligation.**  Instantiates the reusable transport
    `MeasuredQPE.shor_factoring_succeeds_measured_channel` at the measured-adder surrogate family
    `cainxuGidneyMeasuredWitness.rev.family`.  For an ACTUAL measured circuit
    `C : BaseCom (m + ((n+1) + anc))` with input density `ρ₀`, IF its output `c_eval C ρ₀`
    equals the reversible QPE pure final density
    `uc_eval (QPE_var_lsb … .rev.family) (Shor_initial_state …)` (the OUTPUT-STATE obligation
    `h_output` for THIS circuit on this ONE input — the thing a full type-A theorem must still
    discharge; NOT a full channel equality), THEN the MEASURED circuit's OWN density
    factoring-success probability `factoringSuccessProbDensity a N m (c_eval C ρ₀)` — read off `C`'s
    output — attains `≥ κ/(log₂N)⁴` and a factor exists.  Unlike the earlier arbitrary-`ρ_meas` form,
    the conclusion ranges over `c_eval C ρ₀` for a REAL `BaseCom`.  The `ModMulImpl` is the
    arithmetic-derived `.rev.mmi` (no free oracle); the ONLY un-discharged input is `h_output`.  `C`
    is a generic measured circuit here — the NAMED object version is
    `cainxu_gidney_named_measuredQPE_of_output_eq` below. -/
theorem cainxu_gidney_measured_density_factoring_of_channel
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (C : BaseCom (m + ((n + 1) + cainxuGidneyMeasuredAnc w n)))
    (ρ₀ : DensityMat (m + ((n + 1) + cainxuGidneyMeasuredAnc w n)))
    (h_output : c_eval C ρ₀ = pureDensity (SQIRPort.uc_eval
        (QPE_var_lsb m ((n + 1) + cainxuGidneyMeasuredAnc w n)
          (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.family)
        (Shor_initial_state m (n + 1) (cainxuGidneyMeasuredAnc w n)))) :
    factoringSuccessProbDensity a N m (c_eval C ρ₀) ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_measured_channel C ρ₀ h_output h_setting
    (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.mmi
    (fun i _ =>
      (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.wellTyped i)
    hN1 hr_even hgood

/-- **NAMED measured-QPE object, Cain/Xu (INTERMEDIATE toward type A).**  Instantiates the reusable
    named-object transport `MeasuredQPECircuit.shor_factoring_succeeds_named_measuredQPE_of_output_eq`
    at the measured-adder surrogate family `cainxuGidneyMeasuredWitness.rev.family`.  The probability
    statement ranges over the NAMED measured-QPE `BaseCom` object
    `measuredQPE_var_lsb_from_stageAt m ((n+1)+anc) stageAt` (the `npar_H ; measured controlled-power
    ladder ; QFTinv` skeleton), NOT a generic `C`.  IF that named object's density OUTPUT on the Shor
    initial state equals the reversible QPE's pure final density (`h_output`, an output-state equality
    on this one input — NOT a full channel equality), THEN it factors N with density prob
    `≥ κ/(log₂N)⁴` ∧ a factor exists.

    STAGE INDEX (the repaired API): `stageAt j` is the measured block CONTROLLED BY QPE qubit `j` and
    uses the Cain/Xu/Gidney iterate at ORACLE index `revIndex m j` — the two roles are kept distinct
    (see `MeasuredQPECircuit.reversibleStageAt` / `QPEStageDecomp.qpeStageUCom`).

    HONEST on `stageAt`: the measured controlled-power stages are an EXPLICIT PARAMETER.  A concrete
    controlled measured Gidney multiplier (the real `stageAt j`) is NOT yet built and is NOT faked
    here by applying reversible `control` to `.rev.family`; `stageAt` stays abstract.  Reaching full
    type A needs (i) concrete measured controlled Gidney stages (the controlled measured Gidney ADDER
    exists — `Arithmetic/MeasuredAdder.gidneyAdderMeasuredControlled` — but the controlled measured
    MULTIPLIER stage does not), and (ii) discharging `h_output` via a coherent channel for
    `gcMulEncodeGate`.  `ModMulImpl` is the arithmetic-derived `.rev.mmi` (no free oracle).  For the
    guardrail that the skeleton is correct, see the UNCONDITIONAL reversible-stage slice
    `MeasuredQPECircuit.shor_factoring_succeeds_measuredQPE_reversible_stages`. -/
theorem cainxu_gidney_named_measuredQPE_of_output_eq
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (stageAt : Nat → BaseCom (m + ((n + 1) + cainxuGidneyMeasuredAnc w n)))
    (h_output : c_eval
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cainxuGidneyMeasuredAnc w n) stageAt)
          (pureDensity (Shor_initial_state m (n + 1) (cainxuGidneyMeasuredAnc w n)))
        = pureDensity (SQIRPort.uc_eval
            (QPE_var_lsb m ((n + 1) + cainxuGidneyMeasuredAnc w n)
              (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.family)
            (Shor_initial_state m (n + 1) (cainxuGidneyMeasuredAnc w n)))) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cainxuGidneyMeasuredAnc w n) stageAt)
          (pureDensity (Shor_initial_state m (n + 1) (cainxuGidneyMeasuredAnc w n))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_named_measuredQPE_of_output_eq stageAt h_output h_setting
    (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.mmi
    (fun i _ =>
      (cainxuGidneyMeasuredWitness w n numWin N a ainv0 hw hbits hN1 hN2 h_inv0).rev.wellTyped i)
    hN1 hr_even hgood

end FormalRV.Audit.CainXu2026

-- ✅ PER-ITERATE BRIDGE (Gidney-measured): the measured Gidney gate's density channel = the verified
--    reversible unitary on the encoded subspace (value core `gcMulEncodeGate_apply`):
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyMeasuredIterate_channel_eq_unitary
-- ✅ MEASURED-ADDER SURROGATE CAPSTONE (TYPE B): the concrete measured-EGate family
--    `cainxuGidneyMeasuredIterate` (Babbush lookup + the MEASURED Gidney register adder) is (1) well-typed,
--    (2) agrees with the verified reversible unitary on the encoded subspace per iterate, (3) that
--    REVERSIBLE family FACTORS N with prob ≥ κ/(log₂N)⁴, (4) a factor exists, and (5,6) the paper's
--    Gidney-2025 per-gadget Toffoli count rides the SAME measured gate — NO free oracle / ModMulImpl /
--    reversible family / paper literal.  NOT full measured-QPE composition.  Axiom-clean:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_measured_capstone
-- ✅ INTERMEDIATE toward type A (CIRCUIT-SHAPED): the measured circuit's OWN density factoring probability
--    `factoringSuccessProbDensity a N m (c_eval C ρ₀)` — over a REAL `BaseCom` circuit C — ≥ κ/(log₂N)⁴ ∧ a
--    factor exists, MODULO the OUTPUT-STATE equality `h_output` for C (the only un-discharged input) — via the
--    reusable MeasuredQPE transport, ModMulImpl from .rev.mmi (no free oracle).  `C` is a generic measured
--    circuit, NOT claimed to be the named Cain/Xu measured QPE.  NOT full type A:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_measured_density_factoring_of_channel
-- ✅ NAMED measured-QPE OBJECT (INTERMEDIATE toward type A): probability now ranges over the NAMED
--    `measuredQPE_var_lsb_from_stageAt m … stageAt` BaseCom (npar_H ; measured controlled-power ladder ; QFTinv;
--    stage-INDEXED: stageAt j controlled by qubit j), ≥ κ/(log₂N)⁴ ∧ a factor exists, MODULO the OUTPUT-STATE
--    equality `h_output` for that named object.  The measured controlled-power `stageAt`s are an EXPLICIT
--    PARAMETER (concrete controlled measured Gidney stages not yet built; NOT faked with `.rev.family`).  For the
--    guardrail that the skeleton is correct, see `MeasuredQPECircuit.shor_factoring_succeeds_measuredQPE_reversible_stages`.
--    ModMulImpl from .rev.mmi.  NOT full type A:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_gidney_named_measuredQPE_of_output_eq
