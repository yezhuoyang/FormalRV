/-
  Audit · cain-xu-2026 (arXiv:2603.28627) · LOGICAL-CIRCUIT CORRECTNESS
  ════════════════════════════════════════════════════════════════════════════
  SCOPE — the HIGHEST logical-circuit semantic layer ONLY.  Nothing here concerns QEC, PPM,
  LP/BB codes, lattice surgery, magic-state factories, decoder timing, or physical layout.

  WHAT KIND OF THEOREM THIS IS (read before trusting the name).  The headline
  `cainxu_logical_circuit_correct` is **TYPE B**: a per-iterate *measured → reversible* bridge
  PLUS the *reversible* Shor factoring-success bound.  It is NOT full measured-QPE
  syntactic-circuit correctness — the controlled-power ladder, inverse-QFT, measurement, and
  continued-fraction post-processing are NOT composed here through `EGate.toCom` into one
  measured density program.  See "WHAT IS AND ISN'T COMPOSED" below; the honesty of the bridge
  is carried formally by `shor_factoring_succeeds_good_base_of_measuredEqRev`.

  ──────────────────────────────────────────────────────────────────────────────
  WHAT THE PAPER SAYS (app:adders / app:lookups).  cain-xu is an ARCHITECTURE paper: it does
  not build a Shor circuit; it selects Gidney 2025 for space-efficient/balanced RSA and
  Gidney 2019 for its time-efficient proxy, then models dominant arithmetic primitives on a
  qLDPC stack:
    (i)  the MEASURED Gidney ripple adder — carries computed downwards by Toffolis, then
         uncomputed UPWARDS by mid-circuit MEASUREMENTS (Gidney arXiv:1709.06648; main.tex ~635);
    (ii) the Babbush unary lookup — `2^{q_a}` Toffolis and `2^{q_a}` mid-circuit measurements
         (Babbush arXiv:1805.03662; main.tex ~676).

  WHAT THIS FILE'S OBJECT ACTUALLY IS (honest gadget inventory).  `cainxuLogicalIterate` is the
  verified `babbushMeasWindowedModNEncodeGate`.  Its per-window lookup-add core
  `babbushMeasModNLookupAddStep` (see `MeasuredBabbushWindowedModN.lean`) is, gate for gate:
    • LOAD      — the Babbush merged-AND unary read `babbushReadInPlace`  (realises (ii));
    • ADD       — the TEXTBOOK **Cuccaro** ripple-carry adder `cuccaro_n_bit_adder_full`
                  — a reversible in-place adder, **NOT** the paper's measured Gidney adder (i);
    • REDUCE    — mod-N reduction `modNReduceFlag` + register compare `regCompareXor`;
    • UNCOMPUTE — `mzList` / `EGate.mz`, a mid-circuit-MEASURED uncompute of the addend/lookup
                  registers (this IS Gidney's measurement-uncompute *technique*, but applied to
                  the lookup registers, not to the adder's carries).
  So this surrogate concretely realises a Babbush lookup and uses Gidney-style measured
  uncompute of the lookup registers, but it realises the ADD with a Cuccaro reversible adder +
  mod-N reduction, NOT the paper's measured Gidney ripple adder (i).

  THE GENUINELY GIDNEY-MEASURED ADDER PATH IS SEPARATE, and is NOT what this file composes.
  `GidneyMeasuredLookupAdd.gidneyLookupAddStep` builds the all-temporary-AND lookup-add on the
  real measured Gidney adder (`gidneyAdderMeasured`, value `gidneyAdderMeasured_correct`; step
  value `gidneyLookupAddStep_target_val`; every Toffoli a genuine temporary AND).  But that step
  computes a *faithful* add `(s + T[v]) mod 2^bits` with the mod-N reduction DEFERRED to a
  coset/runway, and it is not yet welded into a full mod-N multiplier carrying a Shor bound — so
  this file does not, and does not claim to, depend on `gidneyAdderMeasured*` /
  `gidneyLookupAddStep*`.  (Wiring the measured Gidney adder into a Shor-bounded mod-N multiplier
  would be a closer gadget surrogate, but still would not identify the result with either
  complete circuit family selected by the paper.)

  LOOKUP COUNT CONVENTION (`2^w − 1` vs the paper's `2^{q_a}`).  With address width `q_a = w`,
  the merged-AND Babbush read here costs `2^w − 1` Toffolis — the SHARPENED implementation count,
  exactly ONE below the paper's `2^{q_a}` unary-lookup accounting because the unary-iteration ROOT
  AND is merged/elided.  This is formalised as `ResourceCheck.lookup_paper_overcounts_by_one`
  (`toffoli (unaryQROMAt …) + 1 = 2^{q_a}`): the paper OVER-counts by one (it is conservative).
  So `2^w − 1` is the sharpened merged-AND count, NOT the paper's `2^{q_a}` convention; do not
  read the two as identical.  (Toffoli/T counts themselves live in `MeasuredBabbushWindowedModN`,
  `EndToEndQPE`, and `ResourceCheck`; this file is about CORRECTNESS, not counts.)

  ──────────────────────────────────────────────────────────────────────────────
  WHAT IS AND ISN'T COMPOSED (the type-B honesty).  `factoringSuccessProb` is defined ONLY over
  reversible SQIR `BaseUCom` QPE families (`Shor_final_state = QPE_var_lsb …`); the framework has
  NO `factoringSuccessProb` over measured `EGate`/`BaseCom` channels.  This file therefore does
  NOT lower `cainxuLogicalIterate` through `EGate.toCom` into a full measured QPE.  Instead it
  proves the HONEST BRIDGE and rides the reversible bound:
    • per-iterate, the measured density channel EQUALS the reversible verified unitary on the
      encoded subspace (`channel_eq_unitary_on_encoded`, value core
      `babbushMeasWindowedModNEncodeGate_apply`);
    • the reversible family the measured circuit thereby implements
      (`windowedModNMultiplier_verifiedModMulFamily`) carries its OWN arithmetic-derived
      `ModMulImpl` (`VerifiedModMulFamily.mmi`), so it meets the SQIR Shor factoring bound
      (`shor_factoring_succeeds_good_base`).
  What is NOT established here: that the full measured QPE circuit (measured controlled powers +
  inverse-QFT + measurement + post-processing), composed as one `EGate.toCom` density program,
  has this success probability.  That composition is genuinely absent from the framework.

  NON-VACUOUS / CLEAN.  No free oracle, no free `ModMulImpl`, no "assume this circuit multiplies"
  premise — the `ModMulImpl` is DERIVED (`.rev.mmi`).  Only genuine math/preconditions: window
  sizing, `a · ainv0 ≡ 1 (mod N)`, the standard Shor setting, even order + good base.  Vanilla
  order-finding — no Ekerå–Håstad / Assumption-1.  No `sorry`, no `native_decide`, no axioms
  beyond the prelude (enforced by the `#verify_clean` gates below).
-/
import FormalRV.Shor.MeasuredBabbushWindowedShorCapstone
import FormalRV.NumberTheory.ShorFactoringEndToEnd
import FormalRV.Shor.MeasuredEqRevShorFactoring
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.SQIRPort
open FormalRV.BQAlgo.WindowedModNShor
open FormalRV.BQAlgo.MultiplierInstances
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredBabbushWindowedModN
open FormalRV.Shor.MeasuredBabbushWindowedShorCapstone
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.NumberTheory.ShorFactoring
open FormalRV.Shor.MeasuredEqRevShorFactoring
open VerifiedShor
open Matrix

/-! ## §0. Reusable size / encoding abbreviations (kill the repeated giant terms). -/

/-- The cain-xu logical iterate's ancilla budget: `2w` unary-iteration qubits (address + AND
    ancilla) `+ 2·bits` accumulator/addend interleave `+ 3` (carry-in, flag, control). -/
abbrev cainxuLogicalAnc (w bits : Nat) : Nat := 2 * w + 2 * bits + 3

/-- The cain-xu logical iterate's total dimension: `bits` data `+` the ancilla budget. -/
abbrev cainxuLogicalDim (w bits : Nat) : Nat := bits + cainxuLogicalAnc w bits

/-- The encoded input basis state `|x⟩_data ⊗ |0⟩_anc` at the logical dimension. -/
def cainxuLogicalEncode (w bits x : Nat) : Nat → Bool :=
  encodeDataZeroAnc bits (cainxuLogicalAnc w bits) x

/-! ## §1. The concrete syntactic per-iterate logical family and its witness.

The reusable measured→reversible Shor factoring bridge `shor_factoring_succeeds_good_base_of_measuredEqRev`
(the honest type-B move) now lives in the reusable Shor module `FormalRV.Shor.MeasuredEqRevShorFactoring`
so it is shared with the measured-adder surrogate capstone (`GidneyMeasuredCapstone.lean`) rather
than duplicated; it is opened above.  Neither capstone is identified with a complete
paper-selected circuit. -/

/-- **The cain-xu logical per-iterate gate.**  For QPE iterate `i`, the count-optimal windowed
    in-place mod-N multiplier by `a^(2^i) mod N` (with mod-N inverse `modInv N (a^(2^i))` driving
    the uncompute pass).  Concrete measured `EGate` — NO abstract oracle.  Gadget inventory
    (see the module header): Babbush merged-AND unary LOAD (`babbushReadInPlace`) + **Cuccaro**
    ripple adder (`cuccaro_n_bit_adder_full`) + mod-N reduce (`modNReduceFlag`/`regCompareXor`) +
    mid-circuit-measured uncompute (`mzList`) of the lookup registers.  (NOT the paper's measured
    Gidney *adder*; that separate path is `GidneyMeasuredLookupAdd.gidneyLookupAddStep`.) -/
noncomputable def cainxuLogicalIterate (w bits numWin N a i : Nat) : EGate :=
  babbushMeasWindowedModNEncodeGate w bits N numWin ((a ^ (2 ^ i)) % N)
    (modInv N (a ^ (2 ^ i)))

/-- **The cain-xu logical witness.**  The `MeasuredEqualsReversibleOnEncoded` bundle pinning the
    measured `cainxuLogicalIterate` family to the VERIFIED reversible windowed mod-N multiplier
    family (`windowedModNMultiplier_verifiedModMulFamily`, which carries the Shor bound and its
    own `ModMulImpl`).  This is `babbushMeasWindowedShorWitness`: its `eg` field is definitionally
    `cainxuLogicalIterate`, and its `rev` field is the concrete verified `VerifiedModMulFamily`.
    No free reversible family — `rev` is tied to the measured circuit's Boolean action by
    `egate_matches_rev` (whose value core is `babbushMeasWindowedModNEncodeGate_apply`). -/
noncomputable def cainxuLogicalWitness (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    MeasuredEqualsReversibleOnEncoded a N bits (cainxuLogicalAnc w bits)
      (fun i => cainxuLogicalIterate w bits numWin N a i)
      (fun _ x => cainxuLogicalEncode w bits x) :=
  babbushMeasWindowedShorWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0

/-! ## §3. The per-iterate facts, each a one-line instantiation of the witness. -/

/-- **(1) Every logical iterate is a well-typed measured `EGate`** at the family dimension
    `cainxuLogicalDim w bits`.  Directly the witness's `eg_wellTyped`. -/
theorem cainxuLogicalIterate_wellTyped (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    ∀ i, EGate.WellTypedAt (cainxuLogicalDim w bits)
        (cainxuLogicalIterate w bits numWin N a i) :=
  (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).eg_wellTyped

/-- **(2, value form) The measured EGate agrees with the reversible unitary on encoded basis
    states.**  On the encoded basis vector `|x⟩ (x < N)`, the reversible verified unitary
    `rev.family i` reproduces the measured circuit's Boolean output — the value core of the
    channel identity (`babbushMeasWindowedModNEncodeGate_apply`, lifted).  Directly the witness's
    `egate_matches_rev`. -/
theorem cainxuLogicalIterate_matches_family (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    ∀ i x, x < N →
      Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i)
          * f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x)
        = f_to_vec (cainxuLogicalDim w bits)
            (EGate.applyNat (cainxuLogicalIterate w bits numWin N a i) (cainxuLogicalEncode w bits x)) :=
  (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).egate_matches_rev

/-- **(2, channel form) The measured EGate DENSITY CHANNEL = the reversible unitary channel on
    encoded basis states.**  On each encoded basis density `|x⟩⟨x| (x < N)`, the measured circuit's
    density channel `c_eval (EGate.toCom _ (cainxuLogicalIterate …))` equals the verified
    reversible unitary channel `ρ ↦ U ρ U†` of `rev.family i` — the measured = reversible identity
    ON THE ENCODED SUBSPACE (per iterate; the full-QPE composition is deliberately NOT taken —
    see the module header).  Directly the witness's `channel_eq_unitary_on_encoded`. -/
theorem cainxuLogicalIterate_channel_eq_unitary (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1)
    (i x : Nat) (hx : x < N) :
    c_eval (EGate.toCom (cainxuLogicalDim w bits) (cainxuLogicalIterate w bits numWin N a i))
        (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x)
          * (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x))ᴴ)
      = Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i)
            * (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x)
              * (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x))ᴴ)
          * (Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i))ᴴ :=
  (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).channel_eq_unitary_on_encoded i x hx

/-! ## §4. THE HEADLINE (TYPE B) — per-iterate bridge + reversible Shor factoring success. -/

/-- **★ CAIN-XU LOGICAL-CIRCUIT CORRECTNESS (TYPE B) ★.**  For the concrete syntactic per-iterate
    measured `EGate` family `cainxuLogicalIterate` (Babbush merged-AND lookup + Cuccaro adder +
    mod-N reduce + Gidney-style measured uncompute of the lookup registers — see the module
    header for the honest gadget inventory and the distinction from the paper's measured Gidney
    *adder*) and its verified reversible witness `cainxuLogicalWitness`, the following hold in one
    witness bundle.  Per-iterate facts concern its measured `EGate`, while success concerns its
    bridged reversible family; these are not syntactically the same circuit.  Preconditions are
    window sizing, `a·ainv0 ≡ 1`, the Shor setting, even order + good base:

    1. every per-iterate gate is a well-typed measured `EGate` at `cainxuLogicalDim w bits`;
    2. the measured `EGate` density channel of each iterate = the reversible verified family's
       unitary channel on every encoded basis state `|x⟩⟨x| (x < N)` (the per-iterate bridge);
    3. the reversible family the measured circuit implements attains the SQIR Shor
       FACTORING-success bound `≥ κ/(log₂N)⁴` (`factoringSuccessProb` over the REVERSIBLE
       `.rev.family`); and
    4. a nontrivial factor of `N` exists.

    This is TYPE B, NOT full measured-QPE correctness: (3) is a bound on the reversible
    `.rev.family`, reached from the measured circuit ONLY via the per-iterate bridge (2) — the
    measured controlled-power ladder / inverse-QFT / measurement / post-processing are NOT
    composed through `EGate.toCom`.  Conjuncts (3),(4) are `shor_factoring_succeeds_good_base_of_measuredEqRev`
    applied to the witness — NO free oracle, NO free `ModMulImpl`, NO "assume this circuit
    multiplies" premise (the `ModMulImpl` is the arithmetic-derived `.rev.mmi`). -/
theorem cainxu_logical_circuit_correct
    (w bits numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m bits)
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    -- (1) every logical iterate is a well-typed measured EGate
    (∀ i, EGate.WellTypedAt (cainxuLogicalDim w bits)
        (cainxuLogicalIterate w bits numWin N a i))
    -- (2) per-iterate bridge: the measured density channel = the reversible unitary channel on encoded states
    ∧ (∀ i x, x < N →
        c_eval (EGate.toCom (cainxuLogicalDim w bits) (cainxuLogicalIterate w bits numWin N a i))
            (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x)
              * (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x))ᴴ)
          = Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i)
              * (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x)
                * (f_to_vec (cainxuLogicalDim w bits) (cainxuLogicalEncode w bits x))ᴴ)
            * (Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i))ᴴ)
    -- (3) the REVERSIBLE family the measured circuit implements attains the Shor FACTORING bound
    ∧ factoringSuccessProb a N m bits (cainxuLogicalAnc w bits)
          (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    -- (4) a nontrivial factor of N exists
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  refine ⟨cainxuLogicalIterate_wellTyped w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0,
          fun i x hx => cainxuLogicalIterate_channel_eq_unitary w bits numWin N a ainv0
            hw hbits hb1 hN1 hN2 h_inv0 i x hx, ?_⟩
  exact shor_factoring_succeeds_good_base_of_measuredEqRev
    (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0)
    h_setting hN1 hr_even hgood

end FormalRV.Audit.CainXu2026

-- (The reusable measured→reversible bridge `shor_factoring_succeeds_good_base_of_measuredEqRev` and its
--  `#verify_clean` now live in `FormalRV.Shor.MeasuredEqRevShorFactoring`.)
-- ✅ PER-ITERATE BRIDGE: the measured cain-xu iterate's density channel = the verified reversible unitary
--    on the encoded subspace (the value core is `babbushMeasWindowedModNEncodeGate_apply`):
#verify_clean FormalRV.Audit.CainXu2026.cainxuLogicalIterate_channel_eq_unitary
-- ✅ LOGICAL-CIRCUIT CORRECTNESS (TYPE B) of the cain-xu Shor iterate family (arithmetic / logical layer
--    ONLY): the concrete measured-EGate family `cainxuLogicalIterate` (Babbush lookup + Cuccaro adder +
--    mod-N reduce + measured uncompute — NOT the paper's measured Gidney adder) is (1) well-typed, (2) its
--    density channel = the verified reversible unitary on the encoded subspace per iterate, (3) that
--    REVERSIBLE family FACTORS N with prob ≥ κ/(log₂N)⁴, and (4) a factor exists — NO free oracle / NO free
--    ModMulImpl / NO "assume-this-multiplies" premise.  NOT full measured-QPE composition.  Axiom-clean:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_logical_circuit_correct
