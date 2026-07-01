/-
  Audit · cain-xu-2026 (arXiv:2603.28627) · LOGICAL-CIRCUIT CORRECTNESS
  ════════════════════════════════════════════════════════════════════════════
  SCOPE — the HIGHEST logical-circuit semantic layer ONLY.  This file says NOTHING about
  QEC, PPM, LP/BB codes, lattice surgery, magic-state factories, decoder timing, or physical
  layout.  It is the non-vacuous Lean correctness theorem for the CONCRETE SYNTACTIC logical
  Shor circuit family that cain-xu re-compiles — Gidney's measured ripple adder + Babbush's
  unary lookup, i.e. the verified `babbushMeasWindowedModNEncodeGate` per-iterate gate.

  cain-xu is an ARCHITECTURE paper: it does not build a Shor circuit, it IMPORTS the Gidney
  2019/2025 RSA circuit and re-compiles its two dominant arithmetic primitives — the MEASURED
  Gidney ripple adder and the BABBUSH `2^q` unary lookup — onto a qLDPC stack.  So cain-xu's
  FAITHFUL logical circuit family IS the count-optimal Babbush-measured windowed modexp:
  the exact `babbushMeasWindowedModNEncodeGate` gate (Babbush `2^w − 1` merged-AND read +
  Gidney measurement-uncompute).  Here we name that syntactic family, name its verified
  reversible witness, and prove — on ONE object, with NO free oracle / NO free `ModMulImpl` /
  NO "assume this circuit multiplies" hypothesis — that:

    (1) every per-iterate gate is a WELL-TYPED measured `EGate` at the family dimension;
    (2) the measured `EGate` DENSITY CHANNEL of each iterate reproduces, on every encoded
        basis state `|x⟩ (x < N)`, the reversible verified family's unitary channel — the
        measured = reversible identity ON THE ENCODED SUBSPACE (`channel_eq_unitary_on_encoded`,
        whose value core is `babbushMeasWindowedModNEncodeGate_apply`);
    (3) the verified reversible family the measured modexp acts as attains the canonical Shor
        FACTORING-success bound `≥ κ/(log₂N)⁴` (`factoringSuccessProb`, the Born measure of
        outcomes whose post-processed order yields a FACTOR, not merely the order); and
    (4) a nontrivial factor of `N` provably EXISTS.

  The reversible family carries its OWN `ModMulImpl` proof (`VerifiedModMulFamily.mmi`,
  constructed from the arithmetic — unary QROM `unaryQROMAt_selects_word`, the measured Gidney
  adder `gidneyAdderMeasured_correct`, the lookup-add `gidneyLookupAddStep_target_val`, folded
  into the full-gate value law `babbushMeasWindowedModNEncodeGate_apply`), so conjuncts (3),(4)
  instantiate `shor_factoring_succeeds_good_base` WITHOUT assuming circuit correctness — the
  correctness is DERIVED.  The only hypotheses are genuine math/preconditions: window sizing,
  `a · ainv0 ≡ 1 (mod N)`, the standard Shor setting, and a good (even-order, `a^(r/2) ≢ −1`)
  base.  This is VANILLA order-finding: no Ekerå–Håstad, no Assumption-1 heuristic.

  Non-goal (explicitly): this file does NOT touch PPM/QEC/SystemZones/L4_Code.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredBabbushWindowedShorCapstone
import FormalRV.NumberTheory.ShorFactoringEndToEnd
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
open VerifiedShor
open Matrix

/-! ## §1. The concrete syntactic per-iterate logical family. -/

/-- **The cain-xu logical per-iterate gate.**  For QPE iterate `i`, the count-optimal
    Babbush-measured windowed in-place mod-N multiplier by the constant `a^(2^i) mod N`
    (with its mod-N inverse `modInv N (a^(2^i))` driving the uncompute pass).  This is
    the exact syntactic `EGate` cain-xu's re-compilation targets: Babbush `2^w − 1`
    merged-AND unary lookup + Gidney measured ripple adder + measurement uncompute.  NO
    abstract oracle — a concrete measured circuit. -/
noncomputable def cainxuLogicalIterate (w bits numWin N a i : Nat) : EGate :=
  babbushMeasWindowedModNEncodeGate w bits N numWin ((a ^ (2 ^ i)) % N)
    (modInv N (a ^ (2 ^ i)))

/-- **The cain-xu logical witness.**  The `MeasuredEqualsReversibleOnEncoded` bundle pinning
    the measured `cainxuLogicalIterate` family to the VERIFIED reversible windowed mod-N
    multiplier family (`windowedModNMultiplier_verifiedModMulFamily`, which carries the Shor
    bound and its own `ModMulImpl`).  This is `babbushMeasWindowedShorWitness` — its `eg`
    family is definitionally `cainxuLogicalIterate`, and its `rev` field is the concrete
    verified `VerifiedModMulFamily`.  No free reversible family: `rev` is tied to the measured
    circuit's Boolean action by `egate_matches_rev`. -/
noncomputable def cainxuLogicalWitness (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    MeasuredEqualsReversibleOnEncoded a N bits (2 * w + 2 * bits + 3)
      (fun i => cainxuLogicalIterate w bits numWin N a i)
      (fun _ x => encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x) :=
  babbushMeasWindowedShorWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0

/-! ## §2. The three per-object facts, each a one-line instantiation of the witness. -/

/-- **(1) Every logical iterate is a well-typed measured `EGate`** at the family's total
    dimension `bits + (2w + 2·bits + 3)`.  Directly the witness's `eg_wellTyped`. -/
theorem cainxuLogicalIterate_wellTyped (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    ∀ i, EGate.WellTypedAt (bits + (2 * w + 2 * bits + 3))
        (cainxuLogicalIterate w bits numWin N a i) :=
  (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).eg_wellTyped

/-- **(2, value form) The measured EGate agrees with the reversible unitary on encoded basis
    states.**  On the encoded basis vector `|x⟩ (x < N)`, applying the reversible verified
    unitary `rev.family i` equals the measured circuit's Boolean output — the value core of
    the channel identity (`babbushMeasWindowedModNEncodeGate_apply`, lifted).  Directly the
    witness's `egate_matches_rev`. -/
theorem cainxuLogicalIterate_matches_family (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    ∀ i x, x < N →
      Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i)
          * f_to_vec (bits + (2 * w + 2 * bits + 3))
              (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)
        = f_to_vec (bits + (2 * w + 2 * bits + 3))
            (EGate.applyNat (cainxuLogicalIterate w bits numWin N a i)
              (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)) :=
  (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).egate_matches_rev

/-- **(2, channel form) The measured EGate DENSITY CHANNEL = the reversible unitary channel on
    encoded basis states.**  On each encoded basis density `|x⟩⟨x| (x < N)`, the measured
    circuit's density channel `c_eval (EGate.toCom _ (cainxuLogicalIterate ...))` equals the
    verified reversible unitary channel `ρ ↦ U ρ U†` of `rev.family i` — the genuine
    measured = reversible identity ON THE ENCODED SUBSPACE.  Directly the witness's
    `channel_eq_unitary_on_encoded`. -/
theorem cainxuLogicalIterate_channel_eq_unitary (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1)
    (i x : Nat) (hx : x < N) :
    c_eval (EGate.toCom (bits + (2 * w + 2 * bits + 3))
          (cainxuLogicalIterate w bits numWin N a i))
        (f_to_vec (bits + (2 * w + 2 * bits + 3))
            (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)
          * (f_to_vec (bits + (2 * w + 2 * bits + 3))
              (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x))ᴴ)
      = Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i)
            * (f_to_vec (bits + (2 * w + 2 * bits + 3))
                (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)
              * (f_to_vec (bits + (2 * w + 2 * bits + 3))
                  (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x))ᴴ)
          * (Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i))ᴴ :=
  (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).channel_eq_unitary_on_encoded i x hx

/-! ## §3. THE HEADLINE — logical-circuit correctness of the cain-xu Shor iterate family. -/

/-- **★ CAIN-XU LOGICAL-CIRCUIT CORRECTNESS ★.**  For the concrete syntactic per-iterate
    measured `EGate` family `cainxuLogicalIterate` (Babbush merged-AND lookup + Gidney measured
    adder + measurement uncompute — cain-xu's re-compiled Gidney/Babbush arithmetic) and its
    verified reversible witness `cainxuLogicalWitness`, ALL of the following hold on the SAME
    object, under only genuine math/precondition hypotheses (window sizing, `a·ainv0 ≡ 1`, the
    Shor setting, and a good base):

    1. every per-iterate gate is a well-typed measured `EGate` at the family dimension;
    2. the measured `EGate` density channel of each iterate = the reversible verified family's
       unitary channel on every encoded basis state `|x⟩⟨x| (x < N)`;
    3. the verified reversible family attains the canonical Shor FACTORING-success bound
       `≥ κ/(log₂N)⁴` (`factoringSuccessProb`); and
    4. a nontrivial factor of `N` exists.

    There is NO free oracle, NO free `ModMulImpl`, and NO "assume this circuit multiplies"
    premise: the reversible family carries its own arithmetic-derived `ModMulImpl`
    (`VerifiedModMulFamily.mmi`), and conjuncts (3),(4) instantiate
    `shor_factoring_succeeds_good_base` with it.  VANILLA order-finding — no Ekerå–Håstad. -/
theorem cainxu_logical_circuit_correct
    (w bits numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m bits)
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    -- (1) every logical iterate is a well-typed measured EGate
    (∀ i, EGate.WellTypedAt (bits + (2 * w + 2 * bits + 3))
        (cainxuLogicalIterate w bits numWin N a i))
    -- (2) the measured EGate density channel = the reversible unitary channel on encoded basis states
    ∧ (∀ i x, x < N →
        c_eval (EGate.toCom (bits + (2 * w + 2 * bits + 3))
              (cainxuLogicalIterate w bits numWin N a i))
            (f_to_vec (bits + (2 * w + 2 * bits + 3))
                (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)
              * (f_to_vec (bits + (2 * w + 2 * bits + 3))
                  (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x))ᴴ)
          = Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i)
              * (f_to_vec (bits + (2 * w + 2 * bits + 3))
                  (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x)
                * (f_to_vec (bits + (2 * w + 2 * bits + 3))
                    (encodeDataZeroAnc bits (2 * w + 2 * bits + 3) x))ᴴ)
            * (Framework.uc_eval ((cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family i))ᴴ)
    -- (3) the verified reversible family attains the Shor FACTORING-success bound
    ∧ factoringSuccessProb a N m bits (2 * w + 2 * bits + 3)
          (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.family
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    -- (4) a nontrivial factor of N exists
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  refine ⟨cainxuLogicalIterate_wellTyped w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0,
          fun i x hx => cainxuLogicalIterate_channel_eq_unitary w bits numWin N a ainv0
            hw hbits hb1 hN1 hN2 h_inv0 i x hx, ?_⟩
  exact shor_factoring_succeeds_good_base h_setting
    (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.mmi
    (fun i _ => (cainxuLogicalWitness w bits numWin N a ainv0 hw hbits hb1 hN1 hN2 h_inv0).rev.wellTyped i)
    hN1 hr_even hgood

end FormalRV.Audit.CainXu2026

-- ✅ LOGICAL-CIRCUIT CORRECTNESS of the cain-xu Shor iterate family (arithmetic / logical layer ONLY):
--    the concrete syntactic measured-EGate family `cainxuLogicalIterate` (Babbush lookup + Gidney
--    measured adder) is (1) well-typed, (2) its density channel = the verified reversible unitary on
--    the encoded subspace, (3) that reversible family FACTORS N with prob ≥ κ/(log₂N)⁴, and (4) a
--    factor exists — NO free oracle / NO free ModMulImpl / NO "assume-this-multiplies" premise.  Axiom-clean:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_logical_circuit_correct
