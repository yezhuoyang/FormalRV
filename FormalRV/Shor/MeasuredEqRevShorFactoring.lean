/-
  FormalRV.Shor.MeasuredEqRevShorFactoring — the reusable measured→reversible Shor factoring bridge.
  ════════════════════════════════════════════════════════════════════════════════════════════════

  A `MeasuredEqualsReversibleOnEncoded a N bits anc eg encode` witness (from `EGateToUnitaryBridge`)
  pins a MEASURED `EGate` family `eg` to a VERIFIED reversible `VerifiedModMulFamily` `rev` on the
  encoded subspace.  This ONE lemma turns that witness into the SQIR Shor FACTORING-success bound on
  the reversible family `rev.family` the measured circuit implements — using the witness's OWN
  arithmetic-derived `ModMulImpl` (`rev.mmi`) and well-typedness (`rev.wellTyped`).  So there is NO
  free `ModMulImpl`, no free oracle, no free reversible family: everything is carried by the witness.

  HONEST BOUNDARY (type B, stated so no caller can over-read it).  `factoringSuccessProb` is defined
  ONLY over reversible SQIR `BaseUCom` QPE families (`Shor_final_state = QPE_var_lsb …`).  This bridge
  concludes about `rev.family`, NOT about a measured-QPE composition of the `eg` family through
  `EGate.toCom`.  The measured circuit is connected to `rev.family` ONLY by the per-iterate
  encoded-basis equality carried in the witness (`egate_matches_rev` /
  `channel_eq_unitary_on_encoded`).  A genuine measured-QPE probability theory (composing measured
  controlled powers + inverse-QFT + measurement + post-processing as one `EGate.toCom` density
  program) is NOT provided by this bridge and does not yet exist in the framework.

  Reusable by ANY measured multiplier exposing a `MeasuredEqualsReversibleOnEncoded` witness — the
  Cuccaro/Babbush windowed one (`Audit.CainXu2026.LogicalCircuitCorrectness`) and the paper-faithful
  Gidney-measured-adder one (`Audit.CainXu2026.GidneyMeasuredCapstone`) both go through it.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.EGateToUnitaryBridge
import FormalRV.NumberTheory.ShorFactoringEndToEnd
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredEqRevShorFactoring

open FormalRV.BQAlgo
open FormalRV.SQIRPort
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.NumberTheory.ShorFactoring
open VerifiedShor

/-- **★ Reusable measured → reversible Shor factoring bridge. ★**  Given a
    `MeasuredEqualsReversibleOnEncoded a N bits anc eg encode` witness `Wit` and the ordinary
    good-base Shor preconditions, Shor's algorithm run on the REVERSIBLE family `Wit.rev.family`
    (the family the measured circuit `eg` implements on the encoded subspace) outputs a nontrivial
    factor of `N` with probability `≥ κ/(log₂N)⁴`, and such a factor exists.  The `ModMulImpl` is
    the witness's arithmetic-derived `Wit.rev.mmi` — NOT a hypothesis.  TYPE B: this is a bound on
    `Wit.rev.family`, reached from the measured circuit only via the per-iterate encoded-basis
    equality in `Wit`; it is NOT a measured-QPE composition (see the module header). -/
theorem shor_factoring_succeeds_good_base_of_measuredEqRev
    {a N bits anc : Nat} {eg : Nat → EGate} {encode : Nat → Nat → (Nat → Bool)}
    (Wit : MeasuredEqualsReversibleOnEncoded a N bits anc eg encode)
    {r m : Nat}
    (h_setting : BasicSettingRelaxed a r N m bits)
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProb a N m bits anc Wit.rev.family ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_good_base h_setting Wit.rev.mmi
    (fun i _ => Wit.rev.wellTyped i) hN hr_even hgood

end FormalRV.Shor.MeasuredEqRevShorFactoring

-- ✅ REUSABLE BRIDGE: any `MeasuredEqualsReversibleOnEncoded` witness ⇒ the SQIR Shor factoring bound on
--    its REVERSIBLE `.rev.family` (the honest type-B move; NO free ModMulImpl — uses the carried `.rev.mmi`):
#verify_clean FormalRV.Shor.MeasuredEqRevShorFactoring.shor_factoring_succeeds_good_base_of_measuredEqRev
