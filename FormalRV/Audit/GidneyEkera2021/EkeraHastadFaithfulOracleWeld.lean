/-
  FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  ════════════════════════════════════════════════════════════════════════════
  TARGET STATEMENT (open) for the FAITHFUL Ekerå–Håstad oracle-Born weld.

  Goal: discharge "carried obligation (i)" of `ge2021_ekera_hastad_per_run` — that
  the EH measurement formula `ehProb` is the Born probability of a state produced
  by the REAL two-register modular-exponentiation oracle, not a posited abstract
  state.  This file lands the EXACT target as type-checked `Prop`s plus a
  no-cheating dependency map.  It contains NO axiom, NO `sorry`, and NO inhabitant
  of the targets (no `theorem`/`def` claiming them true).  The `ehOracleGate`
  stand-in is deliberately NOT used (documented non-faithful dead-end).

  ──────────────────────────────────────────────────────────────────────────────
  THE CONSUMER (already verified, kernel-clean):
    `prob_partial_meas_eq_ehCircuitMeasProb`
      (`Audit/Gidney2025/EkeraHastadCircuitMeasurement.lean`)
    proves the Born probability of `twoRegQFTMeasState (ℓ+m) ℓ (ℓ+m+1) (ehInput ℓ m)
    (ehEnc ℓ m d)` equals `ehCircuitMeasProb`, where
      `twoRegQFTMeasState a b t c tgt = uc_eval (liftedTwoRegQFT a b t) · twoRegOracleState a b t c tgt`.
    So the ORACLE half must produce `twoRegOracleState (ℓ+m) ℓ (ℓ+m+1) (ehInput ℓ m) (ehEnc ℓ m d)`.

  ──────────────────────────────────────────────────────────────────────────────
  ★ THE CRITICAL HONEST SEAM (do not paper over).
    `ehEnc ℓ m d x y = (x − y·d + 2^(ℓ+m)).toNat` is the INTEGER EXPONENT `x − y·d`.
    The paper's REAL oracle (1905.09749, l.481) computes the GROUP ELEMENT
    `g^{e₁}·y_elt^{−e₂} mod N`, NOT the integer exponent.  Therefore any `O`
    satisfying `ehFaithfulOraclePreparesState` below would have to WRITE the integer
    `x − y·d` into the target register — which requires knowing `d` (the very
    discrete log being solved for): exactly the circular `ehOracleGate` trap.
    So `twoRegOracleState … (ehEnc …)` is an ABSTRACTED / reduced model, and the
    literal obligation (i) is NOT dischargeable by a real modexp.

    The GENUINELY faithful object is `twoRegOracleState … (ehModexpGroupTarget g
    y_inv N)` (the group-element output, built from KNOWN constants `g`, `y_inv =
    y_elt⁻¹ mod N`, `N` — no `d`).  Connecting THAT to the consumer's
    integer-exponent state is the TWO-REGISTER eigenbasis / order-finding reduction
    (the same step the single-register Tier-1 closure
    `gidney_inplace_coset_factoring_succeeds_circuit_prepared` already performs via
    `physRunwayOracle` + the QPE orbit `Shor_final_state_E2coset`).

  ──────────────────────────────────────────────────────────────────────────────
  NO-CHEATING DEPENDENCY MAP (what a real proof must compose; nothing faked here):
    • ORACLE source (base-parametric, base = PARAMETER via the table family):
        `Shor/WindowedComposedAt.lean` `modExpAt`/`multiplicationAt`/`multiplyAddAt`;
        `GidneyEkera2021/ShorModExpAt.lean` `multiplyAddAt_block_residue_value`
        (one block = `(c·y) mod N` in a Cuccaro accumulator, no-wrap).  The EH
        oracle = two instances, bases `g` and `y_inv` → `g^{e₁}·y_inv^{e₂} mod N`.
    • PHYSICAL-ORACLE pattern to mirror (single → two register):
        `GidneyInPlace` `physRunwayOracle`; `CosetFactoringCircuitPrepared.lean`
        `cosetFullCircuit` + `Shor_final_state_E2coset_eq_fullCircuit`
        (success state = gate on |0…0⟩).
    • TWO-REGISTER orbit/QPE to reuse:
        `GidneyInPlace/Primitives/Def/OrbitState.lean` `orbitState`;
        `GidneyInPlace/Ideal/Def/E2CosetSuccess.lean` `E2runwayInit`,
        `Shor_final_state_E2coset`.
    • LINEARITY lift (basis action → uniform-superposition state): the per-basis
        oracle action lifts over `∑_{x,y} ehInput(x,y) • …` to `twoRegOracleState`.
    • EIGENBASIS reduction (the genuine new content): relate the group-element
        post-oracle state to the integer-exponent phase the QFT extracts.
    • STILL-SEPARATE: the amplified push-to-1 bound's lattice obligations
        (`EkeraDLPSuccess.good_obl`/`balanced_obl`, Lemma 1/2) — NOT part of this weld.
-/
import FormalRV.Audit.Gidney2025.EkeraHastadCircuitMeasurement
import FormalRV.Audit.GidneyEkera2021.ShorModExpAt

namespace FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld

open FormalRV.Framework
open FormalRV.QFT.TwoRegisterQFT
open FormalRV.Audit.Gidney2025.EkeraHastadCircuit

/-- The REAL modexp oracle's target value, built from KNOWN constants only
    (`g`, `y_inv = y_elt⁻¹ mod N`, `N`): `(x,y) ↦ (g^x · y_inv^y) mod N`.  Since
    `y_elt = g^d`, this equals `g^{x − y·d} mod N` — the group element, NOT the
    integer exponent.  No `d` appears, so this is non-circular / physically buildable. -/
def ehModexpGroupTarget (g y_inv N : ℕ) : ℕ → ℕ → ℕ :=
  fun x y => (g ^ x * y_inv ^ y) % N

/-- **TARGET A — the LITERAL obligation (i) (abstracted, integer-exponent).**  An oracle
    `O` on the uniform-control ⊗ |0⟩-target input produces exactly the post-oracle state
    `twoRegOracleState … (ehEnc ℓ m d)` that the verified consumer
    `prob_partial_meas_eq_ehCircuitMeasProb` reads.

    ⚠️ Target encoding is the INTEGER EXPONENT `ehEnc = x − y·d`; see the file header —
    a real `g`/`y_inv` modexp CANNOT satisfy this (it writes group elements, and writing
    the integer exponent needs the unknown `d`).  This is the abstracted-model seam, stated
    for completeness; the faithful object is Target B. -/
def ehFaithfulOraclePreparesState (ℓ m d : ℕ)
    (O : BaseUCom (((ℓ + m) + ℓ) + (ℓ + m + 1))) : Prop :=
  uc_eval O * twoRegOracleState (ℓ + m) ℓ (ℓ + m + 1) (ehInput ℓ m) (fun _ _ => 0)
    = twoRegOracleState (ℓ + m) ℓ (ℓ + m + 1) (ehInput ℓ m) (ehEnc ℓ m d)

/-- **TARGET B — the GENUINELY FAITHFUL modexp weld (group-element output).**  The real
    two-register modular-exponentiation oracle `O` (composed from the base-parametric
    `modExpAt` with bases `g` and `y_inv`, on a target register of width `bits` ≈ `log₂N`)
    sends the uniform-control ⊗ |0⟩-target input to the post-oracle state whose target holds
    the GROUP ELEMENT `(g^x · y_inv^y) mod N`.  Built from KNOWN constants only (no `d`).

    Discharging this + a two-register EIGENBASIS reduction relating it to Target A is the
    real path to obligation (i).  (Reuse `orbitState` / `Shor_final_state_E2coset` and the
    single-register coset closure pattern; do NOT use `ehOracleGate`.) -/
def ehFaithfulModexpPreparesGroupState (ℓ m bits g y_inv N : ℕ)
    (O : BaseUCom (((ℓ + m) + ℓ) + bits)) : Prop :=
  uc_eval O * twoRegOracleState (ℓ + m) ℓ bits (ehInput ℓ m) (fun _ _ => 0)
    = twoRegOracleState (ℓ + m) ℓ bits (ehInput ℓ m) (ehModexpGroupTarget g y_inv N)

-- The targets are well-formed Props over the REAL consumer state (not proven here):
#check @ehFaithfulOraclePreparesState
#check @ehFaithfulModexpPreparesGroupState
-- The verified consumer they must feed (already kernel-clean):
#check @FormalRV.Audit.Gidney2025.EkeraHastadCircuit.prob_partial_meas_eq_ehCircuitMeasProb
-- The base-parametric oracle source to build O from (base is the table-family parameter):
#check @FormalRV.Shor.WindowedComposedAt.modExpAt
#check @FormalRV.Audit.GidneyEkera2021.ShorModExpAt.multiplyAddAt_block_residue_value

end FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
