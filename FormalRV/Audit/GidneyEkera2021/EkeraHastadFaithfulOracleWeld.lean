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
import FormalRV.Shor.WindowedComposedAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld

open FormalRV.Framework
open FormalRV.QFT.TwoRegisterQFT
open FormalRV.Audit.Gidney2025.EkeraHastadCircuit
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.BQAlgo (decodeReg)
open FormalRV.Shor.WindowedComposedAt (modExpAt)
open FormalRV.Shor.MeasUncompute (EGate)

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

/-! ## §2. TASK 2 — the residue↔exponent fibre identity (PROVEN, kernel-clean).

The smallest real step on the faithful route: a PURE arithmetic fibre lemma relating the group
target `(g^x · y_inv^y) % N` to the exponent `x − y·d`, at the group level the QFT phase consumes.
No injectivity, no order assumption asserted — only that `y_inv` inverts `g^d`. -/

/-- **The group target's exponent content is `x − y·d`.**  If `y_inv` is the multiplicative inverse
    of `g^d` mod `N` (`g^d · y_inv ≡ 1`), then `(g^x · y_inv^y) · g^(d·y) ≡ g^x [MOD N]`.  I.e. the
    group element the real modexp writes, `(g^x · y_inv^y) mod N`, equals `g^x · (g^d)^{−y} =
    g^{x − d·y}` in the group — its exponent is `x − y·d` (mod the order of `g`), the quantity the EH
    QFT probability formula consumes via `cresid (d·j + 2^m·k) …`. -/
theorem ehGroupTarget_exponent_congr (g y_inv N d x y : ℕ)
    (h_inv : g ^ d * y_inv ≡ 1 [MOD N]) :
    (g ^ x * y_inv ^ y) * g ^ (d * y) ≡ g ^ x [MOD N] := by
  have key : y_inv ^ y * g ^ (d * y) ≡ 1 [MOD N] := by
    have e1 : y_inv ^ y * g ^ (d * y) = (y_inv * g ^ d) ^ y := by
      rw [mul_pow, pow_mul]
    rw [e1]
    calc (y_inv * g ^ d) ^ y
        ≡ 1 ^ y [MOD N] := Nat.ModEq.pow y (by rw [mul_comm]; exact h_inv)
      _ = 1 := one_pow y
  calc (g ^ x * y_inv ^ y) * g ^ (d * y)
      = g ^ x * (y_inv ^ y * g ^ (d * y)) := by rw [mul_assoc]
    _ ≡ g ^ x * 1 [MOD N] := Nat.ModEq.mul_left (g ^ x) key
    _ = g ^ x := mul_one _

#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.ehGroupTarget_exponent_congr

/-! ## §1b. TASK 1 — GE2021 EH weld SETTING + measurement-level Target C. -/

/-- **GE2021 Ekerå–Håstad weld SETTING** — the standing assumptions as a NAMED structure (NOT
    axioms; no instance declared).  Encodes the paper's data + the GE2021 specialization `ℓ = m`. -/
structure EHWeldSetting where
  /-- second exponent-register width = paper's `m` (qubits for `e₂`). -/
  ℓ : ℕ
  /-- code's `m`; `h_ge : ℓ = m` is the GE2021 specialization (paper `e₁:2m`, `e₂:m` ↦ code
      `e₁: ℓ+m`, `e₂: ℓ`). -/
  m : ℕ
  /-- the short discrete log `d = log_g y_elt` (`≡ p+q`). -/
  d : ℕ
  /-- generator. -/
  g : ℕ
  /-- challenge element `y_elt = g^d mod N` (paper `y = g^{N+1}`). -/
  y_elt : ℕ
  /-- inverse of `y_elt` mod `N` (a KNOWN classical constant). -/
  y_inv : ℕ
  /-- modulus. -/
  N : ℕ
  /-- target-register width for `Z_N` group elements (`≈ log₂N`). -/
  bits : ℕ
  /-- the order (period) of `g` mod `N` (the cyclic-subgroup period the QPE eigenphase uses). -/
  r : ℕ
  /-- GE2021 specialization `ℓ = m`. -/
  h_ge : ℓ = m
  /-- `y_elt` is `g^d` reduced mod `N`. -/
  h_y_elt : y_elt = g ^ d % N
  /-- `y_inv` inverts `g^d` (hence `y_elt`) mod `N`. -/
  h_y_inv : g ^ d * y_inv ≡ 1 [MOD N]
  /-- nontrivial modulus. -/
  h_N : 1 < N
  /-- target register holds all `Z_N` residues. -/
  h_bits : N ≤ 2 ^ bits
  /-- `r` is a positive period of `g` mod `N` (cyclic-subgroup assumption). -/
  h_period : 0 < r ∧ g ^ r ≡ 1 [MOD N]

/-- **★ TARGET C (open) — the FAITHFUL weld at the MEASUREMENT/PROBABILITY level. ★**  For a setting
    `S` and outcome `(j,k)`, the QFT-measured distribution of the GROUP-valued oracle state
    `twoRegQFTMeasState (ℓ+m) ℓ bits (ehInput) (ehModexpGroupTarget g y_inv N)` at `(j,k)` EQUALS the
    verified integer-exponent consumer `ehCircuitMeasProb`.  This is the honest faithful claim — NOT
    literal state-equality to `twoRegOracleState … ehEnc` (Target A, non-physical).  A proof = the
    generic engine `prob_partial_meas_twoRegQFTMeasState` (PROVEN for ANY `tgt`) ∘ a GROUP fibre lemma
    (that the fibre sum over `(g^x·y_inv^y)%N` reproduces the `ehTarget`/`cresid` phase sum).  Its
    arithmetic core is `ehGroupTarget_exponent_congr` (§2); the remaining analytic content is the
    residue→phase / eigenbasis–peak reduction (`CFS.ShortDLPOrbit`/`ShortDLPPeakLaw`, the open bridge
    `ShortDLPOrbit` flags).  OPEN: no instance/proof here. -/
def faithfulEHMeasurementWeld (S : EHWeldSetting) (j k : ℕ)
    (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) : Prop :=
  prob_partial_meas
      (FormalRV.SQIRPort.basis_vector (2 ^ ((S.ℓ + S.m) + S.ℓ))
        (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
          (⟨k, hk⟩ : Fin (2 ^ S.ℓ))).val)
      (twoRegQFTMeasState (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
        (ehModexpGroupTarget S.g S.y_inv S.N))
    = ehCircuitMeasProb S.ℓ S.m S.d j k

/-! ## §3. TASK 3 — concrete group-valued two-register modexp oracle SKELETON. -/

/-- Residue-table family for base `c` (square-and-multiply schedule), `mod 2^bits` (coset rep) —
    the `Tfam` shape `ShorModExpAt.multiplyAddAt_block_residue_value` consumes (with `c := base^(2^mblk)`). -/
def ehTfam (c bits w : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun mblk k v => (c ^ (2 ^ mblk) * (2 ^ w) ^ k * v) % 2 ^ bits

/-- **Concrete two-register modexp oracle SKELETON (group-valued, `EGate` level).**  Reuses the
    base-parametric `modExpAt`: exponentiate the shared accumulator by base `g` (register `e₁`) then
    by base `y_inv` (register `e₂`).  Realizes `(g^{e₁} · y_inv^{e₂}) mod N` in the accumulator (coset
    rep) — the paper's `f(e₁,e₂)`.  NOTE: the real accumulator starts at the COSET-ONE product state
    `|1⟩` (NOT the abstract zero-target of `twoRegOracleState … (fun _ _ => 0)`); reconciling that
    shape is part of the open basis-action obligation below. -/
def ehTwoRegModexpRaw (w bits g y_inv q_start numMults numWin : ℕ) : EGate :=
  EGate.seq
    (modExpAt w bits bits (ehTfam g bits w) q_start numMults numWin)
    (modExpAt w bits bits (ehTfam y_inv bits w) q_start numMults numWin)

/-- **★ TASK 3 (open) — the basis-action obligation the skeleton must satisfy (NOT faked). ★**  On a
    clean coset-one product input `g0` carrying `(e₁,e₂)` in the control registers, the oracle's
    accumulator decodes (mod `N`) to `ehModexpGroupTarget g y_inv N e₁ e₂ = (g^{e₁}·y_inv^{e₂}) mod N`.
    Per-block tool: `ShorModExpAt.multiplyAddAt_block_residue_value` (one block = `(c·v) mod N`, no-wrap).
    OPEN: the `numMults` square-and-multiply fold AND the coset-one accumulator-shape reconciliation
    are unproven here; stated as the precise target, with no instance. -/
def ehTwoRegModexpRaw_prepares_group_target
    (w bits g y_inv N q_start numMults numWin e1 e2 : ℕ) (g0 : ℕ → Bool) : Prop :=
  decodeReg (fun i => q_start + 2 * i + 1) bits
      ((ehTwoRegModexpRaw w bits g y_inv q_start numMults numWin).applyNat g0) % N
    = ehModexpGroupTarget g y_inv N e1 e2

-- The targets are well-formed Props over the REAL consumer state (not proven here):
#check @ehFaithfulOraclePreparesState
#check @ehFaithfulModexpPreparesGroupState
#check @ehGroupTarget_exponent_congr
#check @faithfulEHMeasurementWeld
#check @ehTwoRegModexpRaw
#check @ehTwoRegModexpRaw_prepares_group_target
-- The verified consumer they must feed (already kernel-clean):
#check @FormalRV.Audit.Gidney2025.EkeraHastadCircuit.prob_partial_meas_eq_ehCircuitMeasProb
-- The base-parametric oracle source to build O from (base is the table-family parameter):
#check @FormalRV.Shor.WindowedComposedAt.modExpAt
#check @FormalRV.Audit.GidneyEkera2021.ShorModExpAt.multiplyAddAt_block_residue_value

end FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
