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
import FormalRV.Shor.EkeraHastad.EkeraHastadCircuitMeasurement
import FormalRV.Audit.GidneyEkera2021.Modexp.AtMul.ShorModExpAt
import FormalRV.Shor.WindowedComposedAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld

open FormalRV.Framework
open FormalRV.QFT.TwoRegisterQFT
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair ehProb ehProb_ge_of_good kPair_good)
open FormalRV.Shor.EkeraHastad.EkeraCombinatorics (count_good_pairs_lower_bound_general)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.BQAlgo (decodeReg)
open FormalRV.Shor.WindowedComposedAt (modExpAt)
open FormalRV.Shor.MeasUncompute (EGate)
open Classical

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
    axioms; no instance declared).  Encodes the paper's data with INDEPENDENT `ℓ` and `m` (the old
    non-faithful `h_ge : ℓ = m` field was REMOVED; GE2021's RSA estimator uses `ℓ = m − 20`, `GE2021Params`). -/
structure EHWeldSetting where
  /-- second exponent-register width = paper's `m` (qubits for `e₂`).  NB: GE2021's RSA estimator uses
      `ℓ = m - 20` (NOT `ℓ = m`); see `FormalRV.Audit.GidneyEkera2021.GE2021Params`.  The setting carries
      `ℓ`, `m` as independent widths. -/
  ℓ : ℕ
  /-- first exponent-register width = paper's `2m` slot, here `ℓ + m` (`e₁`), with `e₂ : ℓ`. -/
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
  /-- the MULTIPLICATIVE ORDER of `g` mod `N` (the cyclic-subgroup period the QPE eigenphase uses). -/
  r : ℕ
  /-- first register nonempty (paper `1 ≤ ℓ`). -/
  h_ℓ : 1 ≤ ℓ
  /-- second register `≥ 2` (paper `2 ≤ m`). -/
  h_m : 2 ≤ m
  /-- the short DL is positive. -/
  h_d0 : 0 < d
  /-- the short DL fits its register (`d < 2^m`). -/
  h_dlt : d < 2 ^ m
  -- (REMOVED) the field `h_ge : ℓ = m` was NOT paper-faithful: GE2021's RSA ancillary estimator uses
  -- `ℓ = m - 20`, and `ℓ = m` makes the EH no-wrap condition impossible (`ge2021_rsa_no_wrap_incompatible`).
  -- `ℓ`, `m` are independent here; the paper-faithful relation lives in `GE2021Params`.
  /-- `y_elt` is `g^d` reduced mod `N`. -/
  h_y_elt : y_elt = g ^ d % N
  /-- `y_inv` inverts `g^d` (hence `y_elt`) mod `N` — i.e. `g^d` is a UNIT mod `N`. -/
  h_y_inv : g ^ d * y_inv ≡ 1 [MOD N]
  /-- nontrivial modulus. -/
  h_N : 1 < N
  /-- target register holds all `Z_N` residues. -/
  h_bits : N ≤ 2 ^ bits
  /-- `r` is a POSITIVE period of `g` mod `N`. -/
  h_r_pos : 0 < r
  /-- `r` is a period: `g^r ≡ 1`. -/
  h_r_period : g ^ r ≡ 1 [MOD N]
  /-- `r` is MINIMAL — the real multiplicative-order predicate (no smaller positive period),
      which the QPE eigenphase `exp(2πi·s·k/r)` genuinely needs; NOT merely `g^r ≡ 1`. -/
  h_r_minimal : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])

/-- **★ OLD-`ℓ=m`-SPECIALIZATION GUARD (PROVEN, kernel-clean). ★**  This guards the now-REMOVED bad
    field `h_ge : ℓ = m`: under THAT specialization the EH no-wrap / order-size assumption
    `2^(ℓ+m) + 2^ℓ·d ≤ r` is IMPOSSIBLE for RSA.  With `ℓ = m`, RSA data `d = a + b`,
    `N = (2a+1)(2b+1)`, `d < 2^m` (`m ≥ 2`, `d > 0`), and `r` an order in `Z_N^*` (`r ≤ N−1`, since
    `ord(g) ≤ φ(N) < N`):
      `r ≤ N − 1 = 4ab + 2d ≤ d² + 2d < 2^m·2^m + 2^m·d = 2^(ℓ+m) + 2^ℓ·d`
    (`4ab ≤ (a+b)² = d²` AM-GM; `d² < 2^(2m)`; `2d ≤ 2^m·d` from `m ≥ 2`).
    ★ CORRECTED VIEW (the paper-faithfulness fix): GE2021's RSA estimator uses `ℓ = m − 20`, NOT `ℓ = m`
    (`GE2021Params`).  Under `ℓ = m − 20` the window `2^(ℓ+m) + 2^ℓ·d` shrinks below `r`, so `EHNoWrap`
    IS satisfiable, and the NO-WRAP route (`EHNoWrap` → `GroupDominatesEhProb` → `GoodGroupFibreSumBound`)
    is the paper-faithful EH closure path (EH 1702.00249 l.453 analyses Lemma 7 under no-wrap).  The
    UNRESTRICTED mod-`r` merge is NOT the GE2021 proof path and is unsupported by EH.  This lemma now
    only documents WHY the old `ℓ=m` field was wrong; it is NOT a statement about the corrected setting. -/
theorem ge2021_rsa_no_wrap_incompatible
    (ℓ m d a b N r : ℕ) (h_ge : ℓ = m) (hd : d = a + b) (hN : N = (2 * a + 1) * (2 * b + 1))
    (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (h_r_order : r ≤ N - 1) :
    ¬ (2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) := by
  intro hnw
  rw [h_ge] at hnw
  have hNval : N = 4 * a * b + 2 * d + 1 := by rw [hN, hd]; ring
  have hrle : r ≤ 4 * a * b + 2 * d := by omega
  have hab : 4 * a * b ≤ d * d := by
    have hz : (4 * a * b : ℤ) ≤ (d : ℤ) * (d : ℤ) := by
      have hdz : (d : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hd
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ)), hdz]
    exact_mod_cast hz
  have hdd : d * d < 2 ^ m * 2 ^ m :=
    mul_lt_mul'' hdlt hdlt (Nat.zero_le d) (Nat.zero_le d)
  have h2le : (2 : ℕ) ≤ 2 ^ m := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2d : 2 * d ≤ 2 ^ m * d := by gcongr
  have hpow : 2 ^ (m + m) = 2 ^ m * 2 ^ m := pow_add 2 m m
  rw [hpow] at hnw
  omega

#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.ge2021_rsa_no_wrap_incompatible

/-- **⚠️ DEMOTED — the integer-model EQUALITY target (FALSE in general; guarded by no-collision).**
    States that the group-oracle QFT-measured distribution at `(j,k)` EQUALS the integer-exponent
    consumer `ehCircuitMeasProb`.  This equality is **REFUTED in general** (counterexample
    `ℓ=m=2, d=1, N=5, g=2, y_inv=3`: `59/1024 ≠ 1/4`): the integer target is injective in `x − y·d`,
    but the group target collides modulo the order `r`, so amplitudes MERGE before squaring.  It is
    only plausibly true in the NO-COLLISION regime (the external no-wrap bound `2^(ℓ+m) + 2^ℓ·d ≤ r`,
    which is RSA-INCOMPATIBLE — `ge2021_rsa_no_wrap_incompatible`).  It is NOT
    the faithful per-run route — that is the SUMMED bound `GoodGroupFibreSumBound` (§4b), proved
    via `ehProb ≤ groupFibreSum` (`GroupDominatesEhProb`, valid under no-wrap), NOT via this equality.
    Kept only because `faithfulEHMeasurementWeld_of_fibre` reduces it to a (now clearly no-wrap-gated)
    fibre obligation; do not treat it as established. -/
def faithfulEHMeasurementWeld (S : EHWeldSetting) (j k : ℕ)
    (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) : Prop :=
  prob_partial_meas
      (FormalRV.SQIRPort.basis_vector (2 ^ ((S.ℓ + S.m) + S.ℓ))
        (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
          (⟨k, hk⟩ : Fin (2 ^ S.ℓ))).val)
      (twoRegQFTMeasState (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
        (ehModexpGroupTarget S.g S.y_inv S.N))
    = ehCircuitMeasProb S.ℓ S.m S.d j k

/-! ## §4. TASK 4 — REDUCE Target C to the group-fibre obligation (REDUCTION proven; fibre OPEN). -/

/-- The GROUP-oracle fibre sum: the LHS of Target C after the generic engine
    `prob_partial_meas_twoRegQFTMeasState` (`∑` over target-register values `i` of the squared
    control-fibre amplitude at the measured outcome `(j,k)`). -/
noncomputable def groupFibreSum (S : EHWeldSetting) (j k : ℕ)
    (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) : ℝ :=
  ∑ i : Fin (2 ^ S.bits),
    Complex.normSq
      (fiberCtrl (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
        (ehModexpGroupTarget S.g S.y_inv S.N) i
        (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
          (⟨k, hk⟩ : Fin (2 ^ S.ℓ))) 0)

/-- **★ TASK 4 (REDUCTION — PROVEN, kernel-clean). ★**  Target C `faithfulEHMeasurementWeld` holds
    GIVEN the group-fibre equality `groupFibreSum = ehCircuitMeasProb`.  PROVEN by the generic engine
    `prob_partial_meas_twoRegQFTMeasState`: the LHS of Target C IS `groupFibreSum`, so the open content
    is exactly `hfibre`.

    `hfibre` is the OPEN residue→phase bridge: that the GROUP fibre sum over `(g^x·y_inv^y)%N`
    reproduces the integer-exponent consumer `ehCircuitMeasProb` (a `qft2MeasProb` over `ehTarget d`
    on the value set `ehE`).  Its ARITHMETIC core is `ehGroupTarget_exponent_congr` (the group target's
    exponent is `x − y·d` mod the order `r`); its ANALYTIC core is the eigenbasis/peak reduction in
    `CFS.ShortDLPOrbit`/`ShortDLPPeakLaw`, which `ShortDLPOrbit` explicitly flags as open and warns
    must NOT be faked (the group fibres merge integer targets mod `r`, so for RSA-scale `r` this is the
    genuine Lemma-7 argument, not a simple injectivity).  Hence `hfibre` is left as a hypothesis here. -/
theorem faithfulEHMeasurementWeld_of_fibre (S : EHWeldSetting) (j k : ℕ)
    (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ)
    (hfibre : groupFibreSum S j k hj hk = ehCircuitMeasProb S.ℓ S.m S.d j k) :
    faithfulEHMeasurementWeld S j k hj hk := by
  have ha : 0 < S.ℓ + S.m := by have := S.h_ℓ; omega
  have hb : 0 < S.ℓ := by have := S.h_ℓ; omega
  unfold faithfulEHMeasurementWeld
  rw [prob_partial_meas_twoRegQFTMeasState (S.ℓ + S.m) S.ℓ S.bits ha hb
        (ehInput S.ℓ S.m) (ehModexpGroupTarget S.g S.y_inv S.N) j k hj hk]
  exact hfibre

#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.faithfulEHMeasurementWeld_of_fibre

/-! ## §4b. Correct per-run reduction for the real group-fibre probability. -/

/-- The chosen good partner `kPair` is in range for every `j ∈ goodOutcomes`. -/
theorem kPair_lt_of_mem_goodOutcomes (ℓ m d j : ℕ) (hj : j ∈ goodOutcomes ℓ m d) :
    kPair ℓ m d j < 2 ^ ℓ := by
  have hex : ∃ k : ℕ, k < 2 ^ ℓ ∧
      FormalRV.Shor.EkeraHastad.EkeraHastad.EHGoodPair m ℓ d j k :=
    (Finset.mem_filter.mp hj).2
  unfold kPair
  rw [dif_pos hex]
  exact hex.choose_spec.1

/-- Every `j ∈ goodOutcomes` is in the first-register measurement range. -/
theorem mem_goodOutcomes_lt (ℓ m d j : ℕ) (hj : j ∈ goodOutcomes ℓ m d) :
    j < 2 ^ (ℓ + m) :=
  Finset.mem_range.mp (Finset.mem_filter.mp hj).1

/-- The real group-oracle probability assigned to the selected good partner for a first-register
    outcome `j`; zero outside `goodOutcomes`.  This packages the dependent range proofs needed by
    `groupFibreSum`. -/
noncomputable def groupGoodMeasProb (S : EHWeldSetting) (j : ℕ) : ℝ :=
  if hj : j ∈ goodOutcomes S.ℓ S.m S.d then
    groupFibreSum S j (kPair S.ℓ S.m S.d j) (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
      (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj)
  else 0

/-- The group-fibre probability is nonnegative. -/
theorem groupFibreSum_nonneg (S : EHWeldSetting) (j k : ℕ)
    (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) :
    0 ≤ groupFibreSum S j k hj hk := by
  unfold groupFibreSum
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

/-- **Correct faithful per-run reduction.**  To get the GE2021 `≥ 1/8` bound for the real group-valued
    oracle, it is enough to prove the per-good-pair lower bound for `groupFibreSum` itself.  This
    avoids the false shortcut `groupFibreSum = ehCircuitMeasProb`: the latter treats distinct integer
    exponents as orthogonal target states, while the real oracle coherently merges equal group
    elements `[e]g`.

    The remaining analytic target is therefore `hgood`, not equality with the integer-target model. -/
theorem faithfulEH_group_per_run_ge_eighth_of_good_groupFibre (S : EHWeldSetting)
    (hgood : ∀ j (hj : j ∈ goodOutcomes S.ℓ S.m S.d),
      (2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ)) ≤
        groupFibreSum S j (kPair S.ℓ S.m S.d j) (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
          (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj)) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j := by
  have hcount : 2 ^ (S.ℓ + S.m - 1) ≤ (goodOutcomes S.ℓ S.m S.d).card :=
    count_good_pairs_lower_bound_general S.d S.m S.ℓ S.h_m S.h_d0 S.h_dlt
  have hterm : ∀ j ∈ goodOutcomes S.ℓ S.m S.d,
      (2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ)) ≤ groupGoodMeasProb S j := by
    intro j hj
    unfold groupGoodMeasProb
    rw [dif_pos hj]
    exact hgood j hj
  have hnum : (1 / 8 : ℝ) =
      (2 : ℝ) ^ (S.ℓ + S.m - 1) * (2 : ℝ) ^ (-(↑S.ℓ + ↑S.m + 2 : ℤ)) := by
    have hsum : 1 ≤ S.ℓ + S.m := by have := S.h_ℓ; omega
    rw [← zpow_natCast (2 : ℝ) (S.ℓ + S.m - 1),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((S.ℓ + S.m - 1 : ℕ) : ℤ) + (-(↑S.ℓ + ↑S.m + 2 : ℤ)) = -3 by omega]
    norm_num
  calc (1 / 8 : ℝ)
      = (2 : ℝ) ^ (S.ℓ + S.m - 1) * (2 : ℝ) ^ (-(↑S.ℓ + ↑S.m + 2 : ℤ)) := hnum
    _ ≤ ((goodOutcomes S.ℓ S.m S.d).card : ℝ) *
          (2 : ℝ) ^ (-(↑S.ℓ + ↑S.m + 2 : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcount
    _ = ∑ _j ∈ goodOutcomes S.ℓ S.m S.d,
          (2 : ℝ) ^ (-(↑S.ℓ + ↑S.m + 2 : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j := Finset.sum_le_sum hterm

#verify_clean kPair_lt_of_mem_goodOutcomes
#verify_clean mem_goodOutcomes_lt
#verify_clean groupFibreSum_nonneg
#verify_clean faithfulEH_group_per_run_ge_eighth_of_good_groupFibre

/-- **REDUCTION (PROVEN): the per-good group-fibre bound reduces to a SINGLE-fibre peak bound.**
    `groupFibreSum` is a sum of nonneg fibre weights over all target-register values, so it dominates
    ANY single fibre `i₀`.  Hence to discharge the `hgood` hypothesis it suffices to exhibit, for each
    good `(j, kPair)`, ONE group element `i₀` whose squared control-fibre amplitude meets the Dirichlet
    floor `2^{-(ℓ+m+2)}`.  This isolates the genuine open content to a SINGLE coherent group fibre,
    without the (false) integer-target equality. -/
theorem groupFibreSum_ge_fibre (S : EHWeldSetting) (j k : ℕ)
    (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) (i₀ : Fin (2 ^ S.bits)) :
    Complex.normSq
        (fiberCtrl (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
          (ehModexpGroupTarget S.g S.y_inv S.N) i₀
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
            (⟨k, hk⟩ : Fin (2 ^ S.ℓ))) 0)
      ≤ groupFibreSum S j k hj hk := by
  unfold groupFibreSum
  exact Finset.single_le_sum
    (f := fun i => Complex.normSq
      (fiberCtrl (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
        (ehModexpGroupTarget S.g S.y_inv S.N) i
        (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
          (⟨k, hk⟩ : Fin (2 ^ S.ℓ))) 0))
    (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀)

/-! ## §4b. THE GE2021 RSA TARGET — the SUMMED group-fibre bound (route-independent). -/

/-- **★ THE GIDNEY21 RSA TARGET (route-independent statement).**  For each good `j`, the FULL
    `groupFibreSum` at the partner `kPair` meets the Dirichlet floor `2^{-(ℓ+m+2)}` (the honest EH
    target, 1702.00249 l.654, 663).  Discharges the per-run `≥ 1/8` via
    `faithfulEH_group_per_run_ge_eighth_of_sumBound`.  OPEN.
    PAPER-FAITHFUL ROUTE (corrected): with GE2021's `ℓ = m − 20` (`GE2021Params`), `EHNoWrap` is
    satisfiable, so this follows from the no-wrap integer model via `GoodGroupFibreSumBound_of_domination`
    (§4c) once `GroupDominatesEhProb` is discharged from `EHNoWrap` — exactly EH's Lemma-7 analysis
    (1702.00249 l.453).  The UNRESTRICTED mod-`r` merge (the old `ℓ=m` view) is NOT the GE2021 path and
    is unsupported by EH. -/
def GoodGroupFibreSumBound (S : EHWeldSetting) : Prop :=
  ∀ j (hj : j ∈ goodOutcomes S.ℓ S.m S.d),
    (2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ)) ≤
      groupFibreSum S j (kPair S.ℓ S.m S.d j)
        (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
        (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj)

/-- **PROVEN: the real SUMMED bound discharges the faithful per-run `≥ 1/8`** (via the accelerator).
    The per-run reduction itself needs NO `h_no_wrap` — only the SUMMED bound. -/
theorem faithfulEH_group_per_run_ge_eighth_of_sumBound (S : EHWeldSetting)
    (hsum : GoodGroupFibreSumBound S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j :=
  faithfulEH_group_per_run_ge_eighth_of_good_groupFibre S hsum

/-! ## §4c. NO-WRAP EH ROUTE — the PAPER-FAITHFUL GE2021 RSA closure path (`EHNoWrap`, `ℓ = m − 20`).

These reduce the summed bound via the integer `ehProb` model (EH Lemma 7), sound under the no-wrap /
order-size hypothesis `EHNoWrap S : 2^(ℓ+m) + 2^ℓ·d ≤ S.r` (EH 1702.00249 l.453).  ★ CORRECTED: this is the
GE2021 RSA path — GE2021's estimator picks `ℓ = m − 20` (`GE2021Params`, NOT the old `ℓ = m`) precisely so
`EHNoWrap` holds.  The earlier comments calling this "RSA-incompatible" referred to the removed `ℓ = m`
field only (`ge2021_rsa_no_wrap_incompatible`).  The unrestricted mod-`r` merge (old `ℓ=m`) is NOT pursued. -/

/-- **The EH no-wrap / order-size condition** (EH 1702.00249 l.453): `2^(ℓ+m) + 2^ℓ·d ≤ r`.  Under it,
    the integers `e = x − y·d` (`x < 2^(ℓ+m)`, `y < 2^ℓ`) lie in a window of size `< r`, so they do NOT
    collide modulo `r` — the regime where Lemma 7's integer analysis applies verbatim.  GE2021's RSA
    estimator picks `ℓ = m − 20` precisely "to respect assumptions in the analysis" (estimate_costs.py),
    i.e. to make this hold; it is FALSE under the old (removed) `ℓ = m` (`ge2021_rsa_no_wrap_incompatible`). -/
def EHNoWrap (S : EHWeldSetting) : Prop :=
  2 ^ (S.ℓ + S.m) + 2 ^ S.ℓ * S.d ≤ S.r

/-- **(NO-WRAP) The reindexing domination obligation.**  For each good `j`, the integer `ehProb` at the
    good pair is `≤` the real `groupFibreSum`.  Under `EHNoWrap` the integers `e = x − y·d` do NOT collide
    mod `r`, so the group fibres reindex bijectively to integer-`e` fibres on the domain and the
    `ehE`-restricted integer sum is dominated by the full group sum.  This is the paper's `T_e` reindexing
    (1702.00249 l.654–663), an INEQUALITY (NOT the refuted equality).  Left as a named obligation here
    (the analytic core); discharging it from `EHNoWrap` is the remaining EH analytic step. -/
def GroupDominatesEhProb (S : EHWeldSetting) : Prop :=
  ∀ j (hj : j ∈ goodOutcomes S.ℓ S.m S.d),
    ehProb S.ℓ S.m S.d j (kPair S.ℓ S.m S.d j)
      ≤ groupFibreSum S j (kPair S.ℓ S.m S.d j)
          (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
          (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj)

/-- **(NO-WRAP VARIANT, PROVEN reduction.)** Domination → summed bound, composing `ehProb_ge_of_good`
    (integer Lemma-7 floor) with `GroupDominatesEhProb`.  Sound only in the no-wrap regime (§4c); NOT
    a GE2021 RSA closure. -/
theorem GoodGroupFibreSumBound_of_domination (S : EHWeldSetting)
    (hdom : GroupDominatesEhProb S) : GoodGroupFibreSumBound S := by
  intro j hj
  exact le_trans
    (ehProb_ge_of_good S.ℓ S.m S.d j (kPair S.ℓ S.m S.d j) S.h_ℓ S.h_m S.h_dlt
      (kPair_good S.ℓ S.m S.d j hj))
    (hdom j hj)

/-- **(NO-WRAP ROUTE, PROVEN.)** `GroupDominatesEhProb` → per-run `≥ 1/8`.  This is the CORRECTED
    GE2021/EH closure route: it is sound under `EHNoWrap` (`2^(ℓ+m)+2^ℓ·d ≤ r`, EH 1702.00249 l.399, 466),
    which GE2021's RSA estimator ensures via `ℓ = m − 20` (`GE2021Params`).  Only the OLD `ℓ = m`
    specialization was incompatible (`ge2021_rsa_no_wrap_incompatible`). -/
theorem faithfulEH_group_per_run_ge_eighth_of_domination (S : EHWeldSetting)
    (hdom : GroupDominatesEhProb S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j :=
  faithfulEH_group_per_run_ge_eighth_of_sumBound S (GoodGroupFibreSumBound_of_domination S hdom)

#verify_clean GoodGroupFibreSumBound_of_domination
#verify_clean faithfulEH_group_per_run_ge_eighth_of_sumBound
#verify_clean faithfulEH_group_per_run_ge_eighth_of_domination

/-- **⚠️ DEMOTED — a STRONGER sufficient condition (single fibre), NOT the paper's Lemma 7.**  Asks one
    group element `i₀` to carry the WHOLE `2^{-(ℓ+m+2)}` floor.  The paper instead SUMS over all `e`
    (1702.00249 l.654, 663), so this single-fibre form is strictly stronger and may be FALSE / far too
    strong — do NOT pursue it as the route.  The faithful route is `GoodGroupFibreSumBound` (§4b).  Kept
    only to record that, by `groupFibreSum_ge_fibre`, it WOULD also suffice. -/
def GoodGroupFibrePeak (S : EHWeldSetting) : Prop :=
  ∀ j (hj : j ∈ goodOutcomes S.ℓ S.m S.d),
    ∃ i₀ : Fin (2 ^ S.bits),
      (2 : ℝ) ^ (-(S.ℓ + S.m + 2 : ℤ)) ≤
        Complex.normSq
          (fiberCtrl (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
            (ehModexpGroupTarget S.g S.y_inv S.N) i₀
            (kron_vec_combine
              (⟨j, mem_goodOutcomes_lt S.ℓ S.m S.d j hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
              (⟨kPair S.ℓ S.m S.d j, kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj⟩
                : Fin (2 ^ S.ℓ))) 0)

/-- **PROVEN: the single-fibre peak obligation discharges the faithful per-run `≥ 1/8` bound.**
    Composes `GoodGroupFibrePeak` (the open Lemma-7 core) → `groupFibreSum_ge_fibre` →
    `faithfulEH_group_per_run_ge_eighth_of_good_groupFibre`.  So the WHOLE faithful EH per-run bound on
    the real group-valued oracle now rests on exactly one obligation: a single coherent group-fibre
    Dirichlet peak.  No integer-target shortcut, no faked instance. -/
theorem faithfulEH_group_per_run_ge_eighth_of_peak (S : EHWeldSetting)
    (hpeak : GoodGroupFibrePeak S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j := by
  refine faithfulEH_group_per_run_ge_eighth_of_good_groupFibre S (fun j hj => ?_)
  obtain ⟨i₀, hi₀⟩ := hpeak j hj
  exact le_trans hi₀
    (groupFibreSum_ge_fibre S j (kPair S.ℓ S.m S.d j)
      (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
      (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj) i₀)

#verify_clean groupFibreSum_ge_fibre
#verify_clean faithfulEH_group_per_run_ge_eighth_of_peak

/-! ## §3. TASK 3 — concrete group-valued two-register modexp oracle SKELETON + layout obligation. -/

/-- Residue-table family for base `c` (square-and-multiply schedule), `mod 2^bits` (coset rep) —
    the `Tfam` shape `ShorModExpAt.multiplyAddAt_block_residue_value` consumes (with `c := base^(2^mblk)`). -/
def ehTfam (c bits w : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun mblk k v => (c ^ (2 ^ mblk) * (2 ^ w) ^ k * v) % 2 ^ bits

/-- **CLASSICAL-exponent modexp building block (`EGate` level) — NOT the two-register oracle.**
    Composes two `modExpAt` instances with bases `g` and `y_inv`.

    ⚠️ HONEST FINDING (Task 3): `modExpAt`/`multiplyAddAt` BAKE the exponent into the *classical*
    table family `ehTfam c = c^(2^mblk)`, and their address registers `addrBaseOf` read the
    MULTIPLICAND windows, NOT any exponent register.  So this term computes `(g^{E₁}·y_inv^{E₂})`
    for exponents `E₁,E₂` fixed CLASSICALLY by the table schedule — it does NOT read the quantum
    exponent registers `e₁,e₂`.  It is therefore a building block, NOT the faithful EH oracle; the
    missing piece (exponent windows DRIVING the lookups, paper l.582) is the typed obligation
    `EHOracleExponentFaithful` below, which this term is NOT claimed to satisfy. -/
def ehTwoRegModexpRaw (w bits g y_inv q_start numMults numWin : ℕ) : EGate :=
  EGate.seq
    (modExpAt w bits bits (ehTfam g bits w) q_start numMults numWin)
    (modExpAt w bits bits (ehTfam y_inv bits w) q_start numMults numWin)

/-- **TASK 2 — the non-vacuous INPUT CONTRACT** for a faithful two-register EH oracle on basis state
    `g0`.  Pins the layout the oracle must act on: two DISJOINT exponent registers `e₁` (`ℓ+m` qubits
    at base `eb1`) and `e₂` (`ℓ` qubits at base `eb2`); a COSET-ONE product accumulator at
    `[q_start, q_start+2·bits+1)` (decodes to `1` — the real modexp start, NOT the abstract `0`-target
    of `twoRegOracleState … (fun _ _ => 0)`); and a clean carry/scratch slot.  Non-vacuous: it
    constrains `g0` on every named region (little-endian bit encodings + a decode equation). -/
structure EHOracleInputLayout (ℓ m w bits numWin q_start eb1 eb2 e1 e2 : ℕ)
    (g0 : ℕ → Bool) : Prop where
  /-- `e₁` is little-endian in `[eb1, eb1+(ℓ+m))`. -/
  enc_e1 : ∀ i, i < ℓ + m → g0 (eb1 + i) = e1.testBit i
  /-- `e₂` is little-endian in `[eb2, eb2+ℓ)`. -/
  enc_e2 : ∀ i, i < ℓ → g0 (eb2 + i) = e2.testBit i
  /-- explicit exponent bound for `e₁` (low-bit semantics: the register holds exactly `e₁`). -/
  bound_e1 : e1 < 2 ^ (ℓ + m)
  /-- explicit exponent bound for `e₂`. -/
  bound_e2 : e2 < 2 ^ ℓ
  /-- the two exponent registers are disjoint from each other. -/
  disjoint_e : eb1 + (ℓ + m) ≤ eb2 ∨ eb2 + ℓ ≤ eb1
  /-- `e₁` register does not overlap the accumulator block `[q_start, q_start+2·bits+1)`. -/
  e1_off_acc : eb1 + (ℓ + m) ≤ q_start ∨ q_start + (2 * bits + 1) ≤ eb1
  /-- `e₂` register does not overlap the accumulator block. -/
  e2_off_acc : eb2 + ℓ ≤ q_start ∨ q_start + (2 * bits + 1) ≤ eb2
  /-- the product accumulator is COSET-ONE (decodes to `1` — the real modexp start). -/
  coset_one : decodeReg (fun i => q_start + 2 * i + 1) bits g0 = 1
  /-- the carry/scratch slot at `q_start` is clean. -/
  scratch_clean : g0 q_start = false
  /-- the windowed-lookup ADDRESS/ANCILLA workspace `[addrBaseOf 0, … numWin·2w)` above the
      accumulator starts clean (the layout `modExpAt`'s lookups read/write). -/
  addr_clean : ∀ q, q_start + (2 * bits + 1) ≤ q →
      q < q_start + (2 * bits + 1) + numWin * (2 * w) → g0 q = false

/-- **★ TASK 3 — the typed LAYOUT-ADAPTER obligation (NOT hidden in a comment). ★**  A candidate
    oracle `O : EGate` is *exponent-faithful* iff, on EVERY layout-valid input (`EHOracleInputLayout`),
    its accumulator residue depends on the ENCODED quantum exponents `(e₁,e₂)` exactly as
    `(g^{e₁}·y_inv^{e₂}) mod N = ehModexpGroupTarget g y_inv N e₁ e₂`.  This is the precise property the
    classical-exponent `ehTwoRegModexpRaw` does NOT have (its output is independent of `g0`'s `e₁,e₂`
    windows).  Building an `O` that DOES require the windowed-modexp exponent-window adapter/preloader
    (paper 1905.09749 l.582).  OPEN: no instance asserted.

    ⚠️ NECESSARY-BUT-INSUFFICIENT: this is only a `Nat`-level residue contract on `O.applyNat`.  A real
    syntactic-circuit faithful oracle ALSO needs, and this does NOT yet assert: (a) a `BaseUCom`/
    `uc_eval` state-level basis action (not just the decoded residue), (b) preservation of the two
    exponent registers `e₁,e₂` (control untouched), (c) full scratch/address cleanup (ancillas returned
    to `0`), (d) the LINEARITY LIFT from this basis action to the uniform-superposition
    `twoRegOracleState`, and (e) an ACTUAL exponent-addressed gate construction.  Do NOT read this Prop
    as syntactic-circuit semantic correctness. -/
def EHOracleExponentFaithful
    (ℓ m w bits numWin g y_inv N q_start eb1 eb2 : ℕ) (O : EGate) : Prop :=
  ∀ (e1 e2 : ℕ) (g0 : ℕ → Bool),
    EHOracleInputLayout ℓ m w bits numWin q_start eb1 eb2 e1 e2 g0 →
      decodeReg (fun i => q_start + 2 * i + 1) bits (O.applyNat g0) % N
        = ehModexpGroupTarget g y_inv N e1 e2

-- The targets/obligations are well-formed over the REAL consumer state (only the REDUCTION is proven):
#check @ehFaithfulOraclePreparesState
#check @ehFaithfulModexpPreparesGroupState
#check @ehGroupTarget_exponent_congr           -- PROVEN (Task 2)
#check @faithfulEHMeasurementWeld              -- Target C (def : Prop)
#check @groupFibreSum
#check @faithfulEHMeasurementWeld_of_fibre     -- reduction to the (RSA-incompatible) DEMOTED equality obligation
-- ★ OLD-ℓ=m GUARD: no-wrap is FALSE only under the REMOVED ℓ=m field (NOT the corrected setting):
#check @ge2021_rsa_no_wrap_incompatible        -- PROVEN, kernel-clean (old-ℓ=m-only guard)
-- ★ GE2021 RSA TARGET (§4b): the SUMMED group-fibre bound, per-run via:
#check @GoodGroupFibreSumBound                 -- the RSA target (OPEN; closed via the no-wrap route below)
#check @faithfulEH_group_per_run_ge_eighth_of_sumBound  -- PROVEN: SUMMED bound → ≥ 1/8
-- (NO-WRAP ROUTE, §4c — the CORRECTED GE2021/EH closure path under EHNoWrap, ℓ=m−20, GE2021Params):
#check @EHNoWrap                                -- the paper-faithful order-size hypothesis (EH l.399, 466)
#check @GroupDominatesEhProb                    -- the no-wrap reindexing obligation (INEQUALITY)
#check @GoodGroupFibreSumBound_of_domination   -- PROVEN: domination → summed bound
#check @faithfulEH_group_per_run_ge_eighth_of_domination  -- PROVEN: domination → ≥ 1/8
-- (secondary, DEMOTED) single-fibre route — strictly stronger, may be false; not the paper's theorem:
#check @groupFibreSum_ge_fibre
#check @GoodGroupFibrePeak
#check @EHOracleInputLayout                    -- Task 2 input contract (strengthened)
#check @ehTwoRegModexpRaw                       -- classical-exponent building block (NOT the oracle)
#check @EHOracleExponentFaithful               -- Task 3 layout-adapter obligation (open)
-- The verified consumer they must feed (already kernel-clean):
#check @FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.prob_partial_meas_eq_ehCircuitMeasProb
-- The base-parametric oracle source to build O from (base is the table-family parameter):
#check @FormalRV.Shor.WindowedComposedAt.modExpAt
#check @FormalRV.Audit.GidneyEkera2021.ShorModExpAt.multiplyAddAt_block_residue_value

end FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
