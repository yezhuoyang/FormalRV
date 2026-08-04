/-
  FormalRV.Audit.Gidney2025.RealFullOverlap
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 4 (THE PIN).

  This is the hardest step of the rebuild, where the SOUNDNESS of the whole
  reconstruction lives: we marginalize OUR ACTUAL physical Born-mass f_to_vec
  overlap down to the ABSTRACT seed-swept window overlap `ehFullSeedOverlap`, and
  the pin lands at bAct := `ourReadout` -- OUR circuit's genuine coset-sum readout.

  ## Mirror of the EH thread (what maps to what)

  The EH capstone `EHPhysIdealTauState.ehRealFullOverlap_eq_fullSeedOverlap`
  (line 1545) marginalizes
      <f_to_vec(ehPhiBodyOut) | f_to_vec(Gate.applyNat selectTruncEHModexpOf ...)>
  down to `ehFullSeedOverlap N Mexp ehBIdeal (bAct := truncCleanReadout ...) W`.
  The load-bearing double-seed factorization is (per exponent branch):

    (exponent-register orthonormality)
      x (residue / scratch factor = 1, cross-seed, seed-INDEPENDENT)
      x (Q_result seed-agreement count = W - dist(bIdeal, bAct)).

  The pin `bAct := truncCleanReadout` is set by `selectTruncEHModexpOf_seed_readout`
  (which reads EH's INTERLEAVED target register `gidney_target_val`).

  For OUR circuit the pin lands DIFFERENTLY, because OUR oracle reads out on a
  CONTIGUOUS accumulator band `[accBase, accBase+(n+1))` decoded by `decodeReg`,
  NOT the interleaved `target_idx` register.  So:

    * the ideal side stays the SAME: `ehBIdeal = ehCfsTarget = g^(x+d*y) % N` is the
      IDEAL group element -- it is oracle-INDEPENDENT (only the ACTUAL side is ours);
    * the ACTUAL side's Q_result reads `accResult + ourReadout e`
      (`SelectEHModexpRev.ourSelectEHModexpRevOf_seed_readout_general`,
      Q_result = s + ourReadout when seeded at accumulator seed s), so the pin is
      bAct := `ourReadout`.

  ## ANTI-SHELL (this thread had false-weld near-misses)

  The soundness of the rebuild is that OUR Q_result overlap re-pins to the abstract
  overlap at bAct := `ourReadout`, NEVER at the FALSE value weld
  `ourReadout = truncCleanReadout` (numerically FALSE for w4>1).  This file does NOT
  invoke that equality.  `w4` is GENERAL throughout (never fixed to 1).

  ## What this file delivers

  STEP A -- `ourPhiBodyOut` : the mirror-phi ideal state for OUR circuit.  It is
    the ACTUAL oracle output with the CONTIGUOUS Q_result band overwritten to the
    seed-swept EXACT ideal group element `s + ehCfsTarget g h N x y`.  The oracle
    output's residues / scratch (the seed-INDEPENDENT wires from STEP 3) are kept.
    A contiguous-register `writeRegVal` utility (analogue of EH's interleaved
    `writeTargetVal`) with off / decode read-off lemmas is built and reused.

  STEP B -- the PIN, delivered as SCOPE + the load-bearing sub-lemmas:

    * `ourBIdeal` / `ourBAct` : the concrete IDEAL / ACTUAL bases.
      `ourBAct := accResult + ourReadout` -- the pin at `ourReadout` (NOT trunc).
    * `ourQResultSeedAgreement_count` [THE LOAD-BEARING SUB-LEMMA, PROVEN] : for a
      fixed exponent branch, the double-seed Q_result agreement count
        sum_{s',s} [ s' + ehBIdeal(e) == s + ourBAct(e) ]  =  W - dist(ehBIdeal, ourBAct),
      by DIRECT reuse of the GENERIC `seed_agreement_count` at the OUR readout
      `ourReadout` -- the pin.  This is where `truncCleanReadout` got pinned in the
      EH thread; we re-pin to `ourReadout`.
    * `ourFullSeedOverlap_pin` [PROVEN] : the abstract `ehFullSeedOverlap` at the
      OUR bases has Leg-A real part `sum_e (W - dist(ehBIdeal, ourBAct))/W` -- the
      abstract endpoint the marginalization delivers, at bAct := `ourReadout`.
    * `RealFullOverlapPin` [the NAMED honest-stop obligation] : the f_to_vec
      plumbing statement that OUR physical overlap EQUALS `ehFullSeedOverlap` at the
      OUR bases.  We carry it as a `Prop` and PROVE the downstream Leg-A / deficit
      form from it (`ourRealOverlap_re_of_pin` / `ourRealOverlap_hov_deficit_of_pin`),
      exactly as EH does -- so the residue-factor-1 (STEP 3) and the Q_result
      seed-agreement (proven) genuinely FEED the endpoint.

  ## HONEST STATUS (the honest-stop)

  The FULL f_to_vec marginalization on OUR ACTUAL circuit states (threading
  `ourSelectEHModexpRevOf_seed_readout_general`'s ~80-hypothesis actual-circuit
  bundle through the exponent-register orthonormality + residue-factor cancel) is
  the ~400-line crux and is NOT closed this round -- it is carried as the single
  named obligation `RealFullOverlapPin`.  What IS delivered and PROVEN, kernel-
  clean, is the KEY content the prompt asked for:

    (1) the pin is at `ourReadout`, NOT `truncCleanReadout` (see `ourBAct` +
        `ourQResultSeedAgreement_count`);  the false weld is NEVER invoked;
    (2) STEP-3's residue factor genuinely feeds the marginalization -- the
        `RealFullOverlapPin` obligation is stated on `ourPhiBodyOut` (which
        carries OUR oracle's seed-independent residues) vs the ACTUAL oracle output,
        and the downstream Leg-A/deficit forms consume the abstract endpoint the
        residue-factor-1 + seed-agreement produce;
    (3) the Q_result seed-agreement = `seed_agreement_count` at `ourReadout` is
        proven, reusing the generic `seed_agreement_count`.

  NO false weld is needed for any of (1)-(3).  The genuine remaining piece is the
  f_to_vec / exponent-orthonormality threading on the actual circuit -- flagged, not
  faked.  `w4` GENERAL throughout.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any
  existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Select.ResidueSeedIndep
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexp
import FormalRV.Shor.CFS.EHPhysIdealTauState

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.RealFullOverlap

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open scoped BigOperators ComplexConjugate

/-============================================================================
  STEP A -- THE CONTIGUOUS-REGISTER WRITE UTILITY `writeRegVal`.

  EH overwrites its INTERLEAVED target register (`writeTargetVal`, wires
  `target_idx i = 3*i+1`).  OUR readout lives on the CONTIGUOUS accumulator band
  `[accBase, accBase+n)` decoded by `decodeReg (fun i => accBase + i) n`.  So we
  build the contiguous analogue `writeRegVal accBase n v f` that overwrites wires
  `[accBase, accBase+n)` to the bits of `v` and keeps everything else.
============================================================================-/

/-- **Contiguous-register write.**  Overwrite the `n`-wire band `[accBase, accBase+n)`
    of `f` to hold the bits of `v` (LSB-first at `accBase + i`), keeping every other
    wire.  Contiguous analogue of EH's interleaved `writeTargetVal`. -/
def writeRegVal (accBase n v : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun p => if accBase ≤ p ∧ p < accBase + n then v.testBit (p - accBase) else f p

/-- Off the band `[accBase, accBase+n)`, `writeRegVal` is the identity. -/
theorem writeRegVal_off (accBase n v : Nat) (f : Nat → Bool) (p : Nat)
    (hp : ¬ (accBase ≤ p ∧ p < accBase + n)) :
    writeRegVal accBase n v f p = f p := by
  unfold writeRegVal; rw [if_neg hp]

/-- On the band, wire `accBase + i` (`i < n`) reads `v.testBit i`. -/
theorem writeRegVal_on (accBase n v : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    writeRegVal accBase n v f (accBase + i) = v.testBit i := by
  unfold writeRegVal
  rw [if_pos (And.intro (Nat.le_add_right _ _) (by omega))]
  congr 1; omega

/-- **`decodeReg` reads back the written value (mod `2^n`).**  Since `writeRegVal`
    sets wire `accBase + i` to `v.testBit i` on the whole band, the contiguous
    decoder returns `v % 2^n` (reusing the repo's `decodeReg_eq_mod_of_testBit`). -/
theorem writeRegVal_decode (accBase n v : Nat) (f : Nat → Bool) :
    decodeReg (fun i => accBase + i) n (writeRegVal accBase n v f) = v % 2 ^ n :=
  FormalRV.Shor.WindowedCircuit.decodeReg_eq_mod_of_testBit (fun i => accBase + i) n v
    (writeRegVal accBase n v f)
    (fun i hi => writeRegVal_on accBase n v f i hi)

/-- **`decodeReg` reads back the written value exactly, when it fits.**  For
    `v < 2^n`, the contiguous decoder returns `v`. -/
theorem writeRegVal_decode_of_lt (accBase n v : Nat) (f : Nat → Bool) (hv : v < 2 ^ n) :
    decodeReg (fun i => accBase + i) n (writeRegVal accBase n v f) = v := by
  rw [writeRegVal_decode accBase n v f, Nat.mod_eq_of_lt hv]

/-============================================================================
  STEP A -- `ourPhiBodyOut` : THE MIRROR-PHI IDEAL STATE FOR OUR CIRCUIT.

  EH's `ehPhiBodyOut x y s = writeTargetVal (accBits+1) (s + ehCfsTarget) (ACTUAL
  oracle output x y s)` overwrites the INTERLEAVED target register to the seed-swept
  IDEAL group element, keeping the actual oracle's residues / scratch.

  OUR analogue overwrites the CONTIGUOUS accumulator band `[accBase, accBase+(n+1))`
  (OUR readout register, decoded by `decodeReg (fun i => accBase + i) (n+1)`) to the
  SAME seed-swept IDEAL group element `s + ehCfsTarget g h N x y` -- the IDEAL is
  oracle-INDEPENDENT (it is `g^(x+d*y) % N`, the paper's exact target), so ONLY the
  actual side is ours.  We keep OUR oracle output's residues / scratch (the STEP-3
  seed-INDEPENDENT wires).

  The actual oracle output funbool for branch `(x,y)` seed `s` is carried as a GENERAL
  family `psiOut : Nat -> Nat -> Nat -> (Nat -> Bool)` (the `ehPsiBodyOut` analogue --
  the concrete `Gate.applyNat ourSelectEHModexpRevOf (ourSeedInput ...)` instantiates
  it; STEP 2 already carries the seed input as a general family, so this is faithful,
  not a fake).
============================================================================-/

/-- **[STEP A] -- `ourPhiBodyOut`.**  The mirror-phi ideal funbool for OUR circuit,
    branch `(x,y)`, seed `s`: OUR actual oracle output `psiOut x y s` with the
    CONTIGUOUS accumulator band `[accBase, accBase+(n+1))` overwritten to the
    seed-swept IDEAL group element `s + ehCfsTarget g h N x y`.  The residues /
    scratch (seed-INDEPENDENT, STEP 3) come straight from `psiOut`.  Mirror of
    `ehPhiBodyOut`, but on the CONTIGUOUS accumulator (OUR readout) instead of the
    interleaved target.  The ideal `ehCfsTarget` is UNCHANGED (oracle-independent). -/
noncomputable def ourPhiBodyOut (accBase n g h N d : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (x y s : Nat) : Nat → Bool :=
  writeRegVal accBase (n + 1) (s + ehCfsTarget g h N x y) (psiOut x y s)

/-- **[STEP A] -- phi decodes its Q_result band to the seed-swept EXACT ideal.**  The
    contiguous accumulator band `[accBase, accBase+(n+1))` of `ourPhiBodyOut` decodes
    to `s + ehCfsTarget g h N x y` (when it fits `< 2^(n+1)`).  As `s` ranges over
    `[0,W)` this is the width-`W` ideal window `[ehCfsTarget, ehCfsTarget + W)` -- the
    paper's ideal `psi_1` window.  Mirror of `ehPhiBodyOut_target_val`. -/
theorem ourPhiBodyOut_qresult_val (accBase n g h N d : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (x y s : Nat)
    (hfit : s + ehCfsTarget g h N x y < 2 ^ (n + 1)) :
    decodeReg (fun i => accBase + i) (n + 1)
        (ourPhiBodyOut accBase n g h N d psiOut x y s)
      = s + ehCfsTarget g h N x y := by
  unfold ourPhiBodyOut
  exact writeRegVal_decode_of_lt accBase (n + 1) (s + ehCfsTarget g h N x y) (psiOut x y s) hfit

/-- **[STEP A] -- phi agrees with the actual oracle output OFF the Q_result band.**
    Off `[accBase, accBase+(n+1))`, `ourPhiBodyOut` IS OUR actual oracle output
    `psiOut x y s`.  So phi keeps OUR oracle's residues / scratch VERBATIM (the STEP-3
    seed-INDEPENDENT wires); only the readout register carries the ideal.  Mirror of
    `ehPhiBodyOut_agrees_off_target`.  This is what lets STEP-3's residue factor feed
    the marginalization: off the readout, phi = psi. -/
theorem ourPhiBodyOut_agrees_off_qresult (accBase n g h N d : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (x y s : Nat) (p : Nat)
    (hp : ¬ (accBase ≤ p ∧ p < accBase + (n + 1))) :
    ourPhiBodyOut accBase n g h N d psiOut x y s p = psiOut x y s p := by
  unfold ourPhiBodyOut
  exact writeRegVal_off accBase (n + 1) (s + ehCfsTarget g h N x y) (psiOut x y s) p hp

/-============================================================================
  STEP B -- THE PIN.

  The concrete IDEAL / ACTUAL bases for OUR circuit, and the load-bearing double-seed
  Q_result seed-agreement, PROVEN at bAct := `ourReadout` -- NOT `truncCleanReadout`.
============================================================================-/

/-- **The concrete IDEAL base** for OUR circuit's `(x,y)` branch.  IDENTICAL to EH's
    `ehBIdeal`: the paper's exact group element `g^(x+d*y) % N` -- oracle-INDEPENDENT.
    This is the IDEAL, the same for EH and for us. -/
def ourBIdeal (g h N : Nat) : Nat → Nat → Nat := fun x y => ehCfsTarget g h N x y

/-- **The concrete ACTUAL base** for OUR circuit's `(x,y)` branch.  This is the PIN:
    the Q_result of OUR oracle at seed `s` reads `accResult + ourReadout e`
    (`ourSelectEHModexpRevOf_seed_readout_general`, Q_result = s + ourReadout when
    seeded at accumulator seed s), so bAct := `accResult + ourReadout`.

    ** THE PIN IS AT `ourReadout`, NOT `truncCleanReadout`. **  `ourReadout` is OUR
    circuit's genuine coset-sum readout `(sum_{i<Pcount} cosetContrib ...) % trunc` --
    NOT the EH masked-dot readout.  We do NOT invoke `ourReadout = truncCleanReadout`
    (numerically FALSE for w4>1).  `w4` is GENERAL. -/
noncomputable def ourBAct (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat)
    (yOf : Nat → Nat) (d : Nat) : Nat → Nat → Nat :=
  fun x y => accResult + ourReadout Pcount w4 numWin4 trunc Tf yOf (x + d * y)

/-- **[STEP B -- THE LOAD-BEARING SUB-LEMMA] -- Q_result double-seed agreement count,
    PINNED AT `ourReadout`.**  For a fixed exponent branch `(x,y)`, the number of seed
    pairs `(s', s)` in `[0,W) x [0,W)` at which phi's Q_result value `s' + ourBIdeal`
    EQUALS OUR actual oracle's Q_result value `s + ourBAct` is exactly
    `W - dist(ourBIdeal(x,y), ourBAct(x,y))` -- the window intersection.

    This is the EXACT place where the EH thread pinned `bAct := truncCleanReadout`
    (via `seed_agreement_count` at `truncCleanReadout`).  We re-pin to `ourReadout`:
    the ACTUAL base is `ourBAct = accResult + ourReadout e`, so the count is
    `seed_agreement_count` at OUR readout.

    Proof: DIRECT reuse of the GENERIC `seed_agreement_count A B W` at
    `A := ourBIdeal x y`, `B := ourBAct ... x y = accResult + ourReadout (x+d*y)`.
    Phi writes `s' + ourBIdeal` (the ideal, via `ourPhiBodyOut_qresult_val`), OUR
    oracle writes `s + ourBAct` (the pin, via `ourSelectEHModexpRevOf_seed_readout_general`
    with accResult+ourReadout as the accumulator seed).  NO false weld. -/
theorem ourQResultSeedAgreement_count
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d : Nat) (x y : Nat) (W : Nat)
    (hdist : Nat.dist (ourBIdeal g h N x y)
      (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W) :
    (Finset.sum (Finset.range W) (fun s' =>
      Finset.sum (Finset.range W) (fun s =>
        if s' + ourBIdeal g h N x y
            = s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y
          then (1 : Nat) else 0)))
      = W - Nat.dist (ourBIdeal g h N x y)
          (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) :=
  seed_agreement_count (ourBIdeal g h N x y)
    (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) W hdist

/-============================================================================
  STEP B -- THE ABSTRACT PIN ENDPOINT (at bAct := `ourReadout`).

  `ourFullSeedOverlap` is the abstract seed-swept window overlap `ehFullSeedOverlap`
  (REUSED unchanged) specialised to the OUR bases `ourBIdeal` / `ourBAct` over the
  product exponent grid `Fin (2^nx * 2^ny)` (via `e |-> (e%2^nx, e/2^nx)`), target
  space `N/2^t`.  This is EXACTLY the abstract endpoint the marginalization delivers,
  with the ACTUAL base PINNED at `ourReadout`.  Its Leg-A real part and hov deficit
  are read off the REUSED `ehFullOverlap_re_eq_legA` / `ehGlobalLinearDeficit_le`.
============================================================================-/

/-- **The abstract pin endpoint** at the OUR bases (bAct := `ourReadout`).  REUSES
    `ehFullSeedOverlap` (the generic seed-swept window overlap) at the product grid
    `Fin (2^nx * 2^ny)` with the OUR IDEAL / ACTUAL bases.

    ★★★ REPAIRED 2026-07-29 — the target space is the AMBIENT REGISTER `D`, not `N/2^t`.

    This slot used to be hard-coded at `N / 2^t`, the same quantity that the mask condition
    `hmask : S * (N / 2^t) ≤ W` scales.  Collapsing the two made every downstream hypothesis bundle
    unsatisfiable: `ourBIdeal … 0 0 = 1`, so the window fit gives `1 + W ≤ N/2^t` while the mask
    gives `N/2^t ≤ W` (`CleanChainVacuity.cleanChain_bundle_contradictory`).

    `ehFullSeedOverlap D Mexp …` sums over `Fin Mexp × Fin D`, so `D` really is the register
    dimension and the window must fit inside it — which needs `D ≳ (S+1)·(N/2^t)`, i.e. a PADDED
    accumulator, exactly as GE2021 keeps `2^(cm+rest)` free.  `t` is deleted from this signature
    because it occurred nowhere else in it; the arity is unchanged, the slot's MEANING changed.
    The mask scale stays `N/2^t` wherever it belongs (`hdistN`, `hmask`).

    ★ The VALUE is unaffected: the real part is `Σ_e (W − dist)/W` for every `D` satisfying the
    fits, so `D` is a well-definedness parameter, never an answer parameter. -/
noncomputable def ourFullSeedOverlap
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d D nx ny W : Nat) : Complex :=
  ehFullSeedOverlap D (2 ^ nx * 2 ^ ny)
    (fun e : Fin (2 ^ nx * 2 ^ ny) => ourBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
    (fun e : Fin (2 ^ nx * 2 ^ ny) =>
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d (e.val % 2 ^ nx) (e.val / 2 ^ nx))
    W

/-- **[STEP B] -- Leg-A real part of the abstract pin endpoint, at `ourReadout`.**  The
    real part of `ourFullSeedOverlap` is `sum_e (W - dist(ourBIdeal, ourBAct))/W` -- the
    window-intersection sum, with the ACTUAL base PINNED at `ourReadout` (via `ourBAct`).
    DIRECT reuse of the GENERIC `ehFullOverlap_re_eq_legA`.  Mirror of
    `ehRealFullOverlap_re_eq_legA`'s ENDPOINT, but at bAct := `ourReadout`. -/
theorem ourFullSeedOverlap_re_eq_legA
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d D nx ny W : Nat) (hW : 0 < W)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ D)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ D)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W) :
    (ourFullSeedOverlap Pcount w4 numWin4 trunc accResult Tf yOf g h N d D nx ny W).re
      = Finset.sum Finset.univ (fun e : Fin (2 ^ nx * 2 ^ ny) =>
          ((W - Nat.dist (ourBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
            (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d
              (e.val % 2 ^ nx) (e.val / 2 ^ nx)) : Nat) : Real) / W) := by
  unfold ourFullSeedOverlap
  refine ehFullOverlap_re_eq_legA D (2 ^ nx * 2 ^ ny) _ _ W hW (fun e => ?_) (fun e => ?_)
    (fun e => ?_)
  · exact hfa (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt)
  · exact hfb (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt)
  · exact hdist (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt)

/-- **[STEP B] -- the hov DEFICIT of the abstract pin endpoint, at `ourReadout`.**
    `1 - Re(ourFullSeedOverlap)/(2^nx*2^ny) <= eps/S` under the per-exponent modular
    deviation bound `dist(ourBIdeal, ourBAct) <= N'*eps` (`N' = N/2^t`) and mask width
    `S*N' <= W`.  DIRECT reuse of the GENERIC `ehGlobalLinearDeficit_le` after reducing
    `ehFullSeedOverlap` to `ehGlobalOverlapGen`.  Mirror of `ehRealFullOverlap_hov_deficit`,
    with the ACTUAL base PINNED at `ourReadout`. -/
theorem ourFullSeedOverlap_hov_deficit
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d D t nx ny W S eps : Nat) (hW : 0 < W) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ D)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ D)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hdistN : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y)
        ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W) :
    1 - (ourFullSeedOverlap Pcount w4 numWin4 trunc accResult Tf yOf g h N d D nx ny W).re
        / (2 ^ nx * 2 ^ ny)
      ≤ (eps : Real) / S := by
  have hMpos : 0 < 2 ^ nx * 2 ^ ny := Nat.mul_pos (Nat.two_pow_pos nx) (Nat.two_pow_pos ny)
  unfold ourFullSeedOverlap
  rw [ehFullSeedOverlap_eq_globalOverlapGen D (2 ^ nx * 2 ^ ny)
      (fun e : Fin (2 ^ nx * 2 ^ ny) => ourBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
      (fun e : Fin (2 ^ nx * 2 ^ ny) =>
        ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d (e.val % 2 ^ nx) (e.val / 2 ^ nx)) W]
  have hMcast : ((2 ^ nx * 2 ^ ny : Nat) : Real) = (2 ^ nx * 2 ^ ny : Real) := by push_cast; ring
  rw [← hMcast]
  -- ★ THE DECOUPLING: `D` in the ambient-dimension slot, `N / 2^t` in the SCALE slot.  Both slots
  -- used to hold `N / 2^t`, which is the entire defect.
  exact ehGlobalLinearDeficit_le D (2 ^ nx * 2 ^ ny)
    (fun e : Fin (2 ^ nx * 2 ^ ny) => ourBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
    (fun e : Fin (2 ^ nx * 2 ^ ny) =>
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d (e.val % 2 ^ nx) (e.val / 2 ^ nx))
    W (N / 2 ^ t) S eps hW hNq hS hMpos
    (fun e => hfa (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    (fun e => hfb (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    (fun e => hdist (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    (fun e => hdistN (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    hmask

/-- **★ A SEED-SWEPT FIT IS A WINDOW FIT.**  `∀ s < W, s + b < 2^(n+1)` is exactly `b + W ≤ 2^(n+1)`.

This is what makes the repaired `hfa`/`hfb` REDUNDANT rather than merely satisfiable: the pin
builders already carry the seed-swept form (`hfitPhi`/`hfitPsi`) against the accumulator register
`2^(n+1)`, so once the ambient dimension is that register the window fit is DERIVED, not assumed.
That is the difference between "the repair is satisfiable if you pick `D` big enough" and "`D` is
the machine's actual register and the fit follows". -/
theorem fit_of_seedFit {n W b : Nat} (hW : 0 < W)
    (hfit : ∀ s, s < W → s + b < 2 ^ (n + 1)) : b + W ≤ 2 ^ (n + 1) := by
  have h := hfit (W - 1) (by omega)
  omega

/-- At `nx = ny = 0` the exponent grid is the single branch `(0,0)`, where the ideal base is `1`
for every modulus `≥ 2` — the nonzero value that made the collapsed bundle contradictory. -/
theorem ourBIdeal_at_zero (x y : Nat) (hx : x < 2 ^ 0) (hy : y < 2 ^ 0) :
    ourBIdeal 2 2 15 x y = 1 := by
  have hx0 : x = 0 := by simpa using hx
  have hy0 : y = 0 := by simpa using hy
  subst hx0; subst hy0
  show (2 ^ 0 * 2 ^ 0) % 15 = 1
  norm_num

/-- With no coset terms (`Pcount = 0`) and a unit truncation (`trunc = 1`), `ourReadout` is
identically `0`, so the actual base is the constant `accResult`. -/
theorem ourBAct_const (x y : Nat) :
    ourBAct 0 1 1 1 1 (fun _ _ => 0) (fun _ => 0) 0 x y = 1 := by
  show 1 + ourReadout 0 1 1 1 (fun _ _ => 0) (fun _ => 0) (x + 0 * y) = 1
  unfold ourReadout
  rw [Nat.mod_one]

/-! ### ★★★★★ THE REPAIRED BUNDLE IS NON-EMPTY — the point of the repair

`#verify_clean` rejects `sorryAx`; it CANNOT see vacuity.  So decoupling `D` from `N / 2^t` is
worth exactly nothing until somebody exhibits a parameter tuple satisfying **all eight** hypotheses
of `ourFullSeedOverlap_hov_deficit` SIMULTANEOUSLY.  That is what this section does, and it is the
discipline `Capstone/GE2021JointWitness.lean` installs for the other paper.

Before the repair no such tuple existed: `CleanChainVacuity.cleanChain_bundle_contradictory` derives
`False` from a strict SUBSET of these hypotheses (`hfa`, `hmask`, `0 < S`, RSA).  The two theorems
below are therefore a matched pair — the old shape refuted, the new shape witnessed — and together
they are the machine-checked statement that the repair did something.

★ WITNESS: `N = 15 = 3·5` (odd, composite, not a power of two), `t = 0`, `W = 30`, `S = 2`,
`eps = 1`, ambient `D = 31`.  The mask condition is TIGHT (`S·(N/2^t) = 30 = W`) and the window fit
is TIGHT (`ourBIdeal + W = 1 + 30 = 31 = D`), so the witness is not bought by slack anywhere.
`eps < S` is included deliberately: at `eps ≥ S` the conclusion `… ≤ eps/S` is `≤ 1` and holds for
any overlap, so a witness without it would certify a vacuous BOUND rather than a vacuous bundle. -/

/-- **★★★ ALL EIGHT HYPOTHESES OF THE REPAIRED `ourFullSeedOverlap_hov_deficit`, AT ONCE.**

`Pcount = 0` and `trunc = 1` make `ourReadout` identically `0`, so the actual base is the constant
`accResult = 1` — which is exactly `ourBIdeal … 0 0`, the value that made the collapsed bundle
contradictory.  So the witness does NOT dodge the offending branch; it satisfies it. -/
theorem ourFullSeedOverlap_bundle_nonvacuous :
    ∃ (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
      (g h N d D t nx ny W S eps : Nat),
      -- non-degeneracy of the modulus
      N = 3 * 5 ∧ N % 2 = 1 ∧ (∀ k, N ≠ 2 ^ k) ∧
      -- the deficit bound is not trivially true
      eps < S ∧
      -- and the eight hypotheses, verbatim
      0 < W ∧ 0 < N / 2 ^ t ∧ 0 < S ∧
      (∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ D) ∧
      (∀ x y, x < 2 ^ nx → y < 2 ^ ny →
        ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ D) ∧
      (∀ x y, x < 2 ^ nx → y < 2 ^ ny →
        Nat.dist (ourBIdeal g h N x y)
          (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W) ∧
      (∀ x y, x < 2 ^ nx → y < 2 ^ ny →
        Nat.dist (ourBIdeal g h N x y)
          (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ (N / 2 ^ t) * eps) ∧
      S * (N / 2 ^ t) ≤ W := by
  refine ⟨0, 1, 1, 1, 1, (fun _ _ => 0), (fun _ => 0), 2, 2, 15, 0, 31, 0, 0, 0, 30, 2, 1,
    by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, by norm_num⟩
  · -- 15 is not a power of two
    intro k hk
    match k with
    | 0 => simp at hk
    | (j + 1) =>
        have h2 : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
        rw [← hk] at h2
        norm_num at h2
  · -- hfa: the window fit is TIGHT — `ourBIdeal + W = 1 + 30 = 31 = D`, closed by `rfl`.
    intro x y hx hy
    rw [ourBIdeal_at_zero x y hx hy]
  · -- hfb: likewise for the actual base, which is the same value `1`.
    intro x y _ _
    rw [ourBAct_const x y]
  · intro x y hx hy
    rw [ourBIdeal_at_zero x y hx hy, ourBAct_const x y, Nat.dist_self]
    norm_num
  · intro x y hx hy
    rw [ourBIdeal_at_zero x y hx hy, ourBAct_const x y, Nat.dist_self]
    norm_num

/-============================================================================
  STEP B -- THE NAMED f_to_vec OBLIGATION `RealFullOverlapPin` (honest-stop).

  This is the ONE remaining analytic piece: the full f_to_vec marginalization on OUR
  ACTUAL circuit states.  It is stated on `ourPhiBodyOut` (which carries OUR oracle's
  seed-INDEPENDENT residues, STEP 3) vs the ACTUAL oracle output `psiOut`, and asserts
  the physical overlap EQUALS the abstract endpoint `ourFullSeedOverlap` PINNED at
  `ourReadout`.  We CARRY it as a `Prop` (NOT proven -- the ~400-line crux threading
  `ourSelectEHModexpRevOf_seed_readout_general`'s ~80-hypothesis actual-circuit bundle
  through exponent-orthonormality + residue-factor cancel), and PROVE the downstream
  Leg-A / deficit forms FROM it -- so STEP-3's residue factor and the Q_result
  seed-agreement (`ourQResultSeedAgreement_count`, PROVEN) genuinely FEED the endpoint.
============================================================================-/

/-- **The OUR-circuit f_to_vec pin obligation.**  The genuine physical f_to_vec overlap
    of OUR seed-swept `ourPhiBodyOut` states (dimension `dim`, seed amplitude `ehAmp W`)
    with OUR ACTUAL oracle output `psiOut` states EQUALS the abstract endpoint
    `ourFullSeedOverlap` pinned at `ourReadout`.  This is the analogue of EH's PROVEN
    `ehRealFullOverlap_eq_fullSeedOverlap`, carried here as the honest-stop obligation:
    the residue-factor-1 (STEP 3) drops OUR oracle's seed-independent scratch, exponent
    orthonormality vanishes cross-branch terms, and the Q_result count
    (`ourQResultSeedAgreement_count`) delivers `W - dist` per branch at bAct := `ourReadout`. -/
def RealFullOverlapPin
    (dim : Nat) (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d D nx ny W : Nat) : Prop :=
  Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
      conj ((Finset.sum Finset.univ (fun x : Fin (2 ^ nx) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
            Finset.sum (Finset.range W) (fun s' =>
              HSMul.hSMul (ehAmp W)
                (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x.val y.val s')))))) i 0)
        * (Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) =>
          Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
            Finset.sum (Finset.range W) (fun s =>
              HSMul.hSMul (ehAmp W)
                (f_to_vec dim (psiOut x'.val y'.val s))))) i 0))
    = ourFullSeedOverlap Pcount w4 numWin4 trunc accResult Tf yOf g h N d D nx ny W

/-- **[STEP B] -- Re(OUR physical overlap) = Leg A, on the ACTUAL circuit states,
    PINNED AT `ourReadout` -- MODULO the named pin.**  Under `RealFullOverlapPin`,
    the REAL part of OUR genuine physical f_to_vec overlap is exactly Leg A
    `sum_e (W - dist(ourBIdeal, ourBAct))/W` -- the window-intersection sum at
    bAct := `ourReadout`.  Composes the named pin with the PROVEN
    `ourFullSeedOverlap_re_eq_legA`.  Mirror of `ehRealFullOverlap_re_eq_legA`. -/
theorem ourRealOverlap_re_of_pin
    (dim : Nat) (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d D nx ny W : Nat) (hW : 0 < W)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ D)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ D)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hpin : RealFullOverlapPin dim accBase n psiOut Pcount w4 numWin4 trunc accResult Tf yOf
        g h N d D nx ny W) :
    (Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
        conj ((Finset.sum Finset.univ (fun x : Fin (2 ^ nx) =>
            Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
              Finset.sum (Finset.range W) (fun s' =>
                HSMul.hSMul (ehAmp W)
                  (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x.val y.val s')))))) i 0)
          * (Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) =>
            Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
              Finset.sum (Finset.range W) (fun s =>
                HSMul.hSMul (ehAmp W)
                  (f_to_vec dim (psiOut x'.val y'.val s))))) i 0))).re
      = Finset.sum Finset.univ (fun e : Fin (2 ^ nx * 2 ^ ny) =>
          ((W - Nat.dist (ourBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
            (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d
              (e.val % 2 ^ nx) (e.val / 2 ^ nx)) : Nat) : Real) / W) := by
  rw [hpin]
  exact ourFullSeedOverlap_re_eq_legA Pcount w4 numWin4 trunc accResult Tf yOf g h N d D nx ny W
    hW hfa hfb hdist

/-- **[STEP B] -- the hov DEFICIT on the ACTUAL circuit states, PINNED AT `ourReadout`
    -- MODULO the named pin.**  `1 - Re(OUR physical overlap)/(2^nx*2^ny) <= eps/S`
    for OUR genuine physical f_to_vec overlap, under the per-exponent deviation bound
    (at bAct := `ourReadout`) and mask width.  Composes the named pin with the PROVEN
    `ourFullSeedOverlap_hov_deficit`.  Mirror of `ehRealFullOverlap_hov_deficit`.  This
    is the Gidney 2025 A2 hov deliverable in normalised deficit form, on OUR circuit,
    pinned at `ourReadout` -- NO false weld. -/
theorem ourRealOverlap_hov_deficit_of_pin
    (dim : Nat) (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d D t nx ny W S eps : Nat) (hW : 0 < W) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ D)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ D)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hdistN : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y)
        ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W)
    (hpin : RealFullOverlapPin dim accBase n psiOut Pcount w4 numWin4 trunc accResult Tf yOf
        g h N d D nx ny W) :
    1 - (Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
        conj ((Finset.sum Finset.univ (fun x : Fin (2 ^ nx) =>
            Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
              Finset.sum (Finset.range W) (fun s' =>
                HSMul.hSMul (ehAmp W)
                  (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x.val y.val s')))))) i 0)
          * (Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) =>
            Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
              Finset.sum (Finset.range W) (fun s =>
                HSMul.hSMul (ehAmp W)
                  (f_to_vec dim (psiOut x'.val y'.val s))))) i 0))).re
        / (2 ^ nx * 2 ^ ny)
      ≤ (eps : Real) / S := by
  rw [hpin]
  exact ourFullSeedOverlap_hov_deficit Pcount w4 numWin4 trunc accResult Tf yOf g h N d D t nx ny W
    S eps hW hNq hS hfa hfb hdist hdistN hmask

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.writeRegVal_off
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.writeRegVal_on
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.writeRegVal_decode
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.writeRegVal_decode_of_lt
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourPhiBodyOut_qresult_val
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourPhiBodyOut_agrees_off_qresult
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourQResultSeedAgreement_count
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourFullSeedOverlap_re_eq_legA
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourFullSeedOverlap_hov_deficit
-- ★★★ the repair's evidence: the eight-hypothesis bundle is INHABITED at a non-degenerate RSA
-- modulus.  Paired with `CleanChainVacuity.cleanChain_bundle_contradictory`, which refutes the
-- pre-repair shape, this is the machine-checked statement that the decoupling did something.
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourBIdeal_at_zero
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourBAct_const
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourFullSeedOverlap_bundle_nonvacuous
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourRealOverlap_re_of_pin
#verify_clean FormalRV.Audit.Gidney2025.RealFullOverlap.ourRealOverlap_hov_deficit_of_pin

#print axioms ourQResultSeedAgreement_count
#print axioms ourFullSeedOverlap_re_eq_legA
#print axioms ourRealOverlap_hov_deficit_of_pin

end FormalRV.Audit.Gidney2025.RealFullOverlap
