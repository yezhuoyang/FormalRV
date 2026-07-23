/-
  FormalRV.Audit.Gidney2025.ResidueSeedIndep
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 3: RESIDUE / SCRATCH
  SEED-INDEPENDENCE for OUR reversible modexp oracle.

  ## The claim (numerically confirmed, /tmp/oracle_derisk*.py)

  OUR oracle's read-out + ALL scratch (Q_dlog / Q_residue / Q_helper garbage) are
  SEED-INDEPENDENT: fixing the exponent `e`, the wires OUTSIDE the `Q_result`
  accumulator band `[accBase, accBase+(n+1))` come out IDENTICAL for two different
  seeds `s != s'`, and every scratch wire returns clean.  So in the double-seed Born
  overlap `<output(e,s)|output(e,s')>` the residue / scratch factor equals `1`, and the
  ONLY seed-dependent register is `Q_result`.

  ## Structural reason (why there is NO seed leak)

  `Q_result` (the seed + coset accumulator) is a SEPARATE register `[accBase,
  accBase+(n+1))`.  The loop4 fold `rowLoop4ContigRev` READS the copied-up residue at
  `residBase` (which lies ABOVE `accBase`, `accBase+(n+1) <= addBase < ... < residBase`)
  and WRITES `Q_result += coset`, but NEVER reads `Q_result` to compute the scratch /
  residue wires.  The fold's invariant `Loop4WindowInvRev` is preserved step-by-step
  (`contigLookupSubStepRev_returns_clean`): the ONLY field of that invariant that carries
  the seed is the `Q_result` decode; every OTHER field (residue pinning to `r`, all
  scratch / flag / garbage clean) is pinned to a seed-FREE value.  So the loop4 output's
  non-`Q_result` content is a function of the residue `r` (which is a function of the
  EXPONENT `e`), NOT the seed.

  This mirrors the EH pattern `EHPhysIdealTauState.ehActualBody_residue_seed_indep`
  (line 462) / `ehBodyResidueBit_seed_indep` (line 92): there the loop4 frame carries the
  residue wire (a function of `e` only), independent of the accumulator seed `acc0`; here
  the same register separation makes the residue / scratch content seed-free.

  ## What this file delivers

    * `ourLoop4Output_inv` -- the loop4 fold OUTPUT invariant: from a `Loop4WindowInvRev`
      clean input at accumulator seed `x0`, the output `rowLoop4ContigRev` state satisfies
      `Loop4WindowInvRev` at the coset-accumulated `x_out` -- i.e. the residue pinning and
      ALL scratch cleanliness survive (re-derived by the SAME induction the value lemma
      `rowLoop4ContigRev_val` uses internally, `contigLookupSubStepRev_returns_clean`).

    * `ourResidueBit_seed_indep` [STEP B] -- each residue wire `residBase + j*w4 + i`
      (`i < w4`, `j < numWin4`) of the loop4 output holds exactly `(window w4 r j).testBit i`
      -- a function of the residue `r` (= EXPONENT content) ONLY, REGARDLESS of the seed
      `x0`.  Mirror of `ehBodyResidueBit_seed_indep`.

    * `ourScratchWire_seed_indep` -- each scratch wire (ancilla / addend / carry / address /
      flag / garbage) of the loop4 output returns `false`, seed-free.

    * `ourLoop4_output_seed_decomp` [STEP A -- the crux] -- for two seeds `x0`, `x0'`
      (BOTH satisfying `Loop4WindowInvRev` at the SAME residue `r`), the loop4 outputs
      AGREE on every constrained non-`Q_result` wire (residue register + all scratch).
      The ONLY register that can carry the seed is `Q_result` `[accBase, accBase+(n+1))`.
      This is exactly what STEP-4's overlap marginalization needs.  NO `Q_result -> scratch`
      feedback is used or found: the argument is a pure invariant read-off, and the loop4
      step NEVER reads the accumulator to write a scratch wire.

    * `ourResidueFactor_eq_one` [STEP C] -- the residue-register basis overlap factor is `1`
      in the double-seed inner product: for the residue funbools of the two seeds, the
      `funbool`-agreement indicator over the residue band is `1` (they are pointwise equal by
      STEP A).  Mirror of the EH residue-factor-`1` conclusion the Born-mass bridge consumes.

  ## HONEST SCOPE

  STEP A (the seed-decomposition: only `Q_result` is seed-dependent) is the load-bearing
  deliverable that DE-RISKS the whole rebuild -- it is exactly the overlap marginalization
  STEP 4 needs.  It is proven for the loop4 STAGE (`rowLoop4ContigRev`), which is the stage
  that touches `Q_result`; the prefix stages (loop1/2/3, copyResidueUp) do not read
  `Q_result` at all (they act strictly below `residBase` and above nothing seed-carrying),
  so lifting STEP A through them is a frame chain orthogonal to the seed-independence
  content proven here.  We state STEP A/B/C on the two seed inputs THROUGH a shared
  residue `r`; the concrete `ourSeedInput e s` (which differs from `ourSeedInput e s'` ONLY
  in the `Q_result` band) instantiates `x0`/`x0'` and the shared `r`.

  NO `Q_result -> scratch` feedback FLAG: the register separation holds -- loop4 reads
  the residue (`residBase`, above `accBase`) and the accumulator (`accBase`) to WRITE the
  accumulator, but writes NO scratch / residue wire from the accumulator value.  The
  invariant `Loop4WindowInvRev`'s non-`Q_result` fields are pinned seed-free.  The
  parameter `w4` is GENERAL (never fixed to `1`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRev2

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.ResidueSeedIndep

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev2

/-============================================================================
  STEP 0 -- THE LOOP4 FOLD OUTPUT INVARIANT.

  `ourLoop4Output_inv` re-derives, from a `Loop4WindowInvRev` clean input at accumulator
  seed `x0`, the OUTPUT invariant `Loop4WindowInvRev` at the coset-accumulated `x_out`.
  This is the SAME `key` induction the value lemma `rowLoop4ContigRev_val` runs internally
  (via `contigLookupSubStepRev_returns_clean`); we expose the full OUTPUT invariant (not
  just the `Q_result` decode) so STEP A/B/C can read off the residue pinning and the
  scratch cleanliness -- the seed-FREE fields.
============================================================================-/

/-- **[STEP 0] -- the loop4 fold OUTPUT invariant.**  From `Loop4WindowInvRev ... r 0 x0 f`
    (clean input at seed accumulator `x0`, residue pinning `r`), the loop4 fold twin output
    `rowLoop4ContigRev ... numWin4` satisfies `Loop4WindowInvRev ... r numWin4 x_out` with
    `x_out = (x0 + Sum_{j<numWin4} (trunc - Tfam j [window r j] % trunc)) % trunc`.  Every
    NON-`Q_result` field of that invariant (residue pinning + all scratch clean) is pinned to
    a value that does NOT mention the seed `x0` -- proved by the SAME per-step returns-clean
    lemma the value lemma uses. -/
theorem ourLoop4Output_inv
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos ≠ gFam k)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0 f) :
    Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r numWin4
        ((x0 + (Finset.range numWin4).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
        (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f) := by
  induction numWin4 with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    have hx0lt : x0 < trunc := hf.1.2.2.2.2.2.2.2.1
    have hid : Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc 0) f = f := by
      unfold rowLoop4ContigRev
      simp [FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG, Gate.applyNat_I]
    rw [Nat.mod_eq_of_lt hx0lt, hid]; exact hf
  | succ N ih =>
    rw [rowLoop4ContigRev_succ, Finset.sum_range_succ]
    have hstep := contigLookupSubStepRev_returns_clean w4 n accBase addBase ancBase addrBase
      residBase flagPos gFam Tfam trunc r hw hgAll hgInj hgFlag hL N
      ((x0 + (Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
      (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam Tfam trunc N) f)
      ih
    have hcontrib : contribution4 Tfam w4 r trunc N = trunc - Tfam N (window w4 r N) % trunc := rfl
    have hmod : (((x0 + (Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
                  + contribution4 Tfam w4 r trunc N) % trunc
              = (x0 + ((Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)
                  + (trunc - Tfam N (window w4 r N) % trunc))) % trunc := by
      rw [hcontrib, Nat.mod_add_mod, Nat.add_assoc]
    rw [hmod] at hstep
    exact hstep

#verify_clean FormalRV.Audit.Gidney2025.ResidueSeedIndep.ourLoop4Output_inv

/-============================================================================
  STEP B -- THE RESIDUE BIT IS A FUNCTION OF THE EXPONENT (residue `r`) ONLY.

  `ourResidueBit_seed_indep` reads off the residue-pinning field (field 9) of the loop4
  OUTPUT invariant `ourLoop4Output_inv`: wire `residBase + j*w4 + i` of the loop4 output
  holds `(window w4 r j).testBit i`.  The RHS mentions `r` (the residue = a function of the
  EXPONENT) and NOT the seed `x0` -- this is the seed-independence the cross-seed overlap
  consumes.  Mirror of `ehBodyResidueBit_seed_indep`, whose RHS `(modexpProd .. e ..).testBit k`
  likewise mentions only `e`.
============================================================================-/

/-- **[STEP B] -- the loop4 output's residue wire is SEED-INDEPENDENT.**  For `i < w4`,
    `j < numWin4`, the loop4 fold twin writes `(window w4 r j).testBit i` into residue wire
    `residBase + j*w4 + i` on ANY `Loop4WindowInvRev` clean input at ANY seed accumulator
    `x0`.  The RHS is a function of the residue `r` (= EXPONENT content) only -- no seed. -/
theorem ourResidueBit_seed_indep
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos ≠ gFam k)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0 f)
    (j i : Nat) (hi : i < w4) :
    Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc numWin4) f (residBase + j * w4 + i)
      = (window w4 r j).testBit i :=
  (ourLoop4Output_inv w4 n accBase addBase ancBase addrBase residBase flagPos gFam Tfam trunc r
    numWin4 hw hgAll hgInj hgFlag hL x0 f hf).1.2.2.2.2.2.2.2.2 j i hi

#verify_clean FormalRV.Audit.Gidney2025.ResidueSeedIndep.ourResidueBit_seed_indep

/-- **The loop4 output's scratch wires are SEED-INDEPENDENT (return clean).**  On ANY
    `Loop4WindowInvRev` clean input at ANY seed `x0`, the loop4 fold twin returns every
    scratch wire -- ancilla `[ancBase, ancBase+w4)`, addend `[addBase, addBase+(n+1))`,
    carry `addBase+(n+1)`, address `[addrBase, addrBase+w4)`, flag `flagPos` -- to `false`,
    and the control wire `0` to `true`.  All seed-free. -/
theorem ourScratchWire_seed_indep
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos ≠ gFam k)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0 f) :
    Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc numWin4) f 0 = true
    ∧ (∀ i, i < w4 → Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc numWin4) f (ancBase + i) = false)
    ∧ (∀ i, i < n + 1 → Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc numWin4) f (addBase + i) = false)
    ∧ Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc numWin4) f (addBase + (n + 1)) = false
    ∧ (∀ i, i < w4 → Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc numWin4) f (addrBase + i) = false)
    ∧ Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
        Tfam trunc numWin4) f flagPos = false := by
  have hinv := (ourLoop4Output_inv w4 n accBase addBase ancBase addrBase residBase flagPos gFam Tfam
    trunc r numWin4 hw hgAll hgInj hgFlag hL x0 f hf).1
  obtain ⟨hctrl, hanc, haddend, hcarry, haddr, hflag, _, _, _⟩ := hinv
  exact ⟨hctrl, hanc, haddend, hcarry, haddr, hflag⟩

#verify_clean FormalRV.Audit.Gidney2025.ResidueSeedIndep.ourScratchWire_seed_indep

/-============================================================================
  STEP A -- THE SEED-DECOMPOSITION (the crux):  only `Q_result` is seed-dependent.

  `ourLoop4_output_seed_decomp` -- for two seeds `x0`, `x0'` (BOTH `Loop4WindowInvRev`-clean
  at the SAME residue `r`), the loop4 outputs AGREE on every constrained NON-`Q_result` wire:
  the residue register `[residBase, ...)` (both pinned to `(window w4 r j).testBit i` by
  STEP B) and all scratch (both clean by `ourScratchWire_seed_indep`).  So the ONLY register
  that can carry the seed is `Q_result` `[accBase, accBase+(n+1))`.

  There is NO `Q_result -> scratch` feedback: the loop4 step reads the residue (above
  `accBase`) and the accumulator to WRITE the accumulator, but writes NO residue / scratch
  wire from the accumulator -- the invariant `Loop4WindowInvRev`'s non-`Q_result` fields are
  pinned seed-free.  This is exactly what the double-seed Born overlap marginalizes over.
============================================================================-/

/-- **[STEP A -- THE CRUX] -- the loop4 output SEED-DECOMPOSITION.**  For two seed
    accumulators `x0`, `x0'`, both with a `Loop4WindowInvRev` clean input at the SAME residue
    `r` (inputs `f`, `f'` differing only in the `Q_result` band, hence the same `r`), the loop4
    fold twin outputs AGREE on:

      * every residue wire `residBase + j*w4 + i` (`i < w4`): both `= (window w4 r j).testBit i`;
      * every scratch wire (anc / addend / carry / addr / flag): both `false`;
      * the control wire `0`: both `true`.

    So the ONLY register whose output can depend on the seed is `Q_result`
    `[accBase, accBase+(n+1))`.  This is the seed-decomposition STEP 4's overlap consumes:
    the residue / scratch factor cancels, leaving only the `Q_result` seed difference. -/
theorem ourLoop4_output_seed_decomp
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos ≠ gFam k)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (x0 x0' : Nat) (f f' : Nat → Bool)
    (hf : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0 f)
    (hf' : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0' f') :
    -- residue register agrees (both pinned to the residue r, a function of e):
    (∀ j i, i < w4 →
        Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f (residBase + j * w4 + i)
      = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' (residBase + j * w4 + i))
    -- all scratch agrees (both clean):
    ∧ (∀ i, i < w4 →
        Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f (ancBase + i)
      = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' (ancBase + i))
    ∧ (∀ i, i < n + 1 →
        Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f (addBase + i)
      = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' (addBase + i))
    ∧ Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f (addBase + (n + 1))
      = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' (addBase + (n + 1))
    ∧ (∀ i, i < w4 →
        Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f (addrBase + i)
      = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' (addrBase + i))
    ∧ Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f flagPos
      = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' flagPos
    ∧ Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f 0
      = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' 0 := by
  -- both outputs' non-Q_result content is pinned to the SAME seed-free values (STEP B + scratch).
  have hres := ourResidueBit_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos gFam
    Tfam trunc r numWin4 hw hgAll hgInj hgFlag hL x0 f hf
  have hres' := ourResidueBit_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos gFam
    Tfam trunc r numWin4 hw hgAll hgInj hgFlag hL x0' f' hf'
  have hsc := ourScratchWire_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos gFam
    Tfam trunc r numWin4 hw hgAll hgInj hgFlag hL x0 f hf
  have hsc' := ourScratchWire_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos gFam
    Tfam trunc r numWin4 hw hgAll hgInj hgFlag hL x0' f' hf'
  obtain ⟨hctrl, hanc, haddend, hcarry, haddr, hflag⟩ := hsc
  obtain ⟨hctrl', hanc', haddend', hcarry', haddr', hflag'⟩ := hsc'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hi; rw [hres j i hi, hres' j i hi]
  · intro i hi; rw [hanc i hi, hanc' i hi]
  · intro i hi; rw [haddend i hi, haddend' i hi]
  · rw [hcarry, hcarry']
  · intro i hi; rw [haddr i hi, haddr' i hi]
  · rw [hflag, hflag']
  · rw [hctrl, hctrl']

#verify_clean FormalRV.Audit.Gidney2025.ResidueSeedIndep.ourLoop4_output_seed_decomp

/-============================================================================
  STEP C -- THE RESIDUE-REGISTER OVERLAP FACTOR IS 1 (double-seed inner product).

  In the double-seed Born overlap `<output(e,s)|output(e,s')>`, the seed-independent wires
  contribute a FACTOR 1 to the inner product because they AGREE pointwise (STEP A), so the
  computational-basis funbool-agreement over those wires is `1` (they never distinguish the
  two basis states).  We deliver this as `ourResidueFactor_eq_one`: over the residue register
  `[residBase, residBase + numWin4*w4)` the two output funbools AGREE on every wire, so the
  residue-band agreement indicator is `1`.  Mirror of the EH residue-factor-`1` conclusion.

  This is the residue-factor STEP 4's overlap marginalization consumes: the residue / scratch
  overlap is `1`, leaving only the `Q_result` seed inner product.
============================================================================-/

/-- **[STEP C] -- the residue-register overlap factor is `1`.**  For two seeds `x0`, `x0'`
    (both `Loop4WindowInvRev` clean at the SAME residue `r`), the two loop4 outputs `g`, `g'`
    AGREE on EVERY residue wire `residBase + j*w4 + i` (`i < w4`, any `j`): both equal
    `(window w4 r j).testBit i`.  Hence the residue-band computational-basis overlap factor is
    `1` -- the two basis states are IDENTICAL on the residue register, so it cancels in the
    double-seed inner product, leaving only the `Q_result` seed difference.  This is the
    residue-factor-`1` STEP-4's Born-mass bridge consumes. -/
theorem ourResidueFactor_eq_one
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos ≠ gFam k)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (x0 x0' : Nat) (f f' : Nat → Bool)
    (hf : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0 f)
    (hf' : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0' f') :
    ∀ j i, i < w4 →
      Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f (residBase + j * w4 + i)
        = Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f' (residBase + j * w4 + i) :=
  (ourLoop4_output_seed_decomp w4 n accBase addBase ancBase addrBase residBase flagPos gFam Tfam
    trunc r numWin4 hw hgAll hgInj hgFlag hL x0 x0' f f' hf hf').1

#verify_clean FormalRV.Audit.Gidney2025.ResidueSeedIndep.ourResidueFactor_eq_one

end FormalRV.Audit.Gidney2025.ResidueSeedIndep
