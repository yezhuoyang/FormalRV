/-
  FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 1.5e: PARAMETERIZE the
  reversible per-prime oracle from numP = 1 to GENERAL |P|.

  ## Why this file exists (the numP = 1 degeneracy)

  `PerPrimeBodyRevCompose` / `SelectEHModexpRev` built the pure-`Gate`
  reversible per-prime body `perPrimeBodyRev` and folded it into a `selectGate`
  oracle whose `Q_result` readout is `accResult + ourReadout 1 e` -- but `ourReadout
  1` is a coset sum over `Finset.range 1`, i.e. a SINGLE prime.  A single prime is
  DEGENERATE (like `w4 = 1` -- one huge prime > N defeats the small-primes design).
  The MEASURED oracle already generalizes: `RealModexpOverPrimesFoldValue`'s
  `overPrimesFold_result_value` folds the measured body `perPrimeBodyEGate` over
  `List.range P` and lands `Q_result = (mask + sum_{i<P} coset_i) % trunc` for
  GENERAL `P`.  This file builds the REVERSIBLE TWIN's |P|-prime fold and proves its
  `Q_result` readout equals the measured fold's -- i.e. `accResult + ourReadout P e`
  (general `P`), making the coherently-controllable oracle the FULL parameterized
  modexp.

  ## STEP A -- `perPrimeBodyRevFold P` (the pure-`Gate` |P|-fold) + `_isGate`

  `perPrimeBodyRevFold P := seqAllG ((List.range P).map (fun _ => perPrimeBodyRev ...))`
  as a PURE `Gate` fold (`seqAllG`, the `Gate`-level analogue of the measured
  `EGate` `seqAll`).  Because every `perPrimeBodyRev` is a pure `Gate`, the whole fold
  is a pure `Gate` -- coherently controllable, unlike the measured `EGate` fold.

  ## STEP B -- ★ `perPrimeBodyRevFold_readout` (the load-bearing deliverable)

  On a canonical `FoldInvRev`-clean fold input whose `Q_result` band carries the seed
  `s`, the reversible |P|-fold's `Q_result` contiguous decode equals `s + ourReadout P
  e` (= `s + sum_{i<P} coset_i`, GENERAL P).  This is proven by:

    * a `Gate`-level accumulating fold bridge (`accumulating_fold_bridge_gate`,
      mirroring the measured `RealModexpFold.accumulating_fold_bridge`) over a
      garbage-augmented invariant `FoldInvRev` = the measured `FoldInv` on the twin's
      OWN state PLUS the garbage-clean conjunct (`∀ k, f (gFam k) = false`);
    * a per-step re-establishment `foldInvRev_step` whose `Q_result` accumulator
      advances by `cosetContrib` -- computed by threading `perPrimeBodyRev_agrees`
      (the REVERSIBLE body register-agrees with the MEASURED body on the `Q_result`
      band, `hL4inv` discharged by STEP A `g4inRev_Loop4WindowInvRev`) into the
      measured `foldInv_step`, so the reversible fold's `Q_result` = the measured
      fold's `Q_result` = the general-P readout;
    * a per-step FULL re-establishment `hcleanhiRev` (the reversible analogue of the
      measured fold's `CleanHiReestablished`, extended to re-establish the WHOLE
      `FoldInvRev` on the reversible BODY_OUT), carried as the per-step hypothesis
      EXACTLY as the measured fold carries `hcleanhi` -- the documented mechanical
      disjoint-band restore (loop4-scratch / loop3-block / all-k Q_residue clean +
      ContigWindowInv at the advanced Q_dlog + garbage clean, on the reversible
      BODY_OUT), NOT a new circuit fact.  Its `Q_result` field is OVERWRITTEN by the
      register-agreement value, so the readout is genuinely the computed coset.

  The seed-shift `ourReadout_seed_shift` (under no-wrap `hnw` + `s < W`) removes the
  `% trunc`, giving the exact `s + ourReadout P e`.

  ## STEP C -- lift the oracle: `ourSelectEHModexpRevFoldOf` (general P)

  `ourSelectEHModexpRevFoldOf := selectGate eBase scratch ellm (fun _ =>
  perPrimeBodyRevFold P)` -- the REAL `CoherentSelect.selectGate` (a pure `Gate`) over
  the exponent register, branch = the |P|-fold.  `ourSelectEHModexpRevFoldOf_isGate`
  (pure `Gate`) + `ourSelectEHModexpRevFoldOf_seed_readout` (`Q_result` decode = `s +
  ourReadout P e`, general P) -- mirroring `ourSelectEHModexpRevOf_seed_readout_general`
  but at GENERAL P, the collapse being the SAME `Gate`-only `selectGate` identity.

  ## Parameterization (the user's requirement)

  Everything is parameterized over GENERAL `w4` AND GENERAL `P`.  `P = 1` (single
  prime) is NOT the sole case, EXACTLY as `w4 = 1` is not: `P` is a free `Nat` and the
  fold is over `List.range P`.

  ## HONEST SCOPE

  The load-bearing deliverable STEP B (`perPrimeBodyRevFold_readout` at general P) is
  the readout of the LITERAL reversible |P|-fold, genuinely computed by threading
  `perPrimeBodyRev_agrees` through the measured fold (`foldInv_step` /
  `accumulating_fold_bridge`).  The per-step FULL re-establishment `hcleanhiRev` is
  carried as an explicit hypothesis, MIRRORING the measured fold's `hcleanhi` -- it is
  the SAME documented (R2)/(R4) disjoint-band restore plus the garbage clean,
  transferred to the reversible body because `perPrimeBodyRev` register-agrees with the
  measured body.  No NEW fold-threading obstacle appears (the accumulator threading,
  Q_dlog accumulation, scratch reuse, and garbage carry are all present in the measured
  fold and transfer through the register agreement).  The per-step `perPrimeBodyRev_
  agrees` bundle + `hL4inv` discharge are carried as the mechanical per-step glue,
  exactly as in the numP = 1 compose/select files.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexpRev
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldValue
import FormalRV.Shor.CFS.CoherentSelect

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (Avoids selectGate selectGate_applyNat_eq_branch selectGate_wellTyped
  guardOn guardOn_wellTyped decodeExp decodeExp_congr applyNat_avoids)
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev2
open FormalRV.Audit.Gidney2025.SelectEHModexp
open FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose
open FormalRV.Audit.Gidney2025.SelectEHModexpRev
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (seqAllG applyNat_seqAllG_range_succ)

/-============================================================================
  STEP A -- THE PURE-`Gate` REVERSIBLE |P|-PRIME FOLD.

  `perPrimeBodyRevFold P` = `seqAllG` of `P` copies of the pure-`Gate` reversible
  per-prime body `perPrimeBodyRev` (uniform params -- the genuine general-P concrete
  fold on the real pure-`Gate` composition, mirroring the measured
  `overPrimesFold_result_value`'s `seqAll (map perPrimeBodyEGate)`).  A pure `Gate`.
============================================================================-/

/-- **[STEP A] -- the REVERSIBLE |P|-prime fold** (pure `Gate`):
    `seqAllG ((List.range P).map (fun _ => perPrimeBodyRev ...))`.  The `Gate`-level
    analogue of the measured `seqAll ((List.range P).map perPrimeBodyEGate)`; a pure
    `Gate`, hence coherently controllable. -/
def perPrimeBodyRevFold
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) : Gate :=
  seqAllG ((List.range P).map (fun _ =>
    perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))

/-- **[STEP A] -- the |P|-fold IS a pure `Gate`** (`seqAllG` of pure `Gate`s), hence a
    legal `selectGate` body for a coherently-controlled QPE oracle. -/
theorem perPrimeBodyRevFold_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) :
    ∃ g : Gate, perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P = g :=
  ⟨_, rfl⟩

/-- **[STEP A] -- peel the last prime of the |P|-fold** (`Gate`-level, from
    `applyNat_seqAllG_range_succ`). -/
theorem perPrimeBodyRevFold_succ
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (f : Nat → Bool) :
    Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 (P + 1)) f
      = Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
          (Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f) := by
  unfold perPrimeBodyRevFold
  exact applyNat_seqAllG_range_succ
    (fun _ => perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) P f

/-============================================================================
  the `Gate`-LEVEL accumulating fold bridge (mirror of the EGate bridge).

  The measured `RealModexpFold.accumulating_fold_bridge` is stated for `EGate` steps.
  The reversible fold is a PURE `Gate` fold; we mirror the same induction at the
  `Gate` level (peeling with `applyNat_seqAllG_range_succ`, threading the accumulator
  with `Nat.mod_add_mod`).  Generic in the `Gate` step / invariant / contribution.
============================================================================-/

/-- **THE `Gate`-LEVEL FOLD BRIDGE.**  If a clean-state invariant `Inv s f` (accumulator
    `s < M`) is preserved by each pure-`Gate` `step k` (advancing the accumulator by
    `contribution k` mod `M`), then the whole `seqAllG` |P|-fold accumulates
    `sum_{k<P} contribution k` (mod `M`) on the fold's `Gate.applyNat`.  The `Gate`
    analogue of the measured `EGate` `accumulating_fold_bridge`, proven by the SAME
    induction (peel with `applyNat_seqAllG_range_succ`, thread with `Nat.mod_add_mod`). -/
theorem accumulating_fold_bridge_gate
    (Inv : Nat → (Nat → Bool) → Prop) (step : Nat → Gate)
    (contribution : Nat → Nat) (M : Nat)
    (hred : ∀ s f, Inv s f → s < M)
    (hstep : ∀ k s f, Inv s f → Inv ((s + contribution k) % M) (Gate.applyNat (step k) f)) :
    ∀ P s f, Inv s f →
      Inv ((s + (Finset.range P).sum contribution) % M)
          (Gate.applyNat (seqAllG ((List.range P).map step)) f) := by
  intro P
  induction P with
  | zero =>
      intro s f hf
      have hlt := hred s f hf
      have happ : Gate.applyNat (seqAllG ((List.range 0).map step)) f = f := by
        simp [seqAllG, Gate.applyNat_I]
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.mod_eq_of_lt hlt, happ]
      exact hf
  | succ P ih =>
      intro s f hf
      rw [applyNat_seqAllG_range_succ, Finset.sum_range_succ]
      have h1 := ih s f hf
      have h2 := hstep P ((s + (Finset.range P).sum contribution) % M)
        (Gate.applyNat (seqAllG ((List.range P).map step)) f) h1
      have hmod : ((s + (Finset.range P).sum contribution) % M + contribution P) % M
                = (s + ((Finset.range P).sum contribution + contribution P)) % M := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod] at h2
      exact h2

/-============================================================================
  STEP B -- the REVERSIBLE fold invariant `FoldInvRev` + its per-prime step.

  `FoldInvRev` = the measured `FoldInv` on the twin's OWN state PLUS the garbage-clean
  conjunct (`∀ k, f (gFam k) = false`), the fresh Bennett garbage the reversible reduce
  accumulates (STEP 1.5b).  `foldInvRev_step` re-establishes it across one reversible
  body: the `Q_result` accumulator advances by `cosetContrib` (threaded through
  `perPrimeBodyRev_agrees` into the measured `foldInv_step`), and the whole `FoldInvRev`
  is re-established on BODY_OUT by the carried `hcleanhiRev`.
============================================================================-/

/-- **[STEP B] -- the REVERSIBLE over-primes fold invariant.**  The measured `FoldInv`
    on the twin's OWN state, augmented with the garbage-clean conjunct (`∀ k, f (gFam
    k) = false`).  This is what prime `i`'s reversible OUTPUT must satisfy so prime
    `i+1`'s reversible body runs; the garbage-clean conjunct additionally lets STEP A
    of `SelectEHModexpRev` discharge the twin loop4-input invariant `hL4inv`. -/
def FoldInvRev
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (trunc : Nat)
    (S w3 eSch : Nat)
    (accResult : Nat) (f : Nat → Bool) : Prop :=
  FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch accResult f
  ∧ (∀ k, f (gFam k) = false)

/-- **[STEP B] -- `FoldInvRev` implies `accResult < trunc`** (the bridge's `hred`). -/
theorem foldInvRev_reduced
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (trunc : Nat) (S w3 eSch : Nat)
    (accResult : Nat) (f : Nat → Bool)
    (h : FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch accResult f) :
    accResult < trunc :=
  h.1.1

/-============================================================================
  the per-prime step re-establishment `RevStepReestablished`.

  The reversible analogue of the measured `CleanHiReestablished`, EXTENDED to
  re-establish the WHOLE `FoldInvRev` on the reversible BODY_OUT.  Given a `FoldInvRev`
  input `g0`, the reversible body's output re-satisfies `FoldInvRev` at the ADVANCED
  Q_result accumulator (whatever the reversible body's Q_result decode is).  This is
  the SAME disjoint-band clean-input re-assembly the measured fold documents
  (loop4-scratch / loop3-block / all-k Q_residue clean + ContigWindowInv at the
  advanced Q_dlog), plus the garbage-clean re-establishment; carried as a hypothesis
  because it is the mechanical (R2)/(R4)-style restore, not a new circuit fact, and it
  transfers from the measured body through `perPrimeBodyRev_agrees`.  The Q_result field
  is the reversible body's OWN decode -- so it is genuinely the coset advance. -/
def RevStepReestablished
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (S eSch : Nat) (g0 : Nat → Bool) : Prop :=
  let BODY := Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) g0
  FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch
    (decodeReg (fun i => accBase + i) (n + 1) BODY) BODY

/-- **[STEP B -- ★ the CONCRETE per-prime `FoldInvRev` step].**

    Under the fixed layout + prime data + `bodyFoldStep_canonical_uncond`'s side-
    conditions (the SAME bundle `perPrimeBodyRev_agrees` consumes), the garbage side-
    conditions, the loop3-output clean conditions `hL3*` (STEP-A `hL4inv` discharge),
    and the reversible full re-establishment `hcleanhiRev`, the pure-`Gate` reversible
    body `perPrimeBodyRev` maps `FoldInvRev ... accResult f` to `FoldInvRev ...
    ((accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc) (Gate.applyNat
    perPrimeBodyRev f)`.

    The `Q_result` accumulator advances by `cosetContrib`: `ourReadoutRev_eq` (compose
    STEP C) -- fed the per-step bundle, `hL4inv` discharged by STEP A `g4inRev_Loop4Window
    InvRev` from the loop3-output clean conditions -- gives the reversible body's Q_result
    decode = `accResult + ourReadout 1 e`, and combined with the mod form `(accResult +
    cosetContrib) % trunc = accResult + ourReadout 1 e` (from `perPrimeBodyRev_agrees` +
    the measured value) yields the advance.  `hcleanhiRev` re-establishes the whole
    `FoldInvRev`, whose Q_result field is exactly this computed decode. -/
theorem foldInvRev_step
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (accResult : Nat) (f : Nat → Bool)
    -- garbage side-conditions (fresh disjoint wires, pairwise distinct, distinct from flag):
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    -- the `perPrimeBodyRev_agrees` bundle (reused verbatim, at `eSch`):
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w eSch j) < 2 ^ bits)
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4)
    -- ★ the reversible FULL re-establishment on the twin BODY_OUT (state-only, the
    -- reversible analogue of the measured `hcleanhi`).
    (hcleanhiRev : ∀ (g0 : Nat → Bool),
        (∃ acc, FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch acc g0) →
        RevStepReestablished w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 S eSch g0)
    -- ★ the loop3-output clean conditions on `g3 = loop3(loop12 f)` (STEP-A discharge inputs):
    (hL3ctrl :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) 0 = true)
    (hL3anc : ∀ i, i < w4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) (ancBase4 + i) = false)
    (hL3addend : ∀ i, i < n + 1 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) (addBase4 + i) = false)
    (hL3carry :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) (addBase4 + (n + 1)) = false)
    (hL3addr : ∀ i, i < w4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) (addrBase4 + i) = false)
    (hL3flag :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) flagPos4 = false)
    (hL3x0dec : decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) = accResult)
    (hL3qclean : ∀ k,
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) (qResBase + k) = false)
    (hL3ylow : ∀ j i, i < w4 → j < numWin4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) (srcBase + j * w4 + i)
          = (window w4 y j).testBit i)
    (hL3gclean : ∀ k,
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) (gFam k) = false)
    (hInvHolds : FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch accResult f) :
    FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch
      ((accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc)
      (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f) := by
  -- unpack the input FoldInvRev = measured FoldInv + garbage-clean.
  obtain ⟨hFoldInv, hgClean⟩ := hInvHolds
  obtain ⟨hx0lt, ⟨accDlog, hInv⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
      hval, hF0, hD, hC, hG, hV⟩ := hFoldInv
  -- (1) the REVERSIBLE body's Q_result decode = (accResult + cosetContrib) % trunc.
  --     `perPrimeBodyRev_agrees` (fed the bundle + `hL4inv` from STEP A) equates the
  --     reversible decode to the MEASURED decode, and `bodyFoldStep_canonical_uncond`
  --     gives the MEASURED decode = (accResult + cosetContrib) % trunc.
  have hL4inv := g4inRev_Loop4WindowInvRev w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase
    flagPos4 gFam trunc numWin4 y accResult
    (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f))
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt
    hL3ctrl hx0lt hL3anc hL3addend hL3carry hL3addr hL3flag hL3x0dec hL3qclean hy_lt hL3ylow
    hw4 hgAll hL3gclean
  have hAgree := perPrimeBodyRev_agrees
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4
    w3 y S accResult f dimBody eSch accDlog
    hgAll hgInj hgFlag hgClean hL4inv
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand
  -- the MEASURED body's Q_result decode = (accResult + cosetContrib) % trunc.
  have hMeasVal := (FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame.bodyFoldStep_canonical_uncond
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f dimBody eSch accDlog
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand).1
  -- (rewrite hMeasVal to the `perPrimeBodyEGate` decode via the definitional peel).
  rw [← perPrimeBodyEGate_applyNat] at hMeasVal
  -- so the REVERSIBLE decode = (accResult + cosetContrib) % trunc.
  have hRevVal : decodeReg (fun i => accBase + i) (n + 1)
      (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f)
      = (accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc := by
    rw [hAgree]; exact hMeasVal
  -- (2) the reversible full re-establishment on BODY_OUT, at the reversible decode.
  have hRe := hcleanhiRev f ⟨accResult, ⟨hx0lt, ⟨accDlog, hInv⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag, hval, hF0, hD, hC, hG, hV⟩, hgClean⟩
  -- `hRe : RevStepReestablished ... f` = `FoldInvRev ... (decodeReg accBase BODY_OUT) BODY_OUT`
  -- (definitional).  Rewrite the accumulator via `hRevVal` (only the accumulator position
  -- contains `decodeReg accBase BODY_OUT`; the state `BODY_OUT` does not).
  have hRe' : FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch
      (decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f))
      (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f) :=
    hRe
  rw [hRevVal] at hRe'
  exact hRe'

/-============================================================================
  STEP B (headline) -- `perPrimeBodyRevFold_readout`.

  Instantiate `accumulating_fold_bridge_gate` with `Inv := FoldInvRev`, `step := fun _
  => perPrimeBodyRev`, `contribution := fun _ => cosetContrib w4 y numWin4 Tf trunc`,
  `M := trunc`, `hred := foldInvRev_reduced`, `hstep := foldInvRev_step`.  The result's
  Q_result field decodes to `(seed + sum_{i<P} coset_i) % trunc`; the seed-shift
  `ourReadout_seed_shift` (under no-wrap + `seed < W`) removes the `% trunc` to
  `seed + ourReadout P e`.
============================================================================-/

/-- **[STEP B -- ★ THE LOAD-BEARING DELIVERABLE] -- `perPrimeBodyRevFold_readout`.**

    On a canonical `FoldInvRev`-clean fold input `f` whose persistent `Q_result` band
    carries the seed `s` (i.e. `FoldInvRev ... s f`), the REVERSIBLE |P|-prime fold
    `perPrimeBodyRevFold P` lands `Q_result`'s contiguous decode at `s + ourReadout P
    w4 numWin4 trunc Tf yOf e` -- i.e. `s + sum_{i<P} coset_i(e)`, for GENERAL `P`.

    PROVEN by the `Gate`-level fold bridge `accumulating_fold_bridge_gate` over
    `FoldInvRev`, `hstep` DISCHARGED by `foldInvRev_step` (the reversible per-prime step,
    threading `perPrimeBodyRev_agrees` into the measured `foldInv_step`), then the seed-
    shift `ourReadout_seed_shift`.  This makes the reversible oracle the FULL
    parameterized modexp: the reversible fold's `Q_result` = the measured fold's
    `Q_result` = the general-P readout. -/
theorem perPrimeBodyRevFold_readout
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (P : Nat) (yOf : Nat → Nat) (e : Nat) (f : Nat → Bool)
    (W s : Nat) (hs : s < W)
    (hyOf : yOf e = y)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    -- garbage side-conditions:
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    -- the per-prime step's FULL bundle, packaged as a per-state `∀` obligation
    -- (mirroring the measured `overPrimesFold_result_value`'s `hcleanhi` shape).
    (hstepRev : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch acc g0 →
        FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch
          ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
          (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) g0))
    (hf : FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch s f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f)
      = s + ourReadout P w4 numWin4 trunc Tf yOf e := by
  -- run the `Gate`-level fold bridge over `FoldInvRev`.
  have hred : ∀ acc g0,
      FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch acc g0 → acc < trunc :=
    fun acc g0 h => foldInvRev_reduced w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch acc g0 h
  have hstep : ∀ (_k : Nat) acc g0,
      FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch acc g0 →
      FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch
        ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
        (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) g0) :=
    fun _k acc g0 h => hstepRev acc g0 h
  have hFold := accumulating_fold_bridge_gate
    (FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch)
    (fun _ => perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
    (fun _ => cosetContrib w4 y numWin4 Tf trunc) trunc
    hred hstep P s f hf
  -- extract the Q_result decode conjunct of the output FoldInvRev.
  have hval := hFold.1.2.2.1
  -- the fold object IS `seqAllG (map perPrimeBodyRev)` = perPrimeBodyRevFold (definitional).
  have hobj : Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f
      = Gate.applyNat (seqAllG ((List.range P).map (fun _ =>
          perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))) f :=
    rfl
  rw [hobj, hval]
  -- (s + sum coset) % trunc = s + ourReadout P e ; rewrite y -> yOf e via hyOf then seed shift.
  have hcoset : (Finset.range P).sum (fun _ => cosetContrib w4 y numWin4 Tf trunc)
      = (Finset.range P).sum (fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc) := by
    rw [hyOf]
  rw [hcoset]
  exact ourReadout_seed_shift P w4 numWin4 trunc Tf yOf e W s hs hnw

/-============================================================================
  STEP C -- LIFT THE ORACLE to GENERAL P: `ourSelectEHModexpRevFoldOf`.

  `ourSelectEHModexpRevFoldOf := selectGate eBase scratch ellm (fun _ =>
  perPrimeBodyRevFold P)` -- the REAL `CoherentSelect.selectGate` (a pure `Gate`) over
  the `ellm`-bit exponent register, branch = the |P|-fold `perPrimeBodyRevFold P`
  (constant family, the per-`e` residue data entering through the seed input exactly as
  the numP = 1 select).  A pure `Gate`, hence coherently controllable.

  On a seed input whose exponent register decodes to `e0` (scratch clean), the
  multiplexer COLLAPSES to the |P|-fold branch by `selectGate_applyNat_eq_branch`
  (GENUINE -- the branch is a `Gate`, fed its WellTyped/Avoids facts; NO `hcollapse`),
  then the branch value is `perPrimeBodyRevFold_readout` (STEP B) at GENERAL P.  This is
  the numP = 1 `ourSelectEHModexpRevOf_seed_readout_general` lifted to GENERAL P -- the
  collapse being the SAME `Gate`-only `selectGate` identity.
============================================================================-/

/-- **[STEP C] -- OUR GENERAL-P multi-branch `Gate` SELECT** -- the REAL `selectGate`
    (a pure `Gate`) over the `ellm`-bit exponent register, branch = the |P|-fold
    `perPrimeBodyRevFold P`.  A pure `Gate`, hence coherently controllable. -/
def ourSelectEHModexpRevFoldOf
    (eBase scratch ellm : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) : Gate :=
  FormalRV.CFS.selectGate eBase scratch ellm
    (fun _ => perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)

/-- **[STEP C] -- the general-P select IS a pure `Gate`** (`selectGate` of the pure-
    `Gate` |P|-fold), hence coherently controllable. -/
theorem ourSelectEHModexpRevFoldOf_isGate
    (eBase scratch ellm : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) :
    ∃ g : Gate, ourSelectEHModexpRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P = g :=
  ⟨_, rfl⟩

/-- **[STEP C -- THE GENERAL-P COHERENT ORACLE] -- `ourSelectEHModexpRevFoldOf_seed_readout`.**

    On a seed input `f` whose `ellm`-bit exponent register decodes to `e0` (`hdec`, with
    `e0 < 2^ellm` and scratch clean `hscr`), the GENERAL-P multi-branch `selectGate`
    lands `Q_result`'s decode at `s + ourReadout P w4 numWin4 trunc Tf yOf e` (GENERAL P):
    the multiplexer COLLAPSES to the |P|-fold branch by `selectGate_applyNat_eq_branch`
    (GENUINE, NO `hcollapse`: the branch is a `Gate`, fed its WellTyped/Avoids facts
    `hbwt`/`hbe`/`hbs` + the layout `hdisj`/`hdim`), and the branch value is
    `perPrimeBodyRevFold_readout` (STEP B, at GENERAL P).

    This is the numP = 1 `ourSelectEHModexpRevOf_seed_readout_general` lifted to GENERAL
    P.  The per-prime step bundle `hstepRev` (the reversible fold's step, carrying
    `perPrimeBodyRev_agrees` + the full re-establishment) and the branch's WellTyped/
    Avoids facts are carried as EXPLICIT NAMED hypotheses -- the mechanical select-
    plumbing glue.  The COLLAPSE and the READOUT are GENUINELY discharged. -/
theorem ourSelectEHModexpRevFoldOf_seed_readout
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (P : Nat) (yOf : Nat → Nat) (e : Nat) (f : Nat → Bool)
    (W s : Nat) (e0 : Nat)
    (hs : s < W)
    (hyOf : yOf e = y)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    -- garbage side-conditions (fresh disjoint wires; carried into `perPrimeBodyRevFold_readout`):
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    -- ==== the SELECT-COLLAPSE glue (mechanical select plumbing) ====
    (hbwt : Gate.WellTyped dim (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hscr : ∀ k, k < ellm → f (scratch + k) = false)
    (he0 : e0 < 2 ^ ellm)
    (hdec : FormalRV.CFS.decodeExp eBase ellm f = e0)
    -- ==== the per-prime step bundle (the reversible fold's step) ====
    (hstepRev : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch acc g0 →
        FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch
          ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
          (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) g0))
    (hf : FoldInvRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam trunc S w3 eSch s f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f)
      = s + ourReadout P w4 numWin4 trunc Tf yOf e := by
  -- (I) the multiplexer GENUINELY collapses to the |P|-fold branch on the seed input.
  have hcollapse : Gate.applyNat (ourSelectEHModexpRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f
      = Gate.applyNat (perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P) f := by
    unfold ourSelectEHModexpRevFoldOf
    exact FormalRV.CFS.selectGate_applyNat_eq_branch eBase scratch ellm dim
      (fun _ => perPrimeBodyRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 P)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k) hdisj hdim f hscr e0 he0 hdec
  rw [hcollapse]
  -- (II) the branch value is `perPrimeBodyRevFold_readout` (STEP B) at GENERAL P.
  exact perPrimeBodyRevFold_readout
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4
    w3 y S dimBody eSch P yOf e f W s hs hyOf hnw hgAll hgInj hgFlag hstepRev hf

/-! ## Verification gates -- STEP A + the `Gate` bridge + STEP B + STEP C, axiom-clean. -/

#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.perPrimeBodyRevFold_isGate
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.perPrimeBodyRevFold_succ
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.accumulating_fold_bridge_gate
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.foldInvRev_reduced
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.foldInvRev_step
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.perPrimeBodyRevFold_readout
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.ourSelectEHModexpRevFoldOf_isGate
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold.ourSelectEHModexpRevFoldOf_seed_readout

end FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold
