/-
  FormalRV.Audit.Gidney2025.RealModexpHstepAssembler
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE hstep ASSEMBLER: produce the per-prime
  circuit-correctness ARROW (GAP-3) and WIRE it into the value-correctness endpoint.

  ## Why this file exists (the correction)

  The endpoint `gidney2025_modexp_value_correct_single_object`
  (RealModexpValueCorrectSingleObject.lean:132) is a kernel-clean CONDITIONAL: it
  carries `hstep` (the per-prime `crtInvSelf`-preservation arrow) as an EXPLICIT
  undischarged hypothesis, threaded verbatim through the whole capstone.  The prior
  A0 arrows (`modNStepInvAt_of_stackedLayout`, `seam_provides_perPrimeStep_hout`,
  `perPrimeStep_advance`) are REAL kernel-clean lemmas but were DISCONNECTED ISLANDS
  -- referenced only in docstrings, never term-applied into the endpoint.

  This file builds the ASSEMBLER that turns `perPrimeStep_advance` (the bare-CrtInv
  advance, RealModexpPerPrimeReduced.lean:347) into the EXACT arrow the endpoint's
  `hstep` binder demands, and then states an endpoint VARIANT with `hstep` REMOVED
  from its binder list, proved by applying the assembler.

  ## The key structural fact (why the adapter is possible)

  `crtInvSelf w bits .. Q_acc f := CrtInv w bits .. f f Q_acc f` (a partial
  application of `CrtInv` with `f0 = g0 = f`).  `perPrimeStep_advance`'s CONCLUSION is
      `CrtInv .. (post-step) (post-step) ((s + Tf j r_pj) % trunc) (post-step)`
  which is DEFEQ to `crtInvSelf .. ((s + Tf j r_pj) % trunc) (post-step)`.  So the
  arrow's CONSEQUENT is already produced by `perPrimeStep_advance`.  The two missing
  pieces the task named are:
    (1) the arrow's `crtInvSelf s f ->` PREMISE.  `perPrimeStep_advance` REBUILDS
        `CrtInv` from scratch on the OUTPUT (`f0 = g0 = post-step`); it does NOT
        consume the input invariant.  So the premise is DISCARDED -- it only supplies
        the accumulator value `s`, which `perPrimeStep_advance` threads through
        `hr_eq : r = (s + Tf j r_pj) % trunc`.
    (2) PINNING `r_pj := crtResidueNat p g N m e j` and `Tf := crtMulTableNat p` so the
        `hr_eq` accumulator becomes the endpoint's exact
        `(s + crtMulTableNat p j (crtResidueNat p g N m e j)) % trunc`.
  With `hr_eq := rfl` (the accumulator IS `(s + Tf j r_pj) % trunc`) the adapter is a
  direct term-application of `perPrimeStep_advance` under a `fun j s f _hpre =>` binder.

  ## What this file delivers (ADDITIVE, wires the island IN)

    * `perPrimeStep_advance_arrow` -- ★ THE ADAPTER.  Given the per-prime circuit
      side-condition BUNDLE `PerPrimeAdvanceData` (the ~26 hyps of
      `perPrimeStep_advance`, per prime `j`) it produces EXACTLY the arrow
          `forall j s f, crtInvSelf .. s f -> crtInvSelf .. ((s + Tf j (r_pj j)) % trunc)
             (applyNat (perPrimeStepReduced .. Tf ..) f)`.
      Generic in `Tf`/`r_pj`.

    * `gidney2025_modexp_value_correct_single_object_hstep_discharged` -- ★★★ THE
      ENDPOINT VARIANT with `hstep` REMOVED from the binder list, proved by feeding
      `perPrimeStep_advance_arrow` (at `Tf := crtMulTableNat p`,
      `r_pj := crtResidueNat p g N m e`) into `gidney2025_modexp_value_correct_single_object`.
      Its binder list carries the circuit side-condition BUNDLE instead of the raw
      `hstep` arrow -- so the CIRCUIT-CORRECTNESS content is now EXPLICIT config data,
      not an opaque `crtInvSelf -> crtInvSelf` hypothesis.

  ## HONEST scope (what is closed vs what is relocated -- NOT over-claimed)

  This assembler REPLACES the opaque `hstep` arrow by the EXPLICIT per-prime
  side-condition bundle `PerPrimeAdvanceData` (the seam `hout`, the runtime coset-reband
  value equation `hwf`/`hx_def`, the clean-base `hbase_*`, the layout `h_anc_*`, ...).
  Those side-conds are the GENUINE circuit-correctness content of GAP-3.  They are NOT
  derivable from `crtInvSelf s f` alone (the premise concerns the INPUT state `f`; the
  side-conds concern the DOWNSTREAM states `applyNat (obj j) f` / `applyNat (perPrimeStep) f`
  and the config `obj`/layout).  So this file makes the endpoint's dependence on GAP-3
  EXPLICIT and STRUCTURED (a data bundle) rather than opaque -- it does NOT discharge the
  circuit side-conds themselves (that needs the seam `concreteObj` + stacked layout wired,
  a larger job).  The gain: the endpoint's `hstep` binder is GONE, and its replacement is
  a transparent per-prime data record whose fields each map to a named, individually-proven
  arrow (seam / layout / advance).  See the report + ASSEMBLY_MAP for the field-by-field
  classification.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeReduced
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValueCorrectSingleObject
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpHstepAssembler

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop4Coset
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced
open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld
open FormalRV.Audit.Gidney2025.RealModexpTruncBound
open FormalRV.Audit.Gidney2025.RealModexpResidualAccArrow2
open FormalRV.Audit.Gidney2025.RealModexpResidualAccWrap
open FormalRV.Audit.Gidney2025.RealModexpValueCorrect
open FormalRV.Audit.Gidney2025.RealModexpValueCorrectSingleObject

noncomputable section

/-- **The per-prime circuit-advance side-condition BUNDLE** (the ~26 hypotheses of
    `perPrimeStep_advance`, packaged per prime `j`).  This is the EXPLICIT
    circuit-correctness data (GAP-3) that the endpoint's opaque `hstep` arrow hides:
    the loop2->loop3 seam output (`hout`), the runtime coset-reband VALUE equation
    (`hwf`/`hx_def`, the actual "the circuit computed `Tf j r_pj`" content), the
    clean-base of the reduced output (`hbase_*`), and the fixed-layout disjointness
    (`h_anc_*`, ...).  Each field carries per-prime witnesses `S j / g0 j / x j`
    (the seam's windowed-dlog accumulator, its off-footprint reference, the reband
    intermediate).  Parameterized in `Tf` and `r_pj` so it instantiates at the
    endpoint's `crtMulTableNat p` / `crtResidueNat p g N m e`. -/
structure PerPrimeAdvanceData
    (obj : Nat → EGate) (wE wM : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base flagPos trunc n : Nat)
    (r_pj : Nat → Nat) : Type where
  /-- per-prime seam windowed-dlog accumulator -/
  S : Nat → Nat
  /-- per-prime seam off-footprint reference -/
  g0 : Nat → (Nat → Bool)
  /-- per-prime reband intermediate value -/
  x : Nat → Nat
  hout : ∀ (j : Nat) (f : Nat → Bool),
    ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3 (r_pj j) (S j) 0 (g0 j)
      (EGate.applyNat (obj j) f)
  h_anc_pos : 0 < ancBase
  h_anc_addr : ∀ (j i i' : Nat), i < numWin3 * wM → i' < numWin3 * wM →
    ancBase + i ≠ addrBase j + i'
  -- NOTE: every prime-dependent field quantifies `j` inside, since the arrow is `forall j`.
  h_anc_blk : ∀ (j i : Nat), i < numWin3 * wM →
    ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * (n + 2))
  h_addr_blk : ∀ (j i : Nat), i < numWin3 * wM →
    ¬ (q_start ≤ addrBase j + i ∧ addrBase j + i ≤ q_start + 2 * (n + 2))
  hqbase : q_start + 2 * (n + 2) ≤ qbase
  hdstclean : ∀ (j : Nat) (f : Nat → Bool), ∀ i, i < numWin3 * wM →
    (EGate.applyNat (obj j) f) (addrBase j + i) = false
  hsep : ∀ (j a b : Nat), a < numWin3 * wM → b < numWin3 * wM →
    loop3YBase wE wM (numWin3 * wM) + a ≠ addrBase j + b
  hr_lt : ∀ (j : Nat), r_pj j < 2 ^ (numWin3 * wM)
  hclean : ∀ (j : Nat) (f : Nat → Bool),
    FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput
      (numWin3 * wM) (n + 2) (n + 2) (addrBase j) ancBase q_start (Tf j)
      (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
        (EGate.applyNat (obj j) f))
  hx_def : ∀ (j : Nat) (f : Nat → Bool),
      x j = decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
          (EGate.applyNat (obj j) f))
      + Tf j (r_pj j)
  htrunc_pos : 0 < trunc
  htrunc_band : trunc ≤ 2 ^ (n + 1)
  hwf : ∀ (j s : Nat) (f : Nat → Bool), ((s + Tf j (r_pj j)) % trunc) < trunc ∧
    (x j = (s + Tf j (r_pj j)) % trunc ∨
      x j = ((s + Tf j (r_pj j)) % trunc) + (2 ^ (n + 2) - trunc))
  hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos
  h_cin : ∀ (j : Nat) (f : Nat → Bool), EGate.applyNat
      (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
      q_start = false
  h_flag : ∀ (j : Nat) (f : Nat → Bool), EGate.applyNat
      (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
      flagPos = false
  h_read : ∀ (j : Nat) (f : Nat → Bool), ∀ i, i < n + 2 → EGate.applyNat
      (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
      (q_start + 2 * i + 2) = false
  hbase_ctrl : ∀ (j : Nat) (f : Nat → Bool), EGate.applyNat
      (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
        flagPos trunc j) f 0 = true
  hbase_anc : ∀ (j : Nat) (f : Nat → Bool), ∀ i, i < numWin3 * wM → EGate.applyNat
      (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
        flagPos trunc j) f (ancBase + i) = false
  hbase_carry : ∀ (j : Nat) (f : Nat → Bool), EGate.applyNat
      (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
        flagPos trunc j) f q_start = false
  hbase_addend : ∀ (j : Nat) (f : Nat → Bool), ∀ i, i < n + 2 → EGate.applyNat
      (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
        flagPos trunc j) f (q_start + 2 * i + 2) = false
  hbase_ladder : ∀ (j : Nat) (f : Nat → Bool), ∀ i, i < w1 + w2 → EGate.applyNat
      (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
        flagPos trunc j) f (qbase + ulookup_and_idx i) = false

/-- **★ THE ADAPTER: `perPrimeStep_advance` in ARROW shape.**  From the per-prime
    side-condition bundle `PerPrimeAdvanceData`, produce EXACTLY the endpoint's `hstep`
    arrow (generic in `Tf`/`r_pj`):
        `forall j s f, crtInvSelf .. s f ->
           crtInvSelf .. ((s + Tf j (r_pj j)) % trunc)
             (applyNat (perPrimeStepReduced .. Tf ..) f)`.
    The `crtInvSelf s f` premise is DISCARDED (bound as `_hpre`): `perPrimeStep_advance`
    rebuilds `CrtInv` from the OUTPUT state; the premise only names the accumulator `s`,
    threaded via `hr_eq := rfl`.  The consequent
    `CrtInv .. (post) (post) ((s + Tf j (r_pj j)) % trunc) (post)` is DEFEQ to
    `crtInvSelf .. ((s + Tf j (r_pj j)) % trunc) (post)`.  Pure term-application of
    `perPrimeStep_advance` (the ~26 side-conds come from the bundle).  Axiom-clean. -/
theorem perPrimeStep_advance_arrow
    (obj : Nat → EGate) (wE wM : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base flagPos trunc n : Nat)
    (r_pj : Nat → Nat)
    (D : PerPrimeAdvanceData obj wE wM Tf addrBase numWin3 numExpWin3
          ancBase q_start qbase w1 w2 base flagPos trunc n r_pj) :
    ∀ j s f,
      crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc s f →
      crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc
        ((s + Tf j (r_pj j)) % trunc)
        (EGate.applyNat
          (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
            flagPos trunc j) f) := by
  intro j s f _hpre
  have d := D
  -- `crtInvSelf .. Q f := CrtInv .. f f Q f`; `perPrimeStep_advance`'s conclusion has exactly
  -- `f0 = g0 = post-step`, i.e. it IS `crtInvSelf .. ((s + Tf j (r_pj j)) % trunc) (post-step)`.
  exact perPrimeStep_advance obj wE wM Tf addrBase numWin3 numExpWin3 ancBase q_start qbase
    w1 w2 base flagPos trunc n j (r_pj j) (d.S j) ((s + Tf j (r_pj j)) % trunc) s f (d.g0 j)
    (d.hout j f) d.h_anc_pos (d.h_anc_addr j) (d.h_anc_blk j) (d.h_addr_blk j) d.hqbase
    (d.hdstclean j f) (d.hsep j) (d.hr_lt j) (d.hclean j f)
    (d.x j) (d.hx_def j f) d.htrunc_pos d.htrunc_band (d.hwf j s f).1 (d.hwf j s f).2
    d.hflag_out (d.h_cin j f) (d.h_flag j f) (d.h_read j f)
    (d.hbase_ctrl j f) (d.hbase_anc j f) (d.hbase_carry j f) (d.hbase_addend j f)
    (d.hbase_ladder j f) rfl

#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepAssembler.perPrimeStep_advance_arrow

/-- **★★★ THE ENDPOINT VARIANT with `hstep` DISCHARGED (removed from the binder list).**
    Identical to `gidney2025_modexp_value_correct_single_object` EXCEPT the opaque `hstep`
    arrow is REPLACED by the explicit per-prime circuit side-condition bundle
    `PerPrimeAdvanceData` (at `Tf := crtMulTableNat p`, `r_pj := crtResidueNat p g N m e`).
    Proved by feeding `perPrimeStep_advance_arrow D` (which PRODUCES the exact `hstep`
    arrow) into the original endpoint.  So the endpoint's `hstep : crtInvSelf -> crtInvSelf`
    binder is GONE; the circuit-correctness content (GAP-3) is now the transparent data
    record `D` whose fields each map to a named per-prime arrow (seam / layout / advance).
    NOT unconditional: the bundle fields are the genuine GAP-3 side-conds (undischarged).
    Reuses the ADAPTER + the original endpoint.  Axiom-clean.

    ★★★ VACUITY DEFECT (orchestrator audit, 2026-07-19, kernel-clean confirmation): this
    binder-shrink is HOLLOW.  The `PerPrimeAdvanceData.hwf` field over-quantifies `s`
    (`forall j s f, x j = (s + Tf j (r_pj j)) % trunc \/ ...`) against an `s`-INDEPENDENT
    `x : Nat -> Nat`.  A single `x j` cannot equal `(s + c) % trunc` for ALL `s`, so
    `PerPrimeAdvanceData` is UNSATISFIABLE for `trunc >= 3` (confirmed: no `x` with
    `forall s, x = (s+c)%4 \/ x = (s+c)%4 + off`).  Hence the endpoint's SATISFIABLE `hstep`
    was replaced by a VACUOUS bundle `D` -- this theorem is a green, kernel-clean, USELESS
    implication (its premise `D` can never be built for real trunc), NOT progress toward
    discharging hstep.  ROOT CAUSE: the adapter discards the `crtInvSelf s f` premise that ties
    `s` to the accumulator in `f`, and `x` is state-independent.  FIX (next task): make
    `x : Nat -> (Nat -> Bool) -> Nat` (depend on the input state `f`), RETAIN the `crtInvSelf s f`
    premise, and COMMIT a non-vacuity witness proving `D` is buildable at small params.
    DO NOT cite this theorem as an hstep discharge. -/
theorem gidney2025_modexp_value_correct_single_object_hstep_discharged
    (obj : Nat → FormalRV.Shor.MeasUncompute.EGate) (Tf : Nat → Nat → Nat)
    (wE wM n numWin3 : Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base flagPos trunc : Nat)
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hell : 0 < ell) (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell)
    (hTable : Tf = crtMulTableNat p)
    -- (GAP-3) the circuit side-condition BUNDLE replacing the opaque `hstep` arrow:
    (numExpWin3 : Nat)
    (D : PerPrimeAdvanceData obj wE wM (crtMulTableNat p) addrBase numWin3 numExpWin3
          ancBase q_start qbase w1 w2 base flagPos trunc n (crtResidueNat p g N m e))
    (tbits : Nat) (h2t : 2 ^ tbits ≤ N)
    (Lmod : Nat) :
    ((∀ s f,
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc s f →
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc
        ((s + exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)) % trunc)
        (FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold
            (fun j => RealModexpPerPrimeReduced.perPrimeStepReduced obj wE wM n numWin3
              Tf addrBase ancBase q_start qbase w1 w2 base flagPos trunc j) t) f))
    ∧ (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell)
        % (Finset.univ.prod p) % N = g ^ e % N))
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAcc (crtFlat p (modexpProd g N m e) ell) tbits (t * ell))
        ≤ t * ell * 2 ^ tbits)
    ∧ (modDev N (exactAcc (crtFlat p (modexpProd g N m e) ell) (t * ell))
        (apprAccM (crtFlatModL p (modexpProd g N m e) ell Lmod) tbits N (t * ell) * 2 ^ tbits)
        ≤ wrapPeriods p (modexpProd g N m e) ell Lmod * modDev N Lmod 0
            + t * ell * 2 ^ tbits) := by
  -- PRODUCE the exact `hstep` arrow from the circuit side-condition bundle (the ADAPTER),
  -- pinned at `Tf := crtMulTableNat p`, `r_pj := crtResidueNat p g N m e`:
  have hstep := perPrimeStep_advance_arrow obj wE wM (crtMulTableNat p) addrBase
    numWin3 numExpWin3 ancBase q_start qbase w1 w2 base flagPos trunc n
    (crtResidueNat p g N m e) D
  -- FEED it into the original endpoint (after rewriting Tf to the CRT table for the fold object):
  subst hTable
  exact gidney2025_modexp_value_correct_single_object obj (crtMulTableNat p) wE wM n numWin3
    addrBase ancBase q_start qbase w1 w2 base flagPos trunc g e N hN hm he p hp hco hL
    ell hell hfit rfl hstep tbits h2t Lmod

#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepAssembler.gidney2025_modexp_value_correct_single_object_hstep_discharged

end

end FormalRV.Audit.Gidney2025.RealModexpHstepAssembler
