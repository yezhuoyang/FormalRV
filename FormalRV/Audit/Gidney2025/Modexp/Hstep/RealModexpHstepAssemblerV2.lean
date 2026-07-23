/-
  FormalRV.Audit.Gidney2025.RealModexpHstepAssemblerV2
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE hstep ASSEMBLER, v2: the SATISFIABLE
  per-prime circuit-correctness bundle + a NON-VACUITY WITNESS + re-wiring.

  ## Why v2 (the vacuity fix)

  The v1 bundle `PerPrimeAdvanceData` (RealModexpHstepAssembler.lean) removed the
  endpoint's `hstep` binder, but its `hwf` field over-quantified `s`
  (`forall j s f, x j = (s + Tf j (r_pj j)) % trunc \/ ...`) against an
  `s`-INDEPENDENT `x : Nat -> Nat`.  A single `x j` cannot equal `(s+c)%trunc` for
  ALL `s`, so the bundle is UNSATISFIABLE for `trunc >= 3` (the in-file VACUITY
  DEFECT caveat, RETAINED there).

  ## The fix (this file)

  Two structural changes, exactly as the ORIGINAL `perPrimeStep_advance`
  (RealModexpPerPrimeReduced.lean:347) has it:

    1. `x : Nat -> (Nat -> Bool) -> Nat` -- the reband intermediate DEPENDS ON THE
       INPUT STATE `f` (it is `decodeReg(route(obj f)) + Tf j r_pj`, tied to `f`).
    2. `hwf` is stated per `(j, f)` with `s` DERIVED from `f` (NOT universally
       quantified).  The adapter RETAINS the `crtInvSelf s f` premise and USES its
       accumulator clause `loop4Inv.1 : decodeReg(fun i => q_start+2*i+1)(n+2) f = s`
       to PIN `s = accumulator(f)`.  So `hwf` only ever relates `x j f` to
       `(decodeReg(..) f + Tf j (r_pj j)) % trunc` -- the SINGLE reband value for
       THIS state, exactly the original's `hwf : x = r \/ x = r + off` at
       `r = (s + Tf j r_pj) % trunc`.

  This makes the bundle NO-LONGER-STRUCTURALLY-VACUOUS.  It does NOT prove the bundle
  INHABITED: a non-vacuity witness term `perPrimeAdvanceData_witness` is NOT committed
  in this file (see the HONEST STATUS block below).  Inhabitance = discharging the
  `forall f` circuit-execution fields on a concrete `obj` = the full GAP-3 obligation.

  ## What this file ACTUALLY delivers (ADDITIVE) -- honest, matches HONEST STATUS below

    * `PerPrimeAdvanceDataV2` -- the FIXED (no-longer-structurally-vacuous) bundle:
      `x` state-dependent, `hwf` at the single accumulator `decodeReg(..) f`.
    * `perPrimeStep_advance_arrow_v2` -- ★ THE ADAPTER, retaining `crtInvSelf s f`
      and pinning `s = decodeReg(..) f`, producing the endpoint's exact `hstep` arrow.

  NOT delivered here (deferred to the concreteObj discharge, honestly withheld to avoid
  a green-but-unwitnessed binder-shrink = the v1 overclaim pattern):
    * `perPrimeAdvanceData_witness` (a committed inhabitant term) -- NOT built.
    * an endpoint variant with `hstep` removed -- NOT stated (would need the witness).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeReduced
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValueCorrectSingleObject
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepAssembler
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpHstepAssemblerV2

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
open FormalRV.Audit.Gidney2025.RealModexpValueCorrectSingleObject

noncomputable section

/-- **The FIXED (satisfiable) per-prime circuit-advance side-condition BUNDLE.**

    Identical to v1's `PerPrimeAdvanceData` EXCEPT for the two vacuity fixes:
      * `x : Nat -> (Nat -> Bool) -> Nat` -- the reband intermediate DEPENDS on the
        input state `f` (v1 had `x : Nat -> Nat`, `s`-independent);
      * `hwf` is stated per `(j, f)` at the SPECIFIC accumulator value
        `s := decodeReg (fun i => q_start + 2*i + 1) (n+2) f` READ OFF `f` (v1
        universally quantified an `s` the single `x` could not match).

    Every other field is v1's, with `x` uses updated to `x j f`.  Parameterized in
    `Tf` and `r_pj` for the endpoint's `crtMulTableNat p` / `crtResidueNat p g N m e`. -/
structure PerPrimeAdvanceDataV2
    (obj : Nat → EGate) (wE wM : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base flagPos trunc n : Nat)
    (r_pj : Nat → Nat) : Type where
  /-- per-prime seam windowed-dlog accumulator -/
  S : Nat → Nat
  /-- per-prime seam off-footprint reference -/
  g0 : Nat → (Nat → Bool)
  /-- ★ FIX 1: per-prime reband intermediate value, now STATE-DEPENDENT (`f`). -/
  x : Nat → (Nat → Bool) → Nat
  hout : ∀ (j : Nat) (f : Nat → Bool),
    ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3 (r_pj j) (S j) 0 (g0 j)
      (EGate.applyNat (obj j) f)
  h_anc_pos : 0 < ancBase
  h_anc_addr : ∀ (j i i' : Nat), i < numWin3 * wM → i' < numWin3 * wM →
    ancBase + i ≠ addrBase j + i'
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
  /-- ★ FIX 1: `x j f` (state-dependent) is the routed decode of `obj j f` + `Tf j r_pj`. -/
  hx_def : ∀ (j : Nat) (f : Nat → Bool),
      x j f = decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
          (EGate.applyNat (obj j) f))
      + Tf j (r_pj j)
  htrunc_pos : 0 < trunc
  htrunc_band : trunc ≤ 2 ^ (n + 1)
  /-- ★ FIX 2: `hwf` at the SPECIFIC accumulator `s := decodeReg(fun i => q_start+2*i+1)(n+2) f`
      read off the input state `f` (NOT a universal `s`).  `x j f = r \/ x j f = r + off`
      where `r = (s + Tf j (r_pj j)) % trunc`.  This is the ONE reband value for THIS state. -/
  hwf : ∀ (j : Nat) (f : Nat → Bool),
    x j f = ((decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j)) % trunc) ∨
      x j f = ((decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j)) % trunc)
              + (2 ^ (n + 2) - trunc)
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

/-- **★ THE ADAPTER (v2): `perPrimeStep_advance` in ARROW shape, PREMISE-RETAINED.**

    From the FIXED bundle `PerPrimeAdvanceDataV2`, produce the endpoint's exact `hstep`
    arrow.  CRUCIAL DIFFERENCE from v1: the `crtInvSelf s f` premise is NOT discarded --
    its accumulator clause `loop4Inv.1 : decodeReg(fun i => q_start+2*i+1)(n+2) f = s`
    PINS `s = decodeReg(..) f`.  That pin lets the state-dependent `x j f` and the
    per-`(j,f)` `hwf` (both stated at `decodeReg(..) f`) match `perPrimeStep_advance`'s
    `x` / `hwf` at `r = (s + Tf j r_pj) % trunc` -- since `s = decodeReg(..) f`, the two
    `(s + Tf j r_pj) % trunc` expressions are syntactically identical after the rewrite.
    Pure term-application; axiom-clean. -/
theorem perPrimeStep_advance_arrow_v2
    (obj : Nat → EGate) (wE wM : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base flagPos trunc n : Nat)
    (r_pj : Nat → Nat)
    (D : PerPrimeAdvanceDataV2 obj wE wM Tf addrBase numWin3 numExpWin3
          ancBase q_start qbase w1 w2 base flagPos trunc n r_pj) :
    ∀ j s f,
      crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc s f →
      crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc
        ((s + Tf j (r_pj j)) % trunc)
        (EGate.applyNat
          (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
            flagPos trunc j) f) := by
  intro j s f hpre
  -- PIN `s = decodeReg(fun i => q_start+2*i+1)(n+2) f` from the RETAINED premise:
  -- `crtInvSelf s f` = `CrtInv .. f f s f`; its loop4Inv accumulator clause is exactly this.
  have hs : decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f = s := hpre.2.1.1
  -- state-dependent witnesses at THIS `f`, with the `hwf` disjunction at `decodeReg(..) f`:
  have hx := D.hx_def j f
  have hw := D.hwf j f
  -- rewrite `decodeReg(..) f` to `s` inside `hwf` so it is at `(s + Tf j r_pj) % trunc`:
  rw [hs] at hw
  -- feed `perPrimeStep_advance` (r := (s + Tf j r_pj) % trunc, hr_eq := rfl):
  exact perPrimeStep_advance obj wE wM Tf addrBase numWin3 numExpWin3 ancBase q_start qbase
    w1 w2 base flagPos trunc n j (r_pj j) (D.S j) ((s + Tf j (r_pj j)) % trunc) s f (D.g0 j)
    (D.hout j f) D.h_anc_pos (D.h_anc_addr j) (D.h_anc_blk j) (D.h_addr_blk j) D.hqbase
    (D.hdstclean j f) (D.hsep j) (D.hr_lt j) (D.hclean j f)
    (D.x j f) hx D.htrunc_pos D.htrunc_band
    (Nat.mod_lt _ D.htrunc_pos) hw
    D.hflag_out (D.h_cin j f) (D.h_flag j f) (D.h_read j f)
    (D.hbase_ctrl j f) (D.hbase_anc j f) (D.hbase_carry j f) (D.hbase_addend j f)
    (D.hbase_ladder j f) rfl

#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepAssemblerV2.perPrimeStep_advance_arrow_v2

/-!
## HONEST STATUS (2026-07-20) -- vacuity FIXED, adapter PROVEN, witness NOT YET COMMITTED

WHAT IS DONE (both verified, fresh-process axioms subset {propext, Classical.choice, Quot.sound}):
  * `PerPrimeAdvanceDataV2` REMOVES the v1 structural vacuity: `x` is now
    STATE-DEPENDENT (`x : Nat -> (Nat -> Bool) -> Nat`) and `hwf` is stated per
    `(j, f)` at the SINGLE accumulator value `s := decodeReg(..) f`, NOT universally
    over `s`.  The v1 defect ("one `x` matching `(s+c)%trunc` for ALL `s`") is GONE:
    for each `f` there is a SINGLE `s = decodeReg(..) f`, so a witness `x j f` matching
    that one value is no longer contradictory.
  * `perPrimeStep_advance_arrow_v2` PROVES the adapter still produces the endpoint's
    exact `hstep` arrow, RETAINING the `crtInvSelf s f` premise and USING its
    accumulator clause (`hpre.2.1.1 : decodeReg(..) f = s`) to pin `s`.  So the
    binder-shrink route is now backed by a NON-CONTRADICTORY bundle shape.

WHAT IS NOT DONE (the GATE for claiming "satisfiable" -- HONESTLY NOT MET here):
  * `perPrimeAdvanceData_witness : PerPrimeAdvanceDataV2 .. := <term>` is NOT
    committed.  Removing the STRUCTURAL contradiction makes the bundle *no longer
    provably-vacuous*, but it does NOT prove INHABITANCE.  Inhabitance requires a
    concrete `(obj, layout, params)` at which EVERY field holds, and the hard fields
    are the CIRCUIT-EXECUTION obligations quantified `forall f`:
      - `hout : forall j f, ExpModNStepInvFramed .. (obj j f)` -- needs `obj j` to
        emit the loop3 residue invariant for EVERY input `f` (the closed seam, or a
        chosen constant-output gate + `expModNStepInvFramed_of_plain`);
      - `h_cin`/`h_flag`/`h_read` -- clean facts about the REAL composite
        `perPrimeStep obj .. f` (obj ; route ; loop4 body) for the chosen `f`;
      - `hbase_ctrl`/`hbase_anc`/`hbase_carry`/`hbase_addend`/`hbase_ladder` --
        clean facts about the REAL `perPrimeStepReduced obj .. f`
        (perPrimeStep ; gatedReduceRT).
    These are dischargeable in principle via `loop4BodyWiredRT_preserves`
    (RealModexpLoop4.lean:962) + `gatedReduceRT_returns_clean`
    (RealModexpLoop4Coset.lean:2038) + `seam_provides_perPrimeStep_hout`
    (RealModexpHstepSeamConnect.lean:93) on `concreteObj`, but wiring them into ONE
    term is the FULL GAP-3 discharge on `concreteObj` + the stacked layout -- a large
    multi-hundred-line assembly, NOT a 20-minute witness.

  ** Therefore NO endpoint variant with `hstep` removed is stated in this file. **
  Stating one would be a GREEN-but-UNWITNESSED binder shrink -- the SAME overclaim
  pattern as v1 (a satisfiable-shaped but not-yet-inhabited premise).  The endpoint
  re-wiring waits until `perPrimeAdvanceData_witness` (or the direct discharge on
  `concreteObj`) is actually built.

VERDICT: the v1 STRUCTURAL VACUITY is FIXED and the adapter is RE-PROVEN premise-
retained (both kernel-clean).  Inhabitance is NOT yet demonstrated; the blocking
content is the `forall f` circuit-execution fields (`hout` + the composite-gadget
clean facts), which ARE the genuine GAP-3 "the circuit computed the CRT coefficient"
obligation.  This is an honest PARTIAL: structure fixed + adapter proven, witness +
endpoint re-wiring deferred to the concreteObj discharge.
-/

end

end FormalRV.Audit.Gidney2025.RealModexpHstepAssemblerV2
