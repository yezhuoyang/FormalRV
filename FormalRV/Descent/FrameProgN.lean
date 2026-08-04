/-
  FormalRV.Descent.FrameProgN
  ───────────────────────────
  **THE REAL SHOR PROGRAM ON THE ANNOTATED IR.**

  `Descent/PPMProgN.lean` built the angle-typed IR (`useMagic (neg) (α) (q)`, `useZero (q)`), the
  program-derived amplitude walk `ancAmpsOfProg`, the annotated lowering `lowerFlatNM` and the
  per-depth ledger `countMagicN`.  Nothing used it.  The audit's finding (ii), verbatim:

  > "nothing in this layer is connected to `exactShorPPM` or `exactShorPPMFrame`, which remain
  > `PPMProg`s priced by the undercounting `Resource.countMagicT`."

  This module closes that: it builds `exactShorPPMFrameN`, the annotated twin of
  `FixedBridgeProof.exactShorPPMFrame` (`FixedBridgeProof.lean:266`) — same register
  `PPMSuccessFam.famWidth`, same rotation list `exactQpeRotsN (k+1) (gateRots (framedOracleGate …))`,
  same measure sweep `Prims.measurePhasePPM` (embedded through `ofPPMStmt`), with `lowerFlatNM` in
  place of `lowerFlatN` — and then proves that ONE object carries BOTH readouts:

  * **SEMANTICS.**  `eraseMarks_exactShorPPMFrameN` (annotation is free at the syntax level) gives
    `progDenoteN_exactShorPPMFrameN`: the annotated program's per-branch operator IS the existing
    program's, at every width, every outcome stream, every trace.  Hence the Born layer of
    `PPMSuccess`/`PPMBorn` transfers with nothing re-derived, and
    `frameSuccessProbN_ge_kappa` states `FixedBridgeProof.frameSuccessProb_ge_kappa` with the
    ANNOTATED program's own `progDenoteN` in both the numerator and the denominator.
  * **RESOURCE.**  `countMagicN_exactShorPPMFrameN` is the per-depth magic ledger of that same
    object in closed form, `countMagicN_three_exactShorPPMFrameN` recovers `Resource.countMagicT`
    exactly at depth `3`, and `countMagicT_strictly_undercounts` shows — unconditionally, for every
    `k ≥ 2` and every `bits N a ainv anc` — that `Resource.countMagicT` is a STRICT under-count of
    the program's total magic consumption, with `magicMarkCount_exactShorPPMFrameN_deficit` giving
    the deficit in closed form.
  * **THE STATE, TOO.**  `ancAmpsOfProg_exactShorPPMFrameN`: the ancilla amplitude list the
    semantics runs on is recovered by walking the annotated program's OWN markers.  Resource and
    semantics are properties of the same data.
  * **THE MILESTONE.**  `exactShorPPMFrameN_succeeds_and_prices` is the conjunction, at one set of
    parameters, with a `rfl` anchor conjunct pinning the probability to this program and no other;
    `frameSuccessProbN_and_ledger_at_15` is the same content HYPOTHESIS-FREE at odd `N = 15`.

  ⚠ **The erasure theorem's exact shape.**  `eraseMarks_exactShorPPMFrameN` reads

      eraseMarks (exactShorPPMFrameN …) = eraseMarks ((exactShorPPMFrame …).map ofPPMStmt)

  and NOT `eraseMarks (exactShorPPMFrameN …) = exactShorPPMFrame …`, which does not even typecheck
  (`eraseMarks : PPMProgN → PPMProgN`).  The `eraseMarks` on the right is not slack either: the
  EXISTING program carries `useT` markers, `ofPPMStmt` sends them to `useMagic false ⟨3⟩`, and those
  are marks too.  §2 says why that is the honest statement and why it is enough.

  ## HONEST SCOPE — read before quoting any number.

  1. **The coupling runs through the INPUT STATE, not through the matrix.**
     `PPMProgN.progDenoteN_marker_blind` is `rfl`: a marker denotes `1`.  So the annotated program's
     branch operator cannot "see" its own markers, and this module does not pretend otherwise —
     what the markers determine is `ancAmpsOfProg`, i.e. the STATE the operator is applied to
     (`PPMProgN.stateOver_sees_marker_perturbation`).  `frameSuccessProbN` is therefore the success
     probability of `exactShorPPMFrameN` run on the state `exactShorPPMFrameN`'s own markers name;
     it is NOT a claim that the matrix knows about magic.
  2. **These are STATE COUNTS, not a T-count, and not a cost.**  `countMagicN ⟨d⟩` at `d ≥ 4` counts
     consumed magic states at angle `π/2^d`.  Those are provably NOT T states
     (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`, `m ≥ 4`), and NOTHING here produces,
     distils or prices them — that is `LowerRotN.deepMagicDepths` / `DepthPrice.SynthesisPrice`,
     undischarged.  No T-count may be read off this file.
  3. **One-directional.**  Every theorem below prices the program the compiler EMITS.  Nothing here
     says a program implementing this unitary MUST carry at least this many markers; that is a
     magic-monotone lower bound and is not attempted.
  4. `famWidth` is the pessimistic `ctrlAnc` register (`PPMSuccessFam.lean:542`'s own resource
     warning).  Wire counts must not be read off it — only the magic ledger below is claimed.
-/
import FormalRV.Descent.PPMProgN
import FormalRV.Descent.FixedBridgeProof
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.FrameProgN

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.PPMProgN
open FormalRV.Descent.PPMSuccessFam (famWidth)
open FormalRV.Descent.FixedBridgeProof (framedOracleGate exactShorPPMFrame frameSuccessProb)
open FormalRV.Descent.PPMSuccess (cascadeWidth ppmWidth ppmInState ppmReadout)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.PPMBorn (nrm2 sumSlots bornWeightPPM bornTotalPPM)
open FormalRV.Resource (countMagicT)
open Matrix

/-! ## §1. THE OBJECT.

`exactShorPPMFrame k bits N a ainv anc` is, unfolded (`FixedBridgeProof.lean:266` through
`ExactShorPPM.lean:916`),

    lowerFlatN (famWidth …) 0 (exactQpeRotsN (k+1) (gateRots (framedOracleGate …)))
      ++ Prims.measurePhasePPM anc <that prefix's slot count> (k+1)

The annotated twin replaces `lowerFlatN` by `lowerFlatNM` and embeds the sweep — a `PPMProg` — by
`ofPPMStmt`.  Nothing else changes: same rotation list, same gate, same register, same sweep. -/

/-- The rotation list of the fixed program, named once so every statement below is visibly about
the SAME list `FixedBridgeProof` uses. -/
def frameQpeRots (k bits N a ainv : Nat) : List RotN :=
  exactQpeRotsN (k + 1) (gateRots (framedOracleGate k bits N a ainv))

/-- The slot base at which the measure sweep starts, computed IN THE ANNOTATED IR — the annotated
prefix's own classical width.  §1.1 proves it is the number `exactShorPPMFrame` uses. -/
def frameSlotBase (k bits N a ainv : Nat) : Nat :=
  PPMProgN.cwidthN (lowerFlatNM (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv))

/-- **★★★ THE ANNOTATED FIXED PROGRAM.**  The magic-annotated twin of
`FixedBridgeProof.exactShorPPMFrame`. -/
noncomputable def exactShorPPMFrameN (k bits N a ainv anc : Nat) : PPMProgN :=
  lowerFlatNM (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv)
    ++ (Prims.measurePhasePPM anc (frameSlotBase k bits N a ainv) (k + 1)).map ofPPMStmt

/-! ### §1.1 The two programs are the same shape at the same numbers. -/

/-- The un-annotated program, split into the lowering and the sweep — `rfl`, stated so the mirror
below is inspectable rather than asserted. -/
theorem exactShorPPMFrame_split (k bits N a ainv anc : Nat) :
    exactShorPPMFrame k bits N a ainv anc
      = lowerFlatN (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv)
        ++ Prims.measurePhasePPM anc
            (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
            (k + 1) := rfl

/-- The annotated prefix binds exactly the slots the un-annotated one does, so the sweep starts at
the same base: markers bind nothing (`PPMProgN.cwidthN_magicMarks`). -/
theorem frameSlotBase_eq (k bits N a ainv : Nat) :
    frameSlotBase k bits N a ainv
      = cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) := by
  show PPMProgN.cwidthN (lowerFlatNM (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv))
      = PPMProg.cwidth (lowerFlatN (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv))
  rw [cwidthN_lowerFlatNM, lowerFlatN_cwidth]

/-- The annotated program's sweep tail IS the embedded `Prims.measurePhasePPM` of the un-annotated
program — same ancilla base, same slot base, same `k+1` swept wires. -/
theorem exactShorPPMFrameN_split (k bits N a ainv anc : Nat) :
    exactShorPPMFrameN k bits N a ainv anc
      = lowerFlatNM (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv)
        ++ (Prims.measurePhasePPM anc
              (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
              (k + 1)).map ofPPMStmt := by
  show lowerFlatNM _ 0 _ ++ (Prims.measurePhasePPM anc (frameSlotBase k bits N a ainv) (k + 1)).map
      ofPPMStmt = _
  rw [frameSlotBase_eq]

/-! ## §2. ★★★ ANNOTATION IS FREE — the erasure theorem, and everything it transfers.

`eraseMarks` deletes every `useMagic`/`useZero`.  Applied to the annotated program it returns the
marker-free skeleton of the existing one.  Note the right-hand side is
`eraseMarks ((exactShorPPMFrame …).map ofPPMStmt)`, not `(exactShorPPMFrame …).map ofPPMStmt`:
the EXISTING program carries `useT` markers of its own, which `ofPPMStmt` sends to
`useMagic false ⟨3⟩` and which are therefore marks too.  The annotated prefix SUPERSEDES them (and
at `neg = true` corrects them — `PPMProgN.unsigned_T_marker_loses_the_chirality`), so the honest
statement is that the two programs agree AFTER erasure.  That is exactly what the semantics needs:
`progDenoteN_eraseMarks` says erasure changes no branch operator. -/

theorem eraseMarks_exactShorPPMFrameN (k bits N a ainv anc : Nat) :
    eraseMarks (exactShorPPMFrameN k bits N a ainv anc)
      = eraseMarks ((exactShorPPMFrame k bits N a ainv anc).map ofPPMStmt) := by
  rw [exactShorPPMFrameN_split, exactShorPPMFrame_split, List.map_append, eraseMarks_append,
    eraseMarks_append, eraseMarks_lowerFlatNM]

/-- **★★★★ THE TRANSFER THEOREM.**  The annotated program's per-branch matrix operator is the
existing program's, at EVERY width `d`, every outcome stream `ω` and every trace `outs`.  Every
matrix identity `FixedBridgeProof` proves about `exactShorPPMFrame` therefore holds of
`exactShorPPMFrameN` verbatim — nothing is re-derived. -/
theorem progDenoteN_exactShorPPMFrameN (k bits N a ainv anc d : Nat) (ω : Nat → Bool)
    (outs : List Bool) :
    progDenoteN d ω outs (exactShorPPMFrameN k bits N a ainv anc)
      = progDenote d ω outs (exactShorPPMFrame k bits N a ainv anc) := by
  rw [← progDenoteN_eraseMarks d ω (exactShorPPMFrameN k bits N a ainv anc) outs,
    eraseMarks_exactShorPPMFrameN, progDenoteN_eraseMarks, progDenoteN_ofPPMProg]

/-- The classical column is unchanged, so the annotated program has the SAME branch set: the Born
sum below runs over the same `2 ^ cwidth` outcomes. -/
theorem cwidthN_exactShorPPMFrameN (k bits N a ainv anc : Nat) :
    PPMProgN.cwidthN (exactShorPPMFrameN k bits N a ainv anc)
      = PPMProg.cwidth (exactShorPPMFrame k bits N a ainv anc) := by
  rw [← cwidthN_eraseMarks, eraseMarks_exactShorPPMFrameN, cwidthN_eraseMarks, cwidthN_map]

/-- **WELL FORMED**, by instantiation of `FixedBridgeProof.exactShorPPMFrame_wf` through erasure.
Markers are well formed at every bound (`PPMProgN.wfAtN_eq_true_of_isMark`), so no new obligation
appears. -/
theorem wfN_exactShorPPMFrameN (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProgN.wfN (exactShorPPMFrameN k bits N a ainv anc) = true := by
  show PPMProgN.wfFromN 0 (exactShorPPMFrameN k bits N a ainv anc) = true
  rw [← wfFromN_eraseMarks, eraseMarks_exactShorPPMFrameN, wfFromN_eraseMarks, wfFromN_map]
  exact FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame_wf k bits N a ainv anc hbits hN_pos
    hN hN2

/-! ## §3. ★★★★★ THE CRUX — the input state is the PROGRAM's own.

`PPMSuccess.ppmInState` builds the ancilla register from `ExactShorPPM.ancAmpsN` OF THE ROTATION
LIST — data outside the program.  `PPMProgN.ancAmpsOfProg` walks the PROGRAM's markers.  They agree
on the annotated fixed program, so the state the capstone runs on is a function of the program
object whose ledger §5 prices. -/

/-- The embedded sweep contributes no amplitudes: measurement allocates nothing
(`Prims.measurePhasePPM_magicT`). -/
theorem ancAmpsOfProg_sweep (anc s m : Nat) :
    ancAmpsOfProg ((Prims.measurePhasePPM anc s m).map ofPPMStmt) = [] := by
  rw [ancAmpsOfProg_map_ofPPMStmt, Prims.measurePhasePPM_magicT]
  rfl

/-- **★★★★★ THE AMPLITUDES OF THE REAL PROGRAM, READ OFF THE REAL PROGRAM.** -/
theorem ancAmpsOfProg_exactShorPPMFrameN (k bits N a ainv anc : Nat) :
    ancAmpsOfProg (exactShorPPMFrameN k bits N a ainv anc)
      = ancAmpsN (frameQpeRots k bits N a ainv) := by
  show ancAmpsOfProg (lowerFlatNM (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv)
      ++ (Prims.measurePhasePPM anc (frameSlotBase k bits N a ainv) (k + 1)).map ofPPMStmt) = _
  rw [ancAmpsOfProg_append, ancAmpsOfProg_lowerFlatNM, ancAmpsOfProg_sweep, List.append_nil]

/-- Hence the register width the Born layer runs on is derivable from the program: the `n` data
wires plus one wire per marker the ANNOTATED program allocates. -/
theorem ppmWidth_eq_ampsWidth_ancAmpsOfProg (k bits N a ainv anc : Nat) :
    ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
      = ampsWidth (famWidth k bits N a ainv)
          (ancAmpsOfProg (exactShorPPMFrameN k bits N a ainv anc)) := by
  rw [ancAmpsOfProg_exactShorPPMFrameN]
  rfl

/-! ## §4. ★★★★★ THE SUCCESS BOUND, WITH THE ANNOTATED PROGRAM AS THE SUBJECT.

`PPMSuccess.ppmAcceptWeight` / `PPMBorn.bornTotalPPM` are `sumSlots` of
`nrm2 ((progDenote … p …).mulVec …)`.  §4 instantiates exactly those functionals — same `sumSlots`,
same `nrm2`, same `ppmReadout`, same `SQIRPort.r_found`, no new Born framework — at
`progDenoteN … (exactShorPPMFrameN …)` and at the annotated program's own `cwidthN`.  §2 then makes
the two numerically equal, so `FixedBridgeProof.frameSuccessProb_ge_kappa` transfers with nothing
re-derived. -/

/-- The Born weight of one branch of the ANNOTATED program: `‖branch_ω · in‖²` computed from
`progDenoteN` of `exactShorPPMFrameN`. -/
noncomputable def frameBornWeightN (k bits N a ainv anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) (ω : Nat → Bool) : ℝ :=
  nrm2 ((progDenoteN (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
        ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec
      (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ))

theorem frameBornWeightN_eq (k bits N a ainv anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) (ω : Nat → Bool) :
    frameBornWeightN k bits N a ainv anc ψ ω
      = bornWeightPPM (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
          (exactShorPPMFrame k bits N a ainv anc)
          (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ) ω := by
  show nrm2 ((progDenoteN _ ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec _)
      = nrm2 ((progDenote _ ω [] (exactShorPPMFrame k bits N a ainv anc)).mulVec _)
  rw [progDenoteN_exactShorPPMFrameN]

/-- The ANNOTATED program's accepting Born weight: `PPMSuccess.ppmAcceptWeight`'s summand, scored by
the same `r_found` at the same `ppmReadout`, over the same branch set. -/
noncomputable def frameAcceptWeightN (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  sumSlots
    (fun ω => FormalRV.SQIRPort.r_found
        (ppmReadout ω
          (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)) (k + 1))
        (k + 1) r a N
      * frameBornWeightN k bits N a ainv anc ψ ω)
    (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1)) 0
    (fun _ => false)

/-- The ANNOTATED program's total Born weight, over its OWN `2 ^ cwidthN` branches. -/
noncomputable def frameTotalWeightN (k bits N a ainv anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  sumSlots (frameBornWeightN k bits N a ainv anc ψ)
    (PPMProgN.cwidthN (exactShorPPMFrameN k bits N a ainv anc)) 0 (fun _ => false)

/-- **THE ANNOTATED PROGRAM'S SUCCESS PROBABILITY** — accepting weight over total weight, both sides
computed from `progDenoteN … (exactShorPPMFrameN …)`. -/
noncomputable def frameSuccessProbN (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  frameAcceptWeightN a ainv r N bits k anc ψ / frameTotalWeightN k bits N a ainv anc ψ

theorem frameAcceptWeightN_eq (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameAcceptWeightN a ainv r N bits k anc ψ
      = FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
          (framedOracleGate k bits N a ainv) ψ := by
  show sumSlots (fun ω => _ * frameBornWeightN k bits N a ainv anc ψ ω) _ 0 _ = _
  simp only [frameBornWeightN_eq]
  rfl

theorem frameTotalWeightN_eq (k bits N a ainv anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameTotalWeightN k bits N a ainv anc ψ
      = bornTotalPPM (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
          (exactShorPPMFrame k bits N a ainv anc)
          (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ) := by
  show sumSlots (frameBornWeightN k bits N a ainv anc ψ)
      (PPMProgN.cwidthN (exactShorPPMFrameN k bits N a ainv anc)) 0 (fun _ => false)
    = sumSlots (bornWeightPPM (ppmWidth (famWidth k bits N a ainv) k
          (framedOracleGate k bits N a ainv)) (exactShorPPMFrame k bits N a ainv anc)
        (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ))
      (PPMProg.cwidth (exactShorPPMFrame k bits N a ainv anc)) 0 (fun _ => false)
  rw [cwidthN_exactShorPPMFrameN]
  congr 1
  funext ω
  exact frameBornWeightN_eq k bits N a ainv anc ψ ω

/-- **THE TWO PROBABILITIES ARE THE SAME NUMBER.**  So `frameSuccessProbN` is not a new quantity
that happens to agree: it is `FixedBridgeProof.frameSuccessProb` with the annotated program's own
branch operators in place of the un-annotated one's. -/
theorem frameSuccessProbN_eq (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameSuccessProbN a ainv r N bits k anc ψ = frameSuccessProb a ainv r N bits k anc ψ := by
  show frameAcceptWeightN a ainv r N bits k anc ψ / frameTotalWeightN k bits N a ainv anc ψ = _
  rw [frameAcceptWeightN_eq, frameTotalWeightN_eq]
  rfl

/-- **★★★★★ THE SUCCESS BOUND OF THE ANNOTATED PROGRAM, UNCONDITIONALLY IN THE BRIDGE.**

`FixedBridgeProof.frameSuccessProb_ge_kappa` restated with `exactShorPPMFrameN` visibly the
subject: the numerator is the accepting Born weight of `progDenoteN … (exactShorPPMFrameN …)`, the
denominator its total Born weight over its own `cwidthN` branches, and the ratio is
`≥ κ / (log₂ N)⁴`.

Hypotheses are `FixedBridgeProof`'s, unchanged (non-vacuity witness: `witness15_hypotheses_hold`,
at odd `N = 15`).  ⚠ The input is `FamInputStateRev.famInitStateRev` — see §3: that state's ancilla
half is exactly `ancAmpsOfProg (exactShorPPMFrameN …)`. -/
theorem frameSuccessProbN_ge_kappa (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    frameSuccessProbN a ainv r N bits k anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [frameSuccessProbN_eq]
  exact FormalRV.Descent.FixedBridgeProof.frameSuccessProb_ge_kappa a ainv r N bits k anc hbits
    hN_pos hN hN2 h_basic_r h_sizing h_inv

/-! ## §5. ★★★★ THE MAGIC LEDGER OF THE SAME OBJECT.

`Resource.countMagicT` counts `useT` markers, i.e. genuine `|T⟩` states, one per rotation of depth
`≥ 3` — a TRUE T-count, and for that very reason an UNDER-COUNT of magic consumption: a depth-`e`
rotation with `e ≥ 4` also consumes one state at each of the depths `e, e−1, …, 4`, and those are
provably not T states (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`).  `countMagicN ⟨d⟩`
reads every one of them off `exactShorPPMFrameN` — the SAME program §4 prices semantically. -/

/-- **WHAT THE OLD IR CAN CARRY, AT ANY ANGLE.**  `ofPPMStmt` produces a `useMagic` only from a
`useT`, and only at `⟨3⟩`, so no embedded `PPMProg` can report more magic at any angle than its own
`Resource.countMagicT`.  (Reusable; §5's sweep lemma is the `countMagicT = 0` instance.) -/
theorem countMagicN_map_le (α : RAngleN) :
    ∀ (p : PPMProg), countMagicN α (p.map ofPPMStmt) ≤ countMagicT p
  | []      => Nat.le_refl 0
  | s :: t => by
      show countMagicS α (ofPPMStmt s) + countMagicN α (t.map ofPPMStmt)
          ≤ Resource.countMagicTS s + countMagicT t
      have ht := countMagicN_map_le α t
      have hs : countMagicS α (ofPPMStmt s) ≤ Resource.countMagicTS s := by
        cases s with
        | useT q =>
            show (if (⟨3⟩ : RAngleN) = α then 1 else 0) ≤ 1
            by_cases h : (⟨3⟩ : RAngleN) = α
            · rw [if_pos h]
            · rw [if_neg h]; omega
        | _ => exact Nat.zero_le _
      omega

/-- The embedded measure sweep consumes no magic at ANY angle: measurement is free
(`Prims.measurePhasePPM_magicT`). -/
theorem countMagicN_sweep (α : RAngleN) (anc s m : Nat) :
    countMagicN α ((Prims.measurePhasePPM anc s m).map ofPPMStmt) = 0 := by
  have h := countMagicN_map_le α (Prims.measurePhasePPM anc s m)
  rw [Prims.measurePhasePPM_magicT] at h
  omega

/-- **★★★ THE PER-DEPTH MAGIC LEDGER OF THE REAL SHOR PROGRAM, IN CLOSED FORM.**  At every depth
`d`, parametric in `(k, bits, N, a, ainv, anc)`: the count is a `countP` over the program's own
rotation list.  ⚠ A ledger of consumed STATES, not a price. -/
theorem countMagicN_exactShorPPMFrameN (d k bits N a ainv anc : Nat) :
    countMagicN ⟨d⟩ (exactShorPPMFrameN k bits N a ainv anc)
      = (frameQpeRots k bits N a ainv).countP (fun r => decide ((r.angle.exp = 2 ∧ d = 2)
          ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp))) := by
  show countMagicN ⟨d⟩ (lowerFlatNM (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv)
      ++ (Prims.measurePhasePPM anc (frameSlotBase k bits N a ainv) (k + 1)).map ofPPMStmt) = _
  rw [countMagicN_append, countMagicN_lowerFlatNM, countMagicN_sweep, Nat.add_zero]

/-- The T-column of the un-annotated program, for reference — `ExactShorPPM.exactShorPPM_magicT` at
the frame parameters. -/
theorem countMagicT_exactShorPPMFrame (k bits N a ainv anc : Nat) :
    countMagicT (exactShorPPMFrame k bits N a ainv anc)
      = (frameQpeRots k bits N a ainv).countP (fun r => decide (3 ≤ r.angle.exp)) :=
  exactShorPPM_magicT (famWidth k bits N a ainv) k (k + 1) anc (framedOracleGate k bits N a ainv)

/-- **THE SHARED `Resource/` API IS RECOVERED EXACTLY AT DEPTH 3.**  The annotated program's
`⟨3⟩`-count IS `Resource.countMagicT` of the un-annotated program — `Resource/PPMCount.lean` is not
replaced, it is the `d = 3` slice of this ledger. -/
theorem countMagicN_three_exactShorPPMFrameN (k bits N a ainv anc : Nat) :
    countMagicN ⟨3⟩ (exactShorPPMFrameN k bits N a ainv anc)
      = countMagicT (exactShorPPMFrame k bits N a ainv anc) := by
  rw [countMagicN_exactShorPPMFrameN, countMagicT_exactShorPPMFrame]
  have hp : (fun r : RotN => decide ((r.angle.exp = 2 ∧ (3 : Nat) = 2)
        ∨ (3 ≤ r.angle.exp ∧ 3 ≤ (3 : Nat) ∧ (3 : Nat) ≤ r.angle.exp)))
      = (fun r : RotN => decide (3 ≤ r.angle.exp)) := by
    funext r
    by_cases h : 3 ≤ r.angle.exp
    · rw [decide_eq_true (by omega : (r.angle.exp = 2 ∧ (3 : Nat) = 2)
            ∨ (3 ≤ r.angle.exp ∧ 3 ≤ (3 : Nat) ∧ (3 : Nat) ≤ r.angle.exp)),
        decide_eq_true h]
    · rw [decide_eq_false (by omega : ¬ ((r.angle.exp = 2 ∧ (3 : Nat) = 2)
            ∨ (3 ≤ r.angle.exp ∧ 3 ≤ (3 : Nat) ∧ (3 : Nat) ≤ r.angle.exp))),
        decide_eq_false h]
  rw [hp]

/-! ### §5.1 The TOTAL, and the undercount as a number.

`magicMarkCount` counts every `useMagic` marker regardless of angle — the total number of one-qubit
magic states the program consumes.  `countMagicN_le_magicMarkCount` is the link: each per-depth count
is a part of it. -/

/-- Magic markers of one statement, angle-blind. -/
def magicMarkS : PPMStmtN → Nat
  | .useMagic .. => 1
  | _            => 0

/-- **THE TOTAL ONE-QUBIT MAGIC COUNT** of an annotated program, over all angles.  `useZero` (the
cascade's `|0⟩` skip flag) is NOT magic and is not counted; `useCCZ` is a different KIND of resource
and is `PPMProgN.countMagicCCZN`'s business. -/
def magicMarkCount : PPMProgN → Nat
  | []      => 0
  | st :: p => magicMarkS st + magicMarkCount p

theorem magicMarkCount_append (p q : PPMProgN) :
    magicMarkCount (p ++ q) = magicMarkCount p + magicMarkCount q := by
  induction p with
  | nil => simp [magicMarkCount]
  | cons st t ih =>
      show magicMarkS st + magicMarkCount (t ++ q) = _
      rw [ih]
      show _ = magicMarkS st + magicMarkCount t + magicMarkCount q
      omega

/-- **THE LINK.**  Every per-depth count is part of the total, so `magicMarkCount` is the ledger the
per-depth ones decompose. -/
theorem countMagicN_le_magicMarkCount (α : RAngleN) :
    ∀ (p : PPMProgN), countMagicN α p ≤ magicMarkCount p
  | []      => Nat.le_refl 0
  | st :: p => by
      show countMagicS α st + countMagicN α p ≤ magicMarkS st + magicMarkCount p
      have h := countMagicN_le_magicMarkCount α p
      have hs : countMagicS α st ≤ magicMarkS st := by
        cases st with
        | useMagic neg β q =>
            show (if β = α then 1 else 0) ≤ 1
            by_cases hb : β = α
            · rw [if_pos hb]
            · rw [if_neg hb]; omega
        | _ => exact Nat.zero_le _
      omega

theorem magicMarkCount_eraseMarks (p : PPMProgN) : magicMarkCount (eraseMarks p) = 0 := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      by_cases h : isMark st = true
      · rw [show eraseMarks (st :: t) = eraseMarks t from by simp [eraseMarks, h]]
        exact ih
      · simp only [Bool.not_eq_true] at h
        rw [show eraseMarks (st :: t) = st :: eraseMarks t from by simp [eraseMarks, h]]
        show magicMarkS st + magicMarkCount (eraseMarks t) = 0
        rw [ih, show magicMarkS st = 0 from by cases st <;> first | rfl | simp [isMark] at h]

theorem magicMarkCount_map (p : PPMProg) : magicMarkCount (p.map ofPPMStmt) = countMagicT p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      show magicMarkS (ofPPMStmt s) + magicMarkCount (t.map ofPPMStmt) = _
      rw [ih]
      show _ = Resource.countMagicTS s + countMagicT t
      cases s <;> rfl

/-- **THE PER-ROTATION TOTAL.**  A depth-`e` rotation consumes `1` state at each depth `3 … e` plus,
at `e = 2`, the single `|Y⟩`: `0` at `e ≤ 1`, `1` at `e = 2`, `1` at `e = 3`, `e − 2` at `e ≥ 4`. -/
def perRotMagic (e : Nat) : Nat := (if 3 ≤ e then 1 else 0) + (e - 3) + (if e = 2 then 1 else 0)

theorem magicMarkCount_magicMarksT (neg : Bool) :
    ∀ (j q : Nat), magicMarkCount (magicMarksT neg j q) = j
  | 0,       _ => rfl
  | (j + 1), q => by
      show magicMarkS (PPMStmtN.useMagic neg ⟨j + 3⟩ q) + magicMarkCount (magicMarksT neg j (q + 1))
          = j + 1
      rw [magicMarkCount_magicMarksT neg j (q + 1)]
      show 1 + j = j + 1
      omega

theorem magicMarkCount_magicMarks (neg : Bool) (e a : Nat) :
    magicMarkCount (magicMarks neg e a) = perRotMagic e := by
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | (k + 4) =>
      show magicMarkS (PPMStmtN.useZero a) + magicMarkCount (magicMarksT neg (k + 2) (a + 1))
          = perRotMagic (k + 4)
      rw [magicMarkCount_magicMarksT neg (k + 2) (a + 1)]
      show 0 + (k + 2) = (if 3 ≤ k + 4 then 1 else 0) + (k + 4 - 3) + (if k + 4 = 2 then 1 else 0)
      rw [if_pos (by omega), if_neg (by omega)]
      omega

theorem magicMarkCount_lowerRotNM (a c : Nat) (r : RotN) :
    magicMarkCount (lowerRotNM a c r) = perRotMagic r.angle.exp := by
  show magicMarkCount (magicMarks r.neg r.angle.exp a ++ eraseMarks _) = _
  rw [magicMarkCount_append, magicMarkCount_magicMarks, magicMarkCount_eraseMarks, Nat.add_zero]

theorem magicMarkCount_lowerFlatNM (a c : Nat) :
    ∀ (rs : List RotN),
      magicMarkCount (lowerFlatNM a c rs) = (rs.map (fun r => perRotMagic r.angle.exp)).sum
  | []      => rfl
  | r :: rs => by
      show magicMarkCount (lowerRotNM a c r
          ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [magicMarkCount_append, magicMarkCount_lowerRotNM,
        magicMarkCount_lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs]
      rfl

/-- The per-rotation total, split into the three columns: the ONE T state per depth-`≥ 3` rotation
(what `Resource.countMagicT` sees), the `ExactShorPPM.deepMagicCount` states at depths `4 … e` (what
it does NOT see), and the `|Y⟩` of each depth-`2` rotation (which it also does not see). -/
theorem sum_perRotMagic :
    ∀ (rs : List RotN),
      (rs.map (fun r => perRotMagic r.angle.exp)).sum
        = rs.countP (fun r => decide (3 ≤ r.angle.exp))
          + deepMagicCount rs
          + rs.countP (fun r => decide (r.angle.exp = 2))
  | []      => rfl
  | r :: rs => by
      have ih := sum_perRotMagic rs
      simp only [List.map_cons, List.sum_cons, List.countP_cons, deepMagicCount, perRotMagic,
        decide_eq_true_eq] at ih ⊢
      split_ifs <;> omega

/-- **★★★ THE TOTAL MAGIC BILL OF THE REAL SHOR PROGRAM**, parametric and in closed form. -/
theorem magicMarkCount_exactShorPPMFrameN (k bits N a ainv anc : Nat) :
    magicMarkCount (exactShorPPMFrameN k bits N a ainv anc)
      = ((frameQpeRots k bits N a ainv).map (fun r => perRotMagic r.angle.exp)).sum := by
  show magicMarkCount (lowerFlatNM (famWidth k bits N a ainv) 0 (frameQpeRots k bits N a ainv)
      ++ (Prims.measurePhasePPM anc (frameSlotBase k bits N a ainv) (k + 1)).map ofPPMStmt) = _
  rw [magicMarkCount_append, magicMarkCount_lowerFlatNM, magicMarkCount_map,
    Prims.measurePhasePPM_magicT, Nat.add_zero]

/-- **★★★★ THE UNDERCOUNT, QUANTIFIED.**  The annotated program's total magic consumption is
`Resource.countMagicT (exactShorPPMFrame …)` PLUS exactly two further columns, both invisible to the
T-count: `deepMagicCount` (the depth-`4 … e` states of every deep rotation) and one `|Y⟩` per
depth-`2` rotation.  Unconditional, at every parameter. -/
theorem magicMarkCount_exactShorPPMFrameN_deficit (k bits N a ainv anc : Nat) :
    magicMarkCount (exactShorPPMFrameN k bits N a ainv anc)
      = countMagicT (exactShorPPMFrame k bits N a ainv anc)
        + deepMagicCount (frameQpeRots k bits N a ainv)
        + (frameQpeRots k bits N a ainv).countP (fun r => decide (r.angle.exp = 2)) := by
  rw [magicMarkCount_exactShorPPMFrameN, sum_perRotMagic, countMagicT_exactShorPPMFrame]

/-! ### §5.2 The undercount is STRICT — and not vacuously so. -/

/-- A list whose `magicDepth` reaches `4` HAS a depth-`≥ 4` rotation.  (Reusable; the converse
direction `AngleDepth.le_magicDepth_of_mem` was already there.) -/
theorem exists_deep_of_four_le_magicDepth {rs : List RotN} (h : 4 ≤ magicDepth rs) :
    ∃ r ∈ rs, 4 ≤ r.angle.exp := by
  by_contra hc
  have hle : magicDepth rs ≤ 3 := (magicDepth_le_iff rs 3).mpr (fun r hr => by
    by_contra hr4
    exact hc ⟨r, hr, by omega⟩)
  omega

/-- **THE FRAME PROGRAM'S ROTATION LIST IS DEEP** whenever there are at least three phase wires:
its stage 3 is `ExactQFTInPPM.exactIQFTRots (k+1)`, whose `magicDepth` is `k+2`. -/
theorem four_le_magicDepth_frameQpeRots (k bits N a ainv : Nat) (hk : 2 ≤ k) :
    4 ≤ magicDepth (frameQpeRots k bits N a ainv) := by
  have h1 : magicDepth (exactIQFTRots (k + 1)) = (k + 1) + 1 :=
    FormalRV.Descent.ExactQFTInPPM.exactIQFT_magicDepth (k + 1) (by omega)
  have h2 : magicDepth (exactIQFTRots (k + 1)) ≤ magicDepth (frameQpeRots k bits N a ainv) := by
    show _ ≤ magicDepth ((hLayerRots (k + 1)).map ofRot
      ++ ((gateRots (framedOracleGate k bits N a ainv)).map ofRot ++ exactIQFTRots (k + 1)))
    rw [magicDepth_append, magicDepth_append]
    omega
  omega

theorem deep_rotation_present (k bits N a ainv : Nat) (hk : 2 ≤ k) :
    ∃ r ∈ frameQpeRots k bits N a ainv, 4 ≤ r.angle.exp :=
  exists_deep_of_four_le_magicDepth (four_le_magicDepth_frameQpeRots k bits N a ainv hk)

/-- **★★★★★ `Resource.countMagicT` STRICTLY UNDER-COUNTS THE REAL SHOR PROGRAM.**
Unconditionally, for every `k ≥ 2` (three or more phase wires) and every `bits N a ainv anc`: the
program's own total magic consumption, read off `exactShorPPMFrameN`'s markers, is STRICTLY greater
than the `countMagicT` the un-annotated `PPMProg` is priced by.  The gap is
`magicMarkCount_exactShorPPMFrameN_deficit`'s two columns, and it is nonzero because stage 3 has a
depth-`≥ 4` rotation.  This is the audit's finding (ii), turned into a theorem. -/
theorem countMagicT_strictly_undercounts (k bits N a ainv anc : Nat) (hk : 2 ≤ k) :
    countMagicT (exactShorPPMFrame k bits N a ainv anc)
      < magicMarkCount (exactShorPPMFrameN k bits N a ainv anc) := by
  obtain ⟨r, hr, hdeep⟩ := deep_rotation_present k bits N a ainv hk
  have hpos : 0 < deepMagicCount (frameQpeRots k bits N a ainv) :=
    deepMagicCount_pos_of_mem hr (by
      show FormalRV.Descent.DepthPrice.isDeep r = true
      simp only [FormalRV.Descent.DepthPrice.isDeep, decide_eq_true_eq]
      exact hdeep)
  rw [magicMarkCount_exactShorPPMFrameN_deficit]
  omega

/-- **THE NON-`T` STATES, LOCATED BY DEPTH.**  At every depth `d` with `4 ≤ d ≤ e` for some rotation
of the program's list, the program's `⟨d⟩`-ledger is nonzero — while `countMagicT` reports these
rotations once in total, at depth `3`.  ⚠ These are states at angle `π/2^d`; nothing here produces
or prices them (`LowerRotN.deepMagicDepths`, undischarged). -/
theorem countMagicN_deep_pos (d k bits N a ainv anc : Nat) (hd : 3 ≤ d)
    {r : RotN} (hr : r ∈ frameQpeRots k bits N a ainv) (hde : d ≤ r.angle.exp) :
    0 < countMagicN ⟨d⟩ (exactShorPPMFrameN k bits N a ainv anc) := by
  rw [countMagicN_exactShorPPMFrameN]
  exact List.countP_pos_iff.mpr ⟨r, hr, decide_eq_true (Or.inr ⟨by omega, hd, hde⟩)⟩

/-! ## §6. ★★★★★ THE MILESTONE — ONE OBJECT, BOTH READOUTS.

The acceptance criterion was: a single program object carrying the proved success bound AND a magic
ledger, with both sides depending on the SAME parameters.  §6.1 first pins the probability to the
program syntactically (`rfl`, so no reader takes it on trust), then §6.2 states the conjunction. -/

/-- **THE ANCHOR (`rfl`) — THE PROBABILITY IS THE PROGRAM'S OWN.**  `frameSuccessProbN` is, by
definition, the ratio of two `sumSlots` of `nrm2 ((progDenoteN … (exactShorPPMFrameN …)).mulVec …)`
over the annotated program's own `cwidthN` branches.  Stated so `exactShorPPMFrameN` appears in the
statement rather than behind three abbreviations. -/
theorem frameSuccessProbN_is_the_programs_own_ratio (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameSuccessProbN a ainv r N bits k anc ψ
      = sumSlots
            (fun ω => FormalRV.SQIRPort.r_found
                (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
                  (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1) r a N
              * nrm2 ((progDenoteN
                    (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                    ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec
                  (ppmInState (famWidth k bits N a ainv) k
                    (framedOracleGate k bits N a ainv) ψ)))
            (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1))
            0 (fun _ => false)
        / sumSlots
            (fun ω => nrm2 ((progDenoteN
                  (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                  ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec
                (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ)))
            (PPMProgN.cwidthN (exactShorPPMFrameN k bits N a ainv anc)) 0 (fun _ => false) := rfl

/-- **★★★★★ THE SUCCESS BOUND WITH THE ANNOTATED `PPMProgN` LITERALLY IN THE STATEMENT.** -/
theorem exactShorPPMFrameN_born_ratio_ge_kappa (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    sumSlots
          (fun ω => FormalRV.SQIRPort.r_found
              (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
                (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1) r a N
            * nrm2 ((progDenoteN
                  (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                  ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec
                (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
                  (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv))))
          (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1))
          0 (fun _ => false)
      / sumSlots
          (fun ω => nrm2 ((progDenoteN
                (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec
              (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
                (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv))))
          (PPMProgN.cwidthN (exactShorPPMFrameN k bits N a ainv anc)) 0 (fun _ => false)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [← frameSuccessProbN_is_the_programs_own_ratio]
  exact frameSuccessProbN_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2 h_basic_r h_sizing
    h_inv

/-! ### §6.2 The conjunction, on ONE object. -/

/-- **★★★★★ THE MILESTONE.**  For the SAME `exactShorPPMFrameN k bits N a ainv anc`:

1. its Born ratio — accepting weight over total weight, both `sumSlots` of `nrm2` of its OWN
   `progDenoteN` branch operators over its OWN `cwidthN` branches (conjunct 2 is the `rfl` anchor
   that makes conjunct 1 a statement about this program and no other) — is `≥ κ/(log₂ N)⁴`;
2. its per-depth magic ledger is the closed form of §5, at EVERY depth `d`;
3. that ledger's `d = 3` slice IS `Resource.countMagicT` of the un-annotated `PPMProg` — the shared
   `Resource/` API is recovered, not replaced;
4. and the un-annotated program's `countMagicT` is STRICTLY less than this program's total magic
   consumption, so the price the repo used to quote was an under-count.

Every conjunct is at the same `(k, bits, N, a, ainv, anc)`; conjunct 1's subject is the same term as
conjuncts 2–4's.  ⚠ Honest scope, §7: the markers do not enter the matrix (they determine the input
STATE), the deep counts are magic states at `π/2^d` whose production cost is UNDISCHARGED, and none
of this is a T-count or a lower bound. -/
theorem exactShorPPMFrameN_succeeds_and_prices (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (hk : 2 ≤ k)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    frameSuccessProbN a ainv r N bits k anc
          (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4
    ∧ frameSuccessProbN a ainv r N bits k anc
          (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
        = sumSlots
              (fun ω => FormalRV.SQIRPort.r_found
                  (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
                    (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1) r a N
                * nrm2 ((progDenoteN
                      (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                      ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec
                    (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
                      (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv))))
              (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
                + (k + 1)) 0 (fun _ => false)
          / sumSlots
              (fun ω => nrm2 ((progDenoteN
                    (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                    ω [] (exactShorPPMFrameN k bits N a ainv anc)).mulVec
                  (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
                    (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv))))
              (PPMProgN.cwidthN (exactShorPPMFrameN k bits N a ainv anc)) 0 (fun _ => false)
    ∧ (∀ d : Nat, countMagicN ⟨d⟩ (exactShorPPMFrameN k bits N a ainv anc)
        = (frameQpeRots k bits N a ainv).countP (fun r' => decide ((r'.angle.exp = 2 ∧ d = 2)
            ∨ (3 ≤ r'.angle.exp ∧ 3 ≤ d ∧ d ≤ r'.angle.exp))))
    ∧ countMagicN ⟨3⟩ (exactShorPPMFrameN k bits N a ainv anc)
        = countMagicT (exactShorPPMFrame k bits N a ainv anc)
    ∧ countMagicT (exactShorPPMFrame k bits N a ainv anc)
        < magicMarkCount (exactShorPPMFrameN k bits N a ainv anc) :=
  ⟨frameSuccessProbN_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2 h_basic_r h_sizing h_inv,
   frameSuccessProbN_is_the_programs_own_ratio a ainv r N bits k anc _,
   fun d => countMagicN_exactShorPPMFrameN d k bits N a ainv anc,
   countMagicN_three_exactShorPPMFrameN k bits N a ainv anc,
   countMagicT_strictly_undercounts k bits N a ainv anc hk⟩

/-! ### §6.3 ★ NON-VACUITY — the milestone's hypotheses are jointly satisfiable, at an ODD modulus.

`#verify_clean` cannot see vacuity, and this repo has shipped an axiom-clean capstone whose
hypotheses were jointly contradictory.  §6.3 therefore (i) minimises the hypotheses through
`FixedBridgeProof.frameSuccessProb_ge_kappa_minimal` (seven down to three, plus `2 ≤ k`) and
(ii) discharges ALL of them at `(a, ainv, r, N, bits, k) = (2, 8, 4, 15, 5, 7)` — `N = 15` ODD,
`k = 7` so `2 ≤ k` holds — giving a HYPOTHESIS-FREE statement carrying BOTH readouts. -/

/-- The success bound of the annotated program on `FixedBridgeProof`'s three minimal hypotheses. -/
theorem frameSuccessProbN_ge_kappa_minimal (a ainv r N bits k anc : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    frameSuccessProbN a ainv r N bits k anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [frameSuccessProbN_eq]
  exact FormalRV.Descent.FixedBridgeProof.frameSuccessProb_ge_kappa_minimal a ainv r N bits k anc
    h_basic_r hN2 h_inv

/-- The milestone on FOUR hypotheses: `FixedBridgeProof`'s three, plus `2 ≤ k` (which only the
strict-undercount conjunct needs — the other three conjuncts are unconditional). -/
theorem exactShorPPMFrameN_succeeds_and_prices_minimal (a ainv r N bits k anc : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) (hk : 2 ≤ k) :
    frameSuccessProbN a ainv r N bits k anc
          (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∀ d : Nat, countMagicN ⟨d⟩ (exactShorPPMFrameN k bits N a ainv anc)
        = (frameQpeRots k bits N a ainv).countP (fun r' => decide ((r'.angle.exp = 2 ∧ d = 2)
            ∨ (3 ≤ r'.angle.exp ∧ 3 ≤ d ∧ d ≤ r'.angle.exp))))
    ∧ countMagicN ⟨3⟩ (exactShorPPMFrameN k bits N a ainv anc)
        = countMagicT (exactShorPPMFrame k bits N a ainv anc)
    ∧ countMagicT (exactShorPPMFrame k bits N a ainv anc)
        < magicMarkCount (exactShorPPMFrameN k bits N a ainv anc) :=
  ⟨frameSuccessProbN_ge_kappa_minimal a ainv r N bits k anc h_basic_r hN2 h_inv,
   fun d => countMagicN_exactShorPPMFrameN d k bits N a ainv anc,
   countMagicN_three_exactShorPPMFrameN k bits N a ainv anc,
   countMagicT_strictly_undercounts k bits N a ainv anc hk⟩

/-- The four surviving hypotheses, exhibited as SIMULTANEOUSLY SATISFIABLE at the repo's own odd-`N`
witness. -/
theorem witness15_four_hypotheses :
    FormalRV.BQAlgo.BasicSettingRelaxed 2 4 15 (7 + 1) 5
    ∧ 2 * 15 ≤ 2 ^ 5
    ∧ 2 * 8 % 15 = 1
    ∧ 2 ≤ 7 :=
  ⟨(FormalRV.Descent.FixedBridgeProof.witness15_three_hypotheses).1, by norm_num,
   (FormalRV.Descent.FixedBridgeProof.witness15_three_hypotheses).2.2, by norm_num⟩

/-- **★★★★★ HYPOTHESIS-FREE, AT ODD `N = 15`, BOTH READOUTS OF THE SAME PROGRAM.**

At `(a, ainv, r, N, bits, k) = (2, 8, 4, 15, 5, 7)` and EVERY `anc`: the annotated program
`exactShorPPMFrameN 7 5 15 2 8 anc` meets the `κ/(log₂ N)⁴` bound computed from its own Born weights,
its depth-`3` magic ledger is exactly the `Resource.countMagicT` the un-annotated `PPMProg` is priced
by, and that price is STRICTLY below the program's total magic consumption.  No hypotheses. -/
theorem frameSuccessProbN_and_ledger_at_15 (anc : Nat) :
    frameSuccessProbN 2 8 4 15 5 7 anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 7 5 15 2 8)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4
    ∧ countMagicN ⟨3⟩ (exactShorPPMFrameN 7 5 15 2 8 anc)
        = countMagicT (exactShorPPMFrame 7 5 15 2 8 anc)
    ∧ countMagicT (exactShorPPMFrame 7 5 15 2 8 anc)
        < magicMarkCount (exactShorPPMFrameN 7 5 15 2 8 anc) :=
  ⟨frameSuccessProbN_ge_kappa_minimal 2 8 4 15 5 7 anc witness15_four_hypotheses.1 (by norm_num)
      witness15_four_hypotheses.2.2.1,
   countMagicN_three_exactShorPPMFrameN 7 5 15 2 8 anc,
   countMagicT_strictly_undercounts 7 5 15 2 8 anc (by norm_num)⟩

/-! ## §7. ★ HONEST SCOPE, AS THEOREMS.

The two limitations that must travel with every number above are stated, not just written in prose. -/

/-- **THE COUPLING RUNS THROUGH THE INPUT STATE, NOT THROUGH THE MATRIX.**  `PPMProgN`'s
`progDenoteN_marker_blind` is `rfl` — a marker denotes `1` — so the annotated program's branch
operator is *literally* the un-annotated program's (first conjunct).  What the markers determine is
the ancilla amplitude list the operator is applied to (second conjunct).  Any reading of §5's ledger
as "the matrix knows about magic" is wrong. -/
theorem markers_are_invisible_to_the_matrix (k bits N a ainv anc d : Nat) (ω : Nat → Bool)
    (outs : List Bool) :
    progDenoteN d ω outs (exactShorPPMFrameN k bits N a ainv anc)
        = progDenote d ω outs (exactShorPPMFrame k bits N a ainv anc)
    ∧ ancAmpsOfProg (exactShorPPMFrameN k bits N a ainv anc)
        = ancAmpsN (frameQpeRots k bits N a ainv) :=
  ⟨progDenoteN_exactShorPPMFrameN k bits N a ainv anc d ω outs,
   ancAmpsOfProg_exactShorPPMFrameN k bits N a ainv anc⟩

open FormalRV.Framework (BaseUCom uc_eval)
open FormalRV.Framework.CliffordTRotations (IsCliffordT)

/-- **THE DEEP STATES ARE NOT `T` STATES, AND THIS FILE DOES NOT PRICE THEM.**  At `k ≥ 3` the
undercount of §5.2 is strict AND the stage-3 unitary it comes from — the width-`k+1` inverse QFT — is
the semantics of NO exactly-Clifford+T circuit (`ExactShorPPM.exact_stage_is_exact_but_not_cliffordT`,
i.e. `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`).  So the excess magic cannot be
re-expressed as extra T states, and its production cost is the undischarged distillation obligation
`LowerRotN.deepMagicDepths` / `DepthPrice.SynthesisPrice`.  **No T-count follows from §5.** -/
theorem the_excess_is_not_T (k bits N a ainv anc : Nat) (hk : 3 ≤ k) :
    countMagicT (exactShorPPMFrame k bits N a ainv anc)
        < magicMarkCount (exactShorPPMFrameN k bits N a ainv anc)
    ∧ ¬ ∃ Q : BaseUCom (k + 1), IsCliffordT Q
          ∧ uc_eval Q = uc_eval (FormalRV.Framework.BaseUCom.QFTinv (k + 1) : BaseUCom (k + 1)) :=
  ⟨countMagicT_strictly_undercounts k bits N a ainv anc (by omega),
   (exact_stage_is_exact_but_not_cliffordT (k + 1) (by omega)).2⟩

/-! ## §8. GUARDS — the closed forms, RUN, with negative controls.

`exactShorPPMFrameN` itself is not `#guard`-able (its register is `famWidth`, the pessimistic
`ctrlAnc` fold), so the guards below run the SAME lemmas — `countMagicN_lowerFlatNM`,
`magicMarkCount_lowerFlatNM`, `sum_perRotMagic`, `eraseMarks_lowerFlatNM`, `countMagicN_sweep` — on a
three-rotation list containing one depth-`4`, one NEGATIVE-chirality depth-`3` and one depth-`2`
rotation.  Every band assertion is paired with a control on an adjacent band. -/

private def demoRots : List RotN :=
  [(⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩ : RotN),
   (⟨true, ⟨3⟩, [⟨1, PKind.z⟩]⟩ : RotN),
   (⟨false, ⟨2⟩, [⟨0, PKind.x⟩]⟩ : RotN)]

-- §8.1 the per-depth ledger: |Y⟩ at 2, TWO T states at 3 (the depth-4 cascade's terminal block and
-- the depth-3 rotation), ONE deep state at 4 — and NOTHING at 1 or 5 (the controls).
#guard countMagicN ⟨1⟩ (lowerFlatNM 4 0 demoRots) == 0
#guard countMagicN ⟨2⟩ (lowerFlatNM 4 0 demoRots) == 1
#guard countMagicN ⟨3⟩ (lowerFlatNM 4 0 demoRots) == 2
#guard countMagicN ⟨4⟩ (lowerFlatNM 4 0 demoRots) == 1
#guard countMagicN ⟨5⟩ (lowerFlatNM 4 0 demoRots) == 0

-- §8.2 the total, and the UNDERCOUNT: `countMagicT` says 2, the program consumes 4.
#guard magicMarkCount (lowerFlatNM 4 0 demoRots) == 4
#guard countMagicT (lowerFlatN 4 0 demoRots) == 2
#guard countMagicT (lowerFlatN 4 0 demoRots) < magicMarkCount (lowerFlatNM 4 0 demoRots)
-- control: the two numbers are NOT equal, i.e. the guard above is not measuring the same thing twice
#guard countMagicT (lowerFlatN 4 0 demoRots) != magicMarkCount (lowerFlatNM 4 0 demoRots)
-- the depth-3 slice, however, IS `countMagicT` exactly (`countMagicN_three_exactShorPPMFrameN`)
#guard countMagicN ⟨3⟩ (lowerFlatNM 4 0 demoRots) == countMagicT (lowerFlatN 4 0 demoRots)
-- and the per-depth slices sum to the total: 0 + 1 + 2 + 1 + 0 = 4
#guard [1, 2, 3, 4, 5].map (fun d => countMagicN ⟨d⟩ (lowerFlatNM 4 0 demoRots))
    == [0, 1, 2, 1, 0]

-- §8.3 `perRotMagic` and the three-column split of `sum_perRotMagic`.
#guard [0, 1, 2, 3, 4, 5, 6, 7, 8].map perRotMagic == [0, 0, 1, 1, 2, 3, 4, 5, 6]
#guard (demoRots.map (fun r => perRotMagic r.angle.exp)).sum == 4
#guard demoRots.countP (fun r => decide (3 ≤ r.angle.exp)) == 2
#guard deepMagicCount demoRots == 1
#guard demoRots.countP (fun r => decide (r.angle.exp = 2)) == 1
#guard (demoRots.map (fun r => perRotMagic r.angle.exp)).sum
    == demoRots.countP (fun r => decide (3 ≤ r.angle.exp)) + deepMagicCount demoRots
        + demoRots.countP (fun r => decide (r.angle.exp = 2))

-- §8.4 erasure: the annotated program and the embedded un-annotated one agree AFTER erasure…
#guard eraseMarks (lowerFlatNM 4 0 demoRots)
    == eraseMarks ((lowerFlatN 4 0 demoRots).map ofPPMStmt)
-- …and NOT before (control: the annotation is a real syntactic difference, not a no-op).
#guard lowerFlatNM 4 0 demoRots != (lowerFlatN 4 0 demoRots).map ofPPMStmt
-- FALSIFICATION: the `eraseMarks` on the RIGHT of `eraseMarks_exactShorPPMFrameN` is LOAD-BEARING —
-- the embedded un-annotated program is NOT already marker-free (its `useT`s become `useMagic`s).
#guard eraseMarks ((lowerFlatN 4 0 demoRots).map ofPPMStmt)
    != (lowerFlatN 4 0 demoRots).map ofPPMStmt
-- and it removes exactly the T markers `countMagicT` counts: 2 statements
#guard ((lowerFlatN 4 0 demoRots).map ofPPMStmt).length
    - (eraseMarks ((lowerFlatN 4 0 demoRots).map ofPPMStmt)).length
    == countMagicT (lowerFlatN 4 0 demoRots)
-- markers bind no classical slot, so the sweep base is unchanged
#guard PPMProgN.cwidthN (lowerFlatNM 4 0 demoRots) == PPMProg.cwidth (lowerFlatN 4 0 demoRots)

-- §8.5 the measure sweep is magic-free at EVERY angle (control: it is also non-empty).
#guard countMagicN ⟨3⟩ ((Prims.measurePhasePPM 0 0 5).map ofPPMStmt) == 0
#guard countMagicN ⟨4⟩ ((Prims.measurePhasePPM 0 0 5).map ofPPMStmt) == 0
#guard magicMarkCount ((Prims.measurePhasePPM 0 0 5).map ofPPMStmt) == 0
#guard PPMProgN.cwidthN ((Prims.measurePhasePPM 0 0 5).map ofPPMStmt) == 5

/-! ## §9. FALSIFICATION TESTS — RUN, then deleted.  Verbatim outcomes.

Two `example`s were added to this file, elaborated, and removed.

**TEST A — can the pre-existing capstone close §6.3's milestone on its own?**  Close
`frameSuccessProbN … ≥ κ/(log₂ 15)⁴ ∧ countMagicT (exactShorPPMFrame …) < magicMarkCount
(exactShorPPMFrameN …)` with `FixedBridgeProof.frameSuccessProb_at_15 anc` as the ENTIRE proof term:

    Type mismatch
      FixedBridgeProof.frameSuccessProb_at_15 anc
    has type
      frameSuccessProb 2 8 4 15 5 7 anc (…) ≥ SQIRPort.κ / ↑(Nat.log2 15) ^ 4
    but is expected to have type
      frameSuccessProbN 2 8 4 15 5 7 anc (…) ≥ SQIRPort.κ / ↑(Nat.log2 15) ^ 4 ∧
        countMagicT (exactShorPPMFrame 7 5 15 2 8 anc) < magicMarkCount (exactShorPPMFrameN …)

i.e. the existing result is about a different subject and carries no ledger — §6 is not a rewrapping
of it.

**TEST B — is `countMagicT_strictly_undercounts`'s `2 ≤ k` load-bearing, or is the strict inequality
free?**  Drop `hk` and try `rw [magicMarkCount_exactShorPPMFrameN_deficit]; omega`:

    omega could not prove the goal:
    a possible counterexample may satisfy the constraints
      d ≥ 0  c ≥ 0  c + d ≤ 0  b ≥ 0
    where b := countMagicT (exactShorPPMFrame …)
          c := deepMagicCount (frameQpeRots …)
          d := List.countP (fun r => decide (r.angle.exp = 2)) (frameQpeRots …)

i.e. without the depth-`≥ 4` witness the deficit could be `0`; the strictness genuinely comes from
`four_le_magicDepth_frameQpeRots`, not from the shape of the identity. -/

#verify_clean FormalRV.Descent.FrameProgN.exactShorPPMFrame_split
#verify_clean FormalRV.Descent.FrameProgN.frameSlotBase_eq
#verify_clean FormalRV.Descent.FrameProgN.exactShorPPMFrameN_split
#verify_clean FormalRV.Descent.FrameProgN.eraseMarks_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.progDenoteN_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.cwidthN_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.wfN_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.ancAmpsOfProg_sweep
#verify_clean FormalRV.Descent.FrameProgN.ancAmpsOfProg_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.ppmWidth_eq_ampsWidth_ancAmpsOfProg
#verify_clean FormalRV.Descent.FrameProgN.frameBornWeightN_eq
#verify_clean FormalRV.Descent.FrameProgN.frameAcceptWeightN_eq
#verify_clean FormalRV.Descent.FrameProgN.frameTotalWeightN_eq
#verify_clean FormalRV.Descent.FrameProgN.frameSuccessProbN_eq
#verify_clean FormalRV.Descent.FrameProgN.frameSuccessProbN_ge_kappa
#verify_clean FormalRV.Descent.FrameProgN.countMagicN_map_le
#verify_clean FormalRV.Descent.FrameProgN.countMagicN_sweep
#verify_clean FormalRV.Descent.FrameProgN.countMagicN_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.countMagicT_exactShorPPMFrame
#verify_clean FormalRV.Descent.FrameProgN.countMagicN_three_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_append
#verify_clean FormalRV.Descent.FrameProgN.countMagicN_le_magicMarkCount
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_eraseMarks
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_map
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_magicMarksT
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_magicMarks
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_lowerRotNM
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_lowerFlatNM
#verify_clean FormalRV.Descent.FrameProgN.sum_perRotMagic
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_exactShorPPMFrameN
#verify_clean FormalRV.Descent.FrameProgN.magicMarkCount_exactShorPPMFrameN_deficit
#verify_clean FormalRV.Descent.FrameProgN.exists_deep_of_four_le_magicDepth
#verify_clean FormalRV.Descent.FrameProgN.four_le_magicDepth_frameQpeRots
#verify_clean FormalRV.Descent.FrameProgN.deep_rotation_present
#verify_clean FormalRV.Descent.FrameProgN.countMagicT_strictly_undercounts
#verify_clean FormalRV.Descent.FrameProgN.countMagicN_deep_pos
#verify_clean FormalRV.Descent.FrameProgN.frameSuccessProbN_is_the_programs_own_ratio
#verify_clean FormalRV.Descent.FrameProgN.exactShorPPMFrameN_born_ratio_ge_kappa
#verify_clean FormalRV.Descent.FrameProgN.exactShorPPMFrameN_succeeds_and_prices
#verify_clean FormalRV.Descent.FrameProgN.frameSuccessProbN_ge_kappa_minimal
#verify_clean FormalRV.Descent.FrameProgN.exactShorPPMFrameN_succeeds_and_prices_minimal
#verify_clean FormalRV.Descent.FrameProgN.witness15_four_hypotheses
#verify_clean FormalRV.Descent.FrameProgN.frameSuccessProbN_and_ledger_at_15
#verify_clean FormalRV.Descent.FrameProgN.markers_are_invisible_to_the_matrix
#verify_clean FormalRV.Descent.FrameProgN.the_excess_is_not_T

end FormalRV.Descent.FrameProgN
