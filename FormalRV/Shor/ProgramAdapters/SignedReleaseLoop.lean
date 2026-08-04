import FormalRV.Shor.ProgramAdapters.SignedBranch

/-!
# ★★★★★★ THE MEASURED-CLASS TEMPLATE — one statement for a whole release sweep

29 of the 41 reachable gadgets contain a measurement (measured over `envD`; see `SignedBranch`'s
header).  They are one class, so they get one template, not twenty-nine proofs.

## The pattern, applied twice

`SignedReleaseKraus` gives the two release branches separately.  They differ ONLY in `sg` — same
scale `√2/2`, same permutation `f[j := 0]` — so §1 collapses them into a SINGLE statement indexed by
the outcome bit:

    releaseOp dim j b   = if b then kMinus dim j else kPlus dim j
    branchAction_release :  BranchAction (releaseOp dim j b) relAmp ⟨fun f => b && f j, f[j := 0]⟩

One theorem where there were two, and the `b && f j` is literally Gidney's kickback: nothing when
the outcome is `+`, the flag when it is `−`.

Then §2 folds it with `branchAction_foldl` — already proved, not re-proved — so an ENTIRE descending
release sweep, per outcome record, is ONE `BranchAction`.  That covers `mxDescending`, `mzDescending`
and the three `gidneyMeas*Rev` leaves at once, because they are all the same sweep at different
wires.

## What the template leaves as the per-gadget obligation

Exactly one thing, and it is the same one every time:

    ∀ k ∈ l,  (bs k && f (jf k)) = false     -- after the vent has been discharged

i.e. the vent equation of `SignedRelease`.  So the 29 gadgets do not have 29 different obligations;
they have ONE obligation instantiated 29 times, and discharging it is the single remaining phase
question in the paper (its optimization #4).
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. THE TWO BRANCHES, COLLAPSED INTO ONE -/

/-- The release operator at wire `j` on outcome `b`.  `false` is the `+` branch, `true` the `−`. -/
noncomputable def releaseOp (dim j : Nat) (b : Bool) : Square dim :=
  if b then FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j
  else FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kPlus dim j

/-- The signed map of a release cell: reset the wire, and kick back the flag IF the outcome was `−`. -/
def releaseMap (j : Nat) (b : Bool) : SMap :=
  ⟨fun f => b && f j, fun f => update f j false⟩

/-- **★★★★★★ ONE STATEMENT FOR BOTH RELEASE BRANCHES.**

`b && f j` is Gidney's measurement-based-uncomputation kickback: nothing on the `+` outcome, the
flag on the `−` outcome.  Replaces the two separate lemmas of `SignedReleaseKraus` at every use. -/
theorem branchAction_release (dim j : Nat) (hj : j < dim) (b : Bool) :
    BranchAction (releaseOp dim j b) relAmp (releaseMap j b) := by
  cases b
  · simpa [releaseOp, releaseMap] using branchAction_kPlus dim j hj
  · simpa [releaseOp, releaseMap] using branchAction_kMinus dim j hj

/-- The identity is the unit of `BranchAction`, which is what a fold needs as its base. -/
theorem branchAction_one (dim : Nat) : BranchAction (1 : Square dim) 1 SMap.id := by
  intro f
  rw [Matrix.one_mul]
  simp [SMap.id, sgn]

/-! ## §2. ★★★★★ THE WHOLE SWEEP, PER OUTCOME RECORD

`branchAction_foldl` is reused verbatim from `SignedBranch`; nothing about folding is re-proved. -/

/-- **A DESCENDING RELEASE SWEEP IS ONE `BranchAction`.**

`jf k` is the wire released at step `k` and `bs k` its measurement outcome.  The scale is `√2/2` per
cell — a global factor, so it can never be a relative phase — and the sign is the XOR of the
per-cell kickbacks along the running state.

⇒ `mxDescending`, `mzDescending`, `gidneyMeasFirstRev`, `gidneyMeasInteriorRev`,
`gidneyMeasLastRev` are all this theorem at different `jf`. -/
theorem branchAction_release_sweep (dim : Nat) (jf : Nat → Nat) (hj : ∀ k, jf k < dim)
    (bs : Nat → Bool) (l : List Nat) :
    BranchAction (l.foldl (fun a k => releaseOp dim (jf k) (bs k) * a) (1 : Square dim))
      (l.foldl (fun t k => t * relAmp) 1)
      (l.foldl (fun a k => a.comp (releaseMap (jf k) (bs k))) SMap.id) :=
  branchAction_foldl (fun k => releaseOp dim (jf k) (bs k)) (fun _ => relAmp)
    (fun k => releaseMap (jf k) (bs k))
    (fun k => branchAction_release dim (jf k) (hj k) (bs k)) l _ _ _ (branchAction_one dim)

/-! ## §3. THE ONE REMAINING OBLIGATION, STATED ONCE FOR ALL 29

Phase-cleanliness of a sweep is per-cell cleanliness at the running state.  §3 gives the case that
needs no vent at all — every outcome was `+` — and names the general one. -/

/-- If every measurement returned `+`, a sweep contributes NO sign: there is nothing to vent.

⚠ This is NOT the general case and must not be quoted as it: the outcomes are random, and the paper's
whole optimization #4 exists to handle `bs k = true`.  It is here as the base case of the induction
and as a sanity check that the template's sign really does vanish when it should. -/
theorem releaseMap_sg_false_of_plus (j : Nat) (f : Nat → Bool) :
    (releaseMap j false).sg f = false := rfl

/-- The sweep's sign vanishes when every outcome is `+`. -/
theorem sweep_phaseClean_of_all_plus (jf : Nat → Nat) (f : Nat → Bool) (l : List Nat) :
    (l.foldl (fun a k => a.comp (releaseMap (jf k) false)) SMap.id).sg f = false :=
  foldl_comp_sg_false_of_cells (fun k => releaseMap (jf k) false)
    (fun _ _ => rfl) l SMap.id f rfl

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — a `−` outcome DOES produce a sign.**

At a single-cell sweep with outcome `−` on a set wire, the accumulated sign is `true`.  Together with
`sweep_phaseClean_of_all_plus` this attributes the sign to the OUTCOME and to nothing else: same
wire, same template, opposite answers according to `bs` alone.  So §3 is not vacuously true and the
vent obligation is real. -/
theorem sweep_sign_fires_on_minus (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (([0] : List Nat).foldl (fun a _ => a.comp (releaseMap j true)) SMap.id).sg f = true := by
  simpa [SMap.comp, SMap.id, releaseMap] using hf

/-- NON-VACUITY of §1: the two outcomes really are different maps — the template has not collapsed
them into one by accident. -/
theorem releaseMap_branches_differ (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (releaseMap j false).sg f ≠ (releaseMap j true).sg f := by
  simp [releaseMap, hf]

#verify_clean branchAction_release
#verify_clean branchAction_one
#verify_clean branchAction_release_sweep
#verify_clean releaseMap_sg_false_of_plus
#verify_clean sweep_phaseClean_of_all_plus
#verify_clean sweep_sign_fires_on_minus
#verify_clean releaseMap_branches_differ

end FormalRV.Shor.ProgramAdapters.SignedBasis
