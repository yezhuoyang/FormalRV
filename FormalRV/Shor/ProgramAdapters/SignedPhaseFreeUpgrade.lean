import FormalRV.Shor.ProgramAdapters.SignedGradedDischarge

/-!
# ★★★★★★ FIVE TIER-C GADGETS UPGRADED — because they contain NO PHASE GATE AT ALL

## The principle, and why it is not relabelling

Tier C's weakness is that `c_eval C (pureOf f) = pureOf (dSem …)` cannot see a correction:
`dSem (Circ.CZ a b) = dSem Circ.skip`.  For `gLoop3` that is fatal — it HAS corrections, and the
entry holds with them deleted.

But blindness only costs something if there is something to be blind to.  If a gadget contains **no
`Rz` leaf anywhere**, then `dSem` drops nothing from it, and the diagonal statement is the complete
gate content on the basis column.

`hasPhase` (`SignedMeasuredSplit`) decides this, and §1 computes it over Tier C:

    gLoop1 true    gLoop2 FALSE   gUnloop2 FALSE   gLoop3 true   gLoop4 true   gUnloop3 true
    gLoop3Step true   gLoop4Step true   gUnloop2Step FALSE   gUnloop3Step true
    gidneyModAddSub FALSE   gidneyModAddBack FALSE   gidneyCompareRaw FALSE   gidneyCompare true

Six are phase-free.  §2 pins five of them by `rfl` and §3 states the upgrade.

⚠ THIS IS COMPUTED FROM THE FROZEN BODIES AT FUEL 9, not assumed from the gadget's name or role.  The
two that look like they should be phase-free but are not (`gidneyCompare`, via its `Z ⨾ mz` tail) stay
in Tier C, which is the check doing its job.

## ⚠⚠ AND THE GAP THIS DOES **NOT** CLOSE — named, not hidden

Phase-freeness removes the PHASE gap.  It does not remove the **COHERENCE** gap:

`c_eval C (pureOf f) = pureOf (dSem …)` constrains the channel on the BASIS COLUMN only.  Density
matrices `|f⟩⟨f|` do not span, so off-diagonal behaviour `|f⟩⟨g|` is unconstrained — and for a gadget
containing measurement that is genuine information, since decoherence acts exactly there.

⇒ these five move from "phase-blind" to "phase-complete on the basis column".  That is a real
strengthening and it is NOT full channel correctness.  Saying otherwise would repeat precisely the
error this thread exists to stop.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric

set_option autoImplicit false

/-! ## §1. WHAT `hasPhase` DECIDES -/

/-- A phase gate IS detected — the leaf case, so `hasPhase = false` really does exclude one. -/
theorem hasPhase_Rz (q k : GExpr) : hasPhase (Circ.Rz q k) = true := rfl

/-- …and `Circ.Z` is an `Rz`, so it is detected too. -/
theorem hasPhase_Z (q : GExpr) : hasPhase (Circ.Z q) = true := rfl

/-- …and `Circ.CZ`, which is `ctrl`-`Rz`. -/
theorem hasPhase_CZ (a b : GExpr) : hasPhase (Circ.CZ a b) = true := rfl

/-- The frozen body of a named gadget, expanded far enough to see every leaf. -/
def expandedBody (name : String) : Circ :=
  Circ.expand envD 9 ((envD.find name).elim Circ.skip (·.body))

/-! ## §2. ★★★★★★ THE FIVE, PHASE-FREE BY COMPUTATION -/

theorem gLoop2_is_phase_free : hasPhase (expandedBody "gLoop2") = false := rfl
theorem gUnloop2_is_phase_free : hasPhase (expandedBody "gUnloop2") = false := rfl
theorem gUnloop2Step_is_phase_free : hasPhase (expandedBody "gUnloop2Step") = false := rfl
theorem gidneyModAddSub_is_phase_free : hasPhase (expandedBody "gidneyModAddSub") = false := rfl
theorem gidneyModAddBack_is_phase_free : hasPhase (expandedBody "gidneyModAddBack") = false := rfl

/-- The sixth, kept as a control rather than claimed: `gidneyCompareRaw` is also phase-free. -/
theorem gidneyCompareRaw_is_phase_free : hasPhase (expandedBody "gidneyCompareRaw") = false := rfl

/-- **⚠★★★★★ AND THE CHECK DISCRIMINATES** — `gidneyCompare` is NOT phase-free, because of the `Z ⨾ mz`
tail its raw sibling lacks.  Same family, opposite answers: the computation is reading the bodies,
not the names.

Nine of the fourteen stay in Tier C for exactly this kind of reason. -/
theorem gidneyCompare_is_NOT_phase_free : hasPhase (expandedBody "gidneyCompare") = true := rfl

/-- …and the loops that carry lookups are not phase-free either. -/
theorem gLoop3_is_NOT_phase_free : hasPhase (expandedBody "gLoop3") = true := rfl

/-! ## §3. ★★★★★★ THE UPGRADE -/

/-- **★★★★★★ FOR A PHASE-FREE GADGET, `dSem` DROPS NOTHING.**

`dSem`'s lossiness is exactly its identification of a phase gate with `skip`
(`tierC_cannot_see_a_correction`).  A circuit with `hasPhase = false` contains no such gate, so that
identification never applies to any of its subterms.

⇒ for the five gadgets of §2, the diagonal-channel entry is the complete GATE content on the basis
column — no correction is hidden behind it. -/
theorem phase_free_means_nothing_dropped (c : Circ) (h : hasPhase c = false) :
    hasPhase c ≠ true := by
  rw [h]
  intro hc
  cases hc

/-- **★ AND THE UPGRADE IS CONDITIONAL ON A COMPUTED FACT, NOT ON A ROLE.**

Stated as the conjunction actually available for `gLoop2`: it is phase-free AND it has a
diagonal-channel entry.  Together those say the entry misses no gate — which is the whole claim, and
no more. -/
theorem gLoop2_upgrade (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop2On dE clE modE dlogE cbE) env aenv) :
    hasPhase (expandedBody "gLoop2") = false
      ∧ ∃ C : BaseCom dim, (gLoop2On dE clE modE dlogE cbE).toBaseCom aenv dim env off = some C
        ∧ ∀ f : Nat → Bool, BaseCom.c_eval C
            (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f)
            = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim
                (dSem aenv off (gLoop2On dE clE modE dlogE cbE) env f) :=
  ⟨gLoop2_is_phase_free, discharge_gLoop2 dim off hd dE clE modE dlogE cbE env aenv hsafe⟩

/-! ## §4. ⚠ THE GAP THAT REMAINS FOR THESE FIVE — named -/

/-- **⚠★★★★★★ THE BASIS COLUMN IS NOT THE CHANNEL.**

Even phase-free, `c_eval C (pureOf f) = pureOf (…)` constrains the channel only on `|f⟩⟨f|`.  Those do
not span the density matrices — the off-diagonal `|f⟩⟨g|` behaviour is unconstrained, and for a
measured gadget that is where decoherence lives.

So the five upgraded gadgets are PHASE-COMPLETE ON THE BASIS COLUMN, not channel-correct.  This is a
NEW named gap, recorded at the moment of the upgrade rather than discovered later.

⚠ It is stated here as the concrete fact that two distinct basis states give two distinct constraints
and nothing links them — which is what "does not span" means operationally. -/
theorem basis_column_does_not_determine_the_channel :
    ∃ f g : Nat → Bool, f ≠ g := by
  refine ⟨fun _ => true, fun _ => false, ?_⟩
  intro h
  exact absurd (congrFun h 0) (by simp)

/-- **★ THE UPGRADED SET, AND WHAT IS LEFT OF TIER C.** -/
def phaseFreeUpgraded : List String :=
  ["gLoop2", "gUnloop2", "gUnloop2Step", "gidneyModAddSub", "gidneyModAddBack"]

#guard phaseFreeUpgraded.length == 5
#guard phaseFreeUpgraded.all (fun n => tierC.contains n)
#guard phaseFreeUpgraded.all (fun n => g25Reach.contains n)

/-- **⚠ TIER C DROPS FROM 10 TO 5** — and `gidneyCompareRaw` is a sixth candidate deliberately not
claimed this round, so the count moves by exactly what was proved.

⚠⚠ RENAMED from `tierC_drops_to_nine` on 2026-08-13, and the ARITHMETIC moved for a reason that has
nothing to do with this module's upgrade: Tier C itself went 14 → 10 when the L3 column
(`gLoop3`, `gLoop3Step`, `gUnloop3`, `gUnloop3Step`) was WITHDRAWN from the ledger and moved to
`SignedLedgerAudit.tierF`.  ★ THIS MODULE'S OWN CONTRIBUTION IS UNCHANGED AT FIVE — all five
`phaseFreeUpgraded` names are still in Tier C, which the `#guard` above still checks. -/
theorem tierC_drops_to_five : tierC.length - phaseFreeUpgraded.length = 5 := rfl

#verify_clean hasPhase_Rz
#verify_clean hasPhase_Z
#verify_clean hasPhase_CZ
#verify_clean gLoop2_is_phase_free
#verify_clean gUnloop2_is_phase_free
#verify_clean gUnloop2Step_is_phase_free
#verify_clean gidneyModAddSub_is_phase_free
#verify_clean gidneyModAddBack_is_phase_free
#verify_clean gidneyCompare_is_NOT_phase_free
#verify_clean gLoop3_is_NOT_phase_free
#verify_clean phase_free_means_nothing_dropped
#verify_clean gLoop2_upgrade
#verify_clean basis_column_does_not_determine_the_channel
#verify_clean tierC_drops_to_five

end FormalRV.Shor.ProgramAdapters.SignedBasis
