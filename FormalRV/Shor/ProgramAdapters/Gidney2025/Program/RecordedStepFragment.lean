/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Program.RecordedStepFragment
  ═════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE RETRACTION IS UNDONE AT THE STEP LEVEL.**

  `DensityParametric` §10b/§10c retracted `gLoop3StepOn_dFrag` and everything above it, and §13b
  retracted `gUnloop3StepOn_dFrag`, because `CircMzFragment.dFrag` refuses the two constructs the
  `gidneyCompare` repair introduced:

    * the RECORDED release   `H q ⨾ measure q rslot ⨾ cif rslot (X q)`      (slot ≠ wire), and
    * a BARE `Circ.measure q xslot` mid-chain                                (`gUnloop3Step`).

  Both are refusals of the LOWERING (`Circ.toBaseCom` discards the classical slot), not of the
  physics.  `RecordFragment.dFragR` is the record-aware guard on `CircBaseComFF.toBaseComFF`, and
  after §1b's `isMxRzAtS` arm it accepts BOTH shipped gadgets — ∀ ARGUMENT EXPRESSIONS.

  ## What made the ∀ form reachable

  `RecordFragment.dFrag_le_dFragR` : every ∀-layout `dFrag` lemma the adapter already proved
  transfers for free.  So only the two REFUSED constructs need new work, and each is one line.

  ⚠ WHAT IS **NOT** CLAIMED HERE: `dSafeR` at the real layout.  `dFragR` is the SYNTACTIC half of
  `dFragR_channel_dSemR`'s hypothesis; the wire conditions are a separate obligation (see §3).

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityParametric
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordFragment
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric
open FormalRV.Shor.ProgramAdapters.RecordFragment
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dFrag dFrag_seq_of dFrag_embed_iff dFrag_cif_iff)

set_option autoImplicit false

/-! ## §1. LIMB 6 — the recording add-back, ∀ layout

`modAddBackRecOn_shape` ends `… ⨾ H q ⨾ measure q rslot ⨾ cif rslot (X q)` with
`q = 3(bits+1)+2`, and `⨾` is `infixr`, so that tail IS `RecordedRelease.mxAtCell q rslotE`.
`dFragR_admits_the_cell` accepts it at EVERY slot — which is exactly what `dFrag`'s slot-vs-wire
comparison refused. -/

theorem modAddBackRecOn_dFragR (bitsE pE rslotE cbE : GExpr) :
    dFragR (modAddBackRecOn bitsE pE rslotE cbE) = true := by
  rw [modAddBackRecOn_shape]
  exact dFragR_seq_of rfl
    (dFragR_seq_of (dFrag_le_dFragR _ (condAddPNCOn_dFrag _ _ _ _))
      (dFragR_admits_the_cell _ _).1)

/-- ⚠★★★★ **THE IMPROVEMENT IS ATTRIBUTABLE TO THIS LIMB.**  Same term, two guards: `dFragR`
    accepts it ∀ layout, `dFrag` refuses it at the shipped record slot. -/
theorem modAddBackRecOn_dFragR_vs_dFrag :
    dFragR (modAddBackRecOn (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 120) (GExpr.lit 0)) = true
    ∧ dFrag (modAddBackRecOn (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 120) (GExpr.lit 0)) = false :=
  ⟨modAddBackRecOn_dFragR _ _ _ _, modAddBackRecOn_not_dFrag_at_lit⟩

/-! ## §2. ★★★★★★ THE PRIZE — both shipped step gadgets are in the record-aware fragment

∀ ARGUMENT EXPRESSIONS.  Not at literals; not `decide`; not `native_decide`.

★ Every limb but the recorded release and the bare `measure` comes through `dFrag_le_dFragR` from
the adapter's OWN ∀-layout `dFrag` lemmas, so this is not a re-derivation of the limb column. -/

theorem gLoop3StepOn_dFragR
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE rslotE cbE : GExpr) :
    dFragR (gLoop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE rslotE cbE)
      = true := by
  rw [gLoop3Step_factors]
  refine dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
    (dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
      (dFragR_seq_of (dFrag_le_dFragR _ (lookupOn_dFrag _ _ _ _ _ _ _))
        (dFragR_seq_of (dFrag_le_dFragR _ ?_)
          (dFragR_seq_of (dFrag_le_dFragR _ (mxSweepOn_dFrag _ _ _))
            (dFragR_seq_of ?_
              (dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
                (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))))))))
  · rw [dFrag_embed_iff]; exact modAddSubOn_dFrag _ _
  · exact modAddBackRecOn_dFragR _ _ _ _

/-- ★★★★★★ **AND THE UNLOOP TWIN.**  ⚠ MEASURED FIRST: `gUnloop3StepOn`'s new construct is a BARE
    `Circ.measure … xslot` mid-chain plus three `cif`s, and it needed NOTHING new — `dFragR` has had
    a `.measure` arm and a `.cif` arm since the module was written.  What it DID need is exactly the
    same `isMxRzAtS` arm: the gadget carries FOUR phase-fixup releases (inside `lookupPP`, the
    conditional `lookupPP` and `vent`), all with `dPhase` bodies, and every one of them refused
    `dFragR` before §1b. -/
theorem gUnloop3StepOn_dFragR
    (w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE rslotE xslotE cbE : GExpr) :
    dFragR (gUnloop3StepOn w3E ellE modE dlogE resE addrE ppE helpE jE kE tOffE ventE rslotE
        xslotE cbE) = true := by
  rw [gUnloop3Step_factors]
  refine dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
    (dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
      (dFragR_seq_of (dFrag_le_dFragR _ (lookupOn_dFrag _ _ _ _ _ _ _))
        (dFragR_seq_of (dFrag_le_dFragR _ ?_)
          (dFragR_seq_of (dFrag_le_dFragR _ (mxSweepOn_dFrag _ _ _))
            (dFragR_seq_of (dFrag_le_dFragR _ ?_)
              -- the two XOR `cif`s, the BARE `measure`, and the reset `cif`: all four are
              -- `dFragR`-leaves, and all four are OUT of `dFrag`'s reach at a symbolic slot.
              (dFragR_seq_of rfl
                (dFragR_seq_of rfl
                  (dFragR_seq_of rfl
                    (dFragR_seq_of rfl
                      (dFragR_seq_of (dFrag_le_dFragR _ ?_)
                        (dFragR_seq_of (dFrag_le_dFragR _ (ventOn_dFrag _ _ _ _ _ _ _ _))
                          (dFragR_seq_of (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))
                            (dFrag_le_dFragR _ (cxCascadeOn_dFrag _ _ _ _ _))))))))))))))
  · rw [dFrag_embed_iff]; exact modAddSubOn_dFrag _ _
  · rw [dFrag_embed_iff]; exact modAddBackOn_dFrag _ _ _
  · rw [dFrag_cif_iff]
    refine dFrag_seq_of rfl rfl rfl (lookupOn_dFrag _ _ _ _ _ _ _)
      (dFrag_seq_of rfl rfl rfl ?_ (mxSweepOn_dFrag _ _ _))
    rw [dFrag_embed_iff]; exact gidneyCompareOn_dFrag _ _

/-! ## §3. ⚠ WHAT IS STILL OPEN — stated, not hidden

`dFragR_channel_dSemR` needs `dFragR c = true` AND `dSafeR dim recBase off c env aenv`.  §2 closes
the first for both gadgets, ∀ layout.  The second is NOT closed here and its shape is now precise:

* every leaf bound is the `dSafe` bound the adapter already proves, EXCEPT
* `.measure q c` now also needs `recBase + c.eval < dim` — the RECORD wire must exist;
* `.cif c b` now bounds `recBase + c.eval`, not `off + c.eval`;
* each recognised release needs `off + q ≠ recBase + s` (`RecBandDisjoint` at that wire), and
* each PHASE-FIXUP release additionally needs `pSafe dim off P env aenv` for its fixup.

The last two are new obligations that no existing `dSafe` lemma implies, because `dSafe` has no
record band at all.  A `dSafeR` column therefore has to be built, not transferred. -/

/-- ⚠★★★★ **THE GUARD IS STILL A GUARD** — re-stated at the gadget level so §2 cannot be read as
    "`dFragR` accepts everything".  A bare `H`, a `call` and a `forRangeH` are all still refused. -/
theorem dFragR_still_refuses :
    dFragR (Circ.H (GExpr.lit 0)) = false
    ∧ dFragR (Circ.call "gLoop3Step" []) = false
    ∧ dFragR (Circ.forRangeH "i" (GExpr.lit 0) (GExpr.lit 4) Circ.skip) = false
    ∧ dFragR (Circ.seq (Circ.H (GExpr.lit 0)) (Circ.X (GExpr.lit 1))) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.modAddBackRecOn_dFragR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.modAddBackRecOn_dFragR_vs_dFrag
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gLoop3StepOn_dFragR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gUnloop3StepOn_dFragR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.dFragR_still_refuses

end FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment
