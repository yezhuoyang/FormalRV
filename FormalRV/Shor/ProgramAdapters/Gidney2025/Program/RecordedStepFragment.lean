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

  §3 then closes the WIRE half and lands the CHANNEL — but **at the shipped `cfg3` layout, not
  ∀ layout**.  ⚠ The asymmetry is deliberate and measured: `RecordFragment.recFree` (the side
  condition under which the adapter's ∀-layout `_dSafe` lemmas transfer to `dSafeR`) holds on only
  FOUR of `gLoop3Step`'s eight limbs — the `cxCascade`s.  `lookupPP`, `modAddSub`, `mxSweep` and
  `modAddBackRec` each carry a record and each falls outside it.  See §3's table.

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
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircBaseComFF (toBaseComFF)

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

/-! ## §3. ★★★★★★ THE WIRE HALF, AND THE CHANNEL — at the shipped `cfg3` layout

⚠ **THE FORM IS `cfg3`, NOT ∀-LAYOUT, AND THAT IS A MEASURED DECISION.**  `RecordFragment.recFree`
is the side condition under which the adapter's existing ∀-layout `_dSafe` lemmas transfer to
`dSafeR` (`RecordFragment.dSafe_le_dSafeR`).  Measured on `gLoop3Step`'s eight limbs:

| limb | gadget | `recFree` |
|---|---|---|
| 1,2,7,8 | `cxCascadeOn` | **true** — transfers |
| 3 | `lookupPP` | false — carries four phase-fixup releases |
| 4 | `modAddSubOn` | false — carries the measured-reverse releases |
| 5 | `mxSweepOn` | false — it IS a sweep of releases |
| 6 | `modAddBackRecOn` | false — it is the RECORDING limb |

⇒ FOUR of eight transfer for free; the other four need `dSafeR` built.  Rather than re-derive the
adapter's ~1000-line `_dSafe` column with a record band bolted on, §3 uses the REFLECTION
(`RecordFragment.dSafeRB_iff`) at the shipped layout.  ★ That is not `decide`: the `Bool → Prop`
bridge is an ordinary induction and the kernel evaluates a `Bool` program on closed data.

★ **THE LAYOUT.**  `cfg3` is `w3=3, ell=4, dlog=⟨0,9,3⟩, res=⟨25,6,3⟩, addr=⟨41,6,1⟩, pp=⟨47,64,1⟩,
help=⟨111,18,1⟩, j=2, k=0`, data footprint 129 — the literal tuple `gLoop3StepOn_not_dFrag_at_lit`
already pins.  The record band goes at `recBase = 200`, and the FF device is `dim = 324`.
⚠ 324 is not a round number chosen for comfort: it is the EXACT threshold (§4 refutes 323), and it
is `recBase + 124`, i.e. `recBase` plus one past the largest slot any release in the gadget uses. -/

/-- The shipped `cfg3` argument tuple, as literals. -/
def cfg3Args : List GExpr :=
  [GExpr.lit 3, GExpr.lit 4, GExpr.lit 13, GExpr.lit 0, GExpr.lit 25, GExpr.lit 41, GExpr.lit 47,
   GExpr.lit 111, GExpr.lit 2, GExpr.lit 0, GExpr.lit 0, GExpr.lit 120, GExpr.lit 0]

/-- `gLoop3Step` at `cfg3`. -/
def gLoop3StepAtCfg3 : Circ :=
  gLoop3StepOn (GExpr.lit 3) (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 0) (GExpr.lit 25)
    (GExpr.lit 41) (GExpr.lit 47) (GExpr.lit 111) (GExpr.lit 2) (GExpr.lit 0) (GExpr.lit 0)
    (GExpr.lit 120) (GExpr.lit 0)

/-- `gUnloop3Step` at `cfg3`, with the second record slot `xslot = 121` next to `rslot = 120`. -/
def gUnloop3StepAtCfg3 : Circ :=
  gUnloop3StepOn (GExpr.lit 3) (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 0) (GExpr.lit 25)
    (GExpr.lit 41) (GExpr.lit 47) (GExpr.lit 111) (GExpr.lit 2) (GExpr.lit 0) (GExpr.lit 0)
    (GExpr.lit 0) (GExpr.lit 120) (GExpr.lit 121) (GExpr.lit 0)

/-- ⚠ THE ALL-ONES LOOKUP TABLE.  Used so that EVERY table-driven `Circ.ite` inside `lookupPP` and
    `ventPhaseup` takes its ACTIVE branch.  A wire condition proved only at the all-zero table would
    be proved about a gadget whose conditionals all skip — exactly the vacuity `dSafe`'s `.ite` arm
    invites.  Both tables are discharged below; the all-ones one is the load-bearing instance. -/
def tbarOnes : ArrEnv := [("Tbar", fun _ => 18446744073709551615)]

/-! ### §3a. THE WIRE CONDITIONS -/

/-- ★★★★★ **`dSafeR` HOLDS ON THE SHIPPED STEP GADGET**, at `dim = 324`, `recBase = 200`, `off = 0`
    — at the all-ones table AND at the empty one. -/
theorem gLoop3StepAtCfg3_dSafeR :
    dSafeR 324 200 0 gLoop3StepAtCfg3 [] tbarOnes
    ∧ dSafeR 324 200 0 gLoop3StepAtCfg3 [] [] :=
  ⟨dSafeR_of_dSafeRB rfl, dSafeR_of_dSafeRB rfl⟩

theorem gUnloop3StepAtCfg3_dSafeR :
    dSafeR 324 200 0 gUnloop3StepAtCfg3 [] tbarOnes
    ∧ dSafeR 324 200 0 gUnloop3StepAtCfg3 [] [] :=
  ⟨dSafeR_of_dSafeRB rfl, dSafeR_of_dSafeRB rfl⟩

/-! ### §3b. ★★★★★★ THE PAYOFF — AN ACTUAL CHANNEL FOR THE SHIPPED STEP GADGET

This is what §10b/§10c of `DensityParametric` retracted.  It is back, at a concrete shipped layout
rather than ∀-layout, on the FEED-FORWARD rail where the classical record lives on wires.

★ WHAT IT SAYS: the frozen `gLoop3Step`, inlined at `cfg3`, LOWERS (`= some C`, not `none`), and the
lowered command's density action on EVERY basis input is exactly the record-aware distribution
`dSemR` predicts.  ⚠ `∀ f` — no clear-record hypothesis, no restriction on the input. -/

theorem gLoop3StepOn_channelR_at_cfg3 :
    ∃ C : BaseCom 324,
      toBaseComFF tbarOnes 324 200 gLoop3StepAtCfg3 [] 0 = some C
        ∧ ∀ f : Nat → Bool,
            c_eval C (pureOf 324 f) = rMass 324 (dSemR tbarOnes 200 0 gLoop3StepAtCfg3 [] f) :=
  dFragR_channel_dSemR 324 200 (by norm_num) gLoop3StepAtCfg3
    (gLoop3StepOn_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _) tbarOnes [] 0 gLoop3StepAtCfg3_dSafeR.1

/-- ★★★★★★ **AND THE UNLOOP TWIN**, same layout, same record band. -/
theorem gUnloop3StepOn_channelR_at_cfg3 :
    ∃ C : BaseCom 324,
      toBaseComFF tbarOnes 324 200 gUnloop3StepAtCfg3 [] 0 = some C
        ∧ ∀ f : Nat → Bool,
            c_eval C (pureOf 324 f) = rMass 324 (dSemR tbarOnes 200 0 gUnloop3StepAtCfg3 [] f) :=
  dFragR_channel_dSemR 324 200 (by norm_num) gUnloop3StepAtCfg3
    (gUnloop3StepOn_dFragR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) tbarOnes [] 0
    gUnloop3StepAtCfg3_dSafeR.1

/-! ## §4. ⚠★★★★★★ ANTI-VACUITY — the wire condition is SATISFIABLE **and** REFUTABLE

§3a exhibits satisfiability.  A wire condition that were merely satisfiable would still be worthless
if it were satisfied by everything, so both refutations are theorems here, obtained from
`not_dSafeR_of_dSafeRB` (the `.mpr` direction of the reflection) rather than from a failed proof. -/

/-- ⚠★★★★★ **REFUTATION 1 — ONE WIRE TOO SMALL.**  At `dim = 323` the record wire `200 + 123` that
    `mxSweep`'s last release writes does not exist, and `dSafeR` is FALSE.  So `324` is the exact
    threshold, not a convenient over-estimate. -/
theorem gLoop3StepAtCfg3_dSafeR_refuted_at_323 :
    ¬ dSafeR 323 200 0 gLoop3StepAtCfg3 [] tbarOnes :=
  not_dSafeR_of_dSafeRB rfl

theorem gUnloop3StepAtCfg3_dSafeR_refuted_at_323 :
    ¬ dSafeR 323 200 0 gUnloop3StepAtCfg3 [] tbarOnes :=
  not_dSafeR_of_dSafeRB rfl

/-- ⚠★★★★★★ **REFUTATION 2 — THE RECORD BAND COLLIDES WITH THE DATA BAND.**  This is the
    informative one.  At `recBase = 0` the record wire of every release whose slot equals its wire
    IS that wire, so the reset reads the bit it just wrote and the release cannot release.  `dSafeR`
    is FALSE — **at `dim = 1000`, where every wire the gadget could want exists**.  So the failure
    is attributable to the BAND PLACEMENT and to nothing else, and it is exactly the obligation
    `CircMzFragment.dSafe` is structurally unable to state. -/
theorem gLoop3StepAtCfg3_dSafeR_refuted_at_colliding_recBase :
    ¬ dSafeR 1000 0 0 gLoop3StepAtCfg3 [] tbarOnes :=
  not_dSafeR_of_dSafeRB rfl

theorem gUnloop3StepAtCfg3_dSafeR_refuted_at_colliding_recBase :
    ¬ dSafeR 1000 0 0 gUnloop3StepAtCfg3 [] tbarOnes :=
  not_dSafeR_of_dSafeRB rfl

/-- ★★★★ **AND THE SAME GADGET AT A HUGE DEVICE WITH A GOOD BAND IS FINE** — so Refutation 2 is not
    "big `dim` fails", it is "`recBase = 0` fails".  The two controls differ in ONE argument. -/
theorem gLoop3StepAtCfg3_dSafeR_at_1000_500 :
    dSafeR 1000 500 0 gLoop3StepAtCfg3 [] tbarOnes :=
  dSafeR_of_dSafeRB rfl

/-! ## §5. ⚠ WHAT IS STILL OPEN — stated, not hidden

§2 closes the SYNTACTIC half ∀ layout; §3 closes the WIRE half and the CHANNEL **at `cfg3` only**.
Three things remain, and none of them is the wire condition:

1. ⚠ **∀-LAYOUT `dSafeR` FOR THE FOUR RECORDING LIMBS.**  `RecordFragment.dSafe_le_dSafeR` carries
   the four `cxCascade`s for free; `lookupPP`, `modAddSub`, `mxSweep` and `modAddBackRec` each need
   a parametric `_dSafeR` lemma of their own, because `dSafe` has no record band and so implies
   neither `recBase + c.eval < dim` nor `off + q ≠ recBase + s`.  §4's collision refutation is the
   proof that this gap is real rather than bureaucratic.
2. `.forRangeH` remains outside `dFragR` (`RecordFragment` §4b): its lowering is a `foldr`, and the
   fold lemma serves `foldl` only.  Neither shipped gadget contains one, so this does not bite here.
3. ⚠ **THE PER-PRIME (`gOnePrimeOn`) CHANNEL.**  `gLoop3`/`gUnloop3` iterate the step gadgets, so
   assembling upward needs a `dSemR`-level LOOP composition — `rBind` through
   `RecordFragment.foldl_channel_rMass`, which already exists — plus, for the pair/phase rail, an
   off-diagonal analogue of `rMass`.  ⚠ NOT MEASURED IN THIS SESSION: whether anything ELSE blocks
   it.  Do not read this list as a claim that `rMass`'s off-diagonal analogue is the only remaining
   obstruction. -/

/-- ⚠★★★★ **THE GUARD IS STILL A GUARD** — re-stated at the gadget level so §2 cannot be read as
    "`dFragR` accepts everything".  A bare `H`, a `call` and a `forRangeH` are all still refused. -/
theorem dFragR_still_refuses :
    dFragR (Circ.H (GExpr.lit 0)) = false
    ∧ dFragR (Circ.call "gLoop3Step" [] MapExpr.idM) = false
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
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gLoop3StepAtCfg3_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gUnloop3StepAtCfg3_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gLoop3StepOn_channelR_at_cfg3
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gUnloop3StepOn_channelR_at_cfg3
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gLoop3StepAtCfg3_dSafeR_refuted_at_323
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gUnloop3StepAtCfg3_dSafeR_refuted_at_323
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gLoop3StepAtCfg3_dSafeR_refuted_at_colliding_recBase
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gUnloop3StepAtCfg3_dSafeR_refuted_at_colliding_recBase
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment.gLoop3StepAtCfg3_dSafeR_at_1000_500

end FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedStepFragment
