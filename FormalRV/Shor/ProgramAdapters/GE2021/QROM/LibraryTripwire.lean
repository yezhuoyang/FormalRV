/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.LibraryTripwire
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  ⚠★★★★★ **The tripwire that ties `qromX` — the term the whole column is about —
  to the frozen library.**

  ## The gap this closes

  `Forall/Lowering.qromSegBody_is_library` is advertised as the anti-lookalike anchor for the QROM
  column, and its docstring says "editing `unaryQROMSeg` breaks this line by `rfl` failure".  That is
  true and it is not enough: `qromSegBody` (`:104`) is consumed by **nothing** — its only occurrences
  are its own definition, that anchor, and the anchor's `#verify_clean`.

  The object the column is actually about is `qromX` (`:87`), an INDEPENDENT structural recursion
  whose node arm ends `Circ.mz (.lit (ancBase + d))`.  Nothing related it to `gidneyGadgets`: a grep
  of every module mentioning `qromX`/`qromXE` for `instantiate` / `expand` / `gidneyGadgets` /
  `qromSegBody` returned no hits.

  ⇒ So a body edit would break the anchor loudly, a repairer would re-transcribe `qromSegBody`, the
  tree would go green — and `qromX_eflat`, `qromX_lowersToReader`, `qromX_functionalCorrect`,
  `qromX_restoresBorrowed`, `laPrefix`/`laWindow` and the eleven `Fold/` modules above them would all
  still be about the OLD circuit, with nothing detecting it.  That is the most dangerous shape a
  formalization can take, and it is exactly the shape this repo's standing rules exist to prevent.

  ## What §1 proves, and why it is a tripwire rather than a decoration

  `Live/Config.progLive` is DERIVED from the library — `Circ.instantiate gidneyGadgets arrs 23 liveEnv
  (.call "unaryQROMSeg" …)`.  §1 shows `qromX` at the live numerals has the same `EGate` image.

  ⇒ Edit `unaryQROMSeg`'s body and `progLive` changes, so this equation fails.  It is the first
  statement in the repo that makes `qromX` answerable to the frozen program.

  ★ It composes two theorems that already existed and had never been put together:
  `qromX_eflat` (∀-`d`, unconditional) and `live_eflat_eq` — both routed through the same
  `unaryQROMAt` reader.  The gap was never a missing proof; it was a missing sentence.

  ## Scope

  One configuration — the live one, `d = 3` at `fullEnvG`, window `0`.  That is where `progLive` is
  defined, and it is the configuration `gLaRunwayAt` calls.  A ∀-`d` version would need the library
  side at symbolic depth, which `Circ.instantiate` cannot deliver without a fuel induction.

  ⚠ §1's tripwire fires on a BODY edit.  It does NOT fire on a REPOINT of the call site
  (`GE2021Paper.lean`'s `gc "unaryQROMSeg"` inside `gLaRunwayAt`), because `progLive` names the string
  itself rather than reading it out of `gLaRunwayAt`.

  ⚠★★★ **CORRECTED 2026-07-31.**  The paragraph above used to end "That second tripwire is a separate
  obligation and is NOT supplied here."  That was true when written and is now FALSE: **§2 supplies
  it** (`progLive_is_the_reader_gLaRunwayAt_calls`, `:149`).  A handoff carried the stale sentence
  forward as "the repoint is blocked on writing a repoint tripwire", which cost a session's planning.
  Read §2 before believing any note that says the repoint has no tripwire.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Config
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (qromX qromX_eflat)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (liveEnv progLive live_eflat_eq)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★★★★★ `qromX` AT THE LIVE NUMERALS IS THE LIBRARY'S OWN PROGRAM -/

/-- The window-0 read as the `Forall` column writes it — the term `qromX_eflat` and everything above
it is stated about. -/
-- ⚠ args are (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).
-- posBase/posStride/segStride = (8,1,5) is the CONTIGUOUS configuration `gLaRunwayAt` calls.
def qromLive : Circ := qromX 5 19 22 8 1 3 5 0 3 900 0

/-- **⚠★★★★★ THE TRIPWIRE.**

The independently-transcribed `qromX`, at the live configuration, has the same `EGate` image as
`progLive` — which is `Circ.instantiate gidneyGadgets … (.call "unaryQROMSeg" …)`, i.e. the frozen
library's own body.

⇒ Editing `unaryQROMSeg` changes `progLive` and breaks this equation.  Before it, the `Forall` column
answered to nothing. -/
theorem qromLive_eflat_eq_progLive :
    eflat (toEGate liveEnv arrs qromLive)
      = eflat (toEGate liveEnv arrs progLive) := by
  rw [live_eflat_eq]
  -- ⚠ posBase/posStride/segStride are the CONTIGUOUS args (8,1,5), matching `liveEnv` and
  -- `cfgLive`.  All THREE copies of this configuration must move together; leaving this one at
  -- the interleaved (2,2,9) does not fail cleanly, it makes `whnf` grind to a heartbeat timeout.
  exact qromX_eflat 5 19 22 8 1 3 5 0 liveEnv arrs 3 900 0

/-- ⚠★★ **The tripwire is not vacuous: both sides are a 43-atom program, not `[]`.**

A tripwire between two empty flattenings would hold no matter what either side became.  `Live/Config`
pins the same count for `progLive`; this pins it for the `Forall` term. -/
theorem qromLive_really_emits :
    (eflat (toEGate liveEnv arrs qromLive)).length = 43 := by decide

/-- ⚠★★ **BOTH READERS ARE IN THE LIBRARY, UNDER DISTINCT NAMES**, with IDENTICAL parameter lists
(`GidneyPrograms.lean:150-151` vs `:239-240`), so the call site type-checks either way.

⚠★★★★★ **CORRECTED 2026-07-31 — "so the repoint is a one-word change, not a redesign" WAS WRONG, and
it is the premise an owner decision was taken on.**  The one word changes; the column does not follow.
Measured blast radius of editing `gc "unaryQROMSeg"` at `GE2021Paper.lean:144`:

1. Two `rfl` anchors break immediately — `RunwayChain/Bodies.laRunwayBody_is_library` and
   `LookupAddChain.gLaRunwayAt_is_the_chain`, both of which hardcode the string. Mechanical.
2. **§2's tripwire fires**, by construction: `progLiveFromChain` then reaches `unaryQROMSegCoh` while
   `progLive` is still `instantiate … (.call "unaryQROMSeg" …)`.  That is the tripwire WORKING, not a
   bug — it is the whole reason §2 exists.
3. Silencing it means repointing `Live/Config.progLive` as well, which breaks §1
   (`qromLive_eflat_eq_progLive`) — because `qromX` (`Forall/Lowering.lean:87`) is an independent
   transcription of `unaryQROMSeg`'s body, whose node arm ends in the **defective** `Circ.mz` release.
   `qromX` is not the coherent reader and cannot be made into it by repointing.
4. So the real work is: transcribe `qromXCoh`, re-prove `qromX_eflat` / `qromX_lowersToReader` /
   `qromX_functionalCorrect` / `qromX_restoresBorrowed` for it, then re-verify the `Fold/` modules
   above.  **31 modules name `qromX`/`progLive`.**

⇒ The repoint is a COLUMN MIGRATION, not a one-word change.  Recorded here so the next owner decision
is taken on the measured cost rather than on this docstring's former optimism.

⚠ Note also that `gLaRunwayAt` is not the only live caller of the defective reader:
`GidneyPrograms.lean:158`, `:164` and `:293` call `unaryQROMSeg` from other gadgets, and repointing
`gLaRunwayAt` alone leaves those on it.

⚠ **This theorem proves exactly that and no more.**  An earlier docstring here said it showed "the
live path still calls the defective reader"; it does not — it never mentions `gLaRunwayAt`.  That the
live path is still on `unaryQROMSeg` is true and is checked by `laRunwayBody_is_library`
(`RunwayChain/Bodies.lean:111`), not here. -/
theorem both_readers_are_in_the_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSeg").map (·.name))
      = some "unaryQROMSeg"
    ∧ ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSegCoh").map (·.name))
      = some "unaryQROMSegCoh" := by
  refine ⟨rfl, rfl⟩

/-! ## §2. ★★★★★ THE SECOND TRIPWIRE — the one that fires on a REPOINT

§1 fires when `unaryQROMSeg`'s BODY changes.  It cannot fire when `gLaRunwayAt` is repointed to a
different reader, because `progLive` names the string `"unaryQROMSeg"` itself.

§2 removes that hole by DERIVING the reader from `gLaRunwayAt` instead of naming it.
`Circ.instantiate` at fuel `1` expands exactly one call and evaluates its arguments to literals
(`GateLang.lean:1168-1172`), so one step on `gLaRunwayAt` yields its three-factor body with the
window's numerals substituted; the first factor is the reader call it actually makes. -/

/-- The outer environment at the live call site: `fullEnvG`'s widths with window `k = 0`'s addresses.
`ppLow`/`ppHigh` feed only the third factor, which §2 discards. -/
def liveOuterEnv : VarEnv :=
  [("w",3),("W",5),("bits",6),("gSep",3),("pieceLen",4),("addrBase",19),("ancBase",22)
  ,("ppLow",31),("ppHigh",33),("q",0),("ctrl",900),("tOff",0),("cb",0)]

/-- **The reader `gLaRunwayAt` ACTUALLY CALLS**, read out of the frozen body rather than named. -/
def liveQromStage : Circ :=
  match Circ.instantiate FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets arrs 1 liveOuterEnv
      (.call "gLaRunwayAt"
        [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "addrBase",
         .var "ancBase", .var "ppLow", .var "ppHigh", .var "q", .var "ctrl", .var "tOff",
         .var "cb"] MapExpr.idM) with
  | .seq qb _ => qb
  | c         => c

/-- That stage, expanded — the same fuel `progLive` uses. -/
def progLiveFromChain : Circ :=
  Circ.instantiate gidneyGadgets arrs 23 [] liveQromStage

/-- ⚠★★★★★ **THE REPOINT TRIPWIRE — IT FIRED, AND THE REPOINT WAS MADE 2026-07-31.**

**What this used to say.** `progLiveFromChain = progLive`: the reader reached by following
`gLaRunwayAt`'s own body is the reader `Live/Config` names (`unaryQROMSeg`). Its stated purpose was
"repoint `gLaRunwayAt` to `unaryQROMSegCoh` and this equation fails" — which is exactly what
happened, and why the equation is now stated the other way round.

**What it says now.** `gLaRunwayAt` no longer calls `unaryQROMSeg`; it calls `unaryQROMSegCoh`
(`GE2021Paper.lean:144`). So the derived stage is DIFFERENT from `progLive`, and that inequality is
the load-bearing fact: it is the machine-checked statement that **the defective reader is off the
live path**. `progLiveCoh_is_the_reader_gLaRunwayAt_calls` below pins what it IS.

⇒ Read this pair as: "the live path moved, and here is the proof it moved and where it moved to."
Restore the old call site and BOTH lines fail. -/
theorem progLive_is_no_longer_the_reader_gLaRunwayAt_calls : progLiveFromChain ≠ progLive := by
  decide

/-- The window-0 read as the live path NOW resolves it — the coherent reader, expanded at the same
fuel `progLive` uses. -/
def progLiveCoh : Circ :=
  Circ.instantiate gidneyGadgets arrs 23 []
    (Circ.call "unaryQROMSegCoh"
      [.lit 3, .lit 5, .lit 19, .lit 22, .lit 8, .lit 1, .lit 3, .lit 5, .lit 900, .lit 0,
       .lit 0, .lit 0] MapExpr.idM)

/-- **⚠★★★★★ THE REPOINT TRIPWIRE, RE-AIMED — the live path calls the COHERENT reader.**

Derived from `gLaRunwayAt`'s own body (`liveQromStage`, one `instantiate` step), not by naming the
string. So this fails if anyone repoints the call site back, or edits `unaryQROMSegCoh`'s body.

⇒ Together with `progLive_is_no_longer_the_reader_gLaRunwayAt_calls`, the live path's reader is
pinned from both sides: it IS the coherent one and it is NOT the defective one. -/
theorem progLiveCoh_is_the_reader_gLaRunwayAt_calls : progLiveFromChain = progLiveCoh := by decide

/-- ⚠★★★ **The two readers really are different circuits**, so the tripwire pair above is not two
spellings of one fact.  The delta is precisely the release: `Circ.mz` versus the X-basis
AND-uncompute `H ; measure ; cif (CZ ; X)`. -/
theorem the_two_expanded_readers_differ : progLive ≠ progLiveCoh := by decide

/-- ⚠★ **The derivation is not degenerate: the extracted stage really is a `unaryQROMSeg` call**,
not the `match`'s fallthrough arm. -/
theorem liveQromStage_is_a_reader_call :
    liveQromStage.hasCall = true := by decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire.progLive_is_no_longer_the_reader_gLaRunwayAt_calls
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire.progLiveCoh_is_the_reader_gLaRunwayAt_calls
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire.the_two_expanded_readers_differ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire.liveQromStage_is_a_reader_call
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire.qromLive_eflat_eq_progLive
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire.qromLive_really_emits
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire.both_readers_are_in_the_library

end FormalRV.Shor.ProgramAdapters.GE2021QROMLibraryTripwire
