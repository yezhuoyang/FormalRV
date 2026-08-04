/-
  FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Bodies
  ═══════════════════════════════════════════════════════
  SYNTAX tier.  The callee-abstracted ASTs of the two runway-chain gadgets that had no schema and
  no library anchor — `gLaRunwayAt` and `gLaRwAt` — each pinned to `ge2021Gadgets` by `rfl`.
  Discharges NO obligation.

  ## Why the shape is forced: the `.call` trap

  Both bodies are built from un-inlined `Circ.call` nodes, which contribute no wires and no cost.
  `gLaRunwayAt` is the extreme case in the whole program — its body is THREE calls in a row, so as
  a term it emits nothing at all.  §3 proves that rather than warning about it.  The repair is the
  one `Fold/Bodies.lean` established: abstract the CALLEE, keep the surrounding structure concrete,
  anchor the shipped instance by `rfl`.

  ## What this module deliberately does NOT redefine

  An adversarial pass over an earlier draft of this module caught two duplicates, both now reused
  instead:

  * `Readout/Bodies.lean:41`'s **`readoutWidth`** IS the accumulator-width subterm
    `pieceCount · (2·pieceLen + 1)` that `gLaRwAt` repeats four times.  Reused verbatim; the
    earlier draft re-declared it as `regWidthE`.
  * `Runway/Base.lean:87`'s **`rwHiE`** is `⌈bits/gSep⌉` at the bare parameter names, which is
    where every call site here instantiates it.  The earlier draft re-declared it as `pieceCountE`
    and justified that with a claim about compound arguments that no call site exercises.
  * `Fold/Bodies.lean`'s `mulAddFold` / `mulSeq` / `laCall` / `mulAddCall` already cover the
    `gMultiplyAddRw` / `gMultiplicationRw` level, and `ExpArm/Bodies.lean` covers
    `gExpWindowPrep` / `gExpWindowMeasure`.  None is re-declared.

  ## Tier

  SYNTAX: imports only `FormalRV.Shor.Program.*`, `FormalRV.Verifier.ProofGate`, and SYNTAX
  siblings.  A fact needing both a name here and an `FormalRV.Arithmetic.*` name is a
  cross-boundary certificate and belongs in `LookupAdd/Anchor.lean`, not here.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.ProgramAdapters.GE2021.Readout.Bodies
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies (readoutWidth)

set_option autoImplicit false

/-! ## §1. `gLaRunwayAt` — the three-stage lookup-add -/

/-- The segmented unary read, as `gLaRunwayAt` calls it.

★ REPOINTED 2026-07-31 to the COHERENT reader, tracking `GE2021Paper.lean`'s own repoint. The
`rfl` anchor `laRunwayBody_is_library` below is what forces the two to agree, and is precisely the
tripwire that would fire if only one of them were changed. -/
def qromCall (wE WE gSepE pieceLenE addrBaseE ancBaseE qE ctrlE tOffE cbE : GExpr) : Circ :=
  Circ.call "unaryQROMSegCoh"
    [wE, WE, addrBaseE, ancBaseE, .add qE (.lit 2), .lit 2, gSepE,
     .add (.mul (.lit 2) pieceLenE) (.lit 1), ctrlE, .lit 0, tOffE, cbE]

/-- The carry-runway addition, as `gLaRunwayAt` calls it. -/
def rwAddCall (bitsE gSepE pieceLenE qE : GExpr) : Circ :=
  Circ.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, qE]

/-- The measured unlookup with its deferred phase correction, as `gLaRunwayAt` calls it. -/
def unlookCall (WE gSepE pieceLenE qE wE addrBaseE ppLowE ppHighE : GExpr) : Circ :=
  Circ.call "ge2021Unlookup"
    [WE, .add qE (.lit 2), .lit 2, gSepE, .add (.mul (.lit 2) pieceLenE) (.lit 1),
     wE, addrBaseE, ppLowE, ppHighE]

/-- **The lookup-add, with all three stages abstracted.**  Read, add, release. -/
def laRunwayBody (qromB rwB unlookB : Circ) : Circ := Circ.seq qromB (Circ.seq rwB unlookB)

/-! ## §2. `gLaRwAt` — the per-window address arithmetic

The four expressions below are the shipped subterms.  `readoutWidth` is the accumulator width;
naming it once is the whole reuse win, since `gLaRwAt` spells it out four times. -/

/-- One window's full allocation: `2w` for address+ancilla, plus `2^⌊w/2⌋ + 2^⌈w/2⌉` for the
unlookup's two power-product regions.  The power products are WRITTEN (`ge2021Unlookup` step 2), so
they must be inside the window's own zone — see the 2026-07-28 stride repair. -/
def windowStrideE (wE : GExpr) : GExpr :=
  .add (.add (.mul (.lit 2) wE) (.pow (.lit 2) (.div wE (.lit 2))))
       (.pow (.lit 2) (.sub wE (.div wE (.lit 2))))

/-- `addrBase = qStart + regWidth + 1 + k·windowStride`. -/
def rwAddrBaseE (bitsE gSepE pieceLenE qStartE wE kE : GExpr) : GExpr :=
  .add (.add (.add qStartE (readoutWidth bitsE gSepE pieceLenE)) (.lit 1))
       (.mul kE (windowStrideE wE))

/-- `ancBase = addrBase + w`. -/
def rwAncBaseE (bitsE gSepE pieceLenE qStartE wE kE : GExpr) : GExpr :=
  .add (rwAddrBaseE bitsE gSepE pieceLenE qStartE wE kE) wE

/-- `ppLow = addrBase + 2w` — the low power-product region (main.tex:1455-1462). -/
def rwPpLowE (bitsE gSepE pieceLenE qStartE wE kE : GExpr) : GExpr :=
  .add (rwAddrBaseE bitsE gSepE pieceLenE qStartE wE kE) (.mul (.lit 2) wE)

/-- `ppHigh = ppLow + 2^⌊w/2⌋`. -/
def rwPpHighE (bitsE gSepE pieceLenE qStartE wE kE : GExpr) : GExpr :=
  .add (rwPpLowE bitsE gSepE pieceLenE qStartE wE kE) (.pow (.lit 2) (.div wE (.lit 2)))

/-- `gLaRwAt`'s shipped callee: `gLaRunwayAt` at window `k`'s own four regions. -/
def laRunwayCall (wE WE bitsE gSepE pieceLenE qStartE kE ctrlE tOffE cbE : GExpr) : Circ :=
  Circ.call "gLaRunwayAt"
    [wE, WE, bitsE, gSepE, pieceLenE,
     rwAddrBaseE bitsE gSepE pieceLenE qStartE wE kE,
     rwAncBaseE bitsE gSepE pieceLenE qStartE wE kE,
     rwPpLowE bitsE gSepE pieceLenE qStartE wE kE,
     rwPpHighE bitsE gSepE pieceLenE qStartE wE kE,
     qStartE, ctrlE, tOffE, cbE]

/-! ## §3. ★ THE ANCHORS — the schemas, at the bare parameter names, ARE the frozen program -/

/-- **★ `gLaRunwayAt` IS `laRunwayBody` of its three stages.** -/
theorem laRunwayBody_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gLaRunwayAt").map (·.body))
      = some (laRunwayBody
          (qromCall (.var "w") (.var "W") (.var "gSep") (.var "pieceLen") (.var "addrBase")
            (.var "ancBase") (.var "q") (.var "ctrl") (.var "tOff") (.var "cb"))
          (rwAddCall (.var "bits") (.var "gSep") (.var "pieceLen") (.var "q"))
          (unlookCall (.var "W") (.var "gSep") (.var "pieceLen") (.var "q") (.var "w")
            (.var "addrBase") (.var "ppLow") (.var "ppHigh"))) := rfl

/-- **★ `gLaRwAt` IS `laRunwayCall` at the bare parameter names** — so the four address
expressions in §2, `readoutWidth` included, are the shipped ones and not a re-derivation. -/
theorem laRunwayCall_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gLaRwAt").map (·.body))
      = some (laRunwayCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
          (.var "qStart") (.var "k") (.var "ctrl") (.var "tOff") (.var "cb")) := rfl

/-! ## §4. THE `.call` TRAP, proved rather than warned about

`Circ.wires` has no `.call` arm and `Circ.costN? .call = none`, so a resource or footprint theorem
stated directly on these shipped terms is a true theorem about the identity circuit. -/

/-- The shipped `gLaRwAt` body is a bare `.call`. -/
theorem laRunwayCall_hasCall :
    (laRunwayCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
      (.var "qStart") (.var "k") (.var "ctrl") (.var "tOff") (.var "cb")).hasCall = true := rfl

/-- **★ …so it contributes NO wires.**  Any footprint claim about the un-expanded term is vacuous. -/
theorem laRunwayCall_wires_nil :
    (laRunwayCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
      (.var "qStart") (.var "k") (.var "ctrl") (.var "tOff") (.var "cb")).wires [] [] = [] := rfl

/-- **★ …and NO cost.** -/
theorem laRunwayCall_cost_none :
    (laRunwayCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
      (.var "qStart") (.var "k") (.var "ctrl") (.var "tOff") (.var "cb")).costN? 0 [] [] = none :=
  rfl

/-- **★ `gLaRunwayAt` is the extreme case: THREE calls, so the whole body emits nothing.**  This is
why the lookup-add's obligations must be stated on the EXPANDED stages, never on this term. -/
theorem laRunwayBody_of_calls_wires_nil :
    (laRunwayBody
      (qromCall (.var "w") (.var "W") (.var "gSep") (.var "pieceLen") (.var "addrBase")
        (.var "ancBase") (.var "q") (.var "ctrl") (.var "tOff") (.var "cb"))
      (rwAddCall (.var "bits") (.var "gSep") (.var "pieceLen") (.var "q"))
      (unlookCall (.var "W") (.var "gSep") (.var "pieceLen") (.var "q") (.var "w")
        (.var "addrBase") (.var "ppLow") (.var "ppHigh"))).wires [] [] = [] := rfl

/-- **The schema itself is NOT degenerate** — fed real stages it emits real wires, so §4's zeros
are a fact about `.call`, not about `laRunwayBody`. -/
theorem laRunwayBody_of_real_stages_emits :
    (laRunwayBody (Circ.X (.lit 3)) (Circ.CX (.lit 4) (.lit 5)) (Circ.X (.lit 6))).wires [] [] ≠ [] := by
  decide

end FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayCall_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayCall_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayCall_wires_nil
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayCall_cost_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayBody_of_calls_wires_nil
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayBody_of_real_stages_emits
