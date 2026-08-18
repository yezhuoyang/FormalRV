/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
  ───────────────────────────────────────────────────
  SHARED SUPPORT: the power-product gadgets' ASTs, and the `rfl` anchors binding them to the frozen
  library.  **Discharges NO obligation.**

  It exists so the cost column and the layout column can each name the same term without importing
  each other.

  ## Bodies take `GExpr` PARAMETERS, following `Runway/Base.lean`

  `cAdderB nE qE` (Runway/Base.lean:59) is the repo's own idiom and the reason its composite proof
  is short: `Circ.expand` substitutes EXPRESSIONS into a gadget body, so a body whose parameters
  are `GExpr` arguments is instantiated at a call site simply by APPLYING it.  A body that
  hard-codes `.var "k"` cannot be, and would need a substitution bridge to compose.

  Loop BINDERS (`"i"`, `"S"`, `"mL"`, `"mH"`) stay as `.var`: they are bound by the loop, not
  supplied by the caller.  Only the gadget's declared parameters are abstracted.  Before this module, `Cost.lean` held the definitions, so a layout certificate would
  have had to import the cost certificate — mixing two obligations in one import edge, which is
  exactly what the hierarchy exists to prevent (`FormalRV/Contract/README.md`, "the tier is the
  obligation, not the gadget").  Same role as `QROM/Shipped/Config.lean`.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-- The inner AND loop at outer index `i`. -/
def ppInner (addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
    (Circ.CCX (.add ppBaseE (.var "S")) (.add addrBaseE (.var "i"))
      (.add (.add ppBaseE (.var "S")) (.pow (.lit 2) (.var "i"))))

/-- The outer loop body: a free `CX` plus the inner AND loop. -/
def ppOuterBody (addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.seq (Circ.CX (.add addrBaseE (.var "i")) (.add ppBaseE (.pow (.lit 2) (.var "i"))))
    (ppInner addrBaseE ppBaseE)

/-- `powerProduct`'s body. -/
def ppBody (kE addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.seq (Circ.X ppBaseE)
    (Circ.seq (Circ.CX addrBaseE (.add ppBaseE (.lit 1)))
      (Circ.forRange "i" (.lit 1) kE (ppOuterBody addrBaseE ppBaseE)))

/-- One released ancilla: X-basis measure with its CZ fixup, then reset. -/
def relInnerBody (addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.seq (Circ.H (.add (.add ppBaseE (.var "S")) (.pow (.lit 2) (.var "i"))))
    (Circ.seq (Circ.measure (.add (.add ppBaseE (.var "S")) (.pow (.lit 2) (.var "i")))
                            (.add (.add ppBaseE (.var "S")) (.pow (.lit 2) (.var "i"))))
      (Circ.cif (.add (.add ppBaseE (.var "S")) (.pow (.lit 2) (.var "i")))
        (Circ.seq (Circ.CZ (.add ppBaseE (.var "S")) (.add addrBaseE (.var "i")))
          (Circ.X (.add (.add ppBaseE (.var "S")) (.pow (.lit 2) (.var "i")))))))

def relInner (addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i")) (relInnerBody addrBaseE ppBaseE)

def relOuter (kE addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.forRangeDown "i" kE (relInner addrBaseE ppBaseE)

def relCopies (kE addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) kE
    (Circ.CX (.add addrBaseE (.var "i")) (.add ppBaseE (.pow (.lit 2) (.var "i"))))

/-- `powerProductRelease`'s body. -/
def relBody (kE addrBaseE ppBaseE : GExpr) : Circ :=
  Circ.seq (relOuter kE addrBaseE ppBaseE)
    (Circ.seq (relCopies kE addrBaseE ppBaseE) (Circ.X ppBaseE))

/-- One masked phase flip, guarded by a table bit. -/
def mpfInner (ppLowE ppHighE tOffE : GExpr) : Circ :=
  Circ.ite (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH"))
    (Circ.ctrl (.add ppLowE (.var "mL")) (Circ.Z (.add ppHighE (.var "mH"))))
    Circ.skip

/-- `maskedPhaseFlips`' body. -/
def mpfBody (kLE kHE ppLowE ppHighE tOffE : GExpr) : Circ :=
  Circ.forRange "mL" (.lit 0) (.pow (.lit 2) kLE)
    (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) kHE) (mpfInner ppLowE ppHighE tOffE))

/-! ## Anchors — each body, at the bare parameter names, IS the frozen library's entry -/

theorem ppBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "powerProduct").map (·.body))
      = some (ppBody (.var "k") (.var "addrBase") (.var "ppBase")) := rfl

theorem relBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "powerProductRelease").map (·.body))
      = some (relBody (.var "k") (.var "addrBase") (.var "ppBase")) := rfl

theorem mpfBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "maskedPhaseFlips").map (·.body))
      = some (mpfBody (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh") (.var "tOff")) := rfl

/-! ## The COMPOSITE `ge2021Unlookup`, and its `Circ.expand` anchor

Moved here from `Unlookup/Cost.lean` (2026-07-28).  These are ASTs, not cost facts, and three
columns now name them: the cost column (`Unlookup/Cost.lean`), and — since Step 4 of the composite
value plan — the measured-fragment column (`LookupAdd/Lowering.lean`), which refutes fragment
membership for exactly this term.  Leaving them in the cost module would have forced the fragment
certificate to import the cost certificate to get a body, which is the import edge this module was
created to prevent.

Everything is parameterised by `GExpr`, for the reason `Runway/Base.lean` established:
`gLaRunwayAt` calls this gadget with COMPOUND arguments (`posBase = q+2`,
`segStride = 2·pieceLen+1`, …), so a version fixed to bare variable names could not be plugged in
at the real call site. -/

/-- The output wire of index `i`, segment-major — the layout `unaryQROMSeg` wrote. -/
def wireE (posBaseE posStrideE segLenE segStrideE : GExpr) : GExpr :=
  .add (.add posBaseE (.mul segStrideE (.div (.var "i") segLenE)))
       (.mul posStrideE (.mod (.var "i") segLenE))

def kLE (wE : GExpr) : GExpr := .div wE (.lit 2)
def kHE (wE : GExpr) : GExpr := .sub wE (.div wE (.lit 2))
def hiAddrE (wE addrBaseE : GExpr) : GExpr := .add addrBaseE (.div wE (.lit 2))

/-- Stage (1): the X-BASIS measure of every output wire — `H`, then `measure`.  The `H` is what puts
this gadget outside every basis rail; see `LookupAdd/Lowering.lean` §3. -/
def measStage (WE posBaseE posStrideE segLenE segStrideE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) WE
    (Circ.seq (Circ.H (wireE posBaseE posStrideE segLenE segStrideE))
      (Circ.measure (wireE posBaseE posStrideE segLenE segStrideE)
                    (wireE posBaseE posStrideE segLenE segStrideE)))

/-- The `Tbar` ROW BASE outcome bit `i` reads: `tOff·(W·2^⌊w/2⌋) + i·2^⌊w/2⌋`.

⚠★★★★★ **THE `tOff` TERM IS THE 2026-08-12 MEASURED-UNLOOKUP REPAIR.**  The residual phase after an
X-basis release of a lookup of table `T` at slice `tOff` is `(-1)^(m · T[tOff + a])` — a function of
THE TABLE THAT WAS READ.  This schema used to emit `i·2^⌊w/2⌋` alone, i.e. slice 0 for every window.
Naming the row base once is what stops the two `#guard`-free copies of it (here and
`MeasuredRelease.ge2021Unlookup_shape`) drifting apart again. -/
def flipRowBase (WE wE tOffE : GExpr) : GExpr :=
  .add (.mul tOffE (.mul WE (.pow (.lit 2) (kLE wE)))) (.mul (.var "i") (.pow (.lit 2) (kLE wE)))

/-- Stage (3): the outcome-conditioned phase fixup, AT THE TABLE SLICE `tOffE` THE READ USED. -/
def flipStage (WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) WE
    (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
      (mpfBody (kLE wE) (kHE wE) ppLowE ppHighE (flipRowBase WE wE tOffE)))

/-- Stage (5): return the measured output wires to `|0⟩`. -/
def resetStage (WE posBaseE posStrideE segLenE segStrideE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) WE
    (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
      (Circ.X (wireE posBaseE posStrideE segLenE segStrideE)))

/-- The composite, as a `seq` of the certified leaves.

⚠ TENTH PARAMETER `tOffE` (2026-08-12): the gadget's parameter list gained `"tOff"` last, and it is
consumed by `flipStage` — NOT merely carried in the `.call` argument list.  A version of this schema
that took the parameter and dropped it on the floor would still satisfy `unlkAt_is_expansion`'s
ARITY and fail its `rfl`; `unlkAt_reads_its_slice` below is the control that makes the consumption
observable. -/
def unlkAt (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) :
    Circ :=
  Circ.seq (measStage WE posBaseE posStrideE segLenE segStrideE)
    (Circ.seq (ppBody (kLE wE) addrBaseE ppLowE)
      (Circ.seq (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE)
        (Circ.seq (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE)
          (Circ.seq (relBody (kLE wE) addrBaseE ppLowE)
            (Circ.seq (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE)
              (resetStage WE posBaseE posStrideE segLenE segStrideE))))))

/-- **★ THE ANCHOR.**  The shipped gadget expanded IS `unlkAt` at the bare parameter names — by
`rfl`, because `Circ.expand` substitutes expressions and evaluates nothing. -/
theorem unlkAt_is_expansion :
    Circ.expand FormalRV.Shor.Program.GE2021Paper.env 2
      (.call "ge2021Unlookup"
        [.var "W", .var "posBase", .var "posStride", .var "segLen", .var "segStride",
         .var "w", .var "addrBase", .var "ppLow", .var "ppHigh", .var "tOff"] MapExpr.idM)
      = unlkAt (.var "W") (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")
          (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh") (.var "tOff") := rfl

/-- ⚠★★★★ **THE SLICE IS CONSUMED, NOT CARRIED** — the negative control for the tenth parameter.

Two different `tOff` arguments give two different circuits.  Without this, a schema that accepted
`tOffE` and never used it would pass every other check in this file: the arity would be right, the
`rfl` anchor would be re-provable against a program that had ALSO dropped it, and the whole repair
would be re-lost silently.  This is exactly the shape of the defect being repaired. -/
theorem unlkAt_reads_its_slice :
    unlkAt (.lit 4) (.lit 2) (.lit 2) (.lit 2) (.lit 7) (.lit 3) (.lit 40) (.lit 100) (.lit 200)
        (.lit 0)
      ≠ unlkAt (.lit 4) (.lit 2) (.lit 2) (.lit 2) (.lit 7) (.lit 3) (.lit 40) (.lit 100) (.lit 200)
        (.lit 1) := by
  decide

/-- **The anchor is not vacuous through an unresolved `call`.**  At fuel 2 the expansion is fully
inlined, so `unlkAt` is the whole gadget and not a stub with the body still behind a `.call` — which
would make every structural claim about it a claim about the identity circuit (the `.call` trap,
`RunwayChain/Bodies.lean` §4). -/
theorem unlkAt_hasCall_false (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE : GExpr) :
    (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE).hasCall
      = false := rfl

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.ppBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.relBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.mpfBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.unlkAt_is_expansion
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.unlkAt_reads_its_slice
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.unlkAt_hasCall_false
