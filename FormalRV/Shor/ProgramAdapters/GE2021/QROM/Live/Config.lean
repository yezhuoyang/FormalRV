/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Config
  ────────────────────────────────────────────────────
  SHARED SUPPORT: the reader's configuration **as `ge2021FullShor` actually calls it**, and the
  `LowersToReader` residual discharged there.

  ## Which obligation this discharges

  NONE.  It names a configuration and discharges the lowering residual at it.

  ## ★ WHY THIS EXISTS — the shipped column was certified at the WRONG configuration

  `Shipped/Config.lean`'s `cfg3` is `segEnv`, and `segEnv` is **not** the configuration the
  program calls.  Reading `gLaRunwayAt`'s body (`GE2021Paper.lean:139-142`), the real call is

      unaryQROMSeg [ d := w, W, addrBase, ancBase, posBase := q + 2, posStride := 2,
                     segLen := gSep, segStride := 2*pieceLen + 1, ctrl, base := 0, tOff, cb ]

  and `gLaRwAt` (`:197-224`) supplies `addrBase = qStart + pieceCount*(2*pieceLen+1) + 1 + k*2w`,
  `ancBase = addrBase + w`, `q := qStart`.  At `fullEnvG` (`w=3, W=5, gSep=3, pieceLen=4,
  bits=6, qStart=0, ctrl=900`, window `k=0`) that is

      d=3  W=5  addrBase=19  ancBase=22  posBase=2  posStride=2
      segLen=3  segStride=9  ctrl=900  base=0

  against `cfg3`'s `d=3, W=6, posBase=0, posStride=1, segLen=3, segStride=5, ctrl=20`.  **Four of
  the twelve parameters differ.**  So before this module, "the shipped GE2021 reader is certified"
  was an overclaim: the obligation column applied to a sibling instantiation of the same gadget,
  never to the call site.  `cfg3` remains valid and is kept — it is a second, independent
  configuration, and having two is what makes the ∀-parameter form worth proving.

  ⚠ This is still ONE configuration, at window `k = 0` and table offset `tOff = 0`.  It is not the
  ∀-`d` result; it is the correct single point rather than a wrong one.  Measured, not assumed:
  the flattening is **43 atoms** on both sides (`d=0` would be 2, which is why `decide` at small
  depth proves little).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.EGateFlatten

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The parameter environment at the REAL call site (`fullEnvG`, window `k = 0`). -/
def liveEnv : VarEnv :=
  -- ★ RE-ARMED for the CONTIGUOUS layout.  These MUST track the args `gLaRunwayAt` actually
  -- passes; they were left at the INTERLEAVED `(posBase 2, posStride 2, segStride 9)` by the
  -- relayout, which silently disarmed `LibraryTripwire.progLive_is_no_longer_the_reader_…`:
  -- with a stale `progLive`, that guard would still PASS after a repoint back to the defective
  -- reader — i.e. the module that exists because "the column was certified at the WRONG
  -- configuration" had regressed to exactly that defect.
  -- posBase = q + pieceCount*pieceLen = 8 (the addend band base), posStride = 1,
  -- segStride = pieceLen + 1 = 5.
  [("d",3),("W",5),("addrBase",19),("ancBase",22),("posBase",8),("posStride",1)
  ,("segLen",3),("segStride",5),("ctrl",900),("base",0),("tOff",0),("cb",0)]

/-- The shipped gadget at that environment, instantiated at fuel `6·d + 5 = 23`. -/
def progLive : Circ :=
  Circ.instantiate gidneyGadgets arrs 23 liveEnv
    (.call "unaryQROMSeg"
      [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
       .var "segLen", .var "segStride", .var "ctrl", .var "base", .var "tOff", .var "cb"] MapExpr.idM)

/-- **The paired fuel obligation.**  Without it a residual `.call` would read as the IDENTITY under
both `Circ.denote` and `EGate.applyNat`, and every statement below would be about a no-op. -/
theorem progLive_hasCall : progLive.hasCall = false := by decide

/-- The reader that configuration denotes. -/
def cfgLive (f : Nat → Bool) : SegCfg :=
  { d := 3, W := 5, addrBase := 19, ancBase := 22, posBase := 8, posStride := 1,
    segLen := 3, segStride := 5, ctrl := 900, base := 0, tOff := 0, tbl := tblT, st := f }

/-- `impl` does not read the entry state, so the reader is one term. -/
def readerLive : EGate := (cfgLive (fun _ => false)).impl

theorem cfgLive_impl (f : Nat → Bool) : (cfgLive f).impl = readerLive := rfl

/-- **★ The program at the live configuration is inside the measured fragment.** -/
theorem progLive_mzFragment : mzFragment progLive = true := by decide

/-- **★★★ THE IDENTIFICATION AT THE CALL SITE**, by a linear kernel computation: 43 atoms each. -/
theorem live_eflat_eq : eflat (toEGate liveEnv arrs progLive) = eflat readerLive := by decide

/-- **★ The residual, discharged at the configuration the program actually calls.** -/
theorem live_lowersToReader (f : Nat → Bool) :
    LowersToReader liveEnv arrs progLive (cfgLive f) :=
  live_eflat_eq

/-- **★ ANTI-VACUITY.**  The live configuration is genuinely different from the shipped one, so
this module is not a second copy of `Shipped/Config.lean`. -/
theorem live_ne_cfg3 (f : Nat → Bool) : cfgLive f ≠ cfg3 f := by
  intro h
  -- ascribe the CLOSED statement: `congrArg` alone leaves `f` in the type, and `decide`
  -- refuses a goal with a free variable in it.
  have hW : (5 : Nat) = 6 := congrArg SegCfg.W h
  exact absurd hW (by decide)

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.progLive_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.cfgLive_impl
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.progLive_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.live_eflat_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.live_lowersToReader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.live_ne_cfg3
