/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Workspace
  ════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★ **One whole window re-establishes `word_clean`** — the workspace half of
  Step 7.

  ## The one obligation

  `SegPre.word_clean` for window `k+1`, on the FULL window
  `unaryQROMSeg ⨾ gRunwayAdd ⨾ ge2021Unlookup` rather than on the unlookup alone.  Nothing else: the
  window's VALUE is the sibling obligation and lives in `LookupAdd/Functional.lean`.

  ## Why this is nearly immediate, and what the real content is

  `Unlookup/Workspace.unlkAt_clears_word` already drives every word wire to `false` from ANY entry
  state, and its hypotheses are all about the ENVIRONMENT (the trip bound, the injectivity of the
  output map, and the two power-product stages' footprints) — none about the state.  So it applies
  verbatim at the state the read-and-add leaves behind, and the composition costs one `show`.

  The content that is NOT free is §1: **the release must target the wires the read wrote.**  The
  QROM's output map is built from `Nat` layout parameters (`SegCfg.pos`, what `Circ.instantiate`
  produces) while the unlookup's is built from `GExpr`s (`wAt`, what `Circ.expand` produces), and
  nothing so far said those two maps agree.  If they disagreed, the window would read one set of
  wires and release a different set — and every theorem here would still be true, about the wrong
  register.  `gLaRunwayAt` does pass the same four expressions to both stages
  (`GE2021Paper.lean:144-159`: `posBase = q+2`, `posStride = 2`, `segLen = gSep`,
  `segStride = 2·pieceLen+1`), and §1 is where that stops being a coincidence of the source text.

  ## ⚠ A footprint trap this module deliberately does NOT walk into

  `Circ.wires`'s `.ite` arm EVALUATES its predicate, and `flipStage`'s leaf is
  `ite (testBit (idx "Tbar" …) …) (ctrl …) skip`.  So with an unbound `"Tbar"` the array read is
  `0` by `GExpr.eval`'s `.getD 0`, every leaf takes the `skip` branch, and
  `flipStage`'s footprint COLLAPSES TO THE EMPTY LIST — which would make any frame stated through
  the whole of `unlkAt` trivially satisfiable at `aenv = []`.

  Nothing here frames through `flipStage`.  It is handled by `flipStage_denote`, which proves the
  stage is the identity on `Circ.denote` at every parameter tuple and every `aenv`, so its footprint
  is never consulted.  (The same discipline is what keeps `Unlookup/Workspace`'s composite honest.)
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Lowering
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg SegCfg)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (qromX)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (rwAdder)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering (laWindow)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★ THE READ AND THE RELEASE NAME THE SAME WIRES

The two halves of the window describe the output register in different vocabularies — the read
through `Nat` layout parameters, the release through `GExpr`s — and this is the identity that says
they are the same register.  Without it the window is two gadgets sharing a wire budget, which is
exactly the defect `LookupAdd/Anchor.lean` fixed one level down for the read and the adder. -/

/-- The release's output map IS the read's, whenever the four layout expressions evaluate to the
read's four layout parameters.  `("i", j)` cannot capture them because the shipped call site passes
`gLaRunwayAt`'s own parameters, whose names are disjoint from the loop binder. -/
theorem wAt_eq_posSeg (env : VarEnv) (aenv : ArrEnv)
    (posBaseE posStrideE segLenE segStrideE : GExpr) (posBase posStride segLen segStride j : Nat)
    (hb : posBaseE.eval (("i", j) :: env) aenv = posBase)
    (hs : posStrideE.eval (("i", j) :: env) aenv = posStride)
    (hl : segLenE.eval (("i", j) :: env) aenv = segLen)
    (hr : segStrideE.eval (("i", j) :: env) aenv = segStride) :
    wAt env aenv posBaseE posStrideE segLenE segStrideE j
      = posSeg posBase segStride posStride segLen j := by
  show posBaseE.eval (("i", j) :: env) aenv
        + segStrideE.eval (("i", j) :: env) aenv
          * ((GExpr.var "i").eval (("i", j) :: env) aenv / segLenE.eval (("i", j) :: env) aenv)
      + posStrideE.eval (("i", j) :: env) aenv
          * ((GExpr.var "i").eval (("i", j) :: env) aenv % segLenE.eval (("i", j) :: env) aenv)
      = _
  rw [hb, hs, hl, hr]
  rfl

/-! ## §2. ★★ THE WINDOW RE-ESTABLISHES `word_clean` -/

/-- **★★ After one whole window, every word wire is back to `|0⟩`.**

The read writes the table row onto the word, the adder consumes it as its addend, and the measured
release returns it — so window `k+1` enters with `SegPre.word_clean` satisfied, which is the
precondition the fold needs and the reason the windows can share one output register.

The four `∉ wires` hypotheses are `Unlookup/Workspace`'s, unchanged: they are properties of the
environment, not of the state, so they survive the read and the add untouched. -/
theorem laWindow_word_clean (env : VarEnv) (aenv : ArrEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hppL : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hppH : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hrelL : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hrelH : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv) :
    (Circ.denote env aenv
        (laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
      (wAt env aenv posBaseE posStrideE segLenE segStrideE j) = false := by
  show (Circ.denote env aenv
      (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      (Circ.denote env aenv rwAdder
        (Circ.denote env aenv
          (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base) s))).1 _
    = false
  exact unlkAt_clears_word env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE _ j hj hinj hppL hppH hrelL hrelH

/-! ## §3. THE SHIPPED INSTANCE

Discharged at the frozen program's window-0 numbers, reusing `Unlookup/Workspace`'s already-proved
footprint and injectivity facts rather than re-deriving them. -/

/-- **★ §1 at the shipped configuration**: the release's five output wires ARE the read's
`{2, 4, 6, 11, 13}`.  So the window releases exactly the register it wrote. -/
theorem shipped_release_matches_read (j : Nat) (hj : j < 5) :
    wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j
      = posSeg 2 9 2 3 j := by
  refine wAt_eq_posSeg envShipped [] _ _ _ _ 2 2 3 9 j rfl rfl rfl rfl

/-- **★★★ THE SHIPPED WINDOW re-establishes `word_clean`**, from any entry state. -/
theorem shipped_laWindow_word_clean (s : DState) (j : Nat) (hj : j < 5) :
    (Circ.denote envShipped []
        (laWindow 5 19 22 2 2 3 9 0 3 900 0
          (.var "W") (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")
          (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh") (.var "tOff")) s).1
      (wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j)
      = false := by
  obtain ⟨h1, h2, h3, h4⟩ := shipped_word_off_powerProducts j hj
  refine laWindow_word_clean envShipped [] 5 19 22 2 2 3 9 0 3 900 0 _ _ _ _ _ _ _ _ _ _ s j
    (by simpa using hj)
    (fun a b ha hb => shipped_wAt_inj a b (by simpa using ha) (by simpa using hb)) h1 h2 h3 h4

/-- **★ …and it is not vacuous through an empty word register**: five distinct wires, all cleared,
and the shipped `pieceLen = 4 ≠ 1` is not the degenerate point where every payload register is zero
bits wide. -/
theorem shipped_window_is_nondegenerate :
    ((List.range 5).map (fun j => posSeg 2 9 2 3 j)) = [2, 4, 6, 11, 13]
    ∧ (4 : Nat) ≠ 1 := by
  constructor <;> decide

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace.wAt_eq_posSeg
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace.laWindow_word_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace.shipped_release_matches_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace.shipped_laWindow_word_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace.shipped_window_is_nondegenerate
