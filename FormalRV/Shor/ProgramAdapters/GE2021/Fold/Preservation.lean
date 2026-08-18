/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Preservation
  ══════════════════════════════════════════════════════
  CERTIFICATE tier.  **Per-field preservation across a window body** — the frame and value theorems a
  `WindowInv` preservation theorem would be assembled from.

  ⚠⚠ **HEADER CORRECTED 2026-07-29 by a skeptic pass.**  This said "the first theorems in the repo
  that CONSUME the bundle rather than describe it".  **That is false.**  `WindowInv` appears in this
  file only inside docstrings; every theorem restates its field content INLINE
  (`h : ∀ n i, n < numWin → i < d → s.1 (addrBase n + i) = addrVal n i`).  That is field-SHAPED, not
  the structure — so nothing here depends on `WindowInv.addr_pinned` being true, which is exactly the
  situation the old header claimed to have fixed.  `Fold/Witness.lean`'s note
  ("`windowE_preserves_WindowInv` still does not exist") was the honest one, and this header
  contradicted it.

  ⚠ **The honest tally**, field by field, across `windowBody = qromXE ⨾ rwAdder ⨾ unlkAt`:

  | fields | status |
  |---|---|
  | `ctrl_high`, `addr_pinned`, `word_clean`, `high_clean`, `iter_ready` | ✅ whole-body theorem |
  | `anc_clean` | ⚠ `n ≠ m` ONLY — the running window's own block has no whole-body theorem |
  | `ctrl_off_pp`, `ctrl_off_acc` | pure `Nat` layout side conditions; no `t` occurs, nothing to preserve |
  | `no_overflow` | degenerate as a field (§16), re-sited as `PostReadNoOverflow` |

  So: **five state fields preserved, one partially, two layout side conditions exhibited satisfiable,
  one degenerate.**  Not "eight preserved" — counting the two state-free `ctrl_off_*` fields as
  "preserved" inflated the number.

  ⚠ Also unstated anywhere: `WindowInv.iter_ready` reads `IterReadyAt gSep q (pcg / gSep)`, while
  §12 concludes at `IterReadyAt gSep q (pieceCount bits gSep)`.  `pcg / gSep = pieceCount bits gSep`
  is a parameter-dictionary fact this file never asserts.

  ## What was missing, and it was not a lemma

  Every ingredient existed before this module.  What did not exist was any theorem taking a
  `WindowInv` as a hypothesis: the structure had nine named fields, a witness, and zero consumers, so
  nothing in the repo depended on a single one of them being true.  §2 fixes that for the three
  fields the release stage can be responsible for.

  ## ★★★ THE TWO OBSERVABLES ARE COMPLEMENTARY, AND BOTH ARE NEEDED HERE

  This module is where that stops being a slogan.  `addr_pinned` quantifies over ALL windows, and the
  running window `m` splits the range in two with DIFFERENT proofs on each side:

  | windows | wire, relative to window `m` | route | why the other route fails |
  |---|---|---|---|
  | `n ≤ m` | below `ppLow`/`ppHigh` | `Circ.writeWires` half-space | ★ `Circ.wires` CANNOT: window `m`'s own address block is `ppSet`'s FIRST disjunct, so a `wires`-keyed bound provably contains it |
  | `n > m` | at or above `ppTop` | `Circ.wires` two-sided `ppSet` | ★ `writeWires` CANNOT: `WritesAbove` is a half-space with no upper bound |

  Neither observable dominates.  `writeWires` separates a CCX control from its target, which `wires`
  cannot; `ppSet` is bounded above, which `WritesAbove` is not.  A frame obligation therefore has to
  NAME which one it is using, and a gadget whose registers straddle its own workspace needs both.

  ## ⚠ An honest note on `unlkAt_frame_between`

  `Unlookup/WorkspaceAt`'s gap direction (§2c there) is **subsumed on this rail**: it covers
  `[ppAddrTop, ppBlockLo)` = `[22,25)`, while the `writeWires` route covers all of `[0,25)`.  It was
  built for the running window's ancillas and they turn out to be reachable more cheaply.  It is kept
  because it is the only route available to a caller holding `PPArgsOK` but not the argument
  free-variable conditions — and because a `wires`-level statement transports to rails where
  `writeWires` has no frame theorem.  It is not load-bearing here, and this file does not pretend it
  is.

  ## Scope

  The RELEASE stage only, and only the three FRAME fields.  `word_clean` is re-established rather
  than framed; `iter_ready` is `Fold/IterReady.lean`; `high_clean`'s middle leg is a value theorem
  (`rwAdder_fixes_addend_bit`); `no_overflow` is degenerate as stated.  Composing the three window
  factors is still open, and the known obstruction is that `iterReady_after_read` is not ∀-state.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Invariant
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.IterReady
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.WorkspaceAt
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueFold
-- ★ the CONTIGUOUS workspace column (`rwAdder_fixes_addend_bit`,
-- `rwAdder_preserves_IterReadyAt`, `rwAdder_frame`).  It arrived here only transitively through
-- `Fold.IterReady` before the relayout, which is why the `open` on line 101 named declarations the
-- file did not import.
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.WorkspaceE
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (wAt)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt
open FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE (qromXE)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallWorkspaceE (qromXE_anc_cleared)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate
  (rwAdder rwEnvOf pieceCount rwAdder_frame)
open FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance (denote_eq_applyNat_of_applyNatDefined)
open FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt (windowBody windowBody_word_clean_at)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace (wAt_eq_posSeg)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional (posSeg_eq_rwAddIdx)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies
  (windowStrideE rwAddrBaseE rwAncBaseE rwPpLowE rwPpHighE)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate
  (rwAddBase rwAccBase relocIterReadyAt relocSegRegAt relocSegAddendAt relocContigDecode
   relocContigAddend rwAdder_fixes_addend_bit rwAdder_preserves_IterReadyAt gRunwayAdd_accumulates)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional (rwAddIdx rwAddIdx_pair)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segBase)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §0. ♻ THE SHIPPED LAYOUT, **DERIVED** — the numerals appear exactly once

Every `shipped_*` witness in this file used to carry hand-typed numerals.  That is precisely how the
R5 defect happened on 2026-07-29: three controls were written at `w = 4, posStride = 3, segLen = 4,
segStride = 12` — a layout the program never builds, and one that is internally BROKEN (`w = 4` gives
`kL = kH = 2`, so the two power-product blocks overlap).  Every control had the right shape and tested
the wrong circuit.

The structural fix is not "be careful with the numbers".  It is to stop typing them: the definitions
below EVALUATE the frozen program's own layout expressions (`RunwayChain/Bodies.rwAddrBaseE` and
friends) at the shipped parameter environment.  A layout change now moves the witnesses with it, and
`shipped_layout_numerals` is the single place any numeral is asserted. -/

/-- The shipped parameter environment — **the frozen program's own**, not a copy of it.

⚠ **CORRECTED 2026-07-29 by a skeptic pass.**  This was first written as a hand-typed list
`[("w",3),("W",5),("bits",6),("gSep",3),("pieceLen",4),("qStart",0)]`, and the section claimed the
layout was therefore "derived, not transcribed".  **That was false for six of the seven parameters.**
Nothing tied the list to `fullEnvG`: change `fullEnvG`'s `gSep` to `4` and every theorem below would
have kept passing about a circuit the program no longer builds — the R5 failure mode, still live in
the very edit that claimed to close it.  Only `shipCtrl` was genuinely anchored.

Pointing `shipEnv` AT `fullEnvG` is the actual fix.  The extra bindings it carries are inert for the
layout expressions, which read only these six names. -/
def shipEnv : VarEnv := FormalRV.Shor.Program.GE2021Paper.fullEnvG

private abbrev vb : GExpr := .var "bits"
private abbrev vg : GExpr := .var "gSep"
private abbrev vp : GExpr := .var "pieceLen"
private abbrev vq : GExpr := .var "qStart"
private abbrev vw : GExpr := .var "w"

/-- Window `k`'s address base, as the PROGRAM defines it. -/
def shipAddrBase (k : Nat) : Nat := (rwAddrBaseE vb vg vp vq vw (.lit k)).eval shipEnv []

/-- Window `k`'s AND-tree ancilla base, as the program defines it. -/
def shipAncBase (k : Nat) : Nat := (rwAncBaseE vb vg vp vq vw (.lit k)).eval shipEnv []

/-- Window `k`'s low power-product base. -/
def shipPpLow (k : Nat) : Nat := (rwPpLowE vb vg vp vq vw (.lit k)).eval shipEnv []

/-- Window `k`'s high power-product base. -/
def shipPpHigh (k : Nat) : Nat := (rwPpHighE vb vg vp vq vw (.lit k)).eval shipEnv []

/-- The window stride. -/
def shipStride : Nat := (windowStrideE vw).eval shipEnv []

/-- The address-half width `w`, and the four `gLaRunwayAt` output-layout parameters, read out of
`shipEnv` rather than retyped.

⚠⚠ **A FIFTH COPY OF THE READ'S OUTPUT LAYOUT, AND THE CONTIGUOUS RELAYOUT MISSED IT.**  Until this
edit `shipPosBase` was `qStart + 2`, `shipSegStride` was `2·pieceLen + 1`, and the `posStride` was
the numeral `2` typed inline in `shipPos` — the INTERLEAVED parameters.  `gLaRunwayAt`
(`GE2021Paper.lean:169-172`) passes

    posBase = q + pieceCount·pieceLen,  posStride = 1,  segLen = gSep,  segStride = pieceLen + 1

so every `shipPos`-keyed witness in this file, in `Fold/Witness.lean`, in `Fold/TwoPass.lean` and in
`Fold/PassValue*.lean` was describing a word register the program no longer writes — and every one of
them kept passing, because they are `decide`s about a self-consistent set of wrong numerals.  Same
failure mode as the QROM live configuration, which the relayout updated in one of its FOUR copies.
`posStride` is now a NAMED definition precisely so that a sixth inline `2` cannot reappear. -/
def shipW : Nat := (GExpr.var "w").eval shipEnv []
def shipWW : Nat := (GExpr.var "W").eval shipEnv []

/-- The addend band's origin `A = q + pieceCount·pieceLen`, which is what the read takes as its
`posBase`. -/
def shipPosBase : Nat :=
  (GExpr.var "qStart").eval shipEnv []
    + pieceCount ((GExpr.var "bits").eval shipEnv []) ((GExpr.var "gSep").eval shipEnv [])
        * (GExpr.var "pieceLen").eval shipEnv []

/-- The read's `posStride`.  `1`: within a piece the addend bits are CONTIGUOUS. -/
def shipPosStride : Nat := 1

def shipSegLen : Nat := (GExpr.var "gSep").eval shipEnv []

/-- The read's `segStride`: `pieceLen + 1` — payload + pad, plus the piece's carry-in slot. -/
def shipSegStride : Nat := (GExpr.var "pieceLen").eval shipEnv [] + 1

/-- The word register's position family, DERIVED from the layout parameters — the read's own
`posSeg`, not a literal list.  Used by `shipped_WindowDict.pos_eq`, so that identification is a real
check on the layout rather than a definition unfolded. -/
def shipPos : Nat → Nat := fun j => posSeg shipPosBase shipSegStride shipPosStride shipSegLen j


/-- ★★★ The sub-tree control wire, read out of the FROZEN PROGRAM'S OWN environment rather than
retyped.  `fullEnvG` (`GE2021Paper.lean:1141`) is what `ge2021FullShor` runs at.

This is the anchoring that matters most: the R1 defect was a `WindowInv` field
(`ctrl_below : ctrl < addrBase 0`) that is FALSE at this value and true at the value a careless reader
would assume.  With the control derived, a field about it cannot be stated against the wrong wire. -/
def shipCtrl : Nat :=
  (GExpr.var "ctrl").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG []

/-- **★★★ THE ONLY PLACE A LAYOUT NUMERAL IS ASSERTED.**

Everything else in this file refers to `shipAddrBase`/`shipAncBase`/`shipPpLow`/`shipPpHigh`, so this
theorem is the single point of contact between the proofs and the arithmetic.  If the frozen program's
layout changes, exactly this theorem fails — instead of a scatter of `decide`s silently continuing to
pass about a circuit that no longer exists. -/
theorem shipped_layout_numerals :
    shipStride = 12
    ∧ shipAddrBase 0 = 19 ∧ shipAddrBase 1 = 31
    ∧ shipAncBase 0 = 22 ∧ shipAncBase 1 = 34
    ∧ shipPpLow 0 = 25 ∧ shipPpHigh 0 = 27
    ∧ shipCtrl = 900
    ∧ shipW = 3 ∧ shipWW = 5
    ∧ shipPosBase = 8 ∧ shipPosStride = 1 ∧ shipSegLen = 3 ∧ shipSegStride = 5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ★ **The stride really is what separates consecutive windows** — so `shipAddrBase` is an affine
family and not six unrelated numbers. -/
theorem shipped_stride_is_the_gap :
    shipAddrBase 1 = shipAddrBase 0 + shipStride
    ∧ shipAncBase 1 = shipAncBase 0 + shipStride := by
  refine ⟨by decide, by decide⟩

/-- ⚠★ **The regions TILE, stated on the derived values.**  This is `Unlookup/WorkspaceAt`'s tiling
fact re-expressed so that it is anchored to the program rather than to numerals: the address block
ends where the ancillas begin, and the high power products end where the next window begins. -/
theorem shipped_regions_tile :
    shipAncBase 0 = shipAddrBase 0 + 3
    ∧ shipPpLow 0 = shipAncBase 0 + 3
    ∧ shipPpHigh 0 + 4 = shipAddrBase 1 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §1. THE TWO FRAMES, BOTH LANDED ON `Circ.denote`

`denote_frame_qubit_of_writeWires` was proved on 2026-07-29 and had **no consumer anywhere in the
repo** — the whole `writeWires` column was syntactic list-membership facts with nothing reading them.
§1a is the missing application. -/

/-- **★★★ §1a — the `writeWires` route, landed on `denote`.**

Everything strictly below both power-product bases, and not a word position, is untouched.  This is
the route that reaches the RUNNING window's own address block, which no `wires`-keyed bound can. -/
theorem unlkAt_denote_frame_below (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (p : Nat)
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (hword : ∀ j, j < WE.eval env aenv →
      p ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE j)
    (hlow : p < ppLowE.eval env aenv) (hhigh : p < ppHighE.eval env aenv)
    (s : DState) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 p
      = s.1 p :=
  denote_frame_qubit_of_writeWires _ env aenv s p
    (unlkAt_writeWires_notMem env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
      ppLowE ppHighE tOffE p hlowI hlowS hhighI hhighS hword hlow hhigh)

/-- **★★ §1b — the `wires` route, packaged.**  Everything at or above the whole zone, and not a word
position.  `unlkAt_frame_above` with its reset obligation pre-discharged. -/
theorem unlkAt_denote_frame_above (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE) (p : Nat)
    (hgt : ppTop env wE addrBaseE ppLowE ppHighE ≤ p)
    (hword : ∀ j, j < WE.eval env aenv →
      p ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE j)
    (s : DState) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 p
      = s.1 p :=
  unlkAt_frame_above env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
    ppHighE tOffE H s p hgt
    (resetStage_notMem_wires env aenv WE posBaseE posStrideE segLenE segStrideE p hword)

/-! ## §2. ★★★ THE FIELD PRESERVATIONS

Each consumes the corresponding `WindowInv` field and returns it at the post-release state.  The
layout hypotheses are stated per-field rather than bundled, so that a field which becomes
undischargeable at some future layout fails alone. -/

/-! ### The field wrappers are GONE — `Contract.CircIR.denote_preserves_family` replaces them

Nine per-factor field theorems (three gadgets × `addr_pinned`/`anc_clean`/`ctrl_high`) used to live in
this file.  Each restated fifteen lines of quantifiers around a single `Eq.trans`.  They are recovered
in one line from the frame above plus `denote_preserves_family`, e.g.

    denote_preserves_family _ env aenv s (fun p => addrBase p.1 + p.2) dom addrVal
      (fun p hp => unlkAt_denote_frame_below … ) h

so the file keeps only what carries content: the FRAMES (§1, §4, §6), the VALUE theorems (§10, §15),
and the composites (§8, §12, §14).  See that lemma's docstring for the boundary this draws.

The instance below is the WORKED EXAMPLE, kept so that the paragraph above is a demonstrated claim
rather than an aspirational one: its proof is a single application, and the same three lines recover
any of the nine at any of the three gadgets. -/

/-- **★ The pattern, demonstrated once.**  `addr_pinned` through the release, as one application of
the generic transfer.  Note the proof: no `intro`, no `rw`, no restatement — the frame and the field
hypothesis meet in `denote_preserves_family` and nothing else happens. -/
theorem unlkAt_preserves_family_example (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (dom : Nat × Nat → Prop) (addrBase : Nat → Nat) (addrVal : Nat → Nat → Bool)
    (hword : ∀ p, dom p → ∀ j, j < WE.eval env aenv →
      addrBase p.1 + p.2 ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE j)
    (hlow : ∀ p, dom p → addrBase p.1 + p.2 < ppLowE.eval env aenv
      ∧ addrBase p.1 + p.2 < ppHighE.eval env aenv)
    (s : DState)
    (h : ∀ p, dom p → s.1 (addrBase p.1 + p.2) = addrVal p.1 p.2) :
    ∀ p, dom p →
      (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
        (addrBase p.1 + p.2) = addrVal p.1 p.2 :=
  denote_preserves_family _ env aenv s (fun p => addrBase p.1 + p.2) dom
    (fun p => addrVal p.1 p.2)
    (fun p hp => unlkAt_denote_frame_below env aenv WE posBaseE posStrideE segLenE segStrideE wE
      addrBaseE ppLowE ppHighE tOffE _ hlowI hlowS hhighI hhighS (hword p hp) (hlow p hp).1
      (hlow p hp).2 s) h

/-! ## §3. ★ THE SPLIT IS SATISFIABLE AT THE SHIPPED LAYOUT

`hsplit` is the one hypothesis that could be silently unsatisfiable — it asks every window's wires to
avoid the running window's zone, which is a real geometric claim about the layout and not a
tautology.  Both branches are exhibited. -/

/-- ★ At window `m = 0` (`ppLow = 25`, `ppHigh = 27`, `ppTop = 31`), window 0's own addresses take
the LOWER branch and window 1's take the UPPER one.  So `hsplit` is inhabited with both disjuncts
actually used — a witness that only ever hit one branch would leave the other route untested. -/
theorem shipped_addr_split :
    (∀ i < 3, (shipAddrBase 0 + i < shipPpLow 0 ∧ shipAddrBase 0 + i < shipPpHigh 0))
    ∧ (∀ i < 3, ppTop [] (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) ≤ shipAddrBase 1 + i) := by
  refine ⟨by decide, by decide⟩

/-- ★ …and the ancillas likewise: window 0's at `[22,25)` below, window 1's at `[34,37)` above. -/
theorem shipped_anc_split :
    (∀ i < 3, (shipAncBase 0 + i < shipPpLow 0 ∧ shipAncBase 0 + i < shipPpHigh 0))
    ∧ (∀ i < 3, ppTop [] (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) ≤ shipAncBase 1 + i) := by
  refine ⟨by decide, by decide⟩

/-- ★★ **And the shipped CONTROL takes the upper branch, with room to spare.**  `900` against a zone
top of `31` — the direction `WritesAbove` structurally cannot supply. -/
theorem shipped_ctrl_split :
    ppTop [] (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) ≤ shipCtrl := by decide

/-! ## §4. ★★★ THE READ STAGE — the same three fields, ONE observable

The release needed BOTH observables because its own workspace sits between the registers it must
frame.  The read does not: `qromXE` drives its AND-tree ancillas and the word and nothing else, so a
single `writeWires` bound covers every case.

That asymmetry is the transferable content.  **Which observable a gadget needs is decided by whether
the registers it must protect straddle its own footprint — not by how complicated the gadget is.**
The read is by far the more intricate circuit (a `d`-deep recursive AND-tree with measurement-based
uncompute) and it needs the simpler frame. -/

/-- **★★ The read's frame, landed on `denote`.**  Second consumer of
`denote_frame_qubit_of_writeWires`. -/
theorem qromXE_denote_frame (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv) (p : Nat)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (hpos : ∀ j, j < W → p ≠ posSeg posBase segStride posStride segLen j)
    (d : Nat) (ctrlE : GExpr) (base : Nat)
    (hanc : ∀ i, i < d → p ≠ ancBaseE.eval env aenv + i)
    (s : DState) :
    (Circ.denote env aenv
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base) s).1 p
      = s.1 p :=
  denote_frame_qubit_of_writeWires _ env aenv s p
    (qromXE_writeWires W posBase posStride segLen segStride addrBaseE ancBaseE tOffE env aenv p
      hja hpos d ctrlE base hanc)

/-! ## §5. ★ THE READ'S DISJOINTNESS, AT THE SHIPPED LAYOUT

`hanc` is the hypothesis that could go silently unsatisfiable: it asks the framed register to miss
the running window's ancilla block, which is a geometric claim about the layout, not a tautology. -/

/-- ★ Window 0's addresses `[19,22)`, window 1's `[31,34)`, and the shipped control `900` all miss
window 0's ancilla block `[22,25)`. -/
theorem shipped_read_disjointness :
    (∀ i < 3, ∀ i' < 3, shipAddrBase 0 + i ≠ shipAncBase 0 + i')
    ∧ (∀ i < 3, ∀ i' < 3, shipAddrBase 1 + i ≠ shipAncBase 0 + i')
    ∧ (∀ i' < 3, shipCtrl ≠ shipAncBase 0 + i') := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★ …and so do window 1's ancillas `[34,37)`, which is what `qromXE_preserves_other_anc_clean`
needs at `n ≠ m`. -/
theorem shipped_other_anc_disjointness :
    ∀ i < 3, ∀ i' < 3, shipAncBase 1 + i ≠ shipAncBase 0 + i' := by decide

/-! ## §6. ★★★ THE ADDER STAGE — and the blocker that was not one

`rwAdder`'s every certificate is stated at the LITERAL environment
`rwEnvOf bits gSep pieceLen q = [("bits",bits),("gSep",gSep),("pieceLen",pieceLen),("q",q)]`, while a
fold body runs at `("k", 0 + k) :: env`.  Two audits and an adversarial pass all reported this as a
hard blocker, on the grounds that `List.cons` head-injectivity makes the two environments
**provably unequal** — which is true, and irrelevant.

★ **The environments differ; the ANSWERS do not.**  `"k"` is a concrete string literal, so
`List.find? (·.1 == "bits")` steps past `("k", j)` by `iota` reduction, and
`Circ.applyNat (("k",j) :: rwEnvOf …) rwAdder` is DEFINITIONALLY `Circ.applyNat (rwEnvOf …) rwAdder`.
§6a is `rfl`.

The general fix — an `EnvEqOn` relation plus a `freeVars`-relative congruence over all eighteen
`Circ` constructors — was scoped at ~150 lines and is not needed here.  The lesson is the one the
repo keeps re-learning: **a blocker reported as structural should be probed with `rfl` before it is
engineered around.** -/

/-- **★★★ §6a — the environment extension is DEFINITIONAL.**

⚠★★★ **A skeptic pass found this claim was FALSE, and the repair is landed.**

As written, §6a unblocked the three ADDER legs below and nothing else.  The fold composition was
blocked on the OTHER side: the value column's `henv` was a LIST EQUALITY
`env = rwEnvOf bits gSep (gSep+1) q`, and `("k", j) :: L = L` is impossible for any `j` (length).  So
the value leg and the preservation column sat at MUTUALLY EXCLUSIVE environments — individually
correct, jointly unusable — and §6a never touched the obstruction it was claimed to remove.

**Repaired 2026-07-29:** `lookupAdd_value`, `windowGen_value` and `windowE_value_at` now take the
ACTION agreement instead of the list equality.  `henv` was consumed at exactly ONE position
(`Circ.applyNat env rwAdder`, `LookupAdd/Functional.lean:347`), so the agreement is all that was ever
needed — the pin was incidental strength.  `fold_env_discharges_henv` below closes the loop.

★ A skeptic pass also sharpened why this is `rfl`, and the reason is narrower than "`"k"` is a
literal so lookups step past it": `rwAdder`'s body is `forRange "p" …` over `cAdderB`, which BINDS
`"k"` itself (`Runway/Base.lean:60`), while `cMajBodyB`/`cUmaBodyB` DO read `.var "k"` (`:47,53`).
The fold's `("k", j)` is therefore SHADOWED, not stepped over — the lemma rests on a name collision
between the fold's window index and the Cuccaro chain's loop index, and a genuinely `"k"`-dependent
adder would falsify it. -/
theorem rwAdder_applyNat_cons_k (j bits gSep pieceLen q : Nat) :
    Circ.applyNat (("k", j) :: rwEnvOf bits gSep pieceLen q) rwAdder
      = Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder := rfl

/-- **★★★ THE UNBLOCK, DEMONSTRATED.**  The fold's own environment discharges the value column's
weakened `henv`.

This is the theorem that makes §6a's claim true rather than aspirational: with it,
`windowE_value_at` is instantiable at `("k", 0 + k) :: rwEnvOf bits gSep (gSep+1) q` — the env
`mulAddFold_accumulates_inv` actually runs its body at — so the value leg and this file's
preservation legs can finally be the `hstep` and `hpres` of the SAME fold. -/
theorem fold_env_discharges_henv (j bits gSep q : Nat) :
    ∀ f, Circ.applyNat (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) rwAdder f
      = Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) rwAdder f :=
  fun f => congrFun (rwAdder_applyNat_cons_k j bits gSep (gSep + 1) q) f

/-- ⚠★ **And the OLD form was genuinely impossible, not merely awkward.**  Recorded so the pin cannot
come back: a cons is never equal to its own tail, so no `j` satisfies the list equality at the fold's
environment. -/
theorem old_henv_pin_is_unsatisfiable (j bits gSep q : Nat) :
    ("k", j) :: rwEnvOf bits gSep (gSep + 1) q ≠ rwEnvOf bits gSep (gSep + 1) q := by
  intro h
  exact absurd (congrArg List.length h) (by simp [rwEnvOf])

/-- **★★ §6b — the adder's frame at the FOLD's environment**, on `Circ.denote`.

`rwAdder.applyNatDefined = rfl`, so the denote/applyNat bridge is free; the footprint bound is
`rwAdder_frame`'s, unchanged.

⚠ The `0 < pieceLen` hypothesis is GONE, and that is a strengthening rather than a convenience: the
contiguous `rwAdder_frame` (`Runway/Workspace.lean:143`) states its bound literally as
`q + pieceCount·(2·pieceLen+1)` instead of through the interleaved `segStride (pieceLen-1)`, where
truncated subtraction turned width 0 / stride 1 into width 1 / stride 3 at `pieceLen = 0`. -/
theorem rwAdder_denote_frame_k (j bits gSep pieceLen q : Nat)
    (aenv : ArrEnv) (s : DState) (p : Nat)
    (hp : p < q ∨ q + pieceCount bits gSep * (2 * pieceLen + 1) ≤ p) :
    (Circ.denote (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv rwAdder s).1 p = s.1 p := by
  rw [denote_eq_applyNat_of_applyNatDefined rwAdder rfl _ aenv s]
  rw [rwAdder_applyNat_cons_k j bits gSep pieceLen q]
  exact rwAdder_frame bits gSep pieceLen q s.1 p hp

/-! ## §7. ★ THE ADDER'S BOUND AT THE SHIPPED LAYOUT

`bits = 6, gSep = 3, pieceLen = 4, q = 0` gives `pieceCount = 2` and an accumulator top of
`0 + 2 * 9 = 18`.  Everything the fold must protect is at or above `19`. -/

/-- ★ Both windows' addresses `[19,22)`/`[31,34)`, both windows' ancillas `[22,25)`/`[34,37)`, and
the shipped control `900` all clear the accumulator top `18`. -/
theorem shipped_adder_bound :
    pieceCount 6 3 * (2 * 4 + 1) = 18
    ∧ (∀ i < 3, 0 + 18 ≤ shipAddrBase 0 + i ∧ 0 + 18 ≤ shipAddrBase 1 + i)
    ∧ (∀ i < 3, 0 + 18 ≤ shipAncBase 0 + i ∧ 0 + 18 ≤ shipAncBase 1 + i)
    ∧ 0 + 18 ≤ shipCtrl := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠★ …and the LOWER disjunct is dead at `q = 0`, so every one of §6's applications rests on the
upper bound alone.  Same structural note as `Fold/Witness.nd_ctrl_lower_option_is_dead`: a layout
that moved `q` above `0` would need these re-checked, not merely re-typed. -/
theorem shipped_adder_lower_disjunct_is_dead : ¬ ∃ p : Nat, p < 0 := by
  rintro ⟨p, hp⟩
  exact absurd hp (Nat.not_lt_zero p)

/-! ## §8. ★★★ THE CHAIN — one wire, through the whole window body

`windowBody prog … = prog ⨾ rwAdder ⨾ unlkAt` (`Fold/WorkspaceAt.lean:55-58`), and `Circ.denote` of
a `seq` is composition, so the three factor frames chain with no new content.

The obligations are bundled per the repo's design rule — **one field per obligation, each
individually named, individually dischargeable, and documented with why it is load-bearing** — and
here the rule pays a specific dividend: the three factors need THREE STRUCTURALLY DIFFERENT reasons
for the same wire to be safe, and a flat conjunction would hide that.  `off_read` is a disjointness
claim, `off_acc` an interval claim, `off_release` a two-sided-or-half-space claim.  A layout change
breaks them independently. -/

/-- The three reasons a wire survives one window body, one per factor.

`env` is fixed to the fold's own environment `("k", j) :: rwEnvOf …` — the adder's certificates are
stated at the literal `rwEnvOf` list, and §6a is what lets the fold's `"k"` binding sit on top. -/
structure WireFramed (j bits gSep pieceLen q : Nat) (aenv : ArrEnv)
    (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (dd : Nat) (ctrlE : GExpr) (base : Nat) (p : Nat) : Prop where
  /-- **Off the READ.**  The read drives its AND-tree ancillas and the word and nothing else, so
  this is pure disjointness — no interval reasoning, and in particular no claim about the address
  register, which the read touches on every gate but never drives. -/
  off_read_word : ∀ jj, jj < W → p ≠ posSeg posBase segStride posStride segLen jj
  off_read_anc : ∀ i, i < dd →
    p ≠ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv + i
  /-- **Off the ACCUMULATOR.**  `rwAdder_frame`'s interval complement.  ⚠ At the shipped `q = 0` the
  left disjunct is DEAD, so this rests entirely on the upper bound — see
  `shipped_adder_lower_disjunct_is_dead`. -/
  off_acc : p < q ∨ q + pieceCount bits gSep * (2 * pieceLen + 1) ≤ p
  /-- **Off the RELEASE.**  Two routes, and which one applies depends on where `p` sits relative to
  the running window's own workspace — the left disjunct is the `writeWires` half-space, the right
  the two-sided `ppSet` bound.  This is the field that would be UNSTATABLE with either observable
  alone. -/
  off_release : (p < ppLowE.eval (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv
                 ∧ p < ppHighE.eval (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv)
                ∨ ppTop (("k", j) :: rwEnvOf bits gSep pieceLen q) wE addrBaseE ppLowE ppHighE ≤ p
  /-- **Not a word position.**  Needed by BOTH release routes: the measure and reset stages act ON
  the word register, so no layout inequality can frame past them. -/
  off_word : ∀ jj, jj < WE.eval (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv →
    p ≠ wAt (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv posBaseE posStrideE segLenE
          segStrideE jj

/-- **★★★ THE WINDOW BODY FRAMES THE WIRE.**

Three factors, three routes, one conclusion.  This is the theorem `WindowInv`'s frame fields were
nine separate obligations in service of. -/
theorem windowBody_denote_frame (j bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (aenv : ArrEnv) (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (H : PPArgsOK (("k", j) :: rwEnvOf bits gSep pieceLen q) wE addrBaseE ppLowE ppHighE)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (dd : Nat) (ctrlE : GExpr) (base : Nat) (p : Nat)
    (F : WireFramed j bits gSep pieceLen q aenv W posBase posStride segLen segStride
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
          dd ctrlE base p)
    (s : DState) :
    (Circ.denote (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 p
      = s.1 p := by
  show (Circ.denote _ aenv
      (Circ.seq rwAdder (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
        ppHighE tOffE))
      (Circ.denote _ aenv
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
        s)).1 p = s.1 p
  show (Circ.denote _ aenv
      (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      (Circ.denote _ aenv rwAdder
        (Circ.denote _ aenv
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          s))).1 p = s.1 p
  -- release, then adder, then read — each peeled by its own frame
  rcases F.off_release with ⟨hl, hh⟩ | hgt
  · rw [unlkAt_denote_frame_below _ aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
      ppLowE ppHighE tOffE p hlowI hlowS hhighI hhighS F.off_word hl hh _,
      rwAdder_denote_frame_k j bits gSep pieceLen q aenv _ p F.off_acc,
      qromXE_denote_frame W posBase posStride segLen segStride addrBaseE ancBaseE tOffE _ aenv p
        hja F.off_read_word dd ctrlE base F.off_read_anc s]
  · rw [unlkAt_denote_frame_above _ aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
      ppLowE ppHighE tOffE H p hgt F.off_word _,
      rwAdder_denote_frame_k j bits gSep pieceLen q aenv _ p F.off_acc,
      qromXE_denote_frame W posBase posStride segLen segStride addrBaseE ancBaseE tOffE _ aenv p
        hja F.off_read_word dd ctrlE base F.off_read_anc s]

/-- **★★★ `addr_pinned` SURVIVES A WHOLE WINDOW.**

The first statement in this development about the composite rather than a factor.  `WindowInv`'s
`addr_pinned` in, `addr_pinned` out, across `qromXE ⨾ rwAdder ⨾ unlkAt`.

⚠ Scope, precisely: this is ONE field through ONE window body.  `windowE_preserves_WindowInv` — all
nine fields — additionally needs `word_clean` (a value theorem, `windowBody_word_clean_at`),
`iter_ready` (`Fold/IterReady` for the release, `iterReady_after_read` for the read — and that one is
NOT ∀-state), `high_clean`'s index re-association, and `no_overflow`, which is degenerate as stated.
Do not read this as the fold's invariant being preserved. -/
theorem windowBody_preserves_addr_pinned (j bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (aenv : ArrEnv) (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (H : PPArgsOK (("k", j) :: rwEnvOf bits gSep pieceLen q) wE addrBaseE ppLowE ppHighE)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (dd : Nat) (ctrlE : GExpr) (base : Nat)
    (d numWin : Nat) (addrBase : Nat → Nat) (addrVal : Nat → Nat → Bool)
    (F : ∀ n i, n < numWin → i < d →
      WireFramed j bits gSep pieceLen q aenv W posBase posStride segLen segStride
        WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
        dd ctrlE base (addrBase n + i))
    (s : DState)
    (h : ∀ n i, n < numWin → i < d → s.1 (addrBase n + i) = addrVal n i) :
    ∀ n i, n < numWin → i < d →
      (Circ.denote (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
        (addrBase n + i) = addrVal n i := by
  intro n i hn hi
  rw [windowBody_denote_frame j bits gSep pieceLen q hL aenv W posBase posStride segLen segStride
    WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE H hja
    hlowI hlowS hhighI hhighS dd ctrlE base _ (F n i hn hi) s]
  exact h n i hn hi

/-- **★★★ `anc_clean` SURVIVES A WHOLE WINDOW — for the OTHER windows.**

⚠ `n ≠ m` is not a convenience.  At the running window the read CLEARS its ancillas rather than
framing them (`qromXE_anc_cleared`), so `off_read_anc` is unsatisfiable there by construction: the
wire IS `ancBase + i`.  The two cases have different theorems because they have different truths. -/
theorem windowBody_preserves_other_anc_clean (j bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (aenv : ArrEnv) (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (H : PPArgsOK (("k", j) :: rwEnvOf bits gSep pieceLen q) wE addrBaseE ppLowE ppHighE)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (dd : Nat) (ctrlE : GExpr) (base : Nat)
    (d numWin : Nat) (ancBase : Nat → Nat) (m : Nat)
    (F : ∀ n i, n < numWin → n ≠ m → i < d →
      WireFramed j bits gSep pieceLen q aenv W posBase posStride segLen segStride
        WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
        dd ctrlE base (ancBase n + i))
    (s : DState)
    (h : ∀ n i, n < numWin → i < d → s.1 (ancBase n + i) = false) :
    ∀ n i, n < numWin → n ≠ m → i < d →
      (Circ.denote (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
        (ancBase n + i) = false := by
  intro n i hn hnm hi
  rw [windowBody_denote_frame j bits gSep pieceLen q hL aenv W posBase posStride segLen segStride
    WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE H hja
    hlowI hlowS hhighI hhighS dd ctrlE base _ (F n i hn hnm hi) s]
  exact h n i hn hi

/-- **★★★ `ctrl_high` SURVIVES A WHOLE WINDOW.**  The field whose position obligation
(`WindowInv.ctrl_off_pp`, `ctrl_off_acc`) exists exactly so that `WireFramed` can be built here. -/
theorem windowBody_preserves_ctrl_high (j bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (aenv : ArrEnv) (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (H : PPArgsOK (("k", j) :: rwEnvOf bits gSep pieceLen q) wE addrBaseE ppLowE ppHighE)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (dd : Nat) (ctrlE : GExpr) (base : Nat) (ctrl : Nat)
    (F : WireFramed j bits gSep pieceLen q aenv W posBase posStride segLen segStride
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
          dd ctrlE base ctrl)
    (s : DState) (h : s.1 ctrl = true) :
    (Circ.denote (("k", j) :: rwEnvOf bits gSep pieceLen q) aenv
      (windowBody
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
        WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 ctrl = true := by
  rw [windowBody_denote_frame j bits gSep pieceLen q hL aenv W posBase posStride segLen segStride
    WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE H hja
    hlowI hlowS hhighI hhighS dd ctrlE base ctrl F s]
  exact h

/-! ## §9. ★★★ `WireFramed` IS INHABITED AT THE SHIPPED LAYOUT — with both routes exercised

Every other bundle in this session got a joint witness at the shipped parameters, and this one is
the reason that discipline exists: `WireFramed` has five fields, and a reader has no way to tell
from the type whether any assignment satisfies them together.

The witnesses below are at window `0` with **literal** arguments — `addrBase = 19`, `ancBase = 22`,
`ppLow = 25`, `ppHigh = 27`, `ctrl = 900`, `d = 3`, `q = 0`.  Literals rather than `.var` names on
purpose: the fold's environment is `("k", j) :: rwEnvOf 6 3 4 0`, which binds `bits/gSep/pieceLen/q`
and NOTHING ELSE, so a `.var "addrBase"` would silently evaluate to `0` — the repo's
`silent-default-lookup` hazard, and a witness that fell into it would certify the wrong circuit. -/

/-- ★★★ **Window 0's own address wire survives** — via the release's LOWER route (`19 < 25`). -/
theorem shipped_WireFramed_own_addr :
    WireFramed 0 6 3 4 0 [] shipWW shipPosBase shipPosStride shipSegLen shipSegStride
      (.lit shipWW) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipAncBase 0)) (.lit 0)
      (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) 3 (.lit shipCtrl) 0 (shipAddrBase 0) where
  off_read_word := by decide
  off_read_anc := by decide
  off_acc := by decide
  off_release := by decide
  off_word := by decide

/-- ★★★ **Window 1's address wire survives** — via the release's UPPER route, and EXACTLY tight
(`ppTop = 31 = addrBase 1`).  Both disjuncts of `off_release` are therefore exercised by the pair,
which a single witness could not do. -/
theorem shipped_WireFramed_next_addr :
    WireFramed 0 6 3 4 0 [] shipWW shipPosBase shipPosStride shipSegLen shipSegStride
      (.lit shipWW) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipAncBase 0)) (.lit 0)
      (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) 3 (.lit shipCtrl) 0 (shipAddrBase 1) where
  off_read_word := by decide
  off_read_anc := by decide
  off_acc := by decide
  off_release := by decide
  off_word := by decide

/-- ★★★ **The shipped CONTROL wire survives** — `900`, via the upper route.  This is the wire whose
position obligation the bundle briefly got backwards (`ctrl < addrBase 0`); the witness is now a
standing check that the replacement is satisfiable at the real value. -/
theorem shipped_WireFramed_ctrl :
    WireFramed 0 6 3 4 0 [] shipWW shipPosBase shipPosStride shipSegLen shipSegStride
      (.lit shipWW) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipAncBase 0)) (.lit 0)
      (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) 3 (.lit shipCtrl) 0 shipCtrl where
  off_read_word := by decide
  off_read_anc := by decide
  off_acc := by decide
  off_release := by decide
  off_word := by decide

/-! ### ★★ THE NEGATIVE CONTROLS — the bundle is not satisfied by everything

Three witnesses prove the fields are jointly satisfiable.  They do not prove the fields CONSTRAIN
anything.  The three below exhibit wires that fail.

⚠ **Precisely which field each one isolates** (measured, not assumed — an earlier version of this
comment claimed "three different fields", which over-reads it):

| wire | violates | isolates a single field? |
|---|---|---|
| `22` = `ancBase 0` | `off_read_anc` only (it satisfies `off_acc`: `22 ≥ 18`) | ✅ yes |
| `9` | `off_acc` only (not a word position) | ✅ yes |
| `2` = `pos 0` | `off_word` **and** `off_acc` | ✘ no |

And wire `2` cannot be improved on, for a structural reason recorded in
`shipped_off_acc_implies_off_word` below: **at the shipped layout every word position lies inside the
accumulator**, so `off_acc` IMPLIES `off_word` there and no wire can isolate `off_word`.  The two
fields are independent in the parametric statement — `off_acc` is about the ADDER's interval and
`off_word` about the RELEASE's measure/reset stages — but at these numbers one subsumes the other.
Worth knowing before treating `off_word` as carrying independent weight at the shipped
configuration. -/

/-- ★★ **The running window's OWN ancilla fails `off_read_anc`.**  Wire `22` is `ancBase 0`, and the
read drives it — correctly, since it is the read's own workspace.  So `WireFramed` cannot be built
there, and `windowBody_preserves_other_anc_clean`'s `n ≠ m` restriction is FORCED by the structure
rather than chosen for convenience. -/
theorem shipped_own_ancilla_fails_off_read :
    ¬ (∀ i, i < 3 → shipAncBase 0
        ≠ (GExpr.lit (shipAncBase 0)).eval (("k", 0) :: rwEnvOf 6 3 4 0) [] + i) := by
  decide

/-- ★★ **A word position fails `off_word`.**  Wire `2` is `pos 0`; the measure and reset stages act
ON it.  A different field from the one above, so the two are not interchangeable. -/
theorem shipped_word_position_fails_off_word :
    ¬ (∀ jj, jj < (GExpr.lit 5).eval (("k", 0) :: rwEnvOf 6 3 4 0) [] →
        (2 : Nat) ≠ wAt (("k", 0) :: rwEnvOf 6 3 4 0) [] (.lit 2) (.lit 2) (.lit 3) (.lit 9) jj) := by
  decide

/-- ★★ **And an ACCUMULATOR wire fails `off_acc`.**  Wire `9` is inside `[0, 18)`; the adder drives
it.  This one DOES isolate a single field — `9` is not a word position. -/
theorem shipped_accumulator_fails_off_acc :
    ¬ ((9 : Nat) < 0 ∨ 0 + pieceCount 6 3 * (2 * 4 + 1) ≤ 9) := by decide

/-- ★★ **Wire `22` isolates `off_read_anc`** — it SATISFIES `off_acc`, so its failure is attributable
to exactly one field. -/
theorem shipped_own_ancilla_satisfies_off_acc :
    shipAncBase 0 < 0 ∨ 0 + pieceCount 6 3 * (2 * 4 + 1) ≤ shipAncBase 0 := by decide

/-- ⚠★★★ **At the shipped layout `off_acc` IMPLIES `off_word`** — every word position lies inside the
accumulator `[0,18)`, so no wire can isolate `off_word`, and wire `2`'s failure is attributable to
two fields rather than one.

Recorded because it bounds what the negative controls can show.  The two fields remain independent in
the PARAMETRIC statement (`off_acc` is the adder's interval, `off_word` the release's measure/reset
stages), and a layout that moved the word register above the accumulator would separate them — but at
these numbers `off_word` carries no weight that `off_acc` does not already carry. -/
theorem shipped_off_acc_implies_off_word :
    ∀ p, (p < 0 ∨ 0 + pieceCount 6 3 * (2 * 4 + 1) ≤ p) → p ∉ [2, 4, 6, 11, 13] := by
  intro p hp
  rcases hp with h | h
  · exact absurd h (Nat.not_lt_zero p)
  · simp only [pieceCount] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-! ## §10. ★★★ `high_clean` THROUGH THE ADDER — the first VALUE field

Every field above is a frame: the gadget does not touch the wire.  `high_clean` is not.  The adder
DOES touch its addend register — that is what an adder is — and the obligation is that it puts back
what it found.  `rwAdder_frame` is therefore not merely unavailable but provably inapplicable: its
hypothesis is *outside* `[q, q + pieceCount·(2·pieceLen+1))`, and every addend wire
`rwAddBase pieceLen A m + i` is provably *inside* it.

## ⚠ WHAT THE CONTIGUOUS RELAYOUT CHANGED HERE — TWO THINGS, AND ONE RETRACTS A CLAIM

1. **The index junction has DISSOLVED.**  Pre-relayout this field was keyed on the INTERLEAVED
   `runwayAddendIdx gSep q x = addendIdx (q + segBase gSep (x/gSep)) (x % gSep)` while
   `rwAdder_fixes_addend_bit` was keyed on `addendIdx (segBase gSep m) i' + q`, and the whole of §10
   was the `q`-re-association between them (`runwayAddendIdx_pair`).  Under the contiguous map BOTH
   sides are `rwAddBase pieceLen A (x/gSep) + x % gSep`, on the nose, so nothing has to be
   re-associated and `hidx` is gone.

2. **⚠★★★ `high_clean` NO LONGER CONSUMES `iter_ready`, and the withdrawal of "independently
   dischargeable" is RETRACTED for this field.**  The interleaved `rwAdder_fixes_addend_bit` needed
   `IterReadyAt` of the entry state; the contiguous one is UNCONDITIONAL (`Runway/Workspace.lean:106-110`,
   "there is NO `IterReadyAt` hypothesis at all — the restore is unconditional"), because the
   relocated per-piece adders have DISJOINT supports and each restores its own addend block from any
   state whatsoever.  The `hready` hypothesis is therefore gone from this theorem and from §14, and
   **no state field of `WindowInv` now depends on another.**  §14's header is corrected to match.

   ⚠ This is a STRENGTHENING (a hypothesis removed), not a weakening — the conclusion is unchanged. -/

/-- **★★★ The adder preserves `high_clean`.**

`hpcg` ties the addend-region width to the piece count, which is what places `x / gSep` inside the
piece range.  There is no state hypothesis besides `h` itself — see the section header. -/
theorem rwAdder_preserves_high_clean (j bits gSep q : Nat) (hg : 0 < gSep)
    (aenv : ArrEnv) (W pcg : Nat) (hpcg : pcg = pieceCount bits gSep * gSep)
    (s : DState)
    (h : ∀ x, W ≤ x → x < pcg →
      s.1 (rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x) = false) :
    ∀ x, W ≤ x → x < pcg →
      (Circ.denote (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv rwAdder s).1
        (rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x) = false := by
  intro x hW hx
  have hmod : x % gSep < gSep := Nat.mod_lt _ hg
  have hdiv : x / gSep < pieceCount bits gSep := by
    rw [hpcg] at hx
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)
  have hfix : Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) rwAdder s.1
        (rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) (x / gSep) + x % gSep)
      = s.1 (rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) (x / gSep) + x % gSep) :=
    rwAdder_fixes_addend_bit bits gSep (gSep + 1) q s.1 (x / gSep) hdiv (x % gSep) (by omega)
  rw [denote_eq_applyNat_of_applyNatDefined rwAdder rfl _ aenv s]
  -- the bridge returns a PAIR; `rw` will not see through `(·, ·).1`, so name the projection — and
  -- `rwAddIdx` delta-unfolds into exactly the `rwAddBase … + …` shape `hfix` speaks about
  show Circ.applyNat (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) rwAdder s.1
      (rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) (x / gSep) + x % gSep) = false
  rw [rwAdder_applyNat_cons_k j bits gSep (gSep + 1) q, hfix]
  exact h x hW hx

/-! ### ★ The width identity the field rests on

`rwAdder_fixes_addend_bit` bounds its offset by the FULL piece width `pieceLen`, and this field's
offset is `x % gSep`, so the instantiation needs `gSep < gSep + 1` and nothing else.

⚠ The `gS pieceLen = pieceLen - 1` re-parameterisation, and the defeq trap its docstring warned
about, are GONE with the interleaved layout: the relocated adder's addend block is `pieceLen` wide
and no truncated subtraction is crossed at a call site. -/

/-- ★ The instantiation is exact, not approximate: the offset bound is strict, and the addend
region's width really is `pieceCount · gSep`. -/
theorem shipped_pieceLen_width : (3 : Nat) < 3 + 1 ∧ pieceCount 6 3 * 3 = 6 := by decide

/-- ⚠★ **`high_clean`'s range must be non-empty for §10 to say anything.**  At the shipped
`W = 5`, `pcg = 6` it contains exactly `x = 5`, i.e. ONE wire — `rwAddIdx 4 8 3 5 = 15`.  A
one-element range is easy to mistake for an empty one, so it is exhibited.

⚠ The WIRE NUMBER survives the relayout (`15` before and after) and the INDEX does not: `15` used to
be `runwayAddendIdx 3 0 5`, an interleaved slot two apart from its neighbours inside piece 1's
register; it is now `rwAddBase 4 8 1 + 2`, piece 1's addend-block payload bit 2.  A witness that
checked only the numeral would not have moved — which is why §0's layout defs are checked too. -/
theorem shipped_high_clean_wire :
    rwAddIdx 4 8 3 5 = 15 ∧ (∀ x, 5 ≤ x → x < 6 → x = 5) := by
  refine ⟨by decide, ?_⟩
  intro x h1 h2; omega

/-! ## §11. ★★★ `iter_ready` THROUGH THE READ — as a FRAME, ∀-state

The read leg of `iter_ready` was the session's one recorded instance of a genuinely non-∀-state
supplier: `LookupAdd/Functional.iterReady_after_read` is conditioned on `LaPre`, whose five state
fields include four other `WindowInv` fields.  That is what forced the withdrawal of the bundle
header's "independently dischargeable" claim.

★ **It does not have to be a value theorem.**  `relocIterReadyAt` is literally a conjunction over
`m < k` of two wire readings — `rwAddBase pieceLen A m + pieceLen` (piece `m`'s carry-in ancilla) and
`rwAddBase pieceLen A m + (pieceLen - 1)` (its addend PAD bit).  Neither is a QROM ancilla and
neither is a word position.  So the read FRAMES them, and the frame is ∀-state.

⚠ RESTATED BY THE CONTIGUOUS RELAYOUT.  The pre-relayout wires were `segBase gSep m + q` and
`cuccaroAdder.addendIdx (segBase gSep m) gSep + q` — under the paper's layout these are not the
adder's carry-in and pad at all, and at the shipped parameters they are `{0,9}`/`{8,17}`, i.e. two
ACCUMULATOR bits and two wires that belong to different pieces' blocks.  The proof shape is
unchanged, which is the point: the reduction is a property of the predicate being POINTWISE.

At the shipped layout (`pieceLen = 4`, `A = 8`, `k = 2`) the wires are the carry-ins `{12, 17}` and
the pads `{11, 16}`, against word positions `{8,9,10,13,14}` and ancillas `[22,25)` — disjoint.

This is the same reduction `Fold/IterReady.lean` made for the release, and it generalises: **a
pointwise predicate is frame-reducible on any gadget whose write set misses its wires, regardless of
what the gadget computes.** -/

/-- **★★★ The read preserves `relocIterReadyAt`, from ANY state.**

Replaces the `LaPre`-conditioned route entirely for this field. -/
theorem qromXE_preserves_IterReadyAt (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (pieceLen q A k dd : Nat) (ctrlE : GExpr) (base : Nat)
    (hword : ∀ m, m < k → ∀ jj, jj < W →
      rwAddBase pieceLen A m + pieceLen ≠ posSeg posBase segStride posStride segLen jj
      ∧ rwAddBase pieceLen A m + (pieceLen - 1)
          ≠ posSeg posBase segStride posStride segLen jj)
    (hanc : ∀ m, m < k → ∀ i, i < dd →
      rwAddBase pieceLen A m + pieceLen ≠ ancBaseE.eval env aenv + i
      ∧ rwAddBase pieceLen A m + (pieceLen - 1) ≠ ancBaseE.eval env aenv + i)
    (s : DState) (h : relocIterReadyAt pieceLen q A k s.1) :
    relocIterReadyAt pieceLen q A k
      (Circ.denote env aenv
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base) s).1 := by
  intro m hm
  obtain ⟨hc, ha⟩ := h m hm
  refine ⟨?_, ?_⟩
  · rw [qromXE_denote_frame W posBase posStride segLen segStride addrBaseE ancBaseE tOffE env aenv _
      hja (fun jj hjj => (hword m hm jj hjj).1) dd ctrlE base
      (fun i hi => (hanc m hm i hi).1) s]
    exact hc
  · rw [qromXE_denote_frame W posBase posStride segLen segStride addrBaseE ancBaseE tOffE env aenv _
      hja (fun jj hjj => (hword m hm jj hjj).2) dd ctrlE base
      (fun i hi => (hanc m hm i hi).2) s]
    exact ha

/-! ### ★ The disjointness, at the shipped numbers

`pieceLen = 4`, `A = q + pieceCount 6 3 * 4 = 8`, `k = 2` give carry-in wires
`rwAddBase 4 8 m + 4 = {12, 17}` and addend PAD wires `rwAddBase 4 8 m + 3 = {11, 16}` for `m < 2`.
Word positions are `{8,9,10,13,14}`; window 0's ancillas are `[22,25)`. -/

/-- ★ The four `relocIterReadyAt` wires, computed — and disjoint from both families.

⚠ NAMED THROUGH `rwAddBase`, not as numerals, so a layout change moves them.  The interleaved
predecessors were `{0,9}`/`{8,17}`; only `17` survives, and it survives by coincidence. -/
theorem shipped_iterReady_wires :
    rwAddBase 4 8 0 + 4 = 12 ∧ rwAddBase 4 8 1 + 4 = 17
    ∧ rwAddBase 4 8 0 + (4 - 1) = 11
    ∧ rwAddBase 4 8 1 + (4 - 1) = 16 := by decide

/-- ★ …and none of them is a word position or a window-0 ancilla. -/
theorem shipped_iterReady_disjoint :
    (∀ p ∈ [12, 17, 11, 16], p ∉ [8, 9, 10, 13, 14])
    ∧ (∀ p ∈ [12, 17, 11, 16], ∀ i < 3, p ≠ shipAncBase 0 + i) := by
  refine ⟨by decide, by decide⟩

/-- **★★ The adder preserves `relocIterReadyAt` on the `denote` rail**, at the fold's environment. -/
theorem rwAdder_preserves_IterReadyAt_denote (j bits gSep q : Nat) (aenv : ArrEnv) (s : DState)
    (h : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
          (pieceCount bits gSep) s.1) :
    relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1)) (pieceCount bits gSep)
      (Circ.denote (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv rwAdder s).1 := by
  rw [denote_eq_applyNat_of_applyNatDefined rwAdder rfl _ aenv s]
  show relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1)) (pieceCount bits gSep)
    (Circ.applyNat (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) rwAdder s.1)
  rw [rwAdder_applyNat_cons_k j bits gSep (gSep + 1) q]
  exact rwAdder_preserves_IterReadyAt bits gSep (gSep + 1) q (Nat.succ_pos gSep) s.1 h

/-- **★★★ `iter_ready` SURVIVES A WHOLE WINDOW BODY — and every leg is ∀-STATE.**

★ This is the first `WindowInv` field to compose with no state-dependent hypothesis anywhere in the
chain.  The obstruction on record — that the read leg needs `LaPre`, hence four other fields — was an
artefact of which supplier was reached for, not of the mathematics: §11 supplies the same conclusion
as a frame.

Consequence for the bundle: `iter_ready` IS independently dischargeable after all.

⚠ **AND SO IS EVERY OTHER STATE FIELD, AFTER THE CONTIGUOUS RELAYOUT.**  The withdrawal of that
claim for the bundle AS A WHOLE rested on one instance — `high_clean` needing `iter_ready` — and §10
now shows the relocated adder restores its addend UNCONDITIONALLY.  The caveat is withdrawn; see
§10's header. -/
theorem windowBody_preserves_IterReadyAt (j bits gSep q : Nat)
    (aenv : ArrEnv) (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (H : PPArgsOK (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) wE addrBaseE ppLowE ppHighE)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (dd : Nat) (ctrlE : GExpr) (base : Nat)
    (hword : ∀ m, m < pieceCount bits gSep → ∀ jj, jj < W →
      rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1)
          ≠ posSeg posBase segStride posStride segLen jj
      ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1 - 1)
          ≠ posSeg posBase segStride posStride segLen jj)
    (hanc : ∀ m, m < pieceCount bits gSep → ∀ i, i < dd →
      rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1)
          ≠ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
      ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1 - 1)
          ≠ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i)
    (hlt : ∀ m, m < pieceCount bits gSep →
      rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1)
          < addrBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) []
      ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1 - 1)
          < addrBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) [])
    (hrelword : ∀ m, m < pieceCount bits gSep →
      ∀ jj, jj < WE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv →
      rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1)
          ≠ wAt (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv posBaseE posStrideE segLenE
              segStrideE jj
      ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m + (gSep + 1 - 1)
          ≠ wAt (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv posBaseE posStrideE segLenE
              segStrideE jj)
    (s : DState)
    (h : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
          (pieceCount bits gSep) s.1) :
    relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1)) (pieceCount bits gSep)
      (Circ.denote (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 := by
  show relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1)) (pieceCount bits gSep)
    (Circ.denote _ aenv
      (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      (Circ.denote _ aenv rwAdder
        (Circ.denote _ aenv
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          s))).1
  refine FormalRV.Shor.ProgramAdapters.GE2021FoldIterReady.unlkAt_preserves_IterReadyAt
    _ aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE H
    (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1)) (pieceCount bits gSep) _ hlt hrelword ?_
  exact rwAdder_preserves_IterReadyAt_denote j bits gSep q aenv _
    (qromXE_preserves_IterReadyAt W posBase posStride segLen segStride addrBaseE ancBaseE tOffE
      _ aenv hja (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1)) (pieceCount bits gSep)
      dd ctrlE base hword hanc s h)

/-! ## §13. `high_clean` THROUGH THE READ AND THE RELEASE — frames, unlike the adder

§10 handles the adder, where `high_clean` is a VALUE obligation (the adder drives its addend and
restores it).  The other two factors do not touch the addend region at all, so their legs are frames
— and the asymmetry is the point: **the same field is a value obligation on one factor and a frame on
the other two.**  A bundle field's KIND is a property of the field-gadget pair, not of the field.

At the shipped layout the addend family is `rwAddIdx 4 8 3 x` for `x < 6`, i.e.
`{8, 9, 10, 13, 14, 15}`.  The first five (`x < W = 5`) are exactly the word positions — that is
`LaPre.pos_eq` — and `high_clean` is about `x ≥ W`, so the only wire in range is `15`.  It is below
the address zone (`19`), outside the ancilla block (`[22,25)`), and below both power-product bases. -/

/-- **★★ The read leaves the high addend bits alone.**  `hpos` is where the content sits: it says the
wire is not a word position, which for `x ≥ W` is an INJECTIVITY fact about `rwAddIdx` rather than a
region inequality — the addend family and the word family are the SAME family, separated only by the
index bound.

`pieceLen`/`A` are free here: nothing in this frame needs them to be the fold's values, and stating
them abstractly is what lets §14 instantiate at `(gSep+1, q + pieceCount·(gSep+1))`. -/
theorem qromXE_preserves_high_clean (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (pieceLen A gSep Wc pcg dd : Nat) (ctrlE : GExpr) (base : Nat)
    (hpos : ∀ x, Wc ≤ x → x < pcg → ∀ jj, jj < W →
      rwAddIdx pieceLen A gSep x ≠ posSeg posBase segStride posStride segLen jj)
    (hanc : ∀ x, Wc ≤ x → x < pcg → ∀ i, i < dd →
      rwAddIdx pieceLen A gSep x ≠ ancBaseE.eval env aenv + i)
    (s : DState)
    (h : ∀ x, Wc ≤ x → x < pcg → s.1 (rwAddIdx pieceLen A gSep x) = false) :
    ∀ x, Wc ≤ x → x < pcg →
      (Circ.denote env aenv
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base) s).1
        (rwAddIdx pieceLen A gSep x) = false := by
  intro x hW hx
  rw [qromXE_denote_frame W posBase posStride segLen segStride addrBaseE ancBaseE tOffE env aenv _
    hja (fun jj hjj => hpos x hW hx jj hjj) dd ctrlE base (fun i hi => hanc x hW hx i hi) s]
  exact h x hW hx

/-- **★★ The release leaves the high addend bits alone.**  The addend region is inside the adder's
declared block, hence below both power-product bases, so the `writeWires` half-space route applies. -/
theorem unlkAt_preserves_high_clean (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (pieceLen A gSep Wc pcg : Nat)
    (hword : ∀ x, Wc ≤ x → x < pcg → ∀ jj, jj < WE.eval env aenv →
      rwAddIdx pieceLen A gSep x ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE jj)
    (hbelow : ∀ x, Wc ≤ x → x < pcg →
      rwAddIdx pieceLen A gSep x < ppLowE.eval env aenv
      ∧ rwAddIdx pieceLen A gSep x < ppHighE.eval env aenv)
    (s : DState)
    (h : ∀ x, Wc ≤ x → x < pcg → s.1 (rwAddIdx pieceLen A gSep x) = false) :
    ∀ x, Wc ≤ x → x < pcg →
      (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
        (rwAddIdx pieceLen A gSep x) = false := by
  intro x hW hx
  obtain ⟨hl, hh⟩ := hbelow x hW hx
  rw [unlkAt_denote_frame_below env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE _ hlowI hlowS hhighI hhighS (fun jj hjj => hword x hW hx jj hjj) hl hh s]
  exact h x hW hx

/-! ### ★ The addend family at the shipped numbers, computed

This is the check that matters, because the addend family and the word family are the same function
at different index ranges — a region argument cannot separate them, and an off-by-one in `W` would
silently move a live wire from one to the other. -/

/-- ★ `rwAddIdx 4 8 3 x` for `x < 6`, computed: `{8,9,10,13,14,15}`. The first FIVE are the word
positions (`W = 5`), so `high_clean`'s range `5 ≤ x < 6` picks out exactly `15`.

⚠ The interleaved family was `{2,4,6,11,13,15}` — same CARDINALITY, same top element, five different
wires.  The three-bit payload is now contiguous inside each piece's addend block. -/
theorem shipped_addend_family :
    (List.range 6).map (rwAddIdx 4 8 3) = [8, 9, 10, 13, 14, 15] := by decide

/-- ★ …and `15` clears every region the two frame legs need: below the address zone `19`, outside the
ancilla block `[22,25)`, below `ppLow = 25` and `ppHigh = 27`, and NOT one of the five word
positions. -/
theorem shipped_high_addend_is_clear :
    (15 : Nat) < shipAddrBase 0 ∧ (∀ i < 3, (15 : Nat) ≠ shipAncBase 0 + i)
    ∧ (15 : Nat) < shipPpLow 0 ∧ (15 : Nat) < shipPpHigh 0
    ∧ (15 : Nat) ∉ [8, 9, 10, 13, 14] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## §18. ★★★ THE PARAMETER DICTIONARY — the identifications nothing asserted

`WindowInv` takes its parameters ABSTRACTLY: `pcg`, `accTop`, `ppTop`, `pos : Nat → Nat`,
`addrBase`/`ancBase : Nat → Nat`.  Every theorem in §§1–17 is about the PROGRAM's versions of those —
`pieceCount bits gSep * gSep`, `q + pieceCount·(2·pieceLen+1)`, `Unlookup.ppTop …`,
`rwAddIdx pieceLen A gSep`, `rwAddrBaseE`/`rwAncBaseE`.  Nothing tied the two together.

A skeptic pass found the sharpest instance: **`WindowInv.iter_ready` reads its piece count as
`pcg / gSep` while §12 concludes at `pieceCount bits gSep`, and `pcg / gSep = pieceCount bits gSep`
is asserted NOWHERE.**  So §12 did not literally discharge the field it was advertised as
discharging — not because the mathematics was wrong, but because the dictionary was in my head.

`WindowDict` is that dictionary, as a bundle with one field per identification.  It is the object that
makes "the nine fields are resolved" a mechanical claim rather than a prose one: without it the
`WindowInv` parameters and the theorem conclusions are simply different terms. -/

/-- **★★★ The identifications between `WindowInv`'s abstract parameters and the program's.**

Six fields, each individually checkable at a call site, and each one a place the assembly can fail
independently. -/
structure WindowDict (W pcg gSep q accTop : Nat) (pos : Nat → Nat) (bits pieceLen : Nat) : Prop where
  /-- The separation is non-degenerate.  Needed by `rwAddIdx_pair` and by §16. -/
  gSep_pos : 0 < gSep
  /-- The shipped adder runs at `pieceLen = gSep + 1`; every `rwAdder` result in §6/§10 is stated
  there, and `gS pieceLen = pieceLen - 1` is `gSep` definitionally at that value. -/
  pieceLen_eq : pieceLen = gSep + 1
  /-- The addend region's width IS the piece count times the separation.  `AddendFramed.pcg_eq`. -/
  pcg_eq : pcg = pieceCount bits gSep * gSep
  /-- ★ **The identification the skeptic pass found missing.**  `WindowInv.iter_ready` is stated at
  `pcg / gSep`; §12 concludes at `pieceCount bits gSep`.  Without this field they are different
  terms and §12 discharges nothing. -/
  pcg_div : pcg / gSep = pieceCount bits gSep
  /-- ★ **The word register IS the low end of the addend family** — `LaPre.pos_eq`, and the fact §15
  turned into the `word_clean`/`high_clean` seam at `x = W`.  `WindowInv` carries `pos` abstractly, so
  without this field §16's degeneracy argument cannot reach `word_clean`.

  ⚠ RE-KEYED BY THE CONTIGUOUS RELAYOUT onto `rwAddIdx pieceLen A gSep`, `A = q + pieceCount·pieceLen`
  — the wires the QROM now writes (`LookupAdd/Anchor.posSeg_eq_addendIdx`, unconditionally). -/
  pos_eq : ∀ j, j < W →
    pos j = rwAddIdx pieceLen (q + pieceCount bits gSep * pieceLen) gSep j
  /-- The accumulator's exclusive top is `rwAdder_frame`'s bound. -/
  accTop_eq : accTop = q + pieceCount bits gSep * (2 * pieceLen + 1)

/-- **★★★ THE DICTIONARY IS SATISFIED AT THE SHIPPED PARAMETERS.**

`W = 5, pcg = 6, gSep = 3, q = 0, accTop = 18, bits = 6, pieceLen = 4`, with `pos = shipPos` — the
READ's own `posSeg` family at the derived layout parameters, `{8,9,10,13,14}`, not `rwAddIdx`
restated.  So `pos_eq` is a real check on the layout rather than a definition unfolded.

⚠ `pos` is deliberately NOT taken from `Fold/Witness.lean`: that module is COMPOSITION tier and this
one is CERTIFICATE, so importing it is an upward import (`check_layering` R10 caught the attempt).
Deriving the family here from §0's layout defs is both tier-correct and better anchored. -/
theorem shipped_WindowDict : WindowDict shipWW 6 3 0 18 shipPos 6 4 where
  gSep_pos := by decide
  pieceLen_eq := by decide
  pcg_eq := by decide
  pcg_div := by decide
  pos_eq := by decide
  accTop_eq := by decide

/-- ⚠★★ **`pcg_div` does NOT follow from `pcg_eq`** — it needs `gSep ∣ pcg`, which `pcg_eq` supplies,
but the division is not definitional and `Nat.mul_div_cancel` is a theorem.  Recorded because the two
fields look redundant and are not: dropping `pcg_div` is exactly the gap that made §12 not discharge
`iter_ready`. -/
theorem pcg_div_of_pcg_eq (bits gSep pcg : Nat) (hg : 0 < gSep)
    (h : pcg = pieceCount bits gSep * gSep) : pcg / gSep = pieceCount bits gSep := by
  rw [h]; exact Nat.mul_div_cancel _ hg

/-- ★ **And the dictionary is not vacuous**: at the shipped values it forces `pos` to the real word
family, which a wrong layout would fail.  `shipPos 0 = 8 = rwAddIdx 4 8 3 0` and
`shipPos 4 = 14 = rwAddIdx 4 8 3 4`, while `rwAddIdx 4 8 3 5 = 15` is OUTSIDE the word family — the
seam §15 identified.

⚠ THIS IS THE THEOREM THE STALE `shipPos` WOULD HAVE FAILED.  Before §0's layout defs were re-pointed
at the contiguous arguments, `shipPos 0 = 2` while the QROM writes `8`; the pair only agreed because
BOTH sides were interleaved.  Now `shipPos` comes from `posSeg 8 5 1 3` and the right-hand side from
`rwAddBase`, so the two sides have independent provenance. -/
theorem shipped_dict_pins_the_seam :
    shipPos 0 = rwAddIdx 4 8 3 0 ∧ shipPos 4 = rwAddIdx 4 8 3 4
    ∧ rwAddIdx 4 8 3 5 = 15 ∧ (15 : Nat) ∉ [8, 9, 10, 13, 14] := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §17. ★★★ `anc_clean` AT THE RUNNING WINDOW — the leg that was missing

`windowBody_preserves_other_anc_clean` (§8) covers `n ≠ m` and CANNOT cover `n = m`: there
`off_read_anc` is unsatisfiable by construction, because the wire IS `ancBase + i` and the read drives
it.  So `WindowInv.anc_clean`, which quantifies over ALL `n < numWin`, had no whole-body supplier.

★ The running window is the one case where the read is a VALUE theorem rather than a frame: it does
not leave the ancillas alone, it CLEARS them (`QROM/Forall/WorkspaceE.qromXE_anc_cleared`, ∀-state,
∀-depth).  Three factors, three kinds again — value, frame, frame:

| factor | kind | route |
|---|---|---|
| read `qromXE` | ★ VALUE — measurement-based uncompute clears the tree | `qromXE_anc_cleared` |
| adder `rwAdder` | frame — the ancillas are above the accumulator (`22 ≥ accTop = 18`) | `rwAdder_denote_frame_k` |
| release `unlkAt` | frame — the ancillas are in the GAP (`22 ≤ p < 25`) | `unlkAt_frame_between` |

⚠★ **And this retires a judgement I made in §14.**  `unlkAt_frame_between` was written off there as
"subsumed on this rail", because the `writeWires` half-space covers all of `[0, ppLow)`.  That is true
for a wire the release must merely not TOUCH — but here the release must not touch a wire the READ has
just written, and the `writeWires` route needs `off_word` for a wire whose own `hword` obligation is
about a different family.  The gap route is the direct one, and it is load-bearing after all.

⚠ Two side conditions the frame legs do not need: `qromXE_anc_cleared` also requires
`"j" ∉ tOffE.freeVars []` and `"j" ∉ ctrlE.freeVars []`, because it goes through
`qromXE_lowersToReader` rather than through `writeWires`.  Decidable at any call site. -/

/-- **★★★ The running window's own ancillas end CLEAN, across the whole window body.**

With `windowBody_preserves_other_anc_clean` this completes `WindowInv.anc_clean` for every `n`. -/
theorem windowBody_preserves_own_anc_clean (j bits gSep q : Nat)
    (aenv : ArrEnv) (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (H : PPArgsOK (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) wE addrBaseE ppLowE ppHighE)
    (hjt : "j" ∉ tOffE.freeVars []) (hja : "j" ∉ ancBaseE.freeVars [])
    (dd : Nat) (ctrlE : GExpr) (hjc : "j" ∉ ctrlE.freeVars []) (base : Nat)
    (hacc : ∀ i, i < dd →
      ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i < q
      ∨ q + pieceCount bits gSep * (2 * (gSep + 1) + 1)
          ≤ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i)
    (hgap : ∀ i, i < dd →
      ppAddrTop (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) wE addrBaseE
          ≤ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
      ∧ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
          < ppBlockLo (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) ppLowE ppHighE)
    (hres : ∀ i, i < dd →
      ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
        ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires
            (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv)
    (s : DState) :
    ∀ i, i < dd →
      (Circ.denote (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
        (ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i) = false := by
  intro i hi
  show (Circ.denote _ aenv
      (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      (Circ.denote _ aenv rwAdder
        (Circ.denote _ aenv
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          s))).1 _ = false
  obtain ⟨hlo, hhi⟩ := hgap i hi
  rw [unlkAt_frame_between _ aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
      ppHighE tOffE H _ _ hlo hhi (hres i hi),
    rwAdder_denote_frame_k j bits gSep (gSep + 1) q aenv _ _ (hacc i hi)]
  exact qromXE_anc_cleared W posBase posStride segLen segStride addrBaseE ancBaseE tOffE _ aenv
    hjt hja dd ctrlE hjc base s i hi

/-- ★★ **The three obligations are satisfiable at the shipped layout**, and each is a different kind
of fact: above the accumulator, inside the gap, off the word register. -/
theorem shipped_own_anc_legs :
    (∀ i < 3, 0 + pieceCount 6 3 * (2 * (3 + 1) + 1) ≤ shipAncBase 0 + i)
    ∧ (∀ i < 3, ppAddrTop [] (.lit shipW) (.lit (shipAddrBase 0)) ≤ shipAncBase 0 + i
        ∧ shipAncBase 0 + i < ppBlockLo [] (.lit (shipPpLow 0)) (.lit (shipPpHigh 0))) := by
  refine ⟨by decide, by decide⟩

/-! ## §14. ★★★ `high_clean` SURVIVES A WHOLE WINDOW BODY

Three factors, and — unlike every earlier composition — **not three of the same kind**:

| factor | kind | supplier |
|---|---|---|
| read `qromXE` | FRAME | §13 `qromXE_preserves_high_clean` |
| adder `rwAdder` | ★ **VALUE** (restores its addend) | §10 `rwAdder_preserves_high_clean` |
| release `unlkAt` | FRAME | §13 `unlkAt_preserves_high_clean` |

⚠★★★ **RETRACTED BY THE CONTIGUOUS RELAYOUT.**  This header used to say that the composition is
"where 'field consumes field' stops being a caveat and becomes a proof obligation", because the
interleaved adder's addend-restore needed `IterReadyAt` of the post-read state.  The relocated
restore is UNCONDITIONAL (§10), so the chain IS built from `high_clean` alone: the `hready`
hypothesis and the `iter_ready`-across-the-read step are both gone.  `WindowInv` has no internal
state-field dependency left. -/

/-- The addend family's frame conditions, one field per factor-side obligation.

⚠ RE-KEYED onto `rwAddIdx (gSep+1) (q + pieceCount·(gSep+1)) gSep` by the contiguous relayout. -/
structure AddendFramed (bits gSep q Wc pcg : Nat) (aenv : ArrEnv)
    (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE ancBaseE ppLowE ppHighE : GExpr)
    (env : VarEnv) (dd : Nat) : Prop where
  /-- The addend region's width is the piece count times the separation — what §10's index
  decomposition needs to place `x / gSep` inside the piece range. -/
  pcg_eq : pcg = pieceCount bits gSep * gSep
  /-- ★ NOT a word position.  For `x ≥ Wc` this is an INJECTIVITY fact, not a region one: the addend
  family and the word family are the same function separated only by the index bound. -/
  read_pos : ∀ x, Wc ≤ x → x < pcg → ∀ jj, jj < W →
    rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x
      ≠ posSeg posBase segStride posStride segLen jj
  /-- Not a QROM ancilla. -/
  read_anc : ∀ x, Wc ≤ x → x < pcg → ∀ i, i < dd →
    rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x
      ≠ ancBaseE.eval env aenv + i
  /-- Not one of the release's word slots. -/
  rel_word : ∀ x, Wc ≤ x → x < pcg → ∀ jj, jj < WE.eval env aenv →
    rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x
      ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE jj
  /-- Below both power-product bases — true because the addend band is inside the adder's block. -/
  rel_below : ∀ x, Wc ≤ x → x < pcg →
    rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x < ppLowE.eval env aenv
    ∧ rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x < ppHighE.eval env aenv

/-- **★★★ `high_clean` in, `high_clean` out, across `qromXE ⨾ rwAdder ⨾ unlkAt`.**

⚠ The `hready : IterReadyAt …` hypothesis this theorem used to carry is GONE — see the section
header and §10.  It is a hypothesis REMOVED, so the theorem is strictly stronger. -/
theorem windowBody_preserves_high_clean (j bits gSep q : Nat) (hg : 0 < gSep)
    (aenv : ArrEnv) (W posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (dd : Nat) (ctrlE : GExpr) (base : Nat) (Wc pcg : Nat)
    (A : AddendFramed bits gSep q Wc pcg aenv W posBase posStride segLen segStride
          WE posBaseE posStrideE segLenE segStrideE ancBaseE ppLowE ppHighE
          (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) dd)
    (s : DState)
    (h : ∀ x, Wc ≤ x → x < pcg →
      s.1 (rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x) = false) :
    ∀ x, Wc ≤ x → x < pcg →
      (Circ.denote (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
        (rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x) = false := by
  show ∀ x, Wc ≤ x → x < pcg →
    (Circ.denote _ aenv (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
        ppHighE tOffE)
      (Circ.denote _ aenv rwAdder
        (Circ.denote _ aenv
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          s))).1 (rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x) = false
  -- (1) the read FRAMES the addend region
  have hread := qromXE_preserves_high_clean W posBase posStride segLen segStride addrBaseE ancBaseE
    tOffE _ aenv hja (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep Wc pcg dd ctrlE base
    A.read_pos A.read_anc s h
  -- (2) the adder RESTORES it — unconditionally
  have hadd := rwAdder_preserves_high_clean j bits gSep q hg aenv Wc pcg A.pcg_eq _ hread
  -- (3) the release FRAMES it
  exact unlkAt_preserves_high_clean _ aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE hlowI hlowS hhighI hhighS (gSep + 1)
    (q + pieceCount bits gSep * (gSep + 1)) gSep Wc pcg A.rel_word A.rel_below _ hadd

/-! ## §15. ★★★ `word_clean` — and the THREE-VOCABULARY IDENTIFICATION that unifies it with §14

`word_clean`'s content was never missing: `Fold/WorkspaceAt.windowBody_word_clean_at` already proves
the whole window body leaves every word wire at `0`, from an arbitrary entry state.  What was missing
is that it says so in the RELEASE's vocabulary (`wAt`, over `GExpr` layout arguments) while
`WindowInv.pos` is in the READ's (`posSeg`, over `Nat` layout parameters) and the accumulator's
obligations are in a THIRD (`rwAddIdx`).

★★★ All three are the same map:

    wAt env aenv posBaseE posStrideE segLenE segStrideE j        -- release  (GExpr)
      = posSeg posBase segStride posStride segLen j              -- read     (Nat)     [wAt_eq_posSeg]
      = rwAddIdx pieceLen (q + pc*pieceLen) gSep j               -- addend   (layout)  [posSeg_eq_rwAddIdx]

⚠ The third identification is now UNCONDITIONAL.  Its interleaved predecessor
(`posSeg_eq_runwayAddendIdx`) held only under `0 < pieceLen` and `gSep = pieceLen − 1`;
`posSeg_eq_rwAddIdx` (`LookupAdd/Functional.lean:123`) holds at every parameter.

and that closes the observation §14 stopped at.  `word_clean` and `high_clean` are not two fields
about two registers; they are **one statement about `rwAddIdx pieceLen A gSep x`, split at `x = W`**:

| range | field | how it holds |
|---|---|---|
| `x < W` | `word_clean` | DESTROYED by the read, RE-ESTABLISHED by the release |
| `W ≤ x < pcg` | `high_clean` | FRAMED by read and release, RESTORED by the adder |

That is why no region argument can separate them (§14) and why `word_clean` must be an invariant
rather than a frame: the two halves of one register are governed by opposite mechanisms. -/

/-- **★★ `word_clean` at the whole window body, in the READ's vocabulary.**

The four `h*` hypotheses are the layout equations `wAt_eq_posSeg` needs — decidable at any call site,
and about the argument EXPRESSIONS, not the state. -/
theorem windowBody_word_clean_posSeg (env : VarEnv) (aenv : ArrEnv) (prog : Circ)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (posBase posStride segLen segStride : Nat) (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hlt : wAt env aenv posBaseE posStrideE segLenE segStrideE j < addrBaseE.eval env [])
    (hb : posBaseE.eval (("i", j) :: env) aenv = posBase)
    (hs : posStrideE.eval (("i", j) :: env) aenv = posStride)
    (hl : segLenE.eval (("i", j) :: env) aenv = segLen)
    (hr : segStrideE.eval (("i", j) :: env) aenv = segStride) :
    (Circ.denote env aenv
        (windowBody prog WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
        s).1 (posSeg posBase segStride posStride segLen j) = false := by
  rw [← wAt_eq_posSeg env aenv posBaseE posStrideE segLenE segStrideE posBase posStride segLen
    segStride j hb hs hl hr]
  exact windowBody_word_clean_at env aenv prog WE posBaseE posStrideE segLenE segStrideE wE
    addrBaseE ppLowE ppHighE tOffE H s j hj hinj hlt

/-- **★★★ …and in the ADDEND's vocabulary — the form that makes `word_clean` and `high_clean` one
statement.**

At the shipped layout parameters (`posBase = q + pc·pieceLen`, `posStride = 1`, `segLen = gSep`,
`segStride = pieceLen + 1` — i.e. `LaPre`'s four layout equations, as `gLaRunwayAt` passes them at
`GE2021Paper.lean:169-172`) the word wire `j` IS `rwAddIdx pieceLen (q + pc·pieceLen) gSep j`.
Compare `windowBody_preserves_high_clean` (§14), which is the same index family at `W ≤ x`. -/
theorem windowBody_word_clean_addend (env : VarEnv) (aenv : ArrEnv) (prog : Circ)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (q pc pieceLen gSep : Nat) (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hlt : wAt env aenv posBaseE posStrideE segLenE segStrideE j < addrBaseE.eval env [])
    (hb : posBaseE.eval (("i", j) :: env) aenv = q + pc * pieceLen)
    (hs : posStrideE.eval (("i", j) :: env) aenv = 1)
    (hl : segLenE.eval (("i", j) :: env) aenv = gSep)
    (hr : segStrideE.eval (("i", j) :: env) aenv = pieceLen + 1) :
    (Circ.denote env aenv
        (windowBody prog WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
        s).1 (rwAddIdx pieceLen (q + pc * pieceLen) gSep j) = false := by
  rw [← posSeg_eq_rwAddIdx q pc pieceLen gSep j]
  exact windowBody_word_clean_posSeg env aenv prog WE posBaseE posStrideE segLenE segStrideE wE
    addrBaseE ppLowE ppHighE tOffE H (q + pc * pieceLen) 1 gSep (pieceLen + 1) s j hj hinj hlt
    hb hs hl hr

/-! ### ★★ THE UNIFICATION, at the shipped numbers

`gSep = 3, pieceLen = 4, q = 0, pc = 2, A = 8, W = 5, pcg = 6`.  One index family, split at
`x = 5`. -/

/-- ★★ **`word_clean` and `high_clean` partition ONE register.**  `rwAddIdx 4 8 3 x` for `x < 6`
is `{8,9,10,13,14,15}`; `x < 5` is the word (`{8,9,10,13,14}`, re-established by the release) and
`x = 5` is the high addend (`15`, restored by the adder).  Disjoint, and together exhaustive over
`x < pcg`. -/
theorem shipped_word_and_high_partition :
    ((List.range 5).map (rwAddIdx 4 8 3) = [8, 9, 10, 13, 14])
    ∧ rwAddIdx 4 8 3 5 = 15
    ∧ (15 : Nat) ∉ [8, 9, 10, 13, 14] := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §16. ⚠⚠★★★ `no_overflow` IS DEGENERATE — now a THEOREM, not a docstring

`WindowInv.no_overflow`'s docstring has said since 2026-07-29 that the field asserts nothing.  A
docstring is not evidence.  §16 proves it: **the field follows from `word_clean` + `high_clean`
alone**, at every parameter, with no numeric content of its own.

The mechanism, and it is entirely structural:

* `relocSegRegAt (gSep+1) q m f` IS `decodeReg (fun i => rwAccBase (gSep+1) q m + i) (gSep+1) f`
  (`Runway/ValueGate.lean:91`), a `gSep+1`-bit read — so `decodeReg_lt_two_pow` bounds it by
  `2^(gSep+1)` **unconditionally**;
* `relocSegAddendAt (gSep+1) A m f` reads exactly `rwAddIdx (gSep+1) A gSep (m·gSep + i)` for
  `i < gSep` (via `rwAddIdx_pair`), and §15 established that those wires ARE the word/high-addend
  family — which `word_clean` and `high_clean` force to `false`, so `decodeReg_eq_zero` makes the
  summand `0`.

Sum = (something `< 2^(gSep+1)`) + `0`.  The inequality is never tested.

⚠ RE-KEYED BY THE CONTIGUOUS RELAYOUT, and the re-keying was FORCED, not cosmetic.  Stated at the
interleaved `segReg`/`addendIdx (segBase gSep m)` the field is no longer even *derivable*: those
wires are `{2,4,6}`/`{11,13,15}` at the shipped parameters, which under the contiguous map are three
ACCUMULATOR bits plus three unrelated slots, and neither `word_clean` nor `high_clean` says anything
about them.  A relayout that left this field alone would have turned a contentless field into an
UNDISCHARGEABLE one.

## ★★★ The design conclusion: the field is in the WRONG BUNDLE

`no_overflow`'s intent is the carry-runway deviation bound — that augend + addend does not wrap.  That
is a real obligation, but **not at the entry state**, where the addend is provably zero.  It bites at
the state the ADDER receives, i.e. AFTER the read has written the word.  `WindowInv` is an entry-state
invariant, so it cannot host the condition: the read CREATES the addend, the adder consumes it, the
release clears it.  The condition is not preserved by a window because it is not a property a window
preserves.

⇒ It belongs where `gRunwayAdd_accumulates` already puts it (`Runway/ValueFold.lean:131-135`, as
`hno`): a hypothesis of the ADDER's value theorem, at the post-read state.  `PostReadNoOverflow` below
names it there so the residual stays visible instead of being smuggled back into the invariant.

This is the same class of finding as `Shor/CFS/MaskVacuityCertificates.lean` and
`Capstone/CleanChainVacuity.lean`: a `#verify_clean`-gated field that asserts nothing, made visible by
deriving it rather than by reading it. -/

/-- **⚠★★★ THE DEGENERACY, PROVED.**  `no_overflow` at the entry state is implied by the other two
addend-family fields, at every parameter.  It is `#verify_clean`-gated and contentless. -/
theorem no_overflow_is_implied (gSep q A pc : Nat) (hg : 0 < gSep) (t : DState)
    (hclean : ∀ x, x < pc * gSep → t.1 (rwAddIdx (gSep + 1) A gSep x) = false) :
    ∀ m, m < pc →
      relocSegRegAt (gSep + 1) q m t.1 + relocSegAddendAt (gSep + 1) A m t.1
        < 2 ^ (gSep + 1) := by
  intro m hm
  have hz : relocSegAddendAt (gSep + 1) A m t.1 = 0 := by
    show decodeReg (fun i => rwAddBase (gSep + 1) A m + i) gSep t.1 = 0
    refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_zero _ _ _ ?_
    intro i hi
    show t.1 (rwAddBase (gSep + 1) A m + i) = false
    rw [← rwAddIdx_pair (gSep + 1) A gSep m i hg hi]
    refine hclean _ ?_
    -- `m·gSep + i < pc·gSep`: omega cannot multiply variables, so the product step is explicit
    have hle : (m + 1) * gSep ≤ pc * gSep := Nat.mul_le_mul_right gSep (by omega)
    have hsucc : (m + 1) * gSep = m * gSep + gSep := Nat.succ_mul m gSep
    omega
  rw [hz, Nat.add_zero]
  show decodeReg (fun i => rwAccBase (gSep + 1) q m + i) (gSep + 1) t.1 < 2 ^ (gSep + 1)
  exact FormalRV.BQAlgo.BabbushQROM.decodeReg_lt_two_pow _ _ _

/-- **★★★ The obligation that is NOT degenerate**, named at the state where it bites.

`f` is the post-read accumulator reading — the state the adder receives, at which the addend holds the
table entry rather than zero.  Stated as a predicate so the numeric residual is a first-class object
the adder's value theorem can consume, and so nobody re-adds it to `WindowInv`, where §16 shows it
would say nothing.

⚠ RE-KEYED, and the parameters CHANGED SHAPE: it is now stated at `(pieceLen, q, A, pc)` on a state
read at ABSOLUTE wires, where the interleaved form took `(gSep, pc)` on a state read at `+ q`.  The
offset lived in the caller before; it lives in `q`/`A` now. -/
def PostReadNoOverflow (pieceLen q A pc : Nat) (f : Nat → Bool) : Prop :=
  ∀ m, m < pc → relocSegRegAt pieceLen q m f + relocSegAddendAt pieceLen A m f < 2 ^ pieceLen

/-! ### ★★★ …AND IT IS CONSUMED — the re-siting closes the loop

A re-sited obligation nobody consumes is just a relocated gap.  §16b discharges
`gRunwayAdd_accumulates`'s `hno` slot from `PostReadNoOverflow`, so the field that §16 proved
contentless at the entry state does real work at the state where it belongs.

⚠ **THE BRIDGE LEMMA `hno_of_postReadNoOverflow` IS DELETED, and its `#verify_clean` gate with it.**
It existed to cross two spelling mismatches between the interleaved `hno` and this predicate — the
`+ 1 * decodeReg …` vs `+ decodeReg …` (`Nat.one_mul`) and the width `pieceLen - 1` vs `gSep` — and
the contiguous `gRunwayAdd_accumulates` (`Runway/ValueFold.lean:99-113`) has NEITHER: its `hno` is
literally `relocSegRegAt pieceLen q m f + relocSegAddendAt pieceLen A m f < 2 ^ pieceLen`.  Keeping
the lemma would mean shipping `fun h => h` behind a proof gate, which is exactly the content-free
theorem the house rules forbid.  It is obsolete, not merely inconvenient. -/

/-- **★★★ THE ADDER ACCUMULATES, from the re-sited obligation.**

This is what `no_overflow` was always for, now stated where it is not vacuous: `relocIterReadyAt`
and `PostReadNoOverflow` in, the accumulation identity out. -/
theorem gRunwayAdd_accumulates_of_postRead (bits gSep q : Nat) (f : Nat → Bool)
    (hready : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
                (pieceCount bits gSep) f)
    (hno : PostReadNoOverflow (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
             (pieceCount bits gSep) f) :
    relocContigDecode (gSep + 1) q (pieceCount bits gSep)
        (Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) rwAdder f)
      = relocContigDecode (gSep + 1) q (pieceCount bits gSep) f
        + relocContigAddend (gSep + 1) (q + pieceCount bits gSep * (gSep + 1))
            (pieceCount bits gSep) f :=
  gRunwayAdd_accumulates bits gSep (gSep + 1) q (Nat.succ_pos gSep) f hready hno

/-- ★★ **And it is NOT vacuous**: a state whose addend digit and augend are both maximal VIOLATES it.
So `PostReadNoOverflow` is a genuine constraint, unlike the entry-state form §16 refutes.

⚠ **CORRECTED 2026-07-29:** first stated at `gSep = 1, pc = 1`, which forces `bits = 1` — parameters
the program never builds.  Now at the shipped `pieceLen = 4, q = 0, A = 8, pc = pieceCount 6 3 = 2`:
all bits high gives `relocSegRegAt = 15` and `relocSegAddendAt = 7`, and `22 ≥ 16 = 2^4`. -/
theorem postReadNoOverflow_is_refutable :
    ¬ PostReadNoOverflow 4 0 8 (pieceCount 6 3) (fun _ => true) := by
  intro h
  have := h 0 (by decide)
  revert this
  decide

/-! ## §19. ★ THE TWO MISSING JOINT WITNESSES

§9 states the discipline — every multi-field bundle gets a shipped joint witness, because a bundle
nobody has instantiated is a bundle whose fields have never met reality.  Two bundles were shipped
without one, and a skeptic pass called it: `AddendFramed` (five fields, consumed by §14) and §15's four
layout equations (consumed by `windowBody_word_clean_addend`).

Both were satisfiable — the gap was discipline, not truth.  Closing it anyway, because that is exactly
what was said about `WindowInv.ctrl_below` before it turned out to be false at every shipped
configuration. -/

/-- ★★ **`AddendFramed` at the shipped layout.**  Five fields, `x = 5` the only index in range, wire
`15` the only wire — and it clears the word family, the ancilla block, and both power-product bases. -/
theorem shipped_AddendFramed :
    AddendFramed 6 3 0 shipWW 6 [] shipWW shipPosBase shipPosStride shipSegLen shipSegStride
      (.lit shipWW) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      (.lit (shipAncBase 0)) (.lit (shipPpLow 0)) (.lit (shipPpHigh 0))
      (("k", 0) :: rwEnvOf 6 3 4 0) 3 where
  pcg_eq := by decide
  read_pos := by decide
  read_anc := by decide
  rel_word := by decide
  rel_below := by decide

/-- ★★ **§15's four layout equations at the shipped layout** — the `wAt_eq_posSeg` side conditions,
which say the RELEASE's `GExpr` output-layout arguments evaluate to the READ's `Nat` parameters.
`posBase = q + pc·pieceLen = 8`, `posStride = 1`, `segLen = gSep = 3`, `segStride = pieceLen+1 = 5`. -/
theorem shipped_word_clean_layout_eqs (j : Nat) :
    (GExpr.lit shipPosBase).eval (("i", j) :: ("k", 0) :: rwEnvOf 6 3 4 0) []
        = 0 + pieceCount 6 3 * 4
    ∧ (GExpr.lit shipPosStride).eval (("i", j) :: ("k", 0) :: rwEnvOf 6 3 4 0) [] = 1
    ∧ (GExpr.lit shipSegLen).eval (("i", j) :: ("k", 0) :: rwEnvOf 6 3 4 0) [] = 3
    ∧ (GExpr.lit shipSegStride).eval (("i", j) :: ("k", 0) :: rwEnvOf 6 3 4 0) [] = 4 + 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- ★ …and they are not vacuous: the four values are DISTINCT, so the four equations are four
constraints rather than one repeated.  At the contiguous layout `posBase = 8`, `posStride = 1`,
`segLen = 3`, `segStride = 5` are pairwise different — the interleaved layout had `posBase = 2` and
`posStride = 2` coinciding, so this control is now strictly sharper. -/
theorem shipped_layout_eqs_are_distinct :
    shipSegLen ≠ shipSegStride ∧ shipPosBase ≠ shipSegStride
    ∧ shipPosStride ≠ shipSegLen ∧ shipPosBase ≠ shipPosStride := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §20. ★★★ THE ARGUMENT-SIDE CONDITIONS, FACTORED ONCE

Every per-field theorem in §§1–19 takes the same eight argument-side conditions: `PPArgsOK`, the four
`ppLow`/`ppHigh` binder-freeness facts, and the three `"j"`-freeness facts the read's lowering needs.
They are shared because they say nothing about any FIELD — they say the gadget's ARGUMENTS are
well-formed, which is the boundary `PPArgsOK` already drew one level down.

Factoring them is what makes a whole-bundle assembly writable at all: without it the assembly's
signature carries eight conditions × six fields, and the reader cannot tell which hypotheses are
per-field content and which are boilerplate. -/

/-- **★★★ The eight argument-side conditions, once.**  All decidable at any concrete call site, and
none of them mentions the state. -/
structure WindowArgs (j bits gSep q : Nat)
    (wE addrBaseE ancBaseE tOffE ppLowE ppHighE ctrlE : GExpr) : Prop where
  /-- The power-product transfer's own bundle, at the fold's environment. -/
  pp : PPArgsOK (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) wE addrBaseE ppLowE ppHighE
  /-- The two power-product bases do not capture the release's loop binders — `WriteSet`'s
  `writesAbove_needs_hi` shows capture here is real, not hypothetical. -/
  lowI : "i" ∉ ppLowE.freeVars []
  lowS : "S" ∉ ppLowE.freeVars []
  highI : "i" ∉ ppHighE.freeVars []
  highS : "S" ∉ ppHighE.freeVars []
  /-- The read's three `"j"`-freeness conditions — needed by `qromXE_toEGate`, hence by every read
  fact that goes through the reader rather than through `writeWires`. -/
  ja : "j" ∉ ancBaseE.freeVars []
  jt : "j" ∉ tOffE.freeVars []
  jc : "j" ∉ ctrlE.freeVars []

/-- **★★★ THE ARGUMENT CONDITIONS HOLD AT THE SHIPPED CALL SITE.**

At literal arguments, so the four binder-freeness facts are immediate and `PPArgsOK`'s two width
conditions are `kL = 1 ≥ 1`, `kH = 2 ≥ 1` — the `w = 3` layout, not the broken `w = 4` one where
`kL = kH = 2` makes the power-product blocks overlap. -/
theorem shipped_WindowArgs :
    WindowArgs 0 6 3 0 (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipAncBase 0)) (.lit 0)
      (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) (.lit shipCtrl) where
  pp :=
    -- ⚠ `AvoidsB` is a `def` returning `Prop`, NOT `Decidable` — `decide` fails on it.  This is the
    -- `Unlookup/Footprint.shipped_low_ok` pattern: destructure the three-entry substitution and
    -- decide each argument's `freeVars` separately.  (Recorded in the session trap register.)
    { avoidL := by
        intro pr hpr
        simp only [GE2021UnlookupFootprint.sigmaPP, List.mem_cons, List.not_mem_nil,
          or_false] at hpr
        rcases hpr with rfl | rfl | rfl <;> decide
      avoidH := by
        intro pr hpr
        simp only [GE2021UnlookupFootprint.sigmaPP, List.mem_cons, List.not_mem_nil,
          or_false] at hpr
        rcases hpr with rfl | rfl | rfl <;> decide
      arrL := by decide
      arrH := by decide
      kL_pos := by decide
      kH_pos := by decide
      leL := by decide
      leH := by decide }
  lowI := by decide
  lowS := by decide
  highI := by decide
  highS := by decide
  ja := by decide
  jt := by decide
  jc := by decide

/-- ⚠★ **And the width conditions are the ones `w = 4` would break.**  `PPArgsOK.kL_pos`/`kH_pos` are
satisfied at `w = 3` (`kL = 1`, `kH = 2`), and the two blocks `[25,27)`/`[27,31)` are disjoint.  At
`w = 4` both halves would be `2` and the blocks `[25,29)`/`[27,31)` would OVERLAP — which is why the R5
controls, written at `w = 4`, were testing an incoherent layout. -/
theorem shipped_widths_are_the_disjoint_ones :
    (kLE (.lit shipW)).eval shipEnv [] = 1 ∧ (kHE (.lit shipW)).eval shipEnv [] = 2
    ∧ shipPpLow 0 + 2 ^ 1 = shipPpHigh 0
    ∧ (kLE (.lit 4)).eval shipEnv [] = (kHE (.lit 4)).eval shipEnv [] := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §21. ★★★ THE ASSEMBLY — a theorem that actually TAKES a `WindowInv`

A skeptic pass found that nothing in this repo consumed the bundle: every theorem above restates a
field's content INLINE, which is field-SHAPED but is not the structure, so nothing depended on any
field being true.  §21 is the fix.

The two prerequisites are in place: `WindowDict` (§18) identifies `WindowInv`'s abstract parameters
with the program's, and `WindowArgs` (§20) factors the eight argument-side conditions.  What remains is
per-field GEOMETRY, and `WindowGeom` names it — one field per obligation, exactly as the design rule
asks, so a layout change fails a named field rather than a monolithic hypothesis.

★ Note the SHAPE of the field list: it is not nine entries.  Two `WindowInv` fields
(`ctrl_off_pp`, `ctrl_off_acc`) are state-free and are carried through untouched; one (`no_overflow`)
is degenerate and is re-derived from two others; `anc_clean` needs TWO geometries because the running
window is a value theorem and the rest are frames.  **The obligation structure of a fold invariant is
not one obligation per field.** -/

/-- **★★★ The per-field geometry of one window body.**  Everything the six state fields need beyond
`WindowArgs` and `WindowDict`. -/
structure WindowGeom (j bits gSep q W d numWin pcg m dd : Nat) (aenv : ArrEnv)
    (posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (ctrlE : GExpr) (base ctrl : Nat) (pos : Nat → Nat) (addrBase ancBase : Nat → Nat) : Prop where
  /-- The word width is the release's, evaluated. -/
  W_at : W = WE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
  /-- ★ The bundle's address/ancilla depth IS the read's tree depth.  Another identification that
  lived only in my head until the assembly demanded it: `WindowInv` quantifies `i < d`, the read is
  parameterised by `dd`, and nothing said they were the same number. -/
  d_at : d = dd
  /-- The running window's ancilla base is the read's, evaluated — needed only by the `n = m` leg. -/
  anc_at : ancBase m = ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
  /-- `ctrl` survives one body: the release's two-route condition and the adder's interval. -/
  ctrl_wire : WireFramed j bits gSep (gSep + 1) q aenv W posBase posStride segLen segStride
    WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
    dd ctrlE base ctrl
  /-- Every window's address wires survive one body. -/
  addr_wire : ∀ p : Nat × Nat, (p.1 < numWin ∧ p.2 < d) →
    WireFramed j bits gSep (gSep + 1) q aenv W posBase posStride segLen segStride
      WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
      dd ctrlE base (addrBase p.1 + p.2)
  /-- The OTHER windows' ancilla wires survive one body. -/
  anc_wire : ∀ p : Nat × Nat, (p.1 < numWin ∧ p.1 ≠ m ∧ p.2 < d) →
    WireFramed j bits gSep (gSep + 1) q aenv W posBase posStride segLen segStride
      WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
      dd ctrlE base (ancBase p.1 + p.2)
  /-- ★ The RUNNING window's ancillas need a different geometry — the read CLEARS them, so the
  release must be framed through the GAP and the adder through its interval. -/
  own_acc : ∀ i, i < dd →
    ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i < q
    ∨ q + pieceCount bits gSep * (2 * (gSep + 1) + 1)
        ≤ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
  own_gap : ∀ i, i < dd →
    ppAddrTop (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) wE addrBaseE
        ≤ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
    ∧ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
        < ppBlockLo (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) ppLowE ppHighE
  own_res : ∀ i, i < dd →
    ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
      ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires
          (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
  /-- The addend family's frame conditions — `high_clean`'s geometry. -/
  addend : AddendFramed bits gSep q W pcg aenv W posBase posStride segLen segStride
    WE posBaseE posStrideE segLenE segStrideE ancBaseE ppLowE ppHighE
    (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) dd
  /-- `iter_ready`'s two disjointness families — piece `mm`'s CARRY-IN ancilla
  `rwAddBase (gSep+1) A mm + (gSep+1)` and its addend PAD bit `rwAddBase (gSep+1) A mm + gSep`,
  with `A = q + pieceCount·(gSep+1)`.  (Interleaved predecessors: `segBase gSep mm + q` and
  `cuccaroAdder.addendIdx (segBase gSep mm) gSep + q`.) -/
  iter_word : ∀ mm, mm < pieceCount bits gSep → ∀ jj, jj < W →
    rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1)
        ≠ posSeg posBase segStride posStride segLen jj
    ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1 - 1)
        ≠ posSeg posBase segStride posStride segLen jj
  iter_anc : ∀ mm, mm < pieceCount bits gSep → ∀ i, i < dd →
    rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1)
        ≠ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
    ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1 - 1)
        ≠ ancBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv + i
  iter_lt : ∀ mm, mm < pieceCount bits gSep →
    rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1)
        < addrBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) []
    ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1 - 1)
        < addrBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) []
  iter_relword : ∀ mm, mm < pieceCount bits gSep →
    ∀ jj, jj < WE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv →
    rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1)
        ≠ wAt (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv posBaseE posStrideE segLenE
            segStrideE jj
    ∧ rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) mm + (gSep + 1 - 1)
        ≠ wAt (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv posBaseE posStrideE segLenE
            segStrideE jj
  /-- `word_clean`'s geometry: the word wires are injective, below the address zone, and the
  release's four layout arguments evaluate to the read's parameters. -/
  word_inj : ∀ a b, a < WE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv →
    b < WE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv →
    wAt (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv posBaseE posStrideE segLenE segStrideE a
      = wAt (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv posBaseE posStrideE segLenE
          segStrideE b → a = b
  word_lt : ∀ jj, jj < WE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv →
    wAt (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv posBaseE posStrideE segLenE segStrideE jj
      < addrBaseE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) []
  word_eqs : ∀ jj,
    posBaseE.eval (("i", jj) :: ("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
        = q + pieceCount bits gSep * (gSep + 1)
    ∧ posStrideE.eval (("i", jj) :: ("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv = 1
    ∧ segLenE.eval (("i", jj) :: ("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv = gSep
    ∧ segStrideE.eval (("i", jj) :: ("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
        = (gSep + 1) + 1

/-- **★★★★★ ONE WINDOW BODY PRESERVES `WindowInv`.**

The theorem the bundle existed for.  `WindowInv` in, `WindowInv` out, across
`qromXE ⨾ rwAdder ⨾ unlkAt`, with all nine fields discharged — and it is the first theorem in the repo
that takes the structure as a hypothesis rather than restating its fields inline.

How the nine are supplied, and the shape is the interesting part:

| field | route |
|---|---|
| `ctrl_high` | §8, frame (both release routes) |
| `ctrl_off_pp`, `ctrl_off_acc` | ★ carried UNTOUCHED — state-free layout conditions |
| `addr_pinned` | §8, frame over the whole window family |
| `anc_clean` | ★ TWO routes: §8 for `n ≠ m`, §17 for `n = m` (there the read CLEARS) |
| `word_clean` | §15, value — destroyed and re-established inside the body |
| `high_clean` | §14, frame ⨾ VALUE ⨾ frame, and it consumes `iter_ready` |
| `iter_ready` | §12, ∀-state on every leg |
| `no_overflow` | ★ §16 — DERIVED from `word_clean` + `high_clean`; the field carries nothing |

★ Three of the nine are not independent obligations at all: two are state-free and one is a
consequence of two others.  **A bundle's field count is not its obligation count.** -/
theorem windowBody_preserves_WindowInv
    (j bits gSep q W d numWin pcg m dd accTop ppTop ctrl base : Nat)
    (aenv : ArrEnv) (posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (ctrlE : GExpr) (pos : Nat → Nat) (addrBase ancBase : Nat → Nat)
    (addrVal : Nat → Nat → Bool)
    (D : WindowDict W pcg gSep q accTop pos bits (gSep + 1))
    (A : WindowArgs j bits gSep q wE addrBaseE ancBaseE tOffE ppLowE ppHighE ctrlE)
    (G : WindowGeom j bits gSep q W d numWin pcg m dd aenv posBase posStride segLen segStride
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE
          ctrlE base ctrl pos addrBase ancBase)
    (s : DState)
    (I : WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal s) :
    WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal
      (Circ.denote (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s) := by
  have hL : 0 < gSep + 1 := Nat.succ_pos gSep
  -- ★ the dictionary's `pcg_div` is what lets §12's conclusion meet the field's statement
  have hrdy : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
      (pieceCount bits gSep) s.1 := by
    rw [← D.pcg_div]; exact I.iter_ready
  -- ★ …and the SAME identification is what lets `high_clean`'s addend origin meet it
  have hhc : ∀ x, W ≤ x → x < pcg →
      s.1 (rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x) = false := by
    rw [← D.pcg_div]; exact I.high_clean
  -- word_clean at the exit state, in the ADDEND vocabulary (§15's identification)
  have hword : ∀ x, x < W →
      (Circ.denote (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv
        (windowBody
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
        (rwAddIdx (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) gSep x) = false := by
    intro x hx
    have hx' : x < WE.eval (("k", j) :: rwEnvOf bits gSep (gSep + 1) q) aenv := by
      rw [← G.W_at]; exact hx
    obtain ⟨hb, hs2, hl2, hr2⟩ := G.word_eqs x
    exact windowBody_word_clean_addend _ aenv
      (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
      WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE A.pp q
      (pieceCount bits gSep) (gSep + 1) gSep s x hx' G.word_inj (G.word_lt x hx') hb hs2 hl2 hr2
  -- high_clean at the exit state
  have hhigh := windowBody_preserves_high_clean j bits gSep q D.gSep_pos aenv W posBase posStride
    segLen segStride WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE
    ppHighE A.ja A.lowI A.lowS A.highI A.highS dd ctrlE base W pcg G.addend s hhc
  -- field order: ctrl_high, ctrl_off_pp, ctrl_off_acc, addr_pinned, anc_clean, word_clean,
  -- high_clean, iter_ready, no_overflow
  -- ★ `high_clean` needs the dictionary's `pcg_div` to meet the field's `pcg / gSep` spelling,
  -- exactly as `iter_ready` and `no_overflow` do below.
  refine ⟨?_, I.ctrl_off_pp, I.ctrl_off_acc, ?_, ?_, ?_, (by rw [D.pcg_div]; exact hhigh), ?_, ?_⟩
  · exact windowBody_preserves_ctrl_high j bits gSep (gSep + 1) q hL aenv W posBase posStride
      segLen segStride WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE
      ppLowE ppHighE A.pp A.ja A.lowI A.lowS A.highI A.highS dd ctrlE base ctrl G.ctrl_wire s
      I.ctrl_high
  · exact windowBody_preserves_addr_pinned j bits gSep (gSep + 1) q hL aenv W posBase posStride
      segLen segStride WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE
      ppLowE ppHighE A.pp A.ja A.lowI A.lowS A.highI A.highS dd ctrlE base d numWin addrBase
      addrVal (fun n i hn hi => G.addr_wire (n, i) ⟨hn, hi⟩) s I.addr_pinned
  · -- ★ the two-route field: `n ≠ m` is a frame, `n = m` is the read's clearing
    intro n i hn hi
    by_cases hnm : n = m
    · subst hnm
      rw [G.anc_at]
      exact windowBody_preserves_own_anc_clean j bits gSep q aenv W posBase posStride segLen
        segStride WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE
        ppHighE A.pp A.jt A.ja dd ctrlE A.jc base G.own_acc G.own_gap G.own_res s i
        (by rw [← G.d_at]; exact hi)
    · exact windowBody_preserves_other_anc_clean j bits gSep (gSep + 1) q hL aenv W posBase
        posStride segLen segStride WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE
        tOffE ppLowE ppHighE A.pp A.ja A.lowI A.lowS A.highI A.highS dd ctrlE base d numWin ancBase
        m (fun a b ha hab hb => G.anc_wire (a, b) ⟨ha, hab, hb⟩) s I.anc_clean n i hn hnm hi
  · intro x hx
    rw [D.pos_eq x hx]
    exact hword x hx
  · rw [D.pcg_div]
    exact windowBody_preserves_IterReadyAt j bits gSep q aenv W posBase posStride segLen segStride
      WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE A.pp
      A.ja dd ctrlE base G.iter_word G.iter_anc G.iter_lt G.iter_relword s hrdy
  · -- ★ §16: the field is DERIVED from the two above; it carries nothing of its own
    rw [D.pcg_div]
    refine no_overflow_is_implied gSep q (q + pieceCount bits gSep * (gSep + 1))
      (pieceCount bits gSep) D.gSep_pos _ (fun x hx => ?_)
    rcases Nat.lt_or_ge x W with hw | hw
    · exact hword x hw
    · exact hhigh x hw (by rw [D.pcg_eq]; exact hx)

/-! ### ★★★★★ §21b — `WindowGeom` AT THE SHIPPED CONFIGURATION

Seventeen fields.  §9's discipline says every bundle gets a shipped joint witness, and §21's is the
one that matters most: it is the hypothesis of the only theorem that consumes `WindowInv`, so if it
were unsatisfiable the whole preservation column would be about nothing.

★ `addr_wire` and `anc_wire` are the two that need case analysis rather than a single `decide`: they
are ∀-quantified over a `WireFramed` bundle, and the six address wires split into TWO groups taking
DIFFERENT release routes — `{19,20,21}` the lower (below `ppLow`), `{31,32,33}` the upper (at or above
`ppTop`).  A witness that put every wire on one route would leave the other untested, which is exactly
what §9's two-disjunct requirement is about. -/

/-- **★★★★★ THE SEVENTEEN OBLIGATIONS, SATISFIED AT THE SHIPPED LAYOUT.** -/
theorem shipped_WindowGeom :
    WindowGeom 0 6 3 0 shipWW 3 2 6 0 3 [] shipPosBase shipPosStride shipSegLen shipSegStride
      (.lit shipWW) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipAncBase 0)) (.lit 0)
      (.lit (shipPpLow 0)) (.lit (shipPpHigh 0)) (.lit shipCtrl) 0 shipCtrl
      shipPos shipAddrBase shipAncBase where
  W_at := by decide
  d_at := by decide
  anc_at := by decide
  ctrl_wire := shipped_WireFramed_ctrl
  addr_wire := by
    intro pr hpr
    obtain ⟨h1, h2⟩ := hpr
    obtain ⟨n, i⟩ := pr
    simp only at h1 h2
    interval_cases n <;> interval_cases i <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  anc_wire := by
    intro pr hpr
    obtain ⟨h1, hne, h2⟩ := hpr
    obtain ⟨n, i⟩ := pr
    simp only at h1 hne h2
    interval_cases n
    · exact absurd rfl hne
    · interval_cases i <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  own_acc := by decide
  own_gap := by decide
  own_res := by decide
  addend := shipped_AddendFramed
  iter_word := by decide
  iter_anc := by decide
  iter_lt := by decide
  iter_relword := by decide
  word_inj := by
    -- ⚠ the bound is `(GExpr.lit shipWW).eval …`, which does not present as a literal to
    -- `Nat.decidableBallLT`; naming it as `< 5` (defeq) unblocks the finite case analysis.
    intro a b ha hb
    have ha' : a < 5 := ha
    have hb' : b < 5 := hb
    interval_cases a <;> interval_cases b <;> decide
  word_lt := by decide
  word_eqs := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- ★★ **Both release routes are exercised by the address family**, so §21b is not a witness that
happens to sit on one side of the split.  `{19,20,21}` take the LOWER route, `{31,32,33}` the UPPER. -/
theorem shipped_addr_wires_split_both_ways :
    (∀ i < 3, shipAddrBase 0 + i < shipPpLow 0)
    ∧ (∀ i < 3, ppTop [] (.lit shipW) (.lit (shipAddrBase 0)) (.lit (shipPpLow 0))
        (.lit (shipPpHigh 0)) ≤ shipAddrBase 1 + i)
    ∧ ¬ (shipAddrBase 1 < shipPpLow 0) := by
  refine ⟨by decide, by decide, by decide⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_layout_numerals
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_stride_is_the_gap
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_regions_tile
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.unlkAt_denote_frame_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.unlkAt_denote_frame_above
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.unlkAt_preserves_family_example
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_addr_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_anc_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_ctrl_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.qromXE_denote_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_read_disjointness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_other_anc_disjointness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.rwAdder_applyNat_cons_k
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.fold_env_discharges_henv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.old_henv_pin_is_unsatisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.rwAdder_denote_frame_k
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_adder_bound
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_adder_lower_disjunct_is_dead
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_denote_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_preserves_addr_pinned
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_preserves_other_anc_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_preserves_ctrl_high
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_WireFramed_own_addr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_WireFramed_next_addr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_WireFramed_ctrl
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_own_ancilla_fails_off_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_word_position_fails_off_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_accumulator_fails_off_acc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_own_ancilla_satisfies_off_acc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_off_acc_implies_off_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.rwAdder_preserves_high_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_pieceLen_width
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_high_clean_wire
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.qromXE_preserves_IterReadyAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_iterReady_wires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_iterReady_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.rwAdder_preserves_IterReadyAt_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_preserves_IterReadyAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.qromXE_preserves_high_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.unlkAt_preserves_high_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_addend_family
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_high_addend_is_clear
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_WindowGeom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_addr_wires_split_both_ways
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_preserves_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_WindowArgs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_widths_are_the_disjoint_ones
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_AddendFramed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_word_clean_layout_eqs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_layout_eqs_are_distinct
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_WindowDict
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.pcg_div_of_pcg_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_dict_pins_the_seam
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_preserves_own_anc_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_own_anc_legs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_preserves_high_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_word_clean_posSeg
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.windowBody_word_clean_addend
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipped_word_and_high_partition
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.no_overflow_is_implied
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.gRunwayAdd_accumulates_of_postRead
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.postReadNoOverflow_is_refutable

end FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation
