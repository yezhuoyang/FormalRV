/-
  FormalRV.QParamSpecPPM.Census
  ─────────────────────────────
  **THE SYNTACTIC CENSUS OF A `.qppm` PROGRAM — five walks, one home.**

  ## ★★★ WHY THIS FILE EXISTS

  `DJTransport.lean` grew five AST walks — `approxSources`, `hasBareMeas`, `frameCs`, `prepMagics`,
  `prepAll` — while closing the DJ row.  None of them is about DJ.  Each is a question you ask of
  ANY artifact: does it approximate, does it carry the unreachable `meas` constructor, does it
  carry a Clifford frame the ground lowering would drop, does it prepare a DISTILLED state, does it
  prepare a state at all.

  The moment a second and third paper wanted the same five questions, the choice was one home or
  three copies.  This tree's rule is one canonical path and delete by consumer count, so: one home.

  ## ⚠⚠ EVERY ONE OF THESE IS A COUNTER, AND A COUNTER CAN BE BLIND

  This is not a general caution, it is this tree's most expensive recurring defect:

  * `magicCount`'s `call` arm returned `0` for a whole gadget, so a program full of magic scored
    zero;
  * `QParamPPMAST.events` carries `| .frameC _ => []`, so nine deleted Cliffords produced nothing for
    `refusals` to count and TWO shipped counters called the program clean;
  * a `Clifford` scored `0` on both sides of an agreement test — **two counters agreeing on zero
    is not agreement**.

  ⇒ **EVERY census theorem in a transport file must be paired with a control that shows the SAME
  walk returning nonzero on something.**  A `= 0` line whose walk is never shown counting is not
  evidence.  §C below gives the leaf-level controls once, so a transport file only owes the
  artifact-level ones.

  ## ⚠ WHAT THESE ARE NOT

  They are SYNTAX.  `approxSources p = 0` says the program contains no approximating constructor;
  it does not say the program is correct, and it says nothing about the `.prog` it came from.
  The link to the circuit is the transport file's §1 linchpin (`… IS the compilation`), not this
  file.
-/
import FormalRV.QParamSpecPPM.Surface.FromQppm

namespace FormalRV.QParamSpecPPM.Census

open FormalRV.QParamPPM
open FormalRV.QParamPPM

/-! ## §A THE FIVE WALKS -/

/-- ★ **EVERY APPROXIMATING CONSTRUCTOR, HUNTED DIRECTLY.**  The PPM layer adds exactly one thing
to a spec — an error term — and it comes only from a rotation with no exact Clifford+T form, or
from a DISTILLED resource state.

⚠⚠ **THE SPECIES DECIDES, and this arm has been wrong before.**  A `|T⟩`/`|CCZ⟩` carries an
infidelity; a `|Y+⟩` is a STABILISER state prepared exactly by a Clifford, so it must NOT count.
This arm read `.prepMagic _ _ => 1` before `yState` existed, and leaving it that way would have
made every Clifford-bearing program in the corpus look approximate the moment the π/4 gadget
landed — DJ's program alone prepares nine `|Y+⟩`. -/
def approxSources : QParamPPMAST → Nat
  | .ppmRot _ _ _ _ _ _ _ _ => 1
  | .rot _                => 1
  | .prepMagic sp _       => if sp.isMagic then 1 else 0
  -- ★ a distilled `|CCZ>` with linked pairs: one approximating resource, as `|CCZ>` is
  | .prepAutoCcz _        => 1
  | .app a b | .ite _ a b => approxSources a + approxSources b
  | .cond _ b | .embed _ b => approxSources b
  | .condNot _ b          => approxSources b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => approxSources b
  | _ => 0

/-- ★ Does the term carry `QParamPPMAST.meas`, the bare single-wire measurement?

⚠ **A PARSED `.qppm` CANNOT.**  `File.lean`'s `measure` production always builds `.measP`, and
`Render` prints `.meas q c` and a single-`Z` `.measP` as the SAME line — so the round-trip check
(`render (parse t) = t`) cannot see the collapse.  Only `Circ.toQParamPPMAST` ever builds `.meas`.
Two constructors for one concept; this walk is what pins the asymmetry. -/
def hasBareMeas : QParamPPMAST → Bool
  | .meas _ _             => true
  | .app a b | .ite _ a b => hasBareMeas a || hasBareMeas b
  | .cond _ b | .embed _ b => hasBareMeas b
  | .condNot _ b          => hasBareMeas b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasBareMeas b
  | _ => false

/-- ★★ **CLIFFORD FRAME UPDATES — the constructor the ground lowering DROPS.**

`QParamPPMAST.events` and `eventsIn` both carry `| .frameC _ => []`, and `injectT` used to turn every
π/4 rotation into one, so **every Clifford in the corpus vanished on the way down** (measured on
DJ at `n = 3`: nine in, zero out).  The repair made `injectT`'s π/4 arm emit the `quarterRot`
MEASUREMENT gadget instead, every piece of which survives.

⇒ `frameCs p = 0` is therefore the statement *"nothing in this program will be silently deleted by
the lowering"*, and it is the line that breaks if a `frameC` producer is ever reintroduced. -/
def frameCs : QParamPPMAST → Nat
  | .frameC _             => 1
  | .app a b | .ite _ a b => frameCs a + frameCs b
  | .cond _ b | .embed _ b => frameCs b
  | .condNot _ b          => frameCs b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => frameCs b
  | _ => 0

/-- ★ **DISTILLED resource states only** — the ones a stabiliser semantics cannot represent. -/
def prepMagics : QParamPPMAST → Nat
  | .prepMagic sp _       => if sp.isMagic then 1 else 0
  | .prepAutoCcz _        => 1
  | .app a b | .ite _ a b => prepMagics a + prepMagics b
  | .cond _ b | .embed _ b => prepMagics b
  | .condNot _ b          => prepMagics b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => prepMagics b
  | _ => 0

/-- ★ **EVERY resource state, magic or not** — the anti-vacuity partner of `prepMagics`.

⚠ Without it, `prepMagics p = 0` reads as *"this program prepares no states"*, which after the
π/4 repair is FALSE of every Clifford-bearing program in the corpus. -/
def prepAll : QParamPPMAST → Nat
  | .prepMagic _ _        => 1
  | .prepAutoCcz _        => 1
  | .app a b | .ite _ a b => prepAll a + prepAll b
  | .cond _ b | .embed _ b => prepAll b
  | .condNot _ b          => prepAll b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => prepAll b
  | _ => 0

/-! ## §B GADGET-LEVEL LIFTS — the same five questions asked of a named unit

A transport file wants both *"the PROGRAM does not approximate"* and *"but the LIBRARY it ships
with does"* — the second being the control that makes the first mean something.  Both are lookups
by gadget name, so they are written once here. -/

/-- The census of a named gadget's body, `none` if the file declares no such gadget.
⚠ Returns `none` rather than `0` on a miss: a missing gadget scoring `0` is exactly how a control
stops firing without anyone noticing (a renamed unit makes `… .all (… == 0)` VACUOUSLY true). -/
def gadgetCensus (f : QppmFile) (name : String) (w : QParamPPMAST → Nat) : Option Nat :=
  (f.gadgets.find? (fun g => g.name == name)).map (fun g => w g.body)

/-- Is there a gadget in the file for which `w` is nonzero?  The shape every anti-vacuity control
in a transport file takes. -/
def someGadgetHas (f : QppmFile) (w : QParamPPMAST → Nat) : Bool :=
  f.gadgets.any (fun g => 0 < w g.body)

/-! ## §B′ ⚠⚠⚠ **THE FIVE WALKS ARE BLIND TO `.call`, AND ON A PAPER PROGRAM THAT IS FATAL**

`QParamPPMAST.call` (`Descent/QParamPPM.lean:308`) matches none of the arms above, so it falls to
`| _ => 0`.  For `DJ` that is harmless — its program is `H`/`X`/`CNOT`/`measure` written INLINE
with a single call — and `DJTransport` pairs each `= 0` with a per-gadget companion.

**IT IS NOT HARMLESS FOR THE PAPERS.**  Measured 2026-08-24: `GE2021`'s program body is nothing
but calls, and `approxSources` scores it **0** — while six of its gadgets approximate
(`cuccaroMAJ`, `cuccaroUMA`, `unaryQROMSegCoh`, `powerProduct`, `gIdealIQFTRead`,
`gExpWindowRead`) and four prepare distilled `|T⟩`.  `Gidney2025` scores **0** the same way,
with magic in `gidneyFirst`/`gidneyInterior`/`gidneyLast`/`powerProduct`.

⇒ **`approxSources f.prog = 0` ON A PAPER ARTIFACT IS THE `magicCount`-`call`-arm DEFECT AGAIN**,
the one this tree already paid for: a counter with a blind arm reports zero, and zero reads as
exactness.  Do not state it.  State `fileCensus` instead. -/

/-- Every gadget named by a body, through all the structural arms. -/
def callsIn : QParamPPMAST → List String
  | .call nm _ _          => [nm]
  | .app a b | .ite _ a b => callsIn a ++ callsIn b
  | .cond _ b | .embed _ b => callsIn b
  | .condNot _ b          => callsIn b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsIn b
  | _ => []

/-- ★★★ **THE WHOLE-FILE CENSUS — the program body PLUS every gadget body.**

No fuel and no call-following, deliberately: it is an OVER-approximation of what a run can reach
(it counts a gadget the program never calls) and therefore SOUND FOR PRESENCE — `0 < fileCensus`
means the artifact really does contain the thing.  ⚠ It is correspondingly NOT sound for absence
in the reachability sense; `fileCensus f w = 0` says the constructor occurs nowhere in the file at
all, which is a stronger and simpler claim than "no run reaches one".

⚠ A fuel-bounded call-following version would UNDER-count on exhaustion, and `unaryQROMSegCoh`
(`GE2021.prog:582`) is genuinely recursive — an under-count in the direction of `= 0` is the
one error mode that must not be available here. -/
def fileCensus (f : QppmFile) (w : QParamPPMAST → Nat) : Nat :=
  w f.prog + (f.gadgets.map (fun g => w g.body)).foldl (· + ·) 0

/-! ## §C ★★★ THE WALKS ARE SHOWN COUNTING — once, at the leaves

These are the controls that make every `= 0` in a transport file evidence rather than an
impression.  They are about the WALKS, not about any artifact, so they belong here and a transport
file never restates them. -/

/-- ⚠ `approxSources` fires on a parametric rotation and on a DISTILLED state — and NOT on the
`|Y+⟩` a Clifford gadget prepares.  All three directions, because the middle one is the arm that
was wrong. -/
theorem approxSources_discriminates :
    approxSources (.prepMagic .yState (.lit 0)) = 0
  ∧ approxSources (.prepMagic .tState (.lit 0)) = 1
  ∧ approxSources (.prepMagic .cczState (.lit 0)) = 1 := by
  refine ⟨rfl, rfl, rfl⟩

/-- ⚠ `frameCs` is shown counting one, so a `frameCs … = 0` elsewhere is not blindness. -/
theorem frameCs_sees_a_clifford_frame :
    frameCs (.frameC ⟨false, .lit 2, [⟨.lit 0, FormalRV.PPM.Prog.PKind.z, PReg.q⟩]⟩) = 1 := rfl

/-- ⚠ …and is shown NOT counting a Pauli frame, which IS carried by the lowering. -/
theorem frameCs_ignores_a_pauli_frame :
    frameCs (.frameP [⟨.lit 0, FormalRV.PPM.Prog.PKind.x, PReg.q⟩]) = 0 := rfl

/-- ⚠ `hasBareMeas` is shown firing, so `= false` on an artifact is a fact about the artifact. -/
theorem hasBareMeas_sees_a_bare_meas :
    hasBareMeas (.meas (.lit 0) (.lit 0)) = true := rfl

/-- ⚠ `prepMagics` discriminates on the SPECIES; `prepAll` does not. -/
theorem prepMagics_discriminates_on_species :
    prepMagics (.prepMagic .yState (.lit 0)) = 0
  ∧ prepMagics (.prepMagic .tState (.lit 0)) = 1
  ∧ prepAll (.prepMagic .yState (.lit 0)) = 1 := by
  refine ⟨rfl, rfl, rfl⟩

/-- ⚠⚠⚠ **THE BLINDNESS OF §B′, PINNED AS A THEOREM RATHER THAN LEFT AS A REMARK.**

A call to a gadget that prepares a `|T⟩` and turns on every approximating constructor there is
scores **zero** on all five walks.  This is the line that stops `approxSources prog = 0` from
being read as *"this program is exact"* on any artifact whose program body delegates — which is
both paper artifacts.

★ It is stated as an equality on a call to a name that does not even have to exist, because the
walks never look at the callee at all: the blindness is structural, not a lookup failure. -/
-- ⚠ FULLY QUALIFIED ON PURPOSE.  Two distinct `GExpr` types are in scope here — `QParamPPM`'s and
--   `Shor.Program.GateLang`'s — and `QParamPPMAST.call` takes the LATTER.  An unqualified `GExpr`
--   resolves to the wrong one and the mismatch is reported at the argument, not at the binder.
theorem walks_are_blind_to_call (nm : String)
    (args : List FormalRV.Shor.Program.GateLang.GExpr)
    (m : FormalRV.Shor.Program.GateLang.MapExpr) :
    approxSources (.call nm args m) = 0
  ∧ prepMagics   (.call nm args m) = 0
  ∧ prepAll      (.call nm args m) = 0
  ∧ frameCs      (.call nm args m) = 0
  ∧ hasBareMeas  (.call nm args m) = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ★ …and `callsIn` is the walk that DOES see it, so §B′ has a witness both ways. -/
theorem callsIn_sees_a_call (nm : String)
    (args : List FormalRV.Shor.Program.GateLang.GExpr)
    (m : FormalRV.Shor.Program.GateLang.MapExpr) :
    callsIn (.call nm args m) = [nm] := rfl

end FormalRV.QParamSpecPPM.Census

-- reparse-2026-08-29
