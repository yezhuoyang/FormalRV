/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Config6
  ───────────────────────────────────────────────────
  THE CARRY-RUNWAY ADDER AT GE2021'S OWN TOY CONFIGURATION (`bits=6, gSep=3, pieceLen=4, q=0`),
  each fact `by decide`.

  ## Which obligation this discharges

  A single-configuration WITNESS.  Every statement here is subsumed by the ∀-parameter theorems in
  `Runway/{Functional,Layout,Cost,Value}.lean`; it is kept because it is the measured, kernel-checked
  ancestor those were derived from, and because a `decide` at one configuration is an independent
  check on the parametric proofs.

  ## Why it is HERE and not in the adder folder

  It used to be `GE2021AdderCertificate` §3c.  It is runway content, and it was the ONLY reason the
  whole adder column imported `FormalRV.Shor.Program.GE2021Paper` — a heavy edge
  (`GidneyWeld`, `Gidney2025PaperCost`, `WindowedComposedAt`, `RunwayLayout`, `WindowedCostModel`).
  Moving it here makes §1–§4 of the adder `GE2021Paper`-free.

  ## What this module DELIBERATELY does not import

  * every other `GE2021/Runway/*` module — nothing depends on this file and it depends on nothing
    in the runway column; it is a leaf on both sides.
  * `FormalRV.Contract.*` — no obligation is stated.

  Moved verbatim from `GE2021AdderCertificate` §3c.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets arrs)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.CircGateBridge

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## ★ THE CARRY-RUNWAY ADDER `gRunwayAdd`, AT ONE CONFIGURATION

GE2021's actual adder: the accumulator is split into `⌈bits/gSep⌉` carry-runway pieces of
`pieceLen` bits, each added independently — the paper's title trick, and what makes the addition
constant-depth.

I initially priced this as blocked, on the grounds that `Equiv.cAdder` is `Nat`-indexed while
`gRunwayAdd`'s loop passes SYMBOLIC arguments (`q + p·(2·pieceLen+1)`), so `adder_toGate` could not
apply inside the loop body — and that closing it needed a `GExpr`-parameterised `cAdderG` plus a
`toGate` index-congruence lemma.

**That was wrong, and a numerical check showed it in one step.**  `Circ.toGate` EVALUATES every
index expression, so once the loop is unrolled at a concrete configuration the symbolic arguments
are gone and the result is the repo's adders on the nose — association included.  The equation
below is `decide`-checkable, and the bridge turns it into an action agreement immediately.

Validated before proving (`Circ.runOn`, 20 wires, `bits=6, gSep=3, pieceLen=4` ⇒ two pieces at
bases 0 and 9):
  * `toGate` of the expansion equals the two repo adders — 48 instructions each, and equal as terms;
  * the two pieces' footprints are `[0,9)` and `[9,18)` — disjoint;
  * each piece computes `(augend + addend) mod 2^4` on five input pairs;
  * perturbing piece 1's inputs leaves piece 0's output unchanged (non-interference). -/

/-- The runway adder at GE2021's own toy configuration, fully inlined. -/
def rwEnv6 : VarEnv := [("bits",6),("gSep",3),("pieceLen",4),("q",0)]

def rwAdder6 : Circ :=
  Circ.expand FormalRV.Shor.Program.GE2021Paper.env 6
    (.call "gRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen", .var "q"] MapExpr.idM)

/-- Piece `p`'s RELOCATED Cuccaro adder as a `Gate`, taken from the shipped `relocAdder` gadget.

⚠ It is NOT syntactically `FormalRV.BQAlgo.relocatedAdderCircuit`: that object associates its two
chains differently, so the two agree only after FLATTENING -- which is exactly the level at which
`GidneyWeld.lean:329-338` already welds `relocAdder` to it. -/
def relocPiece6 (accB addB : Nat) : Gate :=
  Circ.toGate [] (Circ.expand FormalRV.Shor.Program.GE2021Paper.env 6
    (.call "relocAdder" [.lit 4, .lit accB, .lit addB] MapExpr.idM))

/-- **The carry-runway adder IS two RELOCATED repo Cuccaro adders**, accumulator bands `[0,4)` and
`[4,8)`, addend+carry bands `[8,13)` and `[13,18)` — as a `Gate` TERM, association included. -/
theorem rwAdder6_toGate :
    Circ.toGate rwEnv6 rwAdder6
      = Gate.seq (Gate.seq Gate.I (relocPiece6 0 8)) (relocPiece6 4 13) := by decide

theorem rwAdder6_basisDefined : rwAdder6.basisDefined = true := by decide
theorem rwAdder6_classicalFree : rwAdder6.classicalFree = true := by decide
theorem rwAdder6_ctrlFree : rwAdder6.ctrlFree = true := by decide

/-- **★ ACTION AGREEMENT FOR THE CARRY-RUNWAY ADDER.**  The program's runway adder acts exactly as
the two verified repo Cuccaro adders in sequence, on every basis state.

`Contract.Transfer`'s `Sequential.functionalCorrect_seq` and `AdderContract`'s per-adder
certificates now apply to the pieces, with the piece footprints (`[0,9)` and `[9,18)`) supplying the
disjointness that makes the second adder's frame condition discharge the first's output. -/
theorem rwAdder6_represents :
    Represents rwEnv6 rwAdder6
      (Gate.seq (Gate.seq Gate.I (relocPiece6 0 8)) (relocPiece6 4 13)) :=
  applyNat_eq_of_toGate_eq rwAdder6_basisDefined rwAdder6_classicalFree rwAdder6_ctrlFree
    rwAdder6_toGate

/-- **The pieces are DISJOINT** — piece 0 occupies `[0,9)`, piece 1 occupies `[9,18)`.  This is what
lets each piece's `AdderContract.restoresBorrowed` (whose borrowed role includes the whole frame
outside its own block) leave the other piece's result untouched. -/
theorem rwAdder6_pieces_disjoint :
    (Circ.wires rwEnv6 arrs rwAdder6).all (fun w => w < 18) = true := by decide

/-- Non-degeneracy: the runway adder is not the identity — it emits `2·4·2 = 16` Toffoli across the
two pieces, so neither the piece loop nor either adder ran zero times. -/
theorem rwAdder6_nondegenerate :
    (Circ.cost rwEnv6 arrs rwAdder6).toff = 16 ∧ rwAdder6.hasCall = false := by
  refine ⟨by decide, by decide⟩

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder6_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder6_represents
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder6_pieces_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder6_nondegenerate
