/-
  FormalRV.Shor.Program.SemiClassicalWeld — welding against the NONCOMPUTABLE quantum IR.

  Earlier in this effort I claimed the repo's quantum IR "cannot be welded" because its gates
  are noncomputable.  That was wrong, and the correction matters:

    * `noncomputable` blocks `#eval` — compilation to executable code.
    * It does NOT block the KERNEL from checking term equality.  `rfl` works fine on
      noncomputable terms, including ones carrying real angles, as long as both sides reduce to
      the same term.

  So the quantum IR can be welded after all — by PROOF rather than by evaluation, which is
  strictly stronger than the `#eval`-based welds used for the reversible fragment.

  The target is the repo's own semi-classical inverse QFT ladder:

      scCPhase ctrl tgt θ    = Com.meas ctrl (Com.embedU (BaseUCom.Rz θ tgt)) Com.cskip
      BaseCom.measure n      = Com.meas n Com.cskip Com.cskip
      scLadderAt dim b w k   = Com.useq (foldl over jc of scCPhase jc (b+k) (ladderAngleAt b k jc))
                                        (Com.embedU (BaseUCom.H (b+k)))
      scStageAt  dim b w k   = Com.useq (scLadderAt dim b w k) (BaseCom.measure (b+k))
      semiClassicalCountdownAt dim b w (k+1)
                             = Com.useq (scStageAt dim b w k) (countdown … k)

  Our `cif c (Rz q k)` lowers to `Com.meas c (embedU (Rz (-(π/2^k)) q)) cskip` — literally
  `scCPhase`.  The gadgets below mirror the repo's ASSOCIATION exactly (its countdown recurses
  head-first, its ladder folds left from `cskip`), which is what `rfl` needs.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT

namespace FormalRV.Shor.Program.SemiClassicalWeld

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
open GExpr Circ

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM

/-- Gadgets mirroring the repo's semi-classical ladder, association for association.
    `cb` is the classical-slot base; the lowering identifies a slot with the wire it came from,
    so welding uses `cb = base`. -/
def scGadgets : GadgetEnv :=
  [ -- scLadderAt: fold the classically-controlled phases in, then H.  `forRange` folds LEFT
    -- from `cskip`, exactly like the repo's `List.foldl … Com.cskip`.
    { name := "scLadderAt", params := ["base","w","k","cb"]
    , body := forRange "j" (add (v "k") (lit 1)) (v "w")
                (Circ.cif (add (v "cb") (v "j"))
                   (Circ.Rz (add (v "base") (v "k")) (sub (v "j") (v "k"))))
              ⨾ Circ.H (add (v "base") (v "k")) }
    -- scStageAt: ladder, then measure the wire.
  , { name := "scStageAt", params := ["base","w","k","cb"]
    , body := gc "scLadderAt" [v "base", v "w", v "k", v "cb"]
              ⨾ Circ.measure (add (v "base") (v "k")) (add (v "base") (v "k")) }
    -- semiClassicalCountdownAt: HEAD-FIRST recursion, stage (n-1) then the rest.
  , { name := "scCountdownAt", params := ["base","w","n","cb"]
    , body := ite (GPred.nonzero (v "n"))
                ( gc "scStageAt" [v "base", v "w", sub (v "n") (lit 1), v "cb"]
                  ⨾ gc "scCountdownAt" [v "base", v "w", sub (v "n") (lit 1), v "cb"] )
                skip }
  ]

/-- Instantiate a gadget at concrete parameters. -/
private def mk (env : VarEnv) (c : Circ) : Circ := Circ.instantiate scGadgets [] 200 env c

/-! ## The weld — kernel-checked, not evaluated

Each statement says: lowering OUR program through `Circ.toBaseCom` yields the repo's term, on
the nose.  These are `theorem … := by rfl`, so the Lean kernel checks them; nothing here is
`#eval`-ed, and the real angles are compared as terms.

⚠ LANE REAP 2026-08-13 — these five were stated through `Circ.toBaseCom!`, i.e.
`(toBaseCom …).getD Com.cskip`, which turns a lowering FAILURE into a true theorem about the
IDENTITY circuit.  `toBaseCom!` is now deleted; each statement is against `Circ.toBaseCom`
directly and carries its own `some`, so TOTALITY of the lowering is part of what is proved
rather than something the `.getD` silently supplied. -/

/-- One ladder, w = 3, k = 1, base = 0. -/
theorem scLadder_w3_k1 :
    Circ.toBaseCom [] 8 (mk [("base",0),("w",3),("k",1),("cb",0)]
        (gc "scLadderAt" [v "base", v "w", v "k", v "cb"])) [] 0
      = some (scLadderAt 8 0 3 1) := by rfl

/-- One full stage (ladder + measurement), w = 3, k = 1. -/
theorem scStage_w3_k1 :
    Circ.toBaseCom [] 8 (mk [("base",0),("w",3),("k",1),("cb",0)]
        (gc "scStageAt" [v "base", v "w", v "k", v "cb"])) [] 0
      = some (scStageAt 8 0 3 1) := by rfl

/-- **The whole semi-classical inverse-QFT ladder at w = 3.** -/
theorem scCountdown_w3 :
    Circ.toBaseCom [] 8 (mk [("base",0),("w",3),("n",3),("cb",0)]
        (gc "scCountdownAt" [v "base", v "w", v "n", v "cb"])) [] 0
      = some (semiClassicalCountdownAt 8 0 3 3) := by rfl

/-- Same at w = 4, and at a nonzero register offset. -/
theorem scCountdown_w4_base2 :
    Circ.toBaseCom [] 12 (mk [("base",2),("w",4),("n",4),("cb",2)]
        (gc "scCountdownAt" [v "base", v "w", v "n", v "cb"])) [] 0
      = some (semiClassicalCountdownAt 12 2 4 4) := by rfl

/-- And at w = 5. -/
theorem scCountdown_w5 :
    Circ.toBaseCom [] 16 (mk [("base",0),("w",5),("n",5),("cb",0)]
        (gc "scCountdownAt" [v "base", v "w", v "n", v "cb"])) [] 0
      = some (semiClassicalCountdownAt 16 0 5 5) := by rfl

/-! ## Axiom check — these rest on the standard kernel only. -/
#print axioms scLadder_w3_k1
#print axioms scStage_w3_k1
#print axioms scCountdown_w3
#print axioms scCountdown_w4_base2
#print axioms scCountdown_w5

end FormalRV.Shor.Program.SemiClassicalWeld
