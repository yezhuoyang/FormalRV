/-
  FormalRV.Shor.Program.GE2021StageWeld — an interleaved, recycled stage, welded.

  ## ⚠ READ FIRST — this file's target is NOT GE2021's circuit

  `ehStageTarget` below is a PER-EXPONENT-BIT stage (one `H`, one multiply, one `scStageAt`
  per bit `k`), and `ehRegister` folds it over bits.  GE2021 Fig-2 is PER-WINDOW: prepare a
  whole `wEmax`-bit window register, apply ONE windowed multiply, read the window
  semi-classically, then recycle it.  The repo's object for that is

      Audit/GidneyEkera2021/Recycled/Interleaved/RecycledEHInterleaved.interleavedPerWindowRecycledFF

  and it is welded in `GE2021Composed.lean`.  Treat THAT as the GE2021 weld.

  What survives here is the narrower claim the theorems actually make: `scStageAt` composes with
  a prepare and a multiply in the stated order, and our language emits that composition on the
  nose.  That is a language-expressiveness result about `Com.useq`/`scStageAt` nesting, reused
  by `GE2021Composed`; it is NOT a claim that this shape is the paper's algorithm.  Nothing
  downstream should read `ehRegister_w3` as "the GE2021 register is verified".

  With the semi-classical ladder welded (`SemiClassicalWeld`), the interleaved stage follows.
  GE2021's schedule per exponent bit is

      H (prepare |+⟩) ; controlled modular multiply ; [phase from measured bits ; H ; measure]

  and the bracketed part is exactly the repo's `scStageAt`.  So the target can be assembled from
  REPO pieces in the paper's order —

      Com.useq (Com.useq (Com.embedU (BaseUCom.H …))          -- prepare
                         (Com.embedU (Gate.toUCom … mul)))     -- controlled multiply
               (scStageAt dim base w k)                        -- the repo's semi-classical stage

  — and our program is proved equal to it by `rfl`, kernel-checked.

  ## A real modelling point this surfaced

  The multiply here is CX-only.  That is not laziness: `Gate.ctrlBy` refuses to control a `CCX`
  (a 3-control gate needs an ancilla, and `Gate` has none), so **the windowed multiplier cannot
  be controlled by adding a control to the whole circuit** — it contains Toffolis.  GE2021 does
  not do that either: the control is pushed down onto the *additions* inside the multiplier,
  which is why the paper's cost is "controlled adds", not "a controlled multiplier".  Our
  `toGate?`/`ctrlBy` refusing the naive form is the language reporting that correctly rather
  than silently emitting something unimplementable.
-/
import FormalRV.Shor.Program.SemiClassicalWeld

namespace FormalRV.Shor.Program.GE2021StageWeld

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
open GExpr Circ

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args

/-- The gadgets of `SemiClassicalWeld`, plus the interleaved stage and the recycled register. -/
def ehGadgets : GadgetEnv :=
  FormalRV.Shor.Program.SemiClassicalWeld.scGadgets ++
  [ -- a CX-only multiply stand-in: the control lands on each CX, giving CCX (see the note above)
    { name := "mulBody", params := ["n","src","tgt"]
    , body := forRange "i" (lit 0) (v "n")
                (CX (add (v "src") (v "i")) (add (v "tgt") (v "i"))) }
    -- ONE interleaved stage: prepare ; controlled multiply ; semi-classical stage
  , { name := "ehStage", params := ["base","w","k","cb","n","src","tgt"]
    , body := ( Circ.H (add (v "base") (v "k"))
                ⨾ Circ.ctrl (add (v "base") (v "k")) (gc "mulBody" [v "n", v "src", v "tgt"]) )
              ⨾ gc "scStageAt" [v "base", v "w", v "k", v "cb"] }
    -- the recycled register: stages k = w-1 … 0, head-first like the repo's countdown
  , { name := "ehRegister", params := ["base","w","m","cb","n","src","tgt"]
    , body := ite (GPred.nonzero (v "m"))
                ( gc "ehStage" [ v "base", v "w", sub (v "m") (lit 1), v "cb"
                               , v "n", v "src", v "tgt" ]
                  ⨾ gc "ehRegister" [ v "base", v "w", sub (v "m") (lit 1), v "cb"
                                    , v "n", v "src", v "tgt" ] )
                skip }
  ]

private def mk (env : VarEnv) (c : Circ) : Circ := Circ.instantiate ehGadgets [] 300 env c

/-- **The target, assembled from repo pieces in the paper's order.** -/
noncomputable def ehStageTarget (dim base w k : Nat) (mul : Gate) : BaseCom dim :=
  Com.useq
    (Com.useq (Com.embedU (BaseUCom.H (base + k)))
              (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim mul)))
    (scStageAt dim base w k)

/-- The controlled CX-cascade the stage multiplies by, as a `Gate`. -/
def mulCtrl (c n src tgt : Nat) : Gate :=
  (Gate.ctrlBy c ((Circ.toGate? [] []
      (Circ.instantiate ehGadgets [] 100 [("n",n),("src",src),("tgt",tgt)]
        (Circ.call "mulBody" [var "n", var "src", var "tgt"]))).getD Gate.I)).getD Gate.I

/-! ## The welds — kernel-checked -/

/-- One interleaved stage: prepare, controlled multiply, semi-classical stage. -/
theorem ehStage_w3_k1 :
    Circ.toBaseCom! [] 24 []
        (mk [("base",0),("w",3),("k",1),("cb",0),("n",3),("src",8),("tgt",12)]
          (gc "ehStage" [v "base", v "w", v "k", v "cb", v "n", v "src", v "tgt"]))
      = ehStageTarget 24 0 3 1 (mulCtrl 1 3 8 12) := by rfl

/-- Another, at a different bit and register offset. -/
theorem ehStage_w4_k2_base2 :
    Circ.toBaseCom! [] 32 []
        (mk [("base",2),("w",4),("k",2),("cb",2),("n",4),("src",10),("tgt",16)]
          (gc "ehStage" [v "base", v "w", v "k", v "cb", v "n", v "src", v "tgt"]))
      = ehStageTarget 32 2 4 2 (mulCtrl 4 4 10 16) := by rfl

/-- **The whole recycled register at w = 3**: three interleaved stages, head-first. -/
theorem ehRegister_w3 :
    Circ.toBaseCom! [] 24 []
        (mk [("base",0),("w",3),("m",3),("cb",0),("n",3),("src",8),("tgt",12)]
          (gc "ehRegister" [v "base", v "w", v "m", v "cb", v "n", v "src", v "tgt"]))
      = Com.useq (ehStageTarget 24 0 3 2 (mulCtrl 2 3 8 12))
          (Com.useq (ehStageTarget 24 0 3 1 (mulCtrl 1 3 8 12))
            (Com.useq (ehStageTarget 24 0 3 0 (mulCtrl 0 3 8 12)) Com.cskip)) := by rfl

/-! ## Axiom check -/
#print axioms ehStage_w3_k1
#print axioms ehStage_w4_k2_base2
#print axioms ehRegister_w3

end FormalRV.Shor.Program.GE2021StageWeld
