/-
  scripts/BisectMeasCounters.lean — WHY DOES THE DECLARED `meas` EXCEED THE GROUND `meas`?

      LEAN_NUM_THREADS=4 lake env lean --run scripts/BisectMeasCounters.lean

  After the π/4 repair, `10_DJ` declares `meas = 63` at n = 3 and the ground lowering counts 57.
  ⚠ BEFORE the repair both read 3 — they agreed because a Clifford contributed NOTHING to either
  side (`frameC` scored as `frame` parametrically and produced no event at all at ground), so any
  pre-existing disagreement between the two walks was invisible in the `meas` column.

  ⇒ THE QUESTION THIS ANSWERS: is the gap a NEW defect in the π/4 gadget, or a PRE-EXISTING
  disagreement between `countsWith` (parametric) and `eventsIn` (ground) that the repair merely
  made visible?  Bisected on minimal programs, smallest first.

  ## ✅ ANSWER — NEITHER COUNTER IS WRONG.  `specPPMCostOK` COMPARES THEM WITH THE WRONG RELATION.

  Every shape below agrees — leaf, loop, `when`, call, call-through-call, both memo orders, and
  both signs of π/8 — EXCEPT the compile-time `if`, where they differ **by design**:

      countsWith : `.ite _ x y => x.add y`   -- "a branch is the SUM, NOT the max: a resource CEILING"
      eventsIn   : `.ite p x y => if p then x else y`   -- one branch, the one that runs

  So the emitter's `resource` line is an UPPER BOUND whenever the unit contains an `if`, and
  `specPPMCostOK` tests `declared == actual`.  ⚠ **The right relation for a ceiling is `actual ≤
  declared`.**  `10_DJ` has exactly one `if`, its branch holds three π/4 rotations, and 3 × 2 = 6
  is exactly the observed gap (63 vs 57).

  ⚠⚠ THIS IS NOT CAUSED BY THE π/4 REPAIR, BUT IT WAS HIDDEN BY THE DEFECT THE REPAIR FIXED.
  While a Clifford lowered to nothing it contributed 0 to BOTH counters, so the `meas` column
  agreed no matter how the `if` was scored — `10_DJ` declared `meas: n` and the ground lowering
  counted `n`.  Now that a Clifford costs two measurements the disagreement is visible in every
  program that branches at compile time.  ★ A gate can only be as sharp as the numbers it compares.
-/
import FormalRV.QParamSpecPPM.Spec

open FormalRV.Descent.CoherentPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM

partial def tally (acc : Nat) : List Event → Nat
  | []      => acc
  | e :: es =>
      match e with
      | .measP _ _ | .meas _ _ => tally (acc + 1) es
      | .cond _ b              => tally acc (b ++ es)
      | _                      => tally acc es

def env : VarEnv := [("n", 3)]

/-- Parametric `meas` (what the emitter writes) vs ground `meas` (what the lowering counts). -/
def cmpMeas (nm : String) (genv : PPMGadgetEnv) (p : QParamPPMAST) : IO Unit := do
  let par := ((p.countsWith (buildMemo genv)).fold.meas).eval env []
  let gnd := tally 0 (QParamPPMAST.eventsIn genv env [] 0 p)
  let mark := if par == gnd then "OK   " else "⚠ GAP"
  IO.println s!"  {mark} {nm}: parametric {par}   ground {gnd}"

def zq (q : String) : List PFactorS := [⟨.var q, .z, .q⟩]
def q0 : List PFactorS := [⟨.lit 0, .z, .q⟩]

def main : IO Unit := do
  IO.println "── LEAF ─────────────────────────────────────────────────────────────────────"
  cmpMeas "one π/4 rotation (bare)" [] (QParamPPMAST.rot ⟨false, .lit 2, q0⟩).injectT
  cmpMeas "one π/8 rotation (bare)" [] (QParamPPMAST.rot ⟨false, .lit 3, q0⟩).injectT
  cmpMeas "one NEGATIVE π/8"        [] (QParamPPMAST.rot ⟨true,  .lit 3, q0⟩).injectT
  IO.println "── UNDER A LOOP ─────────────────────────────────────────────────────────────"
  cmpMeas "for i<n: π/4" []
    (QParamPPMAST.forRange "i" (.lit 0) (.var "n") (QParamPPMAST.rot ⟨false, .lit 2, zq "i"⟩)).injectT
  cmpMeas "for i<n: π/8" []
    (QParamPPMAST.forRange "i" (.lit 0) (.var "n") (QParamPPMAST.rot ⟨false, .lit 3, zq "i"⟩)).injectT
  IO.println "── UNDER A `when` (the T-injection's nested S-correction lives here) ────────"
  cmpMeas "when m[0]: π/4" []
    (QParamPPMAST.cond ⟨.lit 0, .m⟩ (QParamPPMAST.rot ⟨false, .lit 2, q0⟩)).injectT
  IO.println "── THROUGH A GADGET CALL ────────────────────────────────────────────────────"
  let g : PPMGadget := ⟨"g", ["x"], (QParamPPMAST.rot ⟨false, .lit 2, zq "x"⟩).injectT⟩
  cmpMeas "call g(0)" [g] (.call "g" [.lit 0] MapExpr.idM)
  cmpMeas "for i<n: call g(i)" [g]
    (.forRange "i" (.lit 0) (.var "n") (.call "g" [.var "i"] MapExpr.idM))
  IO.println "── A COMPILE-TIME `if` — DOCUMENTED AS A CEILING, SO A GAP HERE IS BY DESIGN ──"
  -- `countsWith`: `.ite _ x y => x.add y`  ("a branch is the SUM, NOT the max: this is a resource
  -- CEILING").  `eventsIn`: evaluates the predicate and takes ONE branch.  So they MUST differ on
  -- any program with a compile-time `if`, and that difference is intended, not a defect.
  cmpMeas "if 0=0 then π/4 else π/4" []
    (QParamPPMAST.ite (.isZero (.lit 0)) (QParamPPMAST.rot ⟨false, .lit 2, q0⟩)
                                    (QParamPPMAST.rot ⟨false, .lit 2, q0⟩)).injectT
  IO.println "── A GADGET CALLING A GADGET (the memo's transitive case) ───────────────────"
  let h : PPMGadget := ⟨"h", ["x"], .call "g" [.var "x"] MapExpr.idM⟩
  cmpMeas "call h(0)  [h calls g]" [g, h] (.call "h" [.lit 0] MapExpr.idM)
  -- ⚠ ORDER MATTERS TO A MEMO.  `buildMemo` counts gadgets in list order, so a gadget that calls a
  --   LATER one is counted before its callee is known.  Both orders are tried; if they differ, the
  --   memo is order-sensitive and that is the defect, not the π/4 gadget.
  cmpMeas "call h(0)  [h BEFORE g]" [h, g] (.call "h" [.lit 0] MapExpr.idM)
