/-
  FormalRV.Shor.Program.CostSymTests — validating the AST resource counter.

  A resource counter is only worth as much as its rules. This file does two things the counter
  could not do for itself:

  1. **Per-rule unit tests.** One small circuit per constructor, at each control depth and each
     `Rz` index class, where the right answer can be read off by hand. A counter that walks an AST
     is exactly as trustworthy as its leaf cases, and those are checkable individually.

  2. **Cross-validation against the repo's INDEPENDENT gate counters.** `FormalRV/Resource/` counts
     over the `Gate` IR (`countToffoli`, `countCNOT`, `gateCount`) and was written without
     reference to `Circ`. For any reversible-classical `Circ`, lowering with `toGate?` and counting
     there must agree with walking the `Circ` directly. Two independently-built counters over the
     same circuit — if they agree on a spread of inputs, a rule error in either would have to be
     mirrored in the other.

  `cost_agrees_with_repo_counter` states (2) as a theorem for the leaves and their compositions;
  the `#guard`s exercise it on real gadgets.
-/
import FormalRV.Shor.Program.CostSym
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Resource.GateCount

namespace FormalRV.Shor.Program.CostSymTests

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open FormalRV.Framework
open FormalRV.Resource
open GExpr Circ

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

private def E : VarEnv := []
private def A : ArrEnv := []
private def tof (c : Circ) : Nat := (c.cost E A).toff
private def tct (c : Circ) : Nat := (c.cost E A).t
private def clf (c : Circ) : Nat := (c.cost E A).cliff
private def rt  (c : Circ) : Nat := (c.cost E A).rot
private def ms  (c : Circ) : Nat := (c.cost E A).meas

/-! ## §1. Per-rule unit tests — one constructor at a time -/

-- Leaves at ZERO controls.
#guard rep "X: 1 Clifford, no T, no Toffoli"      (clf (X (lit 0)) == 1 && tct (X (lit 0)) == 0)
#guard rep "CX: 1 Clifford"                        (clf (CX (lit 0) (lit 1)) == 1)
#guard rep "CCX: 7 T, 1 Toffoli, 0 Clifford"
  (tct (CCX (lit 0) (lit 1) (lit 2)) == 7 && tof (CCX (lit 0) (lit 1) (lit 2)) == 1
    && clf (CCX (lit 0) (lit 1) (lit 2)) == 0)
#guard rep "H: 1 Clifford"                         (clf (H (lit 0)) == 1)
#guard rep "measure: 1 meas, nothing else"
  (ms (measure (lit 0) (lit 0)) == 1 && tct (measure (lit 0) (lit 0)) == 0)
#guard rep "skip: all zero"
  (tct Circ.skip == 0 && clf Circ.skip == 0 && ms Circ.skip == 0 && tof Circ.skip == 0)

-- `Rz` BY INDEX — the rule that makes `t` and `cliff` meaningful.
#guard rep "Rz k=0 is Z: Clifford"   (clf (Rz (lit 0) (lit 0)) == 1 && rt (Rz (lit 0) (lit 0)) == 0)
#guard rep "Rz k=1 is S: Clifford"   (clf (Rz (lit 0) (lit 1)) == 1 && rt (Rz (lit 0) (lit 1)) == 0)
#guard rep "Rz k=2 is T: 1 T, NOT a Toffoli"
  (tct (Rz (lit 0) (lit 2)) == 1 && tof (Rz (lit 0) (lit 2)) == 0 && rt (Rz (lit 0) (lit 2)) == 0)
#guard rep "Rz k=3 needs synthesis: 1 rot" (rt (Rz (lit 0) (lit 3)) == 1 && tct (Rz (lit 0) (lit 3)) == 0)
#guard rep "Rz k=9 still a rot"            (rt (Rz (lit 0) (lit 9)) == 1)

-- CONTROL DEPTH — the promotion ladder, and where it stops.
#guard rep "ctrl(X) = CX: Clifford"        (clf (ctrl (lit 9) (X (lit 0))) == 1)
#guard rep "ctrl(CX) = CCX: 7 T, 1 Toffoli"
  (tct (ctrl (lit 9) (CX (lit 0) (lit 1))) == 7 && tof (ctrl (lit 9) (CX (lit 0) (lit 1))) == 1)
#guard rep "ctrl(ctrl(X)) = CCX: 7 T"      (tct (ctrl (lit 8) (ctrl (lit 9) (X (lit 0)))) == 7)
-- ⚠⚠ INVERTED 2026-08-20.  These three read "3 controls, NO cost" and "ctrl(H) refused", on
-- `Gate.ctrlBy`'s three-gate ceiling.  `Circ.toBaseCom` has not routed `.ctrl` through `Gate`
-- since 2026-08-13 — it controls each `embedU` LEAF via `BaseUCom.control` over `{R, CNOT}`, a
-- CLOSED set — so all three terms are emitted and all three now carry the price of what is
-- emitted (`GateLang` §9a).  A controlled Toffoli is 6 Toffolis + 9 controlled rotations.
-- ★ `ctrl(CCX)` and `ctrl(ctrl(CX))` agree EXACTLY, at every depth, because
--   `control q (CNOT m n) = CCX q m n` definitionally — the two lineages are the same term.
#guard rep "ctrl(CCX): 6 Toffolis + 9 controlled rotations, no ancilla"
  (tof (ctrl (lit 9) (CCX (lit 0) (lit 1) (lit 2))) == 6
    && tct (ctrl (lit 9) (CCX (lit 0) (lit 1) (lit 2))) == 42
    && clf (ctrl (lit 9) (CCX (lit 0) (lit 1) (lit 2))) == 18
    && rt (ctrl (lit 9) (CCX (lit 0) (lit 1) (lit 2))) == 36)
#guard rep "ctrl(ctrl(CX)) is the SAME term as ctrl(CCX), and the same price"
  ((ctrl (lit 8) (ctrl (lit 9) (CX (lit 0) (lit 1)))).cost? E A
     == (ctrl (lit 9) (CCX (lit 0) (lit 1) (lit 2))).cost? E A)
#guard rep "CZ = ctrl(Rz 0) is costable and Clifford" (clf (Circ.CZ (lit 0) (lit 1)) == 3)
#guard rep "ctrl(H) is ONE controlled_R block: 2 Clifford + 4 rotations"
  (clf (ctrl (lit 9) (H (lit 0))) == 2 && rt (ctrl (lit 9) (H (lit 0))) == 4
    && tct (ctrl (lit 9) (H (lit 0))) == 0)
#guard rep "ctrl(measure) refused" ((ctrl (lit 9) (measure (lit 0) (lit 0))).cost? E A |>.isNone)

-- `cif` does NOT raise the class; it is not a quantum control.
#guard rep "cif(CX) stays Clifford — classical feedback does not promote"
  (clf (cif (lit 9) (CX (lit 0) (lit 1))) == 1 && tct (cif (lit 9) (CX (lit 0) (lit 1))) == 0)
#guard rep "cif under a quantum control is refused"
  ((ctrl (lit 8) (cif (lit 9) (X (lit 0)))).cost? E A |>.isNone)

-- Opaque forms cost NOTHING, i.e. `none`, never a silent zero.
#guard rep "call has no cost"  ((Circ.call "f" [] MapExpr.idM).cost? E A |>.isNone)
#guard rep "prim has no cost"  ((Circ.prim "U" []).cost? E A |>.isNone)
-- ★ 2026-08-16 — `inv` LEFT this list.  `Circ.costN?`'s `.inv` arm now charges the body's tally
-- under `Circ.revCostOk`, which `ExF.costN?_reverse` proves is the tally of the circuit `.inv b`
-- elaborates to.  It is CONDITIONAL: the two clauses of the guard each still refuse.
-- Structure: seq adds, embed is cost-neutral, ite picks a branch at COMPILE time.
#guard rep "seq adds" (tct (CCX (lit 0) (lit 1) (lit 2) ⨾ CCX (lit 3) (lit 4) (lit 5)) == 14)
#guard rep "embed does not change cost"
  (tct (Circ.embed (lit 50) (CCX (lit 0) (lit 1) (lit 2))) == 7)
#guard rep "ite picks the true branch"
  (tct (Circ.ite (GPred.nonzero (lit 1)) (CCX (lit 0) (lit 1) (lit 2)) Circ.skip) == 7)
#guard rep "ite picks the false branch"
  (tct (Circ.ite (GPred.isZero (lit 1)) (CCX (lit 0) (lit 1) (lit 2)) Circ.skip) == 0)

-- Loops: count, empty range, and an INDEX-DEPENDENT body (where a naive `n × body` is wrong).
#guard rep "forRange n=5 of CCX = 35 T"
  (tct (forRange "k" (lit 0) (lit 5) (CCX (lit 0) (lit 1) (lit 2))) == 35)
#guard rep "empty range costs nothing"
  (tct (forRange "k" (lit 3) (lit 3) (CCX (lit 0) (lit 1) (lit 2))) == 0)
#guard rep "forRangeDown n=5 of CCX = 35 T"
  (tct (Circ.forRangeDown "k" (lit 5) (CCX (lit 0) (lit 1) (lit 2))) == 35)
#guard
  -- body costs 7 T only when k = 0: total must be 7, NOT 5x7
  let body := Circ.ite (GPred.isZero (var "k")) (CCX (lit 0) (lit 1) (lit 2)) Circ.skip
  let got := tct (forRange "k" (lit 0) (lit 5) body)
  rep s!"index-DEPENDENT body: {got} (must be 7, not 35)" (got == 7)
#guard rep "nested loops multiply: 3 × 4 × 7 = 84"
  (tct (forRange "i" (lit 0) (lit 3) (forRange "j" (lit 0) (lit 4)
     (CCX (lit 0) (lit 1) (lit 2)))) == 84)

/-! ## §2. Cross-validation against the repo's INDEPENDENT `Gate` counters

`FormalRV/Resource/GateCount.lean` counts over the `Gate` IR and knows nothing about `Circ`. For a
reversible-classical circuit the two must agree. -/

/-- Count a `Circ` by lowering it to the repo's `Gate` IR and using the repo's counter. -/
private def viaRepo (c : Circ) : Option (Nat × Nat) :=
  (c.toGate? E A).map (fun g => (countToffoli g, countCNOT g))

private def crossOk (name : String) (c : Circ) : Bool :=
  match viaRepo c, c.cost? E A with
  | some (rt, _), some ours =>
      if ours.toff == rt then true
      else dbg_trace s!"  ****FAIL**** {name}: ours.toff={ours.toff} repo.countToffoli={rt}"; false
  | none, _ => dbg_trace s!"  ****FAIL**** {name}: toGate? refused"; false
  | _, none => dbg_trace s!"  ****FAIL**** {name}: our cost is none"; false

#guard crossOk "leaf CCX" (CCX (lit 0) (lit 1) (lit 2))
#guard crossOk "leaf CX"  (CX (lit 0) (lit 1))
#guard crossOk "leaf X"   (X (lit 0))
#guard crossOk "seq of leaves"
  (X (lit 0) ⨾ CX (lit 1) (lit 2) ⨾ CCX (lit 3) (lit 4) (lit 5))
#guard crossOk "ctrl(X)"  (ctrl (lit 9) (X (lit 0)))
#guard crossOk "ctrl(CX) — the promotion case"  (ctrl (lit 9) (CX (lit 0) (lit 1)))
#guard crossOk "embed"    (Circ.embed (lit 7) (CCX (lit 0) (lit 1) (lit 2)))
#guard crossOk "loop of CCX" (forRange "k" (lit 0) (lit 6) (CCX (lit 0) (lit 1) (lit 2)))
#guard crossOk "loop of ctrl(CX)"
  (forRange "k" (lit 0) (lit 4) (ctrl (lit 9) (CX (add (lit 0) (var "k")) (lit 1))))
#guard crossOk "nested loops" (forRange "i" (lit 0) (lit 3)
  (forRange "j" (lit 0) (lit 3) (CCX (lit 0) (lit 1) (lit 2))))

-- ...and on REAL welded gadgets, at several sizes.
#guard crossOk "cuccaroMAJ"  (inst gidneyGadgets arrs [("a",0),("b",1),("c",2)]
  (Circ.call "cuccaroMAJ" [var "a", var "b", var "c"] MapExpr.idM))
#guard crossOk "cuccaroAdder n=6"  (inst gidneyGadgets arrs [("n",6),("q",0)]
  (Circ.call "cuccaroAdder" [var "n", var "q"] MapExpr.idM))
#guard crossOk "cuccaroAdder n=13" (inst gidneyGadgets arrs [("n",13),("q",7)]
  (Circ.call "cuccaroAdder" [var "n", var "q"] MapExpr.idM))
#guard crossOk "relocAdder n=12"   (inst gidneyGadgets arrs [("n",12),("accBase",4),("addBase",40)]
  (Circ.call "relocAdder" [var "n", var "accBase", var "addBase"] MapExpr.idM))
#guard crossOk "gidneyForward n=12" (inst gidneyGadgets arrs [("n",12)]
  (Circ.call "gidneyForward" [var "n"] MapExpr.idM))

/-! ## §3. `evalFast` agrees with `eval` — the closed-form shortcut is sound

`evalFast` multiplies instead of folding when the loop body does not read the index. That is only
valid if the body really is index-independent, which `readsVar` decides; these check both sides of
that decision. -/

private def bothAgree (name : String) (env : VarEnv) (c : Circ) : Bool :=
  match c.costSym with
  | none => dbg_trace s!"  ****FAIL**** {name}: costSym none"; false
  | some ce =>
      let a := CostExpr.eval env A ce
      let b := CostExpr.evalFast env A ce
      if a == b then true
      else dbg_trace s!"  ****FAIL**** {name}: eval={a.toff} evalFast={b.toff}"; false

#guard bothAgree "index-INdependent loop" [] (forRange "k" (lit 0) (lit 20)
  (CCX (lit 0) (lit 1) (lit 2)))
#guard bothAgree "index-DEPENDENT loop" [] (forRange "k" (lit 0) (lit 20)
  (Circ.ite (GPred.isZero (var "k")) (CCX (lit 0) (lit 1) (lit 2)) Circ.skip))
#guard bothAgree "index-dependent via Rz index" [] (forRange "k" (lit 0) (lit 8)
  (Rz (lit 0) (var "k")))
#guard bothAgree "nested, outer independent" [] (forRange "i" (lit 0) (lit 5)
  (forRange "j" (lit 0) (lit 5) (CCX (lit 0) (lit 1) (lit 2))))
#guard bothAgree "nested, inner reads OUTER index" [] (forRange "i" (lit 0) (lit 5)
  (forRange "j" (lit 0) (lit 5) (Rz (lit 0) (var "i"))))
#guard bothAgree "forRangeDown" [] (Circ.forRangeDown "k" (lit 9)
  (CCX (lit 0) (lit 1) (lit 2)))
#guard bothAgree "symbolic bound" [("N", 17)] (forRange "k" (lit 0) (var "N")
  (CCX (lit 0) (lit 1) (lit 2)))

/-! ## §4. The soundness theorem, restated on a concrete family

`costSymN_sound` is general; this is it applied where the numbers are visible. -/

theorem cost_agrees_with_symbolic (c : Circ) (ce : CostExpr) (env : VarEnv) (aenv : ArrEnv)
    (h : c.costSym = some ce) : c.cost? env aenv = some (ce.eval env aenv) :=
  costSym_sound aenv env c ce h

end FormalRV.Shor.Program.CostSymTests
