import FormalRV.Examples.Lookup.GadgetSpec.CoherentRelease

/-!
# Lookup spec: the sanity checks, the verifier gate and the open items

This part holds the small-scale `#guard` checks on the untrusted evaluator: the elaborate's
blindness to a stale `"cb"` binding (`lookupElabCb`), the record slots (`lookupSlots`) and the qubit
footprint (`lookupFootprint`), the non-vacuity of the depth line's walk, and the cost closed form at
eight points; they are instantiations and never the claim. The verifier gate then checks every
theorem the spec states as proved, and the closing note lists what is open and what a reviewer must
not assume.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open Matrix

/-! ### §10b. `#guard` — small scale, untrusted evaluator, never the claim -/

-- The record base is not a parameter: `FormalRV/Examples/Lookup/LookupLegacy.prog` passes the
-- literal `ctrl+1` (the program's own declared qubit width, since slot `c[j]` is wire
-- `qubits + j`), and `lookupEnv` has no `"cb"`.  So an environment's `"cb"` entry is unread and
-- the elaborate is `cb`-blind.  The hazard is silence: `GExpr.eval`'s var arm returns `0` for an
-- unbound name, so a stale `("cb", v)` binding and a missing one are indistinguishable to the
-- evaluator, and nothing fails loudly except
-- `lookupProg_is_lookupProgOLD_with_the_coherent_release`'s `rfl`.  The first guard below is the
-- compiled statement of that blindness; the second is its attributability control.
--
-- Also checked here:
--   * The space column.  `Circ.measSlots` (deliberately not deduplicated, so a double write would
--     be visible) is exactly `[ctrl+1, ctrl+2, …, ctrl + 2^d − 1]` — `2^d − 1` slots, each written
--     once.  That is the write-once discipline the lowering's arm depends on, and the reason
--     `unaryQROMSegCoh`'s second sub-call takes record base `cb + 2^(d−1) − 1`.
--   * The band is disjoint from the qubits.  `Circ.qubitFootprint ∩ measSlots = []`, and the
--     footprint's maximum is `ctrl` — which is what makes `ctrl + 1` the right base and
--     `LookupW.hdim`'s `ctrl + 2^d ≤ dim` the right width.
--   * The cost column is record-blind.  `Circ.costN?` does not move with `ctrl`'s record band; the
--     eight `Circ.cost?` guards further down are the closed-form check.
private def lookupEnvCb (d W addrBase ancBase posBase posStride ctrl cb : Nat) : VarEnv :=
  [("d", d), ("W", W), ("addrBase", addrBase), ("ancBase", ancBase), ("posBase", posBase),
   ("posStride", posStride), ("ctrl", ctrl), ("cb", cb)]
private def lookupElabCb (tbl : List Nat) (d W ab nb pb ps c cb : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10) (lookupEnvCb d W ab nb pb ps c cb) lookupProg
private def lookupSlots (tbl : List Nat) (d W ab nb pb ps c : Nat) : List Nat :=
  Circ.measSlots (lookupElab tbl d W ab nb pb ps c) (lookupEnv d W ab nb pb ps c) (lookupAenv tbl)
private def lookupFootprint (tbl : List Nat) (d W ab nb pb ps c : Nat) : List Nat :=
  Circ.qubitFootprint (lookupEnv d W ab nb pb ps c) (lookupAenv tbl)
    (lookupElab tbl d W ab nb pb ps c)
-- The elaborate is blind to a stale `"cb"` binding.
#guard lookupElabCb demoTbl 1 1 0 1 2 1 3 7 == lookupElabCb demoTbl 1 1 0 1 2 1 3 0
#guard lookupElabCb [0,1,2,3] 2 2 0 2 4 1 6 37 == lookupElabCb [0,1,2,3] 2 2 0 2 4 1 6 0
-- Attributable, and that is the half an equality guard usually omits: varying `ctrl` instead
-- Does move the term, so the blindness above is a fact about `"cb"` and not about an evaluator
-- that ignores its environment.
#guard lookupElabCb demoTbl 1 1 0 1 2 1 3 0 != lookupElabCb demoTbl 1 1 0 1 2 1 4 0
-- The space column, at the new base: exactly `2^d − 1` slots, contiguous from `ctrl + 1`,
-- no repeats, and moving with `ctrl` (two `ctrl`s per depth, so the base is pinned from both
-- sides rather than fitted at one point).
#guard lookupSlots demoTbl 1 1 0 1 2 1 3 == [4]
#guard lookupSlots demoTbl 1 1 0 1 2 1 9 == [10]
#guard lookupSlots [0,1,2,3] 2 2 0 2 4 1 6 == [7, 8, 9]
#guard lookupSlots [0,1,2,3] 2 2 0 2 4 1 11 == [12, 13, 14]
#guard lookupSlots [1,2,3,0,1,2,3,0] 3 2 0 3 6 1 9 == [10, 11, 12, 13, 14, 15, 16]
#guard lookupSlots [1,2,3,0,1,2,3,0] 3 2 0 3 6 1 11 == [12, 13, 14, 15, 16, 17, 18]
-- …and the count is `2^d − 1` with no repeat, checked as such rather than read off the lists.
#guard [(1,1,0,1,2,1,3), (2,2,0,2,4,1,6), (3,2,0,3,6,1,9)].all (fun p =>
  let s := lookupSlots [1,2,3,0,1,2,3,0] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
             p.2.2.2.2.2.2
  s.length == 2 ^ p.1 - 1 && s.eraseDups.length == s.length)
-- The record band misses every qubit band, and the footprint tops out at `ctrl`.
#guard [(1,1,0,1,2,1,3), (1,2,0,1,2,1,4), (2,2,0,2,4,1,6), (2,2,0,2,4,1,11), (3,2,0,3,6,1,9),
        (3,3,2,5,8,1,11)].all (fun p =>
  let e := lookupElab [1,2,3,0,1,2,3,0] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
             p.2.2.2.2.2.2
  let v := lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  let s := Circ.measSlots e v (lookupAenv [1,2,3,0,1,2,3,0])
  let q := Circ.qubitFootprint v (lookupAenv [1,2,3,0,1,2,3,0]) e
  q.all (fun w => !(s.contains w)) && q.all (fun w => w ≤ p.2.2.2.2.2.2))
-- Not free: the footprint is non-empty and does reach `ctrl`, so the bound above is tight and
-- not satisfied by refusal.
#guard (lookupFootprint [1,2,3,0,1,2,3,0] 2 2 0 2 4 1 6).contains 6

-- The footprint's maximum is `ctrl`, pinned from both sides.  Measured (`Circ.qubitFootprint`,
-- the record-blind walk): `d=2 W=2 ab=0 nb=2 pb=4 ps=1 ctrl=6 ⟶ [0,1,2,3,4,5,6]`;
-- `d=3 W=3 ab=2 nb=5 pb=8 ps=1 ctrl=11 ⟶ [2,3,4,5,6,7,8,9,11]`;
-- `d=1 W=2 ab=0 nb=1 pb=2 ps=1 ctrl=4 ⟶ [0,1,2,3,4]`.  ⇒ qubit width `ctrl + 1`, which is what the
-- program declares and therefore what its record base is.

-- `lookupRdepth`'s new non-vacuity conjunct, pinned from both sides (§11 item 7, closed).
-- The layering walk succeeds on the real elaborate at six points including `d = 0`, which is the
-- point at which the old two-conjunct form was content-free (a refused walk and a real one both
-- report `(toffoliDepth, maxLayerWidth) = (0,0)` there).
#guard [(1,1,0,1,2,1,4), (1,2,0,1,2,1,5), (2,1,0,2,4,1,6), (2,2,0,2,4,1,7), (3,2,0,3,6,1,9),
        (0,2,0,0,0,1,3)].all (fun p =>
  (opSupports (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (lookupAenv [1,2,3,0,3,1,2,2]) 0 [] []
      (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2)).isSome)
-- And it is not free: the unelaborated program fails it, so the conjunct discriminates.
#guard !((opSupports (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2]) 0 [] []
  lookupProg).isSome)
-- …and where the walk succeeds the other two conjuncts hold, at `d = 0,1,2,3`.
#guard [(1,1,0,1,2,1,4), (2,1,0,2,4,1,6), (3,2,0,3,6,1,9), (0,2,0,0,0,1,3)].all (fun p =>
  toffoliDepth (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (lookupAenv [1,2,3,0,3,1,2,2])
      (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2) == 2 ^ p.1 - 1
    && maxLayerWidth (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
        (lookupAenv [1,2,3,0,3,1,2,2])
        (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2) ≤ 1)

-- The closed form, pinned on the real elaborate at eight points:
--   `(d,W) ∈ {(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,2),(0,2)}`.
-- This is not the full `d = 0,1,2,3` × `W = 1,2,3` grid — `(0,1)`, `(0,3)`, `(2,·)` at other
-- layouts, `(3,1)` and `(3,3)` are not covered.  The table `[1,2,3,0,3,1,2,2]` has rows with 0, 1
-- and 2 set bits in the window, so `tablePop` is exercised in every arm.
#guard Circ.cost? (lookupEnv 1 1 0 1 2 1 4) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 1 0 1 2 1 4) = some (lookupCost 1 1 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) = some (lookupCost 1 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 1 3 0 1 2 1 6) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 3 0 1 2 1 6) = some (lookupCost 1 3 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 1 0 2 4 1 6) = some (lookupCost 2 1 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = some (lookupCost 2 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 3 0 2 4 2 11) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 3 0 2 4 2 11) = some (lookupCost 2 3 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = some (lookupCost 3 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 0 2 0 0 0 1 3) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 0 2 0 0 0 1 3) = some (lookupCost 0 2 [1,2,3,0,3,1,2,2])

-- And the symbolic rail agrees with the closed form — `lookupRcount`'s own statement, at four
-- points.  This is the field the record actually carries (`R_holds`), and unlike Grover's and
-- Shor's it is satisfiable.
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 2 1 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 3 7 30 40 4 99) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 2 3 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 3)
         (lookupRfuel 3) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 3 5 0 3 6 1 12) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 3 5 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [7,0,0,5]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 3 0 2 4 1 8) (lookupAenv [7,0,0,5]))
       = some (lookupCost 2 3 [7,0,0,5])

-- The depth claim, at three widths: depth = Toffoli count, and no layer holds two gates.
#guard toffoliDepth (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) = 2 ^ 1 - 1
#guard maxLayerWidth (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) ≤ 1
#guard toffoliDepth (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = 2 ^ 2 - 1
#guard maxLayerWidth (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) ≤ 1
#guard toffoliDepth (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = 2 ^ 3 - 1
#guard maxLayerWidth (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) ≤ 1


-- The `isGround` half of the fuel law — evaluator-checked at `d = 0, 1, 2, 3`.
--
-- The minimum ground fuels of the program are
--
--        d = 0 → 6      d = 1 → 16      d = 2 → 22      d = 3 → 28
--
-- against `lookupFuel d = 6d + 10 = 10, 16, 22, 28`.  So the law is loose at `d = 0` (where there
-- is no recursion at all) and exact at every `d ≥ 1`, which is why
-- `Examples/Lookup/Structure.lean`'s induction closes only in its extra-fuel-quantified form.  The
-- positive half (`isGround` at `6d + 10`) is the theorem `LookupStructure.lookupElab_isGround`, ∀
-- `d`, ∀ `W`, ∀ layout, ∀ table; the `= false` guards below are the negative half, by evaluation,
-- not proof.
#guard FormalRV.QParam.isGround (lookupElab demoTbl 0 2 0 0 0 1 2) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 6
         (lookupEnv 0 2 0 0 0 1 2) lookupProg) = true      -- the measured minimum at d = 0
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 5
         (lookupEnv 0 2 0 0 0 1 2) lookupProg) = false     -- …and one below it

#guard FormalRV.QParam.isGround (lookupElab demoTbl 1 1 0 1 2 1 3) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 16
         (lookupEnv 1 1 0 1 2 1 3) lookupProg) = true      -- the measured minimum at d = 1
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 15
         (lookupEnv 1 1 0 1 2 1 3) lookupProg) = false     -- …and one below it
#guard FormalRV.QParam.isGround (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 22
         (lookupEnv 2 2 0 2 4 1 7) lookupProg) = true      -- the measured minimum at d = 2
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 21
         (lookupEnv 2 2 0 2 4 1 7) lookupProg) = false
#guard FormalRV.QParam.isGround (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 28
         (lookupEnv 3 2 0 3 6 1 9) lookupProg) = true      -- the measured minimum at d = 3
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 27
         (lookupEnv 3 2 0 3 6 1 9) lookupProg) = false

-- The `d = 2` release sites: three measurements, one per internal node, and the top one measures
-- `ancBase + 1`, written by a `CCX` controlled by `(ctrl, addrBase + 1)`.  The defect is not a
-- `d = 1` artifact.
#guard measuredWires (lookupElab [1,2,3,0] 2 2 0 2 4 1 6) = [2, 2, 3]
#guard ccxControlsOn 3 (lookupElab [1,2,3,0] 2 2 0 2 4 1 6) = [(6, 1)]

-- The table census, pinned.  `tablePop` is the only place `R` depends on the data, so a wrong
-- reading of it would silently shift every Clifford count.
#guard wordPop 2 3 = 2
#guard wordPop 2 5 = 1
#guard wordPop 1 2 = 0
#guard tablePop 2 2 [1,2,3,0] = 4
#guard tablePop 2 0 [1,2,3,0] = 0
#guard tablePop 1 1 [1,1] = 2

-- The ideal load is the right function, at the demo point: address 1, row `T[1] = 1`, so the
-- target wire 2 flips and the control wire 3 is left high.
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 2 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 0 (demoIn 0)) 2 = false
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 3 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 0 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 1 = false

/-! ### §10c. Verifier gate — every theorem this file states as proved -/

#verify_clean FormalRV.Examples.Lookup.Spec.lookupProg_is_lookupProgOLD_with_the_coherent_release
#verify_clean FormalRV.Examples.Lookup.Spec.demoComOLD_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoPreComOLD_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoComOLD_splits
#verify_clean FormalRV.Examples.Lookup.Spec.pureOf_bit_eq
#verify_clean FormalRV.Examples.Lookup.Spec.demoPreOLD_channel
#verify_clean FormalRV.Examples.Lookup.Spec.constPreOLD_channel
#verify_clean FormalRV.Examples.Lookup.Spec.oldRelease_reads_the_address
#verify_clean FormalRV.Examples.Lookup.Spec.oldChannel_is_the_mixture
#verify_clean FormalRV.Examples.Lookup.Spec.lookupOLD_S_false_at_demo
#verify_clean FormalRV.Examples.Lookup.Spec.lookupOLD_S_false_at_a_constant_table
-- The negative control for the corrected `S` field — the corrected line is not satisfiable for
-- free: the superseded Z-basis release fails it at an inhabited `W` point (`d = 1`).
#verify_clean FormalRV.Examples.Lookup.Spec.demoRec_zero_is_demoLoad
#verify_clean FormalRV.Examples.Lookup.Spec.demoRec_indices
#verify_clean FormalRV.Examples.Lookup.Spec.lookupS_recorded_fails_at_the_old_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.oldConstChannel_is_the_mixture
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demo_release_is_measStep
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_records_into_a_private_slot
#verify_clean FormalRV.Examples.Lookup.Spec.LookupW_constrains_the_record_band
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_splits
#verify_clean FormalRV.Examples.Lookup.Spec.demoPrefix_transports_the_superposition
#verify_clean FormalRV.Examples.Lookup.Spec.demoLab5_is_the_AND
#verify_clean FormalRV.Examples.Lookup.Spec.demoLab5_released_is_the_load
-- §10a-ter-bis states what this file does not claim about `S` at the demo point;
-- `lookup_S_stands_open` is what it does claim.
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_S_stands_open
#verify_clean FormalRV.Examples.Lookup.Spec.pureVec_is_pureOf
#verify_clean FormalRV.Examples.Lookup.Spec.lookupProg_is_not_comReady
#verify_clean FormalRV.Examples.Lookup.Spec.lookupW_is_inhabited
#verify_clean FormalRV.Examples.Lookup.Spec.lookupW_refusals_are_attributable
#verify_clean FormalRV.Examples.Lookup.Spec.lookupCost_sees_the_table
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_refuted
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_iff_moves
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_release_measures_the_address
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_loopsLive_is_vacuous
#verify_clean FormalRV.Examples.Lookup.Spec.d_zero_is_a_real_degeneracy
#verify_clean FormalRV.Examples.Lookup.Spec.W_zero_is_table_blind
#verify_clean FormalRV.Examples.Lookup.Spec.short_table_is_indistinguishable
#verify_clean FormalRV.Examples.Lookup.Spec.overwide_word_is_indistinguishable
#verify_clean FormalRV.Examples.Lookup.Spec.stride_zero_collides
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_fuel_threshold
#verify_clean FormalRV.Examples.Lookup.Spec.rknown_must_carry_d
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_prog
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_aenv
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_S_on_the_circuit

end FormalRV.Examples.Lookup.Spec

/-! ## §11. What is open, and what a reviewer must not assume

Proved elsewhere: `lowers`, `loopsLive`, `N_moves_holds` (so `lookup_N_holds : lookup_N`) and
`A_holds` given `S_holds` (`Examples/Lookup/Structure.lean`); `R_holds` and its ∀-`d` reading
`lookup_R_count_at_every_d_holds` (`Examples/Lookup/Resource.lean`).  `N_refuted` is
`lookup_N_refuted` (§8).

1. `S` is open.  The record's `S` field is `lookupS_recorded`, unproved at every point.  `lookupS`
   is refuted at the demo point (`LookupStructure.lookupS_fails_at_the_shipped_lowering`), for the
   structural reason that a recording release cannot meet a rank-one postcondition, which no
   layout clause can repair.  `LookupObligations.S_holds` needs ∀ `dim`, ∀ layout, ∀ `W` and (via
   the family) ∀ `d`; `Circ.instantiate` cannot unroll `unaryQROMSegCoh` at symbolic `d`, and
   unrolls the leaf `forRange "j" 0 W` only at concrete `W`.  At `d ≥ 2` the release cells are
   interleaved with the reversible blocks, so §10a-ter's `prefix ; release` split does not exist.
   The missing object is named at the end of §10a-ter-bis.  It must not be closed by weakening to
   `lookup_S_classical`, the substitution `SPEC_NORM.md` rule 8 forbids.  `segCall_OKb`'s
   induction on the recursion is syntactic (`isGround && comReady && ctrlFree` at every `d`); it
   carries `lowers`, `loopsLive` and (via `S`) `A`, not `S`.
2. `A` at the demo point is open: the ancilla comes back clean, and `A_holds` is proved only given
   `S_holds`.
3. `GadgetSpec.loopsLive` is vacuous at both levels (residual (b)) — the third instance of
   `SPECS.md` (D3).  The elaborate-level vacuity is universal, because `Circ.instantiate` unrolls
   every loop, so the record's `loopsLive` can never fail for any lane.  Moving the field onto
   `prog` and flipping `loopsRun`'s `.call` arm to `false` would make it bite; both are outside
   this file.
4. `lookupRdepth` is on `elabAt`, not on `pevalAt`, contrary to `SPEC_NORM.md` and `Norm.lean`.
   Structural: `Layering.opSupports` has no symbolic form.  Repointing it at `Circ.pevalAt` is not
   verified, and `R_depth_holds` is open.
5. `N` has no negative control on the `S` line.  All five `lookupNfalse` disjuncts test `comReady`,
   three `W` clauses and the cost's table-sensitivity; nothing in `N` fires if `lookupS_recorded` is
   swapped for `lookup_S_classical`.  A checkable disjunct would need a channel-level separation of
   the coherent and per-address readings, which is a proof, not a statement.
6. `lookupNmoves` is a closed proposition naming `demoTbl`, `dim = 5` and one layout, so
   discharging it settles the field at every `(d, tbl)` because of how the field is stated, not
   because anything general about the program is proved.
7. `lookupSpec_prog`, `lookupSpec_aenv` and `lookupSpec_S_on_the_circuit` are conditionals on the
   uninhabited `LookupObligations` and are not evidence.  The other declarations are controls on
   the statements (fuel, cost census, traps, degeneracies, refusals).
8. `GExpr.eval`'s var arm returns `0` for an unbound name, so a stale binding and a missing one are
   indistinguishable to the evaluator; if `LookupLegacy.prog` and this file disagree about the
   record base, the only loud failure is `lookupProg_is_lookupProgOLD_with_the_coherent_release`'s
   `rfl`.
-/
