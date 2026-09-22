/-
  FormalRV.QEC.Kernel.Routing
  ───────────────────────────
  **THE ROUTER CONTRACT — what the OS promises when it grants a corridor.**

  `request` is a system call: the program asks for a routing corridor and the OS returns one.  How it
  is routed — A*, congestion negotiation, a hand-tuned floorplan — is the OS's business, and the
  kernel checks the WITNESS rather than the algorithm (`ResourceKernel` §5).  So the compiler should
  not have to build a floorplan; it should be able to ASSUME the router did its job.

  This module states that assumption as a contract, `RouterOK`, and discharges the two obligations
  that make assuming it honest rather than free:

  1. **THE CONTRACT IS SATISFIABLE.**  An assumed contract with no instance makes every theorem that
     depends on it vacuously true — this repository's recorded failure mode, and the reason
     `SurgeryReady` alone was not enough.  §3 exhibits a concrete layout and placement satisfying it.
  2. **THE CORRIDOR IS STILL CHARGED.**  Assuming the OS *routes* does not make routing *free*.
     GE2021 spends 8 of its 63 rows on routing.  §4 pins that the witness corridor's cells are scored
     by the existing `Resource.stmtTiles`, and that its width scales with the register it serves.

  ## ⚠ WHY `flatLayout` IS NOT ADEQUATE — AND WHY THAT IS A REFUSAL, NOT A HANG

  Lattice surgery needs the corridor to physically ABUT the patches it merges; `canMerge`'s `reaches`
  conjunct enforces exactly that via `touches`/`adjacent`.  `flatLayout`'s corridor is the single cell
  `(0,1)`, adjacent only to `(0,0)`, `(0,2)` and `(1,1)`.  A register patch anywhere else is
  unreachable, `canMerge` returns `false`, and `step` returns `none`.

  That is a REFUSAL, and it is worse than a crash: `surgeryBlock_runs` carries `SurgeryReady` as a
  HYPOTHESIS, so an unreachable corridor does not make it fail — it makes it VACUOUS.
  `flat_corridor_cannot_reach` (§5) states that as a theorem so it cannot be forgotten.

  ## ⚠ THE LIMITATION THIS MODULE ONCE HAD, NOW FIXED

  An earlier revision proved `corridor_width_is_not_parametric`: `RegionE` was a concrete `List
  CellE`, so a corridor's size was fixed by the syntax and no register of symbolic width could be
  routed.  `RegionE.rect` removes that, `parametricBus` (§5) is a corridor of width `W`, and the old
  theorem is now false and deleted.  §3's numeral witness is kept as the concrete inhabitant.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §6.
-/
import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Resource
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Routing

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Compile

/-! ## §1. The contract. -/

/-- Where the OS has placed the live logical patches: index `i` names footprint `P[i]`.  This is
`Kern.live`, named separately so the contract can be stated without a whole machine state. -/
abbrev Placement := List Region

/-- **★★ WHAT THE ROUTER PROMISES.**  Asked to join the patches named by `ws`, the corridor it
returns collides with no live patch and ABUTS every one of them.

This is the system-call contract: the compiler assumes it, the OS provides it, and §3 proves at least
one OS can. -/
structure RouterOK (L : Layout) (P : Placement) (env : String → Nat) (ws : List IdxExpr) : Prop where
  /-- The corridor collides with nothing already placed. -/
  clear   : disjointAll (evalRegion env (L.corridor ws)) P = true
  /-- The corridor reaches every patch it was asked to join. -/
  reaches : (ws.map (fun e => e.eval env)).all (fun i => match P[i]? with
              | none => false
              | some r => touches (evalRegion env (L.corridor ws)) r) = true

/-! ## §2. ★★ THE CONTRACT DISCHARGES THE COMPILER'S OBLIGATION.

`surgeryBlock_runs` needs `SurgeryReady`.  Three of its six clauses are facts about the machine being
idle and the corridor fitting; the two that a floorplan was going to be needed for are exactly the
two the router now promises. -/

/-- **★★ A CONFORMANT ROUTER MAKES THE SURGERY BLOCK RUN.**  Given the OS's promise, an idle machine
whose board is the placement, and a corridor that fits, every clause of `SurgeryReady` is met — so
`Compile.surgeryBlock_runs` applies with no floorplan anywhere in sight. -/
theorem surgeryReady_of_routerOK (M : Device) (L : Layout) (P : Placement) (env : String → Nat)
    (ws : List IdxExpr) (cyc : Nat) (h : RouterOK L P env ws)
    (harity : 2 ≤ ws.length)
    (hfits : used ⟨P, none, false, cyc⟩ + (evalRegion env (L.corridor ws)).length ≤ M.maxCells) :
    SurgeryReady M ⟨P, none, false, cyc⟩ (evalRegion env (L.corridor ws))
      (ws.map (fun e => e.eval env)) where
  free_grant := rfl
  idle       := rfl
  fits       := hfits
  clear      := h.clear
  arity      := by simpa using harity
  reaches    := h.reaches

/-! ## §3. ★★ THE CONTRACT IS SATISFIABLE — the inhabitation witness.

Four single-cell patches in row 1; the corridor is the four cells of row 0 directly above them.  Each
`(0,i)` abuts `(1,i)`, so every patch is reachable, and the two rows are disjoint. -/

/-- Four logical patches, side by side in row 1. -/
def busPlacement : Placement := [[(1, 0)], [(1, 1)], [(1, 2)], [(1, 3)]]

/-- A router that returns the whole of row 0 as the corridor — a shared bus above the register. -/
def busLayout : Layout :=
  { name := "bus"
    corridor := fun _ => (.cells [(.lit 0, .lit 0), (.lit 0, .lit 1), (.lit 0, .lit 2), (.lit 0, .lit 3)]) }

/-- **★★ THE WITNESS.**  `busLayout` satisfies the router contract on `busPlacement`, for the merge
joining the outermost two patches — the hardest case, since they are furthest apart.  So `RouterOK`
is inhabited and everything assuming it is non-vacuous. -/
theorem bus_routerOK (env : String → Nat) :
    RouterOK busLayout busPlacement env [.lit 0, .lit 3] where
  clear   := rfl
  reaches := rfl

/-- **★ AND IT WORKS FOR AN INTERIOR PAIR TOO**, so the witness is not a single lucky index. -/
theorem bus_routerOK_interior (env : String → Nat) :
    RouterOK busLayout busPlacement env [.lit 1, .lit 2] where
  clear   := rfl
  reaches := rfl

/-! ## §4. ★ ROUTING IS STILL CHARGED.

The OS assumption buys correctness, not resource.  The corridor is a `request`, and `request` is
already scored by cells in `Resource.stmtTiles` — so the bus costs four tiles, one per patch it
serves, and nothing about assuming the router made that go away. -/

/-- **★★ THE BUS COSTS ONE TILE PER PATCH IT SERVES.**  Four patches, four corridor cells, charged by
the existing tile column with no new machinery. -/
theorem bus_routing_is_charged (env : String → Nat) (ws : List IdxExpr) :
    Resource.stmtTiles env (.request (busLayout.corridor ws)) = 4 := rfl

/-- ...and that is exactly the width of the register it serves, so routing scales with the board
rather than being a constant that quietly stops growing. -/
theorem bus_width_matches_register (env : String → Nat) (ws : List IdxExpr) :
    Resource.stmtTiles env (.request (busLayout.corridor ws)) = busPlacement.length := rfl

/-- **★ THE CHARGE IS NOT ZERO** — a negative control against a router contract that could be
satisfied by granting nothing. -/
theorem bus_routing_is_not_free (env : String → Nat) (ws : List IdxExpr) :
    0 < Resource.stmtTiles env (.request (busLayout.corridor ws)) := by
  rw [bus_routing_is_charged]; omega

/-- **★★ A PARAMETRIC BUS.**  Row 0, spanning `W` columns — a corridor whose SIZE is symbolic.
This is what `RegionE.rect` buys, and it is what a register of parametric width needs. -/
def parametricBus : Layout :=
  { name := "bus(W)", corridor := fun _ => .rect (.lit 0) (.lit 0) (.var "W") }

/-! ## §5. ★ WHAT IS STILL BROKEN, STATED AS THEOREMS. -/

/-- **★★ THE BLOCKER, AS A THEOREM.**  `flatLayout`'s single-cell corridor `(0,1)` does NOT reach a
register patch at `(1,3)`.  So a register prologue compiled against it would make `canMerge` refuse,
and — because `SurgeryReady` is a hypothesis — would render `surgeryBlock_runs` vacuous rather than
false.  This is why the corridor had to become a contract. -/
theorem flat_corridor_cannot_reach : touches [(0, 1)] [(1, 3)] = false := rfl

/-- ...while the bus corridor does reach it.  Stated alongside, so the difference is attributable to
the corridor rather than to the patch. -/
theorem bus_corridor_does_reach :
    touches [(0, 0), (0, 1), (0, 2), (0, 3)] [(1, 3)] = true := rfl

/-- **★★ A CORRIDOR'S WIDTH CAN NOW DEPEND ON A PARAMETER.**

⚠ This REPLACES `corridor_width_is_not_parametric`, which said the opposite and was true only because
`RegionE` was a concrete `List CellE`.  That theorem was a statement of the limitation, not a
property worth keeping: it is exactly why a register of symbolic width could not be given a corridor,
and therefore why the §3 witness had to be at a numeral.  `RegionE.rect` removes it, so the old
theorem is now FALSE and is deleted rather than weakened.

A bus serving a register of width `W` occupies `W` tiles, at every `W`, from the syntax. -/
theorem corridor_width_reads_the_parameter (env : String → Nat) (w : Nat) (hw : env "W" = w) :
    (evalRegion env (parametricBus.corridor [])).length = w := by
  simp [parametricBus, evalRegion, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, hw]

/-- ...and it is charged as such by the existing tile column. -/
theorem parametric_bus_is_charged (env : String → Nat) (w : Nat) (hw : env "W" = w)
    (ws : List IdxExpr) :
    Resource.stmtTiles env (.request (parametricBus.corridor ws)) = w := by
  simp [parametricBus, Resource.stmtTiles, RegionE.sizeE, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, hw]

/-! ## §6. THE GATE. -/

#verify_clean surgeryReady_of_routerOK
#verify_clean bus_routerOK
#verify_clean bus_routerOK_interior
#verify_clean bus_routing_is_charged
#verify_clean bus_width_matches_register
#verify_clean bus_routing_is_not_free
#verify_clean flat_corridor_cannot_reach
#verify_clean bus_corridor_does_reach
#verify_clean corridor_width_reads_the_parameter
#verify_clean parametric_bus_is_charged

end FormalRV.QEC.Kernel.Routing
