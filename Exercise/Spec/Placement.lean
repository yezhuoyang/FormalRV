/-
  Exercise.Spec.Placement — **THE `@map` ON A GADGET CALL IS PART OF THE SEMANTICS.**
  ══════════════════════════════════════════════════════════════════════════════════════════
  ★ LANDED 2026-08-15.  `lake build Exercise.Spec.Placement`, EXIT=0.

  ## ⚠⚠⚠ THE FINDING THIS FILE EXISTS FOR

  `Circ.call` carries a MANDATORY placement `place : MapExpr` — how the called gadget's local wires
  map into the caller's circuit.  Without it a call has no meaning: `Circ.applyNat`'s own `.call`
  arm is `fun f => f` with the comment *"a call has no meaning until inlined"*.

  **AND THE FIVE EXERCISE PROGRAMS NEVER USE IT.**  Census over `Exercise/Programs.lean` and
  `Exercise/Oracles.lean`: `MapExpr.idM` twice, non-identity ZERO.  Across the whole spec column,
  178 `idM` and no non-identity placement anywhere.  ⇒ **a mandatory field exercised only at its
  identity is a field whose defects cannot surface**, and the suite that is supposed to justify the
  language design was not testing the design.  This file is the repair: the placement is exercised,
  load-bearing, and given a theorem on the canonical path.

  ⚠ AND THE REASON IT WENT UNNOTICED IS WORTH RECORDING.  The five programs place their gadgets by
  passing WIRE INDICES AS PARAMETERS (`andChain n anc` — `anc` IS the placement) instead of by a
  map.  That is why `Exercise/Spec/GroverIterate.lean` and `GroverMcz.lean` between them thread
  **62** hand-rolled `hsep`/`hdim`/`hfit`/`hanc` side conditions: placement smuggled through
  parameters has to be re-proved collision-free at every single lemma.  A placement that is a MAP,
  with a transport theorem, discharges that once at the gadget.  ★ Note `Exercise/Spec/GroverDepth.lean`
  has ZERO such conditions — the RESOURCE column never needs placement, because wire SHARING is read
  off the support list.  So this is a cost of the semantics column specifically.

  ## §1  THE MAP IS LOAD-BEARING — COMPILED, NOT ASSERTED

  Same gadget, same arguments, two placements.  `placement_changes_the_circuit` proves the
  elaborations DIFFER; `placement_is_realised_in_the_wires` shows exactly how — every wire moves up
  by 3, `[0,1,8,2,8,9,3,9,10] ↦ [3,4,11,5,11,12,6,12,13]`.  So the map is REALISED into wire indices
  at elaboration and is not recoverable afterwards, which is the sense in which it is semantics and
  not annotation.  `placed_call_is_ground` confirms the placement SUCCEEDED — no `.getD` fallback.

  ## §2  THE ELABORATION SEMANTICS ALREADY EXISTS, AND ITS FAILURE MODE IS PINNED

  `FormalRV/Lang/Elab.lean` states all three arms: `elab_call_idM` (identity — the body as written,
  so every program predating the field elaborates unchanged), `elab_call_placed` (the placement is
  realised and *no longer exists as a field*), and ⚠ `elab_call_place_refuses_is_the_identity` —
  `Circ.place` REFUSES on a `prim`, and on a `table` map met by a symbolic wire, and the
  `(Circ.place m body).getD (.call n args m)` fallback then hands back the UN-INLINED CALL at every
  fuel.  `place_refuses_a_prim` below is that refusal, compiled.  It is caught by `isGround` /
  `hasCall`, which is why the `W` column's groundness obligation is load-bearing for placement too —
  a fact no spec file previously connected.

  ## §3  THE TRANSPORT — THE THEOREM THAT MAKES A PLACED GADGET'S MEANING COMPUTABLE

  `shift_placed_lowers_at_shifted_offset`: a `shift o`-placed body lowers to the UNPLACED body's
  lowering at offset `off + o`.  On the canonical path, `toBaseCom`, no second rail — it is
  `EmbedMap.place_toBaseCom` at `MapExpr.shift`, whose four side conditions are exactly the honest
  cost: `MapTranslatesBy` (⚠ only TRANSLATIONS — a `table` map provably fails the class,
  `translates_gen`), `EmbedsCaptureFree`, `CtrlArmStable`, and loop-binder independence of `o`.

  ⇒ **THE GADGET CONTRACT TRANSPORTS.**  `GroverMcz.andChain_basis_action` is already ∀-`off`
  (`c_eval C (pureOf dim f) = pureOf dim (andChainRun off anc m f)`), so composing it with the
  transport says: a placed `andChain` means `andChainRun` AT THE SHIFTED OFFSET.  The placement
  lands in the state spec's offset argument and nowhere else.  That is the shape a gadget contract
  should have, and it is what would retire the 62 side conditions.

  ## ⚠ WHAT IS STILL OWED

  * The transport covers TRANSLATIONS only.  For a permutation / `pair` / `table` map there is no
    `toBaseCom` theorem yet — and those are exactly the maps `Circ.embed` could NOT already express,
    i.e. the ones the placement field was introduced for.
  * No SHIPPED program uses a non-identity placement, so this file exercises the feature but does
    not yet make the five Exercises depend on it.
  * `place` commuting with `elabAt` (so a placed CALL, not a placed BODY, composes directly with a
    gadget contract) is not proved here.
-/
import Exercise.Spec.GroverMcz
import FormalRV.Lang.EmbedIsAMap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000
namespace Exercise.Spec.Placement
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Lang (elabAt)
open FormalRV.Lang.EmbedMap
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Exercise.Spec.Grover (groverGenv)
open Exercise.Spec.GroverMcz (andChainRun)

def callId : Circ := Circ.call "andChain" [.lit 5, .lit 8] MapExpr.idM
def callAt3 : Circ := Circ.call "andChain" [.lit 5, .lit 8] (MapExpr.shift (.lit 3))

-- §1  THE MAP IS LOAD-BEARING: it CHANGES the circuit.  `rfl` on a closed Bool, not `decide`.
theorem placement_changes_the_circuit :
    (elabAt groverGenv [] 20 [] callId == elabAt groverGenv [] 20 [] callAt3) = false := by rfl

theorem placement_is_realised_in_the_wires :
    Circ.wires [] [] (elabAt groverGenv [] 20 [] callId) = [0, 1, 8, 2, 8, 9, 3, 9, 10]
      ∧ Circ.wires [] [] (elabAt groverGenv [] 20 [] callAt3) = [3, 4, 11, 5, 11, 12, 6, 12, 13] := by
  constructor <;> rfl

theorem placed_call_is_ground :
    (elabAt groverGenv [] 20 [] callAt3).hasCall = false
      ∧ FormalRV.Lang.isGround (elabAt groverGenv [] 20 [] callAt3) = true := by
  constructor <;> rfl

theorem place_refuses_a_prim :
    Circ.place (MapExpr.shift (.lit 3)) (Circ.prim "opaque" []) = none := by rfl

-- §3  THE TRANSPORT: a shift-placed body lowers at a SHIFTED OFFSET.
theorem shift_placed_lowers_at_shifted_offset {dim : Nat} (aenv : ArrEnv)
    (b c : Circ) (o : GExpr) (ho : idxVar ∉ o.freeVars [])
    (hcf : EmbedsCaptureFree b) (hcs : CtrlArmStable b)
    (hloop : ∀ v ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv),
      o.eval ((v, k) :: env) aenv = o.eval env aenv)
    (hp : Circ.place (MapExpr.shift o) b = some c) :
    ∀ (env : VarEnv) (off : Nat),
      c.toBaseCom aenv dim env off = b.toBaseCom aenv dim env (off + o.eval env aenv) :=
  place_toBaseCom aenv dim b (MapExpr.shift o) (fun env => o.eval env aenv) c
    (shift_translates aenv o ho) hcf hcs hloop hp

end Exercise.Spec.Placement

/-! ## §4  THE VERIFIER GATE -/

#verify_clean Exercise.Spec.Placement.placement_changes_the_circuit
#verify_clean Exercise.Spec.Placement.placement_is_realised_in_the_wires
#verify_clean Exercise.Spec.Placement.placed_call_is_ground
#verify_clean Exercise.Spec.Placement.place_refuses_a_prim
#verify_clean Exercise.Spec.Placement.shift_placed_lowers_at_shifted_offset
