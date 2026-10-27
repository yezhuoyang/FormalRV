import FormalRV.QParamSpec.Oracles
import FormalRV.QParam.Elab
import FormalRV.QParam.EmbedIsAMap

/-!
# The placement map of a gadget call is part of its meaning

This module shows that the mandatory placement `MapExpr` of a `Circ.call` changes the circuit and is
realized in its wires (`placement_changes_the_circuit`, `placement_is_realised_in_the_wires`). It shows
that a placed call elaborates to a ground circuit (`placed_call_is_ground`), that placement refuses a
`prim` (`place_refuses_a_prim`), that a shift-placed call lowers at the shifted offset
(`shift_placed_lowers_at_shifted_offset`), and that the placed gadget lies inside the fragment of that
transport (`placed_gadget_is_inside_the_transport`).

## Elaboration of a placed call

§1 places the same `andChain` call from `exerciseGadgets` with the identity map and with
`MapExpr.shift 3`; every wire moves up by 3, so the map is realized into wire indices at elaboration
and cannot be recovered afterwards. `FormalRV/QParam/Elab.lean` states the three arms of a call:
`elab_call_idM` (the identity map gives the body as written), `elab_call_placed` (the placement is
realized) and `elab_call_place_refuses_is_the_identity`: `Circ.place` refuses a `prim`, and a `table`
map met by a symbolic wire, and the fallback then returns the un-inlined call at every fuel. `isGround`
and `hasCall` catch that fallback, so the groundness obligation also guards placement.

## The transport

§3 is `place_toBaseCom` at `MapExpr.shift`, on the canonical lowering `toBaseCom`. Its side conditions
are `MapTranslatesBy` (translations only; `translates_gen` shows a `table` map is not one),
`EmbedsCaptureFree`, `CtrlArmStable` and independence of the offset from the loop binders. A placement
addresses qubits only: records are one flat namespace for the whole circuit, so `Circ.place` and the
lowering leave record slots fixed. The transport therefore holds on measuring bodies, including the
release cell `Circ.mzInto` (`mzInto_is_inside_the_transport`), which is not `RecordFree`
(`mzInto_would_have_been_excluded`). Composed with `andChain_basis_action`, which holds at every
offset, it says a placed `andChain` means `andChainRun` at the shifted offset.

Not covered: maps other than translations (a permuting `gen` map, a `table` map) have no `toBaseCom`
theorem, and that `place` commutes with `elabAt` (so that a placed call, not a placed body, composes
with a gadget contract) is not proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000
namespace FormalRV.QParamSpec.Placement
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)
open FormalRV.QParam.EmbedMap
open FormalRV.QParamSpec.Oracles (exerciseGadgets)

def callId : Circ := Circ.call "andChain" [.lit 5, .lit 8] MapExpr.idM
def callAt3 : Circ := Circ.call "andChain" [.lit 5, .lit 8] (MapExpr.shift (.lit 3))

-- §1  THE MAP IS LOAD-BEARING: it CHANGES the circuit.  `rfl` on a closed Bool, not `decide`.
theorem placement_changes_the_circuit :
    (elabAt exerciseGadgets [] 20 [] callId == elabAt exerciseGadgets [] 20 [] callAt3) = false := by rfl

theorem placement_is_realised_in_the_wires :
    Circ.wires [] [] (elabAt exerciseGadgets [] 20 [] callId) = [0, 1, 8, 2, 8, 9, 3, 9, 10]
      ∧ Circ.wires [] [] (elabAt exerciseGadgets [] 20 [] callAt3) = [3, 4, 11, 5, 11, 12, 6, 12, 13] := by
  constructor <;> rfl

theorem placed_call_is_ground :
    (elabAt exerciseGadgets [] 20 [] callAt3).hasCall = false
      ∧ FormalRV.QParam.isGround (elabAt exerciseGadgets [] 20 [] callAt3) = true := by
  constructor <;> rfl

theorem place_refuses_a_prim :
    Circ.place (MapExpr.shift (.lit 3)) (Circ.prim "opaque" []) = none := by rfl

-- §3  THE TRANSPORT: a shift-placed body lowers at a SHIFTED OFFSET.
--
-- STATEMENT CHANGED AGAIN 2026-08-31 — `hrf : RecordFree b` REMOVED, nothing else moved.  The
-- 2026-08-18 note read: "`Circ.place` moves a `measure`'s / `cif`'s slot by `o` and `toBaseCom`
-- does not move it back, so a record-carrying `b` separates the two sides by exactly `o`."  That
-- was a true statement about a DEFECT in `Circ.place`, not a fact about placements: a placement
-- addresses QUBITS and the record namespace is flat.  `Circ.place` was fixed
-- (`Audit/PlacementFixesRecords.lean`), so the equation holds on EVERY body and the fragment
-- restriction is gone.  The last sentence of the old note — "a placed measurement keeps its slot
-- BY DESIGN" — is now enforced by the code rather than worked around by a hypothesis.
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

/-- **RE-SIGNED 2026-08-31 — THIS WAS `mzInto_is_outside_the_transport`, AND IT IS NOW THE
    WITNESS THAT THE RELEASE CELL IS *INSIDE* IT.**

    `Circ.mzInto q r = measure q r ⨾ cif r (X q)` is the release cell every Exercise program uses,
    and it hits BOTH constructors the old `RecordFree` hypothesis excluded.  It was the sharpest
    evidence that the fragment restriction was in the wrong place: the suite's most common measuring
    cell could not be placed.  The transport now applies to it, and the three surviving hypotheses
    are discharged by `trivial` because none of them says anything about records. -/
theorem mzInto_is_inside_the_transport {dim : Nat} (aenv : ArrEnv) (q r : GExpr)
    (o : GExpr) (ho : idxVar ∉ o.freeVars [])
    (c : Circ) (hp : Circ.place (MapExpr.shift o) (Circ.mzInto q r) = some c) :
    ∀ (env : VarEnv) (off : Nat),
      c.toBaseCom aenv dim env off
        = (Circ.mzInto q r).toBaseCom aenv dim env (off + o.eval env aenv) :=
  shift_placed_lowers_at_shifted_offset aenv (Circ.mzInto q r) c o ho
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (by intro v hv; exact absurd hv (by simp [Circ.mzInto,
      Circ.loopBinders])) hp

/-- …and the OLD fact is kept, because it is what the removed hypothesis said: `mzInto` really
    does fail `RecordFree` at both constructors.  Keeping it makes the re-signing checkable — the
    theorem above is not vacuous precisely BECAUSE this one is still true. -/
theorem mzInto_would_have_been_excluded (q r : GExpr) : ¬ RecordFree (Circ.mzInto q r) := by
  intro h; exact h.1.elim

/-- …and it does NOT bite on the gadget this file places.  At `n = 5` the elaborated `andChain`
    body is a `CCX` followed by the UNROLLED loop `(skip ⨾ CCX) ⨾ CCX` — no `measure`, no `cif` —
    so §1's object is inside §3's fragment and the two sections are about the same circuit.  The
    nesting of the proof term is the unrolled shape, which is why it is written out. -/
theorem placed_gadget_is_inside_the_transport :
    RecordFree (elabAt exerciseGadgets [] 20 [] callId) :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

end FormalRV.QParamSpec.Placement

/-! ## §4  THE VERIFIER GATE -/

#verify_clean FormalRV.QParamSpec.Placement.placement_changes_the_circuit
#verify_clean FormalRV.QParamSpec.Placement.placement_is_realised_in_the_wires
#verify_clean FormalRV.QParamSpec.Placement.placed_call_is_ground
#verify_clean FormalRV.QParamSpec.Placement.place_refuses_a_prim
#verify_clean FormalRV.QParamSpec.Placement.shift_placed_lowers_at_shifted_offset
#verify_clean FormalRV.QParamSpec.Placement.mzInto_is_inside_the_transport
#verify_clean FormalRV.QParamSpec.Placement.mzInto_would_have_been_excluded
#verify_clean FormalRV.QParamSpec.Placement.placed_gadget_is_inside_the_transport
