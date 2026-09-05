/-
  FormalRV.QParamSpec.Placement — **THE `@map` ON A GADGET CALL IS PART OF THE SEMANTICS.**
  ══════════════════════════════════════════════════════════════════════════════════════════
  ★ LANDED 2026-08-15.  `lake build FormalRV.QParamSpec.Placement`, EXIT=0.

  ## ⚠⚠⚠ THE FINDING THIS FILE EXISTS FOR

  `Circ.call` carries a MANDATORY placement `place : MapExpr` — how the called gadget's local wires
  map into the caller's circuit.  Without it a call has no meaning: `Circ.applyNat`'s own `.call`
  arm is `fun f => f` with the comment *"a call has no meaning until inlined"*.

  **AND THE FIVE EXERCISE PROGRAMS NEVER USE IT.**  Census over `FormalRV/QParamSpec/Programs.lean` and
  `FormalRV/QParamSpec/Oracles.lean`: `MapExpr.idM` twice, non-identity ZERO.  Across the whole spec column,
  178 `idM` and no non-identity placement anywhere.  ⇒ **a mandatory field exercised only at its
  identity is a field whose defects cannot surface**, and the suite that is supposed to justify the
  language design was not testing the design.  This file is the repair: the placement is exercised,
  load-bearing, and given a theorem on the canonical path.

  ⚠ AND THE REASON IT WENT UNNOTICED IS WORTH RECORDING.  The five programs place their gadgets by
  passing WIRE INDICES AS PARAMETERS (`andChain n anc` — `anc` IS the placement) instead of by a
  map.  That is why `FormalRV/QParamSpec/GroverIterate.lean` and `FormalRV.Examples.Grover.Mcz.lean` between them thread
  **62** hand-rolled `hsep`/`hdim`/`hfit`/`hanc` side conditions: placement smuggled through
  parameters has to be re-proved collision-free at every single lemma.  A placement that is a MAP,
  with a transport theorem, discharges that once at the gadget.  ★ Note `FormalRV/QParamSpec/GroverDepth.lean`
  has ZERO such conditions — the RESOURCE column never needs placement, because wire SHARING is read
  off the support list.  So this is a cost of the semantics column specifically.

  ## §1  THE MAP IS LOAD-BEARING — COMPILED, NOT ASSERTED

  Same gadget, same arguments, two placements.  `placement_changes_the_circuit` proves the
  elaborations DIFFER; `placement_is_realised_in_the_wires` shows exactly how — every wire moves up
  by 3, `[0,1,8,2,8,9,3,9,10] ↦ [3,4,11,5,11,12,6,12,13]`.  So the map is REALISED into wire indices
  at elaboration and is not recoverable afterwards, which is the sense in which it is semantics and
  not annotation.  `placed_call_is_ground` confirms the placement SUCCEEDED — no `.getD` fallback.

  ## §2  THE ELABORATION SEMANTICS ALREADY EXISTS, AND ITS FAILURE MODE IS PINNED

  `FormalRV/QParam/Elab.lean` states all three arms: `elab_call_idM` (identity — the body as written,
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
  `EmbedMap.place_toBaseCom` at `MapExpr.shift`, whose FIVE side conditions are exactly the honest
  cost: `MapTranslatesBy` (⚠ only TRANSLATIONS — a `table` map provably fails the class,
  `translates_gen`), `EmbedsCaptureFree`, `CtrlArmStable`, `RecordFree`, and loop-binder
  independence of `o`.

  ### ⚠⚠ `RecordFree` IS NEW (2026-08-18) AND THIS CLAIM IS STRICTLY WEAKER THAN IT WAS

  The transport now covers the RECORD-FREE FRAGMENT ONLY.  Without that hypothesis the statement
  is FALSE.  The cause is a DESIGN decision, not an omission.  `Shor/Program/GateLangLower.lean`
  now honours `Circ.measure`'s record index, and it does so the way `Circ.runAt` always did:

      .measure q c  ↦  Com.meas (off + q.eval …) (Com.embedU (BaseUCom.X (c.eval …))) Com.cskip
      .cif c b      ↦  Com.meas (c.eval …) b' Com.cskip

  — the QUBIT index is shifted by `off`; the RECORD index is **not**.  Records are ONE FLAT
  NAMESPACE for the whole circuit (`FormalRV/QParamSpec/Parser.lean`'s `checkFile` allocates the slots
  globally and a write is an XOR, so each slot is written at most once).  A gadget placed at a
  different offset therefore keeps writing and reading the SAME slot BY DESIGN: a placement moves
  where the gadget LIVES, not who owns its classical outcomes.

  `Circ.place`, though, maps a `measure`'s and a `cif`'s record index exactly as it maps a wire.
  So on a record-carrying body the two sides disagree by exactly `o`, and
  `EmbedMap.canonical_rail_refutes_the_migration` is that disagreement compiled — `meas 5` against
  `meas 0`, while the QUBIT (`X 6`) agrees on both sides, so this is a slot defect and not a
  general breakage.  `EmbedMap.translation_fixes_a_record_only_if_zero` shows there is no
  non-degenerate repair inside `MapTranslatesBy`: a translation fixes a slot only when it
  translates by `0`.  Hence a HYPOTHESIS on the term, not a weakened conclusion.

  `mzInto_is_outside_the_transport` below is the exercise suite's OWN readout cell,
  `Circ.mzInto i r = measure i r ⨾ cif r (X i)`, failing `RecordFree` — the fragment barrier bites
  on the shipped programs, not only on a synthetic witness.  ★ And
  `placed_gadget_is_inside_the_transport` shows the gadget this file actually places, `andChain`,
  IS record-free, so §1 and §3 remain about the same object.

  ⇒ **THE GADGET CONTRACT TRANSPORTS.**  `FormalRV.Examples.Grover.Mcz.andChain_basis_action` is already ∀-`off`
  (`c_eval C (pureOf dim f) = pureOf dim (andChainRun off anc m f)`), so composing it with the
  transport says: a placed `andChain` means `andChainRun` AT THE SHIFTED OFFSET.  The placement
  lands in the state spec's offset argument and nowhere else.  That is the shape a gadget contract
  should have, and it is what would retire the 62 side conditions.

  ## ⚠ WHAT IS STILL OWED

  * The transport covers TRANSLATIONS only.  For a permutation / `pair` / `table` map there is no
    `toBaseCom` theorem yet — and those are exactly the maps `Circ.embed` could NOT already express,
    i.e. the ones the placement field was introduced for.
  * The transport covers RECORD-FREE bodies only (above).  A gadget that measures into a record —
    every `mzInto` release in DJ, Grover and Lookup — is outside it, and moving it inside needs a
    conclusion that renames WIRES while FIXING slots.  `MapMapsBy` + `Com.renameWires` exist in
    `EmbedIsAMap.lean` for exactly that; the theorem does not.
  * No SHIPPED program uses a non-identity placement, so this file exercises the feature but does
    not yet make the five Exercises depend on it.
  * `place` commuting with `elabAt` (so a placed CALL, not a placed BODY, composes directly with a
    gadget contract) is not proved here.
-/
import FormalRV.Examples.Grover.Mcz
import FormalRV.QParam.EmbedIsAMap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000
namespace FormalRV.QParamSpec.Placement
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.EmbedMap
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Examples.Grover.Spec (groverGenv)
open FormalRV.Examples.Grover.Mcz (andChainRun)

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
      ∧ FormalRV.QParam.isGround (elabAt groverGenv [] 20 [] callAt3) = true := by
  constructor <;> rfl

theorem place_refuses_a_prim :
    Circ.place (MapExpr.shift (.lit 3)) (Circ.prim "opaque" []) = none := by rfl

-- §3  THE TRANSPORT: a shift-placed body lowers at a SHIFTED OFFSET.
--
-- ⚠⚠⚠ STATEMENT CHANGED AGAIN 2026-08-31 — `hrf : RecordFree b` REMOVED, nothing else moved.  The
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

/-- ⚠⚠⚠ **RE-SIGNED 2026-08-31 — THIS WAS `mzInto_is_outside_the_transport`, AND IT IS NOW THE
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

/-- ⚠ …and the OLD fact is kept, because it is what the removed hypothesis said: `mzInto` really
    does fail `RecordFree` at both constructors.  Keeping it makes the re-signing checkable — the
    theorem above is not vacuous precisely BECAUSE this one is still true. -/
theorem mzInto_would_have_been_excluded (q r : GExpr) : ¬ RecordFree (Circ.mzInto q r) := by
  intro h; exact h.1.elim

/-- ★ …and it does NOT bite on the gadget this file places.  At `n = 5` the elaborated `andChain`
    body is a `CCX` followed by the UNROLLED loop `(skip ⨾ CCX) ⨾ CCX` — no `measure`, no `cif` —
    so §1's object is inside §3's fragment and the two sections are about the same circuit.  The
    nesting of the proof term is the unrolled shape, which is why it is written out. -/
theorem placed_gadget_is_inside_the_transport :
    RecordFree (elabAt groverGenv [] 20 [] callId) :=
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
