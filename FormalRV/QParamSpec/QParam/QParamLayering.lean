import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.QParam.ExH_QFT
import FormalRV.Shor.Program.Layering

/-!
# Meaning of the depth keys of the `resource` column

This module gives the depth keys of a parsed `resource` block a meaning, `specLayeringOK`, so that a
`toffdepth` or `depth` line is checked rather than read as `True`. `resKeyHasMeaning` says which
keys have a meaning, and `resourceIsFullyMeant` forbids writing a key that nothing checks;
`resourceIsFullyMeant_rejects_qubits` and `resourceIsFullyMeant_accepts_the_seven` show both
directions.

`specCostOK` checks the five `Cost` keys against `Circ.cost?` and reads the other five of the ten
`resource` keys as `True`, so without this module a line such as `toffdepth: 0` would hold of any
program. The two keys given a meaning here are the ones the example lanes prove:

* `depth:` against `FormalRV.QParam.ExH.circDepth`, ASAP depth over all operations
  (`dj_R_depth_holds`);
* `toffdepth:` against `FormalRV.Shor.Program.Layering.toffoliDepth`, the number of parallel Toffoli
  layers (`grover_R_depth_holds`, `shor_R_depth_holds`).

## Keys with no meaning

Three keys stay unchecked, so the coverage is 7 of 10:

* `width:` means max layer width over all operations (`GRAMMAR.md` §7), while
  `Layering.maxLayerWidth` is the widest batch of simultaneous Toffolis, a different metric with the
  same name. DJ writes `width: n + 1` (all gates) and Grover proves `maxLayerWidth ≤ 1` (Toffolis
  only), so neither is bound to the other.
* `ops:` has no function that counts the total operations of a `Circ`.
* `qubits:` is a count of the distinct wires touched (`QParamAst.lean`), which is neither
  `Circ.wireBound` nor a band width, and no function computes it.

`circDepth` and `toffoliDepth` live in `FormalRV/QParam/ExH_QFT.lean` and
`FormalRV/Shor/Program/Layering.lean`, outside the import closure of `QParamMeaning.lean`, so this
module sits above the core meaning and below its consumers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

/-! ## §1 Which keys have a meaning at all -/

/-- **The seven keys a parsed `resource` line can actually claim something with.**

This is data, not prose, precisely so a lane can pin it.  The header of
`FormalRV/QParamSpec/QParam/QParamAst.lean` describes all ten keys as if all ten were meanings;
three of them are not, and a sentence saying so goes stale the moment someone writes one. -/
def resKeyHasMeaning : ResKey → Bool
  -- `specCostOK`, against `Circ.cost?`'s five `Cost` fields
  | .toffoli | .t | .clifford | .rot | .meas => true
  -- `specLayeringOK` below, against the two shipped schedulers
  | .depth | .toffdepth                      => true
  -- No shipped function.  See the module docstring for the per-key reason.
  | .width | .ops | .qubits                  => false

/-- **The anti-vacuity gate for the `resource` column.**  A block satisfies this when every key
it writes is a key something can check.  Without it, adding `qubits: 0` to any `.prog` file is a
free green obligation — the `checker-clause-never-instantiated` shape, in the resource rail. -/
def resourceIsFullyMeant (b : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ b.resource → resKeyHasMeaning k = true

/-! ## §2 The `R_depth` meaning

**This adds a meaning function, it does not redefine one.**  `specCostOK` is untouched and still
owns its five keys; this owns two more.  The two are disjoint by construction — `resKeyHasMeaning`
above is the map — so there is no second reading of any key, which is the property `L3` protects. -/

/-- **The `depth` and `toffdepth` keys, against the shipped schedulers.**

Stated over the elaborated circuit, because that is what both schedulers walk — the same object
`Circ.cost?` prices, so the two halves of the `resource` column are about one program. -/
noncomputable def specLayeringOK (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (env : VarEnv) (aenv : ArrEnv) (circ : Circ) : Prop :=
  ∀ k v, (k, v) ∈ b.resource →
    match k with
    | .depth     =>
        ((FormalRV.QParam.ExH.circDepth env aenv circ : ℕ) : ℤ) = toI (SExpr.evalF de fuel c v)
    | .toffdepth =>
        ((FormalRV.Shor.Program.Layering.toffoliDepth env aenv circ : ℕ) : ℤ)
          = toI (SExpr.evalF de fuel c v)
    -- the five `Cost` keys are `specCostOK`'s, and `width`/`ops`/`qubits` have no function.
    --   `resourceIsFullyMeant` is what stops the latter three from being written.
    | _          => True

/-! ## §V Anti-vacuity — the three unbacked keys are really unbacked -/

/-- **The control that discriminates.**  It is not enough to say `width`/`ops`/`qubits` are
    unchecked; a reader is entitled to see that `resourceIsFullyMeant` can FAIL.  This exhibits a
    block it rejects — and one it accepts, so the rejection is attributable to the key and not to
    the predicate being false of everything. -/
theorem resourceIsFullyMeant_rejects_qubits :
    ¬ resourceIsFullyMeant { unit := "x", binders := [], requires := SProp'.tt
                           , assumes := none, ensures := none, outcomes := .none
                           , resource := [(ResKey.qubits, SExpr.lit 0)] } := by
  intro h
  have := h ResKey.qubits (SExpr.lit 0) (by simp)
  simp [resKeyHasMeaning] at this

theorem resourceIsFullyMeant_accepts_the_seven :
    resourceIsFullyMeant { unit := "x", binders := [], requires := SProp'.tt
                         , assumes := none, ensures := none, outcomes := .none
                         , resource := [(ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
                                       , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0)
                                       , (ResKey.meas, .lit 0), (ResKey.depth, .lit 0)
                                       , (ResKey.toffdepth, .lit 0)] } := by
  intro k v hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl

end FormalRV.QParamSpec.QParamSpec.Meaning
