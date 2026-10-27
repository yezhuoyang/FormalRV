/-
  FormalRV.QParamSpec.QParamLayering — **THE `R_depth` HALF OF THE `resource` COLUMN.**

  ## THE HOLE THIS FILLS

  `FormalRV/QParamSpec/QParamMeaning.specCostOK` reads a parsed `resource` block against `Circ.cost?`.
  `Cost` has FIVE ℕ fields (`t`, `toff`, `cliff`, `rot`, `meas`), and §7 of the grammar fixes TEN
  `resource` keys — so `specCostOK` dispatches the other five to `| _ => True`
  (`QParamMeaning.lean:458`).

  ⚠⚠ **THAT IS NOT A GAP IN COVERAGE, IT IS A VACUITY FACTORY.**  A `.prog` file could write
  `toffdepth: 0` for a program with a thousand Toffoli layers and every gate in the tree would stay
  green, because the obligation for that key IS `True`.  Five of the ten keys were unfalsifiable,
  which is why `FormalRV/Examples/Grover/GroverLegacy.prog`'s first `resource` line deliberately carried only
  the five `Cost` ones.

  ## WHAT IS ADDED, AND WHAT IS STILL HONESTLY MISSING

  Two of the five now have a shipped function behind them, and they are the two the lanes already
  prove:

  | key | function | who proves it |
  |---|---|---|
  | `depth:` | `FormalRV.QParam.ExH.circDepth` — *"ASAP DEPTH over ALL operations"* | `FormalRV.Examples.DJ.Spec.dj_R_depth_holds` |
  | `toffdepth:` | `FormalRV.Shor.Program.Layering.toffoliDepth` — parallel Toffoli layers | `FormalRV.Examples.Grover.Spec.grover_R_depth_holds`, `FormalRV.Examples.Shor.R.shor_R_depth_holds` |

  ⚠ **AND THREE ARE STILL UNCHECKABLE — SAY SO, DO NOT DISPATCH THEM TO `True` AND MOVE ON:**

  * `width:` — §7 means MAX LAYER WIDTH over all operations.  `Layering.maxLayerWidth` is
    documented as *"the widest batch of simultaneously-executable **Toffolis**"* — a DIFFERENT
    metric with the same name.  `FormalRV/QParamSpec/QParam/DJ.prog` writes `width: n + 1` (all-gate) while Grover
    proves `maxLayerWidth ≤ 1` (Toffoli-only); binding one to the other would be a silent
    reinterpretation, so neither is wired here.
  * `ops:` — no shipped function counts total operations.
  * `qubits:` — `QParamAst.lean:170` fixes it as *a COUNT of distinct wires touched*, which is
    neither `Circ.wireBound` nor a band width.  No shipped function computes it.

  ★ SO THE COVERAGE IS 7 OF 10, AND `resourceIsFullyMeant` BELOW IS THE THING THAT KEEPS THE OTHER
  THREE FROM BEING WRITTEN BY ACCIDENT.  A lane pins it; a file that grows an unbacked key takes
  the pin red instead of quietly gaining a `True`.

  ## WHY A SEPARATE FILE

  `circDepth` lives in `FormalRV/QParam/ExH_QFT.lean` and `toffoliDepth` in
  `FormalRV/Shor/Program/Layering.lean`; `FormalRV/QParamSpec/QParamMeaning.lean` is deliberately kept
  off that import closure (`FormalRV/QParamSpec/Norm.lean`'s header records why).  So this sits ABOVE the
  core and BELOW every consumer — the same position, and for the same reason, as
  `FormalRV/QParamSpec/QParamBridge.lean`.
-/
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Examples.Grover.GadgetSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

/-! ## §1 WHICH KEYS HAVE A MEANING AT ALL -/

/-- ★★★ **THE SEVEN KEYS A PARSED `resource` LINE CAN ACTUALLY CLAIM SOMETHING WITH.**

⚠ This is DATA, not prose, precisely so a lane can PIN it.  The header of
`FormalRV/QParamSpec/QParamAst.lean` describes all ten keys as if all ten were meanings; three of them
are not, and a sentence saying so goes stale the moment someone writes one. -/
def resKeyHasMeaning : ResKey → Bool
  -- `specCostOK`, against `Circ.cost?`'s five `Cost` fields
  | .toffoli | .t | .clifford | .rot | .meas => true
  -- `specLayeringOK` below, against the two shipped schedulers
  | .depth | .toffdepth                      => true
  -- ⚠ NO SHIPPED FUNCTION.  See the header for the per-key reason.
  | .width | .ops | .qubits                  => false

/-- ⚠⚠ **THE ANTI-VACUITY GATE FOR THE `resource` COLUMN.**  A block satisfies this when every key
it WRITES is a key something can CHECK.  Without it, adding `qubits: 0` to any `.prog` file is a
free green obligation — the `checker-clause-never-instantiated` shape, in the resource rail. -/
def resourceIsFullyMeant (b : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ b.resource → resKeyHasMeaning k = true

/-! ## §2 ★★★★★ THE `R_depth` MEANING

⚠ **THIS ADDS A MEANING FUNCTION, IT DOES NOT REDEFINE ONE.**  `specCostOK` is untouched and still
owns its five keys; this owns two more.  The two are disjoint by construction — `resKeyHasMeaning`
above is the map — so there is no second reading of any key, which is the property `L3` protects. -/

/-- ★★★★★ **THE `depth` AND `toffdepth` KEYS, AGAINST THE SHIPPED SCHEDULERS.**

Stated over the ELABORATED circuit, because that is what both schedulers walk — the same object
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
    -- ⚠ the five `Cost` keys are `specCostOK`'s, and `width`/`ops`/`qubits` have no function.
    --   `resourceIsFullyMeant` is what stops the latter three from being written.
    | _          => True

/-! ## §V ANTI-VACUITY — the three unbacked keys are REALLY unbacked -/

/-- ⚠ **THE CONTROL THAT DISCRIMINATES.**  It is not enough to say `width`/`ops`/`qubits` are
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
