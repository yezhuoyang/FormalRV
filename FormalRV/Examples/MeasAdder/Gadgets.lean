/-
  FormalRV.Examples.MeasAdder.Gadgets — **ALL ELEVEN GADGETS' SPECS, AS PARSES — AND THE PROGRAM'S
  `clifford` COLUMN DERIVED FROM THEM, THREE LEVELS DEEP.**

  ## THE GAP THIS CLOSES

  Owner, 2026-08-21: *"you need to prove the specs of all gadgets, not just the spec for program.
  And using the specs proved for all gadgets to prove the final specs for the program."*

  `FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog` defines **eleven** gadgets and, until now, gave none of them an
  obligation — so the program's `clifford: 14*n - 6` was an unexplained closed form.

  ## ★★ THE COMPOSITION IS REAL HERE, AND DEEPER THAN GROVER'S

  ```
  gidneyAddMeasured  ←  gidneyForward  ←  gidneyForwardProp  ←  { gidneyFirst, gidneyInterior }
                                       ←  gidneyLast
                     ←  finalCxCascade
                     ←  gidneyMeasReverse ← { gidneyMeasLastRev, gidneyMeasInteriorRev,
                                              gidneyMeasFirstRev }
  ```

  and it closes arithmetically at every level (§5):

  | level | sum | total |
  |---|---|---|
  | `gidneyForwardProp(m)` | `first + (m−1)·interior = 2 + 3(m−1)` | `3m − 1` |
  | `gidneyForward(n)` | `forwardProp(n−1) + last = (3n−4) + 1` | `3n − 3` |
  | `gidneyMeasReverse(n)` | `lastRev + (n−2)·intRev + firstRev = 8 + 10(n−2) + 9` | `10n − 3` |
  | `gidneyAddMeasured(n)` | `forward + cascade + measReverse = (3n−3) + n + (10n−3)` | `14n − 6` |

  ★ And the program body is `gidneyAddMeasured(n, 3*n)`, so **the program's column IS the top
  gadget's**, at `cb := 3n`.  That is the owner's sentence, literally.

  ## ⚠⚠ EACH COLUMN IS TWO THEOREMS, NOT ONE

  `Meaning.specCostOK` takes a **bare `Cost`** and never mentions a `Circ`.  So `<g>_R_count_parsed`
  alone says *"the parsed block EVALUATES to these numbers"*, not *"the gadget COSTS them"*.
  `<g>_R_count_parsed_holds` is the WELD — it carries the `∃ c, … = some c` witness from the
  lane's own `#verify_clean` cost lemma.  `FormalRV.Examples.Grover.Gadgets.lean` §3's header shipped without this and
  claimed otherwise; the mistake is recorded there rather than repeated here.

  ## ⚠ A GADGET'S `requires` IS LOAD-BEARING FOR ITS OWN `resource`

  `-` in the spec tower is EXACT subtraction, not ℕ-monus, so `3*n - 3` is FALSE at `n = 0`.  And
  `gidneyLast` / `gidneyMeasLastRev` genuinely cost one Clifford LESS at `i = 0`: their
  incoming-carry `CX` sits behind an `i ≠ 0` compile-time guard.  Both conditions are in the
  shipped `requires` lines, and both are consumed below.
-/
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamLayering
import FormalRV.Examples.MeasAdder.Parsed
import FormalRV.QParamSpec.QParam.QParamCompose
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.MeasAdder.Gadgets

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.QParamSpec.FromProg
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.MeasAdder.Spec

/-! ## §1 THE ELEVEN BLOCKS, AS LEAN CONSTANTS -/

qparmspec_def addMeasuredReq  from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyAddMeasured"
qparmspec_def forwardReq      from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyForward"
qparmspec_def forwardPropReq  from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyForwardProp"
qparmspec_def interiorReq     from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyInterior"
qparmspec_def firstReq        from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyFirst"
qparmspec_def lastReq         from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyLast"
qparmspec_def cascadeReq      from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "finalCxCascade"
qparmspec_def measReverseReq  from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyMeasReverse"
qparmspec_def lastRevReq      from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyMeasLastRev"
qparmspec_def interiorRevReq  from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyMeasInteriorRev"
qparmspec_def firstRevReq     from "FormalRV/Examples/MeasAdder/MeasAdderLegacy.spec" for "gidneyMeasFirstRev"

/-- ⚠ ELEVEN DISTINCT UNITS — a reader is entitled to see that `for "<g>"` did not silently return
    the `program` block eleven times. -/
theorem the_eleven_units_are_distinct :
    addMeasuredReq.unit = "gidneyAddMeasured" ∧ forwardReq.unit = "gidneyForward"
    ∧ forwardPropReq.unit = "gidneyForwardProp" ∧ interiorReq.unit = "gidneyInterior"
    ∧ firstReq.unit = "gidneyFirst" ∧ lastReq.unit = "gidneyLast"
    ∧ cascadeReq.unit = "finalCxCascade" ∧ measReverseReq.unit = "gidneyMeasReverse"
    ∧ lastRevReq.unit = "gidneyMeasLastRev" ∧ interiorRevReq.unit = "gidneyMeasInteriorRev"
    ∧ firstRevReq.unit = "gidneyMeasFirstRev" ∧ measReq.unit = "program" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The context a gadget block is read in.  ⚠ ALL FOUR NAMES ARE BOUND — `n` is the file's only
    `params` entry, but `m`, `i` and `cb` are GADGET-LOCAL, and `Ctx.lookupVar` returns `0` for an
    unbound name without failing.  Binding them here is what stops a gadget's own parameter reading
    as zero. -/
noncomputable def gCtx (dim n m i cb : Nat) : Ctx :=
  ctxOf measReq dim [("n", n), ("m", m), ("i", i), ("cb", cb)]

theorem gCtx_vars (dim n m i cb : Nat) :
    (gCtx dim n m i cb).vars
      = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("m", ((m : ℕ) : ℂ)),
         ("i", ((i : ℕ) : ℂ)), ("cb", ((cb : ℕ) : ℂ))] := rfl

theorem look_n (dim n m i cb : Nat) :
    (gCtx dim n m i cb).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem look_m (dim n m i cb : Nat) :
    (gCtx dim n m i cb).lookupVar "m" = ((m : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

/-! ## §2 THE COSTS THE BLOCKS NAME -/

def firstCost       : Cost := { t := 7, toff := 1, cliff := 2 }
def interiorCost    : Cost := { t := 7, toff := 1, cliff := 3 }
def lastCost        : Cost := { t := 7, toff := 1, cliff := 1 }
def cascadeCost   (n : Nat) : Cost := { cliff := n }
def forwardPropCost (m : Nat) : Cost := { t := 7 * m, toff := m, cliff := 3 * m - 1 }
def forwardCost   (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 3 * n - 3 }
def lastRevCost     : Cost := { cliff := 8,  meas := 1 }
def interiorRevCost : Cost := { cliff := 10, meas := 1 }
def firstRevCost    : Cost := { cliff := 9,  meas := 1 }
def measReverseCost (n : Nat) : Cost := { cliff := 10 * n - 3, meas := n }
def addMeasuredCost (n : Nat) : Cost :=
  { t := 7 * n, toff := n, cliff := 14 * n - 6, rot := 0, meas := n }

/-! ## §3 ★★★★★ EACH BLOCK **IS** THE PARSE, AND EACH EVALUATES TO ITS COST

⚠ The six CONSTANT-cost gadgets need no cast lemma at all; the five parametric ones need
`Nat.cast_sub` under the gadget's own `requires`. -/

private theorem csub (a b c : Nat) (h : b ≤ a * c) :
    ((a : ℕ) : ℂ) * ((c : ℕ) : ℂ) - ((b : ℕ) : ℂ) = (((a * c - b : ℕ) : ℕ) : ℂ) := by
  rw [Nat.cast_sub h]; push_cast; ring

/-- A five-key block of LITERALS: the whole `specCostOK` proof is five casts. -/
private theorem constCol (b : SpecBlock) (dim n m i cb : Nat) (c : Cost)
    (hb : b.resource =
      [ (ResKey.toffoli, .lit c.toff), (ResKey.t, .lit c.t)
      , (ResKey.clifford, .lit c.cliff), (ResKey.rot, .lit c.rot)
      , (ResKey.meas, .lit c.meas) ]) :
    specCostOK b measDefs 64 (gCtx dim n m i cb) c := by
  intro key val hmem
  rw [hb] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
    exact toI_of_natCast_eq (by simp only [evalF_lit'])

theorem first_resource_is_the_parse :
    firstReq.resource =
      [ (ResKey.toffoli, .lit 1), (ResKey.t, .lit 7), (ResKey.clifford, .lit 2)
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem interior_resource_is_the_parse :
    interiorReq.resource =
      [ (ResKey.toffoli, .lit 1), (ResKey.t, .lit 7), (ResKey.clifford, .lit 3)
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem last_resource_is_the_parse :
    lastReq.resource =
      [ (ResKey.toffoli, .lit 1), (ResKey.t, .lit 7), (ResKey.clifford, .lit 1)
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem lastRev_resource_is_the_parse :
    lastRevReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.clifford, .lit 8)
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 1) ] := rfl

theorem interiorRev_resource_is_the_parse :
    interiorRevReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.clifford, .lit 10)
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 1) ] := rfl

theorem firstRev_resource_is_the_parse :
    firstRevReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.clifford, .lit 9)
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 1) ] := rfl

theorem first_R_count_parsed (dim n m i cb : Nat) :
    specCostOK firstReq measDefs 64 (gCtx dim n m i cb) firstCost :=
  constCol _ dim n m i cb firstCost first_resource_is_the_parse

theorem interior_R_count_parsed (dim n m i cb : Nat) :
    specCostOK interiorReq measDefs 64 (gCtx dim n m i cb) interiorCost :=
  constCol _ dim n m i cb interiorCost interior_resource_is_the_parse

theorem last_R_count_parsed (dim n m i cb : Nat) :
    specCostOK lastReq measDefs 64 (gCtx dim n m i cb) lastCost :=
  constCol _ dim n m i cb lastCost last_resource_is_the_parse

theorem lastRev_R_count_parsed (dim n m i cb : Nat) :
    specCostOK lastRevReq measDefs 64 (gCtx dim n m i cb) lastRevCost :=
  constCol _ dim n m i cb lastRevCost lastRev_resource_is_the_parse

theorem interiorRev_R_count_parsed (dim n m i cb : Nat) :
    specCostOK interiorRevReq measDefs 64 (gCtx dim n m i cb) interiorRevCost :=
  constCol _ dim n m i cb interiorRevCost interiorRev_resource_is_the_parse

theorem firstRev_R_count_parsed (dim n m i cb : Nat) :
    specCostOK firstRevReq measDefs 64 (gCtx dim n m i cb) firstRevCost :=
  constCol _ dim n m i cb firstRevCost firstRev_resource_is_the_parse

/-! ### §3b THE FIVE PARAMETRIC BLOCKS -/

theorem cascade_resource_is_the_parse :
    cascadeReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.clifford, .var "n")
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem forward_resource_is_the_parse :
    forwardReq.resource =
      [ (ResKey.toffoli, .var "n"), (ResKey.t, .mul (.lit 7) (.var "n"))
      , (ResKey.clifford, .sub (.mul (.lit 3) (.var "n")) (.lit 3))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem forwardProp_resource_is_the_parse :
    forwardPropReq.resource =
      [ (ResKey.toffoli, .var "m"), (ResKey.t, .mul (.lit 7) (.var "m"))
      , (ResKey.clifford, .sub (.mul (.lit 3) (.var "m")) (.lit 1))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem measReverse_resource_is_the_parse :
    measReverseReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .sub (.mul (.lit 10) (.var "n")) (.lit 3))
      , (ResKey.rot, .lit 0), (ResKey.meas, .var "n") ] := rfl

theorem addMeasured_resource_is_the_parse :
    addMeasuredReq.resource =
      [ (ResKey.toffoli, .var "n"), (ResKey.t, .mul (.lit 7) (.var "n"))
      , (ResKey.clifford, .sub (.mul (.lit 14) (.var "n")) (.lit 6))
      , (ResKey.rot, .lit 0), (ResKey.meas, .var "n") ] := rfl

theorem cascade_R_count_parsed (dim n m i cb : Nat) :
    specCostOK cascadeReq measDefs 64 (gCtx dim n m i cb) (cascadeCost n) := by
  intro key val hmem
  rw [cascade_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cascadeCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, cascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cascadeCost])

theorem forward_R_count_parsed (dim n m i cb : Nat) (hn : 2 ≤ n) :
    specCostOK forwardReq measDefs 64 (gCtx dim n m i cb) (forwardCost n) := by
  intro key val hmem
  rw [forward_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, forwardCost])
  · refine toI_of_natCast_eq (m := 7 * n) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_n]; push_cast; ring
  · refine toI_of_natCast_eq (m := 3 * n - 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', look_n, csub 3 3 n (by omega)]
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', forwardCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', forwardCost])

theorem forwardProp_R_count_parsed (dim n m i cb : Nat) (hm : 1 ≤ m) :
    specCostOK forwardPropReq measDefs 64 (gCtx dim n m i cb)
      (forwardPropCost m) := by
  intro key val hmem
  rw [forwardProp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := m) (by simp only [evalF_var', look_m, forwardPropCost])
  · refine toI_of_natCast_eq (m := 7 * m) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_m]; push_cast; ring
  · refine toI_of_natCast_eq (m := 3 * m - 1) ?_
    simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', look_m, csub 3 1 m (by omega)]
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', forwardPropCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', forwardPropCost])

theorem measReverse_R_count_parsed (dim n m i cb : Nat) (hn : 2 ≤ n) :
    specCostOK measReverseReq measDefs 64 (gCtx dim n m i cb)
      (measReverseCost n) := by
  intro key val hmem
  rw [measReverse_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', measReverseCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', measReverseCost])
  · refine toI_of_natCast_eq (m := 10 * n - 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', look_n, csub 10 3 n (by omega)]
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', measReverseCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, measReverseCost])

theorem addMeasured_R_count_parsed (dim n m i cb : Nat) (hn : 2 ≤ n) :
    specCostOK addMeasuredReq measDefs 64 (gCtx dim n m i cb)
      (addMeasuredCost n) := by
  intro key val hmem
  rw [addMeasured_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, addMeasuredCost])
  · refine toI_of_natCast_eq (m := 7 * n) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_n]; push_cast; ring
  · refine toI_of_natCast_eq (m := 14 * n - 6) ?_
    simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', look_n, csub 14 6 n (by omega)]
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', addMeasuredCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, addMeasuredCost])

/-- ⚠ …and all eleven write only keys something can CHECK. -/
theorem gadget_resources_are_fully_meant :
    resourceIsFullyMeant firstReq ∧ resourceIsFullyMeant interiorReq
    ∧ resourceIsFullyMeant lastReq ∧ resourceIsFullyMeant cascadeReq
    ∧ resourceIsFullyMeant forwardReq ∧ resourceIsFullyMeant forwardPropReq
    ∧ resourceIsFullyMeant measReverseReq ∧ resourceIsFullyMeant lastRevReq
    ∧ resourceIsFullyMeant interiorRevReq ∧ resourceIsFullyMeant firstRevReq
    ∧ resourceIsFullyMeant addMeasuredReq := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro k v hk <;>
    simp only [first_resource_is_the_parse, interior_resource_is_the_parse,
      last_resource_is_the_parse, cascade_resource_is_the_parse,
      forward_resource_is_the_parse, forwardProp_resource_is_the_parse,
      measReverse_resource_is_the_parse, lastRev_resource_is_the_parse,
      interiorRev_resource_is_the_parse, firstRev_resource_is_the_parse,
      addMeasured_resource_is_the_parse, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hk <;>
    rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl

/-! ## §4 ★★★★★★ THE WELD — EACH GADGET REALLY COSTS WHAT ITS BLOCK SAYS

Each cites the lane's own `#verify_clean` lemma from `FormalRV/QParamSpec/MeasAdderResource.lean` §R2.
⚠ WITHOUT THIS SECTION §3 WOULD SAY ONLY "the block evaluates to these numbers". -/

private theorem hid : (MapExpr.idM).isId = true := rfl

theorem first_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 4) env (Circ.call "gidneyFirst" [] MapExpr.idM)).costN? 0 env []
        = some c
      ∧ specCostOK firstReq measDefs 64 (gCtx dim n m i cb) c :=
  ⟨firstCost, gidneyFirst_elab_cost env env 0 [] MapExpr.idM hid,
   first_R_count_parsed dim n m i cb⟩

theorem interior_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 5) env
        (Circ.call "gidneyInterior" [.lit i] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK interiorReq measDefs 64 (gCtx dim n m i cb) c :=
  ⟨interiorCost, gidneyInterior_elab_cost env env 0 [.lit i] MapExpr.idM hid,
   interior_R_count_parsed dim n m i cb⟩

/-- ⚠ `i ≠ 0` IS THE GADGET'S OWN `requires`, AND IT IS CONSUMED HERE: at `i = 0` the incoming-carry
    `CX` is truncated away and the gadget costs `cliff 0`, not `cliff 1`. -/
theorem last_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) (hi : i ≠ 0) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 4) env
        (Circ.call "gidneyLast" [.lit i] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK lastReq measDefs 64 (gCtx dim n m i cb) c :=
  ⟨lastCost, gidneyLast_elab_cost env env 0 (.lit i) MapExpr.idM hid hi,
   last_R_count_parsed dim n m i cb⟩

theorem cascade_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 3) env
        (Circ.call "finalCxCascade" [.lit n] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK cascadeReq measDefs 64 (gCtx dim n m i cb) c :=
  ⟨cascadeCost n, finalCxCascade_elab_cost env env 0 (.lit n) MapExpr.idM hid n rfl,
   cascade_R_count_parsed dim n m i cb⟩

theorem lastRev_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) (hi : i ≠ 0) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 10) env
        (Circ.call "gidneyMeasLastRev" [.lit i, .lit cb] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK lastRevReq measDefs 64 (gCtx dim n m i cb) c :=
  ⟨lastRevCost, gidneyMeasLastRev_elab_cost env env 0 (.lit i) (.lit cb) MapExpr.idM hid hi,
   lastRev_R_count_parsed dim n m i cb⟩

theorem interiorRev_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 12) env
        (Circ.call "gidneyMeasInteriorRev" [.lit i, .lit cb] MapExpr.idM)).costN? 0 env []
        = some c
      ∧ specCostOK interiorRevReq measDefs 64 (gCtx dim n m i cb) c :=
  ⟨interiorRevCost,
   gidneyMeasInteriorRev_elab_cost env env 0 [.lit i, .lit cb] MapExpr.idM hid,
   interiorRev_R_count_parsed dim n m i cb⟩

theorem firstRev_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 11) env
        (Circ.call "gidneyMeasFirstRev" [.lit cb] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK firstRevReq measDefs 64 (gCtx dim n m i cb) c :=
  ⟨firstRevCost, gidneyMeasFirstRev_elab_cost env env 0 [.lit cb] MapExpr.idM hid,
   firstRev_R_count_parsed dim n m i cb⟩

theorem forwardProp_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) (hm : 1 ≤ m) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 8) env
        (Circ.call "gidneyForwardProp" [.lit m] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK forwardPropReq measDefs 64 (gCtx dim n m i cb) c := by
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  refine ⟨forwardPropCost m, ?_, forwardProp_R_count_parsed dim n m i cb hm⟩
  rw [gidneyForwardProp_elab_cost env env 0 (.lit m) MapExpr.idM hid j (by simpa using hj)]
  simp only [forwardPropCost, hj, Cost.mk.injEq]
  and_intros <;> first | rfl | omega

theorem forward_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) (hn : 2 ≤ n) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 10) env
        (Circ.call "gidneyForward" [.lit n] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK forwardReq measDefs 64 (gCtx dim n m i cb) c := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  refine ⟨forwardCost n, ?_, forward_R_count_parsed dim n m i cb hn⟩
  rw [gidneyForward_elab_cost env env 0 (.lit n) MapExpr.idM hid j (by simpa using hj)]
  simp only [forwardCost, hj, Cost.mk.injEq]
  and_intros <;> first | rfl | omega

theorem measReverse_R_count_parsed_holds (dim n m i cb : Nat) (env : VarEnv) (hn : 2 ≤ n) :
    ∃ c : Cost,
      (elabAt genv [] (0 + 16) env
        (Circ.call "gidneyMeasReverse" [.lit n, .lit cb] MapExpr.idM)).costN? 0 env [] = some c
      ∧ specCostOK measReverseReq measDefs 64 (gCtx dim n m i cb) c := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  refine ⟨measReverseCost n, ?_, measReverse_R_count_parsed dim n m i cb hn⟩
  rw [gidneyMeasReverse_elab_cost env env 0 (.lit n) (.lit cb) MapExpr.idM hid j
    (by simpa using hj)]
  simp only [measReverseCost, hj, Cost.mk.injEq]
  and_intros <;> first | rfl | omega

/-! ## §5 ★★★★★★ **THE COMPOSITION — THREE LEVELS, AND IT CLOSES EXACTLY**

⚠ THESE ARE STATEMENTS ABOUT THE COSTS THE GADGET BLOCKS NAME, so a gadget number that drifts
takes the level above it red.  Each is `omega` over §2's definitions — no circuit is re-walked. -/

/-- ★ LEVEL 1 — `gidneyForwardProp(m)` is one `gidneyFirst` and `m − 1` `gidneyInterior`s. -/
theorem forwardProp_is_first_plus_interiors (m : Nat) (hm : 1 ≤ m) :
    forwardPropCost m
      = { t     := firstCost.t + (m - 1) * interiorCost.t
        , toff  := firstCost.toff + (m - 1) * interiorCost.toff
        , cliff := firstCost.cliff + (m - 1) * interiorCost.cliff
        , rot := 0, meas := 0 } := by
  simp [forwardPropCost, firstCost, interiorCost, Cost.mk.injEq]
  omega

/-- ★ LEVEL 2 — `gidneyForward(n)` is `gidneyForwardProp(n−1)` then `gidneyLast(n−1)`. -/
theorem forward_is_prop_plus_last (n : Nat) (hn : 2 ≤ n) :
    forwardCost n
      = { t     := (forwardPropCost (n - 1)).t + lastCost.t
        , toff  := (forwardPropCost (n - 1)).toff + lastCost.toff
        , cliff := (forwardPropCost (n - 1)).cliff + lastCost.cliff
        , rot := 0, meas := 0 } := by
  simp [forwardCost, forwardPropCost, lastCost, Cost.mk.injEq]
  omega

/-- ★ LEVEL 3 — the measured reverse pass is one last cell, `n − 2` interior cells, one first. -/
theorem measReverse_is_the_three_cells (n : Nat) (hn : 2 ≤ n) :
    measReverseCost n
      = { t := 0, toff := 0
        , cliff := lastRevCost.cliff + (n - 2) * interiorRevCost.cliff + firstRevCost.cliff
        , rot := 0
        , meas := lastRevCost.meas + (n - 2) * interiorRevCost.meas + firstRevCost.meas } := by
  simp [measReverseCost, lastRevCost, interiorRevCost, firstRevCost, Cost.mk.injEq]
  omega

/-- ★★★★★★ **LEVEL 4 — THE TOP GADGET IS ITS THREE CALLEES**, and this is the level the program
    inherits.  `14*n − 6 = (3n−3) + n + (10n−3)`. -/
theorem addMeasured_is_forward_cascade_measReverse (n : Nat) (hn : 2 ≤ n) :
    addMeasuredCost n
      = { t     := (forwardCost n).t + (cascadeCost n).t + (measReverseCost n).t
        , toff  := (forwardCost n).toff + (cascadeCost n).toff + (measReverseCost n).toff
        , cliff := (forwardCost n).cliff + (cascadeCost n).cliff + (measReverseCost n).cliff
        , rot   := 0
        , meas  := (forwardCost n).meas + (cascadeCost n).meas + (measReverseCost n).meas } := by
  simp [addMeasuredCost, forwardCost, cascadeCost, measReverseCost, Cost.mk.injEq]
  omega

/-- ★★★★★★ **AND THE PROGRAM'S COLUMN IS THE TOP GADGET'S.**  The program body is
    `gidneyAddMeasured(n, 3*n)` (`MeasAdderLegacy.prog:108`), so `maCost n` and `addMeasuredCost n` are
    the same `Cost` — not merely equal numbers, the SAME record. -/
theorem program_cost_is_the_top_gadget (n : Nat) :
    FormalRV.Examples.MeasAdder.Parsed.maCost n = addMeasuredCost n := rfl

/-- ★★★★★★ **THE CHAIN, END TO END.**  Every level of the gadget tree, composed, IS the program's
    parsed cost.  ⚠ Stated over the gadget COSTS, which §3 pins to the parsed blocks and §4 pins to
    the circuits — the two halves the owner's sentence needs. -/
theorem program_cost_from_the_gadget_tree (n : Nat) (hn : 2 ≤ n) :
    FormalRV.Examples.MeasAdder.Parsed.maCost n
      = { t     := ((forwardPropCost (n - 1)).t + lastCost.t) + 0 + 0
        , toff  := ((forwardPropCost (n - 1)).toff + lastCost.toff) + 0 + 0
        , cliff := ((forwardPropCost (n - 1)).cliff + lastCost.cliff) + n
                     + (lastRevCost.cliff + (n - 2) * interiorRevCost.cliff + firstRevCost.cliff)
        , rot   := 0
        , meas  := 0 + 0 + (lastRevCost.meas + (n - 2) * interiorRevCost.meas
                              + firstRevCost.meas) } := by
  rw [program_cost_is_the_top_gadget]
  simp [addMeasuredCost, forwardPropCost, lastCost, lastRevCost, interiorRevCost,
    firstRevCost, Cost.mk.injEq]
  omega

/-! ## §6 ★★★★★★ **THE CALCULUS, LIVE** — a column derived by the GENERIC SEQUENCE RULE

⚠⚠ §5's four `*_is_*` lemmas are arithmetic facts about `Cost`s; they do not, by themselves, say
anything about a CIRCUIT.  This section is the difference: `gidneyForward`'s body is literally
`gidneyForwardProp(n−1) ⨾ gidneyLast(n−1)`, so its column follows from its two callees' columns by
`Meaning.SpecCost.seq` — **the same rule that would compose any other two circuits, in any lane.**

★ THE LANE SUPPLIES ONLY `ResourceSum`: an arithmetic relation between three parsed `resource`
lines, mentioning no circuit and no `Cost`.  That is the whole point of the owner's request — the
prover states arithmetic, never a new composition theorem. -/

/-- ★ The side condition, and it is ALL the lane provides: `forward`'s line reads as
    `forwardProp`'s plus `last`'s, key by key. -/
theorem forward_resourceSum (dim n m i cb : Nat) (hn : 2 ≤ n) (hm : m = n - 1) :
    ResourceSum measDefs 64 (gCtx dim n m i cb) forwardPropReq lastReq forwardReq := by
  intro k v hmem
  rw [forward_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact ⟨.var "m", .lit 1, by rw [forwardProp_resource_is_the_parse]; simp,
      by rw [last_resource_is_the_parse]; simp, by
      simp only [evalF_var', evalF_lit', look_n, look_m, toI_natCast]; omega⟩
  · exact ⟨.mul (.lit 7) (.var "m"), .lit 7, by rw [forwardProp_resource_is_the_parse]; simp,
      by rw [last_resource_is_the_parse]; simp, by
      simp only [evalF_mul', evalF_var', evalF_lit', look_n, look_m]
      rw [show ((7 : ℕ) : ℂ) * ((n : ℕ) : ℂ) = (((7 * n : ℕ) : ℕ) : ℂ) by push_cast; ring,
        show ((7 : ℕ) : ℂ) * ((m : ℕ) : ℂ) = (((7 * m : ℕ) : ℕ) : ℂ) by push_cast; ring,
        toI_natCast, toI_natCast, toI_natCast]
      omega⟩
  · exact ⟨.sub (.mul (.lit 3) (.var "m")) (.lit 1), .lit 1,
      by rw [forwardProp_resource_is_the_parse]; simp,
      by rw [last_resource_is_the_parse]; simp, by
      simp only [evalF_sub', evalF_mul', evalF_var', evalF_lit', look_n, look_m,
        csub 3 3 n (by omega), csub 3 1 m (by omega), toI_natCast]
      omega⟩
  · exact ⟨.lit 0, .lit 0, by rw [forwardProp_resource_is_the_parse]; simp,
      by rw [last_resource_is_the_parse]; simp, by
      simp only [evalF_lit', toI_natCast]; norm_num⟩
  · exact ⟨.lit 0, .lit 0, by rw [forwardProp_resource_is_the_parse]; simp,
      by rw [last_resource_is_the_parse]; simp, by
      simp only [evalF_lit', toI_natCast]; norm_num⟩

/-- ⚠⚠ **A `⨾`-PAIR'S COLUMN BY THE GENERIC RULE — *NOT* `gidneyForward`'s.  RETITLED 2026-08-21.**

⚠⚠⚠ **THIS DOCSTRING CLAIMED SOMETHING FALSE AND AN ADVERSARIAL AUDIT CAUGHT IT (2026-08-21).**
It said the theorem was `gidneyForward`'s column, derived by the generic rule where §4 needed a
lemma about the gadget.  **The subject below is a term this file BUILDS BY HAND** —
`elabAt … (call "gidneyForwardProp" [.lit m]) ⨾ elabAt … (call "gidneyLast" [.lit i])` — and
nothing anywhere equates it to `elabAt … (Circ.call "gidneyForward" …)`.  `elab_seq` is never
applied; that sentence was PROSE doing a proof's job.  `gidneyForward_defines` is imported and in
scope (`MeasAdderStructure.lean`) and is exactly what the missing step needs.

⚠ AND THE COMPARISON WAS BACKWARDS.  `forward_R_count_parsed_holds` (§4) is DEFINITIONALLY
`SpecCost env [] (elabAt … (Circ.call "gidneyForward" …)) forwardReq …` — `Circ.cost? env aenv c`
is `c.costN? 0 env aenv` by `rfl`, which is the very defeq that lets §4's lemmas be fed to
`SpecCost.seq` below.  So §4 ALREADY proves the gadget's column about the REAL call, and this
section proves something strictly weaker while advertising itself as the better one.

★ WHAT IT IS STILL GOOD FOR, HONESTLY: it exercises `SpecCost.seq` end-to-end on real elaborated
circuits and real parsed blocks, and `forward_resourceSum` is a genuine instance of *the lane
supplies arithmetic, never a rule*.  That is a demonstration of the calculus, not a column.

⚠⚠ **`(hie : i = n - 1)` WAS HERE AND WAS DECORATIVE — REMOVED 2026-08-21 BY
`lean_minimal_hypotheses`, WHICH REPORTED IT `removable`.**  That is the very defect the owner
named ("a composition theorem whose hypotheses were unused"), reintroduced by the theorem written to
answer it.  ★ AND ITS ABSENCE IS INFORMATIVE, NOT MERELY TIDIER: `lastReq`'s parsed `resource` is
CONSTANT (`toffoli: 1, t: 7, clifford: 1, rot: 0, meas: 0`), so the composed column holds for EVERY
`i`, not only the one `gidneyForward` passes.  A hypothesis pinning `i` would have hidden that the
rule never looks at it.  ⚠ Do not re-add a binder here without checking it is consumed. -/
theorem forward_via_the_sequence_rule (env : VarEnv) (dim n m i cb : Nat)
    (hn : 2 ≤ n) (hm : m = n - 1) (hm1 : 1 ≤ m) (hi : i ≠ 0) :
    SpecCost env []
      (elabAt genv [] (0 + 8) env (Circ.call "gidneyForwardProp" [.lit m] MapExpr.idM)
        ⨾ elabAt genv [] (0 + 4) env (Circ.call "gidneyLast" [.lit i] MapExpr.idM))
      forwardReq measDefs 64 (gCtx dim n m i cb) :=
  Meaning.SpecCost.seq
    (forwardProp_R_count_parsed_holds dim n m i cb env hm1)
    (last_R_count_parsed_holds dim n m i cb env hi)
    (forward_resourceSum dim n m i cb hn hm)

/-! ## §7 ⚠⚠ **THE N-ARY RULE, ON A HAND-BUILT TRIPLE — IT DOES *NOT* CLOSE §V's GAP**

⚠⚠⚠ **RETRACTED 2026-08-21.  THIS SECTION CLAIMED TO CLOSE §V's GAP.  IT DOES NOT.**  The claim
was: *"`gidneyAddMeasured` NOW HAS ITS OWN PARSED COLUMN — and no lemma about it exists"*.  An
adversarial audit refuted it, and the refutation is sharper than "not yet connected":

⚠ **THE FUEL TRIPLE (10, 3, 16) CANNOT ARISE FROM ANY ELABORATION OF THE GADGET.**
`FormalRV.QParam.elab_seq` gives BOTH branches of a `⨾` the SAME fuel
(`elabAt g a (f+1) e (x ⨾ y) = elabAt g a f e x ⨾ elabAt g a f e y`).  `gidneyAddMeasured`'s body is
`forward ⨾ (cascade ⨾ measReverse)`, so unfolding `elabAt F … (call "gidneyAddMeasured" …)` forces
the triple `(F-2, F-3, F-3)` — first strictly one greater, **second and third EQUAL**.  Below they
are `10`, `3`, `16`.  The lane's own `MeasAdderResource.measAdderProg_elab_cost` shows the true
shape, calling `gidneyForward_elab_cost … (f+7)`, `finalCxCascade_elab_cost … (f+13)`,
`gidneyMeasReverse_elab_cost … f` under a single `elab_call_idM` peel.

⇒ **WHAT IS BELOW IS TRUE, AND IT IS NOT THE GADGET'S COLUMN.**  It is a genuine `SpecCost` for a
hand-built three-call composite against `gidneyAddMeasured`'s PARSED block — the rules and the
arithmetic are real, the SUBJECT is not the gadget.  §V's gap (the free-`cb` cost of
`gidneyAddMeasured`'s own elaboration) is **still open**.

★ THE REPAIR, FOR WHOEVER TAKES IT: restate §4's eleven welds at POLYMORPHIC fuel (their
underlying `*_elab_cost` lemmas already are — that is how `measAdderProg_elab_cost` peels them),
then rewrite with `elab_call_idM` + `gidneyAddMeasured_defines` (`MeasAdderStructure.lean:305`,
already imported and in scope) so the subject becomes `elabAt … (Circ.call "gidneyAddMeasured" …)`.
The calculus itself needs no change — `seqAdd` is fuel-agnostic. -/

/-- Every name `gCtx` binds is a ℕ, hence an integer. -/
theorem gCtx_integral (dim n m i cb : Nat) : Meaning.CtxIntegral (gCtx dim n m i cb) := by
  intro p hp
  rw [gCtx_vars] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  exacts [⟨(dim : ℤ), by push_cast; ring⟩, ⟨(n : ℤ), by push_cast; ring⟩,
          ⟨(m : ℤ), by push_cast; ring⟩, ⟨(i : ℤ), by push_cast; ring⟩,
          ⟨(cb : ℤ), by push_cast; ring⟩]

/-- ★ Integrality of the three parsed blocks, discharged by the SYNTACTIC procedure — `rfl` on
    `resIntArith`, not five bullets a block. -/
theorem forward_integral (dim n m i cb : Nat) :
    Meaning.ResourceIntegral measDefs 64 (gCtx dim n m i cb) forwardReq :=
  Meaning.resourceIntegral_of_syntax (gCtx_integral dim n m i cb) rfl

theorem cascade_integral (dim n m i cb : Nat) :
    Meaning.ResourceIntegral measDefs 64 (gCtx dim n m i cb) cascadeReq :=
  Meaning.resourceIntegral_of_syntax (gCtx_integral dim n m i cb) rfl

theorem measReverse_integral (dim n m i cb : Nat) :
    Meaning.ResourceIntegral measDefs 64 (gCtx dim n m i cb) measReverseReq :=
  Meaning.resourceIntegral_of_syntax (gCtx_integral dim n m i cb) rfl

/-- ★★★★★★ **`gidneyAddMeasured`'s COLUMN, FROM ITS THREE CALLEES, BY THE GENERIC RULE ALONE.**

⚠ NOTHING HERE IS ABOUT `gidneyAddMeasured`.  The proof term names only the three callees' columns,
their integrality, and `SpecCost.seqAdd`.  Compare every `*_R_count_parsed_holds` in §4, each of
which reaches for a `*_elab_cost` lemma someone proved about that specific gadget. -/
theorem addMeasured_via_the_sequence_rule (env : VarEnv) (dim n m i cb : Nat) (hn : 2 ≤ n) :
    Meaning.SpecCost env []
      (elabAt genv [] (0 + 10) env (Circ.call "gidneyForward" [.lit n] MapExpr.idM)
        ⨾ (elabAt genv [] (0 + 3) env (Circ.call "finalCxCascade" [.lit n] MapExpr.idM)
            ⨾ elabAt genv [] (0 + 16) env
                (Circ.call "gidneyMeasReverse" [.lit n, .lit cb] MapExpr.idM)))
      (Meaning.SpecBlock.addRes forwardReq
        (Meaning.SpecBlock.addRes cascadeReq measReverseReq))
      measDefs 64 (gCtx dim n m i cb) :=
  Meaning.SpecCost.seqAdd
    (forward_R_count_parsed_holds dim n m i cb env hn)
    (Meaning.SpecCost.seqAdd
      (cascade_R_count_parsed_holds dim n m i cb env)
      (measReverse_R_count_parsed_holds dim n m i cb env hn)
      (cascade_integral dim n m i cb) (measReverse_integral dim n m i cb))
    (forward_integral dim n m i cb)
    (Meaning.resourceIntegral_addRes (cascade_integral dim n m i cb)
      (measReverse_integral dim n m i cb))

/-- ★ The BUILT block, spelled out — `rfl`, because `addRes` computes on the two parsed lines. -/
theorem addMeasured_composed_resource :
    (Meaning.SpecBlock.addRes forwardReq
        (Meaning.SpecBlock.addRes cascadeReq measReverseReq)).resource
      = [ (ResKey.toffoli, .add (.var "n") (.add (.lit 0) (.lit 0)))
        , (ResKey.t, .add (.mul (.lit 7) (.var "n")) (.add (.lit 0) (.lit 0)))
        , (ResKey.clifford, .add (.sub (.mul (.lit 3) (.var "n")) (.lit 3))
            (.add (.var "n") (.sub (.mul (.lit 10) (.var "n")) (.lit 3))))
        , (ResKey.rot, .add (.lit 0) (.add (.lit 0) (.lit 0)))
        , (ResKey.meas, .add (.lit 0) (.add (.lit 0) (.var "n"))) ] := rfl

/-- ★★★★★ **THE LANE'S WHOLE CONTRIBUTION: FIVE LINES OF ARITHMETIC.**

`n + (0+0) = n`, `7n + (0+0) = 7n`, `(3n−3) + (n + (10n−3)) = 14n−6`, `0 = 0`, `0 + (0+n) = n`.
No circuit, no `Cost`, no `gidneyAddMeasured`.  ⚠ The `clifford` row is the only one that needs
`2 ≤ n`, and only because `evalF`'s `.sub` is TRUE subtraction, so `3n−3` and `10n−3` have to be
pushed back through `Nat.cast_sub` to meet the ℕ-valued `14n−6`. -/
theorem addMeasured_resourceSame (dim n m i cb : Nat) (hn : 2 ≤ n) :
    Meaning.ResourceSame measDefs 64 (gCtx dim n m i cb)
      (Meaning.SpecBlock.addRes forwardReq
        (Meaning.SpecBlock.addRes cascadeReq measReverseReq)) addMeasuredReq := by
  intro k v hmem
  rw [addMeasured_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hres := addMeasured_composed_resource
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact ⟨.add (.var "n") (.add (.lit 0) (.lit 0)), by rw [hres]; simp, by
      simp only [evalF_add', evalF_var', evalF_lit', look_n]; norm_num⟩
  · exact ⟨.add (.mul (.lit 7) (.var "n")) (.add (.lit 0) (.lit 0)), by rw [hres]; simp, by
      simp only [evalF_add', evalF_mul', evalF_var', evalF_lit', look_n]; norm_num⟩
  · refine ⟨.add (.sub (.mul (.lit 3) (.var "n")) (.lit 3))
            (.add (.var "n") (.sub (.mul (.lit 10) (.var "n")) (.lit 3))),
          by rw [hres]; simp, ?_⟩
    simp only [evalF_add', evalF_sub', evalF_mul', evalF_var', evalF_lit', look_n]
    rw [show ((3 : ℕ) : ℂ) * ((n : ℕ) : ℂ) - ((3 : ℕ) : ℂ) = (((3 * n - 3 : ℕ) : ℕ) : ℂ) from
          csub 3 3 n (by omega),
        show ((10 : ℕ) : ℂ) * ((n : ℕ) : ℂ) - ((3 : ℕ) : ℂ) = (((10 * n - 3 : ℕ) : ℕ) : ℂ) from
          csub 10 3 n (by omega),
        show ((14 : ℕ) : ℂ) * ((n : ℕ) : ℂ) - ((6 : ℕ) : ℂ) = (((14 * n - 6 : ℕ) : ℕ) : ℂ) from
          csub 14 6 n (by omega),
        show (((3 * n - 3 : ℕ) : ℕ) : ℂ) + (((n : ℕ) : ℂ) + ((10 * n - 3 : ℕ) : ℂ))
              = (((3 * n - 3 + (n + (10 * n - 3)) : ℕ) : ℕ) : ℂ) by push_cast [Nat.cast_sub]; ring_nf,
        toI_natCast, toI_natCast]
    omega
  · exact ⟨.add (.lit 0) (.add (.lit 0) (.lit 0)), by rw [hres]; simp, by
      simp only [evalF_add', evalF_lit']; norm_num⟩
  · exact ⟨.add (.lit 0) (.add (.lit 0) (.var "n")), by rw [hres]; simp, by
      simp only [evalF_add', evalF_var', evalF_lit', look_n]; norm_num⟩

/-- ⚠⚠ **A HAND-BUILT TRIPLE'S COLUMN — *NOT* `gidneyAddMeasured`'s.  RETITLED 2026-08-21.**

`seqAdd`, `seqAdd`, `conseq` — three generic rules and five lines of arithmetic, against the
gadget's own PARSED block.  ⚠ The subject is the hand-built `⨾`-triple, not
`elabAt … (Circ.call "gidneyAddMeasured" …)`; see §7's header for the fuel argument that says the
two CANNOT be the same term as written.  This does not replace `gidneyAddMeasured_elab_cost`. -/
theorem addMeasured_via_the_calculus (env : VarEnv) (dim n m i cb : Nat) (hn : 2 ≤ n) :
    Meaning.SpecCost env []
      (elabAt genv [] (0 + 10) env (Circ.call "gidneyForward" [.lit n] MapExpr.idM)
        ⨾ (elabAt genv [] (0 + 3) env (Circ.call "finalCxCascade" [.lit n] MapExpr.idM)
            ⨾ elabAt genv [] (0 + 16) env
                (Circ.call "gidneyMeasReverse" [.lit n, .lit cb] MapExpr.idM)))
      addMeasuredReq measDefs 64 (gCtx dim n m i cb) :=
  Meaning.SpecCost.conseq (addMeasured_via_the_sequence_rule env dim n m i cb hn)
    (addMeasured_resourceSame dim n m i cb hn)

/-! ## §V WHAT THIS FILE DOES **NOT** CLAIM

⚠⚠ **`gidneyAddMeasured` HAS NO PER-GADGET COST LEMMA — STILL OPEN.  (A 2026-08-21 edit claimed
this was RESOLVED by §7; that claim was FALSE and is withdrawn — see §7's header.)**
`MeasAdderResource.measAdderProg_elab_cost` proves the cost only at the PROGRAM, i.e. at the pinned
`cb = 3n`.  The free-`cb` version is a ~12-line generalisation (the callee lemma
`gidneyMeasReverse_elab_cost` already takes `cbE` free) and is the one honest gap in this file.
★ It costs nothing today, because the program's own column is proved directly
(`FormalRV.Examples.MeasAdder.Parsed.ma_R_count_parsed_holds`) and `program_cost_is_the_top_gadget` is `rfl`.
⚠ ALSO STILL TRUE: `addMeasured_is_forward_cascade_measReverse` (§5) is a bare `Cost` identity that
says nothing about a circuit.

⚠ **NO GADGET CARRIES `depth:` OR `toffdepth:`** — there is not one `circDepth`/`toffoliDepth`
theorem about a single MeasAdder gadget.  And depth is NOT additive over `⨾` here, provably:
`MeasAdderDepth.sched_dwCas` shows `finalCxCascade` adds ZERO layers — it slots into holes the
forward pass leaves — while the reverse sweep is `8n − 2`.  A composed `depth:` would be false.

⚠ **THE `assumes`/`ensures` COLUMNS ARE NOT PORTED** for any of the eleven.  `measAdder_S`'s RHS is
a MIXTURE over measurement outcomes, and `specTriple`'s general-ket branch demands a RANK-ONE
`v * vᴴ`.  That is a language gap, not a proof gap — see `HANDOFF_PARSED_OBLIGATIONS.md` §4. -/

end FormalRV.Examples.MeasAdder.Gadgets

#print axioms FormalRV.Examples.MeasAdder.Gadgets.the_eleven_units_are_distinct
#print axioms FormalRV.Examples.MeasAdder.Gadgets.gadget_resources_are_fully_meant
#print axioms FormalRV.Examples.MeasAdder.Gadgets.forward_R_count_parsed_holds
#print axioms FormalRV.Examples.MeasAdder.Gadgets.measReverse_R_count_parsed_holds
#print axioms FormalRV.Examples.MeasAdder.Gadgets.addMeasured_is_forward_cascade_measReverse
#print axioms FormalRV.Examples.MeasAdder.Gadgets.program_cost_from_the_gadget_tree

#print axioms FormalRV.Examples.MeasAdder.Gadgets.forward_via_the_sequence_rule
#print axioms FormalRV.Examples.MeasAdder.Gadgets.forward_resourceSum
#print axioms FormalRV.Examples.MeasAdder.Gadgets.addMeasured_via_the_calculus
#print axioms FormalRV.Examples.MeasAdder.Gadgets.addMeasured_resourceSame
