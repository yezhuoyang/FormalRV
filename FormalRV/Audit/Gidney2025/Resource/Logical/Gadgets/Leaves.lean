import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings

/-!
# Gidney 2025 resource lane: the five leaf columns, welded

This module proves the resource columns of the five Gidney 2025 leaf gadgets `cxCascade`, `scatterBand`,
`mxDescending`, `mzDescending` and `ventCorrectAt`. §5 is the spec half (`*_R_count_parsed`: the parsed
`resource` block holds of the cost). §6 welds it to the elaborated call: `*_defines` pins against
`gGadgets`, the pricing lemmas `*_elab_cost`, the columns `*_R_count_parsed_holds`, anti-vacuity witnesses
at a nonzero point (`*_column_is_satisfiable`), the control that `Circ.cost?` refuses an un-inlined call
(`*_unelaborated_call_refuses_to_price`) and a second control, `mx_and_mz_do_not_cost_the_same`. §7 notes
that the `resource` lines are worst-case bounds. `specCostOK` is not conditioned on `requires`, so the
anti-vacuity witnesses stay beside their columns.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §5 The spec half — the parsed `resource` block holds of the cost -/

/-- **`cxCascade`'s `resource` COLUMN HOLDS.**  Six keys; `ops` is `specCostOK`-`True`. -/
theorem cxCascade_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gCxCascadeReq gDefs 64 (gCtx dim n maskBits W width) (cxCascadeCost n) := by
  intro key val hmem
  rw [cxCascade_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, cxCascadeCost])
  · trivial   -- ops : not constrained by `specCostOK`

/-- **`scatterBand`'s `resource` COLUMN HOLDS.**  Nine keys; four are `True`. -/
theorem scatterBand_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gScatterBandReq gDefs 64 (gCtx dim n maskBits W width)
      (scatterBandCost maskBits) := by
  intro key val hmem
  rw [scatterBand_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
    ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := maskBits)
      (by simp only [evalF_var', look_maskBits, scatterBandCost])
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

/-- **`mxDescending`'s `resource` COLUMN HOLDS** — the first MEASURING column in this lane,
    so `meas` carries content rather than being a `lit 0` waved through. -/
theorem mxDescending_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gMxDescReq gDefs 64 (gCtx dim n maskBits W width) (mxDescCost W) := by
  intro key val hmem
  rw [mxDescending_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mxDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mxDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mxDescCost])
  · exact toI_of_natCast_eq (m := W) (by simp only [evalF_var', look_W, mxDescCost])
  · refine toI_of_natCast_eq (m := 2 * W) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_W, mxDescCost]; push_cast; ring
  · trivial   -- ops
  · trivial   -- qubits

/-- **`mzDescending`'s `resource` COLUMN HOLDS.**  Same SHAPE as `mxDescending` and a
    DIFFERENT number — `clifford` is `W` here and `2W` there, because this unit has no `H`.  That
    the two are not interchangeable is what stops this section reading as one theorem twice. -/
theorem mzDescending_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gMzDescReq gDefs 64 (gCtx dim n maskBits W width) (mzDescCost W) := by
  intro key val hmem
  rw [mzDescending_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mzDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mzDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mzDescCost])
  · exact toI_of_natCast_eq (m := W) (by simp only [evalF_var', look_W, mzDescCost])
  · exact toI_of_natCast_eq (m := W) (by simp only [evalF_var', look_W, mzDescCost])
  · trivial   -- ops
  · trivial   -- qubits

/-- **`ventCorrectAt`'s `resource` COLUMN HOLDS.**  The deferred-phase vent's correction
    pass: `width` classically-conditioned `Z`s, `rzCost 0 = { cliff := 1 }`. -/
theorem ventCorrectAt_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gVentCorrectReq gDefs 64 (gCtx dim n maskBits W width)
      (ventCorrectCost width) := by
  intro key val hmem
  rw [ventCorrectAt_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := width)
      (by simp only [evalF_var', look_width, ventCorrectCost])
  · trivial   -- ops
  · trivial   -- qubits

/-! ## §6 The weld — the subject is the elaborated call, not a look-alike

`FormalRV.Examples.MeasAdder.Gadgets.lean` §7 is a RETRACTION of a weld whose subject was a HAND-BUILT `⨾`
composite; the refutation turned on FUEL.  So the subject of every `SpecCost` below is literally

    `elabAt gGadgets [] (off + k) env (Circ.call "<name>" [args] m)`

— the parse `gGadgets` (from `Gidney2025.prog`), the gadget's own NAME, and `elabAt`'s own call
rule.  The body is reached by `FormalRV.QParam.elab_call_idM` applied to a `*_defines` pin that is
`rfl` against the parse, so a `.prog` edit that changes a loop moves these lines instead of leaving
them true about a stale circuit.

THE FUEL IS POLYMORPHIC IN `off` — which is what lets these lemmas be fed to `SpecCost.seq` at
whatever a composing caller's own peels leave.  The budget per gadget is FORCED by the body depth:
`call`(1) → `forRange`(1) → the cell.  `cxCascade`/`scatterBand` have a one-node cell (`+3`);
`mzDescending`/`ventCorrectAt` need `seq`/`cif` peels, `mxDescending` one more. -/

open FormalRV.QParam (elabAt)

/-! ### §6a The `*_defines` pins — `rfl` against `gGadgets`

Each body was `#eval`'d off the parse (`scripts/probes/ProbeGidneyResource.lean`) before it was written
down.  **`scatterBand` TAKES NO PARAMETERS** — `maskBits` and `accBase` are FILE-LEVEL params,
free in the body, so they are resolved against the ELABORATION environment, not by substitution.
That is why its pricing lemma below is hypothesised on `(GExpr.var "maskBits").eval eenv aenv` and
not on an argument.  `gadget-body-free-names-are-silently-wrong-circuits` is the memory that says
a free name can also elaborate to `0`; here the caller (`gApproxModexp`) is in scope of the same
file-level params, so the name is bound — but the hypothesis makes that a stated fact, not an
assumption. -/

theorem cxCascade_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "cxCascade" = some d
      ∧ d.params = ["n", "cStride", "cBase", "tStride", "tBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "cBase") (GExpr.mul (.var "cStride") (.var "i")))
                     (GExpr.add (.var "tBase") (GExpr.mul (.var "tStride") (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem scatterBand_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "scatterBand" = some d
      ∧ d.params = []
      ∧ d.body =
          Circ.forRange "b" (.lit 0) (.var "maskBits")
            (Circ.H (GExpr.add (GExpr.add (.var "accBase")
                                          (GExpr.mul (.lit 3) (.var "b"))) (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mxDescending_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "mxDescending" = some d
      ∧ d.params = ["W", "base", "stride", "cb"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "W")
            (Circ.seq
              (Circ.H (GExpr.add (.var "base") (GExpr.mul (.var "stride") (.var "k"))))
              (Circ.seq
                (Circ.measure
                  (GExpr.add (.var "base") (GExpr.mul (.var "stride") (.var "k")))
                  (GExpr.add (.var "cb") (.var "k")))
                (Circ.cif (GExpr.add (.var "cb") (.var "k"))
                  (Circ.X (GExpr.add (.var "base")
                            (GExpr.mul (.var "stride") (.var "k"))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mzDescending_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "mzDescending" = some d
      ∧ d.params = ["W", "base", "stride", "cb"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "W")
            (Circ.seq
              (Circ.measure
                (GExpr.add (.var "base") (GExpr.mul (.var "stride") (.var "k")))
                (GExpr.add (.var "cb") (.var "k")))
              (Circ.cif (GExpr.add (.var "cb") (.var "k"))
                (Circ.X (GExpr.add (.var "base")
                          (GExpr.mul (.var "stride") (.var "k")))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem ventCorrectAt_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "ventCorrectAt" = some d
      ∧ d.params = ["mBase", "stride", "width", "tgtBase", "tgtStride"]
      ∧ d.body =
          Circ.forRange "b" (.lit 0) (.var "width")
            (Circ.cif (GExpr.add (.var "mBase") (GExpr.mul (.var "stride") (.var "b")))
              (Circ.Rz (GExpr.add (.var "tgtBase") (GExpr.mul (.var "tgtStride") (.var "b")))
                       (.lit 0))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §6b The pricing lemmas — on the elaborated call

`eenv` is the ELABORATION environment and `lenv` the one the cost walk reads; they are kept
independent for the same reason `MeasAdderResource.lean` §R2 keeps them so.

Only the TRIP-COUNT argument is constrained.  That is measured content, not laxity:
`Circ.costN?` prices by CONSTRUCTOR and never by wire or slot index, so the placement arguments
cannot move the vector.  A hypothesis pinning them would have hidden that. -/

theorem cxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cStrideE cBaseE tStrideE tBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 3) eenv
        (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m)).costN? 0 lenv aenv
      = some (cxCascadeCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cxCascade_defines
  show (elabAt gGadgets aenv (f + 2 + 1) eenv
    (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind
        [nE, cStrideE, cBaseE, tStrideE, tBaseE] hm, hparams, hbody,
      show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.CX (GExpr.add (.lit (cBaseE.eval eenv aenv))
                            (GExpr.mul (.lit (cStrideE.eval eenv aenv)) (.var "i")))
                 (GExpr.add (.lit (tBaseE.eval eenv aenv))
                            (GExpr.mul (.lit (tStrideE.eval eenv aenv)) (.var "i")))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, cxCascadeCost, Cost.mk.injEq]
  and_intros <;> omega

/-- **NO ARGUMENTS AT ALL.**  `scatterBand` is nullary; its trip count is the FILE-LEVEL param
    `maskBits`, read out of the elaboration environment. -/
theorem scatterBand_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : (GExpr.var "maskBits").eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call "scatterBand" [] m)).costN? 0 lenv aenv
      = some (scatterBandCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := scatterBand_defines
  show (elabAt gGadgets aenv (f + 2 + 1) eenv
    (Circ.call "scatterBand" [] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind [] hm, hparams, hbody,
      show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 1) (("b", (0 : Nat) + k) :: eenv)
        (Circ.H (GExpr.add (GExpr.add (.var "accBase") (GExpr.mul (.lit 3) (.var "b")))
                           (.lit 1))))
      ((GExpr.var "maskBits").eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, scatterBandCost, Cost.mk.injEq]
  and_intros <;> omega

/-- **THE Z-BASIS DESCENDING RELEASE COSTS `{ cliff := W, meas := W }`.**  Per trip:
    `Circ.measure` `{ meas := 1 }` and `Circ.cif` charging its `X` body `{ cliff := 1 }`. -/
theorem mzDescending_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hWE : WE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 6) eenv
        (Circ.call "mzDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv
      = some (mzDescCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mzDescending_defines
  show (elabAt gGadgets aenv (f + 5 + 1) eenv
    (Circ.call "mzDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 5) eenv hfind
        [WE, baseE, strideE, cbE] hm, hparams, hbody, show f + 5 = f + 4 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 4) (("k", (0 : Nat) + k) :: eenv) _)
      (WE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hWE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1, meas := 1 } (fun k => ?_) _) ?_
  · rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
      FormalRV.QParam.elab_X]
    rfl
  · simp only [Option.some_inj, mzDescCost, Cost.mk.injEq]
    and_intros <;> omega

/-- **THE X-BASIS DESCENDING RELEASE COSTS `{ cliff := 2W, meas := W }`** — one more Clifford
    per trip than `mzDescending`, and that one gate is the `H` that makes it an X-basis read. -/
theorem mxDescending_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hWE : WE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 7) eenv
        (Circ.call "mxDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv
      = some (mxDescCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mxDescending_defines
  show (elabAt gGadgets aenv (f + 6 + 1) eenv
    (Circ.call "mxDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 6) eenv hfind
        [WE, baseE, strideE, cbE] hm, hparams, hbody, show f + 6 = f + 5 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 5) (("k", (0 : Nat) + k) :: eenv) _)
      (WE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hWE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 2, meas := 1 } (fun k => ?_) _) ?_
  · rw [show f + 5 = f + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl
  · simp only [Option.some_inj, mxDescCost, Cost.mk.injEq]
    and_intros <;> omega

/-- **THE VENT'S PHASE CORRECTION COSTS `{ cliff := width }`.**  `Circ.Rz _ (.lit 0)` is a `Z`
    — `rzCost 0 = { cliff := 1 }` — under a CLASSICAL `cif`, which adds nothing of its own. -/
theorem ventCorrectAt_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (nv : Nat) (hwE : widthE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 5) eenv
        (Circ.call "ventCorrectAt" [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] m)).costN?
          0 lenv aenv
      = some (ventCorrectCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ventCorrectAt_defines
  show (elabAt gGadgets aenv (f + 4 + 1) eenv
    (Circ.call "ventCorrectAt" [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 4) eenv hfind
        [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] hm, hparams, hbody,
      show f + 4 = f + 3 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 3) (("b", (0 : Nat) + k) :: eenv) _)
      (widthE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hwE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => ?_) _) ?_
  · rw [show f + 3 = f + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_cif, FormalRV.QParam.elab_Rz]
    rfl
  · simp only [Option.some_inj, ventCorrectCost, Cost.mk.injEq]
    and_intros <;> omega

/-! ### §6c The columns, welded

`SpecCost.intro (hprice) (hblock)` — §6b supplies `hprice` about the ELABORATED CALL, §5 supplies
`hblock` about the PARSED BLOCK, and neither is restated. -/

theorem cxCascade_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (nE cStrideE cBaseE tStrideE tBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt gGadgets [] (off + 3) env
        (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m))
      gCxCascadeReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (cxCascade_elab_cost env env off nE cStrideE cBaseE tStrideE tBaseE m hm n hnE)
    (cxCascade_R_count_parsed dim n maskBits W width)

theorem scatterBand_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (m : MapExpr) (hm : m.isId = true)
    (hnE : (GExpr.var "maskBits").eval env [] = maskBits) :
    SpecCost env []
      (elabAt gGadgets [] (off + 3) env (Circ.call "scatterBand" [] m))
      gScatterBandReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (scatterBand_elab_cost env env off m hm maskBits hnE)
    (scatterBand_R_count_parsed dim n maskBits W width)

theorem mxDescending_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hWE : WE.eval env [] = W) :
    SpecCost env []
      (elabAt gGadgets [] (off + 7) env (Circ.call "mxDescending" [WE, baseE, strideE, cbE] m))
      gMxDescReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (mxDescending_elab_cost env env off WE baseE strideE cbE m hm W hWE)
    (mxDescending_R_count_parsed dim n maskBits W width)

theorem mzDescending_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hWE : WE.eval env [] = W) :
    SpecCost env []
      (elabAt gGadgets [] (off + 6) env (Circ.call "mzDescending" [WE, baseE, strideE, cbE] m))
      gMzDescReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (mzDescending_elab_cost env env off WE baseE strideE cbE m hm W hWE)
    (mzDescending_R_count_parsed dim n maskBits W width)

theorem ventCorrectAt_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv)
    (off : Nat) (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) (m : MapExpr)
    (hm : m.isId = true) (hwE : widthE.eval env [] = width) :
    SpecCost env []
      (elabAt gGadgets [] (off + 5) env
        (Circ.call "ventCorrectAt" [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] m))
      gVentCorrectReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (ventCorrectAt_elab_cost env env off mBaseE strideE widthE tgtBaseE tgtStrideE m hm width hwE)
    (ventCorrectAt_R_count_parsed dim n maskBits W width)

/-! ### §6d Anti-vacuity: the hypotheses are satisfiable at a nonzero point

Every theorem in §6c is hypothesised on `hm : m.isId = true` and a trip-count equation.  Had either
been unsatisfiable the five columns would be vacuous with the build green
(`unsatisfiable-hypothesis-passes-every-gate`).  The lines below instantiate them at concrete
NONZERO points, so the welds are known to have an inhabitant and not merely a type. -/

theorem cxCascade_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt gGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "cxCascade" [.var "n", .lit 1, .lit 0, .lit 1, .lit 40] MapExpr.idM))
      gCxCascadeReq gDefs 64 (gCtx 128 5 4 6 7) :=
  cxCascade_R_count_parsed_holds 128 5 4 6 7 [("n", 5)] 0 (.var "n") (.lit 1) (.lit 0)
    (.lit 1) (.lit 40) MapExpr.idM rfl rfl

theorem scatterBand_column_is_satisfiable :
    SpecCost [("maskBits", 4), ("accBase", 32)] []
      (elabAt gGadgets [] (0 + 3) [("maskBits", 4), ("accBase", 32)]
        (Circ.call "scatterBand" [] MapExpr.idM))
      gScatterBandReq gDefs 64 (gCtx 128 5 4 6 7) :=
  scatterBand_R_count_parsed_holds 128 5 4 6 7 [("maskBits", 4), ("accBase", 32)] 0
    MapExpr.idM rfl rfl

theorem mxDescending_column_is_satisfiable :
    SpecCost [("W", 6)] []
      (elabAt gGadgets [] (0 + 7) [("W", 6)]
        (Circ.call "mxDescending" [.var "W", .lit 1, .lit 3, .lit 64] MapExpr.idM))
      gMxDescReq gDefs 64 (gCtx 128 5 4 6 7) :=
  mxDescending_R_count_parsed_holds 128 5 4 6 7 [("W", 6)] 0 (.var "W") (.lit 1) (.lit 3)
    (.lit 64) MapExpr.idM rfl rfl

theorem mzDescending_column_is_satisfiable :
    SpecCost [("W", 6)] []
      (elabAt gGadgets [] (0 + 6) [("W", 6)]
        (Circ.call "mzDescending" [.var "W", .lit 1, .lit 3, .lit 64] MapExpr.idM))
      gMzDescReq gDefs 64 (gCtx 128 5 4 6 7) :=
  mzDescending_R_count_parsed_holds 128 5 4 6 7 [("W", 6)] 0 (.var "W") (.lit 1) (.lit 3)
    (.lit 64) MapExpr.idM rfl rfl

theorem ventCorrectAt_column_is_satisfiable :
    SpecCost [("width", 7)] []
      (elabAt gGadgets [] (0 + 5) [("width", 7)]
        (Circ.call "ventCorrectAt" [.lit 0, .lit 1, .var "width", .lit 64, .lit 1] MapExpr.idM))
      gVentCorrectReq gDefs 64 (gCtx 128 5 4 6 7) :=
  ventCorrectAt_R_count_parsed_holds 128 5 4 6 7 [("width", 7)] 0 (.lit 0) (.lit 1)
    (.var "width") (.lit 64) (.lit 1) MapExpr.idM rfl rfl

/-! ### §6e The negative control — `Circ.cost?` really does refuse an un-inlined call

The header says the `∃` in `SpecCost` is load-bearing because `Circ.cost?` is `none` on a surviving
`.call`.  Here it is CHECKED, on this file's own subject terms.  At fuel `0` the elaborator leaves
the call standing and the cost walk refuses — so §6c's five theorems are evidence that **no `.call`
survives**, not a consequence of the definition being easy to satisfy. -/

theorem cxCascade_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "cxCascade" [.var "n", .lit 1, .lit 0, .lit 1, .lit 40] MapExpr.idM))
      = none := rfl

theorem scatterBand_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [] (elabAt gGadgets [] 0 env (Circ.call "scatterBand" [] MapExpr.idM))
      = none := rfl

theorem mxDescending_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "mxDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM))
      = none := rfl

theorem mzDescending_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "mzDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM))
      = none := rfl

theorem ventCorrectAt_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "ventCorrectAt" [.lit 0, .lit 1, .var "width", .lit 64, .lit 1] MapExpr.idM))
      = none := rfl

/-! ### §6f The second negative control — the five costs are not the same number

`mxDescending` and `mzDescending` differ by exactly the `H`, and `cxCascade`/`scatterBand`
differ from both by having no `meas`.  If the walk were charging by something coarser than the
constructor these would collapse together and every column above would still be green.  Measured,
at `W = 6`, on the elaborated calls themselves. -/

theorem mx_and_mz_do_not_cost_the_same :
    Circ.cost? [("W", 6)] []
        (elabAt gGadgets [] 7 [("W", 6)]
          (Circ.call "mxDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM))
      ≠ Circ.cost? [("W", 6)] []
        (elabAt gGadgets [] 7 [("W", 6)]
          (Circ.call "mzDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM)) := by
  decide

/-! ## §7 The `resource` lines are worst-case bounds

`Circ.costN?` charges a `cif` by its body, so a static count is the branch-taken count, and
`gLoop4Step` declares its `c:` band counting the conditional block's slots unconditionally.  Gidney's
published column is an expectation over 50 % measurement branches (`detailed:242-244`, `:290-292`,
`:316-318`), a different quantity; halving the lines to match it would trade a provable bound for an
average. -/

end FormalRV.Audit.Gidney2025.ResourceProof
