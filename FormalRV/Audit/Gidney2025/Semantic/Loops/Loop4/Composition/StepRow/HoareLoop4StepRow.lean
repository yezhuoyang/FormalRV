import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4FramedExit
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupRow

/-!
# Framed gLoop4Step row from the table laws and callee rows

This module proves the framed `gLoop4Step` row: from the `requires`' table laws and the parsed callee rows,
the lowered step meets the framed spec at every binding of the prime index and every amplitude family.
`StepCallees` collects the parsed callee rows, `row_block` is the framed row over every prime index and
amplitude family, `callees_at` supplies each callee from its proved parsed row, and `source_row_closed` is the
framed source row with no callee premise.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open HoareDlogTables (Tables)

open ResourceProof (gL4StepReq gL4Req)

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq gL4StepReq)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4Admission (stepSize)
open HoareLoop4StepChannel (VentLaw)
open HoareLoop4StepCoherent (lab0)
open HoareLoop4LawNumeric (bind_values)
open scoped BigOperators ComplexOrder

/-- The requires' table laws, read numerically at the row's values. -/
theorem tables_of_requires (F : Nat) (cc : Ctx) (T : Tables) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cc.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (hT : T.At cc)
    (hr : SProp'.holds gDefs (fuel F v) cc gL4StepReq.requires) :
    Layout v ∧
    (∀ addr < 2 ^ v "w4", anf1 v aenv addr =
      encoded v (HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i") (v "j") addr)) ∧
    (∀ addr < 2 ^ v "w4", table2 v aenv addr = 2 ^ (v "f" + 1) - (v "trunc" -
      (v "trunc" - HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i") (v "j") addr) %
        v "trunc")) ∧
    VentLaw v (arrAt aenv "Tanf") tb (v "tOff") ∧
    VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ v "w4") := by
  have hg := guard_of_requires F cc v hvR hr
  have hL := layout v hg
  have hfuel : fuel F v - 1 + 1 = fuel F v := by unfold fuel; omega
  have hlaw : SProp'.holds gDefs (fuel F v) cc HoareLoop4Admission.stepLaw := by
    rw [HoareLoop4Admission.step_requires_split] at hr
    exact hr.1
  rw [HoareLoop4LawNumeric.step_shape] at hlaw
  have ncmp := (HoareLoop4LawNumeric.lookup_iff F cc v hvR false true (arrAt aenv "Tanf") htR
    T hT hL.trunc_ge hL.trunc_le).mp hlaw.2.2
  have nvent := (HoareLoop4LawNumeric.vent_iff (fuel F v - 1) cc v hvR false (arrAt aenv "Tanf")
    tb htR hbR).mp (by rw [hfuel]; exact hlaw.2.1)
  refine ⟨hL, fun addr ha ↦ law_numeric F cc v hvR hr _ htR T hT addr ha, fun addr ha ↦ ?_, ?_, ?_⟩
  · have e := ncmp addr ha
    simpa [HoareLoop4LawNumeric.offset, table2] using! e
  · intro b hb lo hlo hi hhi
    have e := nvent 0 (by norm_num) b hb lo hlo hi hhi
    simpa [HoareLoop4LawNumeric.offset, half, rest] using! e
  · intro b hb lo hlo hi hhi
    have e := nvent 1 (by norm_num) b hb lo hlo hi hhi
    simpa [HoareLoop4LawNumeric.offset, half, rest] using! e

/-- The framed row at one context, from the parsed callee rows. -/
theorem row_blockAt (F Fc : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cc.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cc)
    (hr : SProp'.holds gDefs (fuel F v) cc gL4StepReq.requires)
    (c : Ctx) (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel Fc (HoareLoop4LookupContract.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
      (v "dim") (lookup1Cmd v aenv))
    (subRow : underBinders gDefs Fc HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs Fc cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs Fc cc (v "dim") (subCmd v)))
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "f" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows Fc (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel Fc (HoareLoop4ComparisonLookup.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)) (v "dim")
      (lookup2Cmd v aenv))
    (cmpRow : underBinders gDefs (Fc + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (Fc + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (Fc + 1) cc (v "dim") (cmpCmd v)))
    (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (Fc + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) :
    BlockAt gL4StepReq gDefs (fuel F v) cc (v "dim") (command v aenv tb) := by
  obtain ⟨hL, hfirst, hsecond, hA, hB⟩ := tables_of_requires F cc T v aenv tb hvR htR hbR hT hr
  have hBd : ∀ w ∈ stepBand v, w < v "dim" := fun w hw ↦ by
    have := (mem_stepBand v w).mp hw; have := hL.band_dim; omega
  intro ρ hρ
  rw [framed_assumes] at hρ
  rw [framed_ensures]
  change satisfiesKetStab gDefs _ cc _ inKet ρ at hρ
  change satisfiesKetStab gDefs _ cc _ outKet (c_eval (command v aenv tb) ρ)
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (in_rest _ cc v hvR hL), in_vector _ cc v hvR hL,
    ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [show restWires (v "dim") (Ket.wires gDefs (fuel F v) cc outKet) = stepBand v from
    out_rest _ cc v hvR hL, out_vector F cc T v hvR hT hL, ← superOf_eq_ket, hρ]
  have prem (p : HoareLoop4Family.Index) (hp : p ∈ rowIdx v) :=
    family_premises v hL p ((mem_rowIdx v p).mp hp).2.2
  have hstep := step_whole Fc c v hL hv aenv ht (rowIdx v) (rowAmp cc v) (famLab v)
    (fun p hp ↦ (prem p hp).1) (fun p hp ↦ (prem p hp).2.1) (fun p hp ↦ (prem p hp).2.2.1)
    lookupRow subRow (fun p hp ↦ (prem p hp).2.2.2.1) cAB hcAB hrAB callees lookupRow2 cmpRow
    mxRow2 tb htb cc hvR hbR hA hB
    (fun A ↦ (v "trunc" - HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i") (v "j") A) %
      v "trunc")
    (fun A hA ↦ hfirst A hA) (fun A hA ↦ hsecond A hA)
    (fun A _ ↦ Nat.mod_lt _ hL.trunc_pos) (fun p hp ↦ (prem p hp).2.2.2.2)
    (fun p ↦ lab0 v (fun q ↦ p.1.testBit q) p.2.2 p.2.1) (fun p _ ↦ rfl) (q0 v)
  dsimp only at hstep ⊢
  rw [hstep]
  have lin {τ : Type} (Tn : Finset τ) (X : τ → DensityMat (v "dim")) :
      forgetRest (v "dim") (stepBand v) (∑ t ∈ Tn, X t) =
        ∑ t ∈ Tn, forgetRest (v "dim") (stepBand v) (X t) :=
    c_eval_finset_sum _ _ _
  unfold superOf
  simp only [lin, forgetRest_smul]
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun x' hx' ↦ ?_))
  congr 1
  have hxl := prem x hx
  have hxl' := prem x' hx'
  apply HoareUnloop3StepCells.forgetRest_outerOf_congr _ hBd
  · intro w hw hwB
    exact out_label T v hL aenv hfirst x hx w hw (by
      by_contra hc; push Not at hc; exact hwB ((mem_stepBand v w).mpr hc))
  · intro w hw hwB
    exact out_label T v hL aenv hfirst x' hx' w hw (by
      by_contra hc; push Not at hc; exact hwB ((mem_stepBand v w).mpr hc))
  · intro w hw
    exact band_agree v hL aenv (q0 v) _ _ hxl.1 hxl.2.1 hxl.2.2.1
      (fun q hq ↦ hxl.2.2.2.1 q (by simp only [List.mem_append] at hq ⊢; tauto))
      hxl'.1 hxl'.2.1 hxl'.2.2.1
      (fun q hq ↦ hxl'.2.2.2.1 q (by simp only [List.mem_append] at hq ⊢; tauto)) w hw
  · intro w hw
    have hb := (mem_stepBand v w).mp hw
    rw [HoareLoop4StepCoherent.lab0_rec v _ _ _ hL w hb,
      HoareLoop4StepCoherent.lab0_rec v _ _ _ hL w hb]

/-- The parsed callee rows the step consumes, at one binding of the row's values. -/
structure StepCallees (Fc : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) where
  hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v)
  ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)
  lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel Fc (HoareLoop4LookupContract.values v))
    (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
    (v "dim") (lookup1Cmd v aenv)
  subRow : underBinders gDefs Fc HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs Fc cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs Fc cc (v "dim") (subCmd v))
  cAB : Ctx
  hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ)
  hrAB : cAB.recBase = 3 * (v "f" + 2)
  callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows Fc (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val)
  lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel Fc (HoareLoop4ComparisonLookup.values v))
    (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)) (v "dim")
    (lookup2Cmd v aenv)
  cmpRow : underBinders gDefs (Fc + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (Fc + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (Fc + 1) cc (v "dim") (cmpCmd v))
  mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (Fc + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v)
  htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)

/-- The framed row over every prime index and amplitude family. -/
theorem row_block (F Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cRow) (c : Ctx)
    (K : ∀ i, StepCallees Fc c (Symbolic.Env.update v "i" i) aenv tb) :
    Block gL4StepReq gDefs (fuel F v) cRow (v "dim") (command v aenv tb) := by
  unfold Block
  rw [HoareLoop4Window.source_binders]
  intro i _ α hr
  have hv' := bind_values cRow v hvR "i" i
  have k := K i
  exact row_blockAt F Fc _ (Symbolic.Env.update v "i" i) aenv tb (fun s ↦ hv' s) htR hbR T hT hr c k.hv
    k.ht k.lookupRow k.subRow k.cAB k.hcAB k.hrAB k.callees k.lookupRow2 k.cmpRow k.mxRow2 k.htb

/-! ### Every callee row of the step, from its proved parsed row -/

/-- The row context with the subtraction placement bound; arrays and amplitudes are kept. -/
def calleeCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("bits", (v "f" : ℂ)),
      ("base", (v "accBase" : ℂ)), ("cb", (recordBase v : ℂ))] ++ c.vars }

/-- The add-back placement at one binding of the prime index. -/
def addbackCtx (c : Ctx) (v : String → Nat) (i : Nat) : Ctx :=
  { c.withVar "i" (i : ℂ) with
    vars := (["base", "bits", "p", "cb", "rOff"].map
      (fun n ↦ (n, (addbackValues (Symbolic.Env.update v "i" i) n : ℂ)))) ++
        (c.withVar "i" (i : ℂ)).vars,
    rbase := 3 * (Symbolic.Env.update v "i" i "f" + 2) }

theorem addback_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (i : Nat) :
    ∀ n, (addbackCtx c v i).lookupVar n = (addbackValues (Symbolic.Env.update v "i" i) n : ℂ) := by
  intro n
  by_cases h0 : n = "base"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h1 : n = "bits"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h2 : n = "p"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h3 : n = "cb"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  by_cases h4 : n = "rOff"
  · subst n; simp [addbackCtx, Ctx.lookupVar]
  have hb := bind_values c v hv "i" i n
  simp only [Ctx.withVar, Ctx.lookupVar] at hb
  simpa [addbackCtx, addbackValues, Ctx.withVar, Ctx.lookupVar, h0, h1, h2, h3, h4,
    Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] using! hb

/-- The step's parsed callee rows at one binding of the prime index, each from its proved
parsed row: both lookups, subtraction, add-back, comparison and second readout. -/
noncomputable def callees_at (Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat)
    (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (i : Nat) :
    StepCallees Fc (calleeCtx cRow v) (Symbolic.Env.update v "i" i) aenv tb := by
  set w := Symbolic.Env.update v "i" i with hw
  set c := calleeCtx cRow v with hc
  have hv : HoareModAddSubCoherent.Values c (w "dim") (w "accBase") (w "f") (recordBase w) := by
    constructor <;> simp [hc, hw, calleeCtx, Ctx.lookupVar, Symbolic.Env.update, recordBase]
  have ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ) := fun k ↦ htR k
  exact
    { hv := hv
      ht := ht
      lookupRow := HoareLookupContract.block Fc
        (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values w))
        (HoareLoop4LookupContract.values w)
        (HoareLookupWriters.argumentCtx_values c _) (arrAt aenv "Tanf") (fun k ↦ ht k)
      subRow := HoareModAddSubCoherent.placed Fc c (w "dim") (w "accBase") (w "f")
        (recordBase w) hv
      cAB := addbackCtx cRow v i
      hcAB := addback_values cRow v hvR i
      hrAB := rfl
      callees := fun _ _ ↦ HoareModAddBackConditional.child_rows Fc _ _
      lookupRow2 := HoareLookupContract.block Fc
        (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values w))
        (HoareLoop4ComparisonLookup.values w)
        (HoareLookupWriters.argumentCtx_values c _) (arrAt aenv "Tanf") (fun k ↦ ht k)
      cmpRow := HoareCompareCoherent.placed Fc (cmpCtx c w) (w "dim") (w "accBase")
        (w "f" + 1) (cmpBase w) (cmp_values c w)
      mxRow2 := ReadoutGraphSemantic.state_rows Fc
        (ReadoutGraphSemantic.absoluteContext c (mxVal w (rec2 w)))
        (ReadoutGraphSemantic.absoluteValues (mxVal w (rec2 w)))
        (ReadoutGraphSemantic.absolute_values c (mxVal w (rec2 w))) rfl
      htb := fun k ↦ hbR k }

/-- The framed `gLoop4Step` source row with no callee premise: at the lowered parsed body,
every callee row discharged by its proved parsed row. -/
theorem source_row_closed (F : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cRow) :
    SourceRow gL4StepReq gDefs (fuel F v) cRow (v "dim") (command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr
    (row_block F F cRow v aenv tb hvR htR hbR T hT (calleeCtx cRow v)
      (fun i ↦ callees_at F cRow v aenv tb hvR htR hbR i))

#verify_clean tables_of_requires
#verify_clean row_blockAt
#verify_clean row_block
#verify_clean addback_values
#verify_clean callees_at
#verify_clean source_row_closed

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
