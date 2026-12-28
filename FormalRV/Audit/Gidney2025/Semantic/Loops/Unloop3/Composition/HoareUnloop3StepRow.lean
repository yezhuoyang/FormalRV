import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepRow.Labels

/-!
# Coherent `gUnloop3Step` source row from the parsed callee rows

This module gives the coherent source row of the third loop's reverse step `gUnloop3Step`: the
parsed writer families (`inWriter`, `outWriter`, `inKet`, `outKet`), their entry and exit basis
labels (`inLabel`, `outLabel`), and the row at the lowered parsed body. `source_row` derives the row
from the parsed callee rows at each binding of the saved reading, `callees_at` supplies the fourteen
callee rows (lookups, subtraction, add-back, comparison, readout and copies) from their proved
parsed rows, and `source_row_closed` states the row with no callee premise.

`HoareUnloop3StepRow.Families` holds the first part of this development.

`HoareUnloop3StepRow.Labels` holds the first part of this development.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open HoareLookupWriters (clearBand clearBand_mem clearBand_notMem)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open ReadoutGraphSupport (Meets)
open HoareLoop4LawNumeric (bind_values)
open scoped BigOperators ComplexOrder

/-! ### The coherent row -/

theorem outLabel_band (v : String → Nat) (m z x y o w : Nat) (h : Layout v)
    (hw : v "cb" ≤ w ∧ w < v "cb" + bandWidth v) : outLabel v m z x y o w = false := by
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have := h.slot_above
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hdr := h.dlog_res
  have hrh := h.res_help
  have ej : 3 * (v "j" + 1) * v "w3" = 3 * (v "j" * v "w3") + 3 * v "w3" := by ring
  have ek : 3 * (v "k" + 1) * v "w3" = 3 * (v "k" * v "w3") + 3 * v "w3" := by ring
  rw [ej] at hdr
  rw [ek] at hrh
  unfold outLabel flag
  generalize v "k" * v "w3" = Q at *
  generalize v "j" * v "w3" = P at *
  rw [wb1_off _ _ _ _ (by omega), cb1_off _ _ _ (by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    cb_off _ _ _ _ _ (fun i _ ↦ by omega), cb_off _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega),
    wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega), wbs_off _ _ _ _ _ _ (fun i _ ↦ by omega)]

theorem famLab_saved (v : String → Nat) (h : Layout v) (p : Member) :
    famLab v p (v "cb" + v "rOff") = (v "m").testBit 0 := by
  have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  rw [famLab, HoareLoop3CoherentCopies.copied_off v _ _ (Or.inr (by omega))]
  exact inLabel_saved v h _ _ _ _ _

/-- The step's borrow indicator on a member is the exit phase's bit. -/
theorem famLab_wIn (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
    (T : Tables v aenv tb) (p : Member) (hp : p ∈ famIdx v) :
    wIn v (fun A ↦ v "modulus" - table2 v aenv A) (famLab v p) =
      bitN (swOf v aenv p) (v "ell") := by
  have hmem := hp
  simp only [famIdx, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨_, hx, hy, hacc⟩ := hmem
  have hA : p.2.2.1 + 2 ^ v "w3" * p.2.1 < 2 ^ (2 * v "w3") := by
    rw [two_mul, pow_add]; nlinarith
  have ht2 := T.second_lt _ hA
  have hle := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
  obtain ⟨hb, _⟩ := HoareModAddBackChain.encoded_correction_le (v "ell") (v "modulus")
    p.2.2.2 (v "modulus" - table2 v aenv (p.2.2.1 + 2 ^ v "w3" * p.2.1)) T.mod_le hacc
    (by omega)
  unfold wIn swOf bitN
  rw [famLab_accW v h p, famLab_addrW v h p hx hy,
    Nat.mod_eq_of_lt (show p.2.2.2 < 2 ^ (v "ell" + 1) by have := T.mod_le; omega),
    T.first _ hA, hb]
  by_cases hlt : p.2.2.2 < v "modulus" - table2 v aenv (p.2.2.1 + 2 ^ v "w3" * p.2.1) <;>
    simp [hlt]

/-- The coherent reverse-step row at one saved reading, from the parsed callee rows. -/
theorem stepRow_blockAt (F Fc : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cc.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (hm2 : v "m" < 2)
    (hr : SProp'.holds gDefs (rowFuel F v) cc ResourceProof.gU3SReq.requires)
    (c : Ctx) (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel Fc (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs Fc HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs Fc cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs Fc cc (v "dim") (subCmd v)))
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows Fc (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel Fc (lookup2Values v))
      (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
      (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
    (cmpRow : underBinders gDefs (Fc + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (Fc + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (Fc + 1) cc (v "dim") (cmpCmd v)))
    (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (Fc + 2)
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
    (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (Fc + (v "w3" + 1))
      (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
      (HoareCascadeContract.command (HoareLoop3CopyContract.values v high))) :
    BlockAt ResourceProof.gU3SReq gDefs (rowFuel F v) cc (v "dim") (strictStep v aenv tb) := by
  obtain ⟨hL, T⟩ := tables_of_requires F cc v aenv tb hvR htR hbR hr
  have hp2 : 2 ≤ v "modulus" := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ _ _ _ (hvR "modulus")) hr.2.2.1
  have hell : 1 ≤ v "ell" := by have := hL.ell2; omega
  have hBd : ∀ w ∈ stepBand v, w < v "dim" := fun w hw ↦ by
    have := (mem_stepBand v w).mp hw; have := hL.band_top; have := hL.rec_dim; omega
  intro ρ hρ
  rw [stepRow_assumes] at hρ
  rw [stepRow_ensures]
  change satisfiesKetStab gDefs _ cc _ inKet ρ at hρ
  change satisfiesKetStab gDefs _ cc _ outKet (c_eval (strictStep v aenv tb) ρ)
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (in_names _ cc v hvR (by omega)),
    in_vector _ cc v hvR, ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [show restWires (v "dim") (Ket.wires gDefs (rowFuel F v) cc outKet) = stepBand v from
    out_rest _ cc v hvR hL (by omega), out_vector F cc v aenv hvR htR hell, ← superOf_eq_ket, hρ]
  have prem (p : Member) (hp : p ∈ famIdx v) := by
    have hmem := hp
    simp only [famIdx, Finset.mem_product, Finset.mem_range] at hmem
    exact family_premises v hL p hmem.2.2.2 T.mod_le
  let q0 : R15 v := Sum.inr (⟨0, Nat.two_pow_pos _⟩, ⟨0, by norm_num⟩)
  have hstep := step_whole Fc c v hL hv aenv ht (famIdx v)
    (fun p ↦ cc.lookupAmp "α" (famEnc v p)) (famLab v) (fun _ ↦ 0)
    (fun p hp ↦ (prem p hp).1) (fun p hp ↦ (prem p hp).2.1) (fun p hp ↦ (prem p hp).2.2.1)
    lookupRow subRow (fun p hp ↦ (prem p hp).2.2.2.1) cAB hcAB hrAB callees lookupRow2 cmpRow
    mxRow2 tb htb copyRows T.ventA T.ventB (fun p ↦ inLabel v (v "m") p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p _ ↦ rfl) (fun _ ↦ rfl) (fun A ↦ v "modulus" - table2 v aenv A)
    (fun A hA ↦ T.first A hA) (fun A hA ↦ by have := T.second_lt A hA; omega)
    T.mod_le (fun A hA ↦ by omega) (fun p hp ↦ (prem p hp).2.2.2.2) q0
  dsimp only at hstep ⊢
  rw [hstep]
  have lin {τ : Type} (Tn : Finset τ) (X : τ → DensityMat (v "dim")) :
      forgetRest (v "dim") (stepBand v) (∑ t ∈ Tn, X t) =
        ∑ t ∈ Tn, forgetRest (v "dim") (stepBand v) (X t) :=
    c_eval_finset_sum _ _ _
  unfold superOf
  simp only [lin, forgetRest_smul]
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun x' hx' ↦ ?_))
  simp only [famLab_saved v hL x, famLab_saved v hL x', famLab_wIn v hL aenv tb T x hx,
    famLab_wIn v hL aenv tb T x' hx', ↓reduceIte, one_mul]
  congr 1
  · have hb : (if (v "m").testBit 0 = true then (1 : Nat) else 0) = v "m" := by
      interval_cases hmv : v "m" <;> simp
    simp only [hb]
    simp only [star_mul', star_pow, star_neg, star_one]
    rw [mul_add, pow_add]
    ring
  · have hxl := (prem x hx)
    have hxl' := (prem x' hx')
    apply forgetRest_outerOf_congr _ hBd
    · intro w hw hwB
      exact out_label v hL aenv tb T x hx q0 w hw (by
        by_contra hc; push Not at hc; exact hwB ((mem_stepBand v w).mpr hc))
    · intro w hw hwB
      exact out_label v hL aenv tb T x' hx' q0 w hw (by
        by_contra hc; push Not at hc; exact hwB ((mem_stepBand v w).mpr hc))
    · intro w hw
      exact band_agree v hL aenv q0 _ _ hxl.1 hxl.2.1 hxl.2.2.1
        (fun q hq ↦ hxl.2.2.2.1 q (by simp only [List.mem_append] at hq ⊢; tauto))
        hxl'.1 hxl'.2.1 hxl'.2.2.1
        (fun q hq ↦ hxl'.2.2.2.1 q (by simp only [List.mem_append] at hq ⊢; tauto))
        (by rw [famLab_saved v hL x, famLab_saved v hL x']) w hw
    · intro w hw
      rw [outLabel_band v _ _ _ _ _ w hL ((mem_stepBand v w).mp hw),
        outLabel_band v _ _ _ _ _ w hL ((mem_stepBand v w).mp hw)]

/-- The saved-reading binder only rebinds `m`; the step command reads no `m`. -/
theorem strictStep_m (v : String → Nat) (j : Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    strictStep (Symbolic.Env.update v "m" j) aenv tb = strictStep v aenv tb := rfl

/-- The parsed callee rows the step consumes, at one binding of the row's values. -/
structure StepCallees (Fc : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) where
  hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v)
  ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)
  lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel Fc (lookupValues v (v "tOff") (v "cb")))
    (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
    (v "dim") (lookupCmd v aenv (v "tOff") (v "cb"))
  subRow : underBinders gDefs Fc HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs Fc cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs Fc cc (v "dim") (subCmd v))
  cAB : Ctx
  hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ)
  hrAB : cAB.recBase = 3 * (v "ell" + 2)
  callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows Fc (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val)
  lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel Fc (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))
  cmpRow : underBinders gDefs (Fc + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (Fc + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (Fc + 1) cc (v "dim") (cmpCmd v))
  mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (Fc + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v)
  htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)
  copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (Fc + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high))

/-- The coherent reverse-step row, over both saved readings and every amplitude family,
from the parsed callee rows at each binding of the saved reading. -/
theorem stepRow_block (F Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (c : Ctx)
    (K : ∀ j < 2, StepCallees Fc c (Symbolic.Env.update v "m" j) aenv tb) :
    Block ResourceProof.gU3SReq gDefs (rowFuel F v) cRow (v "dim") (strictStep v aenv tb) := by
  unfold Block
  rw [stepRow_binders]
  intro j hj α hr
  simp only [valN_toN (evalF_lit_any gDefs (rowFuel F v) cRow 2)] at hj
  have hj2 : j < 2 := by simpa using! hj
  have hv' := HoareLoop4LawNumeric.bind_values cRow v hvR "m" j
  have k := K j hj2
  exact stepRow_blockAt F Fc _ (Symbolic.Env.update v "m" j) aenv tb (fun s ↦ hv' s) htR hbR
    (by simp [Symbolic.Env.update]; omega) hr c k.hv k.ht k.lookupRow k.subRow k.cAB k.hcAB k.hrAB
    k.callees k.lookupRow2 k.cmpRow k.mxRow2 k.htb k.copyRows

#verify_clean outLabel_band
#verify_clean famLab_saved
#verify_clean famLab_wIn
#verify_clean stepRow_blockAt
#verify_clean strictStep_m
#verify_clean stepRow_block

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells



set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gU3SReq)
open HoareUnloop3StepLowering

/-! ### The row at the parsed call's lowered command -/

/-- The lowered strict source step and the proved command have the same channel. -/
theorem command_eval (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (ρ : DensityMat (v "dim")) :
    c_eval (command v aenv tb) ρ = c_eval (strictStep v aenv tb) ρ := by
  simp only [command, strictStep, step14Cmd, suffixCmd, uncopyCmd, c_eval_useq]

/-- A parsed row holds for a command with the same channel as one it holds for. -/
theorem block_of_eval_eq {bl : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C D : BaseCom dim} (h : ∀ ρ, c_eval C ρ = c_eval D ρ) (hC : Block bl de fuel c dim C) :
    Block bl de fuel c dim D := by
  have he : c_eval C = c_eval D := funext h
  have hf : (fun cc ↦ SProp'.holds de fuel cc bl.requires → BlockAt bl de fuel cc dim C) =
      (fun cc ↦ SProp'.holds de fuel cc bl.requires → BlockAt bl de fuel cc dim D) := by
    funext cc
    simp only [BlockAt, Triple, he]
  unfold Block at hC ⊢
  rwa [hf] at hC

/-- The coherent reverse-step source row, at the lowered parsed body, from the parsed callee
rows at each binding of the saved reading. -/
theorem source_row (F Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (c : Ctx)
    (K : ∀ j < 2, StepCallees Fc c (Symbolic.Env.update v "m" j) aenv tb) :
    SourceRow gU3SReq gDefs (rowFuel F v) cRow (v "dim") (command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr
    (block_of_eval_eq (fun ρ ↦ (command_eval v aenv tb ρ).symm)
      (stepRow_block F Fc cRow v aenv tb hvR htR hbR c K))

#verify_clean command_eval
#verify_clean block_of_eval_eq
#verify_clean source_row

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells



set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gU3SReq)
open HoareUnloop3StepLowering
open HoareLoop4LawNumeric (bind_values)

/-! ### Every callee row of the step, from its proved parsed row -/

/-- The row context with the subtraction placement bound; arrays and amplitudes are kept. -/
def calleeCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("bits", (v "ell" : ℂ)),
      ("base", (v "helpBase" : ℂ)), ("cb", (release v : ℂ))] ++ c.vars }

/-- The add-back placement at one binding of the saved reading. -/
def addbackCtx (c : Ctx) (v : String → Nat) (j : Nat) : Ctx :=
  { c.withVar "m" (j : ℂ) with
    vars := (["base", "bits", "p", "cb", "rOff"].map
      (fun n ↦ (n, (addbackValues (Symbolic.Env.update v "m" j) n : ℂ)))) ++
        (c.withVar "m" (j : ℂ)).vars,
    rbase := 3 * (Symbolic.Env.update v "m" j "ell" + 2) }

theorem addback_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (j : Nat) :
    ∀ n, (addbackCtx c v j).lookupVar n = (addbackValues (Symbolic.Env.update v "m" j) n : ℂ) := by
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
  have hb := bind_values c v hv "m" j n
  simp only [Ctx.withVar, Ctx.lookupVar] at hb
  simpa [addbackCtx, addbackValues, Ctx.withVar, Ctx.lookupVar, h0, h1, h2, h3, h4,
    Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] using hb

/-- The fourteen parsed callee rows of the step at one binding of the saved reading, each from
its proved parsed row: lookups, subtraction, add-back, comparison, readout and copies. -/
noncomputable def callees_at (Fc : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat)
    (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) (j : Nat) :
    StepCallees Fc (calleeCtx cRow v) (Symbolic.Env.update v "m" j) aenv tb := by
  set w := Symbolic.Env.update v "m" j with hw
  set c := calleeCtx cRow v with hc
  have hv : HoareModAddSubCoherent.Values c (w "dim") (w "helpBase") (w "ell") (release w) := by
    constructor <;> simp [hc, hw, calleeCtx, Ctx.lookupVar, Symbolic.Env.update, release]
  have ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ) := fun k ↦ htR k
  exact
    { hv := hv
      ht := ht
      lookupRow := HoareLookupContract.block Fc
        (HoareLookupWriters.argumentCtx c (lookupValues w (w "tOff") (w "cb")))
        (lookupValues w (w "tOff") (w "cb"))
        (HoareLookupWriters.argumentCtx_values c _) (arrAt aenv "Tanf") (fun k ↦ ht k)
      subRow := HoareModAddSubCoherent.placed Fc c (w "dim") (w "helpBase") (w "ell")
        (release w) hv
      cAB := addbackCtx cRow v j
      hcAB := addback_values cRow v hvR j
      hrAB := rfl
      callees := fun _ _ ↦ HoareModAddBackConditional.child_rows Fc _ _
      lookupRow2 := HoareLookupContract.block Fc
        (HoareLookupWriters.argumentCtx c (lookup2Values w)) (lookup2Values w)
        (HoareLookupWriters.argumentCtx_values c _) (arrAt aenv "Tanf") (fun k ↦ ht k)
      cmpRow := HoareCompareCoherent.placed Fc (cmpCtx c w) (w "dim") (w "helpBase")
        (w "ell" + 1) (records w + 3 * w "ell" + 3) (cmp_values c w)
      mxRow2 := ReadoutGraphSemantic.state_rows Fc
        (ReadoutGraphSemantic.absoluteContext c (mxVal w (rec2 w)))
        (ReadoutGraphSemantic.absoluteValues (mxVal w (rec2 w)))
        (ReadoutGraphSemantic.absolute_values c (mxVal w (rec2 w))) rfl
      htb := fun k ↦ hbR k
      copyRows := fun high ↦
        HoareCascadeContract.block Fc c (HoareLoop3CopyContract.values w high) }

/-- The `gUnloop3Step` source row with no callee premise: the coherent reverse-step row at
the lowered parsed body, every callee row discharged by its proved parsed row. -/
theorem source_row_closed (F : Nat) (cRow : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hvR : ∀ s, cRow.lookupVar s = (v s : ℂ))
    (htR : ∀ n, cRow.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hbR : ∀ n, cRow.lookupArr "Tbar" n = (tb n : ℂ)) :
    SourceRow gU3SReq gDefs (rowFuel F v) cRow (v "dim") (command v aenv tb) :=
  source_row F F cRow v aenv tb hvR htR hbR (calleeCtx cRow v)
    (fun j _ ↦ callees_at F cRow v aenv tb hvR htR hbR j)

#verify_clean addback_values
#verify_clean callees_at
#verify_clean source_row_closed

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
