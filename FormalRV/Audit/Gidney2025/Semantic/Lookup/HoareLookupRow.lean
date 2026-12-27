import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupContract
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductRelease
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareLeafContracts
import FormalRV.QParamSpec.Hoare.SourceRows

/-!
# Coherent `lookupPP` row from its callees' rows

This module proves the coherent `lookupPP` source row from its callees' parsed rows (`source_row`,
`block`). The product preparation is the parsed `powerProduct` row at the lookup's values
(`prodContext`), the table is the gadget's own CX loop (`table_channel`), and the release is the parsed
`powerProductRelease` row, whose records the lookup's `ensures` forgets (`row_channel`). No callee body
is read. `parsed_call_contract` applies the row to actual parsed calls at arbitrary evaluated arguments.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLookupContract

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLookupWriters LookupPP
open ResourceProof (gDefs gGadgets)
open TableLoop (tblAll tblAllCom)
open FormalRV.QParamSpec.BasisMeasChain (Frames_fixes)

/-! ### The callee rows' context at the lookup's values -/

/-- the product rows' values: `k` is the lookup's address width -/
def prodValues (v : String → Nat) (n : String) : Nat :=
  if n = "dim" then v "dim" else if n = "k" then v "a" else
  if n = "addrBase" then v "addrBase" else if n = "ppBase" then v "ppBase" else
  if n = "cb" then v "cb" else 0

def prodContext (v : String → Nat) : Ctx :=
  { vars := [("dim", (v "dim" : ℂ)), ("k", (v "a" : ℂ)),
    ("addrBase", (v "addrBase" : ℂ)), ("ppBase", (v "ppBase" : ℂ)), ("cb", (v "cb" : ℂ))] }

theorem prodContext_values (v : String → Nat) :
    ∀ n, (prodContext v).lookupVar n = (prodValues v n : ℂ) := by
  intro n
  by_cases hd : n = "dim"
  · subst n; simp [prodContext, prodValues, Ctx.lookupVar]
  by_cases hk : n = "k"
  · subst n; simp [prodContext, prodValues, Ctx.lookupVar]
  by_cases hab : n = "addrBase"
  · subst n; simp [prodContext, prodValues, Ctx.lookupVar]
  by_cases hpb : n = "ppBase"
  · subst n; simp [prodContext, prodValues, Ctx.lookupVar]
  by_cases hcb : n = "cb"
  · subst n; simp [prodContext, prodValues, Ctx.lookupVar]
  simp [prodContext, prodValues, Ctx.lookupVar, hd, hk, hab, hpb, hcb,
    Ne.symm hd, Ne.symm hk, Ne.symm hab, Ne.symm hpb, Ne.symm hcb]

/-! ### The table stage on a family -/

theorem table_channel {I : Type} (dim tanf_off pp pb st W A : Nat) (tanf : Nat → Nat)
    (hst : 0 < st) (hsep : pb + st * W ≤ pp) (hfit : pp + A ≤ dim)
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) :
    c_eval (tblAllCom dim tanf tanf_off pp pb st W A) (superOf dim S a f) =
      superOf dim S a (fun i ↦ tblAll tanf tanf_off pp pb st W A (f i)) := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [c_eval_smul, HoareLookupCoherent.table_pair dim tanf tanf_off pp pb st W A hst hsep hfit]

/-! ### The lookup's channel, from the two product rows -/

/-- The whole lookup on a family whose address band holds its word and whose product and record
bands are clean: after forgetting any list covering the release records, it is the basis act. -/
theorem row_channel (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (av : ι → Nat)
    (hav : ∀ x ∈ S, av x < 2 ^ v "a")
    (haddr : ∀ x ∈ S, ∀ j < v "a", lab x (v "addrBase" + j) = (av x).testBit j)
    (hzero : ∀ x ∈ S, ∀ j < 2 ^ v "a", lab x (v "ppBase" + j) = false)
    (hrec : ∀ x ∈ S, ∀ j < records v, lab x (v "cb" + j) = false)
    (rs : List Nat) (hrs : ∀ q, v "cb" ≤ q → q < recEnd v → q ∈ rs) :
    forgetRest (v "dim") rs (c_eval (command v tanf) (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") rs (superOf (v "dim") S α (fun x ↦
        lookupPPAct (v "a") (v "W") (v "addrBase") (v "ppBase") (v "posBase") (v "posStride")
          (v "tOff") tanf (lab x))) := by
  have ha := h.address_pos
  have hst := h.stride_pos
  have hpa := h.data_address
  have hap := h.address_product
  have hpc := h.product_records
  have hfit : v "cb" + (2 ^ v "a" - v "a" - 1) ≤ v "dim" := h.records_fit
  let pv := prodValues v
  let pc := prodContext v
  have hv : ∀ n, pc.lookupVar n = (pv n : ℂ) := prodContext_values v
  let mid : ι → Nat → Bool := fun x ↦
    tblAll tanf (v "tOff") (v "ppBase") (v "posBase") (v "posStride") (v "W") (2 ^ v "a")
      (ppAct (v "a") (v "addrBase") (v "ppBase") (lab x))
  have hfix (x : ι) (q : Nat) (hq : v "addrBase" ≤ q) :
      mid x q = ppAct (v "a") (v "addrBase") (v "ppBase") (lab x) q :=
    FixesOn_tblAll (v "addrBase") tanf (v "tOff") (v "ppBase") (v "posBase") (v "posStride")
      (v "W") (2 ^ v "a") hst hpa _ q hq
  have hband (x : ι) (hx : x ∈ S) := ppAct_bands (v "a") (v "addrBase") (v "ppBase") (av x) ha
    hap (lab x) (fun s hs ↦ hzero x hx s hs) (fun j hj ↦ haddr x hx j hj)
  have compute : c_eval (FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh.command (v "dim")
      (v "addrBase") (v "ppBase") (v "a")) (superOf (v "dim") S α lab) =
      superOf (v "dim") S α (fun x ↦ ppAct (v "a") (v "addrBase") (v "ppBase") (lab x)) :=
    HoareProductActionConsume.compute_on_action 0 pc pv hv ha hap (by
      show v "ppBase" + 2 ^ v "a" ≤ v "dim"; omega) S α lab hzero _
      (HoareLeafContracts.powerProduct_block 0 pc pv hv)
  have release := HoareProductActionConsume.release_on_action 0 pc pv hv hap hpc (by
      show v "cb" + (2 ^ v "a" - v "a" - 1) ≤ v "dim"; omega) S α mid
    (fun x hx s hs ↦ by
      show mid x (v "ppBase" + s) = FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto
        (bitWord (fun j ↦ mid x (v "addrBase" + j)) (v "a")) s (v "a")
      have hw : bitWord (fun j ↦ mid x (v "addrBase" + j)) (v "a") = av x := by
        apply (bitWord_eq_iff _ _ _ (hav x hx)).mpr
        intro j hj
        rw [hfix x _ (by omega)]
        exact (hband x hx).2 j hj
      rw [hw, hfix x _ (by omega)]
      exact (hband x hx).1 s hs)
    (fun x hx q hq hq' ↦ by
      change q < v "cb" + (2 ^ v "a" - v "a" - 1) at hq'
      change v "cb" ≤ q at hq
      show mid x q = false
      rw [hfix x q (by omega), Frames_fixes (Frames_ppAct (v "a") (v "addrBase") (v "ppBase")
        ha hap) (lab x) q (by omega)]
      have := hrec x hx (q - v "cb") (by show q - v "cb" < 2 ^ v "a" - v "a" - 1; omega)
      rwa [show v "cb" + (q - v "cb") = q by omega] at this)
    _ (HoarePowerProductRelease.block 0 pc pv hv)
  have hsub : ∀ w ∈ HoareProductReleaseConsume.records pv, w ∈ rs := by
    intro w hw
    have := (HoareProductReleaseConsume.records_mem pv (by
      show v "cb" + (2 ^ v "a" - v "a" - 1) ≤ v "dim"; omega) w).mp hw
    have h2 : w < v "cb" + (2 ^ v "a" - v "a" - 1) := this.2
    exact hrs w this.1 (by show w < v "cb" + (2 ^ v "a" - v "a" - 1); omega)
  have hlt : ∀ w ∈ HoareProductReleaseConsume.records pv, w < v "dim" := by
    intro w hw
    have := (HoareProductReleaseConsume.records_mem pv (by
      show v "cb" + (2 ^ v "a" - v "a" - 1) ≤ v "dim"; omega) w).mp hw
    have h2 : w < v "cb" + (2 ^ v "a" - v "a" - 1) := this.2
    omega
  change forgetRest (v "dim") rs (c_eval (PPRelease.ppReleaseCom (v "dim") (v "a") (v "addrBase")
      (v "ppBase") (v "cb") PPRelease.lamCZ) (c_eval (tblAllCom (v "dim") tanf (v "tOff")
      (v "ppBase") (v "posBase") (v "posStride") (v "W") (2 ^ v "a"))
      (c_eval (FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh.command (v "dim")
      (v "addrBase") (v "ppBase") (v "a")) (superOf (v "dim") S α lab)))) = _
  rw [compute, table_channel (v "dim") (v "tOff") (v "ppBase") (v "posBase") (v "posStride")
    (v "W") (2 ^ v "a") tanf hst (by omega) (by omega),
    ← forgetRest_absorb_subset (v "dim") _ rs hsub hlt,
    ← forgetRest_absorb_subset (v "dim") _ rs hsub hlt (superOf _ _ _ _)]
  exact congrArg (forgetRest (v "dim") rs) release

/-! ### The row -/

/-- The row's retained output on its own prepared family. -/
theorem source_marginal (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    (rs : List Nat) (hrs : ∀ q, v "cb" ≤ q → q < recEnd v → q ∈ rs) :
    forgetRest (v "dim") rs (c_eval (command v tanf)
      (PreparedState gDefs (fuel F v) c (v "dim") { ket := lpFamily lpInput })) =
      forgetRest (v "dim") rs
        (PreparedState gDefs (fuel F v) c (v "dim") { ket := lpFamily lpPost }) := by
  rw [family_density _ c v hv lpInput rfl, family_density _ c v hv lpPost rfl]
  simp_rw [(members_value F c v hv h tanf ht _).1, (members_value F c v hv h tanf ht _).2]
  rw [row_channel v h tanf (indices v) (amplitude c v) (fun p ↦ labelIn v p.1 p.2.1 p.2.2)
    (fun p ↦ p.2.1) (fun p hp ↦ ((mem_indices v p).mp hp).2.1)
    (fun p _ j hj ↦ labelIn_address v h p.1 p.2.1 p.2.2 j hj)
    (fun p _ j hj ↦ labelIn_pp v h p.1 p.2.1 p.2.2 j hj)
    (fun p _ j hj ↦ labelIn_rec v p.1 p.2.1 p.2.2 j hj) rs hrs]
  simp_rw [label_action v h tanf]

theorem prepared (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ)) :
    PreparedAt gLookupPPReq gDefs (fuel F v) c (v "dim") (command v tanf) := by
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := hρ
  rw [lp_assumes] at ha
  cases Option.some.inj ha
  change satisfiesKetStab gDefs (fuel F v) c (v "dim") (lpFamily lpPost) _
  exact source_marginal F c v hv h tanf ht _
    (fun q hq1 hq2 ↦ (post_rest_mem (fuel F v) c v hv h q).mpr ⟨hq1, hq2⟩)

theorem block (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ)) :
    Block gLookupPPReq gDefs (fuel F v) c (v "dim") (command v tanf) := by
  unfold Block
  rw [lp_binders]
  intro α hr
  let cc : Ctx := { c with amps := ("α", α) :: c.amps }
  have hv' : Values cc v := hv
  have h := layout_of_requires (fuel F v) cc v hv' hr
  apply PreparedAt.block_of_avoids gLookupPPReq gDefs (fuel F v) cc (command v tanf)
    { ket := lpFamily lpInput } { ket := lpFamily lpPost }
    lp_assumes lp_ensures rfl rfl ?_ ?_ (prepared F cc v hv' h tanf ht)
  · intro q hq
    apply (family_mem _ cc v hv' h true q).mpr
    have hh := (family_mem _ cc v hv' h false q).mp hq
    simp only [owned, Bool.false_eq_true, ite_false, ite_true, List.append_nil,
      List.mem_append] at hh ⊢
    tauto
  · intro q hq
    rw [input_names_all _ cc v hv' h] at hq
    exact absurd hq List.not_mem_nil

/-- The coherent `lookupPP` source row at the lowered parsed body. -/
theorem source_row (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ)) :
    SourceRow gLookupPPReq gDefs (fuel F v) c (v "dim") (command v tanf) :=
  (sourceRow_none _ _ _ _ _ _ rfl).mpr (block F c v hv tanf ht)

/-- The row applies to actual parsed calls at arbitrary evaluated arguments. -/
theorem parsed_call_contract (F G : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (aenv : ArrEnv) (env : VarEnv) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = [v "a", v "W", v "addrBase",
      v "ppBase", v "posBase", v "posStride", v "tOff", v "cb"])
    (ht : ∀ j, c.lookupArr "Tanf" j = (arrAt aenv "Tanf" j : ℂ)) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "lookupPP" = some d ∧
      gLookupPPReq.unit = d.name ∧
      ∃ C : BaseCom (v "dim"),
        (elabAt gGadgets aenv (G + 13) env (.call d.name args .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
        SourceRow gLookupPPReq gDefs (fuel F v) c (v "dim") C := by
  refine ⟨_, rfl, rfl, command v (arrAt aenv "Tanf"), ?_, source_row F c v hv _ ht⟩
  exact lookupPP_call_lower (v "dim") (v "a") (v "W") (v "addrBase") (v "ppBase")
    (v "posBase") (v "posStride") (v "tOff") (v "cb") G aenv env args he

#verify_clean prodContext_values
#verify_clean table_channel
#verify_clean row_channel
#verify_clean source_marginal
#verify_clean prepared
#verify_clean block
#verify_clean source_row
#verify_clean parsed_call_contract

end FormalRV.Audit.Gidney2025.HoareLookupContract
