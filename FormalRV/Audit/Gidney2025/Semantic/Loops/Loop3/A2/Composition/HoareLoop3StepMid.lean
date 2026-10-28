import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3StepPrefix

/-!
# Forward third-loop step, statements 6-8: readout, vent and release

This module covers statements 6-8 of the forward third-loop step on a retained pair-sum marginal: the
X-readout of the looked-up word through its parsed row (`mx_pair`), the inline record-controlled `Z` vent
on the product band (`vent_pair`), and the product release through its parsed row (`release_pair`),
composed in `mid_stage` under the admission `MidAdm`. The vent cancels the readout's table sign on every
admitted pair, so each reading keeps the uniform weight `(1/2)^(ell+1)`; `mx_classical` shows that the
readout's records are classical.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepCells

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf expand_outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf cifKappa cif_pair_channel)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off bandOverW_at)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (backBase readoutC ventC releaseC)
open HoareAddNoCarryCoherent (recs mem_recs)
open ReadoutGraphSupport (Meets Supported evalLin marginal_stage pair_of_two_family
  range_phase_pair)
open HoareUnloop3StepCells (selectLin mxVal forgetLin forgetRest_outerOf_zero
  forgetRest_outerOf_congr sign_eq_prod sign_mul_self sign_congr)
open GidneyEkera2021.SemanticProof (ppUpto)

/-! ### Labels and admission -/

/-- The table word written by the inline ANF table at an address. -/
noncomputable def table (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1) (v "tOff") addr
    (2 ^ (2 * v "w3"))

/-- The address a label holds. -/
def addrW (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun t ↦ f (v "addrBase" + t)) (2 * v "w3")

/-- The readout's first record. -/
def mxRec (v : String → Nat) : Nat := v "cb" + v "ell"

/-- The readout's placement values. -/
def rv (v : String → Nat) : String → Nat :=
  ReadoutGraphSemantic.absoluteValues (mxVal v (mxRec v))

/-- Rail 0 cleared: the readout's data wires after a reading, before its records. -/
def clearL (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  bandOverW f (fun k ↦ v "helpBase" + 3 * k) (v "ell" + 1) 0

/-- The label after the readout (records forgotten) and the product release. -/
noncomputable def coreL (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  LookupPP.relAct (2 * v "w3") (v "addrBase") (v "ppBase") (clearL v f)

/-- Admission to the readout, the vent and the release: fresh readout and release records,
rail 0 holds the table word at the label's own address, and the product band its products. -/
structure MidAdm (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Prop where
  mx : ∀ k < v "ell" + 1, f (mxRec v + k) = false
  word : ∀ k < v "ell" + 1, f (v "helpBase" + 3 * k) = (table v aenv (addrW v f)).testBit k
  tree : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = ppUpto (addrW v f) j (2 * v "w3")
  rel : ∀ q, relBase v ≤ q → q < backBase v → f q = false

theorem addrW_congr (v : String → Nat) (f f' : Nat → Bool)
    (h : ∀ t < 2 * v "w3", f (v "addrBase" + t) = f' (v "addrBase" + t)) :
    addrW v f = addrW v f' :=
  bitWord_congr _ _ _ h

/-- Admission ignores every wire of a list disjoint from the admitted cells. -/
theorem midAdm_invariant (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (K : List Nat)
    (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < mxRec v) (f f' : Nat → Bool)
    (hoff : ∀ q, q < v "dim" → q ∉ K → f q = f' q) (hf : MidAdm v aenv f) :
    MidAdm v aenv f' := by
  have := g.back_eq; have := g.slot; have := g.slot_dim; have := g.pow_gt
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb
  have out (q : Nat) (hq : q < v "cb" ∨ mxRec v ≤ q) (hd : q < v "dim") : f q = f' q :=
    hoff q hd (fun hm ↦ by have := hK q hm; unfold mxRec at *; omega)
  have ha : addrW v f = addrW v f' :=
    addrW_congr v f f' (fun t ht ↦ out _ (Or.inl (by omega)) (by omega))
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun j hj ↦ ?_, fun q hlo hhi ↦ ?_⟩
  · rw [← out _ (Or.inr (by unfold mxRec; omega)) (by unfold mxRec; omega)]
    exact hf.mx k hk
  · rw [← out _ (Or.inl (by omega)) (by omega), ← ha]
    exact hf.word k hk
  · rw [← out _ (Or.inl (by omega)) (by omega), ← ha]
    exact hf.tree j hj
  · rw [← out _ (Or.inr (by unfold mxRec relBase at *; omega)) (by omega)]
    exact hf.rel q hlo hhi

/-! ### The readout on a pair, through its parsed row -/

theorem mx_geo (v : String → Nat) (g : Geo v) :
    HoareReadoutContracts.Geometry (mxVal v (mxRec v)) := by
  have := g.back_eq; have := g.slot; have := g.slot_dim; have := g.pow_gt
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.ell2
  refine ⟨show 0 < 3 by decide, ?_, ?_, ?_⟩
  · intro k hk
    show v "helpBase" + 3 * k < v "dim"
    change k < v "ell" + 1 at hk
    omega
  · show mxRec v + (v "ell" + 1) ≤ v "dim"
    unfold mxRec; omega
  · intro i j hi hj
    show v "helpBase" + 3 * i ≠ mxRec v + j
    change i < v "ell" + 1 at hi
    unfold mxRec; omega

/-- The readout's reference address of a label is the label's own address. -/
theorem mx_address (v : String → Nat) (g : Geo v) (f : Nat → Bool) :
    HoareUnloop3StepCells.mxAddress v (ReadoutGraphCaller.canonical (rv v) f) = addrW v f := by
  apply (bitWord_eq_iff _ _ _ (bitWord_lt _ _)).mpr
  intro k hk
  have := g.back_eq; have := g.slot; have := g.slot_dim; have := g.pow_gt
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb
  rw [testBit_bitWord _ _ _ hk]
  change (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (mxRec v) (v "ell" + 1)
    0 f) (v "dim")).testBit (v "addrBase" + k) = _
  rw [testBit_bitWord _ _ _ (by omega)]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (fun j hj ↦ by omega) (fun j hj ↦ by unfold mxRec; omega)

/-- The readout's table on its reference labels. -/
noncomputable def beta (v : String → Nat) (aenv : ArrEnv) (z : Nat) : Nat :=
  table v aenv (HoareUnloop3StepCells.mxAddress v z)

/-- The readout's sign of a reading on a label. -/
noncomputable def mxSign (v : String → Nat) (aenv : ArrEnv) (mr : Fin (2 ^ (v "ell" + 1)))
    (f : Nat → Bool) : ℂ :=
  ReadoutGraphCaller.pairSign (rv v) (beta v aenv) mr f

/-- The readout's branch label of a reading. -/
def brL (v : String → Nat) (mr : Nat) (f : Nat → Bool) : Nat → Bool :=
  HoareXReadoutInstrument.branch (v "helpBase") 3 (mxRec v) (v "ell" + 1) mr f

/-- The parsed readout row on an admitted pair: its records are classical, and each reading has
the exact weight, phases and branch labels. -/
theorem mx_pair (F : Nat) (c : Ctx) (v : String → Nat) (g : Geo v) (aenv : ArrEnv)
    (f f' : Nat → Bool) (hf : MidAdm v aenv f) (hf' : MidAdm v aenv f') :
    RecordPartition.ClassicalOn (v "dim") (mxRec v) (v "ell" + 1)
        (c_eval (readoutC v) (outerOf (v "dim") f f')) ∧
      ∀ mr : Fin (2 ^ (v "ell" + 1)),
        RecordPartition.branch (v "dim") (mxRec v) (v "ell" + 1) mr
            (c_eval (readoutC v) (outerOf (v "dim") f f')) =
          ((1 / 2 : ℂ) ^ (v "ell" + 1) * (mxSign v aenv mr f * star (mxSign v aenv mr f'))) •
            outerOf (v "dim") (brL v mr.val f) (brL v mr.val f') := by
  have hgeo := ReadoutGraphCells.absolute_geometry _ (mx_geo v g)
  have hc := ReadoutGraphSemantic.absolute_values c (mxVal v (mxRec v))
  have rows := ReadoutGraphSemantic.state_rows F
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (mxRec v))) (rv v) hc rfl
  have hrec : ∀ k < v "ell" + 1, f (mxRec v + k) = false ∧ f' (mxRec v + k) = false :=
    fun k hk ↦ ⟨hf.mx k hk, hf'.mx k hk⟩
  have hword : ∀ k < v "ell" + 1,
      f (v "helpBase" + 3 * k) = (beta v aenv (ReadoutGraphCaller.canonical (rv v) f)).testBit k ∧
      f' (v "helpBase" + 3 * k) =
        (beta v aenv (ReadoutGraphCaller.canonical (rv v) f')).testBit k := by
    intro k hk
    simp only [beta, mx_address v g]
    exact ⟨hf.word k hk, hf'.word k hk⟩
  exact ⟨ReadoutGraphCaller.classical_on_pair F
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (mxRec v))) (rv v) hc rfl hgeo
      (Nat.zero_le _) (readoutC v) rows (beta v aenv) f f' hrec hword,
    fun mr ↦ ReadoutGraphCaller.row_on_pair F
      (ReadoutGraphSemantic.absoluteContext c (mxVal v (mxRec v))) (rv v) hc rfl hgeo
      (Nat.zero_le _) (readoutC v) rows (beta v aenv) f f' hrec hword mr⟩

/-! ### The vent on a pair (the step's own gates) -/

/-- The vent's `Z` row sign of readout bit `b` on a label. -/
noncomputable def zph (v : String → Nat) (aenv : ArrEnv) (b : Nat) (f : Nat → Bool) : ℂ :=
  HoareLoop1Coherent.zph (HoareLoop3A2Lowering.values v) (arrAt aenv "Tanf") 0 b f

/-- The whole record-controlled vent multiplies a pair by its recorded `Z` phases. -/
theorem vent_pair (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (f f' : Nat → Bool) :
    c_eval (ventC v aenv) (outerOf (v "dim") f f') =
      (∏ b ∈ Finset.range (v "ell" + 1), cifKappa (mxRec v + b)
        (fun u u' ↦ zph v aenv b u * star (zph v aenv b u')) f f') •
        outerOf (v "dim") f f' := by
  have := g.back_eq; have := g.slot; have := g.slot_dim; have := g.pow_gt
  have := g.pp_cb
  have hfit : HoareLoop3A2Lowering.values v "ppBase" +
      2 ^ HoareLoop3A2Lowering.values v "w1" ≤ HoareLoop3A2Lowering.values v "dim" := by
    change v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim"; omega
  have hrec : HoareLoop1Lowering.mxBase (HoareLoop3A2Lowering.values v) 0 = mxRec v :=
    HoareLoop3A2VentLowering.record_base v
  change c_eval ((List.range (v "ell" + 1)).foldl (fun acc b ↦ Com.useq acc
    (Com.meas (HoareLoop1Lowering.mxBase (HoareLoop3A2Lowering.values v) 0 + b)
      (HoareLoop1Lowering.zRow (HoareLoop3A2Lowering.values v) 0 aenv b) Com.cskip)) Com.cskip)
    (outerOf (v "dim") f f') = _
  apply range_phase_pair (v "dim") (fun b ↦ Com.meas
    (HoareLoop1Lowering.mxBase (HoareLoop3A2Lowering.values v) 0 + b)
      (HoareLoop1Lowering.zRow (HoareLoop3A2Lowering.values v) 0 aenv b) Com.cskip)
  intro b hb z
  rw [c_eval_smul, cif_pair_channel (v "dim") _ (by rw [hrec]; unfold mxRec; omega) _ id _
    (fun u u' ↦ HoareAnfReadoutVent.row_pair (HoareLoop3A2Lowering.values v) aenv 0 b hfit u u')
    f f', smul_smul, hrec]
  congr 2 <;> simp [FormalRV.Shor.ProgramAdapters.CircPairRail.cifSem]

/-! ### The release on a pair, through its parsed row -/

/-- The product release's label map. -/
noncomputable def relA (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  LookupPP.relAct (2 * v "w3") (v "addrBase") (v "ppBase") f

/-- The parsed release row on a pair of labels whose product band holds their products and whose
release records are fresh. -/
theorem release_pair (R : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (g : Geo v) (f f' : Nat → Bool)
    (ht : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = ppUpto (addrW v f) j (2 * v "w3"))
    (ht' : ∀ j < 2 ^ (2 * v "w3"), f' (v "ppBase" + j) = ppUpto (addrW v f') j (2 * v "w3"))
    (hz : ∀ q, relBase v ≤ q → q < backBase v → f q = false)
    (hz' : ∀ q, relBase v ≤ q → q < backBase v → f' q = false) :
    forgetRest (v "dim") (recRel v) (c_eval (releaseC v) (outerOf (v "dim") f f')) =
      forgetRest (v "dim") (recRel v) (outerOf (v "dim") (relA v f) (relA v f')) := by
  have := g.back_eq; have := g.slot; have := g.slot_dim; have := g.pow_gt
  have := g.addr_pp; have := g.pp_cb
  have hsep : HoareLoop3A2Channel.releaseValues v "addrBase" +
      HoareLoop3A2Channel.releaseValues v "k" ≤ HoareLoop3A2Channel.releaseValues v "ppBase" := by
    change v "addrBase" + 2 * v "w3" ≤ v "ppBase"; omega
  have hcb : HoareLoop3A2Channel.releaseValues v "ppBase" +
      2 ^ HoareLoop3A2Channel.releaseValues v "k" ≤ HoareLoop3A2Channel.releaseValues v "cb" := by
    rw [release_cb]; change v "ppBase" + 2 ^ (2 * v "w3") ≤ relBase v; unfold relBase; omega
  have hfit : HoareLoop3A2Channel.releaseValues v "cb" +
      (2 ^ HoareLoop3A2Channel.releaseValues v "k" - HoareLoop3A2Channel.releaseValues v "k" - 1) ≤
        HoareLoop3A2Channel.releaseValues v "dim" := by
    have he := release_end v g
    unfold HoareProductReleaseConsume.endRecord at he
    rw [he]; change backBase v ≤ v "dim"; omega
  have hp := pair_of_two_family ((forgetLin (v "dim") (recRel v)).comp
      (evalLin (releaseC v))) (forgetLin (v "dim") (recRel v)) f f' id (relA v)
    (fun _ ↦ 1) (fun β ↦ by
      have hr := HoareProductActionConsume.release_on_action R
        (HoareLoop3A2Callees.releaseContext c v) (HoareLoop3A2Channel.releaseValues v)
        (HoareLoop3A2Callees.release_values c v hv) hsep hcb hfit Finset.univ β
        (fun z ↦ if z then f' else f)
        (fun z _ j hj ↦ by
          change j < 2 ^ (2 * v "w3") at hj
          cases z
          · exact ht j hj
          · exact ht' j hj)
        (fun z _ q hq hd ↦ by
          rw [release_cb] at hq
          rw [release_end v g] at hd
          cases z
          · exact hz q hq hd
          · exact hz' q hq hd)
        (releaseC v) (HoareLoop3A2Callees.release R c v hv)
      simpa only [mul_one, id] using hr)
  simpa using hp

/-! ### Forgetting a pair -/

/-- Forgetting a basis pair depends only on the labels off the forgotten wires and on which
forgotten wires each pair agrees on. -/
theorem forgetRest_outerOf_congr' {dim : Nat} (K : List Nat) (hK : ∀ w ∈ K, w < dim)
    (u w u' w' : Nat → Bool)
    (hu : ∀ q, q < dim → q ∉ K → u q = u' q) (hw : ∀ q, q < dim → q ∉ K → w q = w' q)
    (hag : ∀ q ∈ K, (u q = w q ↔ u' q = w' q)) :
    forgetRest dim K (outerOf dim u w) = forgetRest dim K (outerOf dim u' w') := by
  by_cases hall : ∀ q ∈ K, u q = w q
  · exact forgetRest_outerOf_congr K hK u w u' w' hu hw hall
      (fun q hq ↦ (hag q hq).mp (hall q hq))
  · push Not at hall
    obtain ⟨q, hq, hne⟩ := hall
    rw [forgetRest_outerOf_zero K hK u w q hq hne,
      forgetRest_outerOf_zero K hK u' w' q hq (fun he ↦ hne ((hag q hq).mpr he))]

/-! ### The readout, vent and release on a pair -/

/-- The records forgotten after the release: the readout's, the release's and the
subtraction's. -/
def midRecs (v : String → Nat) : List Nat := (recMx v ++ recRel v) ++ recSub v

theorem mem_midRecs (v : String → Nat) (g : Geo v) (q : Nat) :
    q ∈ midRecs v ↔ v "cb" ≤ q ∧ q < backBase v := by
  have := g.back_eq; have := g.pow_gt
  unfold midRecs recMx recSub
  simp only [List.mem_append, mem_recs_iff, mem_recRel v g]
  unfold relBase
  omega

theorem midRecs_dim (v : String → Nat) (g : Geo v) : ∀ q ∈ midRecs v, q < v "dim" := by
  intro q hq
  have := (mem_midRecs v g q).mp hq
  have := g.slot; have := g.slot_dim; omega

theorem addrW_clearL (v : String → Nat) (g : Geo v) (f : Nat → Bool) :
    addrW v (clearL v f) = addrW v f := by
  apply addrW_congr
  intro t ht
  have := g.help_addr
  exact bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega)

theorem addrW_brL (v : String → Nat) (g : Geo v) (mr : Nat) (f : Nat → Bool) :
    addrW v (brL v mr f) = addrW v f := by
  apply addrW_congr
  intro t ht
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.pow_gt
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
    (fun k hk ↦ by unfold mxRec; omega)

/-- The release clears the product band of an admitted label. -/
theorem relA_pp (v : String → Nat) (g : Geo v) (u : Nat → Bool)
    (ht : ∀ j < 2 ^ (2 * v "w3"), u (v "ppBase" + j) = ppUpto (addrW v u) j (2 * v "w3"))
    (j : Nat) (hj : j < 2 ^ (2 * v "w3")) : relA v u (v "ppBase" + j) = false :=
  GidneyEkera2021.SemanticProof.relAct_clears_pp_at_every_k (2 * v "w3") (v "addrBase")
    (v "ppBase") (addrW v u) j g.addr_pp u hj ht
    (fun t ht' ↦ (testBit_bitWord (fun t ↦ u (v "addrBase" + t)) _ t ht').symm)

theorem relA_off (v : String → Nat) (g : Geo v) (u : Nat → Bool) (q : Nat)
    (hq : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q) : relA v u q = u q :=
  GidneyEkera2021.SemanticProof.relAct_off (2 * v "w3") (v "addrBase") (v "ppBase")
    g.addr_pp u q (by rintro ⟨j, hj, he⟩; omega)

theorem tree_clearL (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (f : Nat → Bool)
    (hf : MidAdm v aenv f) : ∀ j < 2 ^ (2 * v "w3"),
      clearL v f (v "ppBase" + j) = ppUpto (addrW v (clearL v f)) j (2 * v "w3") := by
  intro j hj
  have := g.help_addr; have := g.addr_pp
  rw [addrW_clearL v g, clearL, bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega)]
  exact hf.tree j hj

theorem tree_brL (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (mr : Nat) (f : Nat → Bool)
    (hf : MidAdm v aenv f) : ∀ j < 2 ^ (2 * v "w3"),
      brL v mr f (v "ppBase" + j) = ppUpto (addrW v (brL v mr f)) j (2 * v "w3") := by
  intro j hj
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb
  rw [addrW_brL v g, brL, HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (fun k hk ↦ by omega) (fun k hk ↦ by unfold mxRec; omega)]
  exact hf.tree j hj

/-- On admitted labels, the release of the readout branch and the cleared label agree off the
readout records, and each pair agrees on the same forgotten wires. -/
theorem mid_congr (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (mr : Nat)
    (f f' : Nat → Bool) (hf : MidAdm v aenv f) (hf' : MidAdm v aenv f') :
    forgetRest (v "dim") (midRecs v) (outerOf (v "dim") (relA v (brL v mr f))
        (relA v (brL v mr f'))) =
      forgetRest (v "dim") (midRecs v) (outerOf (v "dim") (coreL v f) (coreL v f')) := by
  have := g.back_eq; have := g.pow_gt; have := g.help_addr; have := g.addr_pp
  have := g.pp_cb
  have offK (u : Nat → Bool) (hu : MidAdm v aenv u) (q : Nat) (hq : q < v "dim")
      (hK : q ∉ midRecs v) : relA v (brL v mr u) q = coreL v u q := by
    unfold coreL
    by_cases hp : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3")
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (2 * v "w3"), q = v "ppBase" + j :=
        ⟨q - v "ppBase", by omega, by omega⟩
      rw [relA_pp v g _ (tree_brL v g aenv mr u hu) j hj]
      exact (relA_pp v g _ (tree_clearL v g aenv u hu) j hj).symm
    · rw [relA_off v g _ q (by omega)]
      change _ = relA v (clearL v u) q
      rw [relA_off v g _ q (by omega)]
      unfold brL clearL HoareXReadoutInstrument.branch
      rw [bandOverW_off _ _ _ _ _ (fun k hk he ↦ hK ((mem_midRecs v g q).mpr (by
        unfold mxRec at he; omega)))]
  have onK (q : Nat) (hq : q ∈ midRecs v) :
      (relA v (brL v mr f) q = relA v (brL v mr f') q ↔ coreL v f q = coreL v f' q) := by
    have hb := (mem_midRecs v g q).mp hq
    unfold coreL
    rw [relA_off v g _ q (by omega), relA_off v g _ q (by omega)]
    change _ ↔ relA v (clearL v f) q = relA v (clearL v f') q
    rw [relA_off v g _ q (by omega), relA_off v g _ q (by omega)]
    unfold clearL
    rw [bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega),
      bandOverW_off _ _ _ _ _ (fun k hk ↦ by omega)]
    by_cases hr : mxRec v ≤ q ∧ q < mxRec v + (v "ell" + 1)
    · obtain ⟨k, hk, rfl⟩ : ∃ k < v "ell" + 1, q = mxRec v + k :=
        ⟨q - mxRec v, by omega, by omega⟩
      unfold brL
      rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ _ _ hk,
        HoareXReadoutInstrument.branch_record _ _ _ _ _ _ _ hk, hf.mx k hk, hf'.mx k hk]
      simp
    · unfold brL
      rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
          (fun k hk he ↦ hr ⟨by omega, by omega⟩),
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
          (fun k hk he ↦ hr ⟨by omega, by omega⟩)]
  exact forgetRest_outerOf_congr' (midRecs v) (midRecs_dim v g) _ _ _ _
    (offK f hf) (offK f' hf') onK

/-- A vent `Z` row's sign on a label whose product band holds its products. -/
theorem zph_value (v : String → Nat) (aenv : ArrEnv) (b : Nat) (hb : b < v "ell" + 1)
    (u : Nat → Bool)
    (ht : ∀ j < 2 ^ (2 * v "w3"), u (v "ppBase" + j) = ppUpto (addrW v u) j (2 * v "w3")) :
    zph v aenv b u = if (table v aenv (addrW v u)).testBit b then -1 else 1 := by
  have h := HoareAnfReadoutVent.row_sign (HoareLoop3A2Lowering.values v) (arrAt aenv "Tanf") 0
    b (addrW v u) u hb ht
  simpa [zph, table, HoareLoop3A2Lowering.values, HoareLoop3A2VentLowering.values] using h

/-- The readout's sign of a reading on a label is the table word's sign at its address. -/
theorem mxSign_value (v : String → Nat) (g : Geo v) (aenv : ArrEnv)
    (mr : Fin (2 ^ (v "ell" + 1))) (u : Nat → Bool) :
    mxSign v aenv mr u =
      ReadoutGraphFamily.sign (v "ell" + 1) mr.val (table v aenv (addrW v u)) := by
  show ReadoutGraphFamily.sign (v "ell" + 1) mr.val (ReadoutGraphValues.word (v "ell" + 1)
    ((beta v aenv (ReadoutGraphCaller.canonical (rv v) u) : Nat) : ℂ)) = _
  rw [beta, mx_address v g]
  exact sign_congr _ _ _ _ (fun k hk ↦ ReadoutGraphValues.word_nat _ _ _ hk)

/-- On an admitted label the recorded vent phases equal the readout's sign. -/
theorem vent_sign (v : String → Nat) (g : Geo v) (aenv : ArrEnv)
    (mr : Fin (2 ^ (v "ell" + 1))) (u : Nat → Bool) (hu : MidAdm v aenv u) :
    (∏ b ∈ Finset.range (v "ell" + 1),
      if mr.val.testBit b then zph v aenv b (brL v mr.val u) else 1) =
      ReadoutGraphFamily.sign (v "ell" + 1) mr.val (table v aenv (addrW v u)) := by
  rw [sign_eq_prod]
  refine Finset.prod_congr rfl (fun b hb ↦ ?_)
  have hb' := Finset.mem_range.mp hb
  rw [zph_value v aenv b hb' _ (tree_brL v g aenv mr.val u hu), addrW_brL v g]

theorem sign_star (W m y : Nat) :
    star (ReadoutGraphFamily.sign W m y) = ReadoutGraphFamily.sign W m y := by
  unfold ReadoutGraphFamily.sign
  simp

/-- The readout, vent and release on an admitted pair, with every readout sign cancelled. -/
theorem mid_pair (F R : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (g : Geo v) (aenv : ArrEnv)
    (mr : Fin (2 ^ (v "ell" + 1))) (f f' : Nat → Bool)
    (hf : MidAdm v aenv f) (hf' : MidAdm v aenv f') :
    forgetRest (v "dim") (midRecs v) (c_eval (releaseC v) (c_eval (ventC v aenv)
      (RecordPartition.branch (v "dim") (mxRec v) (v "ell" + 1) mr
        (c_eval (readoutC v) (outerOf (v "dim") f f'))))) =
      forgetRest (v "dim") (midRecs v)
        ((1 / 2 : ℂ) ^ (v "ell" + 1) • outerOf (v "dim") (coreL v f) (coreL v f')) := by
  have := g.back_eq; have := g.pow_gt; have := g.help_addr; have := g.addr_pp
  have := g.pp_cb
  rw [(mx_pair F c v g aenv f f' hf hf').2 mr, c_eval_smul, vent_pair v g aenv, c_eval_smul,
    c_eval_smul, FormalRV.QParamSpec.BasisForget.forgetRest_smul,
    FormalRV.QParamSpec.BasisForget.forgetRest_smul]
  have hsub : ∀ q ∈ recRel v, q ∈ midRecs v := fun q hq ↦ by
    unfold midRecs; simp only [List.mem_append]; tauto
  have hrel : ∀ q ∈ recRel v, q < v "dim" := fun q hq ↦ midRecs_dim v g q (hsub q hq)
  have hmf (u : Nat → Bool) (hu : MidAdm v aenv u) :
      ∀ q, relBase v ≤ q → q < backBase v → brL v mr.val u q = false := by
    intro q hlo hhi
    unfold brL
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
      (fun k hk ↦ by unfold relBase at hlo; omega)
      (fun k hk ↦ by unfold mxRec relBase at *; omega)]
    exact hu.rel q hlo hhi
  have hr := release_pair R c v hv g (brL v mr.val f) (brL v mr.val f')
    (tree_brL v g aenv mr.val f hf) (tree_brL v g aenv mr.val f' hf') (hmf f hf) (hmf f' hf')
  rw [← forgetRest_absorb_subset (v "dim") (recRel v) (midRecs v) hsub hrel, hr,
    forgetRest_absorb_subset (v "dim") (recRel v) (midRecs v) hsub hrel,
    mid_congr v g aenv mr.val f f' hf hf', FormalRV.QParamSpec.BasisForget.forgetRest_smul,
    smul_smul]
  congr 1
  have hk (b : Nat) (hb : b < v "ell" + 1) :
      cifKappa (mxRec v + b) (fun u u' ↦ zph v aenv b u * star (zph v aenv b u'))
        (brL v mr.val f) (brL v mr.val f') =
      (if mr.val.testBit b then zph v aenv b (brL v mr.val f) else 1) *
        star (if mr.val.testBit b then zph v aenv b (brL v mr.val f') else 1) := by
    unfold cifKappa brL
    rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ _ _ hb,
      HoareXReadoutInstrument.branch_record _ _ _ _ _ _ _ hb]
    by_cases hm : mr.val.testBit b <;> simp [hm]
  rw [Finset.prod_congr rfl (fun b hb ↦ hk b (Finset.mem_range.mp hb)), Finset.prod_mul_distrib,
    ← star_prod, vent_sign v g aenv mr f hf, vent_sign v g aenv mr f' hf',
    mxSign_value v g aenv mr f, mxSign_value v g aenv mr f', sign_star]
  have e := sign_mul_self (v "ell" + 1) mr.val (table v aenv (addrW v f))
  have e' := sign_mul_self (v "ell" + 1) mr.val (table v aenv (addrW v f'))
  linear_combination ((1 / 2 : ℂ) ^ (v "ell" + 1) *
    (ReadoutGraphFamily.sign (v "ell" + 1) mr.val (table v aenv (addrW v f')) *
      ReadoutGraphFamily.sign (v "ell" + 1) mr.val (table v aenv (addrW v f')))) * e +
    (1 / 2 : ℂ) ^ (v "ell" + 1) * e'

/-! ### The readout, vent and release on a retained pair-sum marginal -/

theorem clearL_off (v : String → Nat) (f : Nat → Bool) (q : Nat)
    (hq : ∀ k < v "ell" + 1, q ≠ v "helpBase" + 3 * k) : clearL v f q = f q :=
  bandOverW_off _ _ _ _ _ hq

/-- One reading of the readout, the vent and the release on a retained pair-sum marginal: each
admitted pair gains the uniform weight and the cleared, released labels. -/
theorem mid_stage (F R : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (g : Geo v) (aenv : ArrEnv)
    (mr : Fin (2 ^ (v "ell" + 1))) (sigma : DensityMat (v "dim"))
    (hsigma : Supported (MidAdm v aenv) sigma)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → MidAdm v aenv (Fl x) ∧ MidAdm v aenv (Gl x))
    (he : forgetRest (v "dim") (recSub v) sigma =
      forgetRest (v "dim") (recSub v) (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    forgetRest (v "dim") (midRecs v) (c_eval (releaseC v) (c_eval (ventC v aenv)
      (RecordPartition.branch (v "dim") (mxRec v) (v "ell" + 1) mr
        (c_eval (readoutC v) sigma)))) =
      forgetRest (v "dim") (midRecs v) (∑ x ∈ T,
        (w x * (1 / 2 : ℂ) ^ (v "ell" + 1)) •
          outerOf (v "dim") (coreL v (Fl x)) (coreL v (Gl x))) := by
  have := g.back_eq; have := g.pow_gt; have := g.help_addr; have := g.addr_pp
  have := g.pp_cb; have := g.ell2
  have hsubB (q : Nat) (hq : q ∈ recSub v) : v "cb" ≤ q ∧ q < mxRec v := by
    have := (mem_recs_iff _ _ _).mp hq; unfold mxRec; omega
  have hrs : ∀ q ∈ recSub v, q < v "dim" := fun q hq ↦
    midRecs_dim v g q (by unfold midRecs; simp only [List.mem_append]; tauto)
  have hR : ∀ q ∈ recMx v ++ recRel v, q < v "dim" := fun q hq ↦
    midRecs_dim v g q (by unfold midRecs; simp only [List.mem_append] at hq ⊢; tauto)
  have stage := marginal_stage (recSub v) (recMx v ++ recRel v) hrs hR (MidAdm v aenv)
    (midAdm_invariant v g aenv (recSub v) hsubB)
    ((evalLin (releaseC v)).comp ((evalLin (ventC v aenv)).comp
      (selectLin (readoutC v) (mxRec v) (v "ell" + 1) mr)))
    (fun _ _ ↦ (1 / 2 : ℂ) ^ (v "ell" + 1)) (coreL v)
    (fun f _ q hq ↦ by
      have hb := hsubB q hq
      show relA v (clearL v f) q = f q
      rw [relA_off v g _ q (by omega)]
      exact clearL_off v f q (fun k hk ↦ by omega))
    (fun f f' hf hf' hoff q hq hr ↦ by
      show relA v (clearL v f) q = relA v (clearL v f') q
      by_cases hp : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3")
      · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (2 * v "w3"), q = v "ppBase" + j :=
          ⟨q - v "ppBase", by omega, by omega⟩
        rw [relA_pp v g _ (tree_clearL v g aenv f hf) j hj,
          relA_pp v g _ (tree_clearL v g aenv f' hf') j hj]
      · change relA v (clearL v f) q = relA v (clearL v f') q
        rw [relA_off v g _ q (by omega), relA_off v g _ q (by omega)]
        unfold clearL
        by_cases hl : ∃ k < v "ell" + 1, q = v "helpBase" + 3 * k
        · obtain ⟨k, hk, rfl⟩ := hl
          have hinj : ∀ a b, a < v "ell" + 1 → b < v "ell" + 1 →
              v "helpBase" + 3 * a = v "helpBase" + 3 * b → a = b := fun a b _ _ h ↦ by omega
          rw [bandOverW_at _ _ _ _ _ hk hinj, bandOverW_at _ _ _ _ _ hk hinj]
        · rw [bandOverW_off _ _ _ _ _ (fun k hk he ↦ hl ⟨k, hk, he⟩),
            bandOverW_off _ _ _ _ _ (fun k hk he ↦ hl ⟨k, hk, he⟩)]
          exact hoff q hq hr)
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f f' hf hf' ↦ by
      have hp := mid_pair F R c v hv g aenv mr f f' hf hf'
      unfold midRecs at hp
      exact hp)
    sigma hsigma T w Fl Gl hmeet he
  unfold midRecs
  exact stage

/-! ### The readout's records are classical on every admitted state -/

/-- A linear map vanishing on every admitted basis pair vanishes on every supported matrix. -/
theorem linear_zero_of_supported {dim : Nat} (Adm : (Nat → Bool) → Prop)
    (L : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (hL : ∀ f f', Adm f → Adm f' → L (outerOf dim f f') = 0)
    (sigma : DensityMat dim) (hs : Supported Adm sigma) : L sigma = 0 := by
  rw [show L sigma = L (∑ i, ∑ j, sigma i j • outerOf dim (labelOf dim i) (labelOf dim j)) from
    congrArg L (expand_outerOf dim sigma), map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases hz : sigma i j = 0
  · rw [hz, zero_smul]
  · rw [hL _ _ (hs i j hz).1 (hs i j hz).2, smul_zero]

/-- The readout's output of an admitted state is the sum of its reading branches. -/
theorem mx_classical (F : Nat) (c : Ctx) (v : String → Nat) (g : Geo v) (aenv : ArrEnv)
    (sigma : DensityMat (v "dim")) (hs : Supported (MidAdm v aenv) sigma) :
    c_eval (readoutC v) sigma = ∑ mr, RecordPartition.branch (v "dim") (mxRec v)
      (v "ell" + 1) mr (c_eval (readoutC v) sigma) := by
  let D : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    evalLin (readoutC v) - ∑ mr, selectLin (readoutC v) (mxRec v) (v "ell" + 1) mr
  have hD (x : DensityMat (v "dim")) : D x = c_eval (readoutC v) x -
      ∑ mr, RecordPartition.branch (v "dim") (mxRec v) (v "ell" + 1) mr
        (c_eval (readoutC v) x) := by
    show evalLin (readoutC v) x -
      (∑ mr, selectLin (readoutC v) (mxRec v) (v "ell" + 1) mr) x = _
    rw [LinearMap.coe_sum, Finset.sum_apply]
    rfl
  have hz := linear_zero_of_supported (MidAdm v aenv) D (fun f f' hf hf' ↦ by
    rw [hD, sub_eq_zero]
    exact (mx_pair F c v g aenv f f' hf hf').1) sigma hs
  rw [hD] at hz
  exact sub_eq_zero.mp hz

#verify_clean midAdm_invariant
#verify_clean mx_geo
#verify_clean mx_address
#verify_clean mx_pair
#verify_clean vent_pair
#verify_clean release_pair
#verify_clean forgetRest_outerOf_congr'
#verify_clean mem_midRecs
#verify_clean mid_congr
#verify_clean zph_value
#verify_clean mxSign_value
#verify_clean vent_sign
#verify_clean mid_pair
#verify_clean mid_stage
#verify_clean linear_zero_of_supported
#verify_clean mx_classical

end FormalRV.Audit.Gidney2025.HoareLoop3StepCells
