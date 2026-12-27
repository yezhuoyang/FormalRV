import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4FirstReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4LookupContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells

/-!
# Fourth-loop step: first lookup, subtraction and first readout

This module carries the fourth-loop step's first lookup, subtraction and first readout through their parsed
rows, on the mixed output of the lookup (the readout records are classical). `mxSubInput` is the input support
required by the subtraction and readout assertions, and `mx_readout_after_lookup` composes the three calls
using their parsed assertions and retained postconditions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareTailRow (triple_lists satCells_append_iff triple_of_blockAt)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareLoop1CopyCells (wordCells)
open HoareUnloop3StepCells (fit_of_zeroBand)
open Matrix
open scoped ComplexOrder BigOperators

theorem acc_addr (v : String → Nat) (h : Layout v) :
    v "accBase" + 3 * (v "f" + 2) ≤ v "addrBase" := by
  have := h.acc_res; have := h.res_addr; omega

theorem mx_retained_address (v : String → Nat) (h : Layout v) (rec : Nat)
    (hr : v "cb" ≤ rec) (f : Nat → Bool) :
    Loop4FirstReadoutGraph.address v (ReadoutGraphCaller.canonical
      (ReadoutGraphSemantic.absoluteValues (mxVal v rec)) f) =
      bitWord (fun k ↦ f (v "addrBase" + k)) (v "w4") := by
  apply (bitWord_eq_iff _ _ _ (bitWord_lt _ _)).mpr
  intro k hk
  have ha := h.addr_pp
  have hh := (acc_addr v h)
  have hp := h.pp_top
  have ht := h.top_cb
  have hd := h.rec_dim
  have hf := h.band_top
  have hpb : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans (hp.trans ht)
  have hpd : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.pp_dim
  rw [testBit_bitWord _ _ _ hk]
  change (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 rec (v "f" + 1)
    0 f) (v "dim")).testBit (v "addrBase" + k) = _
  rw [testBit_bitWord _ _ _ (by omega)]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (fun j hj ↦ by omega) (fun j hj ↦ by omega)

/-- Consume the parsed conditional readout assertions on an address-dependent table family. -/
theorem mx_table_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (rec : Nat) (hr : v "cb" ≤ rec) (hfit : rec + (v "f" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hf : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (v "accBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (v "w4"))).testBit k) :
    c_eval (HoareReadoutContracts.mxChain (v "dim") (v "accBase") 3 rec (v "f" + 1))
      (superOf (v "dim") S α lab) = ∑ m : Fin (2 ^ (v "f" + 1)),
        (1 / 2 : ℂ) ^ (v "f" + 1) •
          HoareXReadoutBranches.familyState (v "dim") (v "accBase") 3 rec
            (v "f" + 1) S α lab m := by
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v rec)
  let rc := ReadoutGraphSemantic.absoluteContext c (mxVal v rec)
  have hc := ReadoutGraphSemantic.absolute_values c (mxVal v rec)
  have hcb : v "addrBase" ≤ rec := (Nat.le_add_right _ _).trans (h.addr_pp.trans
    ((Nat.le_add_right _ _).trans (h.pp_top.trans (h.top_cb.trans hr))))
  have hg := mx_geometry v h rec hcb hfit
  apply ReadoutGraphCaller.row_on_graph F rc rv hc rfl
    (ReadoutGraphCells.absolute_geometry _ hg) (Nat.zero_le rec) _
    (ReadoutGraphSemantic.state_rows F rc rv hc rfl)
    S α lab (fun z ↦ table (Loop4FirstReadoutGraph.address v z)) hf
  intro x hx k hk
  rw [mx_retained_address v h rec hr]
  exact hw x hx k hk

open HoareAddNoCarryLabels (addAct final_read final_rest)

open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphChannel (graphKet signedKet)

/-- The existing subtraction-label facts supply the readout input bits. -/
theorem mx_subtracted_inputs (v : String → Nat) (h : Layout v) (rec : Nat)
    (hr : v "cb" ≤ rec) {ι : Type} (S : Finset ι) (lab : ι → Nat → Bool)
    (table : Nat → Nat)
    (hc : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (v "accBase" + (3 * k + 2)) = false)
    (hf : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (v "accBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (v "w4"))).testBit k) :
    (∀ x ∈ S, ∀ k < v "f" + 1,
      addAct (v "accBase") (v "f" - 1) (lab x) (rec + k) = false) ∧
    (∀ x ∈ S, ∀ k < v "f" + 1,
      addAct (v "accBase") (v "f" - 1) (lab x) (v "accBase" + 3 * k) =
      (table (bitWord (fun t ↦ addAct (v "accBase") (v "f" - 1) (lab x)
        (v "addrBase" + t)) (v "w4"))).testBit k) := by
  have he := h.f1
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hrec : v "accBase" + 3 * (v "f" + 2) ≤ rec :=
    (acc_addr v h).trans (((Nat.le_add_right _ _).trans h.addr_pp).trans
      ((Nat.le_add_right _ _).trans (h.pp_top.trans (h.top_cb.trans hr))))
  have clean (x : ι) (hx : x ∈ S) (k : Nat) (hk : k ≤ (v "f" - 1) + 1) :
      lab x (v "accBase" + 3 * k + 2) = false := by
    simpa only [Nat.add_assoc] using! hc x hx k (by omega)
  constructor
  · intro x hx k hk
    rw [final_rest _ _ _ (clean x hx) (rec + k) (fun j hj ↦ by omega)]
    exact hf x hx k hk
  · intro x hx k hk
    rw [final_read _ _ _ (clean x hx) k (by omega), hw x hx k hk]
    have had : bitWord (fun t ↦ addAct (v "accBase") (v "f" - 1)
        (lab x) (v "addrBase" + t)) (v "w4") =
        bitWord (fun t ↦ lab x (v "addrBase" + t)) (v "w4") := by
      congr 1
      funext t
      exact final_rest _ _ _ (clean x hx) _ (fun j hj ↦ by omega)
    rw [had]

/-- The subtraction postcondition's data labels meet the readout's graph input.
The mixed-state handoff below also admits the actual output using only the
subtraction's parsed postcondition, without specifying its discarded records. -/
theorem mx_subtracted_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (rec : Nat) (hr : v "cb" ≤ rec) (hfit : rec + (v "f" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hc : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (v "accBase" + (3 * k + 2)) = false)
    (hf : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (rec + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "f" + 1, lab x (v "accBase" + 3 * k) =
      (table (bitWord (fun t ↦ lab x (v "addrBase" + t)) (v "w4"))).testBit k) :
    c_eval (HoareReadoutContracts.mxChain (v "dim") (v "accBase") 3 rec (v "f" + 1))
      (superOf (v "dim") S α (fun x ↦ addAct (v "accBase") (v "f" - 1) (lab x))) =
        ∑ m : Fin (2 ^ (v "f" + 1)), (1 / 2 : ℂ) ^ (v "f" + 1) •
          HoareXReadoutBranches.familyState (v "dim") (v "accBase") 3 rec
            (v "f" + 1) S α (fun x ↦ addAct (v "accBase") (v "f" - 1) (lab x)) m := by
  have hin := mx_subtracted_inputs v h rec hr S lab table hc hf hw
  exact mx_table_family F c v h rec hr hfit S α
    (fun x ↦ addAct (v "accBase") (v "f" - 1) (lab x)) table hin.1 hin.2


/-- Input support required by the parsed subtraction and readout assertions. -/
def mxSubInput (v : String → Nat) (table : Nat → Nat) (lab : Nat → Bool) : Prop :=
  (∀ k < v "f" + 1, lab (v "accBase" + (3 * k + 2)) = false) ∧
  (∀ k < v "f", lab (recordBase v + k) = false) ∧
  (∀ k < v "f" + 1, lab (recordBase v + v "f" + k) = false) ∧
  (∀ k < v "f" + 1, lab (v "accBase" + 3 * k) =
    (table (bitWord (fun t ↦ lab (v "addrBase" + t)) (v "w4"))).testBit k)

/-- The lookup's retained postcondition admits its actual mixed output to subtraction. -/
theorem mx_input_of_marginal (v : String → Nat) (h : Layout v) (table : Nat → Nat)
    (rs : List Nat) (hrs : ∀ q ∈ rs, v "cb" ≤ q ∧ q < recordBase v)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest (v "dim") rs rho = forgetRest (v "dim") rs (superOf (v "dim") S a lab))
    (hl : ∀ x ∈ S, mxSubInput v table (lab x))
    (i j : Fin (2 ^ v "dim")) (hij : rho i j ≠ 0) :
    mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j) := by
  let L (m : Fin (2 ^ (v "w4"))) :=
    ((rail0 v (table m.val) ++ carryZ v) ++ recSub v) ++ recMx1 v
  have hL (m) : ∀ p ∈ L m, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (rail0_fit v h _) (carryZ_fit v h))
      (recSub_fit v h)) (recMx1_fit v h)
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hdim := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hrel : recordBase v ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.f1; omega, by simp⟩)
    omega
  have hcorr := ReadoutGraphSupport.correlation_of_marginal (v "dim") (v "addrBase")
    (v "w4") (by omega) rs (fun q hq ↦ (hrs q hq).2.trans_le hrel)
    (by
      intro q hq w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hk
      have := hrs q hq
      omega) rho (superOf (v "dim") S a lab) hpos he L hL
    (by
      intro m p hp' q hq
      have hq' := hrs q hq
      simp only [L, List.mem_append, rail0, carryZ, recSub, recMx1,
        FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;>
        dsimp only <;> omega)
    (by
      intro m
      apply ReadoutGraphSupport.branch_family_cells _ _ _ (by omega) S a lab m _ (hL m)
      intro x hx hxword p hp'
      have hx' := hl x hx
      simp only [L, List.mem_append, rail0, carryZ, recSub, recMx1,
        FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells] at hp'
      rcases hp' with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
      · have hw := hx'.2.2.2 k hk
        change _ = (table (ewWord (v "addrBase") (v "w4") (lab x))).testBit k at hw
        rw [hxword] at hw
        exact hw
      · simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          using! hx'.1 k hk
      · exact hx'.2.1 k hk
      · exact hx'.2.2.1 k hk) i j hij
  have conv (z : Fin (2 ^ v "dim"))
      (hz : ∀ p ∈ L ⟨ewWord (v "addrBase") (v "w4") (labelOf (v "dim") z),
        bitWord_lt _ _⟩, labelOf (v "dim") z p.1 = p.2) :
      mxSubInput v table (labelOf (v "dim") z) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      have hf := hz _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! hf
    · intro k hk
      exact hz _ (List.mem_append_left _ (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
    · intro k hk
      exact hz _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
    · intro k hk
      exact hz _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
  exact ⟨conv i hcorr.1, conv j hcorr.2⟩

#verify_clean mx_input_of_marginal

/-- Read the next input facts from the lookup's output labels, using only its assertion. -/
theorem mx_lookup_post_input (v : String → Nat) (h : Layout v) (tanf table : Nat → Nat)
    (lab : Nat → Bool)
    (hpp : ∀ k < 2 ^ (v "w4"), lab (v "ppBase" + k) = false)
    (hrec : ∀ k < lk v, lab (v "cb" + k) = false)
    (hin : mxSubInput v table lab) :
    mxSubInput v (fun addr ↦ xorNN (v "f" + 1) (table addr)
      (AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) (v "tOff") addr
        (2 ^ (v "w4"))))
      (HoareLookupConsume.familyLabel false (HoareLoop4LookupContract.values v) tanf
        (HoareLookupConsume.canonical (HoareLoop4LookupContract.values v) lab)) := by
  let lv := HoareLoop4LookupContract.values v
  let p := HoareLookupConsume.canonical lv lab
  let out := HoareLookupConsume.familyLabel false lv tanf p
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hcb : v "ppBase" + 2 ^ (v "w4") ≤ v "cb" := hp.trans ht
  have hend : v "cb" + lk v = recordBase v := by have := (HoareLoop4StepCoherent.bands v h).1; omega
  have hfit : v "cb" + lk v ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.f1; omega, by simp⟩)
    omega
  have hl := HoareLoop4LookupContract.lookup_layout v h.guard
  have hoff (q : Nat) (hq : q < v "dim")
      (hqp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ q)
      (hpos : ∀ j < v "f" + 1, q ≠ v "accBase" + 3 * j) : out q = lab q := by
    exact HoareLookupConsume.canonical_output_off lv hl tanf lab hpp hrec
      q hq hqp hpos
  have haddr : bitWord (fun k ↦ out (v "addrBase" + k)) (v "w4") = p.2.1 := by
    apply bitWord_congr
    intro k hk
    exact hoff _ (by omega) (Or.inl (by omega)) (by intro j hj; omega)
  have hword : ∀ k < v "f" + 1, p.2.2.testBit k = (table p.2.1).testBit k := by
    intro k hk
    exact (testBit_bitWord _ _ _ hk).trans (hin.2.2.2 k hk)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact (hoff _ (by omega) (Or.inl (by omega)) (by intro j hj; omega)).trans (hin.1 k hk)
  · intro k hk
    have hf := recSub_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    exact (hoff _ hf (Or.inr (by omega)) (by intro j hj; omega)).trans (hin.2.1 k hk)
  · intro k hk
    have hf := recMx1_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
    exact (hoff _ hf (Or.inr (by omega)) (by intro j hj; omega)).trans (hin.2.2.1 k hk)
  · intro k hk
    change out (v "accBase" + 3 * k) = _
    rw [haddr]
    change HoareLookupWriters.label lv p.1 p.2.1
      (xorNN (lv "W") p.2.2 (AnfFold.anfFoldN tanf (lv "a") (lv "W")
        (lv "tOff") p.2.1 (2 ^ lv "a"))) (lv "posBase" + lv "posStride" * k) = _
    rw [HoareLookupWriters.label_position lv hl _ _ _ k hk]
    change (xorNN (v "f" + 1) p.2.2 _).testBit k =
      (xorNN (v "f" + 1) (table p.2.1) _).testBit k
    rw [testBit_xorNN p.2.2 _ _ k hk, testBit_xorNN (table p.2.1) _ _ k hk, hword k hk]
    rfl

#verify_clean mx_lookup_post_input


theorem mx_input_of_lookup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (v "w4"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lk v, lab x (v "cb" + k) = false)
    (hpost : ∀ x ∈ S, mxSubInput v table
      (HoareLookupConsume.familyLabel false (HoareLoop4LookupContract.values v)
        (arrAt aenv "Tanf")
        (HoareLookupConsume.canonical (HoareLoop4LookupContract.values v) (lab x))))
    (row : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4LookupContract.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
      (v "dim") (lookup1Cmd v aenv)) :
    ∀ i j : Fin (2 ^ v "dim"),
      c_eval (lookup1Cmd v aenv) (superOf (v "dim") S a lab) i j ≠ 0 →
        mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j) := by
  let lv := HoareLoop4LookupContract.values v
  let rs := HoareAddNoCarryCoherent.recs (v "cb") (lk v)
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have hend : v "cb" + lk v = recordBase v := by have := (HoareLoop4StepCoherent.bands v h).1; omega
  have hfit : v "cb" + lk v ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by have := h.f1; omega, by simp⟩)
    omega
  have hcb : v "ppBase" + 2 ^ (v "w4") ≤ v "cb" := h.pp_top.trans h.top_cb
  have he := HoareLookupConsume.row_on_superposition F (HoareLookupWriters.argumentCtx c lv)
    lv (HoareLookupWriters.argumentCtx_values c lv)
    (HoareLoop4LookupContract.lookup_layout v h.guard)
    (arrAt aenv "Tanf") ht S a lab hpp hrec rs
    (by
      intro q hlo hhi
      change v "cb" ≤ q at hlo
      change q < v "cb" + lk v at hhi
      exact (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - v "cb", by omega, by omega⟩)
    (lookup1Cmd v aenv) row
  exact mx_input_of_marginal v h table rs (by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega) _ (c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)) S a _ he hpost

#verify_clean mx_input_of_lookup

/-- Lift the source postcondition to support of the actual subtraction output. -/
theorem mx_subtraction_graph_entries (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (input : DensityMat (v "dim")) (hpos : input.PosSemidef) (table : Nat → Nat)
    (hin : ∀ i j : Fin (2 ^ v "dim"), input i j ≠ 0 →
      mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j))
    (C : BaseCom (v "dim"))
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") C)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
    let rho := c_eval C input
    ∀ i j : Fin (2 ^ v "dim"), rho i j ≠ 0 →
      (∀ k < v "f" + 1, labelOf (v "dim") i (recordBase v + v "f" + k) = false) ∧
      (∀ k < v "f" + 1, labelOf (v "dim") i (v "accBase" + 3 * k) =
        (table (Loop4FirstReadoutGraph.address v (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)))).testBit k) ∧
      (∀ k < v "f" + 1, labelOf (v "dim") j (recordBase v + v "f" + k) = false) ∧
      (∀ k < v "f" + 1, labelOf (v "dim") j (v "accBase" + 3 * k) =
        (table (Loop4FirstReadoutGraph.address v (ReadoutGraphCaller.canonical rv (labelOf (v "dim") j)))).testBit k) :=
    by
  dsimp only
  let readBase := recordBase v + v "f"
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v readBase)
  let rs := HoareAddNoCarryCoherent.recs (recordBase v) (v "f")
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have hrel : v "cb" ≤ recordBase v := by have := (HoareLoop4StepCoherent.bands v h).1; omega
  have hr : v "cb" ≤ readBase := by dsimp [readBase]; omega
  have he := h.f1
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hpt := h.pp_top
  have ht := h.top_cb
  have hrfit : readBase + (v "f" + 1) ≤ v "dim" := by
    have hf' := recMx1_fit v h (readBase + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, rfl⟩)
    omega
  have hg := mx_geometry v h readBase (by omega) hrfit
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "accBase")
      (v "f") (recordBase v) := ⟨by omega, by omega, by dsimp [readBase] at hrfit; omega⟩
  have hm := HoareModAddSubActionConsume.row_on_supported F c _ _ _ _ hv hs input
    (fun i j hij ↦ ⟨⟨(hin i j hij).1.1, (hin i j hij).1.2.1⟩,
      ⟨(hin i j hij).2.1, (hin i j hij).2.2.1⟩⟩) rs
    (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q - recordBase v, by omega, by omega⟩) C row
  have bounds (q : Nat) (hq : q ∈ rs) : recordBase v ≤ q ∧ q < readBase := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    dsimp [readBase]
    omega
  have hins (z : Fin (2 ^ v "dim")) (hz : mxSubInput v table (labelOf (v "dim") z)) :=
    mx_subtracted_inputs v h readBase hr ({z} : Finset (Fin (2 ^ v "dim")))
      (labelOf (v "dim")) table
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using! hz.1)
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using! hz.2.2.1)
      (fun x hx ↦ by simpa only [Finset.mem_singleton.mp hx] using! hz.2.2.2)
  intro i j hij
  apply ReadoutGraphSupport.graph_entries_of_reference rv
    (ReadoutGraphCells.absolute_geometry _ hg) (v "addrBase") (v "w4") (by
      change v "addrBase" + v "w4" ≤ v "dim"
      have := h.pp_dim
      omega) rs
    (fun q hq ↦ by have := bounds q hq; change q < v "dim"; omega) ?_ ?_ ?_
    _ (c_eval_psd_preserving C input hpos) _ hm table
    (fun z ↦ table (Loop4FirstReadoutGraph.address v z)) ?_ ?_ i j hij
  · intro q hq w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hk
    have := bounds q hq
    omega
  · intro q hq k hk
    have := bounds q hq
    change k < v "f" + 1 at hk
    change v "accBase" + 3 * k ≠ q
    omega
  · intro q hq k hk
    have := bounds q hq
    change readBase + k ≠ q
    omega
  · intro f
    exact congrArg table (mx_retained_address v h readBase hr f)
  · intro m
    let L := HoareReadoutContracts.dataCells rv (table m.val) ++
      zeroBandCells readBase (v "f" + 1)
    have hL : ∀ p ∈ L, p.1 < v "dim" := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ReadoutGraphSupport.data_fit rv
          (ReadoutGraphCells.absolute_geometry _ hg) _ p hp
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        omega
    have hlabel (z : Fin (2 ^ v "dim")) (hz : mxSubInput v table (labelOf (v "dim") z))
        (hw : ewWord (v "addrBase") (v "w4")
          (addAct (v "accBase") (v "f" - 1) (labelOf (v "dim") z)) = m.val) :
        ∀ p ∈ L, addAct (v "accBase") (v "f" - 1) (labelOf (v "dim") z) p.1 = p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have he := (hins z hz).2 z (Finset.mem_singleton_self z) k (List.mem_range.mp hk)
        change _ = (table (ewWord (v "addrBase") (v "w4") _)).testBit k at he
        rw [hw] at he
        exact he
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        exact (hins z hz).1 z (Finset.mem_singleton_self z) k hk
    change satCells (v "dim") L (RecordPartition.branch (v "dim") (v "addrBase")
      (v "w4") m (∑ x : Fin (2 ^ v "dim"), ∑ y : Fin (2 ^ v "dim"), input x y •
        outerOf (v "dim") (addAct (v "accBase") (v "f" - 1) (labelOf (v "dim") x))
          (addAct (v "accBase") (v "f" - 1) (labelOf (v "dim") y))))
    simp only [RecordPartition.branch, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    apply satCells_sum
    intro x _
    apply satCells_sum
    intro y _
    by_cases hxy : input x y = 0
    · simp only [hxy, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]
    · apply satCells_smul
      exact ReadoutGraphSupport.branch_pair_cells _ (v "addrBase") (v "w4")
        (by have := h.pp_dim; omega) _ _ m L hL
        (hlabel x (hin x y hxy).1) (hlabel y (hin x y hxy).2)

theorem mx_readout_after_subtraction (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (input : DensityMat (v "dim")) (hpos : input.PosSemidef) (table : Nat → Nat)
    (hin : ∀ i j : Fin (2 ^ v "dim"), input i j ≠ 0 →
      mxSubInput v table (labelOf (v "dim") i) ∧ mxSubInput v table (labelOf (v "dim") j))
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
    let rho := c_eval (subCmd v) input
    let beta : Nat → ℂ := fun z ↦ (table (Loop4FirstReadoutGraph.address v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    ∀ m : Fin (2 ^ (v "f" + 1)),
      RecordPartition.ClassicalOn (v "dim") (recordBase v + v "f") (v "f" + 1)
          (c_eval (.useq (subCmd v) (mx1Cmd v)) input) ∧
        RecordPartition.branch (v "dim") (recordBase v + v "f") (v "f" + 1) m
          (c_eval (.useq (subCmd v) (mx1Cmd v)) input) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "f" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  dsimp only
  let readBase := recordBase v + v "f"
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v readBase)
  let rc := ReadoutGraphSemantic.absoluteContext c (mxVal v readBase)
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hpt := h.pp_top
  have ht := h.top_cb
  have hp := Nat.lt_two_pow_self (n := v "w4")
  have hrel : v "cb" ≤ recordBase v := by have := (HoareLoop4StepCoherent.bands v h).1; omega
  have hrfit : readBase + (v "f" + 1) ≤ v "dim" := by
    have hf' := recMx1_fit v h (readBase + v "f", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, rfl⟩)
    omega
  have hg := ReadoutGraphCells.absolute_geometry (mxVal v readBase)
    (mx_geometry v h readBase (by dsimp [readBase]; omega) hrfit)
  have hs := mx_subtraction_graph_entries F c v h hv input hpos table hin (subCmd v) row
  let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
    Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) 1
  have hexp : c_eval (subCmd v) input =
      ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
        c_eval (subCmd v) input ij.1 ij.2 •
          (graphKet rv (fun z ↦ (table (Loop4FirstReadoutGraph.address v z) : ℂ)) (amp ij.1) *
            (graphKet rv (fun z ↦ (table (Loop4FirstReadoutGraph.address v z) : ℂ)) (amp ij.2))ᴴ) :=
    ReadoutGraphCaller.graph_pair_expansion rv hg (fun z ↦ table (Loop4FirstReadoutGraph.address v z))
      (c_eval (subCmd v) input) hs
  intro m
  have hrow := ReadoutGraphSemantic.state_rows F rc rv
    (ReadoutGraphSemantic.absolute_values c (mxVal v readBase)) rfl
  have hm := ReadoutGraphChannel.mixed_graph F rc rv
    (ReadoutGraphSemantic.absolute_values c (mxVal v readBase)) rfl hg (Nat.zero_le _)
    _ hrow (Finset.univ : Finset (Fin (2 ^ v "dim") × Fin (2 ^ v "dim")))
    (fun ij ↦ c_eval (subCmd v) input ij.1 ij.2)
    (fun ij ↦ amp ij.1) (fun ij ↦ amp ij.2)
    (fun z ↦ (table (Loop4FirstReadoutGraph.address v z) : ℂ)) m
  rw [← hexp] at hm
  exact hm

/-- Compose the three actual calls using their parsed assertions and retained postconditions. -/
theorem mx_readout_after_lookup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (v "w4"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lk v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4LookupContract.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
      (v "dim") (lookup1Cmd v aenv))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "f" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
        (v "tOff") addr (2 ^ (v "w4")))
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
    let rho := c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
      (superOf (v "dim") S a lab)
    let beta : Nat → ℂ := fun z ↦ (outputTable (Loop4FirstReadoutGraph.address v z) : ℂ)
    let amp : Fin (2 ^ v "dim") → Nat → ℂ := fun i ↦
      Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") i)) (1 : ℂ)
    let command : BaseCom (v "dim") := .useq (lookup1Cmd v aenv)
      (.useq (subCmd v) (mx1Cmd v))
    ∀ m : Fin (2 ^ (v "f" + 1)),
      RecordPartition.ClassicalOn (v "dim") (recordBase v + v "f") (v "f" + 1)
          (c_eval command (superOf (v "dim") S a lab)) ∧
        RecordPartition.branch (v "dim") (recordBase v + v "f") (v "f" + 1) m
          (c_eval command (superOf (v "dim") S a lab)) =
          ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
            ((1 / 2 : ℂ) ^ (v "f" + 1) •
              (signedKet rv beta m (amp ij.1) * (signedKet rv beta m (amp ij.2))ᴴ)) := by
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "f" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
        (v "tOff") addr (2 ^ (v "w4")))
  have hpost := fun x hx ↦ mx_lookup_post_input v h (arrAt aenv "Tanf") table
    (lab x) (hpp x hx) (hrec x hx) (hin x hx)
  have hsupport := mx_input_of_lookup F c v h aenv ht S a lab outputTable
    hpp hrec hpost lookupRow
  exact mx_readout_after_subtraction F c v h hv _ (c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)) outputTable hsupport subRow



#verify_clean mx_subtracted_inputs
#verify_clean mx_subtraction_graph_entries
#verify_clean mx_readout_after_subtraction
#verify_clean mx_readout_after_lookup
#verify_clean mx_subtracted_family

#verify_clean mx_retained_address
#verify_clean mx_table_family

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
