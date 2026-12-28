import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepMxTable

/-!
# Fourth-loop step: add-back and flag readout after the first readout

This module carries the fourth-loop step's add-back sequence and the flag readout after the first
readout, through their parsed rows, on the mixed readout output. `addback_on_readout_matrix` admits
every nonzero matrix entry of the first readout to the parsed add-back row, and
`addback_after_lookup_readout` composes lookup, subtraction, readout and add-back through their
parsed assertions.
-/

set_option autoImplicit false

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
open HoareAddNoCarryLabels (addAct final_read final_rest)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphChannel (graphKet signedKet)
open Matrix
open scoped ComplexOrder BigOperators

section

open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)

def addbackValues (v : String → Nat) : String → Nat
  | "base" => v "accBase"
  | "bits" => v "f"
  | "p" => v "trunc"
  | "cb" => nextBase v
  | "rOff" => v "f"
  | n => v n

/-- Readout clears the add-back operand rail and preserves its other input cells. -/
theorem mx_addback_input (v : String → Nat) (h : Layout v) (f : Nat → Bool) (b m : Nat)
    (hw : ∀ k < v "f" + 1, f (v "accBase" + (3 * k + 1)) = b.testBit k)
    (hc : ∀ k < v "f" + 1, f (v "accBase" + (3 * k + 2)) = false)
    (hf : f (flag v) = false)
    (hz : ∀ k < v "f" + 1, f (nextBase v + k) = false) :
    ∀ q ∈ HoareModAddBackPlacement.input (v "accBase") (v "f")
      (nextBase v) (v "f") b,
      HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
        (v "f" + 1) m f q.1 = q.2 := by
  have ha := (acc_addr v h)
  have hp := h.addr_pp
  have ht := h.pp_top
  have hcb := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  have haddr : v "addrBase" ≤ recordBase v := by omega
  have off (q : Nat) (hd : ∀ k < v "f" + 1, q ≠ v "accBase" + 3 * k)
      (hr : ∀ k < v "f" + 1, q ≠ recordBase v + v "f" + k) :
      HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
        (v "f" + 1) m f q = f q :=
    HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · dsimp only
    rw [off _ (by unfold ModAddBackRow.flagW; omega)
      (by unfold ModAddBackRow.flagW; omega)]
    simpa only [ModAddBackRow.flagW, flag, Nat.add_assoc] using! hf
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
    simp only [HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, List.mem_append,
      List.mem_map, List.mem_range] at hp'
    rcases hp' with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · dsimp only
      simpa only [Nat.zero_testBit] using!
        (HoareXReadoutInstrument.branch_data (v "accBase") 3 (recordBase v + v "f")
          (v "f" + 1) m f (by decide) (by omega) k hk)
    · dsimp only
      rw [off _ (by omega) (by omega)]
      exact hw k hk
    · dsimp only
      rw [off _ (by omega) (by omega)]
      simpa only [Nat.zero_testBit] using! hc k hk
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hq
      dsimp only
      rw [off _ (by omega) (by omega)]
      exact hz k (by omega)
    · have eq : q = (nextBase v + v "f", false) := by
        simpa only [List.mem_singleton] using! hq
      subst q
      dsimp only
      rw [off _ (by omega) (by omega)]
      exact hz (v "f") (by omega)

#verify_clean mx_addback_input

/-- Admit the mixed readout labels to the actual add-back sequence through its source row. -/
theorem addback_after_readout_mixture (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : ∀ n, c.lookupVar n = (addbackValues v n : ℂ))
    (hr : c.recBase = 3 * (v "f" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading c amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    {I J : Type} (S : Finset I) (T : Finset J) (p : J → ℂ) (a a' : J → I → ℂ)
    (f : I → Nat → Bool) (b : I → Nat) (hb : ∀ i ∈ S, b i < 2 ^ (v "f" + 1))
    (hw : ∀ i ∈ S, ∀ k < v "f" + 1,
      f i (v "accBase" + (3 * k + 1)) = (b i).testBit k)
    (hcarr : ∀ i ∈ S, ∀ k < v "f" + 1, f i (v "accBase" + (3 * k + 2)) = false)
    (hflag : ∀ i ∈ S, f i (flag v) = false)
    (hz : ∀ i ∈ S, ∀ k < v "f" + 1, f i (nextBase v + k) = false)
    (beta : Nat → ℂ) (readout : Fin (2 ^ (v "f" + 1)))
    (rs : List Nat) (hcover : ∀ w, nextBase v ≤ w →
      w < nextBase v + v "f" → w ∈ rs) (m : Fin (2 ^ 1)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
    let phase := fun i ↦ ReadoutGraphFamily.sign (v "f" + 1) readout.val
      (ReadoutGraphValues.word (v "f" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let lab := fun i ↦ HoareXReadoutInstrument.branch (v "accBase") 3
      (recordBase v + v "f") (v "f" + 1) readout.val (f i)
    let ik := fun amp : I → ℂ ↦ ∑ i ∈ S, amp i •
      ReadoutGraphChannel.signedKet rv beta readout
        (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)
    let ok := fun amp : I → ℂ ↦ ∑ i ∈ S,
      (amp i * phase i * (-1 : ℂ) ^ (m.val * wrap (v "f") (b i))) •
        f_to_vec (v "dim") (label (v "accBase") (v "f")
          (nextBase v) (v "f") (bitWord (lab i) (v "dim"))
          (result (v "f") (v "trunc") (b i)) m.val)
    let C := .useq (cxFCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (measCmd v) (fixCmd v))))
    RecordPartition.ClassicalOn (v "dim") (fixSlot v) 1
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixSlot v) 1 m
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ)))) =
        ∑ j ∈ T, p j • forgetRest (v "dim") rs
          ((1 / 2 : ℂ) • (ok (a j) * (ok (a' j))ᴴ)) := by
  have rows : underBinders ResourceProof.gDefs (F + 1)
      HoareModAddBackSource.row.binders.tail c (fun cc ↦
        SProp'.holds ResourceProof.gDefs (F + 1) cc HoareModAddBackSource.row.requires →
          SourceRowAt HoareModAddBackSource.row ResourceProof.gDefs (F + 1) cc (v "dim")
            (HoareModAddBackPlacement.command (v "dim") (v "accBase") (v "f")
              (v "trunc") (nextBase v) (v "f"))) := by
    rw [HoareModAddBackSource.binders_shape]
    intro r hrange amp hreq
    have rlt : r < 2 := by
      change r < toN (SExpr.evalF ResourceProof.gDefs (F + 1) c (.lit 2)) at hrange
      rwa [valN_toN (evalF_lit_any ResourceProof.gDefs (F + 1) c 2)] at hrange
    have hchild := HoareModAddBackSource.at_from_child F _ _
      (HoareModAddBackDelta.reading_values c (addbackValues v) amp r hc) hr rlt hreq
      (callees ⟨r, rlt⟩ amp)
    exact hchild
  intro rv phase lab ik ok C
  have hg : HoareReadoutContracts.Geometry rv := by
    apply ReadoutGraphCells.absolute_geometry
    apply mx_geometry v h
    · have := h.addr_pp
      have := h.pp_top
      have := h.top_cb
      have := Nat.lt_two_pow_self (n := v "w4")
      obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
      have hrel : v "cb" ≤ recordBase v := by omega
      change v "addrBase" ≤ recordBase v + v "f"
      omega
    · have hf' := recMx1_fit v h (recordBase v + v "f" + v "f", false)
        ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, rfl⟩)
      dsimp only at hf'
      omega
  have hik : ik = fun amp ↦ ∑ i ∈ S, (amp i * phase i) • f_to_vec (v "dim") (lab i) := by
    funext amp
    change (∑ i ∈ S, amp i • ReadoutGraphChannel.signedKet rv beta readout
        (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)) = _
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    exact (congrArg (amp i • ·) (ReadoutGraphCaller.signedKet_basis rv hg _ _ _)).trans
      (smul_smul _ _ _)
  have hh := HoareLoop3AddBackFamily.row_on_label_mixture F c (addbackValues v) hc
    (HoareLoop4AdderReadout.addback_layout v h.guard) hr S T p (fun j i ↦ a j i * phase i)
    (fun j i ↦ a' j i * phase i) lab b hb
    (fun i hi ↦ mx_addback_input v h (f i) (b i) readout.val
      (hw i hi) (hcarr i hi) (hflag i hi) (hz i hi)) rs hcover _ rows m
  have hC : C = HoareModAddBackPlacement.command (v "dim") (v "accBase") (v "f") (v "trunc")
      (nextBase v) (v "f") := addback_eq v
  clear_value ik C
  subst hik hC
  exact hh

#verify_clean addback_after_readout_mixture

end

section

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open HoareLoop4StepLowering
open HoareAddNoCarryLabels (addAct final_carry final_rest)
open FormalRV.QParamSpec.Hoare (fit_app)
open scoped BigOperators ComplexOrder

/-- The subtraction assertion preserves the clean cells needed by the next add-back. -/
theorem mx_subtraction_addback_clean_with_cells (F : Nat) (c : Ctx)
    (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (extra : List (Nat × Bool))
    (hExtra : ∀ p ∈ extra, p.1 < v "dim" ∧
      (fixSlot v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (v "w4"))))
    (rho : DensityMat (v "dim"))
    (hin : satCells (v "dim")
      ((carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v) rho)
    (row : underBinders ResourceProof.gDefs F HoareModAddSubCoherent.row.binders.tail c
      (fun cc ↦ SProp'.holds ResourceProof.gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row ResourceProof.gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra)
      (c_eval (subCmd v) rho) := by
  classical
  let L := carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h))
      (recAB_fit v h)) (recFix_fit v h)) (fun p hp ↦ (hExtra p hp).1)
  have hpre := fit_app hL (recSub_fit v h)
  have carry (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2)
      (k : Nat) (hk : k < v "f" + 1) : f (v "accBase" + (3 * k + 2)) = false := by
    have hh := hf _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr
        ⟨k, hk, rfl⟩))))))
    simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
  have records (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2)
      (k : Nat) (hk : k < v "f") : f (recordBase v + k) = false :=
    hf _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  have ell := h.f1
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  let rs := HoareAddNoCarryCoherent.recs (recordBase v) (v "f")
  have bounds (q : Nat) (hq : q ∈ rs) : recordBase v ≤ q ∧ q < recordBase v + v "f" := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hfit : recordBase v + v "f" ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v + (v "f" - 1), false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "f" - 1, by omega, rfl⟩)
    omega
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "accBase")
      (v "f") (recordBase v) := ⟨by omega, by omega, hfit⟩
  have hd : ∀ p ∈ L, ∀ q ∈ rs, p.1 ≠ q := by
    intro p hp q hq
    have hq' := bounds q hq
    simp only [L, carryZ, flagC, recAB, recFix, flag, ModAddBackRow.flagW, fixSlot,
      List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe
    all_goals try have he := hExtra _ hpe; dsimp only [fixSlot] at he
    all_goals try dsimp only
    all_goals omega
  have HoareLoop4Family.outputTemplate (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2) :
      ∀ p ∈ L, addAct (v "accBase") (v "f" - 1) f p.1 = p.2 := by
    have hc (k : Nat) (hk : k ≤ (v "f" - 1) + 1) :
        f (v "accBase" + 3 * k + 2) = false := by
      simpa only [Nat.add_assoc] using carry f hf k (by omega)
    intro p hp
    have hf' := hf p (List.mem_append_left _ hp)
    simp only [L, carryZ, flagC, recAB, recFix, flag, ModAddBackRow.flagW, fixSlot,
      List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe
    · simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        final_carry (v "accBase") (v "f" - 1) f hc k (by omega)
    all_goals try have he := hExtra _ hpe; dsimp only [fixSlot] at he
    all_goals
      try dsimp only at hf' ⊢
      rw [final_rest _ _ _ hc _ (by intro k hk; omega)]
      exact hf'
  exact HoareModAddSubActionConsume.row_on_cells F c _ _ _ _ hv hs
    (L ++ recSub v) L hpre hL carry records HoareLoop4Family.outputTemplate rs
    (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q - recordBase v, by omega, by omega⟩)
    (fun q hq ↦ by have := bounds q hq; omega) hd (subCmd v) row rho hin

#verify_clean mx_subtraction_addback_clean_with_cells

end

section

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ResourceProof (gDefs)
open scoped ComplexOrder

/-- The actual lookup and subtraction calls supply the next add-back's clean cells. -/
theorem mx_lookup_subtraction_addback_clean_with_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (extra : List (Nat × Bool))
    (hExtra : ∀ p ∈ extra, p.1 < v "dim" ∧
      (fixSlot v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (v "w4"))))
    (hExtraPP : ∀ p ∈ extra, v "ppBase" ≤ p.1 → p.1 < v "ppBase" + 2 ^ (v "w4") →
      p.2 = false)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (lab : I → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (v "w4"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lk v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v, lab x p.1 = p.2)
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4LookupContract.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
      (v "dim") (lookup1Cmd v aenv))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra)
      (c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  let lv := HoareLoop4LookupContract.values v
  let L := (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v
  let rs := HoareAddNoCarryCoherent.recs (v "cb") (lk v)
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h))
      (recAB_fit v h)) (recFix_fit v h)) (fun p hp ↦ (hExtra p hp).1)) (recSub_fit v h)
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht' := h.top_cb
  have he := h.f1
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hrel : v "cb" ≤ recordBase v := by omega
  have hend : v "cb" + lk v = recordBase v := by have := (HoareLoop4StepCoherent.bands v h).1; omega
  have hfit : v "cb" + lk v ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    omega
  have bounds (q : Nat) (hq : q ∈ rs) : v "cb" ≤ q ∧ q < recordBase v := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hoff : ∀ p ∈ L,
      ((p.1 < lv "ppBase" ∨ lv "ppBase" + 2 ^ lv "a" ≤ p.1) ∧
        ∀ j < lv "W", p.1 ≠ lv "posBase" + lv "posStride" * j) ∨
      (lv "ppBase" ≤ p.1 ∧ p.1 < lv "ppBase" + 2 ^ lv "a" ∧ p.2 = false) := by
    intro p hp'
    change ((p.1 < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ p.1) ∧
      ∀ j < v "f" + 1, p.1 ≠ v "accBase" + 3 * j) ∨
      (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (v "w4") ∧ p.2 = false)
    by_cases hpp' : v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (v "w4")
    · right
      refine ⟨hpp'.1, hpp'.2, ?_⟩
      rcases List.mem_append.mp hp' with hp' | hsub
      · rcases List.mem_append.mp hp' with hcore | hpe
        · exfalso
          simp only [carryZ, flagC, recAB, recFix, flag, ModAddBackRow.flagW, fixSlot,
            List.mem_append,
            FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
              List.mem_singleton] at hcore
          rcases hcore with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) <;>
            dsimp only at hpp' <;> omega
        · exact hExtraPP p hpe hpp'.1 hpp'.2
      · exfalso
        obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hsub
        dsimp only at hpp'
        omega
    left
    simp only [L, carryZ, flagC, recAB, recFix, recSub, flag, ModAddBackRow.flagW, fixSlot,
      List.mem_append,
      FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
        List.mem_singleton] at hp'
    rcases hp' with ((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe) | ⟨k, hk, rfl⟩
    all_goals try have he := hExtra _ hpe; dsimp only [fixSlot] at he
    all_goals
      try dsimp only at hpp' ⊢
      constructor
      · first | exact Or.inl (by omega) | exact Or.inr (by omega)
      · intro j hj
        omega
  have hdis : ∀ p ∈ L, ∀ q ∈ rs, p.1 ≠ q := by
    intro p hp' q hq
    have := bounds q hq
    simp only [L, carryZ, flagC, recAB, recFix, recSub, flag, ModAddBackRow.flagW, fixSlot,
      List.mem_append,
      FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
        List.mem_singleton] at hp'
    rcases hp' with ((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe) | ⟨k, hk, rfl⟩
    all_goals try have he := hExtra _ hpe; dsimp only [fixSlot] at he
    all_goals try dsimp only
    all_goals omega
  have hlookup := HoareLookupConsume.row_preserves_cells F
    (HoareLookupWriters.argumentCtx c lv) lv (HoareLookupWriters.argumentCtx_values c lv)
    (HoareLoop4LookupContract.lookup_layout v h.guard) (arrAt aenv "Tanf") ht S a lab hpp hrec
    L hL hin hoff rs (fun q hlo hhi ↦ by
      change v "cb" ≤ q at hlo
      change q < v "cb" + lk v at hhi
      exact (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - v "cb", by omega, by omega⟩)
    (fun q hq ↦ by have := bounds q hq; change q < v "dim"; omega) hdis _ lookupRow
  exact mx_subtraction_addback_clean_with_cells F c v h hv extra hExtra _ hlookup subRow

#verify_clean mx_lookup_subtraction_addback_clean_with_cells

end

section

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ResourceProof (gDefs)
open scoped ComplexOrder

/-- The actual lookup and subtraction calls supply the next add-back's clean cells. -/
theorem mx_lookup_subtraction_addback_clean (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "accBase") (v "f") (recordBase v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (lab : I → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (v "w4"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lk v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v, lab x p.1 = p.2)
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4LookupContract.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4LookupContract.values v))
      (v "dim") (lookup1Cmd v aenv))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v)
      (c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  simpa only [List.append_nil] using
    mx_lookup_subtraction_addback_clean_with_cells F c v h hv [] (by simp) (by simp) aenv ht
      S a lab
      hpp hrec (by simpa only [List.append_nil] using hin) lookupRow subRow

#verify_clean mx_lookup_subtraction_addback_clean

end

section

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open HoareLoop4StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Admit every nonzero matrix entry of the first readout to the parsed add-back row. -/
theorem addback_on_readout_matrix (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : ∀ n, c.lookupVar n = (addbackValues v n : ℂ))
    (hr : c.recBase = 3 * (v "f" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading c amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rho : DensityMat (v "dim"))
    (hclean : satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v) rho)
    (weight : ℂ) (beta : Nat → ℂ) (readout : Fin (2 ^ (v "f" + 1)))
    (rs : List Nat) (hcover : ∀ w, nextBase v ≤ w →
      w < nextBase v + v "f" → w ∈ rs) (m : Fin (2 ^ 1)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "accBase" + (3 * k + 1))) (v "f" + 1)
    let ik := fun i ↦ ReadoutGraphChannel.signedKet rv beta readout
      (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)
    let phase := fun i ↦ ReadoutGraphFamily.sign (v "f" + 1) readout.val
      (ReadoutGraphValues.word (v "f" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let lab := fun i ↦ HoareXReadoutInstrument.branch (v "accBase") 3
      (recordBase v + v "f") (v "f" + 1) readout.val (f i)
    let ok := fun i ↦ (phase i * (-1 : ℂ) ^ (m.val * wrap (v "f") (b i))) •
      f_to_vec (v "dim") (label (v "accBase") (v "f")
        (nextBase v) (v "f") (bitWord (lab i) (v "dim"))
        (result (v "f") (v "trunc") (b i)) m.val)
    let C : BaseCom (v "dim") := .useq (cxFCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (measCmd v) (fixCmd v))))
    RecordPartition.ClassicalOn (v "dim") (fixSlot v) 1
        (c_eval C (∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * weight) • (ik ij.1 * (ik ij.2)ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixSlot v) 1 m
        (c_eval C (∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * weight) • (ik ij.1 * (ik ij.2)ᴴ)))) =
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * weight) • forgetRest (v "dim") rs
            ((1 / 2 : ℂ) • (ok ij.1 * (ok ij.2)ᴴ)) := by
  classical
  let L := carryZ v ++ flagC v ++ recAB v ++ recFix v
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recAB_fit v h))
      (recFix_fit v h)
  intro rv f b ik phase lab ok C
  have meets := ReadoutGraphSupport.meets_of_satCells_entry L hL rho hclean
  have pair (i j : Fin (2 ^ v "dim")) (hij : rho i j ≠ 0) :
      RecordPartition.ClassicalOn (v "dim") (fixSlot v) 1 (c_eval C (ik i * (ik j)ᴴ)) ∧
        forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixSlot v) 1 m
          (c_eval C (ik i * (ik j)ᴴ))) =
          forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok i * (ok j)ᴴ)) := by
    let f' := fun z : Bool ↦ if z then f j else f i
    let b' := fun z : Bool ↦ if z then b j else b i
    have hf (z : Bool) : ∀ p ∈ L, f' z p.1 = p.2 := by
      cases z
      · exact (meets i j hij).1
      · exact (meets i j hij).2
    have hb' (z : Bool) : b' z < 2 ^ (v "f" + 1) := by
      cases z <;> exact bitWord_lt _ _
    have hw (z : Bool) (k : Nat) (hk : k < v "f" + 1) :
        f' z (v "accBase" + (3 * k + 1)) = (b' z).testBit k := by
      have hw0 (n : Fin (2 ^ v "dim")) :
          f n (v "accBase" + (3 * k + 1)) = (b n).testBit k :=
        (testBit_bitWord (fun k ↦ f n (v "accBase" + (3 * k + 1))) _ _ hk).symm
      cases z
      · exact hw0 i
      · exact hw0 j
    have carr (z : Bool) (k : Nat) (hk : k < v "f" + 1) :
        f' z (v "accBase" + (3 * k + 2)) = false := by
      have hs := hf z _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _
        _ _).mpr ⟨k, hk, rfl⟩))))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! hs
    have flag0 (z : Bool) : f' z (flag v) = false :=
      hf z _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self)))
    have rec0 (z : Bool) (k : Nat) (hk : k < v "f" + 1) :
        f' z (nextBase v + k) = false := by
      by_cases he : k < v "f"
      · exact hf z _ (List.mem_append_left _ (List.mem_append_right _
          ((mem_zeroBandCells _ _ _).mpr ⟨k, he, rfl⟩)))
      · have heq : k = v "f" := by omega
        subst k
        have hs := hf z _ (List.mem_append_right _ List.mem_cons_self)
        simpa only [fixSlot, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! hs
    have hp := addback_after_readout_mixture F c v h hc hr callees
      (Finset.univ : Finset Bool) ({()} : Finset Unit) (fun _ ↦ 1)
      (fun _ ↦ Pi.single false 1) (fun _ ↦ Pi.single true 1) f' b'
      (fun z _ ↦ hb' z) (fun z _ ↦ hw z) (fun z _ ↦ carr z)
      (fun z _ ↦ flag0 z) (fun z _ ↦ rec0 z) beta readout rs hcover m
    have ket (g : Bool → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ) (t : Bool) :
        ∑ z, (Pi.single t 1 : Bool → ℂ) z • g z = g t := by
      cases t <;> simp
    have phased (g : Bool → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ) (s w : Bool → ℂ) (t : Bool) :
        ∑ z, ((Pi.single t 1 : Bool → ℂ) z * s z * w z) • g z = (s t * w t) • g t := by
      cases t <;> simp
    have hin := congrArg₂ (fun x y : Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ ↦ x * yᴴ)
      (ket (fun z ↦ ReadoutGraphChannel.signedKet rv beta readout
        (Pi.single (ReadoutGraphCaller.canonical rv (f' z)) 1)) false)
      (ket (fun z ↦ ReadoutGraphChannel.signedKet rv beta readout
        (Pi.single (ReadoutGraphCaller.canonical rv (f' z)) 1)) true)
    have amplitude := phased
      (fun z ↦ f_to_vec (v "dim") (label (v "accBase") (v "f")
        (nextBase v) (v "f")
        (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3
          (recordBase v + v "f") (v "f" + 1) readout.val (f' z)) (v "dim"))
        (result (v "f") (v "trunc") (b' z)) m.val))
      (fun z ↦ ReadoutGraphFamily.sign (v "f" + 1) readout.val
        (ReadoutGraphValues.word (v "f" + 1)
          (beta (ReadoutGraphCaller.canonical rv (f' z)))))
      (fun z ↦ (-1 : ℂ) ^ (m.val * wrap (v "f") (b' z)))
    have hout := congrArg₂ (fun x y : Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ ↦
      forgetRest (v "dim") rs ((1 / 2 : ℂ) • (x * yᴴ))) (amplitude false) (amplitude true)
    have one (u : DensityMat (v "dim")) :
        ∑ _j ∈ ({()} : Finset Unit), (1 : ℂ) • u = u := by
      rw [Finset.sum_singleton, one_smul]
    have hsum := (one _).trans hin
    exact ⟨(congrArg (fun s ↦ RecordPartition.ClassicalOn (v "dim") (fixSlot v) 1 (c_eval C s))
        hsum).mp hp.1,
      (congrArg (fun s ↦ forgetRest (v "dim") rs
        (RecordPartition.branch (v "dim") (fixSlot v) 1 m (c_eval C s))) hsum).symm.trans
          (hp.2.trans ((one _).trans hout))⟩
  let T := Finset.univ.filter
    (fun ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim") ↦ rho ij.1 ij.2 ≠ 0)
  have restrict (u : (Fin (2 ^ v "dim") × Fin (2 ^ v "dim")) → DensityMat (v "dim")) :
      (∑ ij ∈ T, (rho ij.1 ij.2 * weight) • u ij) =
        ∑ ij, (rho ij.1 ij.2 * weight) • u ij := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ij _
    by_cases he : rho ij.1 ij.2 = 0 <;> simp [he]
  have hm := RecordMixtureConsume.row_on_sum (v "dim") (fixSlot v) 1 C T
    (fun ij ↦ rho ij.1 ij.2 * weight) (fun ij ↦ ik ij.1 * (ik ij.2)ᴴ) rs m
    (fun ij ↦ forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok ij.1 * (ok ij.2)ᴴ)))
    (fun ij sigma ↦ sigma = ik ij.1 * (ik ij.2)ᴴ) (fun _ _ ↦ rfl)
    (fun ij hij sigma he ↦ by
      subst sigma
      exact pair ij.1 ij.2 (Finset.mem_filter.mp hij).2)
  have hin := restrict (fun ij ↦ ik ij.1 * (ik ij.2)ᴴ)
  have hout := restrict
    (fun ij ↦ forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok ij.1 * (ok ij.2)ᴴ)))
  clear_value ik ok C
  exact ⟨(congrArg (fun s ↦ RecordPartition.ClassicalOn (v "dim") (fixSlot v) 1 (c_eval C s))
      hin).mp hm.1,
    (congrArg (fun s ↦ forgetRest (v "dim") rs
      (RecordPartition.branch (v "dim") (fixSlot v) 1 m (c_eval C s))) hin).symm.trans
        (hm.2.trans hout)⟩

#verify_clean addback_on_readout_matrix

end

section

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ResourceProof (gDefs)
open HoareLoop4StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Compose lookup, subtraction, readout and add-back through their parsed assertions. -/
theorem addback_after_lookup_readout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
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
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
    (clean : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v, lab x p.1 = p.2)
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "f" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rs : List Nat) (hcover : ∀ w, nextBase v ≤ w →
      w < nextBase v + v "f" → w ∈ rs) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "f" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
        (v "tOff") addr (2 ^ (v "w4")))
    let beta : Nat → ℂ := fun z ↦ (outputTable (Loop4FirstReadoutGraph.address v z) : ℂ)
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "accBase" + (3 * k + 1))) (v "f" + 1)
    let rho := c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
      (superOf (v "dim") S a lab)
    let phase := fun (r : Fin (2 ^ (v "f" + 1))) i ↦
      ReadoutGraphFamily.sign (v "f" + 1) r.val
        (ReadoutGraphValues.word (v "f" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let outLabel := fun (r : Fin (2 ^ (v "f" + 1))) i ↦
      HoareXReadoutInstrument.branch (v "accBase") 3
        (recordBase v + v "f") (v "f" + 1) r.val (f i)
    let ok := fun (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) i ↦
      (phase r i * (-1 : ℂ) ^ (m.val * wrap (v "f") (b i))) •
        f_to_vec (v "dim") (label (v "accBase") (v "f")
          (nextBase v) (v "f") (bitWord (outLabel r i) (v "dim"))
          (result (v "f") (v "trunc") (b i)) m.val)
    let C : BaseCom (v "dim") := .useq (cxFCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (measCmd v) (fixCmd v))))
    let headCmd : BaseCom (v "dim") := .useq (lookup1Cmd v aenv)
      (.useq (subCmd v) (mx1Cmd v))
    forgetRest (v "dim") rs (c_eval (.useq headCmd C) (superOf (v "dim") S a lab)) =
      ∑ r : Fin (2 ^ (v "f" + 1)), ∑ m : Fin (2 ^ 1),
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * (1 / 2 : ℂ) ^ (v "f" + 1)) •
            forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok r m ij.1 * (ok r m ij.2)ᴴ)) := by
  classical
  dsimp only
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "f" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
      (v "tOff") addr (2 ^ (v "w4")))
  let beta : Nat → ℂ := fun z ↦ (outputTable (Loop4FirstReadoutGraph.address v z) : ℂ)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (recordBase v + v "f"))
  let rho := c_eval (.useq (lookup1Cmd v aenv) (subCmd v))
    (superOf (v "dim") S a lab)
  let C : BaseCom (v "dim") := .useq (cxFCmd v) (.useq (condAddCmd v)
    (.useq (hCmd v) (.useq (measCmd v) (fixCmd v))))
  let headCmd : BaseCom (v "dim") := .useq (lookup1Cmd v aenv)
    (.useq (subCmd v) (mx1Cmd v))
  let sigma := c_eval headCmd (superOf (v "dim") S a lab)
  have hclean := mx_lookup_subtraction_addback_clean F c v h hv aenv ht S a lab
    hpp hrec clean lookupRow subRow
  have hr := mx_readout_after_lookup F c v h hv aenv ht S a lab table
    hpp hrec hin lookupRow subRow
  have hp (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) :=
    addback_on_readout_matrix F cAB v h hcAB hrAB callees rho hclean
      ((1 / 2 : ℂ) ^ (v "f" + 1)) beta r rs hcover m
  have he (r : Fin (2 ^ (v "f" + 1))) :
      RecordPartition.branch (v "dim") (recordBase v + v "f") (v "f" + 1) r sigma =
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * (1 / 2 : ℂ) ^ (v "f" + 1)) •
            (ReadoutGraphChannel.signedKet rv beta r
              (Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") ij.1)) 1) *
              (ReadoutGraphChannel.signedKet rv beta r
                (Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") ij.2)) 1))ᴴ) := by
    simpa only [smul_smul] using! (hr r).2
  change forgetRest (v "dim") rs (c_eval C sigma) = _
  apply RecordPartition.marginal_of_branch_rows
    (Pm := fun r tau ↦ tau =
      RecordPartition.branch (v "dim") (recordBase v + v "f") (v "f" + 1) r sigma)
    rs _ (hr 0).1 (fun _ ↦ rfl)
  intro r tau htau
  subst tau
  rw [he]
  exact (RecordPartition.forgotten_branches_reconstruct (v "dim") (fixSlot v) 1 rs _
    (hp r 0).1).trans (Finset.sum_congr rfl (fun m _ ↦ (hp r m).2))

#verify_clean addback_after_lookup_readout

end

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
