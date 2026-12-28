import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells.Step

/-!
# `gUnloop3Step`: the add-back after the readout

Readout clears the add-back operand rail and preserves its other input cells
(`mx_addback_input`); the mixed readout labels are admitted to the actual add-back sequence
(`addback_after_readout_mixture`); the lookup and subtraction calls supply the next add-back's
clean cells (`mx_lookup_subtraction_addback_clean`); lookup, subtraction, readout and add-back
compose through their parsed assertions (`addback_after_lookup_readout`); and the four primitive
flag corrections carry a retained pair mixture through to the second flag correction
(`flag_dance_marginal`, `flag_after_lookup_readout`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets gU3SReq)
open HoareUnloop3StepLowering
open HoareTailRow (triple_lists satCells_append_iff triple_of_blockAt)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder BigOperators

open HoareAddNoCarryLabels (addAct final_read final_rest)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphChannel (graphKet signedKet)
open HoareProductFamilyConsume (above)
open HoareProductSuperpositionConsume (canonical)
open GidneyEkera2021.SemanticProof (ppUpto)
open LookupPP (ppAct ppAct_bands relAct)
open GidneyEkera2021.SemanticProof (ppAct_off relAct_off relAct_clears_pp_at_every_k ppUpto)

section

set_option autoImplicit false

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareUnloop3StepLowering
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)

def addbackValues (v : String → Nat) : String → Nat
  | "base" => v "helpBase"
  | "bits" => v "ell"
  | "p" => v "modulus"
  | "cb" => release v + 2 * v "ell" + 1
  | "rOff" => v "ell"
  | n => v n

/-- Readout clears the add-back operand rail and preserves its other input cells. -/
theorem mx_addback_input (v : String → Nat) (h : Layout v) (f : Nat → Bool) (b m : Nat)
    (hw : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 1)) = b.testBit k)
    (hc : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 2)) = false)
    (hf : f (flag v) = false)
    (hz : ∀ k < v "ell" + 1, f (release v + 2 * v "ell" + 1 + k) = false) :
    ∀ q ∈ HoareModAddBackPlacement.input (v "helpBase") (v "ell")
      (release v + 2 * v "ell" + 1) (v "ell") b,
      HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) m f q.1 = q.2 := by
  have ha := h.help_addr
  have hp := h.addr_pp
  have ht := h.pp_top
  have hcb := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have haddr : v "addrBase" ≤ release v := by omega
  have off (q : Nat) (hd : ∀ k < v "ell" + 1, q ≠ v "helpBase" + 3 * k)
      (hr : ∀ k < v "ell" + 1, q ≠ release v + v "ell" + k) :
      HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) m f q = f q :=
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
        (HoareXReadoutInstrument.branch_data (v "helpBase") 3 (release v + v "ell")
          (v "ell" + 1) m f (by decide) (by omega) k hk)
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
    · have eq : q = (release v + 2 * v "ell" + 1 + v "ell", false) := by
        simpa only [List.mem_singleton] using! hq
      subst q
      dsimp only
      rw [off _ (by omega) (by omega)]
      exact hz (v "ell") (by omega)

#verify_clean mx_addback_input

/-- Admit the mixed readout labels to the actual add-back sequence through its source row. -/
theorem addback_after_readout_mixture (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : ∀ n, c.lookupVar n = (addbackValues v n : ℂ))
    (hr : c.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading c amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    {I J : Type} (S : Finset I) (T : Finset J) (p : J → ℂ) (a a' : J → I → ℂ)
    (f : I → Nat → Bool) (b : I → Nat) (hb : ∀ i ∈ S, b i < 2 ^ (v "ell" + 1))
    (hw : ∀ i ∈ S, ∀ k < v "ell" + 1,
      f i (v "helpBase" + (3 * k + 1)) = (b i).testBit k)
    (hcarr : ∀ i ∈ S, ∀ k < v "ell" + 1, f i (v "helpBase" + (3 * k + 2)) = false)
    (hflag : ∀ i ∈ S, f i (flag v) = false)
    (hz : ∀ i ∈ S, ∀ k < v "ell" + 1, f i (release v + 2 * v "ell" + 1 + k) = false)
    (beta : Nat → ℂ) (readout : Fin (2 ^ (v "ell" + 1)))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs) (m : Fin (2 ^ 1)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let phase := fun i ↦ ReadoutGraphFamily.sign (v "ell" + 1) readout.val
      (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let lab := fun i ↦ HoareXReadoutInstrument.branch (v "helpBase") 3
      (release v + v "ell") (v "ell" + 1) readout.val (f i)
    let ik := fun amp : I → ℂ ↦ ∑ i ∈ S, amp i •
      ReadoutGraphChannel.signedKet rv beta readout
        (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)
    let ok := fun amp : I → ℂ ↦ ∑ i ∈ S,
      (amp i * phase i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))) •
        f_to_vec (v "dim") (label (v "helpBase") (v "ell")
          (release v + 2 * v "ell" + 1) (v "ell") (bitWord (lab i) (v "dim"))
          (result (v "ell") (v "modulus") (b i)) m.val)
    let C := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    RecordPartition.ClassicalOn (v "dim") (fixup v) 1
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixup v) 1 m
        (c_eval C (∑ j ∈ T, p j • (ik (a j) * (ik (a' j))ᴴ)))) =
        ∑ j ∈ T, p j • forgetRest (v "dim") rs
          ((1 / 2 : ℂ) • (ok (a j) * (ok (a' j))ᴴ)) := by
  have rows : underBinders ResourceProof.gDefs (F + 1)
      HoareModAddBackSource.row.binders.tail c (fun cc ↦
        SProp'.holds ResourceProof.gDefs (F + 1) cc HoareModAddBackSource.row.requires →
          SourceRowAt HoareModAddBackSource.row ResourceProof.gDefs (F + 1) cc (v "dim")
            (HoareModAddBackPlacement.command (v "dim") (v "helpBase") (v "ell")
              (v "modulus") (release v + 2 * v "ell" + 1) (v "ell"))) := by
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
      have := Nat.lt_two_pow_self (n := 2 * v "w3")
      have hrel : v "cb" ≤ release v := by unfold release; omega
      change v "addrBase" ≤ release v + v "ell"
      omega
    · have hf' := recMx1_fit v h (release v + v "ell" + v "ell", false)
        ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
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
    (addback_layout v h) hr S T p (fun j i ↦ a j i * phase i)
    (fun j i ↦ a' j i * phase i) lab b hb
    (fun i hi ↦ mx_addback_input v h (f i) (b i) readout.val
      (hw i hi) (hcarr i hi) (hflag i hi) (hz i hi)) rs hcover _ rows m
  have hC : C = HoareModAddBackPlacement.command (v "dim") (v "helpBase") (v "ell") (v "modulus")
      (release v + 2 * v "ell" + 1) (v "ell") := addback_eq v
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
open HoareUnloop3StepLowering
open HoareAddNoCarryLabels (addAct final_carry final_rest)
open FormalRV.QParamSpec.Hoare (fit_app)
open scoped BigOperators ComplexOrder

/-- The subtraction assertion preserves the clean cells needed by the next add-back. -/
theorem mx_subtraction_addback_clean_with_cells (F : Nat) (c : Ctx)
    (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (extra : List (Nat × Bool))
    (hExtra : ∀ p ∈ extra, p.1 < v "dim" ∧
      (fixup v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3"))))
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
      (k : Nat) (hk : k < v "ell" + 1) : f (v "helpBase" + (3 * k + 2)) = false := by
    have hh := hf _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))))
    simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! hh
  have records (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2)
      (k : Nat) (hk : k < v "ell") : f (release v + k) = false :=
    hf _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  have ell := h.ell2
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  let rs := HoareAddNoCarryCoherent.recs (release v) (v "ell")
  have bounds (q : Nat) (hq : q ∈ rs) : release v ≤ q ∧ q < release v + v "ell" := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hfit : release v + v "ell" ≤ v "dim" := by
    have hf := recSub_fit v h (release v + (v "ell" - 1), false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell" - 1, by omega, rfl⟩)
    omega
  have hs : HoareModAddSubCoherent.LayoutAt (v "dim") (v "helpBase")
      (v "ell") (release v) := ⟨by omega, by omega, hfit⟩
  have hd : ∀ p ∈ L, ∀ q ∈ rs, p.1 ≠ q := by
    intro p hp q hq
    have hq' := bounds q hq
    simp only [L, carryZ, flagC, recAB, recFix, flag, fixup,
      List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals try dsimp only
    all_goals omega
  have output (f : Nat → Bool) (hf : ∀ p ∈ L ++ recSub v, f p.1 = p.2) :
      ∀ p ∈ L, addAct (v "helpBase") (v "ell" - 1) f p.1 = p.2 := by
    have hc (k : Nat) (hk : k ≤ (v "ell" - 1) + 1) :
        f (v "helpBase" + 3 * k + 2) = false := by
      simpa only [Nat.add_assoc] using! carry f hf k (by omega)
    intro p hp
    have hf' := hf p (List.mem_append_left _ hp)
    simp only [L, carryZ, flagC, recAB, recFix, flag, fixup,
      List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe
    · simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using!
        final_carry (v "helpBase") (v "ell" - 1) f hc k (by omega)
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals
      try dsimp only at hf' ⊢
      rw [final_rest _ _ _ hc _ (by intro k hk; omega)]
      exact hf'
  exact HoareModAddSubActionConsume.row_on_cells F c _ _ _ _ hv hs
    (L ++ recSub v) L hpre hL carry records output rs
    (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q - release v, by omega, by omega⟩)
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
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ResourceProof (gDefs)
open scoped ComplexOrder

/-- The actual lookup and subtraction calls supply the next add-back's clean cells. -/
theorem mx_lookup_subtraction_addback_clean_with_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (extra : List (Nat × Bool))
    (hExtra : ∀ p ∈ extra, p.1 < v "dim" ∧
      (fixup v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3"))))
    (hExtraPP : ∀ p ∈ extra, v "ppBase" ≤ p.1 → p.1 < v "ppBase" + 2 ^ (2 * v "w3") →
      p.2 = false)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (lab : I → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v, lab x p.1 = p.2)
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra)
      (c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  let lv := lookupValues v (v "tOff") (v "cb")
  let L := (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ extra) ++ recSub v
  let rs := HoareAddNoCarryCoherent.recs (v "cb") (lkRecords v)
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h))
      (recAB_fit v h)) (recFix_fit v h)) (fun p hp ↦ (hExtra p hp).1)) (recSub_fit v h)
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht' := h.top_cb
  have he := h.ell2
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hend : v "cb" + lkRecords v = release v := by unfold lkRecords release; omega
  have hfit : v "cb" + lkRecords v ≤ v "dim" := by
    have hf := recSub_fit v h (release v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    omega
  have bounds (q : Nat) (hq : q ∈ rs) : v "cb" ≤ q ∧ q < release v := by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  have hoff : ∀ p ∈ L,
      ((p.1 < lv "ppBase" ∨ lv "ppBase" + 2 ^ lv "a" ≤ p.1) ∧
        ∀ j < lv "W", p.1 ≠ lv "posBase" + lv "posStride" * j) ∨
      (lv "ppBase" ≤ p.1 ∧ p.1 < lv "ppBase" + 2 ^ lv "a" ∧ p.2 = false) := by
    intro p hp'
    change ((p.1 < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ p.1) ∧
      ∀ j < v "ell" + 1, p.1 ≠ v "helpBase" + 3 * j) ∨
      (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3") ∧ p.2 = false)
    by_cases hpp' : v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3")
    · right
      refine ⟨hpp'.1, hpp'.2, ?_⟩
      rcases List.mem_append.mp hp' with hp' | hsub
      · rcases List.mem_append.mp hp' with hcore | hpe
        · exfalso
          simp only [carryZ, flagC, recAB, recFix, flag, fixup, List.mem_append,
            FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hcore
          rcases hcore with (((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) <;>
            dsimp only at hpp' <;> omega
        · exact hExtraPP p hpe hpp'.1 hpp'.2
      · exfalso
        obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hsub
        dsimp only at hpp'
        omega
    left
    simp only [L, carryZ, flagC, recAB, recFix, recSub, flag, fixup,
      List.mem_append,
      FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hp'
    rcases hp' with ((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe) | ⟨k, hk, rfl⟩
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals
      try dsimp only at hpp' ⊢
      constructor
      · first | exact Or.inl (by omega) | exact Or.inr (by omega)
      · intro j hj
        omega
  have hdis : ∀ p ∈ L, ∀ q ∈ rs, p.1 ≠ q := by
    intro p hp' q hq
    have := bounds q hq
    simp only [L, carryZ, flagC, recAB, recFix, recSub, flag, fixup,
      List.mem_append,
      FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hp'
    rcases hp' with ((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) | hpe) | ⟨k, hk, rfl⟩
    all_goals try have he := hExtra _ hpe; dsimp only [fixup] at he
    all_goals try dsimp only
    all_goals omega
  have hlookup := HoareLookupConsume.row_preserves_cells F
    (HoareLookupWriters.argumentCtx c lv) lv (HoareLookupWriters.argumentCtx_values c lv)
    (lookup_layout v h _ _ (hp.trans ht') hfit) (arrAt aenv "Tanf") ht S a lab hpp hrec
    L hL hin hoff rs (fun q hlo hhi ↦ by
      change v "cb" ≤ q at hlo
      change q < v "cb" + lkRecords v at hhi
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
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ResourceProof (gDefs)
open scoped ComplexOrder

/-- The actual lookup and subtraction calls supply the next add-back's clean cells. -/
theorem mx_lookup_subtraction_addback_clean (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (lab : I → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v, lab x p.1 = p.2)
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v))) :
    satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v)
      (c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
        (superOf (v "dim") S a lab)) := by
  simpa only [List.append_nil] using!
    mx_lookup_subtraction_addback_clean_with_cells F c v h hv [] (by simp) (by simp) aenv ht
      S a lab
      hpp hrec (by simpa only [List.append_nil] using! hin) lookupRow subRow

#verify_clean mx_lookup_subtraction_addback_clean

end

section

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Admit every nonzero matrix entry of the first readout to the parsed add-back row. -/
theorem addback_on_readout_matrix (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hc : ∀ n, c.lookupVar n = (addbackValues v n : ℂ))
    (hr : c.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading c amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rho : DensityMat (v "dim"))
    (hclean : satCells (v "dim") (carryZ v ++ flagC v ++ recAB v ++ recFix v) rho)
    (weight : ℂ) (beta : Nat → ℂ) (readout : Fin (2 ^ (v "ell" + 1)))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs) (m : Fin (2 ^ 1)) :
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
    let ik := fun i ↦ ReadoutGraphChannel.signedKet rv beta readout
      (Pi.single (ReadoutGraphCaller.canonical rv (f i)) 1)
    let phase := fun i ↦ ReadoutGraphFamily.sign (v "ell" + 1) readout.val
      (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let lab := fun i ↦ HoareXReadoutInstrument.branch (v "helpBase") 3
      (release v + v "ell") (v "ell" + 1) readout.val (f i)
    let ok := fun i ↦ (phase i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))) •
      f_to_vec (v "dim") (label (v "helpBase") (v "ell")
        (release v + 2 * v "ell" + 1) (v "ell") (bitWord (lab i) (v "dim"))
        (result (v "ell") (v "modulus") (b i)) m.val)
    let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    RecordPartition.ClassicalOn (v "dim") (fixup v) 1
        (c_eval C (∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * weight) • (ik ij.1 * (ik ij.2)ᴴ))) ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixup v) 1 m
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
      RecordPartition.ClassicalOn (v "dim") (fixup v) 1 (c_eval C (ik i * (ik j)ᴴ)) ∧
        forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (fixup v) 1 m
          (c_eval C (ik i * (ik j)ᴴ))) =
          forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok i * (ok j)ᴴ)) := by
    let f' := fun z : Bool ↦ if z then f j else f i
    let b' := fun z : Bool ↦ if z then b j else b i
    have hf (z : Bool) : ∀ p ∈ L, f' z p.1 = p.2 := by
      cases z
      · exact (meets i j hij).1
      · exact (meets i j hij).2
    have hb' (z : Bool) : b' z < 2 ^ (v "ell" + 1) := by
      cases z <;> exact bitWord_lt _ _
    have hw (z : Bool) (k : Nat) (hk : k < v "ell" + 1) :
        f' z (v "helpBase" + (3 * k + 1)) = (b' z).testBit k := by
      have hw0 (n : Fin (2 ^ v "dim")) :
          f n (v "helpBase" + (3 * k + 1)) = (b n).testBit k :=
        (testBit_bitWord (fun k ↦ f n (v "helpBase" + (3 * k + 1))) _ _ hk).symm
      cases z
      · exact hw0 i
      · exact hw0 j
    have carr (z : Bool) (k : Nat) (hk : k < v "ell" + 1) :
        f' z (v "helpBase" + (3 * k + 2)) = false := by
      have hs := hf z _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hk, rfl⟩))))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! hs
    have flag0 (z : Bool) : f' z (flag v) = false :=
      hf z _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self)))
    have rec0 (z : Bool) (k : Nat) (hk : k < v "ell" + 1) :
        f' z (release v + 2 * v "ell" + 1 + k) = false := by
      by_cases he : k < v "ell"
      · exact hf z _ (List.mem_append_left _ (List.mem_append_right _
          ((mem_zeroBandCells _ _ _).mpr ⟨k, he, rfl⟩)))
      · have heq : k = v "ell" := by omega
        subst k
        have hs := hf z _ (List.mem_append_right _ List.mem_cons_self)
        simpa only [fixup, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! hs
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
      (fun z ↦ f_to_vec (v "dim") (label (v "helpBase") (v "ell")
        (release v + 2 * v "ell" + 1) (v "ell")
        (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3
          (release v + v "ell") (v "ell" + 1) readout.val (f' z)) (v "dim"))
        (result (v "ell") (v "modulus") (b' z)) m.val))
      (fun z ↦ ReadoutGraphFamily.sign (v "ell" + 1) readout.val
        (ReadoutGraphValues.word (v "ell" + 1)
          (beta (ReadoutGraphCaller.canonical rv (f' z)))))
      (fun z ↦ (-1 : ℂ) ^ (m.val * wrap (v "ell") (b' z)))
    have hout := congrArg₂ (fun x y : Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ ↦
      forgetRest (v "dim") rs ((1 / 2 : ℂ) • (x * yᴴ))) (amplitude false) (amplitude true)
    have one (u : DensityMat (v "dim")) :
        ∑ _j ∈ ({()} : Finset Unit), (1 : ℂ) • u = u := by
      rw [Finset.sum_singleton, one_smul]
    have hsum := (one _).trans hin
    exact ⟨(congrArg (fun s ↦ RecordPartition.ClassicalOn (v "dim") (fixup v) 1 (c_eval C s))
        hsum).mp hp.1,
      (congrArg (fun s ↦ forgetRest (v "dim") rs
        (RecordPartition.branch (v "dim") (fixup v) 1 m (c_eval C s))) hsum).symm.trans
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
  have hm := RecordMixtureConsume.row_on_sum (v "dim") (fixup v) 1 C T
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
  exact ⟨(congrArg (fun s ↦ RecordPartition.ClassicalOn (v "dim") (fixup v) 1 (c_eval C s))
      hin).mp hm.1,
    (congrArg (fun s ↦ forgetRest (v "dim") rs
      (RecordPartition.branch (v "dim") (fixup v) 1 m (c_eval C s))) hin).symm.trans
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
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Compose lookup, subtraction, readout and add-back through their parsed assertions. -/
theorem addback_after_lookup_readout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
    (clean : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v, lab x p.1 = p.2)
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
    let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
      (superOf (v "dim") S a lab)
    let phase := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      ReadoutGraphFamily.sign (v "ell" + 1) r.val
        (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let outLabel := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      HoareXReadoutInstrument.branch (v "helpBase") 3
        (release v + v "ell") (v "ell" + 1) r.val (f i)
    let ok := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
      (phase r i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))) •
        f_to_vec (v "dim") (label (v "helpBase") (v "ell")
          (release v + 2 * v "ell" + 1) (v "ell") (bitWord (outLabel r i) (v "dim"))
          (result (v "ell") (v "modulus") (b i)) m.val)
    let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (subCmd v) (mx1Cmd v))
    forgetRest (v "dim") rs (c_eval (.useq headCmd C) (superOf (v "dim") S a lab)) =
      ∑ r : Fin (2 ^ (v "ell" + 1)), ∑ m : Fin (2 ^ 1),
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * (1 / 2 : ℂ) ^ (v "ell" + 1)) •
            forgetRest (v "dim") rs ((1 / 2 : ℂ) • (ok r m ij.1 * (ok r m ij.2)ᴴ)) := by
  classical
  dsimp only
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
      (v "tOff") addr (2 ^ (2 * v "w3")))
  let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
    (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
  let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
    (.useq (subCmd v) (mx1Cmd v))
  let sigma := c_eval headCmd (superOf (v "dim") S a lab)
  have hclean := mx_lookup_subtraction_addback_clean F c v h hv aenv ht S a lab
    hpp hrec clean lookupRow subRow
  have hr := mx_readout_after_lookup F c v h hv aenv ht S a lab table
    hpp hrec hin lookupRow subRow
  have hp (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) :=
    addback_on_readout_matrix F cAB v h hcAB hrAB callees rho hclean
      ((1 / 2 : ℂ) ^ (v "ell" + 1)) beta r rs hcover m
  have he (r : Fin (2 ^ (v "ell" + 1))) :
      RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) r sigma =
        ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"),
          (rho ij.1 ij.2 * (1 / 2 : ℂ) ^ (v "ell" + 1)) •
            (ReadoutGraphChannel.signedKet rv beta r
              (Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") ij.1)) 1) *
              (ReadoutGraphChannel.signedKet rv beta r
                (Pi.single (ReadoutGraphCaller.canonical rv (labelOf (v "dim") ij.2)) 1))ᴴ) := by
    simpa only [smul_smul] using! (hr r).2
  change forgetRest (v "dim") rs (c_eval C sigma) = _
  apply RecordPartition.marginal_of_branch_rows
    (Pm := fun r tau ↦ tau =
      RecordPartition.branch (v "dim") (release v + v "ell") (v "ell" + 1) r sigma)
    rs _ (hr 0).1 (fun _ ↦ rfl)
  intro r tau htau
  subst tau
  rw [he]
  exact (RecordPartition.forgotten_branches_reconstruct (v "dim") (fixup v) 1 rs _
    (hp r 0).1).trans (Finset.sum_congr rfl (fun m _ ↦ (hp r m).2))

#verify_clean addback_after_lookup_readout

end

section

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail
open HoareUnloop3StepLowering

/-- The four primitive corrections retain a pair exactly when its saved readings agree. -/
theorem flag_dance_pair (v : String → Nat) (h : Layout v) (f g : Nat → Bool) (m : Bool)
    (hfm : f (fixup v) = m) (hgm : g (fixup v) = m)
    (hff : f (flag v) = false) (hgf : g (flag v) = false)
    (hfr : f (fixup v + 1) = false) (hgr : g (fixup v + 1) = false) :
    c_eval (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
      (outerOf (v "dim") f g) =
      if f (v "cb" + v "rOff") = g (v "cb" + v "rOff") then
        outerOf (v "dim") (update f (fixup v + 1) (xor m (f (v "cb" + v "rOff"))))
          (update g (fixup v + 1) (xor m (g (v "cb" + v "rOff"))))
      else 0 := by
  have hflag := flagC_fit v h (flag v, false) (by simp [flagC])
  have hfix := recFix_fit v h (fixup v, false) (by simp [recFix])
  have hnext := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
  have hsaved : v "cb" + v "rOff" < v "dim" := h.slot_top.trans_le h.rec_dim
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have ht := h.top_cb
  have hhelp : v "helpBase" + 3 * (v "ell" + 2) ≤ v "cb" :=
    h.help_addr.trans ((Nat.le_add_right _ _).trans (h.addr_pp.trans
      ((Nat.le_add_right _ _).trans (h.pp_top.trans h.top_cb))))
  have hr : v "cb" ≤ release v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold release
    omega
  have hfn : flag v ≠ fixup v + 1 := by unfold flag fixup; omega
  have hfm' : flag v ≠ fixup v := by unfold flag fixup; omega
  have hfs : flag v ≠ v "cb" + v "rOff" := by unfold flag; omega
  have hns : fixup v + 1 ≠ v "cb" + v "rOff" := by
    have := h.slot_above
    unfold fixup release bandWidth at *
    omega
  have hnm : fixup v + 1 ≠ fixup v := by omega
  have cell (r q : Nat) (hr : r < v "dim") (hq : q < v "dim") (u w : Nat → Bool) :=
    cif_pair_channel (v "dim") r hr (.embedU (BaseUCom.X q))
      (fun u ↦ update u q (!u q)) (fun _ _ ↦ (1 : ℂ))
      (fun u w ↦ embedU_X_pair (v "dim") q hq u w) u w
  cases m <;> cases hf : f (v "cb" + v "rOff") <;>
    cases hg : g (v "cb" + v "rOff") <;>
    simp only [c_eval_useq, fix1Cmd, fixPCmd, meas2Cmd, fix2Cmd,
      cell _ _ hfix hflag, cell _ _ hsaved hflag,
      cell _ _ hflag hnext, cell _ _ hnext hflag,
      cifKappa, cifSem, hfm, hgm, hff, hgf, hfr, hgr, hf, hg,
      update_apply, hfn, hfn.symm, hfm', hfm'.symm, hfs, hfs.symm,
      hns, hns.symm, hnm, hnm.symm, c_eval_smul, c_eval_zero,
      update_update, update_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor,
      one_smul, zero_smul, mul_one, ite_true, ite_false]

  all_goals
    congr 1 <;> funext q <;>
      by_cases hq : q = flag v <;> by_cases hn : q = fixup v + 1 <;>
        simp_all [update_apply]

#verify_clean flag_dance_pair

end

section

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail
open HoareUnloop3StepLowering
open scoped BigOperators

/-- Carry a retained pair mixture through the four actual primitive flag corrections. -/
theorem flag_dance_marginal (v : String → Nat) (h : Layout v)
    {I : Type} (S : Finset I) (a : I → ℂ) (f g : I → Nat → Bool) (m : I → Bool)
    (hf : ∀ i ∈ S, a i ≠ 0 → f i (fixup v) = m i ∧ f i (flag v) = false ∧
      f i (fixup v + 1) = false)
    (hg : ∀ i ∈ S, a i ≠ 0 → g i (fixup v) = m i ∧ g i (flag v) = false ∧
      g i (fixup v + 1) = false)
    (rs : List Nat) (hd : ∀ q ∈ rs, flag v ≠ q ∧ fixup v ≠ q ∧
      fixup v + 1 ≠ q ∧ v "cb" + v "rOff" ≠ q)
    (rho : DensityMat (v "dim"))
    (hin : forgetRest (v "dim") rs rho =
      ∑ i ∈ S, a i • forgetRest (v "dim") rs (outerOf (v "dim") (f i) (g i))) :
    forgetRest (v "dim") rs
        (c_eval (.useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v))))
          rho) =
      ∑ i ∈ S, a i • forgetRest (v "dim") rs
        (if f i (v "cb" + v "rOff") = g i (v "cb" + v "rOff") then
          outerOf (v "dim")
            (update (f i) (fixup v + 1) (xor (m i) (f i (v "cb" + v "rOff"))))
            (update (g i) (fixup v + 1) (xor (m i) (g i (v "cb" + v "rOff"))))
        else 0) := by
  let D : BaseCom (v "dim") :=
    .useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v)))
  have ha : ∀ q ∈ rs, ComAvoids q D := by
    intro q hq
    obtain ⟨hf, hm, hn, hp⟩ := hd q hq
    have cell (r t : Nat) (hr : r ≠ q) (ht : t ≠ q) :
        ComAvoids (dim := v "dim") q (.meas r (.embedU (BaseUCom.X t)) .cskip) :=
      .meas r hr (.embedU _ (by simpa only [BaseUCom.is_fresh] using! ht.symm)) .cskip
    exact .useq (cell _ _ hm hf)
      (.useq (cell _ _ hp hf) (.useq (cell _ _ hf hn) (cell _ _ hn hf)))
  change forgetRest (v "dim") rs (c_eval D rho) = _
  rw [← c_eval_forgetRest_comm rs ha, hin]
  simp only [c_eval_finset_sum, c_eval_smul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : a i = 0
  · simp only [hz, zero_smul]
  rw [c_eval_forgetRest_comm rs ha]
  rw [show c_eval D (outerOf (v "dim") (f i) (g i)) = _ from
    flag_dance_pair v h (f i) (g i) (m i)
      (hf i hi hz).1 (hg i hi hz).1 (hf i hi hz).2.1 (hg i hi hz).2.1
      (hf i hi hz).2.2 (hg i hi hz).2.2]

#verify_clean flag_dance_marginal

end

section

set_option autoImplicit false

open FormalRV.QParamSpec.BasisRail
open HoareUnloop3StepLowering
open HoareModAddBackFamily (label)

/-- Away from the helper and the step's record band, the add-back and readout output labels
retain the incoming label. -/
theorem addback_readout_off (v : String → Nat) (f : Nat → Bool) (r b m q : Nat)
    (hq : q < v "dim") (hhelp : q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 2) ≤ q)
    (hband : q < release v ∨ fixup v < q) :
    label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) r f) (v "dim")) b m q = f q := by
  unfold fixup at hband
  simp only [label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [ite_eq_right]
  rw [testBit_bitWord _ _ _ hq]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (by intro k hk; omega) (by intro k hk; omega)

#verify_clean addback_readout_off

/-- The add-back postcondition supplies the flag and retains the two later record bits. -/
theorem addback_flag_cells (v : String → Nat) (h : Layout v)
    (f : Nat → Bool) (r b m : Nat) :
    let g := label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) r f) (v "dim")) b m
    g (fixup v) = m.testBit 0 ∧ g (flag v) = false ∧
      g (fixup v + 1) = f (fixup v + 1) ∧
        g (v "cb" + v "rOff") = f (v "cb" + v "rOff") := by
  have hhelp : v "helpBase" + 3 * (v "ell" + 2) ≤ v "cb" :=
    h.help_addr.trans ((Nat.le_add_right _ _).trans (h.addr_pp.trans
      ((Nat.le_add_right _ _).trans (h.pp_top.trans h.top_cb))))
  have hrel : v "cb" ≤ release v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold release
    omega
  have hs := h.slot_above
  have hnext := recFix2_fit v h (fixup v + 1, false) (by simp [recFix2])
  have hsaved := h.slot_top.trans_le h.rec_dim
  have beyond : fixup v + 1 < v "cb" + v "rOff" := by
    unfold fixup release bandWidth at *
    omega
  have off (q : Nat) (hq : fixup v < q) (hd : q < v "dim") :
      label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
        (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
          (v "ell" + 1) r f) (v "dim")) b m q = f q :=
    addback_readout_off v f r b m q hd (Or.inr (by unfold fixup at hq; omega)) (Or.inr hq)
  dsimp only
  refine ⟨?_, ?_, off _ (by omega) hnext, off _ (by omega) hsaved⟩
  · simp [label, fixup]
  · simp only [label, HoareConstAddCoherent.labIn, flag, ModAddBackRow.flagW]
    simp (disch := omega) only [ite_eq_right, ite_eq_left, Nat.zero_testBit, true_and]

#verify_clean addback_flag_cells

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
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open scoped BigOperators

/-- Compose the actual lookup through the second flag correction using parsed rows. -/
theorem flag_after_lookup_readout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
    (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
    (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
    (hin : ∀ x ∈ S, mxSubInput v table (lab x))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
      (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
      (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
    (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
    (clean : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recFix2 v) ++ recSub v,
        lab x p.1 = p.2)
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (rs : List Nat) (hcover : ∀ w, release v + 2 * v "ell" + 1 ≤ w →
      w < release v + 2 * v "ell" + 1 + v "ell" → w ∈ rs)
    (hd : ∀ q ∈ rs, flag v ≠ q ∧ fixup v ≠ q ∧
      fixup v + 1 ≠ q ∧ v "cb" + v "rOff" ≠ q) :
    let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
      (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") addr (2 ^ (2 * v "w3")))
    let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
    let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
    let f := labelOf (v "dim")
    let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
    let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
      (superOf (v "dim") S a lab)
    let phase := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      ReadoutGraphFamily.sign (v "ell" + 1) r.val
        (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
    let outLabel := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
      HoareXReadoutInstrument.branch (v "helpBase") 3
        (release v + v "ell") (v "ell" + 1) r.val (f i)
    let kappa := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
      phase r i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))
    let g := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
      label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
        (bitWord (outLabel r i) (v "dim")) (result (v "ell") (v "modulus") (b i)) m.val
    let I := Fin (2 ^ (v "ell" + 1)) × Fin (2 ^ 1) ×
      Fin (2 ^ v "dim") × Fin (2 ^ v "dim")
    let cf := fun x : I ↦ rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "ell" + 1) *
      (1 / 2 : ℂ) * (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)
    let lf := fun x : I ↦ g x.1 x.2.1 x.2.2.1
    let lg := fun x : I ↦ g x.1 x.2.1 x.2.2.2
    let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
    let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
      (.useq (subCmd v) (mx1Cmd v))
    let D : BaseCom (v "dim") :=
      .useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v)))
    forgetRest (v "dim") rs (c_eval (.useq (.useq headCmd C) D)
      (superOf (v "dim") S a lab)) =
      ∑ x : I, cf x • forgetRest (v "dim") rs
        (if lf x (v "cb" + v "rOff") = lg x (v "cb" + v "rOff") then
          FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf (v "dim")
            (update (lf x) (fixup v + 1) (xor (x.2.1.val.testBit 0) (lf x (v "cb" + v "rOff"))))
            (update (lg x) (fixup v + 1) (xor (x.2.1.val.testBit 0) (lg x (v "cb" + v "rOff"))))
        else 0) := by
  classical
  dsimp only
  let outputTable : Nat → Nat := fun addr ↦ xorNN (v "ell" + 1) (table addr)
    (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
      (v "tOff") addr (2 ^ (2 * v "w3")))
  let beta : Nat → ℂ := fun z ↦ (outputTable (mxAddress v z) : ℂ)
  let rv := ReadoutGraphSemantic.absoluteValues (mxVal v (release v + v "ell"))
  let f := labelOf (v "dim")
  let b := fun i ↦ bitWord (fun k ↦ f i (v "helpBase" + (3 * k + 1))) (v "ell" + 1)
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  let phase := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
    ReadoutGraphFamily.sign (v "ell" + 1) r.val
      (ReadoutGraphValues.word (v "ell" + 1) (beta (ReadoutGraphCaller.canonical rv (f i))))
  let outLabel := fun (r : Fin (2 ^ (v "ell" + 1))) i ↦
    HoareXReadoutInstrument.branch (v "helpBase") 3
      (release v + v "ell") (v "ell" + 1) r.val (f i)
  let kappa := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
    phase r i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))
  let g := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
    label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (outLabel r i) (v "dim")) (result (v "ell") (v "modulus") (b i)) m.val
  let I := Fin (2 ^ (v "ell" + 1)) × Fin (2 ^ 1) ×
    Fin (2 ^ v "dim") × Fin (2 ^ v "dim")
  let cf := fun x : I ↦ rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "ell" + 1) *
    (1 / 2 : ℂ) * (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)
  let lf := fun x : I ↦ g x.1 x.2.1 x.2.2.1
  let lg := fun x : I ↦ g x.1 x.2.1 x.2.2.2
  let C : BaseCom (v "dim") := .useq (cxCmd v) (.useq (condAddCmd v)
    (.useq (hCmd v) (.useq (meas1Cmd v) (fix1Cmd v))))
  let headCmd : BaseCom (v "dim") := .useq (lookupCmd v aenv (v "tOff") (v "cb"))
    (.useq (subCmd v) (mx1Cmd v))
  let D : BaseCom (v "dim") :=
    .useq (fix1Cmd v) (.useq (fixPCmd v) (.useq (meas2Cmd v) (fix2Cmd v)))
  have clean0 : ∀ x ∈ S,
      ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v) ++ recSub v,
        lab x p.1 = p.2 := by
    intro x hx p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact clean x hx p (List.mem_append_left _ (List.mem_append_left _ hp))
    · exact clean x hx p (List.mem_append_right _ hp)
  have hrow := addback_after_lookup_readout F c v h hv aenv ht S a lab table
    hpp hrec hin lookupRow subRow clean0 cAB hcAB hrAB callees rs hcover
  have hnext : ∀ p ∈ recFix2 v, p.1 < v "dim" ∧
      (fixup v < p.1 ∨ (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3"))) := by
    intro p hp
    refine ⟨recFix2_fit v h p hp, Or.inl ?_⟩
    simp only [recFix2, List.mem_singleton] at hp
    subst hp
    exact Nat.lt_succ_self _
  have hc := mx_lookup_subtraction_addback_clean_with_cells F c v h hv (recFix2 v) hnext
    (fun p hp _ _ ↦ by simp only [recFix2, List.mem_singleton] at hp; subst hp; rfl)
    aenv ht S a lab hpp hrec clean lookupRow subRow
  let L := carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recFix2 v
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h))
      (recAB_fit v h)) (recFix_fit v h)) (recFix2_fit v h)
  have fresh (x : I) (hx : cf x ≠ 0) :
      f x.2.2.1 (fixup v + 1) = false ∧ f x.2.2.2 (fixup v + 1) = false := by
    have hn : rho x.2.2.1 x.2.2.2 ≠ 0 := by
      intro hz
      apply hx
      simp only [cf, hz, zero_mul]
    have hm := ReadoutGraphSupport.meets_of_satCells_entry L hL rho hc x.2.2.1 x.2.2.2 hn
    exact ⟨hm.1 _ (List.mem_append_right _ List.mem_cons_self),
      hm.2 _ (List.mem_append_right _ List.mem_cons_self)⟩
  have hf (x : I) (_ : x ∈ (Finset.univ : Finset I)) (hx : cf x ≠ 0) :
      lf x (fixup v) = x.2.1.val.testBit 0 ∧ lf x (flag v) = false ∧
        lf x (fixup v + 1) = false := by
    have hh := addback_flag_cells v h (f x.2.2.1) x.1.val
      (result (v "ell") (v "modulus") (b x.2.2.1)) x.2.1.val
    exact ⟨hh.1, hh.2.1, hh.2.2.1.trans (fresh x hx).1⟩
  have hg (x : I) (_ : x ∈ (Finset.univ : Finset I)) (hx : cf x ≠ 0) :
      lg x (fixup v) = x.2.1.val.testBit 0 ∧ lg x (flag v) = false ∧
        lg x (fixup v + 1) = false := by
    have hh := addback_flag_cells v h (f x.2.2.2) x.1.val
      (result (v "ell") (v "modulus") (b x.2.2.2)) x.2.1.val
    exact ⟨hh.1, hh.2.1, hh.2.2.1.trans (fresh x hx).2⟩
  apply flag_dance_marginal v h Finset.univ cf lf lg
    (fun x ↦ x.2.1.val.testBit 0) hf hg rs hd
    (c_eval (.useq headCmd C) (superOf (v "dim") S a lab))
  simpa only [I, cf, lf, lg, g, kappa, phase, outLabel, rho, b, f, beta, rv, outputTable,
    C, headCmd, Fintype.sum_prod_type, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf,
    forgetRest_smul, smul_smul, mul_assoc] using! hrow

#verify_clean flag_after_lookup_readout

end

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
