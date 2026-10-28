import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepAddBackTable
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictPairs

/-!
# Fourth-loop step: conditional second lookup on the flag record

This module carries the fourth-loop step's conditional second lookup on the flag record, after the add-back
and the flag readout, through the parsed lookup row on the retained pair-sum marginal. `cond_lookup_branch`
and `lookup2_after_addback` are the main results; `addback_readout_off` shows that the add-back and readout
keep the incoming label away from the accumulator and the step's add-back records.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf proj_outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareTailRow (fit_app mem_wordCells)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open HoareUnloop3StepCells (recordProj)
open ReadoutGraphSupport (Meets Supported marginal_stage satCells_of_marginal evalLin
  supported_of_satCells meets_invariant)
open scoped BigOperators ComplexOrder

/-- Away from the accumulator and the step's add-back records, the add-back and readout output
labels retain the incoming label. -/
theorem addback_readout_off (v : String → Nat) (h : Layout v) (f : Nat → Bool) (r b m q : Nat)
    (hq : q < v "dim") (hhelp : q < v "accBase" ∨ v "accBase" + 3 * (v "f" + 2) ≤ q)
    (hband : q < recordBase v ∨ fixSlot v < q) :
    label (v "accBase") (v "f") (nextBase v) (v "f")
      (bitWord (HoareXReadoutInstrument.branch (v "accBase") 3 (recordBase v + v "f")
        (v "f" + 1) r f) (v "dim")) b m q = f q := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  simp only [label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [if_neg]
  rw [testBit_bitWord _ _ _ hq]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (by intro k hk; omega) (by intro k hk; omega)

#verify_clean addback_readout_off

theorem cond_lookup_branch (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)) (v "dim")
      (lookup2Cmd v aenv))
    (rs : List Nat) (hrs : ∀ q ∈ rs, v "cb" ≤ q ∧ q < fixSlot v)
    (sigma : DensityMat (v "dim")) (hpos : sigma.PosSemidef)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 →
      Meets (ppZ v ++ recL2 v) (Fl x) ∧ Meets (ppZ v ++ recL2 v) (Gl x))
    (he : forgetRest (v "dim") rs sigma =
      forgetRest (v "dim") rs (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    let out := fun f ↦ HoareLookupConsume.familyLabel false (HoareLoop4ComparisonLookup.values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (HoareLoop4ComparisonLookup.values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixSlot v) = true then (1 : ℂ) else 0
    let R := HoareAddNoCarryCoherent.recs (tailBase v) (lk v)
    forgetRest (v "dim") (R ++ rs)
        (c_eval (lookup2Cmd v aenv)
          (recordProj (v "dim") (fixSlot v) true sigma)) =
      forgetRest (v "dim") (R ++ rs) (∑ x ∈ T,
        (w x * (sel (Fl x) * star (sel (Gl x))) * 1) •
          outerOf (v "dim") (out (Fl x)) (out (Gl x))) := by
  intro out sel R
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hbd := h.band_dim
  let lv := HoareLoop4ComparisonLookup.values v
  let cb2 := tailBase v
  let q := fixSlot v
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hp := h.pp_top
  have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hrel : v "cb" ≤ recordBase v := by omega
  have hq : q < v "dim" := recFix_fit v h (q, false) (by simp [q, recFix])
  have hqrs : q ∉ rs := fun hm ↦ by have := hrs q hm; dsimp only [q] at this; omega
  have hfit2 : cb2 + lk v ≤ v "dim" := by
    dsimp only [cb2]
    omega
  have hcb2 : v "ppBase" + 2 ^ (v "w4") ≤ cb2 := by
    have : fixSlot v < cb2 := by dsimp only [cb2]; omega
    omega
  have hl := HoareLoop4ComparisonLookup.lookup_layout v h.guard
  have hrsdim : ∀ q' ∈ rs, q' < v "dim" := fun q' hm ↦ by
    have := hrs q' hm; have := hq; dsimp only [q] at *; omega
  have hR : ∀ q' ∈ R, q' < v "dim" := fun q' hm ↦ by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hm
    omega
  -- Stage 1: the parent's record projection, an exact pair map.
  have stage1 := marginal_stage rs [] hrsdim (by simp) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (recordProj (v "dim") q true) (fun f g ↦ sel f * star (sel g)) id
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hoff w' hw' hr' ↦ hoff w' hw' hr')
    (fun f g f' g' _ _ _ _ hoff ↦ by
      have e1 : f (fixSlot v) = f' (fixSlot v) := (hoff q hq hqrs).1
      have e2 : g (fixSlot v) = g' (fixSlot v) := (hoff q hq hqrs).2
      simp only [sel, e1, e2])
    (fun f g _ _ ↦ by
      change forgetRest _ _ (BaseUCom.proj q (v "dim") true * outerOf (v "dim") f g *
        (BaseUCom.proj q (v "dim") true)ᴴ) = _
      rw [proj_outerOf (v "dim") q hq true f g]
      rfl)
    sigma (fun _ _ _ ↦ ⟨trivial, trivial⟩) T w Fl Gl (fun _ _ _ ↦ ⟨trivial, trivial⟩) he
  let w1 := fun x ↦ w x * (sel (Fl x) * star (sel (Gl x)))
  let sigma1 := recordProj (v "dim") q true sigma
  have he1 : forgetRest (v "dim") rs sigma1 =
      forgetRest (v "dim") rs (∑ x ∈ T, w1 x • outerOf (v "dim") (Fl x) (Gl x)) := by
    simpa only [List.nil_append, id] using stage1
  have hpos1 : sigma1.PosSemidef := hpos.mul_mul_conjTranspose_same _
  -- The second lookup's admission cells, disjoint from the retained records.
  let L2 := ppZ v ++ recL2 v
  have hL2 : ∀ p ∈ L2, p.1 < v "dim" := fit_app (ppZ_fit v h) (recL2_fit v h)
  have hL2rs : ∀ p ∈ L2, ∀ q' ∈ rs, p.1 ≠ q' := by
    intro p hp q' hq'
    have := hrs q' hq'
    simp only [L2, List.mem_append, ppZ, recL2, mem_zeroBandCells] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> dsimp only <;> omega
  have hmeet1 : ∀ x ∈ T, w1 x ≠ 0 → Meets L2 (Fl x) ∧ Meets L2 (Gl x) :=
    fun x hx hz ↦ hmeet x hx (left_ne_zero_of_mul hz)
  have hsupp := supported_of_satCells L2 hL2 sigma1
    (satCells_of_marginal rs hrsdim L2 hL2 hL2rs sigma1 hpos1 T w1 Fl Gl he1 hmeet1)
  -- Admitted labels have a clean product band and fresh second-lookup records.
  have admitted (f : Nat → Bool) (hf : Meets L2 f) :
      (∀ j < 2 ^ lv "a", f (lv "ppBase" + j) = false) ∧
        ∀ j < HoareLookupWriters.records lv, f (lv "cb" + j) = false := by
    constructor
    · intro j hj
      exact hf _ (List.mem_append_left _ ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩))
    · intro j hj
      exact hf _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩))
  have offPos (q' : Nat) (hq' : v "cb" ≤ q') :
      (q' < lv "ppBase" ∨ lv "ppBase" + 2 ^ lv "a" ≤ q') ∧
        ∀ j < lv "W", q' ≠ lv "posBase" + lv "posStride" * j := by
    change (q' < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ q') ∧
      ∀ j < v "f" + 1, q' ≠ v "accBase" + 3 * j
    exact ⟨Or.inr (by omega), fun j hj ↦ by omega⟩
  have hkeep (f : Nat → Bool) (hf : Meets L2 f) (q' : Nat) (hq' : q' ∈ rs) :
      out f q' = f q' :=
    HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f (admitted f hf).1
      (admitted f hf).2 q' (hrsdim q' hq') (offPos q' (hrs q' hq').1).1
      (offPos q' (hrs q' hq').1).2
  have hpi (f f' : Nat → Bool) (hf : Meets L2 f) (hf' : Meets L2 f')
      (hoff : ∀ q', q' < v "dim" → q' ∉ rs → f q' = f' q') (q' : Nat) (hq' : q' < v "dim")
      (hr : q' ∉ rs) : out f q' = out f' q' := by
    have hc : (HoareLookupConsume.canonical lv f).2 =
        (HoareLookupConsume.canonical lv f').2 := by
      have hlt (q'' : Nat) (h'' : q'' < v "cb") : q'' ∉ rs := fun hm ↦ by
        have := (hrs q'' hm).1; omega
      simp only [HoareLookupConsume.canonical, Prod.mk.injEq]
      constructor
      · apply bitWord_congr
        intro k hk
        change k < v "w4" at hk
        change f (v "addrBase" + k) = f' (v "addrBase" + k)
        exact hoff _ (by omega) (hlt _ (by omega))
      · apply bitWord_congr
        intro k hk
        change k < v "f" + 1 at hk
        change f (v "accBase" + 3 * k) = f' (v "accBase" + 3 * k)
        exact hoff _ (by omega) (hlt _ (by omega))
    by_cases hpp : v "ppBase" ≤ q' ∧ q' < v "ppBase" + 2 ^ (v "w4")
    · obtain ⟨S, hS, rfl⟩ : ∃ S < 2 ^ (v "w4"), q' = v "ppBase" + S :=
        ⟨q' - v "ppBase", by omega, by omega⟩
      have e (g : Nat → Bool) : out g (v "ppBase" + S) = false :=
        HoareLookupWriters.label_pp (HoareLoop4ComparisonLookup.values v) _ _ _ S hS
      rw [e f, e f']
    by_cases hpos' : ∃ j < v "f" + 1, q' = v "accBase" + 3 * j
    · obtain ⟨j, hj, rfl⟩ := hpos'
      have e (g : Nat → Bool) : out g (v "accBase" + 3 * j) =
          (xorNN (v "f" + 1) (HoareLookupConsume.canonical lv g).2.2
            (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1)
              (v "tOff" + 2 ^ (v "w4")) (HoareLookupConsume.canonical lv g).2.1
              (2 ^ (v "w4")))).testBit j :=
        HoareLookupWriters.label_position (HoareLoop4ComparisonLookup.values v) hl _ _ _ j hj
      rw [e f, e f', hc]
    · have hq1 : q' < lv "ppBase" ∨ lv "ppBase" + 2 ^ lv "a" ≤ q' := by
        change q' < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ q'
        omega
      have hq2 : ∀ j < lv "W", q' ≠ lv "posBase" + lv "posStride" * j := by
        change ∀ j < v "f" + 1, q' ≠ v "accBase" + 3 * j
        intro j hj he'
        exact hpos' ⟨j, hj, he'⟩
      exact (HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f
          (admitted f hf).1 (admitted f hf).2 q' hq' hq1 hq2).trans ((hoff q' hq' hr).trans
        (HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f'
          (admitted f' hf').1 (admitted f' hf').2 q' hq' hq1 hq2).symm)
  have hcover : ∀ q', lv "cb" ≤ q' → q' < HoareLookupWriters.recEnd lv → q' ∈ R ++ rs := by
    intro q' hlo hhi
    change cb2 ≤ q' at hlo
    change q' < cb2 + lk v at hhi
    exact List.mem_append_left _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q' - cb2, by omega, by omega⟩)
  have stage2 := marginal_stage rs R hrsdim hR (Meets L2) (meets_invariant rs L2 hL2 hL2rs)
    (evalLin (lookup2Cmd v aenv)) (fun _ _ ↦ (1 : ℂ)) out
    hkeep (fun f f' hf hf' hoff ↦ hpi f f' hf hf' hoff) (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [one_smul]
      exact HoareLookupConsume.row_on_pair F (HoareLookupWriters.argumentCtx c lv) lv
        (HoareLookupWriters.argumentCtx_values c lv) hl (arrAt aenv "Tanf") ht f g
        (fun j hj ↦ ⟨(admitted f hf).1 j hj, (admitted g hg).1 j hj⟩)
        (fun j hj ↦ ⟨(admitted f hf).2 j hj, (admitted g hg).2 j hj⟩) (R ++ rs) hcover _
        lookupRow)
    sigma1 hsupp T w1 Fl Gl hmeet1 he1
  exact stage2

#verify_clean cond_lookup_branch

theorem lookup2_after_addback (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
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
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recL2 v) ++
      recSub v, lab x p.1 = p.2)
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "f" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
      (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)) (v "dim")
      (lookup2Cmd v aenv)) :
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
    let kappa := fun (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) i ↦
      phase r i * (-1 : ℂ) ^ (m.val * wrap (v "f") (b i))
    let g := fun (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) i ↦
      label (v "accBase") (v "f") (nextBase v) (v "f")
        (bitWord (outLabel r i) (v "dim")) (result (v "f") (v "trunc") (b i)) m.val
    let I := Fin (2 ^ (v "f" + 1)) × Fin (2 ^ 1) ×
      Fin (2 ^ v "dim") × Fin (2 ^ v "dim")
    let cf := fun x : I ↦ rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "f" + 1) *
      (1 / 2 : ℂ) * (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)
    let lf := fun x : I ↦ g x.1 x.2.1 x.2.2.1
    let lg := fun x : I ↦ g x.1 x.2.1 x.2.2.2
    let C : BaseCom (v "dim") := .useq (cxFCmd v) (.useq (condAddCmd v)
      (.useq (hCmd v) (.useq (measCmd v) (fixCmd v))))
    let headCmd : BaseCom (v "dim") := .useq (lookup1Cmd v aenv)
      (.useq (subCmd v) (mx1Cmd v))
    let rs := HoareAddNoCarryCoherent.recs (nextBase v) (v "f")
    let sigma := c_eval (.useq headCmd C) (superOf (v "dim") S a lab)
    let out := fun f ↦ HoareLookupConsume.familyLabel false (HoareLoop4ComparisonLookup.values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (HoareLoop4ComparisonLookup.values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixSlot v) = true then (1 : ℂ) else 0
    let R := HoareAddNoCarryCoherent.recs (tailBase v) (lk v)
    forgetRest (v "dim") (R ++ rs)
        (c_eval (lookup2Cmd v aenv)
          (recordProj (v "dim") (fixSlot v) true sigma)) =
      forgetRest (v "dim") (R ++ rs) (∑ x : I,
        (cf x * (sel (lf x) * star (sel (lg x))) * 1) •
          outerOf (v "dim") (out (lf x)) (out (lg x))) := by
  intro outputTable beta rv f b rho phase outLabel kappa g I cf lf lg C headCmd rs sigma out
    sel R
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hh := (acc_addr v h)
  have ha := h.addr_pp
  have hp := h.pp_top
  have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hrel : v "cb" ≤ recordBase v := by omega
  have hrsb : ∀ q ∈ rs, nextBase v ≤ q ∧ q < recordBase v + 3 * v "f" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  -- The add-back and flag readout result, at the add-back record band.
  have hflag : forgetRest (v "dim") rs sigma =
      ∑ x ∈ (Finset.univ : Finset I), cf x • forgetRest (v "dim") rs
        (outerOf (v "dim") (lf x) (lg x)) := by
    have hrow := addback_after_lookup_readout F c v h hv aenv ht S a lab table hpp hrec hin
      lookupRow subRow
      (fun x hx p hp' ↦ clean x hx p (by
        simp only [List.mem_append] at hp' ⊢
        tauto))
      cAB hcAB hrAB callees rs
      (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - (nextBase v), by omega, by omega⟩)
    simpa only [I, cf, lf, lg, g, kappa, phase, outLabel, rho, b, f, beta, rv, outputTable,
      C, headCmd, Fintype.sum_prod_type, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf,
      FormalRV.QParamSpec.BasisForget.forgetRest_smul, smul_smul, mul_assoc] using hrow
  have he : forgetRest (v "dim") rs sigma =
      forgetRest (v "dim") rs (∑ x ∈ (Finset.univ : Finset I),
        cf x • outerOf (v "dim") (lf x) (lg x)) := by
    rw [hflag]
    unfold forgetRest
    rw [c_eval_finset_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [c_eval_smul]
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)
  -- Clean cells of the actual lookup and subtraction output, including the product band and
  -- the second lookup's records.
  let Lext := carryZ v ++ flagC v ++ recAB v ++ recFix v ++ (recL2 v ++ ppZ v)
  have hLext : ∀ p ∈ Lext, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recAB_fit v h))
      (recFix_fit v h)) (fit_app (recL2_fit v h) (ppZ_fit v h))
  have hcext := mx_lookup_subtraction_addback_clean_with_cells F c v h hv
    (recL2 v ++ ppZ v)
    (fun p hp' ↦ by
      refine ⟨fit_app (recL2_fit v h) (ppZ_fit v h) p hp', ?_⟩
      simp only [recL2, ppZ, List.mem_append, mem_zeroBandCells] at hp'
      rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · left; dsimp only; omega
      · right; dsimp only; omega)
    (fun p hp' hlo hhi ↦ by
      simp only [recL2, ppZ, List.mem_append, mem_zeroBandCells] at hp'
      rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exfalso; dsimp only at hlo hhi; omega
      · rfl)
    aenv ht S a lab hpp hrec
    (fun x hx p hp' ↦ by
      simp only [List.mem_append] at hp'
      rcases hp' with (((((hc | hc) | hc) | hc) | hc | hc) | hc)
      all_goals first
        | exact clean x hx p (by simp only [List.mem_append]; tauto)
        | (simp only [ppZ, mem_zeroBandCells] at hc
           obtain ⟨k, hk, rfl⟩ := hc
           exact hpp x hx k hk))
    lookupRow subRow
  -- Every nonzero weight comes from a nonzero entry of that output; its two basis labels, and so
  -- the flag-corrected labels, meet the second lookup's admission cells.
  have transfer (i : Fin (2 ^ v "dim")) (hi : ∀ p ∈ Lext, labelOf (v "dim") i p.1 = p.2)
      (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) :
      Meets (ppZ v ++ recL2 v) (g r m i) := by
    intro p hp'
    have hin' : p ∈ Lext := by
      simp only [Lext, List.mem_append] at hp' ⊢
      tauto
    have hlt := hLext p hin'
    simp only [ppZ, recL2, List.mem_append, mem_zeroBandCells] at hp'
    refine (addback_readout_off v h (f i) r.val _ m.val p.1 hlt ?_ ?_).trans (hi p hin')
    · rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> right <;> dsimp only <;> omega
    · rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · left; dsimp only; omega
      · right; dsimp only; omega
  have hmeet : ∀ x ∈ (Finset.univ : Finset I), cf x ≠ 0 →
      Meets (ppZ v ++ recL2 v) (lf x) ∧ Meets (ppZ v ++ recL2 v) (lg x) := by
    intro x _ hcf
    have hrho : rho x.2.2.1 x.2.2.2 ≠ 0 := by
      intro hz
      apply hcf
      simp only [cf, hz, zero_mul]
    have hm := ReadoutGraphSupport.meets_of_satCells_entry Lext hLext rho hcext
      x.2.2.1 x.2.2.2 hrho
    exact ⟨transfer x.2.2.1 hm.1 x.1 x.2.1, transfer x.2.2.2 hm.2 x.1 x.2.1⟩
  exact cond_lookup_branch F c v h aenv ht lookupRow2 rs
    (fun q hq ↦ by have := hrsb q hq; omega) sigma hpos Finset.univ cf lf lg
    hmeet he

#verify_clean lookup2_after_addback

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
