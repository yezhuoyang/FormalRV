import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphTransport
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackSourceConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3AddBackFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepCells
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.Record.RecordMixtureConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubActionConsume
import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareConsume

/-!
# Strict reverse step on pair sums: comparison, conditional arm, comparator stage

This module covers statements 3-15 of the third loop's strict reverse step on pair sums. It proves the
parsed lookup and comparison rows on admitted cross terms (`row_on_pair`), the strict comparison phase from
two X levels around the comparison row (`strictPhase`, `strict_row_on_pair`), the selected reading branch
through the second lookup (`cond_lookup_branch`, `lookup2_after_flag`), and the strict comparison block on a
retained pair-sum marginal (`cond_compare_stage`). In `cond_lookup_branch` the lookup's input admission
remains an explicit premise.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLookupConsume

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLookupWriters HoareLookupContract LookupPP
open ResourceProof (gDefs)

/-- The parsed lookup row determines both labels of every admitted cross term. -/
theorem row_on_pair (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    (f g : Nat → Bool)
    (hpp : ∀ j < 2 ^ v "a", f (v "ppBase" + j) = false ∧ g (v "ppBase" + j) = false)
    (hrec : ∀ j < records v, f (v "cb" + j) = false ∧ g (v "cb" + j) = false)
    (rs : List Nat) (hrs : ∀ q, v "cb" ≤ q → q < recEnd v → q ∈ rs)
    (C : BaseCom (v "dim")) (row : Block gLookupPPReq gDefs (fuel F v) c (v "dim") C) :
    forgetRest (v "dim") rs (c_eval C (outerOf (v "dim") f g)) =
      forgetRest (v "dim") rs (outerOf (v "dim") (familyLabel false v tanf (canonical v f))
        (familyLabel false v tanf (canonical v g))) := by
  let lab : Bool → Nat → Bool := fun z ↦ if z then g else f
  let input : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
    ∑ z : Bool, (LinearMap.proj z).smulRight (f_to_vec (v "dim") (lab z))
  let output : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
    ∑ z : Bool, (LinearMap.proj z).smulRight
      (f_to_vec (v "dim") (familyLabel false v tanf (canonical v (lab z))))
  have pure (b : Bool → ℂ) := row_on_superposition F c v hv h tanf ht Finset.univ b lab
    (fun z _ j hj ↦ by cases z <;> simp [lab, (hpp j hj).1, (hpp j hj).2])
    (fun z _ j hj ↦ by cases z <;> simp [lab, (hrec j hj).1, (hrec j hj).2]) rs hrs C row
  have hp := marginal_pair_of_pure_family C rs input output (fun b ↦ by
    simpa only [input, output, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, superOf_eq_ket] using! pure b)
    (Pi.single false 1) (Pi.single true 1)
  simpa [input, output, lab, Fintype.sum_bool, Pi.single_apply, outerOf] using! hp

#verify_clean row_on_pair

end FormalRV.Audit.Gidney2025.HoareLookupConsume

namespace FormalRV.Audit.Gidney2025.HoareCompareConsume

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareCompareCoherent
open ResourceProof (gDefs gCmpReq)

/-- The parsed comparison row determines the phase of every admitted cross term. -/
theorem row_on_pair (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb)
    (p q : Index) (hp : p ∈ indices dim n) (hq : q ∈ indices dim n) (f g : Nat → Bool)
    (hf : ∀ w < dim, f w = lab off n cb p.1 p.2 w)
    (hg : ∀ w < dim, g w = lab off n cb q.1 q.2 w)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + n → w ∈ rs) (C : BaseCom dim)
    (callee : underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc dim C)) :
    forgetRest dim rs (c_eval C (outerOf dim f g)) =
      forgetRest dim rs ((HoareCompareConsume.phase n true p *
        star (HoareCompareConsume.phase n true q)) • outerOf dim f g) := by
  let canon : Bool → Index := fun z ↦ if z then q else p
  let lab' : Bool → Nat → Bool := fun z ↦ if z then g else f
  let input : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ z : Bool, (LinearMap.proj z).smulRight (f_to_vec dim (lab' z))
  let output : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ z : Bool, (LinearMap.proj z).smulRight
      (HoareCompareConsume.phase n true (canon z) • f_to_vec dim (lab' z))
  have pure (b : Bool → ℂ) := row_on_superposition F c dim off n cb hv h Finset.univ b canon
    (fun z _ ↦ by cases z <;> simp [canon, hp, hq]) lab'
    (fun z _ w hw ↦ by cases z <;> simp [lab', canon, hf w hw, hg w hw]) rs hrs C callee
  have hpair := marginal_pair_of_pure_family C rs input output (fun b ↦ by
    simpa only [input, output, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, superOf_eq_ket, smul_smul] using! pure b)
    (Pi.single false 1) (Pi.single true 1)
  simpa [input, output, lab', canon, Fintype.sum_bool, Pi.single_apply, outerOf,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm] using! hpair

#verify_clean row_on_pair

end FormalRV.Audit.Gidney2025.HoareCompareConsume


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareCompareSweep

/-- Complementing the second input turns the existing carry comparator into strict less-than. -/
theorem comparisonPhase_complement (n t a : Nat) (ha : a < 2 ^ n) :
    comparisonPhase n t (2 ^ n - 1 - a) = if a < t then -1 else 1 := by
  unfold comparisonPhase
  simp only [show (2 ^ n ≤ t + (2 ^ n - 1 - a)) ↔ a < t by omega]

#verify_clean comparisonPhase_complement

end FormalRV.Audit.Gidney2025.HoareCompareSweep

namespace FormalRV.Audit.Gidney2025.HoareCompareConsume

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open HoareCompareCoherent
open HoareCompareSweep (comparisonPhase comparisonPhase_complement)
open ResourceProof (gDefs gCmpReq)

/-- The paper's strict comparison phase read from the helper's two rails. -/
noncomputable def strictPhase (off n : Nat) (f : Nat → Bool) : ℂ :=
  if bitWord (fun k ↦ f (off + (3 * k + 1))) n < bitWord (fun k ↦ f (off + 3 * k)) n then -1
  else 1

/-- The comparison cells a caller label must meet: clean carries, flag and records. -/
def StrictCells (off n cb : Nat) (f : Nat → Bool) : Prop :=
  (∀ i < n, f (off + (3 * i + 2)) = false) ∧ f (off + (3 * n + 2)) = false ∧
    ∀ k < n, f (cb + k) = false

/-- Two X levels around the parsed comparison row give the strict comparison phase on every
admitted cross term. Only the comparator's records are forgotten. -/
theorem strict_row_on_pair (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb) (f g : Nat → Bool)
    (hf : StrictCells off n cb f) (hg : StrictCells off n cb g)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + n → w ∈ rs)
    (hflip : ∀ w ∈ rs, ∀ k < n, w ≠ off + 1 + 3 * k) (C : BaseCom dim)
    (callee : underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc dim C)) :
    forgetRest dim rs (c_eval (.useq (gateCom dim (xLevel (off + 1) 3 n))
        (.useq C (gateCom dim (xLevel (off + 1) 3 n)))) (outerOf dim f g)) =
      forgetRest dim rs
        ((strictPhase off n f * star (strictPhase off n g)) • outerOf dim f g) := by
  obtain ⟨hn, hcb, hd⟩ := h
  let G := xLevel (off + 1) 3 n
  let act := FormalRV.Arithmetic.Gate.applyNat G
  have hwt : FormalRV.Arithmetic.Gate.WellTyped dim G :=
    xLevel_wellTyped dim (off + 1) 3 (by omega) n (fun k hk ↦ by omega)
  have hpair := IsPairChannel.gateCom dim G hwt
  have hav : ∀ q ∈ rs, ComAvoids q (gateCom dim G) := fun q hq ↦
    ComAvoids.gateCom dim q G (gIn_xLevel (q ≠ ·) (off + 1) 3 n (fun k hk ↦ hflip q hq k hk))
  let a := fun u : Nat → Bool ↦ bitWord (fun k ↦ u (off + 3 * k)) n
  let b := fun u : Nat → Bool ↦ bitWord (fun k ↦ u (off + (3 * k + 1))) n
  let p := fun u : Nat → Bool ↦ ((bitWord (act u) dim, a u + 2 ^ n * (2 ^ n - 1 - b u)) : Index)
  have hbl (u : Nat → Bool) : b u < 2 ^ n := bitWord_lt _ _
  have hal (u : Nat → Bool) : a u < 2 ^ n := bitWord_lt _ _
  have hp (u : Nat → Bool) : p u ∈ indices dim n :=
    (mem_indices dim n _).mpr ⟨bitWord_lt _ _,
      FormalRV.Audit.Gidney2025.HoareCascadeCells.packed_lt n _ _ (hal u) (by have := hbl u; omega)⟩
  have hoff (u : Nat → Bool) (q : Nat) (hq : ∀ k < n, q ≠ off + 1 + 3 * k) : act u q = u q :=
    xLevel_off (off + 1) 3 u q n hq
  have hlab (u : Nat → Bool) (hu : StrictCells off n cb u) :
      ∀ q < dim, act u q = lab off n cb (p u).1 (p u).2 q := by
    apply lab_of_facts dim off n cb (a u) (2 ^ n - 1 - b u) (hal u) (act u)
    · intro i hi
      rw [hoff u _ (by intro k hk; omega)]
      exact (testBit_bitWord (fun k ↦ u (off + 3 * k)) n i hi).symm
    · intro i hi
      have he := xLevel_at (off + 1) 3 (by omega) u n i hi
      change act u (off + 1 + 3 * i) = _ at he
      rw [show off + (3 * i + 1) = off + 1 + 3 * i by omega, he, Nat.sub_sub,
        show 1 + b u = b u + 1 by omega, Nat.testBit_two_pow_sub_succ (hbl u) i]
      simp only [hi, decide_true, Bool.true_and]
      rw [show (b u).testBit i = u (off + 1 + 3 * i) from
        (testBit_bitWord (fun k ↦ u (off + (3 * k + 1))) n i hi).trans (by congr 1; omega)]
    · intro i hi
      rw [hoff u _ (by intro k hk; omega)]
      exact hu.1 i hi
    · rw [hoff u _ (by intro k hk; omega)]
      exact hu.2.1
    · intro k hk
      rw [hoff u _ (by intro j hj; omega)]
      exact hu.2.2 k hk
  have hphase (u : Nat → Bool) : phase n true (p u) = strictPhase off n u := by
    simp only [phase, ite_true, p, pack_mod n _ _ (hal u), pack_shr n _ _ (hal u)]
    rw [comparisonPhase_complement n (a u) (b u) (hbl u)]
    rfl
  change forgetRest dim rs (c_eval (gateCom dim G)
    (c_eval C (c_eval (gateCom dim G) (outerOf dim f g)))) = _
  rw [hpair f g, ← c_eval_forgetRest_comm _ hav,
    row_on_pair F c dim off n cb hv ⟨hn, hcb, hd⟩ (p f) (p g) (hp f) (hp g) (act f) (act g)
      (hlab f hf) (hlab g hg) rs hrs C callee,
    c_eval_forgetRest_comm _ hav, c_eval_smul, hpair (act f) (act g),
    xLevel_involutive (off + 1) 3 (by omega) n f, xLevel_involutive (off + 1) 3 (by omega) n g,
    hphase f, hphase g]

#verify_clean strict_row_on_pair

end FormalRV.Audit.Gidney2025.HoareCompareConsume


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf proj_outerOf)
open ResourceProof (gDefs)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets Supported marginal_stage satCells_of_marginal evalLin
  supported_of_satCells meets_invariant)
open scoped BigOperators ComplexOrder

/-- Projection of a record wire onto one reading, as a linear map. -/
noncomputable def recordProj (dim q : Nat) (b : Bool) : DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun rho := BaseUCom.proj q dim b * rho * (BaseUCom.proj q dim b)ᴴ
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' k x := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The second lookup's placement in the reverse step. -/
def lookup2Values (v : String → Nat) : String → Nat :=
  lookupValues v (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)

/-- The selected reading branch of statement 15, then the actual second lookup, through the
parsed lookup row. Input admission to the lookup remains an explicit premise here. -/
theorem cond_lookup_branch (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (lookupRow : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookup2Values v))
      (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
      (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
    (rs : List Nat) (hrs : ∀ q ∈ rs, v "cb" ≤ q ∧ q < fixup v)
    (sigma : DensityMat (v "dim")) (hpos : sigma.PosSemidef)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 →
      Meets (ppZ v ++ recL2 v) (Fl x) ∧ Meets (ppZ v ++ recL2 v) (Gl x))
    (he : forgetRest (v "dim") rs sigma =
      forgetRest (v "dim") rs (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    let out := fun f ↦ HoareLookupConsume.familyLabel false (lookup2Values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (lookup2Values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixup v + 1) = true then (1 : ℂ) else 0
    let R := HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v)
    forgetRest (v "dim") (R ++ rs)
        (c_eval (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))
          (recordProj (v "dim") (fixup v + 1) true sigma)) =
      forgetRest (v "dim") (R ++ rs) (∑ x ∈ T,
        (w x * (sel (Fl x) * star (sel (Gl x))) * 1) •
          outerOf (v "dim") (out (Fl x)) (out (Gl x))) := by
  intro out sel R
  let lv := lookup2Values v
  let cb2 := release v + 3 * v "ell" + 3
  let q := fixup v + 1
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hq : q < v "dim" := recFix2_fit v h (q, false) (by simp [q, recFix2])
  have hqrs : q ∉ rs := fun hm ↦ by have := hrs q hm; dsimp only [q] at this; omega
  have hfit2 : cb2 + lkRecords v ≤ v "dim" := by
    have hb := (geo v h).2.2.2.1
    dsimp only [cb2]
    unfold release lkRecords bandWidth at *
    omega
  have hcb2 : v "ppBase" + 2 ^ (2 * v "w3") ≤ cb2 := by
    have : fixup v < cb2 := by dsimp only [cb2]; unfold fixup; omega
    unfold fixup at this
    omega
  have hl := lookup_layout v h (v "tOff" + 2 ^ (2 * v "w3")) cb2 hcb2 hfit2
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
      have e1 : f (fixup v + 1) = f' (fixup v + 1) := (hoff q hq hqrs).1
      have e2 : g (fixup v + 1) = g' (fixup v + 1) := (hoff q hq hqrs).2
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
    simpa only [List.nil_append, id] using! stage1
  have hpos1 : sigma1.PosSemidef := hpos.mul_mul_conjTranspose_same _
  -- The second lookup's admission cells, disjoint from the retained records.
  let L2 := ppZ v ++ recL2 v
  have hL2 : ∀ p ∈ L2, p.1 < v "dim" := fit_app (ppZ_fit v h) (recL2_fit v h)
  have hL2rs : ∀ p ∈ L2, ∀ q' ∈ rs, p.1 ≠ q' := by
    intro p hp q' hq'
    have := hrs q' hq'
    simp only [L2, List.mem_append, ppZ, recL2, mem_zeroBandCells] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> dsimp only <;> unfold fixup at this <;> omega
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
    change (q' < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q') ∧
      ∀ j < v "ell" + 1, q' ≠ v "helpBase" + 3 * j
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
        change k < 2 * v "w3" at hk
        change f (v "addrBase" + k) = f' (v "addrBase" + k)
        exact hoff _ (by omega) (hlt _ (by omega))
      · apply bitWord_congr
        intro k hk
        change k < v "ell" + 1 at hk
        change f (v "helpBase" + 3 * k) = f' (v "helpBase" + 3 * k)
        exact hoff _ (by omega) (hlt _ (by omega))
    by_cases hpp : v "ppBase" ≤ q' ∧ q' < v "ppBase" + 2 ^ (2 * v "w3")
    · obtain ⟨S, hS, rfl⟩ : ∃ S < 2 ^ (2 * v "w3"), q' = v "ppBase" + S :=
        ⟨q' - v "ppBase", by omega, by omega⟩
      have e (g : Nat → Bool) : out g (v "ppBase" + S) = false :=
        HoareLookupWriters.label_pp (lookup2Values v) _ _ _ S hS
      rw [e f, e f']
    by_cases hpos' : ∃ j < v "ell" + 1, q' = v "helpBase" + 3 * j
    · obtain ⟨j, hj, rfl⟩ := hpos'
      have e (g : Nat → Bool) : out g (v "helpBase" + 3 * j) =
          (xorNN (v "ell" + 1) (HoareLookupConsume.canonical (lookup2Values v) g).2.2
            (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
              (v "tOff" + 2 ^ (2 * v "w3")) (HoareLookupConsume.canonical (lookup2Values v) g).2.1
              (2 ^ (2 * v "w3")))).testBit j :=
        HoareLookupWriters.label_position (lookup2Values v) hl _ _ _ j hj
      rw [e f, e f', hc]
    · have hq1 : q' < lv "ppBase" ∨ lv "ppBase" + 2 ^ lv "a" ≤ q' := by
        change q' < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q'
        omega
      have hq2 : ∀ j < lv "W", q' ≠ lv "posBase" + lv "posStride" * j := by
        change ∀ j < v "ell" + 1, q' ≠ v "helpBase" + 3 * j
        intro j hj he'
        exact hpos' ⟨j, hj, he'⟩
      exact (HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f
          (admitted f hf).1 (admitted f hf).2 q' hq' hq1 hq2).trans ((hoff q' hq' hr).trans
        (HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f'
          (admitted f' hf').1 (admitted f' hf').2 q' hq' hq1 hq2).symm)
  have hcover : ∀ q', lv "cb" ≤ q' → q' < HoareLookupWriters.recEnd lv → q' ∈ R ++ rs := by
    intro q' hlo hhi
    change cb2 ≤ q' at hlo
    change q' < cb2 + lkRecords v at hhi
    exact List.mem_append_left _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
      ⟨q' - cb2, by omega, by omega⟩)
  have stage2 := marginal_stage rs R hrsdim hR (Meets L2) (meets_invariant rs L2 hL2 hL2rs)
    (evalLin (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) cb2)) (fun _ _ ↦ (1 : ℂ)) out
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

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The actual reverse step through its second flag correction, the selected reading of the
parent's record measurement, and the actual second lookup, all through parsed rows. -/
theorem lookup2_after_flag (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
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
    (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++
      (recFix2 v ++ recL2 v)) ++ recSub v, lab x p.1 = p.2)
    (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
    (hrAB : cAB.recBase = 3 * (v "ell" + 2))
    (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
      HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
        (HoareModAddBackDelta.values (addbackValues v) r.val))
    (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
      (HoareLookupWriters.fuel F (lookup2Values v))
      (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
      (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))) :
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
    let rs := HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell")
    let sigma := c_eval (.useq (.useq headCmd C) D) (superOf (v "dim") S a lab)
    let q0 := v "cb" + v "rOff"
    let w := fun x : I ↦ if lf x q0 = lg x q0 then cf x else 0
    let Fl := fun x : I ↦ update (lf x) (fixup v + 1) (xor (x.2.1.val.testBit 0) (lf x q0))
    let Gl := fun x : I ↦ update (lg x) (fixup v + 1) (xor (x.2.1.val.testBit 0) (lg x q0))
    let out := fun f ↦ HoareLookupConsume.familyLabel false (lookup2Values v)
      (arrAt aenv "Tanf") (HoareLookupConsume.canonical (lookup2Values v) f)
    let sel := fun f : Nat → Bool ↦ if f (fixup v + 1) = true then (1 : ℂ) else 0
    let R := HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v)
    forgetRest (v "dim") (R ++ rs)
        (c_eval (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3))
          (recordProj (v "dim") (fixup v + 1) true sigma)) =
      forgetRest (v "dim") (R ++ rs) (∑ x : I,
        (w x * (sel (Fl x) * star (sel (Gl x))) * 1) •
          outerOf (v "dim") (out (Fl x)) (out (Gl x))) := by
  intro outputTable beta rv f b rho phase outLabel kappa g I cf lf lg C headCmd D rs sigma q0 w
    Fl Gl out sel R
  have hh := h.help_addr
  have ha := h.addr_pp
  have hp := h.pp_top
  have hct := h.top_cb
  have hs := h.slot_above
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hrsb : ∀ q ∈ rs, release v + 2 * v "ell" + 1 ≤ q ∧ q < release v + 3 * v "ell" + 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  -- The statement-14 result, at the add-back record band.
  have hflag : forgetRest (v "dim") rs sigma = ∑ x : I, cf x • forgetRest (v "dim") rs
      (if lf x q0 = lg x q0 then outerOf (v "dim") (Fl x) (Gl x) else 0) :=
    flag_after_lookup_readout F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow
      (fun x hx p hp' ↦ clean x hx p (by
        simp only [List.mem_append] at hp' ⊢
        tauto))
      cAB hcAB hrAB callees rs
      (fun q hlo hhi ↦ (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - (release v + 2 * v "ell" + 1), by omega, by omega⟩)
      (fun q hq ↦ by
        have := hrsb q hq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [flag, fixup]) <;>
          unfold release bandWidth at * <;> omega)
  have he : forgetRest (v "dim") rs sigma =
      forgetRest (v "dim") rs (∑ x ∈ (Finset.univ : Finset I),
        w x • outerOf (v "dim") (Fl x) (Gl x)) := by
    rw [hflag]
    unfold forgetRest
    rw [c_eval_finset_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [c_eval_smul]
    by_cases hag : lf x q0 = lg x q0
    · simp only [w, hag, ite_true]
    · have hz : c_eval (resetChain (v "dim") rs) (0 : DensityMat (v "dim")) = 0 := by
        simpa using! forgetRest_smul (v "dim") rs 0
          (0 : DensityMat (v "dim"))
      simp only [w, hag, ite_false, zero_smul, hz, smul_zero]
  have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
    rw [superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _)
  -- Clean cells of the actual lookup and subtraction output, including the product band and
  -- the second lookup's records.
  let Lext := carryZ v ++ flagC v ++ recAB v ++ recFix v ++ (recFix2 v ++ recL2 v ++ ppZ v)
  have hLext : ∀ p ∈ Lext, p.1 < v "dim" :=
    fit_app (fit_app (fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recAB_fit v h))
      (recFix_fit v h)) (fit_app (fit_app (recFix2_fit v h) (recL2_fit v h)) (ppZ_fit v h))
  have hcext := mx_lookup_subtraction_addback_clean_with_cells F c v h hv
    (recFix2 v ++ recL2 v ++ ppZ v)
    (fun p hp' ↦ by
      refine ⟨fit_app (fit_app (recFix2_fit v h) (recL2_fit v h)) (ppZ_fit v h) p hp', ?_⟩
      simp only [recFix2, recL2, ppZ, List.mem_append, List.mem_singleton,
        mem_zeroBandCells] at hp'
      rcases hp' with (rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
      · exact Or.inl (Nat.lt_succ_self _)
      · left; dsimp only; unfold fixup; omega
      · right; dsimp only; omega)
    (fun p hp' hlo hhi ↦ by
      simp only [recFix2, recL2, ppZ, List.mem_append, List.mem_singleton,
        mem_zeroBandCells] at hp'
      rcases hp' with (rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
      · exfalso; dsimp only at hlo hhi; unfold fixup at hlo hhi; omega
      · exfalso; dsimp only at hlo hhi; omega
      · rfl)
    aenv ht S a lab hpp hrec
    (fun x hx p hp' ↦ by
      simp only [List.mem_append] at hp'
      rcases hp' with ((((((hc | hc) | hc) | hc) | (hc | hc) | hc) | hc))
      all_goals first
        | exact clean x hx p (by simp only [List.mem_append]; tauto)
        | (simp only [ppZ, mem_zeroBandCells] at hc
           obtain ⟨k, hk, rfl⟩ := hc
           exact hpp x hx k hk))
    lookupRow subRow
  -- Every nonzero weight comes from a nonzero entry of that output; its two basis labels, and so
  -- the flag-corrected labels, meet the second lookup's admission cells.
  have transfer (i : Fin (2 ^ v "dim")) (hi : ∀ p ∈ Lext, labelOf (v "dim") i p.1 = p.2)
      (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) (bit : Bool) :
      Meets (ppZ v ++ recL2 v) (update (g r m i) (fixup v + 1) bit) := by
    intro p hp'
    have hin' : p ∈ Lext := by
      simp only [Lext, List.mem_append] at hp' ⊢
      tauto
    have hlt := hLext p hin'
    simp only [ppZ, recL2, List.mem_append, mem_zeroBandCells] at hp'
    have hq : p.1 ≠ fixup v + 1 := by
      rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> dsimp only <;> unfold fixup <;> omega
    rw [update_neq _ _ _ _ hq]
    refine (addback_readout_off v (f i) r.val _ m.val p.1 hlt ?_ ?_).trans (hi p hin')
    · rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> right <;> dsimp only <;> omega
    · rcases hp' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · left; dsimp only; omega
      · right; dsimp only; unfold fixup; omega
  have hmeet : ∀ x ∈ (Finset.univ : Finset I), w x ≠ 0 →
      Meets (ppZ v ++ recL2 v) (Fl x) ∧ Meets (ppZ v ++ recL2 v) (Gl x) := by
    intro x _ hw
    have hag : lf x q0 = lg x q0 := by
      by_contra hne
      exact hw (ite_eq_right hne)
    have hcf : cf x ≠ 0 := by simpa only [w, hag, ite_true] using! hw
    have hrho : rho x.2.2.1 x.2.2.2 ≠ 0 := by
      intro hz
      apply hcf
      simp only [cf, hz, zero_mul]
    have hm := ReadoutGraphSupport.meets_of_satCells_entry Lext hLext rho hcext
      x.2.2.1 x.2.2.2 hrho
    exact ⟨transfer x.2.2.1 hm.1 x.1 x.2.1 _, transfer x.2.2.2 hm.2 x.1 x.2.1 _⟩
  exact cond_lookup_branch F c v h aenv ht lookupRow2 rs
    (fun q hq ↦ by have := hrsb q hq; unfold fixup; omega) sigma hpos Finset.univ w Fl Gl
    hmeet he

#verify_clean lookup2_after_flag

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets marginal_stage satCells_of_marginal evalLin
  supported_of_satCells meets_invariant)
open scoped BigOperators ComplexOrder

/-- The comparator's record band. -/
def cmpRecs (v : String → Nat) : List Nat :=
  HoareAddNoCarryCoherent.recs (records v + 3 * v "ell" + 3) (v "ell" + 1)

/-- The strict comparison block (flip, parsed comparator, flip) passes a retained pair-sum
marginal, multiplying each pair by the strict comparison phases of its two labels. -/
theorem cond_compare_stage (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < records v + 3 * v "ell" + 3)
    (sigma : DensityMat (v "dim")) (hpos : sigma.PosSemidef)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 →
      Meets (carryZ v ++ flagC v ++ recCmp v) (Fl x) ∧
        Meets (carryZ v ++ flagC v ++ recCmp v) (Gl x))
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    let sp := HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
    forgetRest (v "dim") (cmpRecs v ++ K)
        (c_eval (.useq (flipCmd v) (.useq (cmpCmd v) (flipCmd v))) sigma) =
      forgetRest (v "dim") (cmpRecs v ++ K) (∑ x ∈ T,
        (w x * (sp (Fl x) * star (sp (Gl x)))) • outerOf (v "dim") (Fl x) (Gl x)) := by
  intro sp
  have hg := geo v h
  have := h.help_addr; have := h.addr_pp; have := h.ell2; have := h.pp_top; have := h.top_cb
  have hn : 2 ≤ v "ell" + 1 := by omega
  have hcb : v "helpBase" + (3 * (v "ell" + 1) + 3) ≤ records v + 3 * v "ell" + 3 := by
    unfold records; omega
  have hd : records v + 3 * v "ell" + 3 + (v "ell" + 1) ≤ v "dim" := by
    have := recCmp_fit v h (records v + 3 * v "ell" + 3 + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, rfl⟩)
    dsimp only at this; omega
  have hL : HoareCompareCoherent.LayoutAt (v "dim") (v "helpBase") (v "ell" + 1)
      (records v + 3 * v "ell" + 3) := ⟨hn, hcb, hd⟩
  have hflag : flag v = v "helpBase" + (3 * (v "ell" + 1) + 2) := by unfold flag; omega
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ by have := hK q hq; omega
  have hR : ∀ q ∈ cmpRecs v, q < v "dim" := fun q hq ↦ by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  let L := carryZ v ++ flagC v ++ recCmp v
  have hLfit : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recCmp_fit v h)
  have hLK : ∀ p ∈ L, ∀ q ∈ K, p.1 ≠ q := by
    intro p hp q hq
    have := hK q hq
    simp only [L, carryZ, flagC, recCmp, flag, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩ <;> dsimp only <;> omega
  have cells (u : Nat → Bool) (hu : Meets L u) :
      HoareCompareConsume.StrictCells (v "helpBase") (v "ell" + 1)
        (records v + 3 * v "ell" + 3) u := by
    refine ⟨fun i hi ↦ ?_, ?_, fun k hk ↦ ?_⟩
    · have := hu _ (List.mem_append_left _ (List.mem_append_left _
        ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩)))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! this
    · rw [← hflag]
      exact hu _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    · exact hu _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  have hsupp := supported_of_satCells L hLfit sigma
    (satCells_of_marginal K hKdim L hLfit hLK sigma hpos T w Fl Gl he hmeet)
  have hrail (u u' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ K → u q = u' q) :
      sp u = sp u' := by
    have hlt (q : Nat) (hq : q < v "cb") : q ∉ K := fun hm ↦ by have := (hK q hm).1; omega
    simp only [sp, HoareCompareConsume.strictPhase]
    rw [bitWord_congr _ _ _ (fun k hk ↦ hoff _ (by omega) (hlt _ (by omega))),
      bitWord_congr (fun k ↦ u (v "helpBase" + 3 * k)) (fun k ↦ u' (v "helpBase" + 3 * k)) _
        (fun k hk ↦ hoff _ (by omega) (hlt _ (by omega)))]
  exact marginal_stage K (cmpRecs v) hKdim hR (Meets L) (meets_invariant K L hLfit hLK)
    (evalLin (.useq (flipCmd v) (.useq (cmpCmd v) (flipCmd v))))
    (fun f g ↦ sp f * star (sp g)) id (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ hoff q hq hr ↦ hoff q hq hr)
    (fun f g f' g' _ _ _ _ hoff ↦ by
      show sp f * star (sp g) = sp f' * star (sp g')
      rw [hrail f f' (fun q hq hr ↦ (hoff q hq hr).1),
        hrail g g' (fun q hq hr ↦ (hoff q hq hr).2)])
    (fun f g hf hg ↦ HoareCompareConsume.strict_row_on_pair F (cmpCtx c v) (v "dim")
      (v "helpBase") (v "ell" + 1) (records v + 3 * v "ell" + 3) (cmp_values c v) hL f g
      (cells f hf) (cells g hg) (cmpRecs v ++ K)
      (fun q hlo hhi ↦ List.mem_append_left _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - (records v + 3 * v "ell" + 3), by omega, by omega⟩))
      (fun q hq k hk ↦ by
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨j, hj, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
          omega
        · have := hK q hq; omega)
      (cmpCmd v) cmpRow)
    sigma hsupp T w Fl Gl hmeet he

#verify_clean cond_compare_stage

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
