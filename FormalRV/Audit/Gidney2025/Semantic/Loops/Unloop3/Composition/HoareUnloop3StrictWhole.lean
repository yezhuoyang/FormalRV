import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictFamily

/-!
# Strict reverse step of the third loop as one channel

This module assembles the third loop's strict reverse step `strictStep` as one channel. It proves the strict
wrap sign on family labels (`strict_wrap_sign`), the saved-reading phase (`step_saved_phase`), statements
3-23 with the record band forgotten (`step_pure`), and `step_whole`: on an input family, each input pair
with agreeing saved bits keeps its amplitude times the saved bit's wrap phase of both inputs.
-/

open FormalRV.Audit.Gidney2025.HoareLoop3CopyContract (copyC)

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackChain

/-- Extend the existing subtraction calculation to the paper's full-modulus endpoint. -/
theorem encoded_correction_le (bits p a s : Nat) (hp : p ≤ 2 ^ bits)
    (ha : a < p) (hs : s ≤ p) :
    let b := (a + (2 ^ (bits + 1) - s) % 2 ^ (bits + 1)) % 2 ^ (bits + 1)
    b.testBit bits = decide (a < s) ∧
      result bits p b = if a < s then a + p - s else a - s := by
  by_cases hlt : s < p
  · exact HoareLoop4StepChannel.encoded_correction bits p a s hp ha hlt
  have he : s = p := by omega
  subst s
  have hn : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ]; omega
  have hword : (2 ^ (bits + 1) - p) % 2 ^ (bits + 1) = 2 ^ (bits + 1) - p :=
    Nat.mod_eq_of_lt (by omega)
  have hb : a + (2 ^ (bits + 1) - p) < 2 ^ (bits + 1) := by omega
  have hdiv : (a + (2 ^ (bits + 1) - p)) / 2 ^ bits = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hbit : (a + (2 ^ (bits + 1) - p)).testBit bits = true := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  dsimp only
  rw [hword, Nat.mod_eq_of_lt hb, hbit, decide_eq_true ha, ite_eq_left ha]
  refine ⟨rfl, ?_⟩
  unfold result wrap
  rw [hbit]
  simp only [ite_true, one_mul]
  rw [show a + (2 ^ (bits + 1) - p) + p = 2 ^ (bits + 1) + a by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

#verify_clean encoded_correction_le

end FormalRV.Audit.Gidney2025.HoareModAddBackChain

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3StepLowering
open HoareModAddBackChain (wrap result)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The strict comparison against the second table word `p - s` reads the complement of the
add-back's borrow: its sign is minus the add-back readout's wrap sign. -/
theorem strict_wrap_sign (bits p a s : Nat) (hp : p ≤ 2 ^ bits) (ha : a < p) (hs : s ≤ p) :
    let b := (a + (2 ^ (bits + 1) - s) % 2 ^ (bits + 1)) % 2 ^ (bits + 1)
    (if HoareModAddBackChain.result bits p b < p - s then (-1 : ℂ) else 1) =
      -((-1 : ℂ) ^ HoareModAddBackChain.wrap bits b) := by
  dsimp only
  obtain ⟨hw, ho⟩ := HoareModAddBackChain.encoded_correction_le bits p a s hp ha hs
  have hw' : HoareModAddBackChain.wrap bits
      ((a + (2 ^ (bits + 1) - s) % 2 ^ (bits + 1)) % 2 ^ (bits + 1)) =
      if a < s then 1 else 0 := by
    unfold HoareModAddBackChain.wrap
    rw [hw]
    by_cases has : a < s <;> simp [has]
  rw [ho, hw']
  by_cases has : a < s
  · simp only [ite_eq_left has]
    rw [ite_eq_right (by omega)]
    norm_num
  · simp only [ite_eq_right has]
    rw [ite_eq_left (by omega)]
    norm_num

/-- The reading weight of a statement-15 reading at a saved record bit: the selected reading
needs the flag correction to differ from the saved bit, the unselected one to agree. -/
noncomputable def readW (v : String → Nat) (q : R15 v) (s : Bool) : ℂ :=
  Sum.elim
    (fun z : Fin (2 ^ (v "ell" + 1)) × R14 v ↦
      if xor (z.2.2.val.testBit 0) s = true then
        (1 / 2 : ℂ) ^ (v "ell" + 1) * (1 / 2) * (1 / 2) ^ (v "ell" + 1) else 0)
    (fun z : R14 v ↦
      if xor (z.2.val.testBit 0) s = false then (1 / 2 : ℂ) ^ (v "ell" + 1) * (1 / 2) else 0) q

/-- The input's wrap bit: whether the accumulator is below the subtracted table value. -/
def wIn (v : String → Nat) (sTab : Nat → Nat) (f : Nat → Bool) : Nat :=
  if accW v f < sTab (addrW v f) then 1 else 0

section side
variable (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (sTab : Nat → Nat)
  (hfirst : ∀ addr < 2 ^ (2 * v "w3"),
    anf1 v aenv addr = (2 ^ (v "ell" + 1) - sTab addr) % 2 ^ (v "ell" + 1))
  (hsecond : ∀ addr < 2 ^ (2 * v "w3"), table2 v aenv addr = v "modulus" - sTab addr)
  (hmod : v "modulus" ≤ 2 ^ v "ell") (hs : ∀ addr < 2 ^ (2 * v "w3"), sTab addr ≤ v "modulus")
  (f : Nat → Bool)
  (hpp : ∀ k < 2 ^ (2 * v "w3"), f (v "ppBase" + k) = false)
  (hrec : ∀ k < lkRecords v, f (v "cb" + k) = false)
  (hin : mxSubInput v (fun _ ↦ 0) f)
  (hcl : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, f p.1 = p.2)
  (hacc : accW v f < v "modulus")
include h hfirst hsecond hmod hs hpp hrec hin hcl hacc

/-- One side's reading factors on the input family, under the two table-value laws. -/
theorem side_factors (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) :
    let L := lsLabel v aenv f
    s14gL v r m L (v "cb" + v "rOff") = f (v "cb" + v "rOff") ∧
      s14LabelL v r m L (fixup v + 1) = xor (m.val.testBit 0) (f (v "cb" + v "rOff")) ∧
      kL v (fun _ ↦ 0) r m L = (-1 : ℂ) ^ (m.val * wIn v sTab f) ∧
      HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
          (out2 v aenv (s14LabelL v r m L)) = -((-1 : ℂ) ^ wIn v sTab f) := by
  intro L
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hslot : fixup v < v "cb" + v "rOff" := by
    have := h.slot_above
    unfold bandWidth at this
    unfold fixup release
    omega
  have hsd : v "cb" + v "rOff" < v "dim" := by
    have := h.slot_top; have := h.rec_dim; omega
  have h0 : ∀ k < v "ell" + 1, f (v "helpBase" + 3 * k) = false := fun k hk ↦ by
    simpa using! hin.2.2.2 k hk
  have hcar : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 2)) = false := hin.1
  have hmeet : Meets (extCells v) L := lsLabel_meets v h aenv (fun _ ↦ 0) f hpp hrec hin hcl
  have hsaved : L (v "cb" + v "rOff") = f (v "cb" + v "rOff") :=
    lsLabel_keep v h aenv f hpp hrec hcar _ hsd (Or.inr (by unfold fixup release at hslot; omega))
      (by unfold fixup release at hslot; omega)
  have haddr : addrW v L = addrW v f := lsLabel_addrW v h aenv f hpp hrec hcar
  have hA : addrW v f < 2 ^ (2 * v "w3") := bitWord_lt _ _
  have hS := hs _ hA
  have hacc' : accW v L = (accW v f + (2 ^ (v "ell" + 1) - sTab (addrW v f)) %
      2 ^ (v "ell" + 1)) % 2 ^ (v "ell" + 1) := by
    rw [lsLabel_accW v h aenv f hpp hrec h0 hcar, hfirst _ hA, Nat.add_comm]
  obtain ⟨hw, _⟩ := HoareModAddBackChain.encoded_correction_le (v "ell") (v "modulus")
    (accW v f) (sTab (addrW v f)) hmod hacc hS
  have hwrap : wrap (v "ell") (accW v L) = wIn v sTab f := by
    rw [hacc']
    unfold wrap wIn
    rw [hw]
    by_cases hlt : accW v f < sTab (addrW v f) <;> simp [hlt]
  obtain ⟨hflag, _, _, _, hsv⟩ := s14LabelL_facts v h r m L
  refine ⟨hsv.trans hsaved, hflag.trans (by rw [hsaved]), ?_, ?_⟩
  · unfold kL
    simp only [sign_word_zero, one_mul]
    change (-1 : ℂ) ^ (m.val * wrap (v "ell") (accW v L)) = _
    rw [hwrap]
  · have ht2 : table2 v aenv (addrW v L) < 2 ^ (v "ell" + 1) := by
      rw [haddr, hsecond _ hA, pow_succ]
      omega
    rw [strict_on_side v h aenv r m L (s14_transfer v h r m L hmeet) ht2, haddr,
      hsecond _ hA, ← hwrap, hacc']
    exact strict_wrap_sign (v "ell") (v "modulus") (accW v f) (sTab (addrW v f)) hmod hacc hS

end side

theorem wIn_cases (v : String → Nat) (sTab : Nat → Nat) (f : Nat → Bool) :
    wIn v sTab f = 0 ∨ wIn v sTab f = 1 := by
  unfold wIn
  split_ifs <;> simp

/-- Statement 15's vented coefficient on the input family: a reading weight on agreeing saved
bits, times the saved bit's wrap phase of both inputs. Under the two table-value laws the
strict comparison and the add-back readout phases leave exactly this. -/
theorem c15L_family (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (sTab : Nat → Nat)
    (hfirst : ∀ addr < 2 ^ (2 * v "w3"),
      anf1 v aenv addr = (2 ^ (v "ell" + 1) - sTab addr) % 2 ^ (v "ell" + 1))
    (hsecond : ∀ addr < 2 ^ (2 * v "w3"), table2 v aenv addr = v "modulus" - sTab addr)
    (hmod : v "modulus" ≤ 2 ^ v "ell") (hs : ∀ addr < 2 ^ (2 * v "w3"), sTab addr ≤ v "modulus")
    (q : R15 v) (f g : Nat → Bool)
    (hppf : ∀ k < 2 ^ (2 * v "w3"), f (v "ppBase" + k) = false)
    (hrecf : ∀ k < lkRecords v, f (v "cb" + k) = false)
    (hinf : mxSubInput v (fun _ ↦ 0) f)
    (hclf : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, f p.1 = p.2)
    (haccf : accW v f < v "modulus")
    (hppg : ∀ k < 2 ^ (2 * v "w3"), g (v "ppBase" + k) = false)
    (hrecg : ∀ k < lkRecords v, g (v "cb" + k) = false)
    (hing : mxSubInput v (fun _ ↦ 0) g)
    (hclg : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, g p.1 = p.2)
    (haccg : accW v g < v "modulus") :
    c15L v aenv (fun _ ↦ 0) q (lsLabel v aenv f) (lsLabel v aenv g) =
      (if f (v "cb" + v "rOff") = g (v "cb" + v "rOff") then
        readW v q (f (v "cb" + v "rOff")) else 0) *
        (-1 : ℂ) ^ ((if f (v "cb" + v "rOff") = true then 1 else 0) *
          (wIn v sTab f + wIn v sTab g)) := by
  have sf := side_factors v h aenv sTab hfirst hsecond hmod hs f hppf hrecf hinf hclf haccf
  have sg := side_factors v h aenv sTab hfirst hsecond hmod hs g hppg hrecg hing hclg haccg
  rcases wIn_cases v sTab f with wf | wf <;> rcases wIn_cases v sTab g with wg | wg
  all_goals
    rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
    all_goals
      obtain ⟨f1, f2, f3, f4⟩ := sf r m
      obtain ⟨g1, g2, g3, g4⟩ := sg r m
      simp only [c15L, c14L, readW, Sum.elim_inl, Sum.elim_inr, f1, f2, f3, f4, g1, g2, g3, g4,
        wf, wg]
      rcases m with ⟨_ | _ | mv, hmv⟩
      rotate_left 2
      · exfalso
        simp at hmv
      all_goals
        cases f (v "cb" + v "rOff") <;> cases g (v "cb" + v "rOff") <;> simp <;> ring

#verify_clean strict_wrap_sign
#verify_clean side_factors
#verify_clean wIn_cases
#verify_clean c15L_family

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
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets Supported pairSum pairKernel)
open scoped BigOperators ComplexOrder

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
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
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v) ++
    recSub v, lab x p.1 = p.2)
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "ell" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))
  (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
  (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
  (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
  (tb : Nat → Nat) (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (2 * v "w3")))


include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb copyRows hA hB in
/-- Statements 3-23 of the strict reverse step on an input family with rail 0 clear, under the
table laws: each reading carries its reading weight on input pairs with agreeing saved bits,
times the saved bit's wrap phase of both inputs. The lookup-table readout signs, the strict
comparison and the add-back readout phases are all accounted for. -/
theorem step_saved_phase (htable : ∀ n, table n = 0) (sTab : Nat → Nat)
    (hfirst : ∀ addr < 2 ^ (2 * v "w3"),
      anf1 v aenv addr = (2 ^ (v "ell" + 1) - sTab addr) % 2 ^ (v "ell" + 1))
    (hsecond : ∀ addr < 2 ^ (2 * v "w3"), table2 v aenv addr = v "modulus" - sTab addr)
    (hmod : v "modulus" ≤ 2 ^ v "ell") (hs : ∀ addr < 2 ^ (2 * v "w3"), sTab addr ≤ v "modulus")
    (hacc : ∀ x ∈ S, accW v (lab x) < v "modulus") :
    let L := fun x ↦ lsLabel v aenv (lab x)
    let U := HoareLoop3CoherentCopies.uncopied v
    let sv := fun x ↦ lab x (v "cb" + v "rOff")
    forgetRest (v "dim") ((relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v))
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") ((relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v))
        (∑ q : R15 v, ∑ x ∈ S, ∑ x' ∈ S,
          (a x * star (a x') * ((if sv x = sv x' then readW v q (sv x) else 0) *
            (-1 : ℂ) ^ ((if sv x = true then 1 else 0) *
              (wIn v sTab (lab x) + wIn v sTab (lab x'))))) •
            outerOf (v "dim") (U (s15LabelL v aenv q (L x))) (U (s15LabelL v aenv q (L x')))) := by
  intro L U sv
  have htab : table = fun _ ↦ 0 := funext htable
  subst htab
  have hfam := step_family F c v h hv aenv ht S a lab (fun _ ↦ 0) hpp hrec hin lookupRow subRow
    clean cAB hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb copyRows hA hB
  dsimp only at hfam
  rw [hfam]
  congr 1
  refine Finset.sum_congr rfl (fun q _ ↦ Finset.sum_congr rfl (fun x hx ↦
    Finset.sum_congr rfl (fun x' hx' ↦ ?_)))
  have hcl (y : ι) (hy : y ∈ S) :
      ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, lab y p.1 = p.2 :=
    fun p hp' ↦ clean y hy p (by simp only [List.mem_append] at hp' ⊢; tauto)
  rw [c15L_family v h aenv sTab hfirst hsecond hmod hs q (lab x) (lab x')
    (hpp x hx) (hrec x hx) (hin x hx) (hcl x hx) (hacc x hx)
    (hpp x' hx') (hrec x' hx') (hin x' hx') (hcl x' hx') (hacc x' hx')]

end

#verify_clean step_saved_phase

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
open HoareUnloop3StepLowering
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The reading weights of statement 15 sum to one at either saved bit. -/
theorem readW_sum (v : String → Nat) (s : Bool) : ∑ q : R15 v, readW v q s = 1 := by
  have hm (c : ℂ) (b : Bool) :
      ∑ m : Fin (2 ^ 1), (if xor (m.val.testBit 0) s = b then c else 0) = c := by
    rw [show (2 : Nat) ^ 1 = 2 from rfl, Fin.sum_univ_two]
    cases s <;> cases b <;> simp
  simp only [readW, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  simp only [one_div, inv_pow]
  field_simp
  ring

/-- Off the step's record band, the add-back output does not depend on the readings. -/
theorem s14gL_offB (v : String → Nat) (h : Layout v) (r r' : Fin (2 ^ (v "ell" + 1)))
    (m m' : Fin (2 ^ 1)) (u : Nat → Bool) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w) :
    s14gL v r m u w = s14gL v r' m' u w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hbw : release v + 3 * v "ell" + 3 ≤ v "cb" + bandWidth v := by
    unfold bandWidth; unfold release; omega
  have hfix : ¬ (w = release v + 2 * v "ell" + 1 + v "ell") := by omega
  unfold s14gL label HoareConstAddCoherent.labIn
  simp only [ite_eq_right hfix]
  split_ifs <;> first
    | rfl
    | rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw,
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
          (fun k hk ↦ by omega),
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
          (fun k hk ↦ by omega)]

/-- Off the step's record band, a statement-15 side does not depend on the readings. -/
theorem s15LabelL_offB (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q q' : R15 v)
    (u : Nat → Bool) (hu : Meets (extCells v) u) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + bandWidth v ≤ w) :
    s15LabelL v aenv q u w = s15LabelL v aenv q' u w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hbw : records v + 5 * v "ell" + 5 ≤ v "cb" + bandWidth v := by
    unfold bandWidth records; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have indep (r r' : Fin (2 ^ (v "ell" + 1))) (m m' : Fin (2 ^ 1)) :
      s14LabelL v r m u w = s14LabelL v r' m' u w := by
    unfold s14LabelL
    rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
    exact s14gL_offB v h r r' m m' u w hw hB
  have sel (m2 : Fin (2 ^ (v "ell" + 1))) (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) :
      s15LabelL v aenv (Sum.inl (m2, (r, m))) u w = s14LabelL v r m u w := by
    show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
      (out2 v aenv (s14LabelL v r m u)) w = s14LabelL v r m u w
    have hpost := s14_transfer v h r m u hu
    obtain ⟨_, hr0, _, _, _⟩ := s14LabelL_facts v h r m u
    by_cases hd : ∃ k < v "ell" + 1, w = v "helpBase" + 3 * k
    · obtain ⟨k, hk, rfl⟩ := hd
      rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by decide)
          (fun a b _ _ ↦ by unfold rec2; omega) k hk, hr0 k hk]
    have hd' : ∀ k < v "ell" + 1, w ≠ v "helpBase" + 3 * k := fun k hk he ↦ hd ⟨k, hk, he⟩
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd' (fun k hk ↦ by unfold rec2; omega)]
    by_cases hpp : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (2 * v "w3")
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (2 * v "w3"), w = v "ppBase" + j :=
        ⟨w - v "ppBase", by omega, by omega⟩
      have e1 : out2 v aenv (s14LabelL v r m u) (v "ppBase" + j) = false :=
        HoareLookupWriters.label_pp (lookup2Values v) _ _ _ j hj
      rw [e1]
      exact (hpost (v "ppBase" + j, false) (by
        have hm : (v "ppBase" + j, false) ∈ ppZ v := (mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩
        simp only [postCells, List.mem_append]; tauto)).symm
    · exact out2_off v h aenv _ hpost w hw (by omega) hd'
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩ <;> rcases q' with ⟨m2', r', m'⟩ | ⟨r', m'⟩
  · rw [sel, sel]
    exact indep _ _ _ _
  · rw [sel]
    exact indep _ _ _ _
  · rw [sel]
    exact indep _ _ _ _
  · exact indep _ _ _ _

#verify_clean readW_sum
#verify_clean s14gL_offB
#verify_clean s15LabelL_offB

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
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The step's whole record band. -/
def stepBand (v : String → Nat) : List Nat := HoareAddNoCarryCoherent.recs (v "cb") (bandWidth v)

theorem mem_stepBand (v : String → Nat) (w : Nat) :
    w ∈ stepBand v ↔ v "cb" ≤ w ∧ w < v "cb" + bandWidth v := by
  unfold stepBand
  rw [HoareAddNoCarryCoherent.mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro hw
    exact ⟨w - v "cb", by omega, by omega⟩

/-- An admitted input label's statement-15 sides agree on the step's record band whenever the
two inputs carry the same saved bit. -/
theorem band_agree (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q : R15 v)
    (f g : Nat → Bool)
    (hppf : ∀ k < 2 ^ (2 * v "w3"), f (v "ppBase" + k) = false)
    (hrecf : ∀ k < lkRecords v, f (v "cb" + k) = false)
    (hinf : mxSubInput v (fun _ ↦ 0) f)
    (hclf : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, f p.1 = p.2)
    (hppg : ∀ k < 2 ^ (2 * v "w3"), g (v "ppBase" + k) = false)
    (hrecg : ∀ k < lkRecords v, g (v "cb" + k) = false)
    (hing : mxSubInput v (fun _ ↦ 0) g)
    (hclg : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, g p.1 = p.2)
    (hsv : f (v "cb" + v "rOff") = g (v "cb" + v "rOff")) (w : Nat) (hw : w ∈ stepBand v) :
    HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q (lsLabel v aenv f)) w =
      HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q (lsLabel v aenv g)) w := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfx : fixup v = release v + 3 * v "ell" + 1 := by unfold fixup; omega
  have hbw : v "cb" + bandWidth v = records v + 5 * v "ell" + 5 + relW v + relW v := by
    unfold bandWidth records relW; omega
  have hband := (geo v h).2.2.2.1
  have hslot : v "cb" + bandWidth v ≤ v "cb" + v "rOff" := by have := h.slot_above; omega
  have hsd : v "cb" + v "rOff" < v "dim" := by have := h.slot_top; have := h.rec_dim; omega
  obtain ⟨hw1, hw2⟩ := (mem_stepBand v w).mp hw
  have hwd : w < v "dim" := by omega
  rw [HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega)),
    HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega))]
  -- the two admitted statement-4 labels
  have prep (u : Nat → Bool) (hpp : ∀ k < 2 ^ (2 * v "w3"), u (v "ppBase" + k) = false)
      (hrec : ∀ k < lkRecords v, u (v "cb" + k) = false) (hin : mxSubInput v (fun _ ↦ 0) u)
      (hcl : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, u p.1 = p.2) :
      Meets (extCells v) (lsLabel v aenv u) ∧
        (∀ x, x < v "dim" → v "ppBase" + 2 ^ (2 * v "w3") ≤ x →
          v "helpBase" + 3 * (v "ell" + 1) ≤ x → lsLabel v aenv u x = u x) :=
    ⟨lsLabel_meets v h aenv (fun _ ↦ 0) u hpp hrec hin hcl,
      fun x hx hlo hhi ↦ lsLabel_keep v h aenv u hpp hrec hin.1 x hx (Or.inr hlo) hhi⟩
  obtain ⟨mf, kf⟩ := prep f hppf hrecf hinf hclf
  obtain ⟨mg, kg⟩ := prep g hppg hrecg hing hclg
  -- the records forgotten through the suffix are clear on both sides
  by_cases hR : w ∈ relRecs v ++ condRecs v
  · rw [s15LabelL_R v h aenv q _ mf w hR, s15LabelL_R v h aenv q _ mg w hR]
  -- the lookup and subtraction records keep the clean inputs
  by_cases hls : w < release v + v "ell"
  · rw [s15LabelL_rs v h aenv q _ mf w ⟨hw1, hls⟩ hwd,
      s15LabelL_rs v h aenv q _ mg w ⟨hw1, hls⟩ hwd,
      kf w hwd (by omega) (by omega), kg w hwd (by omega) (by omega)]
    by_cases hl : w < release v
    · obtain ⟨k, hk, rfl⟩ : ∃ k < lkRecords v, w = v "cb" + k := ⟨w - v "cb", by omega, by omega⟩
      rw [hrecf k hk, hrecg k hk]
    · obtain ⟨k, hk, rfl⟩ : ∃ k < v "ell", w = release v + k := ⟨w - release v, by omega, by omega⟩
      rw [hinf.2.1 k hk, hing.2.1 k hk]
  -- the remaining band wires: first readout, flag records, second readout
  have notR (lo n : Nat) (hsub : ∀ k < n, lo + k ∈ relRecs v ++ condRecs v)
      (hlo : lo ≤ w) (hn : w < lo + n) : False :=
    hR (by obtain ⟨k, hk, rfl⟩ : ∃ k < n, w = lo + k := ⟨w - lo, by omega, by omega⟩
           exact hsub k hk)
  have inCond (lo n : Nat) (hl : HoareAddNoCarryCoherent.recs lo n = cmpRecs v ∨
      HoareAddNoCarryCoherent.recs lo n =
        HoareAddNoCarryCoherent.recs (release v + 3 * v "ell" + 3) (lkRecords v) ∨
      HoareAddNoCarryCoherent.recs lo n =
        HoareAddNoCarryCoherent.recs (release v + 2 * v "ell" + 1) (v "ell")) :
      ∀ k < n, lo + k ∈ relRecs v ++ condRecs v := by
    intro k hk
    have hm : lo + k ∈ HoareAddNoCarryCoherent.recs lo n :=
      (HoareAddNoCarryCoherent.mem_recs _ _ _).mpr ⟨k, hk, rfl⟩
    apply List.mem_append_right
    unfold condRecs
    rcases hl with hl | hl | hl <;> rw [hl] at hm <;> simp only [List.mem_append] <;> tauto
  have hnotAB : ¬ (release v + 2 * v "ell" + 1 ≤ w ∧ w < release v + 3 * v "ell" + 1) :=
    fun hc ↦ notR _ _ (inCond (release v + 2 * v "ell" + 1) (v "ell") (Or.inr (Or.inr rfl)))
      hc.1 (by omega)
  have hnotL2 : ¬ (release v + 3 * v "ell" + 3 ≤ w ∧ w < records v + 3 * v "ell" + 3) :=
    fun hc ↦ notR _ _ (inCond (release v + 3 * v "ell" + 3) (lkRecords v) (Or.inr (Or.inl rfl)))
      hc.1 (by omega)
  have hnotCmp : ¬ (records v + 3 * v "ell" + 3 ≤ w ∧ w < records v + 4 * v "ell" + 4) :=
    fun hc ↦ notR _ _ (inCond (records v + 3 * v "ell" + 3) (v "ell" + 1) (Or.inl rfl))
      hc.1 (by omega)
  have hnotRel : ¬ (records v + 5 * v "ell" + 5 ≤ w) := by
    intro hc
    apply hR
    apply List.mem_append_left
    simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    omega
  -- per-reading values on the flag-corrected side
  have side (u : Nat → Bool) (hu : Meets (extCells v) (lsLabel v aenv u))
      (hku : ∀ x, x < v "dim" → v "ppBase" + 2 ^ (2 * v "w3") ≤ x →
        v "helpBase" + 3 * (v "ell" + 1) ≤ x → lsLabel v aenv u x = u x)
      (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) :
      s14LabelL v r m (lsLabel v aenv u) w =
        if w < release v + 2 * v "ell" + 1 then r.val.testBit (w - (release v + v "ell"))
        else if w = fixup v then m.val.testBit 0
        else if w = fixup v + 1 then xor (m.val.testBit 0) (u (v "cb" + v "rOff"))
        else false := by
    by_cases h1 : w < release v + 2 * v "ell" + 1
    · rw [ite_eq_left h1]
      obtain ⟨k, hk, rfl⟩ : ∃ k < v "ell" + 1, w = release v + v "ell" + k :=
        ⟨w - (release v + v "ell"), by omega, by omega⟩
      unfold s14LabelL
      rw [update_neq _ _ _ _ (by omega)]
      rw [show release v + v "ell" + k - (release v + v "ell") = k by omega]
      exact addback_readout_record v h _ _ _ _ k hk
    rw [ite_eq_right h1]
    by_cases h2 : w = fixup v
    · subst h2
      rw [ite_eq_left rfl]
      unfold s14LabelL
      rw [update_neq _ _ _ _ (by omega)]
      exact (addback_flag_cells v h _ r.val _ m.val).1
    rw [ite_eq_right h2]
    by_cases h3 : w = fixup v + 1
    · subst h3
      rw [ite_eq_left rfl, (s14LabelL_facts v h r m _).1,
        hku _ hsd (by omega) (by omega)]
    rw [ite_eq_right h3]
    -- only the second readout's records remain, clean before statement 15
    have hm2 : records v + 4 * v "ell" + 4 ≤ w ∧ w < records v + 5 * v "ell" + 5 := by omega
    obtain ⟨k, hk, hwk⟩ : ∃ k < v "ell" + 1, w = records v + 4 * v "ell" + 4 + k :=
      ⟨w - (records v + 4 * v "ell" + 4), by omega, by omega⟩
    subst hwk
    exact s14_transfer v h r m _ hu (records v + 4 * v "ell" + 4 + k, false) (by
      have hm : (records v + 4 * v "ell" + 4 + k, false) ∈ recMx2 v :=
        (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩
      simp only [postCells, List.mem_append]
      tauto)
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
  · show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
        (out2 v aenv (s14LabelL v r m (lsLabel v aenv f))) w =
      HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
        (out2 v aenv (s14LabelL v r m (lsLabel v aenv g))) w
    by_cases hr2 : ∃ k < v "ell" + 1, w = rec2 v + k
    · obtain ⟨k, hk, rfl⟩ := hr2
      rw [HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk,
        HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk]
    have hr2' : ∀ k < v "ell" + 1, w ≠ rec2 v + k := fun k hk he ↦ hr2 ⟨k, hk, he⟩
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega) hr2',
      HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega) hr2',
      out2_off v h aenv _ (s14_transfer v h r m _ mf) w hwd (Or.inl (by omega))
        (fun j hj ↦ by omega),
      out2_off v h aenv _ (s14_transfer v h r m _ mg) w hwd (Or.inl (by omega))
        (fun j hj ↦ by omega),
      side f mf kf r m, side g mg kg r m, hsv]
  · show s14LabelL v r m (lsLabel v aenv f) w = s14LabelL v r m (lsLabel v aenv g) w
    rw [side f mf kf r m, side g mg kg r m, hsv]

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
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
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v) ++
    recSub v, lab x p.1 = p.2)
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "ell" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))
  (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
  (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
  (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
  (tb : Nat → Nat) (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (2 * v "w3")))


include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb copyRows hA hB in
/-- Statements 3-23 of the strict reverse step with the whole record band forgotten: the
readings sum out, and every input pair with agreeing saved bits keeps its amplitude times the
saved bit's wrap phase of both inputs, on labels independent of the readings. -/
theorem step_pure (htable : ∀ n, table n = 0) (sTab : Nat → Nat)
    (hfirst : ∀ addr < 2 ^ (2 * v "w3"),
      anf1 v aenv addr = (2 ^ (v "ell" + 1) - sTab addr) % 2 ^ (v "ell" + 1))
    (hsecond : ∀ addr < 2 ^ (2 * v "w3"), table2 v aenv addr = v "modulus" - sTab addr)
    (hmod : v "modulus" ≤ 2 ^ v "ell") (hs : ∀ addr < 2 ^ (2 * v "w3"), sTab addr ≤ v "modulus")
    (hacc : ∀ x ∈ S, accW v (lab x) < v "modulus") (q0 : R15 v) :
    let D := fun x ↦ HoareLoop3CoherentCopies.uncopied v
      (s15LabelL v aenv q0 (lsLabel v aenv (lab x)))
    let sv := fun x ↦ lab x (v "cb" + v "rOff")
    forgetRest (v "dim") (stepBand v)
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") (stepBand v) (∑ x ∈ S, ∑ x' ∈ S,
        (a x * star (a x') * ((if sv x = sv x' then 1 else 0) *
          (-1 : ℂ) ^ ((if sv x = true then 1 else 0) *
            (wIn v sTab (lab x) + wIn v sTab (lab x'))))) •
          outerOf (v "dim") (D x) (D x')) := by
  intro D sv
  have htab : table = fun _ ↦ 0 := funext htable
  subst htab
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hbw : v "cb" + bandWidth v = records v + 5 * v "ell" + 5 + relW v + relW v := by
    unfold bandWidth records relW; omega
  have hband := (geo v h).2.2.2.1
  let B := stepBand v
  let K := (relRecs v ++ condRecs v) ++ (subRecs v ++ lkRecs v)
  have hBd : ∀ w ∈ B, w < v "dim" := fun w hw ↦ by
    have := (mem_stepBand v w).mp hw; omega
  have hKB : ∀ w ∈ K, w ∈ B := by
    intro w hw
    apply (mem_stepBand v w).mpr
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hw
        omega
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
        omega
      rcases List.mem_append.mp hw with hw | hw
      all_goals
        obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hw
        omega
    · have := mem_lsRecs v w hw
      omega
  have hKd : ∀ w ∈ K, w < v "dim" := fun w hw ↦ hBd w (hKB w hw)
  have hsp := step_saved_phase F c v h hv aenv ht S a lab (fun _ ↦ 0) hpp hrec hin lookupRow
    subRow clean cAB hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb copyRows hA hB
    (fun _ ↦ rfl) sTab hfirst hsecond hmod hs hacc
  dsimp only at hsp
  have hcl (y : ι) (hy : y ∈ S) :
      ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v, lab y p.1 = p.2 :=
    fun p hp' ↦ clean y hy p (by simp only [List.mem_append] at hp' ⊢; tauto)
  have lin {τ : Type} (T : Finset τ) (X : τ → DensityMat (v "dim")) :
      forgetRest (v "dim") B (∑ t ∈ T, X t) = ∑ t ∈ T, forgetRest (v "dim") B (X t) :=
    c_eval_finset_sum _ _ _
  rw [← FormalRV.QParamSpec.Hoare.forgetRest_absorb_subset (v "dim") K B hKB hKd, hsp,
    FormalRV.QParamSpec.Hoare.forgetRest_absorb_subset (v "dim") K B hKB hKd]
  -- every reading gives the same forgotten pair
  have hterm (q : R15 v) (x x' : ι) (hx : x ∈ S) (hx' : x' ∈ S) (hsx : sv x = sv x') :
      forgetRest (v "dim") B (outerOf (v "dim")
        (HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q (lsLabel v aenv (lab x))))
        (HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q (lsLabel v aenv (lab x'))))) =
      forgetRest (v "dim") B (outerOf (v "dim") (D x) (D x')) := by
    have mx := lsLabel_meets v h aenv (fun _ ↦ 0) (lab x) (hpp x hx) (hrec x hx) (hin x hx)
      (hcl x hx)
    have mx' := lsLabel_meets v h aenv (fun _ ↦ 0) (lab x') (hpp x' hx') (hrec x' hx')
      (hin x' hx') (hcl x' hx')
    have offB (u : Nat → Bool) (hu : Meets (extCells v) u) (w : Nat) (hw : w < v "dim")
        (hwB : w ∉ B) : HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q u) w =
          HoareLoop3CoherentCopies.uncopied v (s15LabelL v aenv q0 u) w := by
      have hout (w' : Nat) (hw' : w' < v "dim") (hwB' : w' ∉ B) :
          s15LabelL v aenv q u w' = s15LabelL v aenv q0 u w' :=
        s15LabelL_offB v h aenv q q0 u hu w' hw' (by
          by_contra hc
          push Not at hc
          exact hwB' ((mem_stepBand v w').mpr hc))
      by_cases hc : w < v "cb"
      · exact uncopied_congr v h _ _ (fun w' hw' ↦ hout w' (by omega)
          (fun hm ↦ by have := (mem_stepBand v w').mp hm; omega)) w hc
      · rw [HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega)),
          HoareLoop3CoherentCopies.uncopied_off v _ w (Or.inr (by omega))]
        exact hout w hw hwB
    apply forgetRest_outerOf_congr B hBd
    · exact fun w hw hwB ↦ offB _ mx w hw hwB
    · exact fun w hw hwB ↦ offB _ mx' w hw hwB
    · exact fun w hw ↦ band_agree v h aenv q (lab x) (lab x') (hpp x hx) (hrec x hx) (hin x hx)
        (hcl x hx) (hpp x' hx') (hrec x' hx') (hin x' hx') (hcl x' hx') hsx w hw
    · exact fun w hw ↦ band_agree v h aenv q0 (lab x) (lab x') (hpp x hx) (hrec x hx)
        (hin x hx) (hcl x hx) (hpp x' hx') (hrec x' hx') (hin x' hx') (hcl x' hx') hsx w hw
  rw [lin, lin]
  simp only [lin, forgetRest_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' hx' ↦ ?_)
  by_cases hsx : lab x (v "cb" + v "rOff") = lab x' (v "cb" + v "rOff")
  · have ht := fun q ↦ hterm q x x' hx hx' hsx
    simp only [ht, sv, ite_eq_left hsx]
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← Finset.sum_mul, readW_sum]
  · simp only [sv, ite_eq_right hsx, zero_mul, mul_zero, zero_smul, Finset.sum_const_zero]

end

#verify_clean mem_stepBand
#verify_clean band_agree
#verify_clean step_pure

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
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The strict reverse step: the two copies, statements 3-14, the strict conditional arm, the
products, vents and releases, and the two uncopies. -/
noncomputable def strictStep (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (v "dim") :=
  .useq (.useq (copyC v true) (copyC v false))
    (.useq (step14Cmd v aenv) (.useq (condCmd v aenv) (.useq (suffixCmd v tb)
      (uncopyCmd v))))

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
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
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ recsAfterAB v) ++
    recSub v, lab x p.1 = p.2)
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "ell" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))
  (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
  (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
  (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
  (tb : Nat → Nat) (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (2 * v "w3")))


include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb copyRows hA hB in
/-- The whole strict reverse step on an input family `lab0` whose copied labels are `lab`: with
the record band forgotten, each input pair with agreeing saved bits keeps its amplitude times
the saved bit's wrap phase of both inputs. -/
theorem step_whole (lab0 : ι → Nat → Bool)
    (hcopy : ∀ x ∈ S, lab x = HoareLoop3CoherentCopies.copied v (lab0 x))
    (htable : ∀ n, table n = 0) (sTab : Nat → Nat)
    (hfirst : ∀ addr < 2 ^ (2 * v "w3"),
      anf1 v aenv addr = (2 ^ (v "ell" + 1) - sTab addr) % 2 ^ (v "ell" + 1))
    (hsecond : ∀ addr < 2 ^ (2 * v "w3"), table2 v aenv addr = v "modulus" - sTab addr)
    (hmod : v "modulus" ≤ 2 ^ v "ell") (hs : ∀ addr < 2 ^ (2 * v "w3"), sTab addr ≤ v "modulus")
    (hacc : ∀ x ∈ S, accW v (lab x) < v "modulus") (q0 : R15 v) :
    let D := fun x ↦ HoareLoop3CoherentCopies.uncopied v
      (s15LabelL v aenv q0 (lsLabel v aenv (lab x)))
    let sv := fun x ↦ lab x (v "cb" + v "rOff")
    forgetRest (v "dim") (stepBand v) (c_eval (strictStep v aenv tb)
        (superOf (v "dim") S a lab0)) =
      forgetRest (v "dim") (stepBand v) (∑ x ∈ S, ∑ x' ∈ S,
        (a x * star (a x') * ((if sv x = sv x' then 1 else 0) *
          (-1 : ℂ) ^ ((if sv x = true then 1 else 0) *
            (wIn v sTab (lab x) + wIn v sTab (lab x'))))) •
          outerOf (v "dim") (D x) (D x')) := by
  intro D sv
  have hcp := HoareLoop3CoherentCopies.copies F c v (cascade_geometry v h) S a lab0 copyRows
  have hlab : superOf (v "dim") S a (fun x ↦ HoareLoop3CoherentCopies.copied v (lab0 x)) =
      superOf (v "dim") S a lab := by
    apply HoareCascadeConsume.superOf_congr_on
    intro x hx q _
    rw [hcopy x hx]
  have hstep : c_eval (strictStep v aenv tb) (superOf (v "dim") S a lab0) =
      c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
        (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab)))) := by
    show c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
      (c_eval (step14Cmd v aenv) (c_eval (.useq (copyC v true) (copyC v false))
        (superOf (v "dim") S a lab0))))) = _
    rw [show c_eval (.useq (copyC v true) (copyC v false)) (superOf (v "dim") S a lab0) =
      superOf (v "dim") S a (fun x ↦ HoareLoop3CoherentCopies.copied v (lab0 x)) from hcp, hlab]
  rw [hstep]
  exact step_pure F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean cAB
    hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb copyRows hA hB htable sTab hfirst hsecond
    hmod hs hacc q0

end

#verify_clean step_whole

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
