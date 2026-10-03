import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.MaskedPhase
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseConsume
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareUnlookPhaseupCoh
import FormalRV.Audit.Gidney2025.Semantic.Contracts.TransplantedLeafSpecs

/-! The Gidney masked-phase row is the full-state phase row of its own parsed source. The masked
grid meets it (`source_row`, `parsed_block`), and callers read it back on any superposition of
labels (`row_on_superposition`) through the row alone. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareMaskedPhaseConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open TransplantedLeafSpecs TransplantedLeafSpecs.Row
open GidneyEkera2021.HoareMaskedPhaseFlips (Values names)
open GidneyEkera2021.HoareMaskedPhaseFamily (sign)
open GidneyEkera2021.HoareMaskedPhaseConsume (canonical)
open GEWordContract (word fullKet phaseKet ampCtx wordVar)
open GEFullStatePilot (mpfCount mpfPhaseBody MpfLk mpfPhaseBody_value mpf_blockOf
  mpf_rowActionOf)

/-- the source's phase, `(-1)^(Σ mL . Σ mH . bit(Tbar[tOff + mL], mH)·bit(z, ppLow + mL)·
bit(z, ppHigh + mH))` -/
def phaseS : SExpr := (SExpr.neg (.lit 1)).pow mpfPhaseBody

theorem fields : g25MaskedPhaseFlipsReq.binders = [("α", none)] ∧
    g25MaskedPhaseFlipsReq.assumes = some { ket := fullKet (.var "z") } ∧
    g25MaskedPhaseFlipsReq.ensures = some { ket := phaseKet phaseS (.var "z") } :=
  ⟨rfl, rfl, rfl⟩

theorem bit_lookup : gDefsHere.find? (fun p => p.1 == "bit") = some ("bit",
    { params := ["e","k"], body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) :=
  rfl

/-- the source's `requires`, decoded -/
theorem bounds (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hr : SProp'.holds gDefsHere (F + 1) c g25MaskedPhaseFlipsReq.requires) :
    v "ppLow" + 2 ^ v "kL" ≤ v "ppHigh" ∧ v "ppHigh" + 2 ^ v "kH" ≤ v "dim" := by
  change _ ∧ _ ∧ _ ∧ _ at hr
  have va (n : String) (hn : n ∈ names) := valN_var gDefsHere (F + 1) c n (v n) (hv n hn)
  exact ⟨le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (va "ppLow" (by simp [names]))
      (valN_pow _ _ _ _ _ 2 (v "kL") (valN_lit _ _ _ _) (va "kL" (by simp [names]))))
      (va "ppHigh" (by simp [names])) hr.2.2.1,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (va "ppHigh" (by simp [names]))
      (valN_pow _ _ _ _ _ 2 (v "kH") (valN_lit _ _ _ _) (va "kH" (by simp [names]))))
      (va "dim" (by simp [names])) hr.2.2.2⟩

/-- the source's `requires` does not read the amplitude binder -/
theorem requires_amp (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (g : Nat → ℂ)
    (hr : SProp'.holds gDefsHere (F + 1) c g25MaskedPhaseFlipsReq.requires) :
    SProp'.holds gDefsHere (F + 1) (ampCtx c g) g25MaskedPhaseFlipsReq.requires := by
  have hvg : Values (ampCtx c g) v := hv
  change _ ∧ _ ∧ _ ∧ _ at hr ⊢
  have va (d : Ctx) (hd : Values d v) (n : String) (hn : n ∈ names) :=
    valN_var gDefsHere (F + 1) d n (v n) (hd n hn)
  have z (d : Ctx) := valN_lit gDefsHere (F + 1) d 0
  have sum (d : Ctx) (hd : Values d v) (b k : String) (hb : b ∈ names) (hk : k ∈ names) :=
    valN_add _ _ _ _ _ _ _ (va d hd b hb)
      (valN_pow _ _ _ _ _ 2 (v k) (valN_lit _ _ _ _) (va d hd k hk))
  exact ⟨holds_lt _ _ _ _ _ _ _ (z _) (va _ hvg "kL" (by simp [names]))
      (lt_of_holds _ _ _ _ _ _ _ (z _) (va _ hv "kL" (by simp [names])) hr.1),
    holds_lt _ _ _ _ _ _ _ (z _) (va _ hvg "kH" (by simp [names]))
      (lt_of_holds _ _ _ _ _ _ _ (z _) (va _ hv "kH" (by simp [names])) hr.2.1),
    holds_le _ _ _ _ _ _ _ (sum _ hvg "ppLow" "kL" (by simp [names]) (by simp [names]))
      (va _ hvg "ppHigh" (by simp [names]))
      (le_of_holds _ _ _ _ _ _ _ (sum _ hv "ppLow" "kL" (by simp [names]) (by simp [names]))
        (va _ hv "ppHigh" (by simp [names])) hr.2.2.1),
    holds_le _ _ _ _ _ _ _ (sum _ hvg "ppHigh" "kH" (by simp [names]) (by simp [names]))
      (va _ hvg "dim" (by simp [names]))
      (le_of_holds _ _ _ _ _ _ _ (sum _ hv "ppHigh" "kH" (by simp [names]) (by simp [names]))
        (va _ hv "dim" (by simp [names])) hr.2.2.2)⟩

theorem lookups (c : Ctx) (v : String → Nat) (hv : Values c v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (g : Nat → ℂ) (z : Nat) :
    MpfLk ((ampCtx c g).withVar "z" (z : ℂ)) (v "kL") (v "kH") (v "ppLow") (v "ppHigh")
      (v "tOff") tb := by
  have h (n : String) (hn : n ∈ names) (hz : "z" ≠ n) :
      ((ampCtx c g).withVar "z" (z : ℂ)).lookupVar n = (v n : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ hz]
    exact hv n hn
  exact ⟨h _ (by simp [names]) (by decide), h _ (by simp [names]) (by decide),
    h _ (by simp [names]) (by decide), h _ (by simp [names]) (by decide),
    h _ (by simp [names]) (by decide), ht⟩

theorem phase_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (g : Nat → ℂ)
    (z : Nat) :
    SExpr.evalF gDefsHere (F + 1) ((ampCtx c g).withVar "z" (z : ℂ)) phaseS =
      (-1 : ℂ) ^ mpfCount (v "kL") (v "kH") (v "ppLow") (v "ppHigh") (v "tOff") tb z :=
  valN_pow_neg_one _ _ _ _ _
    (mpfPhaseBody_value gDefsHere bit_lookup F _ (lookups c v hv tb ht g z) (wordVar c g z))

/-- The actual parsed Gidney row, met by the masked grid. -/
theorem source_row (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) :
    Block g25MaskedPhaseFlipsReq gDefsHere (F + 1) c (v "dim")
      (GidneyEkera2021.SemanticProof.mpfCom (v "dim")
        (fun i j ↦ (tb (v "tOff" + i)).testBit j)
        (v "ppLow") (v "ppHigh") (2 ^ v "kL") (2 ^ v "kH")) :=
  mpf_blockOf g25MaskedPhaseFlipsReq gDefsHere (F + 1) (v "dim") (v "kL") (v "kH") (v "ppLow")
    (v "ppHigh") (v "tOff") tb c phaseS fields.1 fields.2.1 fields.2.2
    (hv "dim" (by simp [names])) (phase_value F c v hv tb ht)
    (fun g hr ↦ bounds F (ampCtx c g) v hv hr)

#verify_clean source_row

/-- Identify the row's phase in the pointwise labels used by its callers. -/
theorem sign_value (v : String → Nat) (tb : Nat → Nat) (f : Nat → Bool) :
    sign v tb (canonical v f) = (-1 : ℂ) ^
      GidneyEkera2021.HoareUnlookPhaseupCoh.phaseExponent
        (fun lo hi ↦ (tb (v "tOff" + lo)).testBit hi)
        (v "ppLow") (v "ppHigh") (2 ^ v "kL") (2 ^ v "kH") f := by
  unfold sign canonical GidneyEkera2021.HoareUnlookPhaseupCoh.phaseExponent
  apply congrArg (fun n : Nat ↦ (-1 : ℂ) ^ n)
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← GidneyEkera2021.SemanticProof.mpf_cell_count,
    FormalRV.QParamSpec.BasisRail.testBit_bitWord _ _ _ (Finset.mem_range.mp hi),
    FormalRV.QParamSpec.BasisRail.testBit_bitWord _ _ _ (Finset.mem_range.mp hj)]

#verify_clean sign_value

/-- The row's sign on a label is the grid's sign on the label's machine word. -/
theorem sign_word (v : String → Nat) (tb : Nat → Nat) (f : Nat → Bool)
    (hsep : v "ppLow" + 2 ^ v "kL" ≤ v "ppHigh") (hfit : v "ppHigh" + 2 ^ v "kH" ≤ v "dim") :
    sign v tb (canonical v f) = (-1 : ℂ) ^ mpfCount (v "kL") (v "kH") (v "ppLow") (v "ppHigh")
      (v "tOff") tb (bitWord f (v "dim")) := by
  unfold sign canonical mpfCount
  apply congrArg (fun n : Nat ↦ (-1 : ℂ) ^ n)
  refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hH : 0 < 2 ^ v "kH" := Nat.two_pow_pos _
  simp only [bitN, testBit_bitWord _ _ _ hi', testBit_bitWord _ _ _ hj',
    testBit_bitWord _ _ _ (show v "ppLow" + i < v "dim" by omega),
    testBit_bitWord _ _ _ (show v "ppHigh" + j < v "dim" by omega)]

#verify_clean sign_word

theorem row_on_superposition (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    (hr : SProp'.holds gDefsHere (F + 1) c g25MaskedPhaseFlipsReq.requires)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (Fl : ι → Nat → Bool)
    (C : BaseCom (v "dim"))
    (callee : Block g25MaskedPhaseFlipsReq gDefsHere (F + 1) c (v "dim") C) :
    c_eval C (superOf (v "dim") S α Fl) =
      superOf (v "dim") S (fun i ↦ α i * sign v tb (canonical v (Fl i))) Fl := by
  obtain ⟨hsep, hfit⟩ := bounds F c v hv hr
  have hact := mpf_rowActionOf g25MaskedPhaseFlipsReq gDefsHere (F + 1) (v "dim") (v "kL")
    (v "kH") (v "ppLow") (v "ppHigh") (v "tOff") tb c phaseS fields.1 fields.2.1 fields.2.2
    (hv "dim" (by simp [names])) (phase_value F c v hv tb ht)
    (fun g ↦ requires_amp F c v hv g hr) C callee
  have hw (f : Nat → Bool) : f_to_vec (v "dim") f = word (v "dim") (bitWord f (v "dim")) :=
    GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below _ _ _
      (fun q hq ↦ (testBit_bitWord f _ q hq).symm)
  simp only [superOf, c_eval_finset_sum, c_eval_smul]
  refine Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ ?_))
  have hxy := hact _ _ (bitWord_lt (Fl x) (v "dim")) (bitWord_lt (Fl y) (v "dim"))
  simp only [id] at hxy
  rw [outerOf, hw (Fl x), hw (Fl y), hxy, sign_word v tb _ hsep hfit,
    sign_word v tb _ hsep hfit, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul]
  congr 1
  simp only [star_mul', star_pow, star_neg, star_one]
  ring

#verify_clean row_on_superposition

end FormalRV.Audit.Gidney2025.HoareMaskedPhaseConsume

namespace FormalRV.Audit.Gidney2025.HoareMaskedPhaseFlips

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open TransplantedLeafSpecs TransplantedLeafSpecs.Row
open GidneyEkera2021.HoareMaskedPhaseFlips (Values)

/-- The actual parsed Gidney call lowers to the masked grid, which meets the parsed row. -/
theorem parsed_block (F fuel : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (tb : Nat → Nat) (aenv : ArrEnv) (env venv : VarEnv)
    (harr : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    (htb : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) :
    ∃ C : BaseCom (v "dim"),
      (elabAt ResourceProof.gGadgets aenv (fuel + 6) env (.call "maskedPhaseFlips"
        [.lit (v "kL"), .lit (v "kH"), .lit (v "ppLow"), .lit (v "ppHigh"), .lit (v "tOff")]
        .idM)).toBaseCom aenv (v "dim") venv 0 = some C ∧
      Block g25MaskedPhaseFlipsReq gDefsHere (F + 1) c (v "dim") C :=
  ⟨_, GEFullStatePilot.mpf_lower ResourceProof.gGadgets ⟨_, rfl, rfl, rfl⟩ (v "dim") (v "kL")
      (v "kH") (v "ppLow") (v "ppHigh") (v "tOff") fuel aenv env venv tb htb,
    HoareMaskedPhaseConsume.source_row F c v hv tb harr⟩

#verify_clean parsed_block

end FormalRV.Audit.Gidney2025.HoareMaskedPhaseFlips
