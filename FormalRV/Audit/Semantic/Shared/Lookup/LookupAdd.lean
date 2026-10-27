import FormalRV.Audit.Semantic.Shared.Lookup.Unlookup
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow

/-!
# The lookup addition: look an entry up, add it, measure it away

A windowed multiplication adds table entries into an accumulator one window at a time (Jacinto2026's
`jcLookupAdd`): the split word lookup writes the entry `v a` at the address `a` into a clean
register `[tB, tB + W)`, the measured adder adds that register into the target `[yB, yB + L)`, and
the measured unlookup clears the register again.  `la_mix` composes the three measuring
relabellings (`wordSplit_mix`, `adder_mix`, `unlookup_mix`): on a label whose scratch wires and
records are clear (`LAClean`), the command adds `v a mod 2^W` into the target modulo `2^L`
(`laOut`) and leaves its records a uniform mixture.  The address the unlookup reads must give the
same entry as the lookup's (`hent`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.LookupAdd

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (MixAct bitWord_congr bitWord_eq_iff)
open FormalRV.Examples.Lookup.SegCohGeneric (XCov XCov_useq XCov_X)
open FormalRV.Audit.Shared.UnaryQROM
open FormalRV.Audit.Shared.MeasAdder (adderCom Layout OffRegs addOut addendOf targetOf adder_mix
  adder_xcov addOut_off mem_recWires regLab_b)
open FormalRV.QParamSpec.QParamSpec.Bridge (recWires)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (phAct phAct_at phAct_off)

section LookupAdd

variable {dim : Nat} (v : Nat → Nat) (W tB yB cB L r0 : Nat) (aw : Nat → Nat) (anc msb D : Nat)
  (recL : Nat → Nat → Nat → Nat) (cbL cbm aU LU uB : Nat) (awU : Nat → Nat) (ancU msbU DU : Nat)
  (recU : Nat → Nat → Nat) (cbd : Nat)

/-- ★ the lookup addition: the split word lookup into `[tB, tB + W)`, the measured adder of that
register into `[yB, yB + L)` (carries at `cB`, records from `r0`), the measured unlookup -/
noncomputable def laCom : BaseCom dim :=
  Com.useq (splitCom aw anc (wordLeaf (dim := dim) v W tB) recL D msb cbL)
    (Com.useq (adderCom dim tB yB cB W L r0)
      (unlookupCom (tB + ·) W cbm aU LU uB awU ancU msbU DU recU cbd v))

/-- its records: the lookup's, the adder's, the unlookup's -/
abbrev laRecs : List Nat :=
  splitRecs recL D cbL ++ (recWires r0 (L - 1) ++ unlRecs W cbm LU DU recU cbd)

/-- the labels it acts on: every scratch wire and record clear -/
def LAClean (F : Nat → Bool) : Prop :=
  (∀ j, j < D → F (anc + j) = false) ∧ (∀ w ∈ splitRecs recL D cbL, F w = false) ∧
    (∀ i, i < W → F (tB + i) = false) ∧ (∀ j, j < L - 1 → F (cB + j) = false) ∧
    (∀ k, k < L - 1 → F (r0 + k) = false) ∧ UClean LU uB ancU DU recU cbd F ∧
    ∀ i, i < W → F (cbm + i) = false

/-- ★ its output: the entry at the address, modulo `2^W`, added into the target modulo `2^L` -/
def laOut (F : Nat → Bool) : Nat → Bool := fun w ↦
  if yB ≤ w ∧ w < yB + L then
    (v (splitAddr aw D msb F) % 2 ^ W + targetOf yB L F).testBit (w - yB)
  else F w

/-- a wire off the looked-up register and the target -/
def TYOff (w : Nat) : Prop := (w < tB ∨ tB + W ≤ w) ∧ (w < yB ∨ yB + L ≤ w)

/-- a wire the unlookup does not see -/
def UnlOff (w : Nat) : Prop :=
  w < dim ∧ AddrOff aU LU uB awU msbU DU w ∧ CleanOff LU uB ancU DU recU cbd w ∧
    (w < cbd ∨ cbd + 2 ^ LU ≤ w) ∧ ∀ i, i < W → w ≠ tB + i ∧ w ≠ cbm + i

/-- The three gadgets' wires. -/
structure LAGeom : Prop where
  hd : tB + W ≤ dim
  q1 : QGeom (dim := dim) aw anc recL (wordTgt W tB) D msb (2 ^ D) cbL
  q2 : QGeom (dim := dim) aw anc recL (wordTgt W tB) D msb 0 (cbL + 2 ^ D - 1)
  disj : ∀ w ∈ recsOf recL D (2 ^ D) cbL, w ∉ recsOf recL D 0 (cbL + 2 ^ D - 1)
  lay : Layout dim tB yB cB r0 W L
  ug : UnlGeom (dim := dim) W cbm aU LU uB awU ancU msbU DU recU cbd
  up : UnlPos (dim := dim) (tB + ·) W cbm aU LU uB awU ancU msbU DU recU cbd
  lrec_add : ∀ w ∈ splitRecs recL D cbL, OffRegs tB yB cB W L w ∧ ∀ k, k < L - 1 → w ≠ r0 + k
  lrec_unl : ∀ w ∈ splitRecs recL D cbL, UnlOff (dim := dim) W tB cbm aU LU uB awU ancU msbU DU recU cbd w
  arec_unl : ∀ k, k < L - 1 → UnlOff (dim := dim) W tB cbm aU LU uB awU ancU msbU DU recU cbd (r0 + k)
  u_ty : ∀ q, q < 2 ^ LU → TYOff W tB yB L (uB + q)
  anc_ty : ∀ j, j < DU → TYOff W tB yB L (ancU + j)
  sweep_ty : ∀ w ∈ sweepRecs DU recU, TYOff W tB yB L w
  deinit_ty : ∀ w ∈ deinitRecs LU cbd LU, TYOff W tB yB L w
  rec_ty : ∀ i, i < W → TYOff W tB yB L (cbm + i)
  aU_ty : ∀ i, i < LU → TYOff W tB yB L (aU + i)
  awU_ty : ∀ i, i < DU → TYOff W tB yB L (awU i)
  msbU_ty : TYOff W tB yB L msbU

variable {v W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU ancU msbU DU recU cbd}

theorem uClean_ty (G : LAGeom (dim := dim) W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU
      ancU msbU DU recU cbd) {F F' : Nat → Bool} (hF : UClean LU uB ancU DU recU cbd F)
    (hag : ∀ w, TYOff W tB yB L w → F' w = F w) : UClean LU uB ancU DU recU cbd F' :=
  ⟨fun q hq ↦ by rw [hag _ (G.u_ty q hq)]; exact hF.1 q hq,
    fun j hj ↦ by rw [hag _ (G.anc_ty j hj)]; exact hF.2.1 j hj,
    fun w hw ↦ by rw [hag _ (G.sweep_ty w hw)]; exact hF.2.2.1 w hw,
    fun w hw ↦ by rw [hag _ (G.deinit_ty w hw)]; exact hF.2.2.2 w hw⟩

theorem unlBit_ty (G : LAGeom (dim := dim) W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU
      ancU msbU DU recU cbd) {F F' : Nat → Bool} (hag : ∀ w, TYOff W tB yB L w → F' w = F w)
    (i : Nat) : unlBit aU LU uB awU msbU DU v i F' = unlBit aU LU uB awU msbU DU v i F :=
  unlBit_congr (fun j hj ↦ hag _ (G.aU_ty j hj)) (fun j hj ↦ hag _ (G.awU_ty j hj))
    (hag _ G.msbU_ty) G.ug.aw_u G.ug.msb_u i

/-- ★ the three gadgets' actions composed, on clean labels -/
theorem la_out (G : LAGeom (dim := dim) W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU
      ancU msbU DU recU cbd) {F : Nat → Bool}
    (hF : LAClean W tB cB L r0 anc D recL cbL cbm LU uB ancU DU recU cbd F) :
    phAct (tB + ·) W (addOut tB yB cB W L (wordWr v W tB (splitAddr aw D msb F) F)) =
      laOut v W yB L aw msb D F := by
  have hs := G.lay.sep
  have := hs.ab; have := hs.ac; have := hs.bc
  obtain ⟨-, -, hT, hC, -, -, -⟩ := hF
  have hc1 : ∀ j, j < L - 1 → wordWr v W tB (splitAddr aw D msb F) F (cB + j) = false :=
    fun j hj ↦ by rw [wordWr_off _ (by unfold wordTgt; omega)]; exact hC j hj
  funext w
  by_cases hTw : tB ≤ w ∧ w < tB + W
  · have h := phAct_at (tB + ·) W
      (addOut tB yB cB W L (wordWr v W tB (splitAddr aw D msb F) F)) (w - tB) (by omega)
    simp only [show tB + (w - tB) = w by omega] at h
    rw [h]
    unfold laOut
    rw [if_neg (by omega)]
    have := hT (w - tB) (by omega)
    rw [show tB + (w - tB) = w by omega] at this
    exact this.symm
  · rw [phAct_off _ W _ w (fun m hm e ↦ hTw ⟨by omega, by omega⟩)]
    unfold laOut
    by_cases hY : yB ≤ w ∧ w < yB + L
    · rw [if_pos hY]
      have e : w = yB + (w - yB) := by omega
      conv_lhs => rw [e]
      unfold addOut
      rw [regLab_b hs (by omega)]
      congr 2
      · show FormalRV.QParamSpec.BasisRail.bitWord
            (fun i ↦ wordWr v W tB (splitAddr aw D msb F) F (tB + i)) W = _
        rw [bitWord_congr _ (fun i ↦ (v (splitAddr aw D msb F)).testBit i) W
          (fun i hi ↦ by rw [wordWr_in _ hi, hT i hi, Bool.false_xor])]
        exact (bitWord_eq_iff _ W _ (Nat.mod_lt _ (Nat.two_pow_pos W))).mpr
          (fun j hj ↦ by rw [Nat.testBit_mod_two_pow]; simp [hj])
      · exact bitWord_congr _ _ L (fun j hj ↦ wordWr_off _ (by unfold wordTgt; omega))
    · rw [if_neg hY, addOut_off hs hc1 (by omega), wordWr_off _ (by unfold wordTgt; omega)]

/-- ★ the lookup addition does not see an `X` on a wire none of its three gadgets touches -/
theorem la_xcov (G : LAGeom (dim := dim) W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU
      ancU msbU DU recU cbd) {w : Nat} (hw : w < dim)
    (hwl : ¬ wordTgt W tB w ∧ w ≠ msb ∧ w ∉ splitRecs recL D cbL ∧
      ∀ i, i < D → w ≠ aw i ∧ w ≠ anc + i)
    (hwa : OffRegs tB yB cB W L w ∧ ∀ k, k < L - 1 → w ≠ r0 + k)
    (hwu : UnlOff (dim := dim) W tB cbm aU LU uB awU ancU msbU DU recU cbd w) :
    XCov dim w (laCom (dim := dim) v W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU ancU
      msbU DU recU cbd) := by
  obtain ⟨hwt, hwm, hwr, hwi⟩ := hwl
  have hleafX : ∀ c b u, c < dim → ¬ wordTgt W tB c → u < dim → ¬ wordTgt W tB u → u ≠ c →
      XCov dim u (wordLeaf (dim := dim) v W tB c b) :=
    fun c b u hc hct hu hut huc ↦ wordLeaf_xcov hc hct G.hd hu hut huc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwu
  exact XCov_useq dim w _ _
    (XCov_useq dim w _ _
      (qrom_xcov aw anc _ recL _ hleafX D msb (2 ^ D) cbL w G.q1 hw hwt hwm
        (fun h ↦ hwr (List.mem_append_left _ h)) hwi)
      (XCov_useq dim w _ _ (XCov_X dim w msb hwm) (XCov_useq dim w _ _
        (qrom_xcov aw anc _ recL _ hleafX D msb 0 (cbL + 2 ^ D - 1) w G.q2 hw hwt hwm
          (fun h ↦ hwr (List.mem_append_right _ h)) hwi) (XCov_X dim w msb hwm))))
    (XCov_useq dim w _ _ (adder_xcov G.lay hw hwa.1 hwa.2) (unlookup_xcov G.ug h1 h2 h3 h4 h5))

/-- ★★ **The lookup addition** as a measuring relabelling: on a clean label it adds the entry at
the address into the target, and its records are a uniform mixture. -/
theorem la_mix (G : LAGeom (dim := dim) W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU
      ancU msbU DU recU cbd)
    (hent : ∀ F i, i < W →
      unlBit aU LU uB awU msbU DU v i F = (v (splitAddr aw D msb F)).testBit i) :
    MixAct (laCom (dim := dim) v W tB yB cB L r0 aw anc msb D recL cbL cbm aU LU uB awU ancU msbU DU
        recU cbd)
      (LAClean W tB cB L r0 anc D recL cbL cbm LU uB ancU DU recU cbd)
      (laRecs W L r0 D recL cbL cbm LU DU recU cbd) (laOut v W yB L aw msb D) := by
  have hs := G.lay.sep
  have := hs.ab; have := hs.ac; have := hs.bc; have := G.lay.ar
  -- the unlookup's precondition
  let PU : (Nat → Bool) → Prop := fun F ↦ UClean LU uB ancU DU recU cbd F ∧
    (∀ i, i < W → F (tB + i) = unlBit aU LU uB awU msbU DU v i F) ∧
      ∀ i, i < W → F (cbm + i) = false
  have hU : MixAct (unlookupCom (dim := dim) (tB + ·) W cbm aU LU uB awU ancU msbU DU recU cbd v)
      PU (unlRecs W cbm LU DU recU cbd) (phAct (tB + ·) W) :=
    unlookup_mix G.ug G.up
  -- the adder, then the unlookup
  have hA : MixAct (adderCom dim tB yB cB W L r0)
      (fun F ↦ ((∀ j, j < L - 1 → F (cB + j) = false) ∧ ∀ k, k < L - 1 → F (r0 + k) = false) ∧
        PU F) (recWires r0 (L - 1)) (addOut tB yB cB W L) :=
    (adder_mix G.lay).mono (fun F h ↦ h.1)
  have hAU := hA.seq hU
    (fun w hw ↦ by
      obtain ⟨k, hk, rfl⟩ := mem_recWires hw
      obtain ⟨h1, h2, h3, h4, h5⟩ := G.arec_unl k hk
      exact unlookup_xcov G.ug h1 h2 h3 h4 h5)
    (fun F ⟨⟨hc, _⟩, hu, hp, hr⟩ ↦ by
      have hag : ∀ w, TYOff W tB yB L w → addOut tB yB cB W L F w = F w :=
        fun w hw ↦ addOut_off hs hc hw.2
      refine ⟨uClean_ty G hu hag, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [unlBit_ty G hag, addOut_off hs hc (by omega)]
        exact hp i hi
      · rw [hag _ (G.rec_ty i hi)]; exact hr i hi)
  -- the lookup, then the rest
  have hL : MixAct (splitCom aw anc (wordLeaf (dim := dim) v W tB) recL D msb cbL)
      (LAClean W tB cB L r0 anc D recL cbL cbm LU uB ancU DU recU cbd) (splitRecs recL D cbL)
      (fun F ↦ wordWr v W tB (splitAddr aw D msb F) F) :=
    (wordSplit_mix (v := v) aw anc recL G.hd G.q1 G.q2 G.disj).mono (fun F h ↦ ⟨h.1, h.2.1⟩)
  have hall := hL.seq hAU
    (fun w hw ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := G.lrec_unl w hw
      exact XCov_useq dim w _ _ (adder_xcov G.lay h1 (G.lrec_add w hw).1 (G.lrec_add w hw).2)
        (unlookup_xcov G.ug h1 h2 h3 h4 h5))
    (fun F ⟨_, _, hT, hC, hR, hu, hr⟩ ↦ by
      have hag : ∀ w, TYOff W tB yB L w → wordWr v W tB (splitAddr aw D msb F) F w = F w :=
        fun w hw ↦ wordWr_off _ (by unfold wordTgt; have := hw.1; omega)
      refine ⟨⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, uClean_ty G hu hag, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [wordWr_off _ (by unfold wordTgt; omega)]; exact hC j hj
      · rw [wordWr_off _ (by unfold wordTgt; omega)]; exact hR k hk
      · rw [unlBit_ty G hag, wordWr_in _ hi, hT i hi, Bool.false_xor, hent F i hi]
      · rw [hag _ (G.rec_ty i hi)]; exact hr i hi)
  exact hall.congr_act (fun F hF ↦ la_out G hF)

end LookupAdd

#verify_clean la_out
#verify_clean la_xcov
#verify_clean la_mix

end FormalRV.Audit.Shared.LookupAdd
