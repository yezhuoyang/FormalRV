import FormalRV.Audit.Jacinto2026.Semantic.Composition.MulValue
import FormalRV.Audit.Semantic.Shared.Composition.MixMargAction
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Contracts

/-!
# The multiplication's contract

The two passes of window `m` compose (`jc_mul_mix`): pass 1's windows do not see pass 0's records,
which lie below them (`jcPass_recs`, `jcPass_xcov`).  On a word whose scratch and record band are
cleared, they leave the registers GE2021's `rmPN`/`rmWN` at one runway piece (`jc_mul_word`), so
the multiplication meets its named contract `JcContracts.mult` (`jc_mult_contract`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Audit.Shared
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Audit.Shared.UnaryQROM
open FormalRV.QParamSpec.Hoare (MixAct loopAct loopAct_inv XCov_comAsc)
open FormalRV.QParamSpec.Basis (XCov XCov_useq)
open FormalRV.QParam.ExE (comAsc)

variable {dim eB E src yB cB tB W jL wM nF cbP S rb nR : Nat}

/-- the last window fits the stride -/
theorem JcPassLay.last_width (Pl : JcPassLay dim eB E src yB cB tB W jL wM nF cbP S rb nR) :
    jcWinWidth W E jL (jL - nF * wM - 1) ≤ S := by
  have := Pl.hl1; have := Pl.hl2; have := Pl.hwM; have hs := Pl.stride
  have hD : jL - nF * wM - 1 ≤ wM - 1 := by
    have : (nF + 1) * wM = nF * wM + wM := by ring
    omega
  have p1 : 2 ^ (E + (jL - nF * wM - 1) + 1) ≤ 2 ^ (E + (wM - 1) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ (jL - nF * wM - 1 + 1) ≤ 2 ^ (wM - 1 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 : 2 ≤ 2 ^ (jL - nF * wM - 1 + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p4 : 2 ≤ 2 ^ (E + (jL - nF * wM - 1) + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [jcWinWidth] at hs ⊢
  omega

/-- a pass's records lie in `[cbP, cbP + (nF + 1)·S)` -/
theorem jcPass_recs (Pl : JcPassLay dim eB E src yB cB tB W jL wM nF cbP S rb nR) {w : Nat}
    (hw : w ∈ jcPassRecs W E jL wM nF cbP S) : cbP ≤ w ∧ w < cbP + (nF + 1) * S := by
  have e : (nF + 1) * S = nF * S + S := by ring
  rcases List.mem_append.mp hw with h | h
  · have := jcPass_recs_below Pl le_rfl h
    omega
  · have := jcWin_recs Pl.last h
    have := Pl.last_width
    omega

variable (aenv : FormalRV.QParam.GateLang.ArrEnv)
variable {aB bB nW tS : Nat}

/-- a pass does not see an `X` on a wire between the scratch and its records -/
theorem jcPass_xcov (m p : Nat)
    (Pl : JcPassLay dim eB E (jcSrc aB bB m p) (jcTgt aB bB m p) cB tB W jL wM nF cbP S rb nR)
    {w : Nat} (h1 : tB + W ≤ w) (h2 : w < cbP) :
    XCov dim w (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL)
      (wM := wM) (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m p cbP) :=
  XCov_useq dim w _ _
    (XCov_comAsc _ nF (fun k hk ↦ jcWin_xcov aenv _ (Pl.win hk) h1 (by omega)))
    (jcWin_xcov aenv _ Pl.last h1 (by omega))

/-- **The two passes of a multiplication** as one measuring relabelling -/
theorem jc_mul_mix (m : Nat) (hnW : nW = nF + 1)
    (Pl0 : JcPassLay dim eB E (jcSrc aB bB m 0) (jcTgt aB bB m 0) cB tB W jL wM nF cbP S rb nR)
    (Pl1 : JcPassLay dim eB E (jcSrc aB bB m 1) (jcTgt aB bB m 1) cB tB W jL wM nF
    (cbP + nW * S) S rb nR) :
    MixAct (Com.useq
        (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL) (wM := wM)
          (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m 0 cbP)
        (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL) (wM := wM)
          (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m 1 (cbP + nW * S)))
      (ScrClean cB tB W rb nR)
      (jcPassRecs W E jL wM nF cbP S ++ jcPassRecs W E jL wM nF (cbP + nW * S) S)
      (fun F ↦ jcPassOut aenv W eB E jL wM nF (jcSrc aB bB m 1) (jcTgt aB bB m 1)
        ((2 * m + 1) * nW) tS
        (jcPassOut aenv W eB E jL wM nF (jcSrc aB bB m 0) (jcTgt aB bB m 0) ((2 * m + 0) * nW)
        tS F)) :=
  (jc_pass_mix aenv m 0 Pl0).seq (jc_pass_mix aenv m 1 Pl1)
    (fun w hw ↦ by
      have h := jcPass_recs Pl0 hw
      have := Pl0.tr; have := Pl0.rc
      exact jcPass_xcov aenv m 1 Pl1 (by omega) (by rw [hnW]; omega))
    (fun F hF ↦ laOut_scr Pl0.last _ _ _ _ (loopAct_inv _ (ScrClean cB tB W rb nR)
      (fun j G hG ↦ laOut_scr Pl0.last _ _ _ _ hG) nF F hF))

/-! ## The value on words -/

open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.QParamSpec.Hoare (bitWord_eq_iff bitWord_congr)
open FormalRV.Audit.Shared.WordContract (getRegN testBit_getRegN setRegN testBit_setRegN)
open FormalRV.Audit.SharedGadgets.WordContract (getRegN_lt)
open FormalRV.Audit.Shared.MeasAdder (targetOf)

/-- a label's register word is the word's register -/
theorem bitWord_reg (z b n : Nat) : bitWord (fun i ↦ z.testBit (b + i)) n = getRegN z b n :=
  (bitWord_eq_iff _ n _ (getRegN_lt z b n)).mpr (fun j hj ↦ by rw [testBit_getRegN]; simp [hj])

/-- the window sum a pass adds is GE2021's accumulator at one piece -/
theorem jc_sum_mrAcc (T : Nat → Nat) (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r)
    (m p x y e : Nat) (hnW : nW = nF + 1) (hx : x < 2 ^ jL) (hy : y < 2 ^ jL) :
    (y + ∑ k ∈ Finset.range (nF + 1), jcEntry aenv (((2 * m + p) * nW + k) * tS)
        (e + 2 ^ E * getRegN x (k * wM) wM) % 2 ^ W) % 2 ^ jL =
      FormalRV.Audit.Shared.Runway.mrAccN T 1 W jL m p nW tS E wM y x e nW := by
  simp only [Runway.mrAccN, Runway.mrEnt, SharedGadgets.Runway.vwWordN_one, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, Finset.range_one, Finset.sum_singleton, Nat.zero_mul, Nat.shiftRight_zero,
    pow_zero, Nat.mul_one, hnW]
  congr 2
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  simp only [jcEntry, hTT, getRegN, Nat.add_assoc]

/-- **The two passes on a word**: pass 0 reads `r0` and adds into `r1`, pass 1 reads the new
`r1` and adds into `r0`; the registers end holding GE2021's accumulators, the rest the input -/
theorem jc_two_pass_word (T : Nat → Nat) (hTT : ∀ r, Symbolic.tableOf aenv "T" r = T r)
    (m : Nat) (hnW : nW = nF + 1) (r0 r1 : Nat)
    (Pl0 : JcPassLay dim eB E r0 r1 cB tB W jL wM nF cbP S rb nR)
    (Pl1 : JcPassLay dim eB E r1 r0 cB tB W jL wM nF (cbP + nW * S) S rb nR)
    (htB : tB = cB + (jL - 1)) (z q : Nat) :
    jcPassOut aenv W eB E jL wM nF r1 r0 ((2 * m + 1) * nW) tS
        (jcPassOut aenv W eB E jL wM nF r0 r1 ((2 * m + 0) * nW) tS
          (WordContract.setRegN (WordContract.setRegN z cB (jL - 1 + W) 0) rb nR 0).testBit) q =
      if r0 ≤ q ∧ q < r0 + jL then
        (FormalRV.Audit.Shared.Runway.mrAccN T 1 W jL m 1 nW tS E wM (getRegN z r0 jL)
          (Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
            (getRegN z eB E) nW) (getRegN z eB E) nW).testBit (q - r0)
      else if r1 ≤ q ∧ q < r1 + jL then
        (Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
          (getRegN z eB E) nW).testBit (q - r1)
      else (WordContract.setRegN (WordContract.setRegN z cB (jL - 1 + W) 0) rb nR 0).testBit
      q := by
  obtain ⟨F, hF⟩ : ∃ F : Nat → Bool,
      F = (WordContract.setRegN (WordContract.setRegN z cB (jL - 1 + W) 0) rb nR 0).testBit :=
    ⟨_, rfl⟩
  rw [← hF]
  have := Pl0.es; have := Pl0.ey; have := Pl0.sy; have := Pl0.sc; have := Pl0.yc; have := Pl0.tr
  have := Pl0.rc
  have hoff : ∀ b n, b + n ≤ cB → bitWord (fun i ↦ F (b + i)) n = getRegN z b n := by
    intro b n h
    rw [← bitWord_reg]
    refine FormalRV.QParamSpec.Hoare.bitWord_congr _ _ n (fun j hj ↦ ?_)
    rw [hF, testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega)]
  have hY0 := jc_sum_mrAcc aenv (nF := nF) (W := W) (jL := jL) (E := E) (wM := wM)
    (tS := tS) T hTT m 0
    (getRegN z r0 jL) (getRegN z r1 jL) (getRegN z eB E) hnW (getRegN_lt _ _ _) (getRegN_lt _ _ _)
  rw [jc_pass_value Pl0 aenv _ tS F, jc_pass_value Pl1 aenv _ tS _]
  simp only [targetOf]
  rw [hoff r1 jL (by omega), hoff eB E (by omega), hoff r0 jL (by omega), bitWord_oneLab,
    bitWord_congr (fun i ↦ oneLab r1 jL F _ (eB + i)) (fun i ↦ F (eB + i)) E
      (fun j hj ↦ oneLab_off (by omega)),
    bitWord_congr (fun i ↦ oneLab r1 jL F _ (r0 + i)) (fun i ↦ F (r0 + i)) jL
      (fun j hj ↦ oneLab_off (by omega)), hoff eB E (by omega), hoff r0 jL (by omega),
    QParamSpec.Hoare.bitWord_testBit_mod, hY0]
  have hA0 : Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
      (getRegN z eB E) nW < 2 ^ jL := by
    have h := Runway.mrAcc_lt T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
      (getRegN z eB E) nW
    simpa using h
  have hA1 : FormalRV.Audit.Shared.Runway.mrAccN T 1 W jL m 1 nW tS E wM (getRegN z r0 jL)
      (Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
        (getRegN z eB E) nW) (getRegN z eB E) nW < 2 ^ jL := by
    have h := FormalRV.Audit.Shared.Runway.mrAcc_lt T 1 W jL m 1 nW tS E wM (getRegN z r0 jL)
      (Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
        (getRegN z eB E) nW) (getRegN z eB E) nW
    simpa using h
  have hY1 := jc_sum_mrAcc aenv (nF := nF) (W := W) (jL := jL) (E := E) (wM := wM)
    (tS := tS) T hTT m 1
    (FormalRV.Audit.Shared.Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
    (getRegN z eB E) nW) (getRegN z r0 jL) (getRegN z eB E) hnW hA0 (getRegN_lt _ _ _)
  rw [oneLab_testBit_mod (x' := Runway.mrAccN T 1 W jL m 1 nW tS E wM (getRegN z r0 jL)
      (Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL) (getRegN z r0 jL)
        (getRegN z eB E) nW) (getRegN z eB E) nW) (by rw [hY1, Nat.mod_eq_of_lt hA1]),
    oneLab_testBit_mod (uB := r1) (x' := Runway.mrAccN T 1 W jL m 0 nW tS E wM (getRegN z r1 jL)
      (getRegN z r0 jL) (getRegN z eB E) nW) (by rw [hY0, Nat.mod_eq_of_lt hA0])]
  simp only [oneLab]

/-- **The multiplication on a word**: the registers end holding GE2021's `rmPN`/`rmWN` at one
piece, the scratch and the band cleared, the rest kept (`Words.jcMulOut`) -/
theorem jc_mul_word (T : Nat → Nat) (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r)
    (m : Nat) (hnW : nW = nF + 1)
    (Pl0 : JcPassLay dim eB E (jcSrc aB bB m 0) (jcTgt aB bB m 0) cB tB W jL wM nF cbP S rb nR)
    (Pl1 : JcPassLay dim eB E (jcSrc aB bB m 1) (jcTgt aB bB m 1) cB tB W jL wM nF
    (cbP + nW * S) S rb nR)
    (hab : aB + jL ≤ bB) (htB : tB = cB + (jL - 1)) (z q : Nat) :
    jcPassOut aenv W eB E jL wM nF (jcSrc aB bB m 1) (jcTgt aB bB m 1) ((2 * m + 1) * nW) tS
        (jcPassOut aenv W eB E jL wM nF (jcSrc aB bB m 0) (jcTgt aB bB m 0) ((2 * m + 0) * nW) tS
          (jcMulPre cB (jL - 1 + W) rb nR z).testBit) q =
      (jcMulOut T W jL aB bB eB E wM nW tS m cB (jL - 1 + W) rb nR z).testBit q := by
  have := Pl0.tr; have := Pl0.rc; have := Pl0.sc; have := Pl0.yc; have := Pl0.ct
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have e0 : jcSrc aB bB m 0 = aB := by unfold jcSrc; simp [hm]
    have e1 : jcTgt aB bB m 0 = bB := by unfold jcTgt; simp [Nat.add_mod, hm]; omega
    have e2 : jcSrc aB bB m 1 = bB := by unfold jcSrc; simp [Nat.add_mod, hm]; omega
    have e3 : jcTgt aB bB m 1 = aB := by unfold jcTgt; simp [Nat.add_mod, hm]
    rw [e0, e1] at Pl0
    rw [e2, e3] at Pl1
    rw [e0, e1, e2, e3]
    unfold jcMulPre
    rw [jc_two_pass_word aenv T hTT m hnW aB bB Pl0 Pl1 htB z q]
    unfold jcMulOut FormalRV.Audit.Shared.Runway.rmPN FormalRV.Audit.Shared.Runway.rmWN
    simp only [testBit_setRegN, Nat.zero_testBit, ite_eq_left hm]
    split_ifs <;> first | rfl | omega
  · have e0 : jcSrc aB bB m 0 = bB := by unfold jcSrc; simp [hm]; omega
    have e1 : jcTgt aB bB m 0 = aB := by unfold jcTgt; simp [Nat.add_mod, hm]
    have e2 : jcSrc aB bB m 1 = aB := by unfold jcSrc; simp [Nat.add_mod, hm]
    have e3 : jcTgt aB bB m 1 = bB := by unfold jcTgt; simp [Nat.add_mod, hm]; omega
    rw [e0, e1] at Pl0
    rw [e2, e3] at Pl1
    rw [e0, e1, e2, e3]
    unfold jcMulPre
    rw [jc_two_pass_word aenv T hTT m hnW bB aB Pl0 Pl1 htB z q]
    have hm' : ¬ m % 2 = 0 := by omega
    unfold jcMulOut FormalRV.Audit.Shared.Runway.rmPN FormalRV.Audit.Shared.Runway.rmWN
    simp only [testBit_setRegN, Nat.zero_testBit, ite_eq_right hm']
    split_ifs <;> first | rfl | omega

/-- **The multiplication's marginal action**: its two passes, their records forgotten, are
`Words.jcMulOut` on every word whose scratch and band are cleared -/
theorem jc_mul_marg (T : Nat → Nat) (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r)
    (m : Nat) (hnW : nW = nF + 1)
    (Pl0 : JcPassLay dim eB E (jcSrc aB bB m 0) (jcTgt aB bB m 0) cB tB W jL wM nF cbP S rb nR)
    (Pl1 : JcPassLay dim eB E (jcSrc aB bB m 1) (jcTgt aB bB m 1) cB tB W jL wM nF
    (cbP + nW * S) S rb nR)
    (hab : aB + jL ≤ bB) (htB : tB = cB + (jL - 1)) :
    FormalRV.Audit.Shared.WordContract.MargAction (Com.useq
        (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL) (wM := wM)
          (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m 0 cbP)
        (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL) (wM := wM)
          (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m 1 (cbP + nW * S)))
      (jcMulPre cB (jL - 1 + W) rb nR) (recBand dim rb nR)
      (jcMulOut T W jL aB bB eB E wM nW tS m cB (jL - 1 + W) rb nR) := by
  have := Pl0.tr; have := Pl0.rc; have := Pl0.sc; have := Pl0.yc; have := Pl0.ct; have := Pl0.fit
  have := Pl0.band; have := Pl1.band; have := Pl1.rc
  have hsc : cB + (jL - 1 + W) ≤ dim := by omega
  refine (jc_mul_mix aenv m hnW Pl0 Pl1).margAction _ _ _ (fun w hw ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) (fun z _ ↦ ⟨fun q h1 h2 ↦ ?_, fun q h1 h2 ↦ ?_⟩)
    (fun z _ q _ ↦ jc_mul_word aenv T hTT m hnW Pl0 Pl1 hab htB z q)
  · rw [recBand, FormalRV.Audit.Shared.WordContract.mem_gapRest (by omega)]
    rcases List.mem_append.mp hw with h | h
    · have := jcPass_recs Pl0 h; omega
    · have := jcPass_recs Pl1 h; omega
  · exact WordContract.setRegN_lt (FormalRV.Audit.Shared.WordContract.setRegN_lt hz hsc) (by omega)
  · unfold jcMulOut
    have := Pl0.sy
    have h1 : jcSrc aB bB m 0 + jL ≤ cB := Pl0.sc
    have h2 : jcTgt aB bB m 0 + jL ≤ cB := Pl0.yc
    have ha : aB + jL ≤ dim := by
      have : aB ≤ jcSrc aB bB m 0 := by unfold jcSrc; omega
      omega
    have hb : bB + jL ≤ dim := by
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · have : jcTgt aB bB m 0 = bB := by unfold jcTgt; simp [Nat.add_mod, hm]; omega
        omega
      · have : jcSrc aB bB m 0 = bB := by unfold jcSrc; simp [hm]; omega
        omega
    exact WordContract.setRegN_lt (WordContract.setRegN_lt (WordContract.setRegN_lt
      (FormalRV.Audit.Shared.WordContract.setRegN_lt hz hsc) ha) hb) (by omega)
  · unfold jcMulPre
    simp only [testBit_setRegN, Nat.zero_testBit]
    split_ifs <;> first | rfl | omega
  · unfold jcMulPre
    rw [testBit_setRegN, ite_eq_left ⟨h1, h2⟩, Nat.zero_testBit]

/-! ## At the point -/

/-- a pass reads one of the two registers and adds into the other -/
theorem jc_src_tgt {aB bB : Nat} (hab : aB ≤ bB) (m p : Nat) :
    (jcSrc aB bB m p = aB ∧ jcTgt aB bB m p = bB) ∨
    (jcSrc aB bB m p = bB ∧ jcTgt aB bB m p = aB) := by
  unfold jcSrc jcTgt
  rcases Nat.mod_two_eq_zero_or_one (m + p) with h | h
  · have h' : (m + p + 1) % 2 = 1 := by omega
    left; rw [h, h']; omega
  · have h' : (m + p + 1) % 2 = 0 := by omega
    right; rw [h, h']; omega

/-- the passes' layout at the point, from the decoded `requires` -/
theorem jc_pass_lay {v : String → Nat} {T : Nat → Nat} (R : JcReq v T) (k p cbP : Nat)
    (hk : k < v "numMults")
    (hc1 : jcC0 v + k * v "windowRecords" ≤ cbP)
    (hc2 : cbP + v "numWinMul" * v "stepRec" ≤ jcC0 v + k * v "windowRecords" + v "windowRecords") :
    JcPassLay (v "dim") (v "expWire") (v "wExp") (jcSrc (v "aBase") (v "bBase") k p)
      (jcTgt (v "aBase") (v "bBase") k p) (v "cBase") (v "tBase") (v "bits") (v "jL") (v "wMul")
      (v "numFullMul") cbP (v "stepRec") (jcC0 v + k * v "windowRecords") (v "windowRecords") := by
  have hb := R.bits; have hwE := R.wExp; have hwM := R.wMul; have hjL := R.jL; have hcm := R.cm0
  have hcb := R.cmb; have hxa := R.xa; have hab := R.ab; have hbc := R.bc; have htc := R.tc
  have hfit := R.fit; have hwr := R.wr; have hrb := R.rb; have hrs := R.recS; have hnA := R.nA
  have hL := R.ehL; have hnF := R.nFM; have hnW := R.nWc; have hst := R.stepRec
  have hmw : (k + 1) * v "windowRecords" ≤ v "numMults" * v "windowRecords" :=
    Nat.mul_le_mul_right _ hk
  have e1 : (k + 1) * v "windowRecords" = k * v "windowRecords" + v "windowRecords" := by ring
  have e2 : (v "numFullMul" + 1) * v "stepRec" = v "numWinMul" * v "stepRec" := by rw [hnF]
  rw [hwM] at hnW
  have hst' : jcWinWidth (v "bits") (v "wExp") (v "jL") (v "wMul" - 1) = v "stepRec" := by
    simp only [jcWinWidth, hwE, hwM, hst, hb]
    norm_num
  rcases jc_src_tgt (show v "aBase" ≤ v "bBase" by omega) k p with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
    rw [hs, ht] <;>
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [hwE, hwM]; norm_num; omega, by rw [hwE, hwM]; omega, by unfold jcC0 jcRb; omega,
      hc1, hst'.le, by rw [e2]; omega, by unfold jcC0 jcRb at *; omega, by omega, by omega,
      by omega, by rw [hwM]; omega, by rw [hwM]; omega⟩

/-- **The windowed multiplication meets its named contract** (`JcContracts.mult`): at every
environment carrying the point's values, window `k`'s parsed call lowers, at fuel `f + 184`, to the
window's Hadamards and the two passes, whose records forgotten are GE2021's runway multiplication
at one piece (`Words.jcMulOut`) on every admitted word.  The table the program reads is `T`. -/
theorem jc_mult_contract {v : String → Nat} {T : Nat → Nat} (R : JcReq v T)
    (aenv : FormalRV.QParam.GateLang.ArrEnv)
    (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r) (f : Nat)
    (env venv : FormalRV.QParam.GateLang.VarEnv) (henv : EnvAt env aenv v) (k : Nat)
    (hk : k < v "numMults") :
    ∃ M : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.Jacinto2026.Semantic.jcGadgets aenv (f + 184) env
          (mulCall k (FormalRV.Audit.Shared.Semiclassical.qpeW (v "wExp") (jcNE v) k)
            (jcC0 v + k * v "windowRecords"))).toBaseCom aenv (v "dim") venv 0 =
        some (Com.useq (FormalRV.QParam.Ex1.hBandCom (v "dim") (v "expWire")
          (FormalRV.Audit.Shared.Semiclassical.qpeW (v "wExp") (jcNE v) k)) M) ∧
      FormalRV.Audit.Shared.WordContract.MargAction M
        (jcMulPre (v "cBase") (jcNS v) (jcC0 v + k * v "windowRecords") (v "windowRecords"))
        (recBand (v "dim") (jcC0 v + k * v "windowRecords") (v "windowRecords"))
        (jcMulOut T (v "bits") (v "jL") (v "aBase") (v "bBase") (v "expWire") (v "wExp") (v "wMul")
          (v "numWinMul") (v "tSize") k (v "cBase") (jcNS v) (jcC0 v + k * v "windowRecords")
          (v "windowRecords")) := by
  have He : JcEnv env aenv (v "bits") (v "tBase") (v "wExp") (v "expWire") (v "cBase") (v "jL")
      (v "wMul") (v "aBase") (v "bBase") (v "numFullMul") (v "numWinMul") (v "tSize")
      (v "stepRec") :=
    ⟨henv _ (by decide) (by decide), henv _ (by decide) (by decide), henv _ (by decide) (by decide),
      henv _ (by decide) (by decide), henv _ (by decide) (by decide),
      henv _ (by decide) (by decide),
      henv _ (by decide) (by decide), henv _ (by decide) (by decide),
        henv _ (by decide) (by decide),
      henv _ (by decide) (by decide), henv _ (by decide) (by decide),
        henv _ (by decide) (by decide),
      henv _ (by decide) (by decide)⟩
  have hb := R.bits; have hwE := R.wExp; have hwM := R.wMul; have hjL := R.jL; have hcm := R.cm0
  have hcb := R.cmb; have hnF := R.nFM; have hnW := R.nWc; have hwr := R.wr; have hab := R.ab
  have htc := R.tc
  rw [hwM] at hnW
  have e2 : 2 * v "numWinMul" * v "stepRec" =
      v "numWinMul" * v "stepRec" + v "numWinMul" * v "stepRec" := by ring
  have Pl0 := jc_pass_lay R k 0 (jcC0 v + k * v "windowRecords") hk le_rfl (by omega)
  have Pl1 := jc_pass_lay R k 1 (jcC0 v + k * v "windowRecords" + v "numWinMul" * v "stepRec") hk
    (by omega) (by omega)
  have hl := mul_lower aenv (v "dim") venv He k (FormalRV.Audit.Shared.Semiclassical.qpeW (v "wExp")
    (jcNE v) k) (jcC0 v + k * v "windowRecords") f (by omega) (by rw [hwM]; omega)
    (by rw [hwM]; omega) (by omega) (by omega)
  refine ⟨_, ?_, jc_mul_marg aenv T hTT k hnF.symm Pl0 Pl1 hab (by omega)⟩
  rw [show f + 184 = f + 12 * (v "wExp" + v "wMul") + 64 by rw [hwE, hwM]]
  exact hl

#verify_clean jc_mult_contract
#verify_clean jc_mul_word
#verify_clean jc_mul_marg
#verify_clean jcPass_recs
#verify_clean jcPass_xcov
#verify_clean jc_mul_mix

end FormalRV.Audit.Jacinto2026.Driver
