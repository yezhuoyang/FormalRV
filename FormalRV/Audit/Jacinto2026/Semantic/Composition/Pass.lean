import FormalRV.Audit.Jacinto2026.Semantic.Composition.PassLower

/-!
# A multiplication pass as a measuring relabelling

The multiplication admits the labels whose scratch `[cB, tB + W)` and record band `[rb, rb + nR)`
are clear (`ScrClean`); every lookup addition admits them (`jcWin_clean`) and keeps them
(`laOut_scr`), and its records lie in its own stretch of the band (`jcWin_recs`).  On a pass layout
(`JcPassLay`: `nF` full windows of `wM` source bits at stride `S`, then the last of the remaining
`jL − nF·wM`; `JcPassLay.win`, `JcPassLay.last`) the pass is a measuring relabelling: the windows'
actions in turn, their records a uniform mixture (`jc_pass_mix`, by `MixAct.asc` and `MixAct.seq`,
each window blind to the earlier windows' records).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Audit.Shared.UnaryQROM
open FormalRV.Audit.Shared.LookupAdd (LAClean laRecs laOut)
open FormalRV.QParamSpec.Hoare (MixAct loopRecs loopAct loopAct_inv mem_loopRecs)
open FormalRV.Examples.Lookup.SegCohGeneric (XCov)
open FormalRV.QParam.ExE (comAsc)

/-- the multiplication's admitted labels: its scratch `[cB, tB + W)` and its record band clear -/
def ScrClean (cB tB W rb nR : Nat) (F : Nat → Bool) : Prop :=
  (∀ q, cB ≤ q → q < tB + W → F q = false) ∧ (∀ q, rb ≤ q → q < rb + nR → F q = false)

/-- a window's records -/
abbrev jcWinRecs (W E jL Du cb : Nat) : List Nat :=
  laRecs W jL (cb + 2 ^ (E + Du + 1) - 2) (E + Du) cbRec cb (cb + 2 ^ (E + Du + 1) - 2 + jL - 1) E Du
    (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)
    (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2)

/-- a window's width in the band -/
abbrev jcWinWidth (W E jL Du : Nat) : Nat :=
  (2 ^ (E + Du + 1) - 2) + (jL - 1) + W + (2 ^ (Du + 1) - 2) + (2 ^ E - 1)

/-- a window's action -/
abbrev jcWinOut (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (W eB E jL Du sB yB tOff : Nat) :
    (Nat → Bool) → Nat → Bool :=
  laOut (jcEntry aenv tOff) W yB jL (jcAw eB E sB) (sB + Du) (E + Du)

variable {dim eB E sB Du yB cB tB W jL cb rb nR : Nat}

/-- ★ a window's records lie in its stretch `[cb, cb + width)` -/
theorem jcWin_recs (Wn : JcWin dim eB E sB Du yB cB tB W jL cb rb nR) {w : Nat}
    (hw : w ∈ jcWinRecs W E jL Du cb) : cb ≤ w ∧ w < cb + jcWinWidth W E jL Du := by
  win_facts Wn
  simp only [jcWinWidth]
  simp only [jcWinRecs, laRecs, unlRecs, List.mem_append] at hw
  rcases hw with h | h | h | h | h
  · rw [splitRecs_cbRec, FormalRV.Examples.Lookup.SegCohSpecSide.mem_bandOf] at h; omega
  · obtain ⟨k, hk, rfl⟩ := FormalRV.Audit.Shared.MeasAdder.mem_recWires h; omega
  · simp only [GEWordContract.recs, List.mem_map, List.mem_range] at h
    obtain ⟨j, hj, rfl⟩ := h; omega
  · have := (levelRec_split (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du 0).2 w h; omega
  · have := mem_deinitRecs_band h; omega

/-- ★ a clean label is clean for each lookup addition -/
theorem jcWin_clean (Wn : JcWin dim eB E sB Du yB cB tB W jL cb rb nR) {F : Nat → Bool}
    (hF : ScrClean cB tB W rb nR F) :
    LAClean W tB cB jL (cb + 2 ^ (E + Du + 1) - 2) cB (E + Du) cbRec cb
      (cb + 2 ^ (E + Du + 1) - 2 + jL - 1) E cB (cB + 2 ^ E) Du
      (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)
      (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2) F := by
  win_facts Wn
  obtain ⟨hs, hb⟩ := hF
  refine ⟨fun j hj ↦ hs _ (by omega) (by omega), fun w hw ↦ ?_, fun i hi ↦ hs _ (by omega) (by omega),
    fun j hj ↦ hs _ (by omega) (by omega), fun k hk ↦ hb _ (by omega) (by omega),
    ⟨fun q hq ↦ hs _ (by omega) (by omega), fun j hj ↦ hs _ (by omega) (by omega),
      fun w hw ↦ ?_, fun w hw ↦ ?_⟩, fun i hi ↦ hb _ (by omega) (by omega)⟩
  · rw [splitRecs_cbRec, FormalRV.Examples.Lookup.SegCohSpecSide.mem_bandOf] at hw
    exact hb _ (by omega) (by omega)
  · have := (levelRec_split (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du 0).2 w hw
    exact hb _ (by omega) (by omega)
  · have := mem_deinitRecs_band hw
    exact hb _ (by omega) (by omega)

/-- ★ each lookup addition keeps a label clean -/
theorem laOut_scr (Wn : JcWin dim eB E sB Du yB cB tB W jL cb rb nR) (v : Nat → Nat)
    (aw : Nat → Nat) (msb D : Nat) {F : Nat → Bool} (hF : ScrClean cB tB W rb nR F) :
    ScrClean cB tB W rb nR (laOut v W yB jL aw msb D F) := by
  win_facts Wn
  refine ⟨fun q h1 h2 ↦ ?_, fun q h1 h2 ↦ ?_⟩ <;> unfold laOut <;> rw [if_neg (by omega)]
  · exact hF.1 q h1 h2
  · exact hF.2 q h1 h2

/-! ## The pass -/

/-- A pass's wires: `nF` full windows of `wM` source bits at record stride `S`, then the last. -/
structure JcPassLay (dim eB E src yB cB tB W jL wM nF cbP S rb nR : Nat) : Prop where
  es : eB + E ≤ src
  ey : eB + E ≤ yB
  sy : src + jL ≤ yB ∨ yB + jL ≤ src
  sc : src + jL ≤ cB
  yc : yB + jL ≤ cB
  ct : cB + (jL - 1) ≤ tB
  ua : cB + 2 ^ E + (wM - 1) ≤ tB
  la : cB + (E + (wM - 1)) ≤ tB
  tr : tB + W ≤ rb
  rc : rb ≤ cbP
  stride : jcWinWidth W E jL (wM - 1) ≤ S
  band : cbP + (nF + 1) * S ≤ rb + nR
  fit : rb + nR < dim
  hW : 2 ≤ W
  hWj : W < jL
  hwM : 1 ≤ wM
  hl1 : nF * wM < jL
  hl2 : jL ≤ (nF + 1) * wM

variable {src wM nF cbP S : Nat}

/-- the pass's products at window `k`, for `omega` -/
theorem pass_facts {k : Nat} (hk : k ≤ nF) : k * wM ≤ nF * wM ∧ (k + 1) * wM = k * wM + wM ∧ (k + 1) * S = k * S + S ∧
      k * S ≤ nF * S ∧ (nF + 1) * S = nF * S + S := by
  refine ⟨Nat.mul_le_mul_right _ hk, by ring, by ring, Nat.mul_le_mul_right _ hk, by ring⟩

/-- ★ the layout of full window `k` -/
theorem JcPassLay.win (Pl : JcPassLay dim eB E src yB cB tB W jL wM nF cbP S rb nR) {k : Nat}
    (hk : k < nF) :
    JcWin dim eB E (src + k * wM) (wM - 1) yB cB tB W jL (cbP + k * S) rb nR := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := pass_facts (wM := wM) (S := S) (nF := nF) (k := k + 1) hk
  obtain ⟨g1, g2, g3, g4, g5⟩ := pass_facts (wM := wM) (S := S) (nF := nF) (k := k) (by omega)
  have := Pl.es; have := Pl.ey; have := Pl.sy; have := Pl.sc; have := Pl.yc; have := Pl.ct
  have := Pl.ua; have := Pl.la; have := Pl.tr; have := Pl.rc; have hs := Pl.stride
  have := Pl.band; have := Pl.fit; have := Pl.hW; have := Pl.hWj; have := Pl.hwM
  have := Pl.hl1
  have e1 : E + (wM - 1) + 1 = E + wM := by omega
  have e2 : wM - 1 + 1 = wM := by omega
  have hst : jcWinWidth W E jL (wM - 1) =
      (2 ^ (E + (wM - 1) + 1) - 2) + (jL - 1) + W + (2 ^ (wM - 1 + 1) - 2) + (2 ^ E - 1) := rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

/-- ★ the layout of the last window, of the remaining `jL − nF·wM` bits -/
theorem JcPassLay.last (Pl : JcPassLay dim eB E src yB cB tB W jL wM nF cbP S rb nR) :
    JcWin dim eB E (src + nF * wM) (jL - nF * wM - 1) yB cB tB W jL (cbP + nF * S) rb nR := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := pass_facts (wM := wM) (S := S) (k := nF) le_rfl
  have := Pl.es; have := Pl.ey; have := Pl.sy; have := Pl.sc; have := Pl.yc; have := Pl.ct
  have := Pl.ua; have := Pl.la; have := Pl.tr; have := Pl.rc; have hs := Pl.stride
  have := Pl.band; have := Pl.fit; have := Pl.hW; have := Pl.hWj; have := Pl.hwM
  have := Pl.hl1; have := Pl.hl2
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
  have hst : jcWinWidth W E jL (wM - 1) =
      (2 ^ (E + (wM - 1) + 1) - 2) + (jL - 1) + W + (2 ^ (wM - 1 + 1) - 2) + (2 ^ E - 1) := rfl
  have := Nat.one_le_two_pow (n := E)
  have : cB + 2 ^ E + (jL - nF * wM - 1) ≤ tB := by omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

/-- the pass's records: the full windows', then the last's -/
abbrev jcPassRecs (W E jL wM nF cbP S : Nat) : List Nat :=
  loopRecs (fun k ↦ jcWinRecs W E jL (wM - 1) (cbP + k * S)) nF ++
    jcWinRecs W E jL (jL - nF * wM - 1) (cbP + nF * S)

/-- the pass's action: the full windows', then the last's -/
abbrev jcPassOut (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (W eB E jL wM nF src yB tO tS : Nat)
    (F : Nat → Bool) : Nat → Bool :=
  jcWinOut aenv W eB E jL (jL - nF * wM - 1) (src + nF * wM) yB ((tO + nF) * tS)
    (loopAct (fun k ↦ jcWinOut aenv W eB E jL (wM - 1) (src + k * wM) yB ((tO + k) * tS)) nF F)

/-- the pass's records lie in `[cbP, cbP + (nF + 1)·S)`, window `k`'s from `cbP + k·S` -/
theorem jcPass_recs_below (Pl : JcPassLay dim eB E src yB cB tB W jL wM nF cbP S rb nR) {k w : Nat}
    (hk : k ≤ nF) (hw : w ∈ loopRecs (fun k ↦ jcWinRecs W E jL (wM - 1) (cbP + k * S)) k) :
    cbP ≤ w ∧ w < cbP + k * S := by
  obtain ⟨j, hj, hwj⟩ := mem_loopRecs hw
  have h := jcWin_recs (Pl.win (k := j) (by omega)) hwj
  obtain ⟨f1, f2, f3, f4, f5⟩ := pass_facts (wM := wM) (S := S) (nF := nF) (k := j) (show j ≤ nF by omega)
  have : (j + 1) * S ≤ k * S := Nat.mul_le_mul_right _ (by omega)
  have := Pl.stride
  constructor <;> omega

variable (aenv : FormalRV.Shor.Program.GateLang.ArrEnv)
variable {aB bB nW tS : Nat}

/-- ★★ **A pass as a measuring relabelling**: on a clean label it applies its windows' additions in
turn; its records are a uniform mixture -/
theorem jc_pass_mix (m p : Nat)
    (Pl : JcPassLay dim eB E (jcSrc aB bB m p) (jcTgt aB bB m p) cB tB W jL wM nF cbP S rb nR) :
    MixAct (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL) (wM := wM)
        (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m p cbP)
      (ScrClean cB tB W rb nR) (jcPassRecs W E jL wM nF cbP S)
      (jcPassOut aenv W eB E jL wM nF (jcSrc aB bB m p) (jcTgt aB bB m p) ((2 * m + p) * nW) tS) := by
  have hasc := FormalRV.QParamSpec.Hoare.MixAct.asc
    (jcFull aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL) (wM := wM)
      (aB := aB) (bB := bB) (nW := nW) (tS := tS) (S := S) m p cbP) (fun _ ↦ ScrClean cB tB W rb nR)
    (fun k ↦ jcWinRecs W E jL (wM - 1) (cbP + k * S))
    (fun k ↦ jcWinOut aenv W eB E jL (wM - 1) (jcSrc aB bB m p + k * wM) (jcTgt aB bB m p)
      (((2 * m + p) * nW + k) * tS)) nF
    (fun k hk ↦ (jc_window_mix aenv _ (Pl.win hk)).mono (fun F hF ↦ jcWin_clean (Pl.win hk) hF))
    (fun k hk w hw ↦ by
      have h := jcPass_recs_below Pl (le_of_lt hk) hw
      have := Pl.tr; have := Pl.rc
      exact jcWin_xcov aenv _ (Pl.win hk) (by omega) (by omega))
    (fun k hk F hF ↦ loopAct_inv _ (ScrClean cB tB W rb nR)
      (fun j G hG ↦ laOut_scr (Pl.win (k := 0) (by have := Pl.hl1; omega)) _ _ _ _ hG) k F hF) nF
    le_rfl
  have hlast := (jc_window_mix aenv (((2 * m + p) * nW + nF) * tS) Pl.last).mono
    (fun F hF ↦ jcWin_clean Pl.last hF)
  exact hasc.seq hlast
    (fun w hw ↦ by
      have h := jcPass_recs_below Pl le_rfl hw
      have := Pl.tr; have := Pl.rc
      exact jcWin_xcov aenv _ Pl.last (by omega) (by omega))
    (fun F hF ↦ loopAct_inv _ (ScrClean cB tB W rb nR)
      (fun j G hG ↦ laOut_scr Pl.last _ _ _ _ hG) nF F hF)

#verify_clean jcWin_recs
#verify_clean jcWin_clean
#verify_clean JcPassLay.win
#verify_clean JcPassLay.last
#verify_clean jc_pass_mix

end FormalRV.Audit.Jacinto2026.Driver
