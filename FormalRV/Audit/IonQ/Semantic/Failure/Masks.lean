import FormalRV.Audit.IonQ.Semantic.Failure.WindowCount
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.IntEvent

/-!
# The paper's arrays and the windows' integer event

* `winPar`, `MaskedArrays`: the point's arithmetic as a window's parameters, and the paper's arrays
  (masked tables, third table `3·Tx`, masks `R` and `p − R`); `winInt_of`: a good window on
  integers (`WindowCount.WinOk`) is the model's good window (`IqWinInt`);
* `iqPt_traj`: on the integer event the trajectory is the masked point `(c + o)·G`, affine;
* `first_bad_window`: a failing integer event fails at a first window, the windows before good.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.IonQ.Compilation.Exact
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.Audit.IonQ.Driver (iqWid iqNE iqNA)
open FormalRV.Audit.Shared.Semiclassical (blkPos)
open FormalRV.Symbolic (tableOf)
open scoped Classical

/-! ## The paper's arrays -/

/-- The point's arithmetic parameters as a window's. -/
def winPar (v : String → Nat) : WinPar :=
  ⟨v "nb", v "kappa", v "delta", v "tauz", v "cc", v "gPad", v "gTr", v "gG", v "gFix", v "gwid",
    v "hwid", v "rho", iqSg v, iqTc v⟩

/-- **The paper's arrays**: the tables hold the masked multiples of the generator
(`Curve.TablesOk`), the third table three times the first reduced, and the masks of point
addition `m` are `R m` and `p − R m` reduced. -/
structure MaskedArrays (aenv : ArrEnv) (v : String → Nat) [Fact (iqP v).Prime]
    (W : WeierstrassCurve.Affine (ZMod (iqP v))) (Gpt : W.Point) (off R : Nat → Nat) : Prop where
  tab : TablesOk aenv v W Gpt off
  t3 : ∀ m a, iqT3 aenv v m a = 3 * iqTx aenv v m a % iqP v
  rp : ∀ m, maskVal aenv 0 m = R m
  rpl : ∀ m, R m < iqP v
  rn : ∀ m, maskVal aenv 1 m = (iqP v - R m) % iqP v

variable {aenv : ArrEnv} {v : String → Nat} [Fact (iqP v).Prime]
  {W : WeierstrassCurve.Affine (ZMod (iqP v))} {Gpt : W.Point} {off R : Nat → Nat}

/-- **A good window is the model's good window**: on the paper's arrays, a reduced point whose
integer run is good with the entry and the window's mask (`WinOk`) meets `IqWinInt`. -/
theorem winInt_of (hM : MaskedArrays aenv v W Gpt off R) {m a x y : Nat} (hm : m < v "nWin")
    (ha : a < 2 ^ v "wWin") (hx : x < iqP v) (hy : y < iqP v)
    (hw : WinOk (winPar v) x y (iqTx aenv v m a) (iqTy aenv v m a) (R m)) :
    IqWinInt aenv v m a (x, y) := by
  obtain ⟨hne, hint, hsg⟩ := hw
  obtain ⟨htx, hty, -⟩ := hM.tab (m + 1) (by omega) a (by simpa [iqWid] using! ha)
  have hp0 : 0 < iqP v := (Fact.out : (iqP v).Prime).pos
  refine ⟨hx, hy, hne, ⟨htx, hty, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hM.t3]; exact Nat.mod_lt _ hp0
  · rw [hM.rp]; exact hM.rpl m
  · rw [hM.rn]; exact Nat.mod_lt _ hp0
  · rw [hM.t3, ZMod.natCast_mod, Nat.cast_mul]; norm_num
  · rw [hM.rn, hM.rp, ZMod.natCast_mod, Nat.cast_sub (hM.rpl m).le, ZMod.natCast_self, zero_sub]
  · unfold IqAddInt
    rw [hM.t3, hM.rp, hM.rn]
    exact hint
  · unfold IqAddSign
    rw [hM.t3, hM.rp, hM.rn]
    exact hsg

/-! ## The integer trajectory on the curve -/

set_option maxHeartbeats 1000000 in
/-- **On the integer event the trajectory is the masked point**: after the first `k ≥ 1` windows
on a word `E`, the integer trajectory is the reduced coordinates of `(c + o)·G`, `c` the scalar of
the read bits and `o` the masks of those windows, an affine point. -/
theorem iqPt_traj (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (htab : TablesOk aenv v W Gpt off) :
    ∀ k, 1 ≤ k → k ≤ v "nWin" + 1 → ∀ E, E < 2 ^ blkPos (iqWid v) k → IqIntEx aenv v k E →
      ∃ (x y : ZMod (iqP v)) (h : W.Nonsingular x y), iqPt aenv v k E = (x.val, y.val) ∧
        WeierstrassCurve.Affine.Point.some x y h =
          (iqVal v (blkPos (iqWid v) k) E + offSum off k) • Gpt := by
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkn E hE hex
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hE0 : E < 2 ^ v "w0" := by
        have : blkPos (iqWid v) (0 + 1) = v "w0" := by simp [blkPos, iqWid]
        rwa [this] at hE
      obtain ⟨htx, hty, hT, hTG⟩ := htab 0 (Nat.zero_le _) E hE0
      simp only [iqOff, Nat.zero_add] at htx hty hT hTG
      refine ⟨_, _, hT, ?_, ?_⟩
      · show (tableOf aenv "Tx" E, tableOf aenv "Ty" E) = _
        rw [ZMod.val_cast_of_lt htx, ZMod.val_cast_of_lt hty]
      · rw [hTG, iqVal_succ, show iqVal v (blkPos (iqWid v) 0) E = 0 from rfl, Nat.zero_add,
          show blkPos (iqWid v) 0 = 0 from rfl, pow_zero, Nat.div_one,
          show offSum off (0 + 1) = off 0 by simp [offSum]]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hpos : blkPos (iqWid v) (m + 1 + 1) = blkPos (iqWid v) (m + 1) + v "wWin" := rfl
      obtain ⟨hex1, hW⟩ := hex
      obtain ⟨x, y, hP, hd, hPG⟩ := ih (by omega) (by omega) (E % 2 ^ blkPos (iqWid v) (m + 1))
        (Nat.mod_lt _ (by positivity)) hex1
      set a := E / 2 ^ blkPos (iqWid v) (m + 1) with ha
      have haw : a < 2 ^ v "wWin" := by
        rw [ha, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, ← hpos]
        exact hE
      rw [hd] at hW
      obtain ⟨-, -, hne, -⟩ := hW
      obtain ⟨htx, hty, hT, hTG⟩ := htab (m + 1) (by omega) a haw
      simp only [iqOff] at htx hty hT hTG
      have hne' : x ≠ (tableOf aenv "Tx" (2 ^ v "w0" + m * 2 ^ v "wWin" + a) : ZMod (iqP v)) := by
        rwa [ZMod.natCast_zmod_val] at hne
      obtain ⟨h3, hsum⟩ := affSum_add W ha₁ ha₂ ha₃ hP hT hne'
      refine ⟨_, _, h3, ?_, ?_⟩
      · show affSum (iqP v) _ _ _ _ = _
        rw [hd, ZMod.val_cast_of_lt (by unfold affSum; exact ZMod.val_lt _),
          ZMod.val_cast_of_lt (by unfold affSum; exact ZMod.val_lt _)]
      · rw [← hsum, hPG, hTG, ← add_nsmul, iqVal_mod v (Nat.le_refl _), iqVal_succ v (m + 1) E,
          show offSum off (m + 1 + 1) = offSum off (m + 1) + off (m + 1) from
            Finset.sum_range_succ _ _, ← ha]
        congr 1
        omega

/-! ## The first window that fails -/

/-- **A failing integer event fails at a first window**: the windows before are good and the
window's point is the trajectory's. -/
theorem first_bad_window :
    ∀ k E, E < 2 ^ blkPos (iqWid v) k → ¬ IqIntEx aenv v k E →
      ∃ m, m + 2 ≤ k ∧ IqIntEx aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1)) ∧
        ¬ IqWinInt aenv v m (E % 2 ^ blkPos (iqWid v) (m + 2) / 2 ^ blkPos (iqWid v) (m + 1))
          (iqPt aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1)))
  | 0, _, _, h => absurd trivial h
  | 1, _, _, h => absurd trivial h
  | m + 2, E, hE, h => by
    have hmono : ∀ i j, i ≤ j → blkPos (iqWid v) i ≤ blkPos (iqWid v) j := by
      intro i j hij
      induction hij with
      | refl => exact le_refl _
      | step _ ih => exact ih.trans (Nat.le_add_right _ _)
    simp only [IqIntEx, not_and_or] at h
    rcases h with h | h
    · obtain ⟨m', hm', h1, h2⟩ := first_bad_window (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1))
        (Nat.mod_lt _ (by positivity)) h
      have e1 : E % 2 ^ blkPos (iqWid v) (m + 1) % 2 ^ blkPos (iqWid v) (m' + 1) =
          E % 2 ^ blkPos (iqWid v) (m' + 1) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (hmono _ _ (by omega)))
      have e2 : E % 2 ^ blkPos (iqWid v) (m + 1) % 2 ^ blkPos (iqWid v) (m' + 2) =
          E % 2 ^ blkPos (iqWid v) (m' + 2) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (hmono _ _ (by omega)))
      rw [e1] at h1 h2
      rw [e2] at h2
      exact ⟨m', by omega, h1, h2⟩
    · by_cases h1 : IqIntEx aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1))
      · refine ⟨m, le_rfl, h1, ?_⟩
        rwa [Nat.mod_eq_of_lt hE]
      · obtain ⟨m', hm', h1', h2'⟩ := first_bad_window (m + 1)
          (E % 2 ^ blkPos (iqWid v) (m + 1)) (Nat.mod_lt _ (by positivity)) h1
        have e1 : E % 2 ^ blkPos (iqWid v) (m + 1) % 2 ^ blkPos (iqWid v) (m' + 1) =
            E % 2 ^ blkPos (iqWid v) (m' + 1) :=
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (hmono _ _ (by omega)))
        have e2 : E % 2 ^ blkPos (iqWid v) (m + 1) % 2 ^ blkPos (iqWid v) (m' + 2) =
            E % 2 ^ blkPos (iqWid v) (m' + 2) :=
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (hmono _ _ (by omega)))
        rw [e1] at h1' h2'
        rw [e2] at h2'
        exact ⟨m', by omega, h1', h2'⟩

end FormalRV.Audit.IonQ.Failure
