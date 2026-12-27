import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundFamily

/-!
# Round's output on its members

This module gives the round's output on its members (`Member`). The output label is the input label with the
residue slots holding `old` (`lab4_eq`); the phase is the vent's record sign on `old` times HalfB's wrap signs
(`phV_lab1`, `phB_lab3`). `round_family` is the round's four callee pair actions composed on a family of
members.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open ReadoutGraphSupport (Meets)

/-- A round member: HalfA's and HalfB's cells, the vent's record word, window `x` on the
exponent window and the new residue `fsum(old)` on the residue slots. -/
structure Member (T : Tables) (v : String → Nat) (ms R : Nat) (f : Nat → Bool) (x old : Nat) :
    Prop where
  cA : Meets (cellsA v) f
  cB : Meets (cellsB (vbOf v ms)) f
  cV : Meets (LVc v R) f
  x_lt : x < 2 ^ v "w3"
  old_lt : old < T.pr (v "i")
  win : ∀ t < v "w3", f (dlogLo v + 3 * t) = x.testBit t
  res : ∀ t < RWn v, f (v "resBase" + 1 + 3 * t) = (newN T v x old).testBit t

theorem RWn_cases (v : String → Nat) : RWn v = v "W3b" * v "w3" ∨ RWn v = v "ell" + 1 := by
  unfold RWn; split_ifs <;> simp

theorem phiK_prod (v : String → Nat) (tanf : Nat → Nat) (m a0 x r : Nat) : ∀ n,
    phiK v tanf m a0 x r n = ∏ k ∈ Finset.range n, phK v tanf m a0 x r k
  | 0 => by simp [phiK]
  | n + 1 => by
    rw [Finset.prod_range_succ, ← phiK_prod v tanf m a0 x r n]
    rfl

section out
variable {T : Tables} (v : String → Nat) (ms R : Nat) (tanf tb : Nat → Nat)
  (hN : RoundNum T v tanf tb)
  (h : HLay v) (hB : HLayB (vbOf v ms)) (L : RLink v) (hT : SwapT v)
  (f : Nat → Bool) (x old : Nat) (M : Member T v ms R f x old)
include hN h hB L hT M

/-- The round's output label on a member: the input with `old` on the residue slots. -/
theorem lab4_eq (q : Nat) (hq : q < v "dim") :
    piB v ms tanf (piS v (piA v tanf f)) q = updRes v f old q := by
  have hh := h.all
  have hb := hB.all
  have hrh := L.res_help2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := vb_eqs v ms
  have hd := vb_dlogLo v ms
  have hQ : vbOf v ms "W3b" * vbOf v ms "w3" = v "W3b" * v "w3" := by rw [e8, e5]
  have hpw : 2 ^ (2 * vbOf v ms "w3") = 2 ^ (2 * v "w3") := by rw [e5]
  have hPQ : vbOf v ms "W3b" * bandWidth (vbOf v ms) = v "W3b" * bandWidth v := by rw [e8, e14]
  have hRW := RWn_ge v
  have hRc := RWn_cases v
  have zA := (meetsA_iff v f).mp M.cA
  have zB := (meetsB_iff (vbOf v ms) f).mp M.cB
  have ms_eq := vb_ms v ms
  have l3 := lab3_eq v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res
  unfold piB
  rw [lab3_aW v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res,
    lab3_xW v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res,
    lab3_rW v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res,
    accB_zero v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res,
    hLabB_ite]
  unfold updRes isRes
  by_cases c1 : slotB0 (vbOf v ms) ≤ q ∧ q < slotB0 (vbOf v ms) + vbOf v ms "W3b"
  · rw [ite_eq_left c1, ite_eq_right (by omega), ← zB.ms _ (by omega),
      show slotB0 (vbOf v ms) + (q - slotB0 (vbOf v ms)) = q by omega]
  rw [ite_eq_right c1]
  by_cases c2 : q = flag (vbOf v ms)
  · rw [ite_eq_left c2, ite_eq_right (by omega), c2, zB.flg]
  rw [ite_eq_right c2]
  by_cases c3 : vbOf v ms "helpBase" + 2 ≤ q ∧
      q < vbOf v ms "helpBase" + 2 + 3 * (vbOf v ms "ell" + 1) ∧
      (q - (vbOf v ms "helpBase" + 2)) % 3 = 0
  · rw [ite_eq_left c3, ite_eq_right (by omega)]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c3.1 c3.2.1 c3.2.2
    rw [he, zB.r2 _ hi]
  rw [ite_eq_right c3]
  by_cases c4 : vbOf v ms "helpBase" + 1 ≤ q ∧
      q < vbOf v ms "helpBase" + 1 + 3 * (vbOf v ms "ell" + 1) ∧
      (q - (vbOf v ms "helpBase" + 1)) % 3 = 0
  · rw [ite_eq_left c4, ite_eq_right (by omega), Nat.zero_testBit]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c4.1 c4.2.1 c4.2.2
    rw [he, e1, zA.r1 _ (by omega)]
  rw [ite_eq_right c4]
  by_cases c5 : vbOf v ms "helpBase" ≤ q ∧ q < vbOf v ms "helpBase" + 3 * (vbOf v ms "ell" + 1) ∧
      (q - vbOf v ms "helpBase") % 3 = 0
  · rw [ite_eq_left c5, ite_eq_right (by omega)]
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ c5.1 c5.2.1 c5.2.2
    rw [he, zB.r0 _ hi]
  rw [ite_eq_right c5]
  by_cases c6 : vbOf v ms "ppBase" ≤ q ∧ q < vbOf v ms "ppBase" + 2 ^ (2 * vbOf v ms "w3")
  · rw [ite_eq_left c6, ite_eq_right (by omega)]
    exact at_off f _ q c6.1 (zB.pp _ (by omega))
  rw [ite_eq_right c6]
  by_cases c7 : vbOf v ms "addrBase" ≤ q ∧ q < vbOf v ms "addrBase" + 2 * vbOf v ms "w3"
  · rw [ite_eq_left c7, ite_eq_right (by omega)]
    exact at_off f _ q c7.1 (zB.addr _ (by omega))
  rw [ite_eq_right c7]
  by_cases c8 : vbOf v ms "resBase" + 1 ≤ q ∧
      q < vbOf v ms "resBase" + 1 + 3 * (vbOf v ms "W3b" * vbOf v ms "w3") ∧
      (q - (vbOf v ms "resBase" + 1)) % 3 = 0
  · rw [ite_eq_left c8, ite_eq_left (by omega), e2]
  rw [ite_eq_right c8]
  by_cases c9 : dlogLo (vbOf v ms) ≤ q ∧ q < dlogLo (vbOf v ms) + 3 * vbOf v ms "w3" ∧
      (q - dlogLo (vbOf v ms)) % 3 = 0
  · rw [ite_eq_left c9, ite_eq_right (by omega)]
    have hw := M.win ((q - dlogLo v) / 3) (by omega)
    rw [show dlogLo v + 3 * ((q - dlogLo v) / 3) = q by omega] at hw
    rw [hd, hw]
  rw [ite_eq_right c9]
  by_cases c10 : hEnd (vbOf v ms) ≤ q ∧ q < hEnd (vbOf v ms) + (vbOf v ms "dim" - hEnd (vbOf v ms))
  · rw [ite_eq_left c10, Nat.testBit_shiftRight,
      show hEnd (vbOf v ms) + (q - hEnd (vbOf v ms)) = q by omega, testBit_bitWord _ _ _ hq,
      l3 q hq, ite_eq_right (by push Not; intro k hk; omega), ite_eq_right (by push Not; intro k hk; omega),
      ite_eq_right (by omega)]
  rw [ite_eq_right c10]
  by_cases c11 : 0 ≤ q ∧ q < 0 + vbOf v ms "cb"
  · rw [ite_eq_left c11, Nat.sub_zero, testBit_bitWord _ _ _ hq, l3 q hq]
    by_cases r1 : ∃ k < v "ell" + 1, q = v "resBase" + 1 + 3 * k
    · obtain ⟨k, hk, rfl⟩ := r1
      rw [ite_eq_left ⟨k, hk, rfl⟩, ite_eq_left (by omega)]
    rw [ite_eq_right r1, ite_eq_right (by push Not; intro k hk; omega)]
    rw [ite_eq_right]
    rintro ⟨s1, s2, s3⟩
    obtain ⟨hi, he⟩ := stride3_idx _ _ _ s1 s2 s3
    rcases hRc with hR | hR
    · exact c8 ⟨by omega, by omega, by omega⟩
    · exact r1 ⟨_, by omega, he⟩
  rw [ite_eq_right c11, ite_eq_right (by omega)]
  exact at_off f _ q (by omega) (zB.band _ (by omega))

/-- The vent's sign on the member after HalfA: the record count on `old`. -/
theorem phV_lab1 : phV v R (piA v tanf f) = (-1 : ℂ) ^ cntN R old (v "ell" + 1) := by
  have hh := h.all
  obtain ⟨-, -, -, e4, e5, e6, -⟩ := vv_fields v R
  unfold phV
  congr 1
  unfold HoareVent.cnt cntN
  congr 1
  apply List.filter_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [e4, e5, e6, testBit_bitWord _ _ _ (by omega),
    lab1_rail v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res k hk]

/-- HalfB's phase on the swapped member: its wrap signs on `old`. -/
theorem phB_lab3 : phB v ms tanf (piS v (piA v tanf f)) = sgnB T v ms x old := by
  have hn := new_lt v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res
  unfold phB
  rw [lab3_aW v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res,
    lab3_xW v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res,
    lab3_rW v ms tanf tb hN h hB L hT f x old M.cA M.cB M.x_lt M.old_lt M.win M.res,
    vb_ms, phiK_vb, phiK_prod]
  unfold sgnB jR
  refine Finset.prod_congr rfl (fun n hn' ↦ ?_)
  exact phK_eq v tanf tb hN ms x old _ M.x_lt hn n (Finset.mem_range.mp hn')

end out

/-- The round on a family of members: the output is the family with `old` on the residue
slots, each member weighted by its record sign and HalfB's wrap signs. -/
theorem round_family {T : Tables} (v : String → Nat) (ms R : Nat) (tanf tb : Nat → Nat)
    (hN : RoundNum T v tanf tb) (h : HLay v) (hB : HLayB (vbOf v ms)) (L : RLink v)
    (hT : SwapT v) (cmdA cmdV cmdS cmdB : BaseCom (v "dim"))
    (rA : ∀ p ∈ hIdx v, ∀ q ∈ hIdx v,
      forgetRest (v "dim") (bandA v) (c_eval cmdA
        (outerOf (v "dim") (hLab v p.1 p.2.1 p.2.2 0) (hLab v q.1 q.2.1 q.2.2 0))) =
      forgetRest (v "dim") (bandA v) (outerOf (v "dim")
        (hLab v p.1 p.2.1 p.2.2 (accN v tanf p.2.1 p.2.2 (v "W3b")))
        (hLab v q.1 q.2.1 q.2.2 (accN v tanf q.2.1 q.2.2 (v "W3b")))))
    (rV : ∀ z z', z < 2 ^ v "dim" → z' < 2 ^ v "dim" →
      c_eval cmdV (outerOf (v "dim") (HoareVent.lab (vvOf v R) z)
        (HoareVent.lab (vvOf v R) z')) =
      ((-1 : ℂ) ^ HoareVent.cnt (vvOf v R) z (v "ell" + 1) *
        star ((-1 : ℂ) ^ HoareVent.cnt (vvOf v R) z' (v "ell" + 1))) •
        outerOf (v "dim") (HoareVent.lab (vvOf v R) z) (HoareVent.lab (vvOf v R) z'))
    (rS : GEWordContract.PairAction cmdS id (fun z ↦ GEWordContract.word (v "dim") (swT v z)))
    (rB : ∀ p ∈ hbIdxS (vbOf v ms), ∀ q ∈ hbIdxS (vbOf v ms),
      forgetRest (v "dim") (bandB v ms) (c_eval cmdB (outerOf (v "dim")
        (hLabB (vbOf v ms) (vbOf v ms "ms") p.1 p.2.1 p.2.2.1 p.2.2.2)
        (hLabB (vbOf v ms) (vbOf v ms "ms") q.1 q.2.1 q.2.2.1 q.2.2.2))) =
      forgetRest (v "dim") (bandB v ms)
        ((phiK (vbOf v ms) tanf (vbOf v ms "ms") p.2.2.2 p.2.1 p.2.2.1 (v "W3b") *
          star (phiK (vbOf v ms) tanf (vbOf v ms "ms") q.2.2.2 q.2.1 q.2.2.1 (v "W3b"))) •
        outerOf (v "dim")
          (hLabB (vbOf v ms) (vbOf v ms "ms") p.1 p.2.1 p.2.2.1
            (accNB (vbOf v ms) tanf p.2.2.2 p.2.1 p.2.2.1 (v "W3b")))
          (hLabB (vbOf v ms) (vbOf v ms "ms") q.1 q.2.1 q.2.2.1
            (accNB (vbOf v ms) tanf q.2.2.2 q.2.1 q.2.2.1 (v "W3b")))))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab0 : ι → Nat → Bool) (xOf oldOf : ι → Nat)
    (hM : ∀ y ∈ S, Member T v ms R (lab0 y) (xOf y) (oldOf y)) :
    forgetRest (v "dim") (bandB v ms ++ bandA v)
      (c_eval (Com.useq cmdA (Com.useq cmdV (Com.useq cmdS cmdB))) (superOf (v "dim") S a lab0)) =
    forgetRest (v "dim") (bandB v ms ++ bandA v)
      (superOf (v "dim") S
        (fun y ↦ a y * ((-1 : ℂ) ^ cntN R (oldOf y) (v "ell" + 1) * sgnB T v ms (xOf y) (oldOf y)))
        (fun y ↦ updRes v (lab0 y) (oldOf y))) := by
  rw [round_stages v ms R tanf h hB L hT cmdA cmdV cmdS cmdB rA rV rS rB S a lab0
    (fun y hy ↦ (hM y hy).cA) (fun y hy ↦ (hM y hy).cV) (fun y hy ↦ (hM y hy).cB)
    (fun y hy ↦ by
      have M := hM y hy
      rw [resLow_f v ms tanf tb hN h hB L hT _ _ _ M.cA M.cB M.x_lt M.old_lt M.win M.res,
        hN.mod_p]
      exact new_lt v ms tanf tb hN h hB L hT _ _ _ M.cA M.cB M.x_lt M.old_lt M.win M.res)]
  congr 1
  apply superOf_congr2
  · intro y hy
    rw [phV_lab1 v ms R tanf tb hN h hB L hT _ _ _ (hM y hy),
      phB_lab3 v ms R tanf tb hN h hB L hT _ _ _ (hM y hy), mul_assoc]
  · intro y hy q hq
    exact lab4_eq v ms R tanf tb hN h hB L hT _ _ _ (hM y hy) q hq

#verify_clean lab4_eq
#verify_clean phV_lab1
#verify_clean phB_lab3
#verify_clean round_family

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
