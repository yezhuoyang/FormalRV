import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.ShiftUp

/-!
# The word arithmetic of `geInsertRunway`

This module parses the `geInsertRunway` gadget of `GE2021.prog` (`rwIns`) and composes its three
callees' rows only: the upper part moves up by the runway length, the freed runway is put in uniform
superposition by the `hadamards` row, and the `geSubRunway` row subtracts the runway value from the
upper part. In branch `d` the runway holds `d` and the upper part has lost `d` modulo its width
(`insOutN`, `ins_action`); `valN_modSubAny` reads the parser's `(a - b) % m` for every `b`.
-/

set_option autoImplicit false

/-! ## `geInsertRunway` from its three callees' rows only

The upper part moves up by the runway length; the freed runway is put in uniform superposition
by the `hadamards` row; the `geSubRunway` row subtracts the runway value from the upper part. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.HoareCoherentPrepRows (amplitudeOver)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.Shared.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def rwIns from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geInsertRunway"

/-! ### Arithmetic -/

/-- the parser's `(a - b) % m` for every `b`: the difference is lifted by `m*b` -/
theorem valN_modSubAny (de : DefEnv) (fuel : Nat) (c : Ctx) (a b m : SExpr) (x y M : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hm : SExpr.evalF de fuel c m = (M : ℂ)) (hM : 0 < M) :
    SExpr.evalF de fuel c (SExpr.mod (SExpr.sub a b) m) = (((x + M * y - y) % M : Nat) : ℂ) := by
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hyl : y ≤ x + M * y := le_trans (Nat.le_mul_of_pos_left y hM) (Nat.le_add_left _ _)
  have hk : ((x : ℤ) - (y : ℤ)).emod (M : ℤ) = (((x + M * y - y) % M : Nat) : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_sub hyl, Nat.cast_add, Nat.cast_mul]
    rw [show (x : ℤ) + (M : ℤ) * (y : ℤ) - (y : ℤ) = ((x : ℤ) - (y : ℤ)) + (M : ℤ) * (y : ℤ) by
      ring, Int.add_mul_emod_self_left]
    rfl
  have hc : ((x : ℂ) - (y : ℂ)) = (((x : ℤ) - (y : ℤ) : ℤ) : ℂ) := by push_cast; ring
  simp only [SExpr.evalF, ha, hb, hm, toI_natCast]
  rw [hc, toI_intCast, ite_eq_right hMz, hk]
  norm_cast

theorem modSub_any_eq {M x y : Nat} (hy : y ≤ M) :
    (x + M * y - y) % M = (x + M - y) % M := by
  rcases Nat.eq_zero_or_pos y with h | h
  · subst h; simp
  · rw [show x + M * y - y = (x + M - y) + M * (y - 1) by
      have : M * y = M * (y - 1) + M := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega, Nat.add_mul_mod_self_left]

/-! ### Words -/

/-- the runway's position and the upper part's width -/
def insB (cm gSep p reg : Nat) : Nat := reg + p * (gSep + cm) + gSep
def insW (bits cm gSep p : Nat) : Nat := ((bits + gSep - 1) / gSep - p - 1) * gSep + cm

/-- the admitted input: the gap above the upper part and the work band clear -/
def insZ0N (bits cm gSep p reg add z : Nat) : Nat :=
  setRegN (setRegN z (insB cm gSep p reg + insW bits cm gSep p) cm 0) add
    (insW bits cm gSep p + 1) 0

/-- branch `d`: the runway holds `d`, the upper part lost `d` modulo its width -/
def insOutN (bits cm gSep p reg add z d : Nat) : Nat :=
  setRegN (insZ0N bits cm gSep p reg add z) (insB cm gSep p reg) (cm + insW bits cm gSep p)
    (d + 2 ^ cm * ((getRegN z (insB cm gSep p reg) (insW bits cm gSep p)
      + 2 ^ insW bits cm gSep p * d - d) % 2 ^ insW bits cm gSep p))

structure InsGeom (dim bits cm gSep p reg add : Nat) : Prop where
  hcm : 0 < cm
  hcg : cm < gSep
  hp : p + 1 < (bits + gSep - 1) / gSep
  hreg : reg + (bits + gSep - 1) / gSep * (gSep + cm) ≤ add
  hfit : add + bits + cm + 1 ≤ dim

theorem ins_layout {dim bits cm gSep p reg add : Nat} (G : InsGeom dim bits cm gSep p reg add) :
    insB cm gSep p reg + insW bits cm gSep p + cm ≤ add ∧
      insB cm gSep p reg + cm = reg + (p + 1) * (gSep + cm) ∧
      cm < insW bits cm gSep p ∧ insW bits cm gSep p + 1 ≤ bits + cm + 1 := by
  have hcm := G.hcm; have hcg := G.hcg; have hp := G.hp; have hreg := G.hreg
  have hdiv := Nat.div_mul_le_self (bits + gSep - 1) gSep
  unfold insB insW
  generalize hP : (bits + gSep - 1) / gSep = P at hp hreg hdiv ⊢
  have e0 : (P - p - 1) * gSep + p * gSep + gSep = P * gSep := by
    rw [← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
  have e2 : P * (gSep + cm) = P * gSep + P * cm := by ring
  have e3 : (p + 2) * cm ≤ P * cm := Nat.mul_le_mul_right _ (by omega)
  have e4 : p * (gSep + cm) = p * gSep + p * cm := by ring
  have e5 : (p + 2) * cm = p * cm + 2 * cm := by ring
  have e6 : (P - p - 1) * gSep ≤ (P - 1) * gSep := Nat.mul_le_mul_right _ (by omega)
  have e7 : (P - 1) * gSep + gSep = P * gSep := by rw [← Nat.succ_mul]; congr 1; omega
  have e8 : 1 * gSep ≤ (P - p - 1) * gSep := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, by ring, by omega, by omega⟩

/-! ### Register algebra of the three rows -/

/-- a register read strictly inside a written band -/
theorem getRegN_setRegN_inner {z b n v k m : Nat} (h : k + m ≤ n) :
    getRegN (setRegN z b n v) (b + k) m = (v >>> k) % 2 ^ m := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getRegN, testBit_setRegN, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < m
  · rw [ite_eq_left (by omega), show b + k + j - b = k + j by omega]
  · simp [hj]

theorem ins_zero_gap {dim bits cm gSep p reg add : Nat} (G : InsGeom dim bits cm gSep p reg add)
    (z : Nat) : setRegN (insZ0N bits cm gSep p reg add z)
      (insB cm gSep p reg + insW bits cm gSep p) cm 0 = insZ0N bits cm gSep p reg add z := by
  have hl := ins_layout G
  apply setRegN_eq_self
  unfold insZ0N
  rw [getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_same, Nat.zero_mod]

theorem ins_upper {dim bits cm gSep p reg add : Nat} (G : InsGeom dim bits cm gSep p reg add)
    (z : Nat) : getRegN (insZ0N bits cm gSep p reg add z) (insB cm gSep p reg)
      (insW bits cm gSep p) = getRegN z (insB cm gSep p reg) (insW bits cm gSep p) := by
  have hl := ins_layout G
  unfold insZ0N
  rw [getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_off (Or.inl (by omega))]

theorem ins_work {dim bits cm gSep p reg add : Nat} (G : InsGeom dim bits cm gSep p reg add)
    (z : Nat) : getRegN (insZ0N bits cm gSep p reg add z) add (insW bits cm gSep p + 1) = 0 := by
  unfold insZ0N
  rw [getRegN_setRegN_same, Nat.zero_mod]

/-- the three rows' composite: shift, superpose, subtract, branch by branch -/
theorem ins_action {dim bits cm gSep p reg add : Nat} (G : InsGeom dim bits cm gSep p reg add)
    {C₁ C₂ C₃ : BaseCom dim}
    (p1 : PairAction C₁ (fun z ↦ setRegN z (insB cm gSep p reg + insW bits cm gSep p) cm 0)
      (fun z ↦ word dim (shOutN (insW bits cm gSep p) cm (insB cm gSep p reg) z)))
    (p2 : PairAction C₂ (fun z ↦ setRegN z (insB cm gSep p reg) cm 0)
      (fun z ↦ hadS cm • ∑ x ∈ Finset.range (2 ^ cm),
        word dim (setRegN z (insB cm gSep p reg) cm x)))
    (p3 : PairAction C₃ (fun z ↦ setRegN z add (insW bits cm gSep p + 1) 0)
      (fun z ↦ word dim (subOutN (insW bits cm gSep p) cm (insB cm gSep p reg)
        (reg + (p + 1) * (gSep + cm)) add z))) :
    PairAction (Com.useq C₁ (Com.useq C₂ C₃)) (fun z ↦ insZ0N bits cm gSep p reg add z)
      (fun z ↦ hadS cm • ∑ d ∈ Finset.range (2 ^ cm),
        word dim (insOutN bits cm gSep p reg add z d)) := by
  have hl := ins_layout G
  have hfit := G.hfit; have hcm := G.hcm
  set B := insB cm gSep p reg with hB
  set W := insW bits cm gSep p with hW
  have hBW : B + W + cm ≤ add := hl.1
  have hWb : W + 1 ≤ bits + cm + 1 := hl.2.2.2
  have hcW : cm < W := hl.2.2.1
  have huB : B + cm = reg + (p + 1) * (gSep + cm) := hl.2.1
  let Z0 := fun z ↦ insZ0N bits cm gSep p reg add z
  let Y := fun z ↦ setRegN (Z0 z) B (W + cm) (2 ^ cm * getRegN z B W)
  have hZ0 : ∀ z, z < 2 ^ dim → Z0 z < 2 ^ dim := fun z hz ↦ by
    show insZ0N bits cm gSep p reg add z < 2 ^ dim
    unfold insZ0N
    exact setRegN_lt (setRegN_lt hz (by omega)) (by omega)
  have hY : ∀ z, z < 2 ^ dim → Y z < 2 ^ dim := fun z hz ↦ setRegN_lt (hZ0 z hz) (by omega)
  have hshift : ∀ z, shOutN W cm B (Z0 z) = Y z := fun z ↦ by
    unfold shOutN
    rw [show setRegN (Z0 z) (B + W) cm 0 = Z0 z from ins_zero_gap G z]
    show setRegN (Z0 z) B (W + cm) (2 ^ cm * getRegN (Z0 z) B W) = _
    rw [show getRegN (Z0 z) B W = getRegN z B W from ins_upper G z]
  have hlow : ∀ z, setRegN (Y z) B cm 0 = Y z := fun z ↦ by
    apply setRegN_eq_self
    rw [getRegN_setRegN_prefix (by omega), Nat.zero_mod, Nat.mul_mod_right]
  have hclear : ∀ z x, setRegN (setRegN (Y z) B cm x) add (W + 1) 0 = setRegN (Y z) B cm x :=
    fun z x ↦ by
      apply setRegN_eq_self
      rw [getRegN_setRegN_off (Or.inr (by omega)), getRegN_setRegN_off (Or.inr (by omega)),
        show getRegN (Z0 z) add (W + 1) = 0 from ins_work G z, Nat.zero_mod]
  have q1 : PairAction C₁ Z0 (fun z ↦ word dim (Y z)) :=
    ((p1.precomp Z0 hZ0).congr_inp (fun z _ ↦ ins_zero_gap G z)).congr
      (fun z _ ↦ by rw [hshift])
  have q2 : PairAction C₂ Y (fun z ↦ hadS cm • ∑ x ∈ Finset.range (2 ^ cm),
      word dim (setRegN (setRegN (Y z) B cm x) add (W + 1) 0)) :=
    ((p2.precomp Y hY).congr_inp (fun z _ ↦ hlow z)).congr (fun z _ ↦ by
      simp only [hclear])
  have q23 := PairAction.seqSum (inp₂ := fun z ↦ setRegN z add (W + 1) 0)
    (out₂ := fun z ↦ word dim (subOutN W cm B (reg + (p + 1) * (gSep + cm)) add z))
    (hadS cm) (2 ^ cm) (fun z x ↦ setRegN (Y z) B cm x) q2 p3
    (fun z x hz _ ↦ setRegN_lt (hY z hz) (by omega))
  refine (q1.then q23).congr (fun z _ ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  have hx' : x < 2 ^ cm := Finset.mem_range.mp hx
  have hxW : x ≤ 2 ^ W := le_of_lt (lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by omega)
    (by omega)))
  congr 1
  unfold subOutN insOutN
  rw [← huB, hclear]
  have hu : getRegN (setRegN (Y z) B cm x) (B + cm) W = getRegN z B W := by
    rw [getRegN_setRegN_off (Or.inr le_rfl), getRegN_setRegN_inner (by omega),
      Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos cm),
      Nat.mod_eq_of_lt (getRegN_lt _ _ _)]
  have hxr : getRegN (setRegN (Y z) B cm x) B cm = x := by
    rw [getRegN_setRegN_same, Nat.mod_eq_of_lt hx']
  rw [hu, hxr, setRegN_append, setRegN_setRegN_sub (by omega : W + cm ≤ cm + W),
    modSub_any_eq hxW, Nat.mod_eq_of_lt hx', Nat.mod_mod, Nat.mul_comm]

end FormalRV.Audit.GidneyEkera2021.Runway
