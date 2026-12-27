import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundValues

/-!
# Round on its members in forward terms

This module follows the round on its members, in forward terms. A member holds window `x` and the new residue
`fsum(old)` on the residue slots `0 .. l3ResW - 1`; the round leaves it with `old` there and every other wire
as it was, multiplied by the vent's record sign on `old` and HalfB's wrap signs. `newN`, `cntN` and `sgnB` are
the forward result, the vent's record count and HalfB's wrap signs; `accA_f`, `lab3_eq` and `accB_zero` follow
one member through the four maps.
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
open HoareUnloop3RoundLowering (ventBase)
open ReadoutGraphSupport (Meets)

/-! ### The residue slots and the forward values -/

/-- The residue slots the round names: the windows and the swapped slots. -/
def RWn (v : String → Nat) : Nat :=
  if v "W3b" * v "w3" < v "ell" + 1 then v "ell" + 1 else v "W3b" * v "w3"

theorem RWn_ge (v : String → Nat) : v "W3b" * v "w3" ≤ RWn v ∧ v "ell" + 1 ≤ RWn v := by
  unfold RWn; split_ifs <;> omega

/-- A residue slot. -/
def isRes (v : String → Nat) (q : Nat) : Prop :=
  v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧ (q - (v "resBase" + 1)) % 3 = 0

instance (v : String → Nat) (q : Nat) : Decidable (isRes v q) := by unfold isRes; infer_instance

/-- A label with its residue slots set to `val`. -/
def updRes (v : String → Nat) (f : Nat → Bool) (val : Nat) : Nat → Bool :=
  fun q ↦ if isRes v q then val.testBit ((q - (v "resBase" + 1)) / 3) else f q

/-- The round's window position. -/
def jR (v : String → Nat) : Nat := v "W3a" - 1 - v "u2"

/-- The forward round's result on `old` at window `x`. -/
def newN (T : Tables) (v : String → Nat) (x old : Nat) : Nat :=
  fsum (T.pr (v "i")) (cN T (v "w3") (v "i") (jR v) x) (v "w3") old (v "W3b")

/-- The vent's record count on `old`. -/
def cntN (R old W : Nat) : Nat :=
  ((List.range W).filter (fun k ↦ R.testBit k && old.testBit k)).length

/-- HalfB's wrap signs on `old`. -/
noncomputable def sgnB (T : Tables) (v : String → Nat) (ms x old : Nat) : ℂ :=
  ∏ n ∈ Finset.range (v "W3b"), (-1 : ℂ) ^ (mB ms v n *
    (if bsum (T.pr (v "i")) (cN T (v "w3") (v "i") (jR v) x) (v "w3") (v "W3b") old
          (newN T v x old) n < T.pr (v "i") - (T.pr (v "i") - term (T.pr (v "i"))
            (cN T (v "w3") (v "i") (jR v) x) (v "w3") (v "W3b" - 1 - n)
            (winR v n old)) % T.pr (v "i") then 1 else 0))

theorem superOf_congr2 {ι : Type} (dim : Nat) (S : Finset ι) (α α' : ι → ℂ)
    (F F' : ι → Nat → Bool) (hα : ∀ x ∈ S, α x = α' x)
    (hF : ∀ x ∈ S, ∀ q, q < dim → F x q = F' x q) :
    superOf dim S α F = superOf dim S α' F' := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [hα x hx, hα y hy, outerOf_congr _ _ _ _ (hF x hx) (hF y hy)]

/-! ### One member through the four maps -/

section member
variable {T : Tables} (v : String → Nat) (ms R : Nat) (tanf tb : Nat → Nat) (hN : RoundNum T v tanf tb)
  (h : HLay v) (hB : HLayB (vbOf v ms)) (L : RLink v) (hT : SwapT v)
  (f : Nat → Bool) (x old : Nat)
  (hA0 : Meets (cellsA v) f) (hB0 : Meets (cellsB (vbOf v ms)) f)
  (hx : x < 2 ^ v "w3") (hold : old < T.pr (v "i"))
  (hxw : ∀ t < v "w3", f (dlogLo v + 3 * t) = x.testBit t)
  (hres : ∀ t < RWn v, f (v "resBase" + 1 + 3 * t) = (newN T v x old).testBit t)
include hN h hB L hT hA0 hB0 hx hold hxw hres

theorem new_lt : newN T v x old < T.pr (v "i") :=
  fsum_lt _ _ _ _ (by have := hN.p_two; omega) _

theorem pow_facts : T.pr (v "i") ≤ 2 ^ v "ell" ∧ 2 ^ v "ell" ≤ 2 ^ (v "W3b" * v "w3") ∧
    2 ^ v "ell" < 2 ^ (v "ell" + 1) := by
  refine ⟨hN.p_le, Nat.pow_le_pow_right (by norm_num) hN.ell_le,
    Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

theorem xW_f : xW v f = x := by
  unfold xW
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ (fun t ↦ x.testBit t) _ hxw,
    HoareUnloop3StepCells.bitWord_testBit_mod, Nat.mod_eq_of_lt hx]

theorem rW_f : rW v f = newN T v x old := by
  have hn := new_lt v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres
  obtain ⟨p1, p2, -⟩ := pow_facts v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres
  unfold rW
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ (fun t ↦ (newN T v x old).testBit t) _
    (fun t ht ↦ hres t (by have := (RWn_ge v).1; omega)),
    HoareUnloop3StepCells.bitWord_testBit_mod, Nat.mod_eq_of_lt (by omega)]

theorem resLow_f : resLow v f = newN T v x old := by
  have hn := new_lt v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres
  obtain ⟨p1, -, p3⟩ := pow_facts v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres
  unfold resLow
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ (fun t ↦ (newN T v x old).testBit t) _
    (fun t ht ↦ hres t (by have := (RWn_ge v).2; omega)),
    HoareUnloop3StepCells.bitWord_testBit_mod, Nat.mod_eq_of_lt (by omega)]

/-- HalfA's accumulator on the member is `old`. -/
theorem accA_f : accN v tanf (xW v f) (rW v f) (v "W3b") = old := by
  obtain ⟨p1, p2, -⟩ := pow_facts v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres
  rw [xW_f v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres,
    rW_f v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres,
    accN_eq v tanf tb hN x _ hx _ le_rfl]
  unfold newN cN ciN
  exact asumA_full _ _ _ _ _ _ hN.p_two hN.ferm hold
    (by omega) (by omega)

theorem lab1_rail (k : Nat) (hk : k < v "ell" + 1) :
    piA v tanf f (v "helpBase" + 1 + 3 * k) = old.testBit k := by
  rw [piA_rail1 v tanf h f k hk, accA_f v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres]

theorem lab1_off (q : Nat) (hq : q < v "dim")
    (hn : ∀ k < v "ell" + 1, q ≠ v "helpBase" + 1 + 3 * k) : piA v tanf f q = f q := by
  apply piA_off v tanf h f hA0 q hq
  intro hc
  exact hn ((q - (v "helpBase" + 1)) / 3) (by omega) (by omega)

/-- The swapped label on the member. -/
theorem lab3_eq (q : Nat) (hq : q < v "dim") :
    piS v (piA v tanf f) q =
      if ∃ k < v "ell" + 1, q = v "resBase" + 1 + 3 * k then
        old.testBit ((q - (v "resBase" + 1)) / 3)
      else if ∃ k < v "ell" + 1, q = v "helpBase" + 1 + 3 * k then
        (newN T v x old).testBit ((q - (v "helpBase" + 1)) / 3)
      else f q := by
  have hh := h.all
  have hrh := L.res_help2
  by_cases c1 : ∃ k < v "ell" + 1, q = v "resBase" + 1 + 3 * k
  · obtain ⟨k, hk, rfl⟩ := c1
    rw [ite_eq_left ⟨k, hk, rfl⟩, piS_res v hT h _ k hk,
      lab1_rail v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres k hk]
    congr 1; omega
  rw [ite_eq_right c1]
  by_cases c2 : ∃ k < v "ell" + 1, q = v "helpBase" + 1 + 3 * k
  · obtain ⟨k, hk, rfl⟩ := c2
    rw [ite_eq_left ⟨k, hk, rfl⟩, piS_help v hT h _ k hk,
      lab1_off v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres _ (by omega)
        (fun i hi ↦ by omega),
      hres k (by have := (RWn_ge v).2; omega)]
    congr 1; omega
  rw [ite_eq_right c2]
  push Not at c1 c2
  rw [piS_off v hT h _ q hq c1 c2,
    lab1_off v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres q hq c2]

theorem lab3_xW : xW (vbOf v ms) (piS v (piA v tanf f)) = x := by
  have hh := h.all
  have hrh := L.res_help2
  rw [← xW_f v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres]
  unfold xW
  rw [vb_dlogLo, vb_ne v ms "w3" (by decide) (by decide)]
  apply FormalRV.QParamSpec.Hoare.bitWord_congr
  intro t ht
  dsimp only
  rw [lab3_eq v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres _ (by omega),
    ite_eq_right (by push Not; intro k hk; omega), ite_eq_right (by push Not; intro k hk; omega)]

theorem lab3_rW : rW (vbOf v ms) (piS v (piA v tanf f)) = old := by
  have hh := h.all
  have hrh := L.res_help2
  obtain ⟨p1, p2, p3⟩ := pow_facts v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres
  have hn := new_lt v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres
  unfold rW
  rw [vb_ne v ms "resBase" (by decide) (by decide), vb_ne v ms "W3b" (by decide) (by decide),
    vb_ne v ms "w3" (by decide) (by decide),
    FormalRV.QParamSpec.Hoare.bitWord_congr _ (fun t ↦ old.testBit t), HoareUnloop3StepCells.bitWord_testBit_mod,
    Nat.mod_eq_of_lt (by omega)]
  intro t ht
  dsimp only
  rw [lab3_eq v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres _ (by omega)]
  by_cases c1 : ∃ k < v "ell" + 1, v "resBase" + 1 + 3 * t = v "resBase" + 1 + 3 * k
  · rw [ite_eq_left c1]; congr 1; omega
  rw [ite_eq_right c1, ite_eq_right (by push Not; intro k hk; omega),
    hres t (by have := (RWn_ge v).1; omega)]
  push Not at c1
  have ht' : v "ell" + 1 ≤ t := by
    by_contra hc; exact c1 t (by omega) rfl
  rw [Nat.testBit_eq_false_of_lt (by
      have : 2 ^ (v "ell" + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht'; omega),
    Nat.testBit_eq_false_of_lt (by
      have : 2 ^ (v "ell" + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht'; omega)]

theorem lab3_aW : aW (vbOf v ms) (piS v (piA v tanf f)) = newN T v x old := by
  unfold aW
  rw [lab3_accW v ms tanf h hB L hT f hA0,
    resLow_f v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres]

/-- HalfB's accumulator returns to `0`. -/
theorem accB_zero : accNB (vbOf v ms) tanf (newN T v x old) x old (v "W3b") = 0 := by
  rw [accNB_vb, accNB_eq v tanf tb hN x old _ hx
    (new_lt v ms tanf tb hN h hB L hT f x old hA0 hB0 hx hold hxw hres) _ le_rfl]
  unfold newN jR
  rw [bsum_eq_fsum _ _ _ _ _ (by have := hN.p_two; omega) _ le_rfl, Nat.sub_self]
  rfl

end member

#verify_clean xW_f
#verify_clean rW_f
#verify_clean accA_f
#verify_clean lab3_eq
#verify_clean lab3_xW
#verify_clean lab3_rW
#verify_clean lab3_aW
#verify_clean accB_zero

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
