import FormalRV.Audit.Semantic.Shared.Lookup.UnaryQROM
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Pair

/-!
# The unary register: encoding an address one-hot, and releasing it

Gidney's unary encoding of an `L`-bit address `a` (on `[aB, aB + L)`) into the register
`[uB, uB + 2^L)`: `X(u_0)`, then for each bit `j` and each `p < 2^j`, `CCX(a_j, u_p, u_{p+2^j})`
and `CX(u_{p+2^j}, u_p)` (`unaryInitCom`); stage `j` moves the one hot cell up by `2^j` when
`a_j` is set.  The register is one-hot at the address afterwards (`unaryInit_pair`).

Its measured release undoes the stages from the top (`unaryDeinitCom`): `CX(u_{p+2^m}, u_p)`
restores `u_p`, and `u_{p+2^m}`, which then holds `a_m ∧ u_p`, is released with the phase
`CZ(a_m, u_p)` (the adder's `relCZ_pair`); a final `X(u_0)` clears the register.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.UnaryQROM

open FormalRV.Core FormalRV.Core.BaseCom Matrix
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf embedU_X_pair)
open FormalRV.QParamSpec.Hoare (embedU_CNOT_pair embedU_CCX_pair)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA)
open FormalRV.QParamSpec.Basis
  (mix mix_nil mix_append mix_smul XCov XCov_useq XCov_CNOT XCov_X cEval_mix)
open FormalRV.QParamSpec.BasisCZ (czCom)
open FormalRV.QParamSpec.Hoare (XCov_czCom XCov_comAsc)
open FormalRV.Audit.Shared.MeasAdder (relCZ_pair XCov_relCell)
open FormalRV.Audit.Shared.WordContract (relCell)

section Register

variable (uB n : Nat)

/-- a register `[uB, uB + n)` holding `ν` over a rest label `F` -/
def oneLab (F ν : Nat → Bool) : Nat → Bool := fun w ↦
  if uB ≤ w ∧ w < uB + n then ν (w - uB) else F w

variable {uB n} {F ν : Nat → Bool}

theorem oneLab_in {q : Nat} (h : q < n) : oneLab uB n F ν (uB + q) = ν q := by
  simp [oneLab, h]

theorem oneLab_off {w : Nat} (h : w < uB ∨ uB + n ≤ w) : oneLab uB n F ν w = F w := by
  unfold oneLab; rw [ite_eq_right (by omega)]

theorem oneLab_upd {q : Nat} (h : q < n) (v : Bool) :
    update (oneLab uB n F ν) (uB + q) v = oneLab uB n F (update ν q v) := by
  funext w
  simp only [oneLab, update]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- a write off the register is a write of the rest label -/
theorem oneLab_upd_off {w : Nat} (h : w < uB ∨ uB + n ≤ w) (v : Bool) :
    update (oneLab uB n F ν) w v = oneLab uB n (update F w v) ν := by
  funext u
  simp only [oneLab, update]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem oneLab_congr {ν' : Nat → Bool} (h : ∀ q, q < n → ν q = ν' q) :
    oneLab uB n F ν = oneLab uB n F ν' := by
  funext w
  simp only [oneLab]
  split_ifs
  · exact h _ (by omega)
  · rfl

/-- a second write of the register replaces the first -/
theorem oneLab_oneLab {ν' : Nat → Bool} : oneLab uB n (oneLab uB n F ν) ν' = oneLab uB n F ν' := by
  funext w
  simp only [oneLab]
  split_ifs <;> rfl

/-- the register's word -/
theorem bitWord_oneLab :
    FormalRV.QParamSpec.BasisRail.bitWord (fun i ↦ oneLab uB n F ν (uB + i)) n =
    FormalRV.QParamSpec.BasisRail.bitWord ν n :=
  FormalRV.QParamSpec.Hoare.bitWord_congr _ _ n (fun _ hj ↦ oneLab_in hj)

/-- writing a label's own register word changes nothing -/
theorem oneLab_bits_self :
    oneLab uB n F (FormalRV.QParamSpec.BasisRail.bitWord (fun j ↦ F (uB + j)) n).testBit = F := by
  funext w
  unfold oneLab
  split_ifs with h
  · rw [FormalRV.QParamSpec.BasisRail.testBit_bitWord _ _ _ (by omega)]
    congr 1; omega
  · rfl

/-- a register written as a number reads it modulo `2^n` -/
theorem oneLab_testBit_mod {x x' : Nat} (h : x % 2 ^ n = x' % 2 ^ n) :
    oneLab uB n F x.testBit = oneLab uB n F x'.testBit :=
  oneLab_congr (fun q hq ↦ by
    have e : ∀ y : Nat, y.testBit q = (y % 2 ^ n).testBit q := fun y ↦ by
      rw [Nat.testBit_mod_two_pow]; simp [hq]
    rw [e x, e x', h])

end Register

/-! ## The encoding -/

section Init

variable {dim : Nat} (aB uB L : Nat)

/-- stage `j`, cell `p` of the encoding -/
noncomputable def initCell (j p : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CCX (aB + j) (uB + p) (uB + p + 2 ^ j)))
    (Com.embedU (BaseUCom.CNOT (uB + p + 2 ^ j) (uB + p)))

/-- the unary encoding of `[aB, aB + L)` into `[uB, uB + 2^L)` -/
noncomputable def unaryInitCom : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X uB))
    (comAsc (fun j ↦ comAsc (fun p ↦ initCell (dim := dim) aB uB j p) (2 ^ j)) L)

/-- the address on `[aB, aB + j)` -/
abbrev uAddr (F : Nat → Bool) (j : Nat) : Nat := addrOf (fun i ↦ aB + i) F j

/-- the register during stage `j`, after `p'` cells -/
def uVal (F : Nat → Bool) (j p' q : Nat) : Bool :=
  if q < p' then (q == uAddr aB F j && !F (aB + j))
  else if q < 2 ^ j then q == uAddr aB F j
  else if q < 2 ^ j + p' then (q - 2 ^ j == uAddr aB F j && F (aB + j))
  else false

/-- a stage's end is the next stage's start -/
theorem uVal_stage (F : Nat → Bool) (j q : Nat) :
    uVal aB F j (2 ^ j) q = uVal aB F (j + 1) 0 q := by
  have hlt := addrOf_lt (fun i ↦ aB + i) F j
  have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
  unfold uVal uAddr
  simp only [addrOf, Nat.not_lt_zero, ite_false]
  rw [hp]
  by_cases h1 : q < 2 ^ j
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
    cases F (aB + j) <;> simp
    omega
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : q < 2 ^ j + 2 ^ j
    · rw [ite_eq_left h2, ite_eq_left h2]
      cases F (aB + j) <;> simp <;> omega
    · rw [ite_eq_right h2, ite_eq_right (show ¬ (q < 2 ^ j + 2 ^ j + 0) by omega), ite_eq_right h2]

theorem uVal_zero {F : Nat → Bool} {j q : Nat} (h : q < 2 ^ j) :
    uVal aB F j 0 q = (q == uAddr aB F j) := by
  unfold uVal; simp [h]

/-- one encoding cell moves the stage on by one -/
theorem uVal_cell (F : Nat → Bool) {j p : Nat} (hp : p < 2 ^ j) (q : Nat) :
    update (update (uVal aB F j p) (p + 2 ^ j)
      (xor (uVal aB F j p (p + 2 ^ j)) (F (aB + j) && uVal aB F j p p))) p
      (xor (uVal aB F j p p) (xor (uVal aB F j p (p + 2 ^ j)) (F (aB + j) && uVal aB F j p p))) q =
      uVal aB F j (p + 1) q := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hlo : uVal aB F j p p = (p == uAddr aB F j) := by unfold uVal; simp [hp]
  have hhi : uVal aB F j p (p + 2 ^ j) = false := by
    unfold uVal; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hlo, hhi]
  unfold update
  by_cases hq : q = p
  · subst hq
    rw [ite_eq_left rfl]
    unfold uVal; rw [ite_eq_left (by omega)]
    cases F (aB + j) <;> cases (q == uAddr aB F j) <;> rfl
  · rw [ite_eq_right hq]
    by_cases hq2 : q = p + 2 ^ j
    · subst hq2
      rw [ite_eq_left rfl]
      unfold uVal
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel]
      cases F (aB + j) <;> cases (p == uAddr aB F j) <;> rfl
    · rw [ite_eq_right hq2]
      unfold uVal
      split_ifs <;> first | rfl | omega

variable {aB uB L}

/-- one encoding cell on a label: the stage moves on by one -/
theorem initCell_lab (hsep : aB + L ≤ uB ∨ uB + 2 ^ L ≤ aB) {j p : Nat} (hj : j < L)
    (hp : p < 2 ^ j) (F : Nat → Bool) :
    cxA (uB + p + 2 ^ j) (uB + p) (ccxA (aB + j) (uB + p) (uB + p + 2 ^ j)
      (oneLab uB (2 ^ L) F (uVal aB F j p))) = oneLab uB (2 ^ L) F (uVal aB F j (p + 1)) := by
  have hpL : p + 2 ^ j < 2 ^ L := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show j + 1 ≤ L by omega)
    rw [pow_succ] at this; omega
  have hjL : 2 ^ j < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hj
  have ha : aB + j < uB ∨ uB + 2 ^ L ≤ aB + j := by omega
  rw [show uB + p + 2 ^ j = uB + (p + 2 ^ j) by omega]
  unfold cxA ccxA
  rw [oneLab_off ha, oneLab_in (by omega : p < 2 ^ L), oneLab_in hpL, oneLab_upd hpL,
    oneLab_in hpL, update_eq, oneLab_in (by omega : p < 2 ^ L), update_neq _ _ _ _ (by omega),
    oneLab_upd (by omega : p < 2 ^ L)]
  exact oneLab_congr (fun q _ ↦ uVal_cell aB F hp q)

variable {dim : Nat}

theorem initStage_pair (hsep : aB + L ≤ uB ∨ uB + 2 ^ L ≤ aB) (ha : aB + L ≤ dim)
    (hu : uB + 2 ^ L ≤ dim) {j : Nat} (hj : j < L) (F G : Nat → Bool) :
    ∀ m, m ≤ 2 ^ j →
      c_eval (comAsc (fun p ↦ initCell (dim := dim) aB uB j p) m)
          (outerOf dim (oneLab uB (2 ^ L) F (uVal aB F j 0))
          (oneLab uB (2 ^ L) G (uVal aB G j 0))) =
        outerOf dim (oneLab uB (2 ^ L) F (uVal aB F j m)) (oneLab uB (2 ^ L) G (uVal aB G j m))
  | 0, _ => c_eval_skip _
  | m + 1, hm => by
      have hjL : 2 ^ j < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hj
      have hpL : m + 2 ^ j < 2 ^ L := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show j + 1 ≤ L by omega)
        rw [pow_succ] at this; omega
      show c_eval (initCell aB uB j m) (c_eval (comAsc _ m) _) = _
      rw [initStage_pair hsep ha hu hj F G m (by omega)]
      simp only [initCell, c_eval_useq]
      rw [embedU_CCX_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega),
        embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
      exact congrArg₂ (outerOf dim) (initCell_lab hsep hj (by omega) F)
        (initCell_lab hsep hj (by omega) G)

/-- **the unary encoding on a pair of labels** with clear registers: each register is one-hot
at its label's address -/
theorem unaryInit_pair (hsep : aB + L ≤ uB ∨ uB + 2 ^ L ≤ aB) (ha : aB + L ≤ dim)
    (hu : uB + 2 ^ L ≤ dim) (F G : Nat → Bool) (hF : ∀ q, q < 2 ^ L → F (uB + q) = false)
    (hG : ∀ q, q < 2 ^ L → G (uB + q) = false) :
    c_eval (unaryInitCom (dim := dim) aB uB L) (outerOf dim F G) =
      outerOf dim (oneLab uB (2 ^ L) F (uVal aB F L 0)) (oneLab uB (2 ^ L) G (uVal aB G L 0)) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hstart : ∀ H : Nat → Bool, (∀ q, q < 2 ^ L → H (uB + q) = false) →
      update H uB (!H uB) = oneLab uB (2 ^ L) H (uVal aB H 0 0) := fun H hH ↦ by
    funext w
    unfold update oneLab
    by_cases hw : w = uB
    · subst hw
      rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self, uVal_zero aB (by norm_num)]
      have := hH 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this]; rfl
    · rw [ite_eq_right hw]
      split_ifs with h
      · obtain ⟨q, rfl⟩ : ∃ q, w = uB + q := ⟨w - uB, by omega⟩
        rw [hH q (by omega), Nat.add_sub_cancel_left]
        unfold uVal
        rw [ite_eq_right (by omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
      · rfl
  have hstages : ∀ m, m ≤ L →
      c_eval (comAsc (fun j ↦ comAsc (fun p ↦ initCell (dim := dim) aB uB j p) (2 ^ j)) m)
          (outerOf dim (oneLab uB (2 ^ L) F (uVal aB F 0 0))
          (oneLab uB (2 ^ L) G (uVal aB G 0 0))) =
        outerOf dim (oneLab uB (2 ^ L) F (uVal aB F m 0))
          (oneLab uB (2 ^ L) G (uVal aB G m 0)) := by
    intro m
    induction m with
    | zero => intro _; exact c_eval_skip _
    | succ m ih =>
        intro hm
        show c_eval (comAsc _ (2 ^ m)) (c_eval (comAsc _ m) _) = _
        rw [ih (by omega), initStage_pair hsep ha hu (by omega) F G (2 ^ m) le_rfl]
        congr 1 <;> exact oneLab_congr (fun q _ ↦ uVal_stage aB _ m q)
  simp only [unaryInitCom, c_eval_useq]
  rw [embedU_X_pair dim uB (by omega), one_smul, hstart F hF, hstart G hG]
  exact hstages L le_rfl

#verify_clean unaryInit_pair

end Init

/-! ## The release -/

section Deinit

variable {dim : Nat} (aB uB L cb : Nat)

/-- the record of release cell `p` of stage `jj` (stage `jj` undoes encoding stage `L - 1 - jj`) -/
def dRec (jj p : Nat) : Nat := cb + (2 ^ jj - 1) * 2 ^ (L - jj) + p

/-- release cell `p` of stage `jj` -/
noncomputable def deinitCell (jj p : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (uB + p + 2 ^ (L - 1 - jj)) (uB + p)))
    (relCell (czCom dim (aB + (L - 1 - jj)) (uB + p)) (uB + p + 2 ^ (L - 1 - jj)) (dRec L cb jj p))

/-- the measured release of the unary register -/
noncomputable def unaryDeinitCom : BaseCom dim :=
  Com.useq (comAsc (fun jj ↦ comAsc (fun p ↦ deinitCell (dim := dim) aB uB L cb jj p)
    (2 ^ (L - 1 - jj))) L) (Com.embedU (BaseUCom.X uB))

/-- its records, stage by stage -/
def deinitRecs (k : Nat) : List Nat :=
  (List.range k).flatMap (fun jj ↦ (List.range (2 ^ (L - 1 - jj))).map (dRec L cb jj))

/-- the register during release stage `m`, after `p'` cells -/
def dVal (F : Nat → Bool) (m p' q : Nat) : Bool :=
  if q < p' then q == uAddr aB F m
  else if q < 2 ^ m then (q == uAddr aB F m && !F (aB + m))
  else if q < 2 ^ m + p' then false
  else if q < 2 ^ m + 2 ^ m then (q - 2 ^ m == uAddr aB F m && F (aB + m))
  else false

theorem dVal_start (F : Nat → Bool) (m q : Nat) : dVal aB F m 0 q = uVal aB F (m + 1) 0 q := by
  rw [← uVal_stage]
  unfold dVal uVal
  split_ifs <;> first | rfl | omega

theorem dVal_end (F : Nat → Bool) (m q : Nat) : dVal aB F m (2 ^ m) q = uVal aB F m 0 q := by
  unfold dVal uVal
  split_ifs <;> first | rfl | omega

/-- one release cell moves the stage on by one -/
theorem dVal_cell (F : Nat → Bool) {m p : Nat} (hp : p < 2 ^ m) (q : Nat) :
    update (update (dVal aB F m p) p (xor (dVal aB F m p p) (dVal aB F m p (p + 2 ^ m))))
      (p + 2 ^ m) false q = dVal aB F m (p + 1) q := by
  have hlo : dVal aB F m p p = (p == uAddr aB F m && !F (aB + m)) := by
    unfold dVal; rw [ite_eq_right (by omega), ite_eq_left hp]
  have hhi : dVal aB F m p (p + 2 ^ m) = (p == uAddr aB F m && F (aB + m)) := by
    unfold dVal
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel]
  rw [hlo, hhi]
  unfold update
  by_cases hq2 : q = p + 2 ^ m
  · subst hq2
    rw [ite_eq_left rfl]
    unfold dVal
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right hq2]
    by_cases hq : q = p
    · subst hq
      rw [ite_eq_left rfl]
      unfold dVal
      rw [ite_eq_left (by omega)]
      cases F (aB + m) <;> cases (q == uAddr aB F m) <;> rfl
    · rw [ite_eq_right hq]
      unfold dVal
      split_ifs <;> first | rfl | omega

theorem dRec_eq {jj p : Nat} (hjj : jj ≤ L) :
    dRec L cb jj p = cb + (2 ^ L - 2 ^ (L - jj)) + p := by
  unfold dRec
  congr 2
  rw [Nat.sub_mul, one_mul, ← pow_add, Nat.add_sub_cancel' hjj]

/-- release records come in increasing order -/
theorem dRec_lt {jj p jj' p' : Nat} (hjj : jj < L) (hp' : p' < 2 ^ (L - 1 - jj'))
    (h : jj' < jj ∨ (jj' = jj ∧ p' < p)) : dRec L cb jj' p' < dRec L cb jj p := by
  have hjj' : jj' < L := by omega
  rw [dRec_eq L cb (by omega), dRec_eq L cb (by omega)]
  rcases h with h | ⟨rfl, h⟩
  · have h2 : 2 ^ (L - jj') = 2 * 2 ^ (L - 1 - jj') := by
      rw [← pow_succ']; congr 1; omega
    have h4 : 2 ^ (L - jj') ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ (L - jj) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : 2 ^ (L - jj) ≤ 2 ^ (L - 1 - jj') := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · omega

variable {aB uB L cb}

/-- the band the records lie in -/
theorem dRec_lt_band {jj p : Nat} (hjj : jj < L) (hp : p < 2 ^ (L - 1 - jj)) :
    cb ≤ dRec L cb jj p ∧ dRec L cb jj p < cb + 2 ^ L := by
  rw [dRec_eq L cb (by omega)]
  have h1 : 2 ^ (L - jj) = 2 * 2 ^ (L - 1 - jj) := by rw [← pow_succ']; congr 1; omega
  have h2 : 2 ^ (L - jj) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor <;> omega

/-- the release geometry: the address bits, the register and the records apart, below `dim` -/
structure UGeom (dim aB uB L cb : Nat) : Prop where
  ha : aB + L ≤ dim
  hu : uB + 2 ^ L ≤ dim
  hr : cb + 2 ^ L ≤ dim
  au : aB + L ≤ uB ∨ uB + 2 ^ L ≤ aB
  ar : aB + L ≤ cb ∨ cb + 2 ^ L ≤ aB
  ur : uB + 2 ^ L ≤ cb ∨ cb + 2 ^ L ≤ uB

/-- one release cell on a label: the stage moves on by one, the record becomes a fair bit -/
theorem deinitCell_pair (Ug : UGeom dim aB uB L cb) {jj p : Nat} (hjj : jj < L)
    (hp : p < 2 ^ (L - 1 - jj)) (F G : Nat → Bool) (hFr : F (dRec L cb jj p) = false)
    (hGr : G (dRec L cb jj p) = false) :
    c_eval (deinitCell (dim := dim) aB uB L cb jj p)
        (outerOf dim (oneLab uB (2 ^ L) F (dVal aB F (L - 1 - jj) p))
          (oneLab uB (2 ^ L) G (dVal aB G (L - 1 - jj) p))) =
      (1 / 2 : ℂ) • mix dim [dRec L cb jj p]
        (outerOf dim (oneLab uB (2 ^ L) F (dVal aB F (L - 1 - jj) (p + 1)))
          (oneLab uB (2 ^ L) G (dVal aB G (L - 1 - jj) (p + 1)))) := by
  obtain ⟨m, hm⟩ : ∃ m, m = L - 1 - jj := ⟨_, rfl⟩
  rw [← hm] at hp ⊢
  have ⟨ha, hu, hr, hau, har, hur⟩ := Ug
  have hmL : 2 ^ (m + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpm : p + 2 ^ m < 2 ^ L := by rw [pow_succ] at hmL; omega
  have hb := dRec_lt_band (cb := cb) hjj (show p < 2 ^ (L - 1 - jj) by rw [← hm]; exact hp)
  have hlab : ∀ H : Nat → Bool, H (dRec L cb jj p) = false →
      (cxA (uB + p + 2 ^ m) (uB + p) (oneLab uB (2 ^ L) H (dVal aB H m p))) (uB + p + 2 ^ m) =
        ((cxA (uB + p + 2 ^ m) (uB + p) (oneLab uB (2 ^ L) H (dVal aB H m p))) (aB + m) &&
          (cxA (uB + p + 2 ^ m) (uB + p) (oneLab uB (2 ^ L) H (dVal aB H m p))) (uB + p)) ∧
      (cxA (uB + p + 2 ^ m) (uB + p) (oneLab uB (2 ^ L) H (dVal aB H m p))) (dRec L cb jj p) =
        false ∧
      update (cxA (uB + p + 2 ^ m) (uB + p) (oneLab uB (2 ^ L) H (dVal aB H m p)))
        (uB + p + 2 ^ m) false = oneLab uB (2 ^ L) H (dVal aB H m (p + 1)) := by
    intro H hHr
    rw [show uB + p + 2 ^ m = uB + (p + 2 ^ m) by omega]
    unfold cxA
    rw [oneLab_in (by omega : p < 2 ^ L), oneLab_in hpm, oneLab_upd (by omega : p < 2 ^ L),
      oneLab_in hpm, update_neq _ _ _ _ (by omega), oneLab_off (by omega : aB + m < uB ∨
        uB + 2 ^ L ≤ aB + m), oneLab_in (by omega : p < 2 ^ L), update_eq,
      oneLab_off (by omega : dRec L cb jj p < uB ∨ uB + 2 ^ L ≤ dRec L cb jj p), hHr,
      oneLab_upd hpm]
    refine ⟨?_, rfl, oneLab_congr (fun q _ ↦ dVal_cell aB H hp q)⟩
    unfold dVal
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel, ite_eq_right (by omega), ite_eq_left hp]
    cases H (aB + m) <;> cases (p == uAddr aB H m) <;> rfl
  obtain ⟨hF1, hF2, hF3⟩ := hlab F hFr
  obtain ⟨hG1, hG2, hG3⟩ := hlab G hGr
  simp only [deinitCell, c_eval_useq]
  rw [← hm, embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  change c_eval _ (outerOf dim (cxA (uB + p + 2 ^ m) (uB + p) (oneLab uB (2 ^ L) F (dVal aB F m p)))
    (cxA (uB + p + 2 ^ m) (uB + p) (oneLab uB (2 ^ L) G (dVal aB G m p)))) = _
  rw [relCZ_pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) _ _ hF2 hG2 hF1 hG1, hF3, hG3]

theorem deinitCell_xcov (Ug : UGeom dim aB uB L cb) {jj p w : Nat} (hjj : jj < L)
    (hp : p < 2 ^ (L - 1 - jj)) (hw : w < dim) (hwa : w < aB ∨ aB + L ≤ w)
    (hwu : w < uB ∨ uB + 2 ^ L ≤ w) (hwr : w ≠ dRec L cb jj p) :
    XCov dim w (deinitCell (dim := dim) aB uB L cb jj p) := by
  have ⟨ha, hu, hr, hau, har, hur⟩ := Ug
  have hmL : 2 ^ (L - 1 - jj + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpm : p + 2 ^ (L - 1 - jj) < 2 ^ L := by rw [pow_succ] at hmL; omega
  exact XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega)
    (by omega)) (XCov_relCell (XCov_czCom hw (by omega) (by omega) (by omega) (by omega)
      (by omega)) (by omega) hwr)

/-- a release stage: `2^m` cells, `m = L - 1 - jj` -/
theorem deinitStage_pair (Ug : UGeom dim aB uB L cb) {jj : Nat} (hjj : jj < L)
    (F G : Nat → Bool) (hFr : ∀ p, p < 2 ^ (L - 1 - jj) → F (dRec L cb jj p) = false)
    (hGr : ∀ p, p < 2 ^ (L - 1 - jj) → G (dRec L cb jj p) = false) :
    ∀ p', p' ≤ 2 ^ (L - 1 - jj) →
      c_eval (comAsc (fun p ↦ deinitCell (dim := dim) aB uB L cb jj p) p')
          (outerOf dim (oneLab uB (2 ^ L) F (dVal aB F (L - 1 - jj) 0))
            (oneLab uB (2 ^ L) G (dVal aB G (L - 1 - jj) 0))) =
        (1 / 2 : ℂ) ^ p' • mix dim ((List.range p').map (dRec L cb jj))
          (outerOf dim (oneLab uB (2 ^ L) F (dVal aB F (L - 1 - jj) p'))
            (oneLab uB (2 ^ L) G (dVal aB G (L - 1 - jj) p')))
  | 0, _ => by
      rw [pow_zero, one_smul, List.range_zero, List.map_nil, mix_nil]
      exact c_eval_skip _
  | p' + 1, hp' => by
      show c_eval (deinitCell aB uB L cb jj p') (c_eval (comAsc _ p') _) = _
      rw [deinitStage_pair Ug hjj F G hFr hGr p' (by omega), c_eval_smul,
        cEval_mix dim _ _ _ _ (fun w hw ↦ ?_)
          (deinitCell_pair Ug hjj (by omega) F G (hFr p' (by omega)) (hGr p' (by omega))),
        mix_smul, smul_smul, ← pow_succ, List.range_succ, List.map_append, List.map_singleton,
        mix_append]
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      have hk' := List.mem_range.mp hk
      have ⟨ha, hu, hr, hau, har, hur⟩ := Ug
      have hb := dRec_lt_band (cb := cb) hjj (show k < 2 ^ (L - 1 - jj) by omega)
      exact deinitCell_xcov Ug hjj (by omega) (by omega) (by omega) (by omega)
        (Nat.ne_of_lt (dRec_lt L cb hjj (by omega) (Or.inr ⟨rfl, hk'⟩)))

theorem deinitRecs_succ (k : Nat) :
    deinitRecs L cb (k + 1) = deinitRecs L cb k ++ (List.range (2 ^ (L - 1 - k))).map
    (dRec L cb k) := by
  simp only [deinitRecs, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem mem_deinitRecs {k w : Nat} (h : w ∈ deinitRecs L cb k) :
    ∃ jj p, jj < k ∧ p < 2 ^ (L - 1 - jj) ∧ w = dRec L cb jj p := by
  simp only [deinitRecs, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨jj, hjj, p, hp, rfl⟩ := h
  exact ⟨jj, p, hjj, hp, rfl⟩

/-- the release's `2^L - 1` records lie in `[cb, cb + 2^L - 1)` -/
theorem mem_deinitRecs_band {w : Nat} (h : w ∈ deinitRecs L cb L) :
    cb ≤ w ∧ w + 1 < cb + 2 ^ L := by
  obtain ⟨jj, p, hjj, hp, rfl⟩ := mem_deinitRecs h
  rw [dRec_eq L cb (by omega)]
  have h1 : 2 ^ (L - jj) = 2 * 2 ^ (L - 1 - jj) := by rw [← pow_succ']; congr 1; omega
  have h2 : 2 ^ (L - jj) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ 2 ^ (L - 1 - jj) := Nat.one_le_two_pow
  constructor <;> omega

/-- **the measured release of the unary register, on a pair of labels**: each register,
one-hot at its label's address, is cleared, and the `2^L - 1` records are a uniform mixture -/
theorem unaryDeinit_pair (Ug : UGeom dim aB uB L cb) (F G : Nat → Bool)
    (hFu : ∀ q, q < 2 ^ L → F (uB + q) = false) (hGu : ∀ q, q < 2 ^ L → G (uB + q) = false)
    (hFr : ∀ w ∈ deinitRecs L cb L, F w = false) (hGr : ∀ w ∈ deinitRecs L cb L, G w = false) :
    c_eval (unaryDeinitCom (dim := dim) aB uB L cb)
        (outerOf dim (oneLab uB (2 ^ L) F (uVal aB F L 0)) (oneLab uB (2 ^ L) G (uVal aB G L 0))) =
      (1 / 2 : ℂ) ^ (deinitRecs L cb L).length • mix dim (deinitRecs L cb L) (outerOf dim F G) := by
  have ⟨ha, hu, hr, hau, har, hur⟩ := Ug
  have hst : ∀ k, k ≤ L →
      c_eval (comAsc (fun jj ↦ comAsc (fun p ↦ deinitCell (dim := dim) aB uB L cb jj p)
          (2 ^ (L - 1 - jj))) k)
        (outerOf dim (oneLab uB (2 ^ L) F (uVal aB F L 0)) (oneLab uB (2 ^ L) G (uVal aB G L 0))) =
        (1 / 2 : ℂ) ^ (deinitRecs L cb k).length • mix dim (deinitRecs L cb k)
          (outerOf dim (oneLab uB (2 ^ L) F (uVal aB F (L - k) 0))
            (oneLab uB (2 ^ L) G (uVal aB G (L - k) 0))) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [show deinitRecs L cb 0 = [] from rfl, List.length_nil, pow_zero, one_smul, mix_nil,
          Nat.sub_zero]
        exact c_eval_skip _
    | succ k ih =>
        intro hk
        have hm : L - k = L - 1 - k + 1 := by omega
        have hsF : oneLab uB (2 ^ L) F (uVal aB F (L - k) 0) =
            oneLab uB (2 ^ L) F (dVal aB F (L - 1 - k) 0) :=
          oneLab_congr (fun q _ ↦ by rw [hm, dVal_start])
        have hsG : oneLab uB (2 ^ L) G (uVal aB G (L - k) 0) =
            oneLab uB (2 ^ L) G (dVal aB G (L - 1 - k) 0) :=
          oneLab_congr (fun q _ ↦ by rw [hm, dVal_start])
        have heF : oneLab uB (2 ^ L) F (dVal aB F (L - 1 - k) (2 ^ (L - 1 - k))) =
            oneLab uB (2 ^ L) F (uVal aB F (L - (k + 1)) 0) :=
          oneLab_congr (fun q _ ↦ by rw [dVal_end, show L - 1 - k = L - (k + 1) by omega])
        have heG : oneLab uB (2 ^ L) G (dVal aB G (L - 1 - k) (2 ^ (L - 1 - k))) =
            oneLab uB (2 ^ L) G (uVal aB G (L - (k + 1)) 0) :=
          oneLab_congr (fun q _ ↦ by rw [dVal_end, show L - 1 - k = L - (k + 1) by omega])
        have hrecF : ∀ p, p < 2 ^ (L - 1 - k) → F (dRec L cb k p) = false := fun p hp ↦
          hFr _ (by
            simp only [deinitRecs, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨k, by omega, p, hp, rfl⟩)
        have hrecG : ∀ p, p < 2 ^ (L - 1 - k) → G (dRec L cb k p) = false := fun p hp ↦
          hGr _ (by
            simp only [deinitRecs, List.mem_flatMap, List.mem_range, List.mem_map]
            exact ⟨k, by omega, p, hp, rfl⟩)
        show c_eval (comAsc _ (2 ^ (L - 1 - k))) (c_eval (comAsc _ k) _) = _
        rw [ih (by omega), c_eval_smul, hsF, hsG,
          cEval_mix dim _ _ _ _ (fun w hw ↦ ?_)
            (deinitStage_pair Ug (by omega) F G hrecF hrecG (2 ^ (L - 1 - k)) le_rfl),
          heF, heG, mix_smul, smul_smul, ← pow_add, deinitRecs_succ, mix_append, List.length_append,
          List.length_map, List.length_range]
        obtain ⟨jj, p, hjj, hp, rfl⟩ := mem_deinitRecs hw
        have hb := dRec_lt_band (cb := cb) (show jj < L by omega) hp
        exact XCov_comAsc _ _ (fun p' hp' ↦ deinitCell_xcov Ug (by omega) hp' (by omega) (by omega)
          (by omega) (Nat.ne_of_lt (dRec_lt L cb (by omega) hp (Or.inl hjj))))
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hend : ∀ H : Nat → Bool, (∀ q, q < 2 ^ L → H (uB + q) = false) →
      update (oneLab uB (2 ^ L) H (uVal aB H 0 0)) uB (!(oneLab uB (2 ^ L) H (uVal aB H 0 0)) uB) =
        H := fun H hH ↦ by
    funext w
    unfold update oneLab
    by_cases hw : w = uB
    · subst hw
      rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self, uVal_zero aB (by norm_num)]
      have := hH 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this]; rfl
    · rw [ite_eq_right hw]
      split_ifs with h
      · obtain ⟨q, rfl⟩ : ∃ q, w = uB + q := ⟨w - uB, by omega⟩
        rw [hH q (by omega), Nat.add_sub_cancel_left]
        unfold uVal
        rw [ite_eq_right (by omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
      · rfl
  simp only [unaryDeinitCom, c_eval_useq]
  rw [hst L le_rfl, Nat.sub_self, c_eval_smul,
    cEval_mix dim _ _ _ _ (fun w hw ↦ ?_) (by rw [embedU_X_pair dim uB (by omega), one_smul]),
    hend F hFu, hend G hGu]
  obtain ⟨jj, p, hjj, hp, rfl⟩ := mem_deinitRecs hw
  have hb := dRec_lt_band (cb := cb) hjj hp
  exact XCov_X dim _ uB (by omega)

end Deinit

#verify_clean unaryDeinit_pair

end FormalRV.Audit.Shared.UnaryQROM
