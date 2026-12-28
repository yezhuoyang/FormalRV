import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwEncValue
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunwayRow
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwCount
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.InsertRunways

/-!
# `geInsertRunways` from its `geInsertRunway` rows

This module proves the row of `geInsertRunways` from its per-runway `geInsertRunway` rows only.
After `k` insertions the register holds the partial encoding `rwPartN … k` of its binary value, in
uniform superposition over the `k` runway digits (`irStateN`, `ir_step`, `ir_loop`). It parses the
gadget (`rwInsAll`), states its row and output column (`irOut`), and proves `ir_parsedCall` and
`ir_rowAction`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.InsertRunways`.
-/

set_option autoImplicit false

/-! ## `geInsertRunways` from its `geInsertRunway` rows only

After `k` insertions the register holds the partial encoding `rwPartN … k` of its binary value,
in uniform superposition over the `k` runway digits. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.SharedGadgets.HoareCoherentPrepRows (amplitudeOver)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
/-! ### Sums -/

theorem hadS_add (m n : Nat) : hadS m * hadS n = hadS (m + n) := by
  unfold hadS; rw [pow_add]

/-! ### Words -/

/-- the admitted input: the register's value area above the value, and the work band, clear -/
def irI0N (bits cm gSep reg add z : Nat) : Nat :=
  setRegN (setRegN z (reg + bits + cm) ((bits + gSep - 1) / gSep * (gSep + cm) - bits - cm) 0)
    add (bits + cm + 1) 0

/-- after `k` insertions with digits `t` -/
def irStateN (bits cm gSep reg add z t k : Nat) : Nat :=
  setRegN (irI0N bits cm gSep reg add z) reg ((bits + gSep - 1) / gSep * (gSep + cm))
    (rwPartN gSep cm ((bits + gSep - 1) / gSep) (getRegN z reg (bits + cm)) t k)

structure IrGeom (dim bits cm gSep reg add : Nat) : Prop where
  hcm : 0 < cm
  hcg : cm < gSep
  hb : 0 < bits
  hreg : reg + (bits + gSep - 1) / gSep * (gSep + cm) ≤ add
  hfit : add + bits + cm + 1 ≤ dim

/-- the ceiling division's two sides -/
theorem pc_bounds {bits gSep : Nat} (hg : 0 < gSep) (hb : 0 < bits) :
    bits ≤ (bits + gSep - 1) / gSep * gSep ∧ ((bits + gSep - 1) / gSep - 1) * gSep < bits ∧
      0 < (bits + gSep - 1) / gSep := by
  have h1 := Nat.div_mul_le_self (bits + gSep - 1) gSep
  have h2 := Nat.lt_div_mul_add (a := bits + gSep - 1) hg
  have hpos : 0 < (bits + gSep - 1) / gSep := Nat.div_pos (by omega) hg
  refine ⟨by omega, ?_, hpos⟩
  rw [Nat.sub_mul, Nat.one_mul]; omega

/-- a write strictly inside a written band merges into it -/
theorem setRegN_nest {z b n V o m Y : Nat} (hom : o + m ≤ n) (hV : V < 2 ^ (o + m))
    (hY : Y < 2 ^ m) :
    setRegN (setRegN z b n V) (b + o) m Y = setRegN z b n (V % 2 ^ o + 2 ^ o * Y) := by
  have hVo : V % 2 ^ o < 2 ^ o := Nat.mod_lt _ (Nat.two_pow_pos o)
  apply Nat.eq_of_testBit_eq; intro q
  simp only [testBit_setRegN]
  by_cases h1 : b + o ≤ q ∧ q < b + o + m
  · rw [ite_eq_left h1, ite_eq_left (by omega), testBit_lo_hi hVo, ite_eq_right (by omega),
      show q - b - o = q - (b + o) by omega]
  rw [ite_eq_right h1]
  by_cases h2 : b ≤ q ∧ q < b + n
  · rw [ite_eq_left h2, ite_eq_left h2, testBit_lo_hi hVo]
    by_cases h3 : q - b < o
    · rw [ite_eq_left h3, Nat.testBit_mod_two_pow, decide_eq_true h3, Bool.true_and]
    · rw [ite_eq_right h3, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hY
        (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by omega) (by omega)))]
  · rw [ite_eq_right h2, ite_eq_right h2]

section IrWords

variable {dim bits cm gSep reg add : Nat} (G : IrGeom dim bits cm gSep reg add)
include G

/-- the input's value area holds exactly the binary value -/
theorem ir_value (z : Nat) :
    getRegN (irI0N bits cm gSep reg add z) reg ((bits + gSep - 1) / gSep * (gSep + cm)) =
      getRegN z reg (bits + cm) := by
  have hb := pc_bounds (by have := G.hcm; have := G.hcg; omega : 0 < gSep) G.hb
  have hreg := G.hreg
  have hPL : (bits + gSep - 1) / gSep * (gSep + cm) =
      (bits + gSep - 1) / gSep * gSep + (bits + gSep - 1) / gSep * cm := by ring
  have hPc : cm ≤ (bits + gSep - 1) / gSep * cm := Nat.le_mul_of_pos_left _ hb.2.2
  apply Nat.eq_of_testBit_eq; intro j
  unfold irI0N
  rw [testBit_getRegN, testBit_getRegN]
  by_cases hj2 : j < (bits + gSep - 1) / gSep * (gSep + cm)
  · rw [decide_eq_true hj2, Bool.true_and, testBit_setRegN,
      ite_eq_right (show ¬(add ≤ reg + j ∧ reg + j < add + (bits + cm + 1)) by omega),
      testBit_setRegN]
    by_cases hj : j < bits + cm
    · rw [ite_eq_right (show ¬(reg + bits + cm ≤ reg + j ∧ reg + j < reg + bits + cm +
        ((bits + gSep - 1) / gSep * (gSep + cm) - bits - cm)) by omega)]
      simp [hj]
    · rw [ite_eq_left (show reg + bits + cm ≤ reg + j ∧ reg + j < reg + bits + cm +
        ((bits + gSep - 1) / gSep * (gSep + cm) - bits - cm) by omega)]
      simp [hj]
  · simp [hj2, show ¬ j < bits + cm by omega]

/-- no insertion yet: the input itself -/
theorem ir_zero (z : Nat) :
    irStateN bits cm gSep reg add z 0 0 = irI0N bits cm gSep reg add z := by
  have hb := pc_bounds (by have := G.hcm; have := G.hcg; omega : 0 < gSep) G.hb
  have hg : getRegN z reg (bits + cm) < 2 ^ ((bits + gSep - 1) / gSep * gSep + cm) :=
    lt_of_lt_of_le (getRegN_lt _ _ _) (Nat.pow_le_pow_right (by omega) (by omega))
  unfold irStateN
  rw [rwPart_zero hg]
  apply setRegN_eq_self
  rw [ir_value G, Nat.mod_eq_of_lt (lt_of_lt_of_le (getRegN_lt _ _ _)
    (Nat.pow_le_pow_right (by omega) (by
      have : (bits + gSep - 1) / gSep * (gSep + cm) =
        (bits + gSep - 1) / gSep * gSep + (bits + gSep - 1) / gSep * cm := by ring
      have : cm ≤ (bits + gSep - 1) / gSep * cm := Nat.le_mul_of_pos_left _ hb.2.2
      omega)))]

end IrWords

section IrStep

variable {dim bits cm gSep reg add : Nat} (G : IrGeom dim bits cm gSep reg add)
include G

/-- the widths of trip `k`, in the encoding's terms -/
theorem ir_widths {k : Nat} (hk : k + 1 < (bits + gSep - 1) / gSep) :
    insW bits cm gSep k = (bits + gSep - 1) / gSep * gSep + cm - (k + 1) * gSep ∧
      k * (gSep + cm) + gSep + insW bits cm gSep k + cm ≤
        (bits + gSep - 1) / gSep * (gSep + cm) ∧
      k * (gSep + cm) + gSep + insW bits cm gSep k =
        k * (gSep + cm) + ((bits + gSep - 1) / gSep * gSep + cm - k * gSep) ∧
      k * gSep ≤ (bits + gSep - 1) / gSep * gSep + cm := by
  set P := (bits + gSep - 1) / gSep with hP
  have e1 : (P - k - 1) * gSep = P * gSep - (k + 1) * gSep := by
    rw [Nat.sub_sub, Nat.sub_mul]
  have e2 : (k + 1) * gSep ≤ P * gSep := Nat.mul_le_mul_right _ (by omega)
  have e3 : (k + 2) * cm ≤ P * cm := Nat.mul_le_mul_right _ (by omega)
  have e4 : k * gSep ≤ P * gSep := Nat.mul_le_mul_right _ (by omega)
  unfold insW
  refine ⟨by rw [e1]; omega, ?_, ?_, by omega⟩
  · rw [e1]
    have : k * (gSep + cm) = k * gSep + k * cm := by ring
    have : (k + 1) * gSep = k * gSep + gSep := by ring
    have : P * (gSep + cm) = P * gSep + P * cm := by ring
    have : (k + 2) * cm = k * cm + 2 * cm := by ring
    omega
  · rw [e1]
    have : (k + 1) * gSep = k * gSep + gSep := by ring
    omega

theorem ir_clean {k t : Nat} (hk : k + 1 < (bits + gSep - 1) / gSep) (z : Nat) :
    insZ0N bits cm gSep k reg add (irStateN bits cm gSep reg add z t k) =
      irStateN bits cm gSep reg add z t k := by
  obtain ⟨hw1, hw2, hw3, hw4⟩ := ir_widths G hk
  have hreg := G.hreg; have hfit := G.hfit
  have hV := rwPart_lt (G := gSep) (cm := cm) (P := (bits + gSep - 1) / gSep)
    (g := getRegN z reg (bits + cm)) (t := t) (k := k) (by omega) hw4
  have hgap : getRegN (irStateN bits cm gSep reg add z t k)
      (insB cm gSep k reg + insW bits cm gSep k) cm = 0 := by
    unfold irStateN insB
    rw [show reg + k * (gSep + cm) + gSep + insW bits cm gSep k =
      reg + (k * (gSep + cm) + gSep + insW bits cm gSep k) by ring,
      getRegN_setRegN_inner (by omega), hw3, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hV, Nat.zero_mod]
  have e1 : setRegN (irStateN bits cm gSep reg add z t k)
      (insB cm gSep k reg + insW bits cm gSep k) cm 0 = irStateN bits cm gSep reg add z t k :=
    setRegN_eq_self (by rw [hgap, Nat.zero_mod])
  have hb := pc_bounds (by have := G.hcm; have := G.hcg; omega : 0 < gSep) G.hb
  have hWb : insW bits cm gSep k ≤ bits + cm := by
    have : ((bits + gSep - 1) / gSep - k - 1) * gSep ≤ ((bits + gSep - 1) / gSep - 1) * gSep :=
      Nat.mul_le_mul_right _ (by omega)
    unfold insW; omega
  have hwork : getRegN (irStateN bits cm gSep reg add z t k) add (insW bits cm gSep k + 1) = 0 := by
    unfold irStateN
    rw [getRegN_setRegN_off (Or.inr hreg)]
    unfold irI0N
    rw [getRegN_setRegN_zero_sub ⟨le_rfl, by omega⟩]
  unfold insZ0N
  rw [e1, setRegN_eq_self (by rw [hwork, Nat.zero_mod])]

theorem ir_step {k t d : Nat} (hk : k + 1 < (bits + gSep - 1) / gSep) (ht : t < 2 ^ (k * cm))
    (hd : d < 2 ^ cm) (z : Nat) :
    insOutN bits cm gSep k reg add (irStateN bits cm gSep reg add z t k) d =
      irStateN bits cm gSep reg add z (t + 2 ^ (k * cm) * d) (k + 1) := by
  obtain ⟨hw1, hw2, hw3, hw4⟩ := ir_widths G hk
  have hV := rwPart_lt (G := gSep) (cm := cm) (P := (bits + gSep - 1) / gSep)
    (g := getRegN z reg (bits + cm)) (t := t) (k := k) (by omega) hw4
  have hkG : (k + 1) * gSep = k * gSep + gSep := by ring
  have hkP : (k + 1) * gSep ≤ (bits + gSep - 1) / gSep * gSep :=
    Nat.mul_le_mul_right _ (by omega)
  have hup : rwPartN gSep cm ((bits + gSep - 1) / gSep) (getRegN z reg (bits + cm)) t k /
      2 ^ (k * (gSep + cm) + gSep) < 2 ^ insW bits cm gSep k := by
    rw [rwPart_high (by omega)]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add]
    exact lt_of_lt_of_le (rwUpper_lt _ _ _ _ _ _) (Nat.pow_le_pow_right (by omega) (by omega))
  have hu : getRegN (irStateN bits cm gSep reg add z t k) (insB cm gSep k reg)
      (insW bits cm gSep k) = rwPartN gSep cm ((bits + gSep - 1) / gSep)
        (getRegN z reg (bits + cm)) t k / 2 ^ (k * (gSep + cm) + gSep) := by
    unfold irStateN insB
    rw [show reg + k * (gSep + cm) + gSep = reg + (k * (gSep + cm) + gSep) by ring,
      getRegN_setRegN_inner (by omega), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hup]
  have hY : d + 2 ^ cm * ((rwPartN gSep cm ((bits + gSep - 1) / gSep)
      (getRegN z reg (bits + cm)) t k / 2 ^ (k * (gSep + cm) + gSep) +
        2 ^ insW bits cm gSep k * d - d) % 2 ^ insW bits cm gSep k) <
      2 ^ (cm + insW bits cm gSep k) := by
    have hx := Nat.mod_lt (rwPartN gSep cm ((bits + gSep - 1) / gSep)
      (getRegN z reg (bits + cm)) t k / 2 ^ (k * (gSep + cm) + gSep) +
        2 ^ insW bits cm gSep k * d - d) (Nat.two_pow_pos (insW bits cm gSep k))
    generalize (rwPartN gSep cm ((bits + gSep - 1) / gSep) (getRegN z reg (bits + cm)) t k /
      2 ^ (k * (gSep + cm) + gSep) + 2 ^ insW bits cm gSep k * d - d) %
        2 ^ insW bits cm gSep k = x at hx ⊢
    generalize insW bits cm gSep k = W at hx ⊢
    rw [pow_add]
    have h1 : 2 ^ cm * x ≤ 2 ^ cm * (2 ^ W - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one] at h1
    have h2 : 2 ^ cm ≤ 2 ^ cm * 2 ^ W := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  unfold insOutN
  rw [ir_clean G hk z, hu]
  unfold irStateN
  rw [show insB cm gSep k reg = reg + (k * (gSep + cm) + gSep) by unfold insB; ring,
    setRegN_nest (by omega) (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by omega) (by omega))) hY,
    rwPart_step hk ht hd, ← hw1]

end IrStep

/-- the insertion loop over the per-runway rows -/
theorem ir_loop {dim bits cm gSep reg add : Nat} (G : IrGeom dim bits cm gSep reg add)
    (Cm : Nat → BaseCom dim)
    (hcells : ∀ k, k + 1 < (bits + gSep - 1) / gSep →
      PairAction (Cm k) (fun w ↦ insZ0N bits cm gSep k reg add w)
        (fun w ↦ hadS cm • ∑ d ∈ Finset.range (2 ^ cm),
          word dim (insOutN bits cm gSep k reg add w d))) :
    ∀ n, n + 1 ≤ (bits + gSep - 1) / gSep →
      PairAction ((List.range n).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
        (fun z ↦ irI0N bits cm gSep reg add z)
        (fun z ↦ hadS (n * cm) • ∑ t ∈ Finset.range (2 ^ (n * cm)),
          word dim (irStateN bits cm gSep reg add z t n)) := by
  have hreg := G.hreg; have hfit := G.hfit
  have hI : ∀ z, z < 2 ^ dim → irI0N bits cm gSep reg add z < 2 ^ dim := fun z hz ↦ by
    unfold irI0N
    have hb := pc_bounds (by have := G.hcm; have := G.hcg; omega : 0 < gSep) G.hb
    have : (bits + gSep - 1) / gSep * (gSep + cm) =
      (bits + gSep - 1) / gSep * gSep + (bits + gSep - 1) / gSep * cm := by ring
    exact setRegN_lt (setRegN_lt hz (by omega)) (by omega)
  have hS : ∀ z t k, z < 2 ^ dim → irStateN bits cm gSep reg add z t k < 2 ^ dim :=
    fun z t k hz ↦ setRegN_lt (hI z hz) (by omega)
  intro n
  induction n with
  | zero =>
    intro _ z z' _ _
    simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, pow_zero, Finset.range_one,
      Finset.sum_singleton, ir_zero G]
    rw [show hadS 0 = 1 by simp [hadS], one_smul, one_smul]
    rfl
  | succ n ih =>
    intro hn
    have h1 : PairAction ((List.range n).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
        (fun z ↦ irI0N bits cm gSep reg add z)
        (fun z ↦ hadS (n * cm) • ∑ t ∈ Finset.range (2 ^ (n * cm)),
          word dim (insZ0N bits cm gSep n reg add (irStateN bits cm gSep reg add z t n))) :=
      (ih (by omega)).congr (fun z _ ↦ by simp only [ir_clean G (show n + 1 < _ by omega)])
    have q := PairAction.seqSum (hadS (n * cm)) (2 ^ (n * cm))
      (fun z t ↦ irStateN bits cm gSep reg add z t n) h1 (hcells n (by omega))
      (fun z t hz _ ↦ hS z t n hz)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine q.congr (fun z _ ↦ ?_)
    rw [show (n + 1) * cm = n * cm + cm by ring, ← hadS_add, ← smul_smul, pow_add,
      ← sum_mixed (fun u ↦ word dim (irStateN bits cm gSep reg add z u (n + 1)))]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun t ht ↦ ?_)
    congr 1
    refine Finset.sum_congr rfl (fun d hd ↦ ?_)
    rw [ir_step G (by omega) (Finset.mem_range.mp ht) (Finset.mem_range.mp hd)]

/-! ### The row -/

qparmspec_def rwInsAll from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geInsertRunways"

def irP : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", ((SExpr.var "regBase").add (.var "bits")).add (.var "cm"),
      ((pieceCountE.mul ((SExpr.var "gSep").add (.var "cm"))).sub (.var "bits")).sub (.var "cm"),
      .lit 0],
    .var "addBase", ((SExpr.var "bits").add (.var "cm")).add (.lit 1), .lit 0]

def irN : SExpr := (pieceCountE.sub (.lit 1)).mul (.var "cm")

def irE : SExpr :=
  .app "setReg" [irP, .var "regBase", pieceCountE.mul ((SExpr.var "gSep").add (.var "cm")),
    .app "rwEnc" [.var "bits", .var "gSep", .var "cm",
      .app "getReg" [.var "z", .var "regBase", (SExpr.var "bits").add (.var "cm")], .var "cc"]]

theorem ir_binders : rwInsAll.binders = [("α", none)] := rfl
theorem ir_assumes : rwInsAll.assumes = some { ket := fullKet irP } := rfl
def irQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body "cc" irN (ampE irN) irE)

theorem ir_ensures : rwInsAll.ensures = some { ket := irQk } := rfl

abbrev irBinds (dim bits cm gSep reg add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cm", cm), ("gSep", gSep), ("regBase", reg), ("addBase", add)]

theorem _root_.FormalRV.Audit.SharedGadgets.Runway.IrLk.bind {cc : Ctx} {bits cm gSep reg add : Nat}
    (h : IrLk cc bits cm gSep reg add)
    (v : String) (hv : v ∉ ["bits", "cm", "gSep", "regBase", "addBase"]) (x : ℂ) :
    IrLk (cc.withVar v x) bits cm gSep reg add := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact ⟨lk_ne _ hv.1 h.bits, lk_ne _ hv.2.1 h.cm, lk_ne _ hv.2.2.1 h.gSep,
    lk_ne _ hv.2.2.2.1 h.reg, lk_ne _ hv.2.2.2.2 h.add⟩

theorem irLk_of {c : Ctx} {dim bits cm gSep reg add : Nat}
    (hc : Binds c (irBinds dim bits cm gSep reg add)) : IrLk c bits cm gSep reg add :=
  ⟨hc.get "bits" bits, hc.get "cm" cm, hc.get "gSep" gSep, hc.get "regBase" reg,
    hc.get "addBase" add⟩

section IrValues

variable {cc : Ctx} {bits cm gSep reg add : Nat} (h : IrLk cc bits cm gSep reg add)
  (hg : 0 < gSep) (hb : 0 < bits)
include h hg hb

theorem irPc_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc pieceCountE = (((bits + gSep - 1) / gSep : Nat) : ℂ) :=
  pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F cc _ _ bits gSep
    (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) hg

theorem irN_value (F : Nat) :
    SExpr.evalF newDefs (F + 2) cc irN = ((((bits + gSep - 1) / gSep - 1) * cm : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (irPc_value h hg hb F) (evalF_lit_any _ _ _ _)
    (pc_bounds hg hb).2.2) (valN_var _ _ _ _ _ h.cm)

theorem irP_value (F : Nat) {z : Nat} (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc irP = (irI0N bits cm gSep reg add z : ℂ) := by
  have hpb := pc_bounds hg hb
  have e1 : (bits + gSep - 1) / gSep * (gSep + cm) =
      (bits + gSep - 1) / gSep * gSep + (bits + gSep - 1) / gSep * cm := by ring
  have e2 : cm ≤ (bits + gSep - 1) / gSep * cm := Nat.le_mul_of_pos_left _ hpb.2.2
  exact setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ _ add (bits + cm + 1) 0
    (setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ z (reg + bits + cm) _ 0
      (valN_var _ _ _ _ _ hz)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.reg)
        (valN_var _ _ _ _ _ h.bits)) (valN_var _ _ _ _ _ h.cm))
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (irPc_value h hg hb F) (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.gSep)
          (valN_var _ _ _ _ _ h.cm))) (valN_var _ _ _ _ _ h.bits) (by omega))
        (valN_var _ _ _ _ _ h.cm) (by omega))
      (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ h.add) (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.cm)) (evalF_lit_any _ _ _ _))
    (evalF_lit_any _ _ _ _)

theorem irE_value (F : Nat) {z t : Nat} (hz : cc.lookupVar "z" = (z : ℂ))
    (ht : cc.lookupVar "cc" = (t : ℂ)) :
    SExpr.evalF newDefs (F + 10) cc irE =
      (irStateN bits cm gSep reg add z t ((bits + gSep - 1) / gSep - 1) : ℂ) := by
  have hpb := pc_bounds hg hb
  unfold irStateN
  rw [rwPart_top hpb.2.2]
  exact setReg_value newDefs new_setReg_lookup (F + 9) cc _ _ _ _ _ reg _ _
    (irP_value h hg hb (F + 5) hz) (valN_var _ _ _ _ _ h.reg)
    (evalF_mul_nat _ _ _ _ _ _ _ (irPc_value h hg hb (F + 7)) (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.cm)))
    (rwEnc_value newDefs new_rwEnc_lookup new_rwPiece_lookup new_rwUpper_lookup new_rwDigit_lookup
      new_pieceCount_lookup new_ceilDiv_lookup (F + 1) cc _ _ _ _ _ bits gSep cm _ t hg
      (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.cm)
      (getReg_value newDefs new_getReg_lookup (F + 7) cc _ _ _ z reg (bits + cm)
        (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.reg)
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.cm)))
      (valN_var _ _ _ _ _ ht))

end IrValues

theorem ir_geom (F : Nat) (c : Ctx) {dim bits cm gSep reg add : Nat}
    (hc : Binds c (irBinds dim bits cm gSep reg add))
    (hr : SProp'.holds newDefs (F + 2) c rwInsAll.requires) : IrGeom dim bits cm gSep reg add := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have h := irLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦
    valN_var newDefs (F + 2) c s x hs
  have vc := v _ _ h.cm
  have vg := v _ _ h.gSep
  have hcm := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc h1
  have hcg := lt_of_holds _ _ _ _ _ _ _ vc vg h2
  have hbp := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ h.bits) h3
  have vpc := irPc_value h (by omega) hbp F
  exact ⟨hcm, hcg, hbp,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.reg)
      (evalF_mul_nat _ _ _ _ _ _ _ vpc (evalF_add_nat _ _ _ _ _ _ _ vg vc))) (v _ _ h.add) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.add) (v _ _ h.bits)) vc) (evalF_lit_any _ _ _ _))
      (v _ _ (hc.get "dim" dim)) h5⟩

theorem ir_req (F : Nat) (c : Ctx) {dim bits cm gSep reg add : Nat}
    (hc : Binds c (irBinds dim bits cm gSep reg add)) (G : IrGeom dim bits cm gSep reg add) :
    SProp'.holds newDefs (F + 2) c rwInsAll.requires := by
  have h := irLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦
    valN_var newDefs (F + 2) c s x hs
  have vc := v _ _ h.cm
  have vg := v _ _ h.gSep
  have vpc := irPc_value h (by have := G.hcm; have := G.hcg; omega) G.hb F
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc G.hcm,
    holds_lt _ _ _ _ _ _ _ vc vg G.hcg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ h.bits) G.hb,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.reg)
      (evalF_mul_nat _ _ _ _ _ _ _ vpc (evalF_add_nat _ _ _ _ _ _ _ vg vc))) (v _ _ h.add) G.hreg,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.add) (v _ _ h.bits)) vc) (evalF_lit_any _ _ _ _))
      (v _ _ (hc.get "dim" dim)) G.hfit⟩

/-- the output column of the row -/
noncomputable def irOut (dim bits cm gSep reg add : Nat) (z : Nat) : Vec dim :=
  hadS (((bits + gSep - 1) / gSep - 1) * cm) •
    ∑ t ∈ Finset.range (2 ^ (((bits + gSep - 1) / gSep - 1) * cm)),
      word dim (irStateN bits cm gSep reg add z t ((bits + gSep - 1) / gSep - 1))

theorem ir_Q (F : Nat) (c : Ctx) {dim bits cm gSep reg add : Nat}
    (hc : Binds c (irBinds dim bits cm gSep reg add)) (g : Nat → ℂ)
    (G : IrGeom dim bits cm gSep reg add) :
    Ket.toVec newDefs (F + 10) (ampCtx c g) dim irQk = outKet dim (irOut dim bits cm gSep reg
        add) g := by
  unfold irQk
  have ha := hc.amp g
  have hgp : 0 < gSep := by have := G.hcm; have := G.hcg; omega
  have hN := fun z ↦ irN_value (irLk_of (hc.word (by simp) g z)) hgp G.hb (F + 8)
  rw [fullKet2_toVec newDefs (F + 10) dim _ "cc" irN (ampE irN) irE _
    (hadS (((bits + gSep - 1) / gSep - 1) * cm))
    (fun z t ↦ irStateN bits cm gSep reg add z t ((bits + gSep - 1) / gSep - 1)) (by decide)
    (ha.get "dim" dim) hN
    (fun z t ↦ ampE_value newDefs _ _ irN _ z (irN_value ((irLk_of (hc.word (by simp) g z)).bind
      "cc" (by simp) _) hgp G.hb (F + 8)) (lk_ne _ (by decide) (wordVar c g z)))
    (fun z t ↦ irE_value ((irLk_of (hc.word (by simp) g z)).bind "cc" (by simp) _) hgp G.hb F
      (lk_ne _ (by decide) (wordVar c g z)) (lookupVar_withVar_shadows _ _ _))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp]; rfl)

theorem ir_Qw (F : Nat) (c : Ctx) {dim bits cm gSep reg add : Nat}
    (hc : Binds c (irBinds dim bits cm gSep reg add)) (g : Nat → ℂ)
    (G : IrGeom dim bits cm gSep reg add) :
    restWires dim (Ket.wires newDefs (F + 10) (ampCtx c g) irQk) = [] := by
  have hN := irN_value (irLk_of (hc.word (by simp) g 0)) (by have := G.hcm; have := G.hcg; omega)
    G.hb (F + 8)
  rw [Nat.cast_zero] at hN
  exact fullKet2_wires newDefs (F + 10) dim _ "cc" _ _ irE _ (by decide) ((hc.amp g).get "dim" dim)
    hN

/-- **`geInsertRunways` from its `geInsertRunway` rows.** -/
theorem ir_parsedCall (F dim bits cm gSep reg add : Nat) (c : Ctx)
    (hc : Binds c (irBinds dim bits cm gSep reg add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 18) env
        (Circ.call "geInsertRunways" [GExpr.lit bits, GExpr.lit cm, GExpr.lit gSep, GExpr.lit reg,
          GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwInsAll newDefs (F + 10) c dim C := by
  have hb : ∀ k, Binds (bindCtx c (insBinds dim bits cm gSep k reg add))
      (insBinds dim bits cm gSep k reg add) := fun k ↦ by simp [Binds, bindCtx, Ctx.lookupVar]
  have hcall := fun k ↦ ins_parsedCall F dim bits cm gSep k reg add _ (hb k) aenv
    (("p", k) :: env) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range ((bits + gSep - 1) / gSep - 1)).foldl (fun a k ↦ Com.useq a (Cm k))
    Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 18) env
        (Circ.call "geInsertRunways" [GExpr.lit bits, GExpr.lit cm, GExpr.lit gSep, GExpr.lit reg,
          GExpr.lit add] MapExpr.idM) =
        unrollAsc (fun s ↦ elabAt geGadgets aenv (F + 16) (("p", 0 + s) :: env)
          (Circ.call "geInsertRunway" [GExpr.lit bits, GExpr.lit cm, GExpr.lit gSep,
            GExpr.lit (0 + s), GExpr.lit reg, GExpr.lit add] MapExpr.idM))
          ((bits + gSep - 1) / gSep - 1 - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro s
    simp only [Nat.zero_add]
    exact hlow s
  · apply block_of_pairActionR rwInsAll newDefs (F + 10) dim c _ irP _
      (fun z ↦ irI0N bits cm gSep reg add z) (irOut dim bits cm gSep reg add)
      ir_binders ir_assumes ir_ensures (hc.get "dim" dim)
      (fun g hr z ↦ by
        have G := ir_geom (F + 8) _ (hc.amp g) hr
        exact irP_value (irLk_of (hc.word (by simp) g z))
          (by have := G.hcm; have := G.hcg; omega) G.hb (F + 6) (wordVar c g z))
      (fun g hr ↦ ir_Q F c hc g (ir_geom (F + 8) _ (hc.amp g) hr))
      (fun g hr ↦ ir_Qw F c hc g (ir_geom (F + 8) _ (hc.amp g) hr))
    intro g hreq
    have G := ir_geom (F + 8) _ (hc.amp g) hreq
    have hpb := pc_bounds (gSep := gSep) (by have := G.hcm; have := G.hcg; omega) G.hb
    exact ir_loop G Cm (fun k hk ↦ ins_rowAction F dim bits cm gSep k reg add _ (hb k)
      ⟨G.hcm, G.hcg, hk, G.hreg, G.hfit⟩ (Cm k) (hrow k)) _ (by omega)

/-- the `geInsertRunways` row's action, read from the row alone -/
theorem ir_rowAction (F dim bits cm gSep reg add : Nat) (c : Ctx)
    (hc : Binds c (irBinds dim bits cm gSep reg add)) (G : IrGeom dim bits cm gSep reg add)
    (C : BaseCom dim) (hrow : Block rwInsAll newDefs (F + 10) c dim C) :
    PairAction C (fun z ↦ irI0N bits cm gSep reg add z) (irOut dim bits cm gSep reg add) :=
  pairAction_of_blockR rwInsAll newDefs (F + 10) dim c C irP _ _ _ ir_binders ir_assumes
    ir_ensures (hc.get "dim" dim)
    (fun g _ z ↦ irP_value (irLk_of (hc.word (by simp) g z))
      (by have := G.hcm; have := G.hcg; omega) G.hb (F + 6) (wordVar c g z))
    (fun g _ ↦ ir_Q F c hc g G) (fun g _ ↦ ir_Qw F c hc g G)
    (fun g ↦ ir_req (F + 8) _ (hc.amp g) G) hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.ir_loop
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.ir_parsedCall
