import FormalRV.Audit.IonQ.Semantic.Failure.Window

/-!
# A point addition's window fails on few triples

`card_not_winOk`: over triples `(A, T, r)` (the accumulator's point, the table's point, the mask),
the window's condition (`Window.WinOk`) fails on at most

    |T|·p·winA + |A|·|T|·winR + p·4·(QD + QM),

* `winA`: the sites read through the points (`E0`, `E1`, `E2`, `E4`, `E9`, `EM` at `B = ±T`,
  `E12`, `E13`, `E14`): at most two points per `x`, three per `y`, and `A` through `B = A + T`;
* `winR`: the sites the mask randomizes (`E5`, `E6`, `EQ` the square-subtract, `E7`), the target
  a shift of the mask modulo `p`;
* `QD`, `QM`: the pairs `(u, v)`, `u ≠ 0`, on which the recorded division or multiplication fails;
  a pair of points per difference of coordinates at most four times (`ED`, `EM`).

The two GCD counts are the only ones not bounded here: the paper bounds them by a Monte Carlo
estimate (arXiv:2609.05625v1, "Approximate in-place multiplication and division").
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Exact (affSum affL affX5 affY2 AffIntOk AffSignOk)
open FormalRV.Audit.IonQ.Compilation.Run
open scoped Classical

/-- The facts of a curve and of a point addition's parameters the sites' counts use. -/
structure WinFacts (P : WinPar) (W : WeierstrassCurve.Affine (ZMod (2 ^ P.nb - P.K))) : Prop where
  a1 : W.a₁ = 0
  a2 : W.a₂ = 0
  a3 : W.a₃ = 0
  two : (2 : ZMod (2 ^ P.nb - P.K)) ≠ 0
  three : (3 : ZMod (2 ^ P.nb - P.K)) ≠ 0
  K1 : 1 ≤ P.K
  Kk : P.K ≤ 2 ^ P.kap
  sq : SqParams P.t P.nb P.kap P.del P.K P.gw P.rr
  dig : (∑ j ∈ Finset.range 5, dSign (P.sg j) * 2 ^ P.t j : ℤ) = P.K
  taun : P.tau ≤ P.nb
  hg : ∀ X < 2 ^ P.nb,
    ChainOk (fun i ↦ hsVal (P.sg i) (P.t i) P.nb P.hw ((X >>> (P.nb / 2) % 2 ^ (P.nb / 2)) ^ 2))
        (fun i H ↦ HsExact (P.sg i) (P.t i) P.nb P.hw ((X >>> (P.nb / 2) % 2 ^ (P.nb / 2)) ^ 2) H)
        5 0 ∧
      ChainOk (fun i ↦ gVal (P.sg i) P.gw P.hw (P.t i)
          (cmH P.sg P.t P.nb P.hw ((X >>> (P.nb / 2) % 2 ^ (P.nb / 2)) ^ 2)))
        (fun i G ↦ GExact (P.sg i) P.gw P.hw (P.t i)
          (cmH P.sg P.t P.nb P.hw ((X >>> (P.nb / 2) % 2 ^ (P.nb / 2)) ^ 2)) G) 5 0 ∧
      cmG P.sg P.t P.nb P.gw P.hw ((X >>> (P.nb / 2) % 2 ^ (P.nb / 2)) ^ 2) < 2 ^ P.gw

/-- A filter by a predicate that implies another is no larger, whatever the instances. -/
theorem card_filter_mono {α : Type*} {s : Finset α} {P Q : α → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ x ∈ s, P x → Q x) : (s.filter P).card ≤ (s.filter Q).card :=
  card_le_card fun x hx ↦ by
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.1 hx.2⟩

/-- The modular subtraction's failing targets with its phase comparison. -/
def betaS (P : WinPar) : Nat := 3 * (P.K * 2 ^ (P.nb - P.kap)) + P.K + 2 ^ (P.nb - P.del)

/-- The negation's failing inputs. -/
def betaN (P : WinPar) : Nat := (P.K - 1) * 2 ^ (P.nb - P.kap) + 2 * 2 ^ (P.nb - P.tau)

/-- The wrap addition's failing sums. -/
def betaA (P : WinPar) : Nat := P.K + P.K * 2 ^ (P.nb - P.kap)

variable {P : WinPar} {W : WeierstrassCurve.Affine (ZMod (2 ^ P.nb - P.K))}

theorem N_le (P : WinPar) : 2 ^ P.nb - P.K ≤ 2 ^ P.nb := Nat.sub_le _ _

/-- **The subtraction and its comparison fail on at most `betaS` reduced targets.** -/
theorem card_not_sub_wrap (F : WinFacts P W) {X : Nat} (hX : X < 2 ^ P.nb) :
    ((range (2 ^ P.nb - P.K)).filter (fun T ↦ ¬ (SubOk P.nb P.kap P.K X T ∧
      wrapOk P.nb P.kap P.del 0 P.K X (complVal P.nb P.kap P.K T)))).card ≤ betaS P := by
  have hk := F.sq.kn
  refine (card_le_card fun T hT ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_not_subOk (X := X) hk F.sq.K2n hX)
    (card_not_wrapOk_compl (X := X) (K := P.K) F.sq.knd (by have := F.sq.dh; omega) (N_le P))))
  · simp only [mem_filter, mem_union, not_and_or] at hT ⊢
    rcases hT with ⟨hT, h | h⟩
    · exact Or.inl ⟨hT, h⟩
    · exact Or.inr ⟨hT, h⟩

/-! ## Facts the remaining sites use -/

theorem addOk_comm {n kap K X T : Nat} : AddOk n kap K X T ↔ AddOk n kap K T X := by
  unfold AddOk; rw [Nat.add_comm]

/-- **The phase comparison is exact when the target's window is `2^(w − del)` below its top**:
a carry then leaves a result whose top `del` bits are below the addend's. -/
theorem wrapOk_of_small {w kap del t K X T : Nat} (hdw : del ≤ w) (hk : kap ≤ t + w - del)
    (hT : T >>> t % 2 ^ w + 2 ^ (w - del) ≤ 2 ^ w) : wrapOk w kap del t K X T := by
  unfold wrapOk wrapCarry wrapCmp
  rw [carryAtB_mod, carryAtB_mod, Nat.mod_eq_of_lt (cmplN_lt _ _)]
  unfold cmplN
  rw [wrapVal_top hdw hk]
  have hxt : X >>> (w - del) % 2 ^ del = X % 2 ^ w / 2 ^ (w - del) := by
    rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add,
      Nat.sub_add_cancel hdw]
  rw [hxt]
  have hD : 0 < 2 ^ (w - del) := by positivity
  have hR : (X % 2 ^ w + T >>> t % 2 ^ w) % 2 ^ w / 2 ^ (w - del) < 2 ^ del := by
    rw [Nat.div_lt_iff_lt_mul hD, ← pow_add, Nat.add_sub_cancel' hdw]
    exact Nat.mod_lt _ (by positivity)
  have hx := Nat.mod_lt X (show 0 < 2 ^ w by positivity)
  have hxt' : X % 2 ^ w / 2 ^ (w - del) < 2 ^ del := by
    rw [Nat.div_lt_iff_lt_mul hD, ← pow_add, Nat.add_sub_cancel' hdw]; exact hx
  generalize X % 2 ^ w = x at *
  generalize T >>> t % 2 ^ w = u at *
  by_cases hc : 2 ^ w ≤ x + u
  · have hR' : (x + u) % 2 ^ w = x + u - 2 ^ w := by
      rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
    rw [hR'] at hR ⊢
    have hle : (x + u - 2 ^ w) / 2 ^ (w - del) + 1 ≤ x / 2 ^ (w - del) := by
      rw [← Nat.add_div_right _ hD]
      exact Nat.div_le_div_right (by omega)
    rw [decide_eq_true hc, decide_eq_true (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)] at hR ⊢
    have hle : x / 2 ^ (w - del) ≤ (x + u) / 2 ^ (w - del) := Nat.div_le_div_right (by omega)
    rw [decide_eq_false hc, decide_eq_false (by omega)]

variable [Fact (2 ^ P.nb - P.K).Prime]

/-- **`x` after the square-subtract**: `r + x_A + 2·x_T − ℓ²`, when the operations before and the
square-subtract are exact. -/
theorem x4_cast (F : WinFacts P W) {qA qT : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)}
    {R : Nat} (hR : R < 2 ^ P.nb - P.K)
    (c1 : SubOk P.nb P.kap P.K qT.1.val qA.1.val) (c2 : SubOk P.nb P.kap P.K qT.2.val qA.2.val)
    (c5 : AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))
    (c6 : AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
      (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))
    (c7 : SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
      (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val)
      (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
        (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) :
    ((squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
      (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val)
      (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
        (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) : ℕ) :
      ZMod (2 ^ P.nb - P.K)) = R + qA.1 + 2 * qT.1 - slopeC qA qT ^ 2 := by
  have hL := affL_eq F.Kk c1 c2
  have hLn : affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val < 2 ^ P.nb := by
    rw [hL]; have := ZMod.val_lt (slopeC qA qT); have := N_le P; omega
  rw [squareSub_zmod F.sq.half F.sq.K2n hLn F.sq.tn F.dig c7, x3_eq F.Kk hR c1 c5 c6,
    ZMod.natCast_zmod_val, hL, ZMod.natCast_zmod_val]

/-- **The second mask's addition sums to `c` or `c + p`**, `c = x_T − x_B` reduced. -/
theorem rn_x4_sum {qA qT : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)}
    {R x4 : Nat} (hR : R < 2 ^ P.nb - P.K) (hx4 : x4 < 2 ^ P.nb - P.K)
    (e4 : (x4 : ZMod (2 ^ P.nb - P.K)) = R + qA.1 + 2 * qT.1 - slopeC qA qT ^ 2) :
    ((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K) + x4 = (qT.1 - (addC qA qT).1).val ∨
      ((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K) + x4 =
        (qT.1 - (addC qA qT).1).val + (2 ^ P.nb - P.K) := by
  have hN := pos_p (nb := P.nb) (K := P.K)
  have hrn := Nat.mod_lt ((2 ^ P.nb - P.K) - R) hN
  have e : (((((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K) + x4 : ℕ) : ZMod (2 ^ P.nb - P.K))) =
      qT.1 - (addC qA qT).1 := by
    rw [Nat.cast_add, rn_cast R hR, e4, addC_xdiff]; ring
  have hv := congrArg ZMod.val e
  rw [ZMod.val_natCast] at hv
  have hm := Nat.mod_add_div (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K) + x4) (2 ^ P.nb - P.K)
  rw [hv] at hm
  have hq : (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K) + x4) / (2 ^ P.nb - P.K) < 2 :=
    Nat.div_lt_of_lt_mul (by omega)
  interval_cases h : (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K) + x4) / (2 ^ P.nb - P.K)
  · left; omega
  · right; omega

/-- **The division's failing inputs**: pairs `(u, v)`, `u ≠ 0`, on which the recorded division is
not exact or leaves a sign. -/
noncomputable def QD (P : WinPar) [Fact (2 ^ P.nb - P.K).Prime] : Nat :=
  ((univ : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K))).filter
    (fun uv ↦ uv.1 ≠ 0 ∧ ¬ DivOk P uv.1.val uv.2.val)).card

/-- **The multiplication's failing inputs**: pairs `(u, l)`, `u ≠ 0`. -/
noncomputable def QM (P : WinPar) [Fact (2 ^ P.nb - P.K).Prime] : Nat :=
  ((univ : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K))).filter
    (fun ul ↦ ul.1 ≠ 0 ∧ ¬ MulOk P ul.1.val ul.2.val)).card

/-- The values of `x_T − x_B` on which the second mask's addition fails. -/
def Bad9 (P : WinPar) (c : Nat) : Prop :=
  c < P.K ∨ (P.K ≤ c ∧ 2 ^ P.kap ≤ (c - P.K) % 2 ^ P.kap + P.K)

theorem card_bad9 (hk : P.kap ≤ P.nb) :
    ((range (2 ^ P.nb - P.K)).filter (Bad9 P)).card ≤ betaA P := by
  have h1 : ((range (2 ^ P.nb - P.K)).filter (fun c ↦ c < P.K)).card ≤ P.K :=
    (card_le_card (t := range P.K) fun c hc ↦ by
      simp only [mem_filter, mem_range] at hc ⊢; exact hc.2).trans (card_range _).le
  have h2 : ((range (2 ^ P.nb - P.K)).filter (fun c ↦ P.K ≤ c ∧
      2 ^ P.kap ≤ (c - P.K) % 2 ^ P.kap + P.K)).card ≤ P.K * 2 ^ (P.nb - P.kap) := by
    refine (card_le_of_inj_window (f := fun c ↦ c - P.K) (M := P.nb) (m := P.kap)
      (B := Ico (2 ^ P.kap - P.K) (2 ^ P.kap)) hk (fun c hc ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans ?_
    · simp only [mem_filter, mem_range, mem_Ico] at hc ⊢
      have hm := Nat.mod_lt (c - P.K) (show 0 < 2 ^ P.kap by positivity)
      have := N_le P
      exact ⟨by omega, by omega, hm⟩
    · simp only [mem_coe, mem_filter, mem_range] at ha hb
      have h' : a - P.K = b - P.K := h
      omega
    · rw [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by omega)
  refine (card_le_card fun c hc ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
  simp only [mem_filter, mem_union, Bad9] at hc ⊢
  rcases hc with ⟨hc, h | h⟩
  · exact Or.inl ⟨hc, h⟩
  · exact Or.inr ⟨hc, h⟩

/-- **The second mask's addition fails only on `Bad9`** of `x_T − x_B`, when the operations before
are exact. -/
theorem bad9_of (F : WinFacts P W) {qA qT : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)}
    {R : Nat} (hR : R < 2 ^ P.nb - P.K)
    (c1 : SubOk P.nb P.kap P.K qT.1.val qA.1.val) (c2 : SubOk P.nb P.kap P.K qT.2.val qA.2.val)
    (c5 : AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))
    (c6 : AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
      (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))
    (c7 : SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
      (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val)
      (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
        (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))
    (c8 : squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
      (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val)
      (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
        (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) < 2 ^ P.nb - P.K)
    (h : ¬ AddOk P.nb P.kap P.K (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K))
      (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
        (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val)
        (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
          (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))) :
    Bad9 P (qT.1 - (addC qA qT).1).val := by
  have e4 := x4_cast F hR c1 c2 c5 c6 c7
  have hs := rn_x4_sum hR c8 e4
  generalize squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr _ _ = x4 at c8 e4 hs h
  have hc := ZMod.val_lt (qT.1 - (addC qA qT).1)
  generalize (qT.1 - (addC qA qT).1).val = c at hs hc ⊢
  have hN := N_le P
  have hK := F.sq.K2n
  unfold AddOk at h
  unfold Bad9
  rcases hs with hs | hs
  · rw [hs] at h
    exfalso
    apply h
    have hlt : ¬ 2 ^ P.nb ≤ c := by omega
    refine ⟨Or.inl hc, ?_⟩
    rw [ite_eq_right hlt, Nat.add_zero]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [hs] at h
    by_cases hcK : c < P.K
    · exact Or.inl hcK
    · refine Or.inr ⟨by omega, ?_⟩
      have h2 : 2 ^ P.nb ≤ c + (2 ^ P.nb - P.K) := by omega
      have e : (c + (2 ^ P.nb - P.K)) % 2 ^ P.nb = c - P.K := by
        rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]; omega
      by_contra hlt
      exact h ⟨Or.inr h2, by rw [ite_eq_left h2, e]; omega⟩

/-- `r ↦ p − r` reduced is injective on `[0, p)`. -/
theorem rn_inj {a b : Nat} (ha : a < 2 ^ P.nb - P.K) (hb : b < 2 ^ P.nb - P.K)
    (h : ((2 ^ P.nb - P.K) - a) % (2 ^ P.nb - P.K) = ((2 ^ P.nb - P.K) - b) % (2 ^ P.nb - P.K)) :
    a = b := by
  have e := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ P.nb - P.K))) h
  simp only [rn_cast a ha, rn_cast b hb, neg_inj] at e
  have := congrArg ZMod.val e
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this

/-- **Through `B`, by `x`**: the points `A`, `x` not `T`'s, with `x_B` meeting `Q`: at most two per
value. -/
theorem card_B_x (F : WinFacts P W) {PA : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K))}
    (hPA : PA ⊆ nsPts W) {qT : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)} (hT : qT ∈ nsPts W)
    (Q : ZMod (2 ^ P.nb - P.K) → Prop) [DecidablePred Q] :
    (PA.filter (fun a ↦ a.1 ≠ qT.1 ∧ Q (addC a qT).1)).card ≤
      2 * ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter Q).card :=
  (card_B_fiber F.a1 F.a2 F.a3 hPA hT (fun qB ↦ Q qB.1)).trans
    (card_x_fiber (nsPts_sub W) Q)

/-- **Through `B`, by `y`**: at most three per value. -/
theorem card_B_y (F : WinFacts P W) {PA : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K))}
    (hPA : PA ⊆ nsPts W) {qT : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)} (hT : qT ∈ nsPts W)
    (Q : ZMod (2 ^ P.nb - P.K) → Prop) [DecidablePred Q] :
    (PA.filter (fun a ↦ a.1 ≠ qT.1 ∧ Q (addC a qT).2)).card ≤
      3 * ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter Q).card :=
  (card_B_fiber F.a1 F.a2 F.a3 hPA hT (fun qB ↦ Q qB.2)).trans
    (card_y_fiber F.a1 F.a2 F.a3 (nsPts_sub W) Q)

/-- A predicate of `c − x` counted on the field is a predicate of the values. -/
theorem card_neg_add (c : ZMod (2 ^ P.nb - P.K)) (Q : Nat → Prop) [DecidablePred Q] :
    ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun x ↦ Q (c - x).val)).card ≤
      ((range (2 ^ P.nb - P.K)).filter Q).card := by
  refine (card_filter_mono (Q := fun x : ZMod (2 ^ P.nb - P.K) ↦ Q ((-1) * x + c).val)
    fun x _ h ↦ by beta_reduce; rwa [neg_one_mul, neg_add_eq_sub]).trans
    ((card_affine_le (fun d ↦ Q d.val) (-1) c (Or.inr rfl)).trans (card_val_le Q))

/-- A predicate of `c + x` counted on the field is a predicate of the values. -/
theorem card_add_left (c : ZMod (2 ^ P.nb - P.K)) (Q : Nat → Prop) [DecidablePred Q] :
    ((univ : Finset (ZMod (2 ^ P.nb - P.K))).filter (fun x ↦ Q (c + x).val)).card ≤
      ((range (2 ^ P.nb - P.K)).filter Q).card := by
  refine (card_filter_mono (Q := fun x : ZMod (2 ^ P.nb - P.K) ↦ Q (1 * x + c).val)
    fun x _ h ↦ by beta_reduce; rwa [one_mul, add_comm]).trans
    ((card_affine_le (fun d ↦ Q d.val) 1 c (Or.inl rfl)).trans (card_val_le Q))

/-- **The window's count per accumulator point**: the sites counted on the accumulator's points,
for each entry and mask. -/
def winA (P : WinPar) : Nat :=
  2 + 2 * betaS P + 3 * betaS P + 2 * 2 ^ (P.nb - P.del) + 2 * betaA P + 2 + 3 * betaS P +
    2 * betaS P + 2 * betaN P

/-- **The window's count per mask**: the sites counted on the masks, for each pair of points. -/
def winR (P : WinPar) : Nat :=
  betaA P + (betaA P + 2 ^ (P.nb - P.del)) + sqBad P.nb P.kap P.del P.K P.rr +
    2 * 2 ^ (P.nb - P.del)

/-! ## The sites counted on the accumulator's points -/

section Points

variable (F : WinFacts P W) (PA PT : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)))
  (hPA : PA ⊆ nsPts W) (hPT : PT ⊆ nsPts W)
include F hPA hPT

theorem card_E0 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E0 P z.1 z.2.1)).card ≤ PT.card * (2 ^ P.nb - P.K) * 2 := by
  refine card_triple_A PA PT _ 2 (fun a b _ ↦ E0 P a b) fun b _ r _ ↦ ?_
  refine (card_filter_mono (Q := fun q : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦ q.1 = b.1)
    fun q _ h ↦ by unfold E0 at h; exact h).trans
    ((card_x_fiber (hPA.trans (nsPts_sub W)) (fun x ↦ x = b.1)).trans
    ((Nat.mul_le_mul_left 2 (Finset.card_le_one.mpr fun a ha c hc ↦ ?_)).trans (le_of_eq rfl)))
  simp only [mem_filter, mem_univ, true_and] at ha hc
  rw [ha, hc]

theorem card_E1 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E1 P z.1 z.2.1)).card ≤ PT.card * (2 ^ P.nb - P.K) * (2 * betaS P) := by
  refine card_triple_A PA PT _ _ (fun a b _ ↦ E1 P a b) fun b hb r _ ↦ ?_
  refine (card_filter_mono (Q := fun q : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦
    ¬ (SubOk P.nb P.kap P.K b.1.val q.1.val ∧ wrapOk P.nb P.kap P.del 0 P.K b.1.val
      (complVal P.nb P.kap P.K q.1.val))) fun q _ h ↦ by unfold E1 at h; exact h).trans
    ((card_x_fiber (hPA.trans (nsPts_sub W)) (fun x ↦ ¬ (SubOk P.nb P.kap P.K b.1.val x.val ∧
    wrapOk P.nb P.kap P.del 0 P.K b.1.val (complVal P.nb P.kap P.K x.val)))).trans ?_)
  refine Nat.mul_le_mul_left _ ((card_val_le (fun n ↦ ¬ (SubOk P.nb P.kap P.K b.1.val n ∧
    wrapOk P.nb P.kap P.del 0 P.K b.1.val (complVal P.nb P.kap P.K n)))).trans
    (card_not_sub_wrap F ?_))
  have := ZMod.val_lt b.1; have := N_le P; omega

theorem card_E2 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E2 P z.1 z.2.1)).card ≤ PT.card * (2 ^ P.nb - P.K) * (3 * betaS P) := by
  refine card_triple_A PA PT _ _ (fun a b _ ↦ E2 P a b) fun b hb r _ ↦ ?_
  refine (card_filter_mono (Q := fun q : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦
    ¬ (SubOk P.nb P.kap P.K b.2.val q.2.val ∧ wrapOk P.nb P.kap P.del 0 P.K b.2.val
      (complVal P.nb P.kap P.K q.2.val))) fun q _ h ↦ by unfold E2 at h; exact h).trans
    ((card_y_fiber F.a1 F.a2 F.a3 (hPA.trans (nsPts_sub W)) (fun y ↦ ¬ (SubOk P.nb P.kap P.K
    b.2.val y.val ∧ wrapOk P.nb P.kap P.del 0 P.K b.2.val (complVal P.nb P.kap P.K y.val)))).trans ?_)
  refine Nat.mul_le_mul_left _ ((card_val_le (fun n ↦ ¬ (SubOk P.nb P.kap P.K b.2.val n ∧
    wrapOk P.nb P.kap P.del 0 P.K b.2.val (complVal P.nb P.kap P.K n)))).trans
    (card_not_sub_wrap F ?_))
  have := ZMod.val_lt b.2; have := N_le P; omega

theorem card_ED :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ ED P z.1 z.2.1)).card ≤ (2 ^ P.nb - P.K) * (4 * QD P) := by
  refine card_triple_AT PA PT _ _ (fun a b ↦ ED P a b) ?_
  refine (card_filter_mono (Q := fun z : (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)) ×
      (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)) ↦
      (z.1.1 - z.2.1, z.1.2 - z.2.2) ∈ (univ : Finset (ZMod (2 ^ P.nb - P.K) ×
        ZMod (2 ^ P.nb - P.K))).filter (fun uv ↦ uv.1 ≠ 0 ∧ ¬ DivOk P uv.1.val uv.2.val))
    fun z _ h ↦ ?_).trans (card_diff_fiber F.a1 F.a2 F.a3 F.two F.three
      (hPA.trans (nsPts_sub W)) (hPT.trans (nsPts_sub W)) _ fun b hb ↦ by
        simp only [mem_filter] at hb; exact hb.2.1)
  obtain ⟨hne, c1, c2, hD⟩ := h
  rw [subVal_eq F.Kk c1, subVal_eq F.Kk c2] at hD
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨sub_ne_zero.mpr hne, hD⟩

theorem card_E4 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E4 P z.1 z.2.1 z.2.2)).card ≤
      PT.card * (2 ^ P.nb - P.K) * (2 * 2 ^ (P.nb - P.del)) := by
  refine card_triple_A PA PT _ _ (fun a b r ↦ E4 P a b r) fun b _ r _ ↦ ?_
  refine (card_filter_mono (Q := fun q : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦
      2 ^ P.nb < (q.1 - b.1).val + 2 ^ (P.nb - P.del)) fun q _ h ↦ ?_).trans
    ((card_x_fiber (hPA.trans (nsPts_sub W))
      (fun x ↦ 2 ^ P.nb < (x - b.1).val + 2 ^ (P.nb - P.del))).trans
      (Nat.mul_le_mul_left 2 ?_))
  · obtain ⟨c1, hs⟩ := h
    rw [subVal_eq F.Kk c1] at hs
    by_contra hlt
    have hv : (q.1 - b.1).val < 2 ^ P.nb := by
      have := ZMod.val_lt (q.1 - b.1); have := N_le P; omega
    have hdl := F.sq.dh
    have hkd := F.sq.knd
    exact hs (wrapOk_of_small (t := 0) (w := P.nb) (by omega) (by omega)
      (by rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hv]; omega))
  · refine (card_filter_mono (Q := fun x : ZMod (2 ^ P.nb - P.K) ↦
        2 ^ P.nb < (1 * x + -b.1).val + 2 ^ (P.nb - P.del)) fun x _ h ↦ by
          beta_reduce; rwa [one_mul, ← sub_eq_add_neg]).trans
      ((card_affine_le (fun d ↦ 2 ^ P.nb < d.val + 2 ^ (P.nb - P.del)) 1 (-b.1)
        (Or.inl rfl)).trans ((card_val_le (fun n ↦ 2 ^ P.nb < n + 2 ^ (P.nb - P.del))).trans ?_))
    refine (card_le_card (t := Ico (2 ^ P.nb - 2 ^ (P.nb - P.del)) (2 ^ P.nb)) fun n hn ↦ ?_).trans
      (by rw [Nat.card_Ico]; generalize 2 ^ P.nb = A; generalize 2 ^ (P.nb - P.del) = B; omega)
    simp only [mem_filter, mem_range, mem_Ico] at hn ⊢
    have := N_le P
    omega

theorem card_E5 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E5 P z.1 z.2.1 z.2.2)).card ≤ PA.card * PT.card * betaA P := by
  refine card_triple_R PA PT _ _ (fun a b r ↦ E5 P a b r) fun a _ b _ ↦ ?_
  refine (card_filter_mono (Q := fun r ↦ ¬ AddOk P.nb P.kap P.K
      (subVal P.nb P.kap P.K b.1.val a.1.val) r) fun r _ h ↦ fun h' ↦ h.2 (addOk_comm.mpr h')).trans
    (card_not_addOk F.sq.kn (complVal_lt F.sq.kn) (N_le P))

theorem card_E6 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E6 P z.1 z.2.1 z.2.2)).card ≤
      PA.card * PT.card * (betaA P + 2 ^ (P.nb - P.del)) := by
  refine card_triple_R PA PT _ _ (fun a b r ↦ E6 P a b r) fun a _ b _ ↦ ?_
  by_cases c1 : SubOk P.nb P.kap P.K b.1.val a.1.val
  · have e1 := subVal_eq F.Kk c1
    have ht3 : 3 * b.1.val % (2 ^ P.nb - P.K) < 2 ^ P.nb := by
      have := Nat.mod_lt (3 * b.1.val) (pos_p (nb := P.nb) (K := P.K)); have := N_le P; omega
    refine (card_filter_mono (Q := fun r ↦ AddOk P.nb P.kap P.K r (a.1 - b.1).val ∧
        ¬ (AddOk P.nb P.kap P.K (3 * b.1.val % (2 ^ P.nb - P.K))
            (wrapVal P.nb P.kap 0 P.K r (a.1 - b.1).val) ∧
          wrapOk P.nb P.kap P.del 0 P.K (3 * b.1.val % (2 ^ P.nb - P.K))
            (wrapVal P.nb P.kap 0 P.K r (a.1 - b.1).val))) fun r _ h ↦ by
        unfold E6 at h; simp only at h ⊢; rw [e1] at h; exact h.2).trans
      ((card_shift_le (fun r ↦ AddOk P.nb P.kap P.K r (a.1 - b.1).val)
        (fun V ↦ ¬ (AddOk P.nb P.kap P.K (3 * b.1.val % (2 ^ P.nb - P.K)) V ∧
          wrapOk P.nb P.kap P.del 0 P.K (3 * b.1.val % (2 ^ P.nb - P.K)) V))
        (fun r ↦ wrapVal P.nb P.kap 0 P.K r (a.1 - b.1).val) (a.1 - b.1)
        (fun r hr h ↦ by simp only; rw [wrap_val_eq hr _ h, ZMod.natCast_zmod_val])
        (fun r hr h ↦ by simp only; rw [wrap_val_eq hr _ h]; exact ZMod.val_lt _)).trans ?_)
    have hw := card_not_wrapOk (w := P.nb) (t := 0) (kap := P.kap) (del := P.del) (K := P.K)
      (X := 3 * b.1.val % (2 ^ P.nb - P.K)) (N := 2 ^ P.nb - P.K)
      (by have := F.sq.dh; omega) (by have := F.sq.knd; omega)
      (by rw [Nat.zero_add]; exact N_le P)
    rw [Nat.zero_add] at hw
    refine (card_le_card fun V hV ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add
      (card_not_addOk F.sq.kn ht3 (N_le P)) hw))
    simp only [mem_filter, mem_union, not_and_or] at hV ⊢
    rcases hV with ⟨hV, h | h⟩
    · exact Or.inl ⟨hV, h⟩
    · exact Or.inr ⟨hV, h⟩
  · refine (card_le_card (t := ∅) fun r hr ↦ ?_).trans (by simp)
    simp only [mem_filter] at hr
    unfold E6 at hr
    exact absurd hr.2.1 c1

theorem card_EQ :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ EQ P z.1 z.2.1 z.2.2)).card ≤
      PA.card * PT.card * sqBad P.nb P.kap P.del P.K P.rr := by
  refine card_triple_R PA PT _ _ (fun a b r ↦ EQ P a b r) fun a _ b _ ↦ ?_
  by_cases hpre : SubOk P.nb P.kap P.K b.1.val a.1.val ∧ SubOk P.nb P.kap P.K b.2.val a.2.val
  · obtain ⟨c1, c2⟩ := hpre
    have hL : affL P.nb P.kap P.K a.1.val a.2.val b.1.val b.2.val < 2 ^ P.nb := by
      rw [affL_eq F.Kk c1 c2]; have := ZMod.val_lt (slopeC a b); have := N_le P; omega
    refine (card_filter_mono (Q := fun r ↦
        (AddOk P.nb P.kap P.K r (subVal P.nb P.kap P.K b.1.val a.1.val) ∧
          AddOk P.nb P.kap P.K (3 * b.1.val % (2 ^ P.nb - P.K))
            (wrapVal P.nb P.kap 0 P.K r (subVal P.nb P.kap P.K b.1.val a.1.val))) ∧
        ¬ (SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
              (affL P.nb P.kap P.K a.1.val a.2.val b.1.val b.2.val)
              (wrapVal P.nb P.kap 0 P.K (3 * b.1.val % (2 ^ P.nb - P.K))
                (wrapVal P.nb P.kap 0 P.K r (subVal P.nb P.kap P.K b.1.val a.1.val))) ∧
            squareSubOk P.sg P.t P.nb P.kap P.del P.K P.gw P.hw P.rr
              (affL P.nb P.kap P.K a.1.val a.2.val b.1.val b.2.val)
              (wrapVal P.nb P.kap 0 P.K (3 * b.1.val % (2 ^ P.nb - P.K))
                (wrapVal P.nb P.kap 0 P.K r (subVal P.nb P.kap P.K b.1.val a.1.val))) ∧
            squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
              (affL P.nb P.kap P.K a.1.val a.2.val b.1.val b.2.val)
              (wrapVal P.nb P.kap 0 P.K (3 * b.1.val % (2 ^ P.nb - P.K))
                (wrapVal P.nb P.kap 0 P.K r (subVal P.nb P.kap P.K b.1.val a.1.val))) <
              2 ^ P.nb - P.K)) fun r _ h ↦ by
        unfold EQ at h; simp only at h ⊢; exact ⟨⟨h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩).trans
      ((card_shift_le (fun r ↦ AddOk P.nb P.kap P.K r (subVal P.nb P.kap P.K b.1.val a.1.val) ∧
          AddOk P.nb P.kap P.K (3 * b.1.val % (2 ^ P.nb - P.K))
            (wrapVal P.nb P.kap 0 P.K r (subVal P.nb P.kap P.K b.1.val a.1.val)))
        (fun V ↦ ¬ (SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
              (affL P.nb P.kap P.K a.1.val a.2.val b.1.val b.2.val) V ∧
            squareSubOk P.sg P.t P.nb P.kap P.del P.K P.gw P.hw P.rr
              (affL P.nb P.kap P.K a.1.val a.2.val b.1.val b.2.val) V ∧
            squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr
              (affL P.nb P.kap P.K a.1.val a.2.val b.1.val b.2.val) V < 2 ^ P.nb - P.K))
        (fun r ↦ wrapVal P.nb P.kap 0 P.K (3 * b.1.val % (2 ^ P.nb - P.K))
          (wrapVal P.nb P.kap 0 P.K r (subVal P.nb P.kap P.K b.1.val a.1.val))) (a.1 + 2 * b.1)
        (fun r hr h ↦ by
          simp only; rw [x3_eq F.Kk hr c1 h.1 h.2, ZMod.natCast_zmod_val]; ring)
        (fun r hr h ↦ by simp only; rw [x3_eq F.Kk hr c1 h.1 h.2]; exact ZMod.val_lt _)).trans
        (card_not_squareSub F.sq (F.hg _ hL)))
  · refine (card_le_card (t := ∅) fun r hr ↦ ?_).trans (by simp)
    simp only [mem_filter] at hr
    unfold EQ at hr
    exact absurd ⟨hr.2.1, hr.2.2.1⟩ hpre

theorem card_E9 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E9 P z.1 z.2.1 z.2.2)).card ≤ PT.card * (2 ^ P.nb - P.K) * (2 * betaA P) := by
  refine card_triple_A PA PT _ _ (fun a b r ↦ E9 P a b r) fun b hb r hr ↦ ?_
  refine (card_filter_mono (Q := fun a : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦
      a.1 ≠ b.1 ∧ (fun x ↦ Bad9 P (b.1 - x).val) (addC a b).1) fun a _ h ↦ ?_).trans
    ((card_B_x F hPA (hPT hb) (fun x ↦ Bad9 P (b.1 - x).val)).trans
      (Nat.mul_le_mul_left 2 ((card_neg_add b.1 (Bad9 P)).trans (card_bad9 F.sq.kn))))
  unfold E9 at h
  simp only at h ⊢
  obtain ⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, h9⟩ := h
  exact ⟨hne, bad9_of F hr c1 c2 c5 c6 c7 c8 h9⟩

theorem card_E7 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E7 P z.1 z.2.1 z.2.2)).card ≤ PA.card * PT.card * (2 * 2 ^ (P.nb - P.del)) := by
  refine card_triple_R PA PT _ _ (fun a b r ↦ E7 P a b r) fun a _ b _ ↦ ?_
  have hdel := F.sq.dh
  have hN := N_le P
  set c := (b.1 - (addC a b).1).val with hc
  set V7 : Finset Nat := {c % 2 ^ P.nb / 2 ^ (P.nb - P.del),
    (c + (2 ^ P.nb - P.K)) % 2 ^ P.nb / 2 ^ (P.nb - P.del)} with hV7
  refine (card_le_card_of_injOn (t := (range (2 ^ P.nb)).filter
      (fun V ↦ V / 2 ^ (P.nb - P.del) % 2 ^ P.del ∈ V7))
    (fun r ↦ ((2 ^ P.nb - P.K) - r) % (2 ^ P.nb - P.K)) (fun r hr ↦ ?_)
    (fun r1 h1 r2 h2 h ↦ ?_)).trans ((card_window_le P.nb (P.nb - P.del) P.del (by omega) V7).trans
      (by rw [show P.nb - P.del = P.nb - P.del from rfl]; exact Nat.mul_le_mul_right _ card_le_two))
  · simp only [mem_coe, mem_filter, mem_range] at hr ⊢
    obtain ⟨hr, ⟨c1, c2, hne, c5, c6, c7, c8⟩, h7⟩ := hr
    have hrn := Nat.mod_lt ((2 ^ P.nb - P.K) - r) (pos_p (nb := P.nb) (K := P.K))
    refine ⟨by omega, ?_⟩
    have hs := rn_x4_sum hr c8 (x4_cast F hr c1 c2 c5 c6 c7)
    generalize squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr _ _ = x4 at c8 hs h7
    generalize ((2 ^ P.nb - P.K) - r) % (2 ^ P.nb - P.K) = rn at hrn hs h7 ⊢
    have heq : (rn % 2 ^ P.nb + x4 >>> 0 % 2 ^ P.nb) % 2 ^ P.nb / 2 ^ (P.nb - P.del) =
        rn % 2 ^ P.nb / 2 ^ (P.nb - P.del) := by
      by_contra hne'
      exact h7 (wrapOk_of_ne (w := P.nb) (t := 0) (by omega) (by have := F.sq.knd; omega) hne')
    rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt (show rn < 2 ^ P.nb by omega),
      Nat.mod_eq_of_lt (show x4 < 2 ^ P.nb by omega)] at heq
    have hlt : rn / 2 ^ (P.nb - P.del) < 2 ^ P.del := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
        show P.del + (P.nb - P.del) = P.nb by omega]; omega
    rw [Nat.mod_eq_of_lt hlt, ← heq, hV7, mem_insert, mem_singleton]
    rcases hs with hs | hs
    · left; rw [hs]
    · right; rw [hs]
  · simp only [mem_coe, mem_filter, mem_range] at h1 h2
    exact rn_inj h1.1 h2.1 h

theorem card_EM :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ EM P z.1 z.2.1 z.2.2)).card ≤
      PT.card * (2 ^ P.nb - P.K) * 2 + (2 ^ P.nb - P.K) * (4 * QM P) := by
  have hsplit : (PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter (fun z ↦ EM P z.1 z.2.1 z.2.2) ⊆
      (PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
        (fun z ↦ z.1.1 ≠ z.2.1.1 ∧ (addC z.1 z.2.1).1 = z.2.1.1) ∪
      (PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter (fun z ↦ z.1.1 ≠ z.2.1.1 ∧
        (z.2.1.1 - (addC z.1 z.2.1).1 ≠ 0 ∧
          ¬ MulOk P (z.2.1.1 - (addC z.1 z.2.1).1).val (slopeC z.1 z.2.1).val)) := by
    intro z hz
    simp only [mem_filter, mem_union, mem_product, mem_range] at hz ⊢
    obtain ⟨⟨ha, hb, hr⟩, h⟩ := hz
    unfold EM at h
    obtain ⟨⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩, hM⟩ := h
    obtain ⟨e5, -⟩ := x5_y2_eq F.Kk F.sq.half F.sq.K2n F.sq.tn F.dig hr hne c1 c2 c5 c6 c7 c8 c9
    rw [e5, affL_eq F.Kk c1 c2] at hM
    by_cases h0 : (addC z.1 z.2.1).1 = z.2.1.1
    · exact Or.inl ⟨⟨ha, hb, hr⟩, hne, h0⟩
    · exact Or.inr ⟨⟨ha, hb, hr⟩, hne, sub_ne_zero.mpr (Ne.symm h0), hM⟩
  refine (card_le_card hsplit).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_triple_A PA PT _ _ (fun a b _ ↦ a.1 ≠ b.1 ∧ (addC a b).1 = b.1)
      fun b hb r _ ↦ ?_
    refine (card_B_x F hPA (hPT hb) (fun x ↦ x = b.1)).trans
      ((Nat.mul_le_mul_left 2 (Finset.card_le_one.mpr fun x hx y hy ↦ ?_)).trans (le_of_eq rfl))
    simp only [mem_filter, mem_univ, true_and] at hx hy
    rw [hx, hy]
  · refine card_triple_AT PA PT _ _ (fun a b ↦ a.1 ≠ b.1 ∧ (b.1 - (addC a b).1 ≠ 0 ∧
      ¬ MulOk P (b.1 - (addC a b).1).val (slopeC a b).val)) ?_
    set BM := (univ : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K))).filter
      (fun ul ↦ ul.1 ≠ 0 ∧ ¬ MulOk P ul.1.val ul.2.val) with hBM
    have hBM' : ∀ x ∈ BM.image (fun ul ↦ (ul.1, ul.1 * ul.2)), x.1 ≠ 0 := by
      intro x hx
      obtain ⟨ul, hul, rfl⟩ := mem_image.mp hx
      simp only [hBM, mem_filter, mem_univ, true_and] at hul
      exact hul.1
    refine (card_le_card_of_injOn (t := (nsPts W ×ˢ nsPts W).filter
        (fun z ↦ (z.1.1 - z.2.1, z.1.2 - z.2.2) ∈ BM.image (fun ul ↦ (ul.1, ul.1 * ul.2))))
      (fun z ↦ (z.2, ((addC z.1 z.2).1, -(addC z.1 z.2).2))) (fun z hz ↦ ?_)
      (fun z1 h1 z2 h2 h ↦ ?_)).trans ((card_diff_fiber F.a1 F.a2 F.a3 F.two F.three
        (nsPts_sub W) (nsPts_sub W) _ hBM').trans
          (Nat.mul_le_mul_left 4 card_image_le))
    · simp only [mem_coe, mem_filter, mem_product] at hz ⊢
      obtain ⟨⟨ha, hb⟩, hne, h0, hM⟩ := hz
      refine ⟨⟨hPT hb, neg_mem F.a1 F.a3 (addC_mem F.a1 F.a2 F.a3 (hPA ha) (hPT hb) hne)⟩,
        mem_image.mpr ⟨(z.2.1 - (addC z.1 z.2).1, slopeC z.1 z.2), ?_, ?_⟩⟩
      · simp only [hBM, mem_filter, mem_univ, true_and]; exact ⟨h0, hM⟩
      · refine Prod.ext rfl ?_
        show (z.2.1 - (addC z.1 z.2).1) * slopeC z.1 z.2 = z.2.2 - -(addC z.1 z.2).2
        rw [sub_neg_eq_add, addC_ysum hne, mul_comm]
    · simp only [mem_coe, mem_filter, mem_product] at h1 h2
      simp only [Prod.mk.injEq] at h
      obtain ⟨hb, hx, hy⟩ := h
      have hB : addC z1.1 z1.2 = addC z2.1 z2.2 := Prod.ext hx (neg_inj.mp hy)
      rw [hb] at hB
      have ha := addC_inj F.a1 F.a2 F.a3 (hPA h1.1.1) (hPA h2.1.1) (hPT h2.1.2)
        (by rw [← hb]; exact h1.2.1) h2.2.1 hB
      exact Prod.ext ha hb

theorem card_E12 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E12 P z.1 z.2.1 z.2.2)).card ≤ PT.card * (2 ^ P.nb - P.K) * (3 * betaS P) := by
  refine card_triple_A PA PT _ _ (fun a b r ↦ E12 P a b r) fun b hb r hr ↦ ?_
  refine (card_filter_mono (Q := fun a : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦
      a.1 ≠ b.1 ∧ (fun y ↦ ¬ (SubOk P.nb P.kap P.K b.2.val (b.2 + y).val ∧
        wrapOk P.nb P.kap P.del 0 P.K b.2.val (complVal P.nb P.kap P.K (b.2 + y).val)))
          (addC a b).2) fun a _ h ↦ ?_).trans
    ((card_B_y F hPA (hPT hb) (fun y ↦ ¬ (SubOk P.nb P.kap P.K b.2.val (b.2 + y).val ∧
        wrapOk P.nb P.kap P.del 0 P.K b.2.val (complVal P.nb P.kap P.K (b.2 + y).val)))).trans (Nat.mul_le_mul_left 3
      ((card_add_left b.2 (fun n ↦ ¬ (SubOk P.nb P.kap P.K b.2.val n ∧
        wrapOk P.nb P.kap P.del 0 P.K b.2.val (complVal P.nb P.kap P.K n)))).trans
        (card_not_sub_wrap F (by have := ZMod.val_lt b.2; have := N_le P; omega)))))
  unfold E12 at h
  simp only at h ⊢
  obtain ⟨⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩, h12⟩ := h
  obtain ⟨-, e2⟩ := x5_y2_eq F.Kk F.sq.half F.sq.K2n F.sq.tn F.dig hr hne c1 c2 c5 c6 c7 c8 c9
  rw [e2] at h12
  exact ⟨hne, h12⟩

theorem card_E13 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E13 P z.1 z.2.1 z.2.2)).card ≤ PT.card * (2 ^ P.nb - P.K) * (2 * betaS P) := by
  refine card_triple_A PA PT _ _ (fun a b r ↦ E13 P a b r) fun b hb r hr ↦ ?_
  refine (card_filter_mono (Q := fun a : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦
      a.1 ≠ b.1 ∧ (fun x ↦ ¬ (SubOk P.nb P.kap P.K b.1.val (b.1 - x).val ∧
        wrapOk P.nb P.kap P.del 0 P.K b.1.val (complVal P.nb P.kap P.K (b.1 - x).val)))
          (addC a b).1) fun a _ h ↦ ?_).trans
    ((card_B_x F hPA (hPT hb) (fun x ↦ ¬ (SubOk P.nb P.kap P.K b.1.val (b.1 - x).val ∧
        wrapOk P.nb P.kap P.del 0 P.K b.1.val (complVal P.nb P.kap P.K (b.1 - x).val)))).trans (Nat.mul_le_mul_left 2
      ((card_neg_add b.1 (fun n ↦ ¬ (SubOk P.nb P.kap P.K b.1.val n ∧
        wrapOk P.nb P.kap P.del 0 P.K b.1.val (complVal P.nb P.kap P.K n)))).trans
        (card_not_sub_wrap F (by have := ZMod.val_lt b.1; have := N_le P; omega)))))
  unfold E13 at h
  simp only at h ⊢
  obtain ⟨⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩, h13⟩ := h
  obtain ⟨e5, -⟩ := x5_y2_eq F.Kk F.sq.half F.sq.K2n F.sq.tn F.dig hr hne c1 c2 c5 c6 c7 c8 c9
  rw [e5] at h13
  exact ⟨hne, h13⟩

theorem card_E14 :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter
      (fun z ↦ E14 P z.1 z.2.1 z.2.2)).card ≤ PT.card * (2 ^ P.nb - P.K) * (2 * betaN P) := by
  refine card_triple_A PA PT _ _ (fun a b r ↦ E14 P a b r) fun b hb r hr ↦ ?_
  refine (card_filter_mono (Q := fun a : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K) ↦
      a.1 ≠ b.1 ∧ (fun x ↦ ¬ NegOk P.nb P.kap P.tau P.K (0 - x).val) (addC a b).1)
      fun a _ h ↦ ?_).trans
    ((card_B_x F hPA (hPT hb) (fun x ↦ ¬ NegOk P.nb P.kap P.tau P.K (0 - x).val)).trans
      (Nat.mul_le_mul_left 2
      ((card_neg_add 0 (fun n ↦ ¬ NegOk P.nb P.kap P.tau P.K n)).trans
        (card_not_negOk F.sq.kn F.taun F.K1 F.sq.K2n))))
  unfold E14 at h
  simp only at h ⊢
  obtain ⟨⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩, c13, h14⟩ := h
  obtain ⟨e5, -⟩ := x5_y2_eq F.Kk F.sq.half F.sq.K2n F.sq.tn F.dig hr hne c1 c2 c5 c6 c7 c8 c9
  rw [e5] at c13 h14
  rw [subVal_eq F.Kk c13, sub_sub_cancel_left] at h14
  refine ⟨hne, ?_⟩
  rwa [zero_sub]

/-- The window's sites as one family. -/
def siteP (P : WinPar) (i : Fin 14) (z : (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)) ×
    (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)) × Nat) : Prop :=
  match i with
  | 0 => E0 P z.1 z.2.1
  | 1 => E1 P z.1 z.2.1
  | 2 => E2 P z.1 z.2.1
  | 3 => ED P z.1 z.2.1
  | 4 => E4 P z.1 z.2.1 z.2.2
  | 5 => E5 P z.1 z.2.1 z.2.2
  | 6 => E6 P z.1 z.2.1 z.2.2
  | 7 => EQ P z.1 z.2.1 z.2.2
  | 8 => E9 P z.1 z.2.1 z.2.2
  | 9 => E7 P z.1 z.2.1 z.2.2
  | 10 => EM P z.1 z.2.1 z.2.2
  | 11 => E12 P z.1 z.2.1 z.2.2
  | 12 => E13 P z.1 z.2.1 z.2.2
  | 13 => E14 P z.1 z.2.1 z.2.2

/-- The sites' counts as one family. -/
noncomputable def siteBn (P : WinPar) [Fact (2 ^ P.nb - P.K).Prime]
    (PA PT : Finset (ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K))) (n : Nat) : Nat :=
  match n with
  | 0 => PT.card * (2 ^ P.nb - P.K) * 2
  | 1 => PT.card * (2 ^ P.nb - P.K) * (2 * betaS P)
  | 2 => PT.card * (2 ^ P.nb - P.K) * (3 * betaS P)
  | 3 => (2 ^ P.nb - P.K) * (4 * QD P)
  | 4 => PT.card * (2 ^ P.nb - P.K) * (2 * 2 ^ (P.nb - P.del))
  | 5 => PA.card * PT.card * betaA P
  | 6 => PA.card * PT.card * (betaA P + 2 ^ (P.nb - P.del))
  | 7 => PA.card * PT.card * sqBad P.nb P.kap P.del P.K P.rr
  | 8 => PT.card * (2 ^ P.nb - P.K) * (2 * betaA P)
  | 9 => PA.card * PT.card * (2 * 2 ^ (P.nb - P.del))
  | 10 => PT.card * (2 ^ P.nb - P.K) * 2 + (2 ^ P.nb - P.K) * (4 * QM P)
  | 11 => PT.card * (2 ^ P.nb - P.K) * (3 * betaS P)
  | 12 => PT.card * (2 ^ P.nb - P.K) * (2 * betaS P)
  | 13 => PT.card * (2 ^ P.nb - P.K) * (2 * betaN P)
  | _ => 0

theorem card_siteP (i : Fin 14) :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter (siteP P i)).card ≤
      siteBn P PA PT i.val := by
  fin_cases i
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E0 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E1 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E2 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_ED F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E4 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E5 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E6 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_EQ F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E9 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E7 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_EM F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E12 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E13 F PA PT hPA hPT)
  · exact (card_filter_mono fun z _ h ↦ h).trans (card_E14 F PA PT hPA hPT)

/-- **A point addition's window fails on at most this many triples** `(A, T, r)`, `A` and `T`
among the given points and `r` a mask: the counts per accumulator point (`winA`), per mask
(`winR`) and the two recorded GCDs' failing pairs (`QD`, `QM`), four pairs of points each. -/
theorem card_not_winOk :
    ((PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter (fun z ↦
      ¬ WinOk P z.1.1.val z.1.2.val z.2.1.1.val z.2.1.2.val z.2.2)).card ≤
      PT.card * (2 ^ P.nb - P.K) * winA P + PA.card * PT.card * winR P +
        (2 ^ P.nb - P.K) * (4 * (QD P + QM P)) := by
  refine (card_le_card (t := (univ : Finset (Fin 14)).biUnion
    (fun i ↦ (PA ×ˢ (PT ×ˢ range (2 ^ P.nb - P.K))).filter (siteP P i))) fun z hz ↦ ?_).trans
    (card_biUnion_le.trans ((sum_le_sum fun i _ ↦ card_siteP F PA PT hPA hPT i).trans
      (le_of_eq ?_)))
  · simp only [mem_filter] at hz
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    obtain ⟨hz, h⟩ := hz
    have := sites_of_not_winOk P z.1 z.2.1 z.2.2 h
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, hz, h⟩
    · exact ⟨1, hz, h⟩
    · exact ⟨2, hz, h⟩
    · exact ⟨3, hz, h⟩
    · exact ⟨4, hz, h⟩
    · exact ⟨5, hz, h⟩
    · exact ⟨6, hz, h⟩
    · exact ⟨7, hz, h⟩
    · exact ⟨8, hz, h⟩
    · exact ⟨9, hz, h⟩
    · exact ⟨10, hz, h⟩
    · exact ⟨11, hz, h⟩
    · exact ⟨12, hz, h⟩
    · exact ⟨13, hz, h⟩
  · rw [Fin.sum_univ_eq_sum_range (fun n ↦ siteBn P PA PT n) 14]
    simp only [sum_range_succ, sum_range_zero, siteBn, winA, winR]
    ring

end Points

end FormalRV.Audit.IonQ.Failure
