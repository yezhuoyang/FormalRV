import FormalRV.Audit.IonQ.Semantic.Failure.Fiber
import FormalRV.Audit.IonQ.Semantic.Failure.SquareRun
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.AddAdmit

/-!
# A point addition's window: its condition and where it fails

The window's condition on integer inputs (`WinOk`: `x` not the entry's, the integer run exact and
leaving no sign) fails at one of fourteen sites (`sites_of_not_winOk`), each the first of the
run's operations to fail.  This module gives the facts the sites' counts use:

* `nsPts`, `slopeC`, `addC` and their facts: the sum `B = A + T` in coordinates, a nonsingular
  point (`addC_point`), injective in `A` (`addC_inj`); `x_T − x_B = x_A + 2·x_T − ℓ²`
  (`addC_xdiff`) and `y_T + y_B = ℓ·(x_T − x_B)` (`addC_ysum`);
* `subVal_eq`, `affL_eq`, `wrap_val_eq`, `x3_eq`, `x5_y2_eq`: the integer run's values from the
  conditions before them;
* `card_triple_A`, `card_triple_R`, `card_triple_AT`: counting triples `(A, T, r)` one or two
  coordinates at a time; `card_x_fiber`, `card_y_fiber`, `card_B_fiber`, `card_diff_fiber`: at
  most two points per `x`, three per `y`, one `A` per `B`, four pairs per difference;
* `WinPar`, `DivOk`, `MulOk`, `WinOk`, the sites `E0` … `E14`, `sites_of_not_winOk`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Exact (affSum affSum_add affL affX5 affY2 AffIntOk AffSignOk)
open FormalRV.Audit.IonQ.Compilation.Run
open scoped Classical

variable {p : Nat} [Fact p.Prime] (W : WeierstrassCurve.Affine (ZMod p))

/-! ## The sum of two points in coordinates -/

/-- The nonsingular affine points, as pairs of coordinates. -/
noncomputable def nsPts : Finset (ZMod p × ZMod p) := univ.filter (fun q ↦ W.Nonsingular q.1 q.2)

theorem mem_nsPts {q : ZMod p × ZMod p} : q ∈ nsPts W ↔ W.Nonsingular q.1 q.2 := by
  simp only [nsPts, mem_filter, mem_univ, true_and]

theorem nsPts_sub : nsPts W ⊆ curvePts W := fun _ hq ↦
  mem_curvePts.mpr ((mem_nsPts W).mp hq).1

/-- The slope through two points. -/
noncomputable def slopeC (qA qT : ZMod p × ZMod p) : ZMod p := (qA.2 - qT.2) * (qA.1 - qT.1)⁻¹

/-- **The coordinates of `A + T`** by the reduced affine sum. -/
noncomputable def addC (qA qT : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (((affSum p qA.1.val qA.2.val qT.1.val qT.2.val).1 : ZMod p),
    ((affSum p qA.1.val qA.2.val qT.1.val qT.2.val).2 : ZMod p))

theorem addC_fst (qA qT : ZMod p × ZMod p) :
    (addC qA qT).1 = slopeC qA qT ^ 2 - qA.1 - qT.1 := by
  simp [addC, affSum, slopeC]

theorem addC_snd (qA qT : ZMod p × ZMod p) :
    (addC qA qT).2 = slopeC qA qT * (qA.1 - (addC qA qT).1) - qA.2 := by
  simp [addC, affSum, slopeC]

/-- The slope times the `x` difference is the `y` difference. -/
theorem slopeC_mul {qA qT : ZMod p × ZMod p} (hne : qA.1 ≠ qT.1) :
    slopeC qA qT * (qA.1 - qT.1) = qA.2 - qT.2 := by
  unfold slopeC
  rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_one]

variable {W}

/-- **`A + T` as points**: the reduced affine sum of two nonsingular points with different `x` is
their sum on a curve with `a₁ = a₂ = a₃ = 0`, a nonsingular point. -/
theorem addC_point (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {qA qT : ZMod p × ZMod p}
    (hA : qA ∈ nsPts W) (hT : qT ∈ nsPts W) (hne : qA.1 ≠ qT.1) :
    ∃ hB : W.Nonsingular (addC qA qT).1 (addC qA qT).2,
      WeierstrassCurve.Affine.Point.some _ _ ((mem_nsPts W).mp hA) +
        WeierstrassCurve.Affine.Point.some _ _ ((mem_nsPts W).mp hT) =
      WeierstrassCurve.Affine.Point.some _ _ hB := by
  have hT' : W.Nonsingular ((qT.1.val : ℕ) : ZMod p) ((qT.2.val : ℕ) : ZMod p) := by
    simpa only [ZMod.natCast_zmod_val] using (mem_nsPts W).mp hT
  have hne' : qA.1 ≠ ((qT.1.val : ℕ) : ZMod p) := by rwa [ZMod.natCast_zmod_val]
  obtain ⟨hB, hsum⟩ := affSum_add W ha₁ ha₂ ha₃ ((mem_nsPts W).mp hA) hT' hne'
  refine ⟨hB, ?_⟩
  simpa only [ZMod.natCast_zmod_val] using! hsum

theorem addC_mem (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {qA qT : ZMod p × ZMod p}
    (hA : qA ∈ nsPts W) (hT : qT ∈ nsPts W) (hne : qA.1 ≠ qT.1) : addC qA qT ∈ nsPts W :=
  (mem_nsPts W).mpr (addC_point ha₁ ha₂ ha₃ hA hT hne).1

/-- **Adding `T` is injective** on the nonsingular points whose `x` is not `T`'s. -/
theorem addC_inj (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {qA1 qA2 qT : ZMod p × ZMod p}
    (h1 : qA1 ∈ nsPts W) (h2 : qA2 ∈ nsPts W) (hT : qT ∈ nsPts W) (hne1 : qA1.1 ≠ qT.1)
    (hne2 : qA2.1 ≠ qT.1) (h : addC qA1 qT = addC qA2 qT) : qA1 = qA2 := by
  obtain ⟨hB1, s1⟩ := addC_point ha₁ ha₂ ha₃ h1 hT hne1
  obtain ⟨hB2, s2⟩ := addC_point ha₁ ha₂ ha₃ h2 hT hne2
  have e : WeierstrassCurve.Affine.Point.some _ _ hB1 =
      WeierstrassCurve.Affine.Point.some _ _ hB2 := by
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rw [← s1, ← s2] at e
  have := add_right_cancel e
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at this
  exact Prod.ext this.1 this.2

/-- The negative of a point: `(x, −y)` on a curve with `a₁ = a₃ = 0`. -/
theorem neg_mem (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {q : ZMod p × ZMod p} (hq : q ∈ nsPts W) :
    (q.1, -q.2) ∈ nsPts W := by
  have := (WeierstrassCurve.Affine.nonsingular_neg q.1 q.2).mpr ((mem_nsPts W).mp hq)
  rw [WeierstrassCurve.Affine.negY, ha₁, ha₃] at this
  exact (mem_nsPts W).mpr (by simpa using this)

/-- `y_T + y_B` is the slope times `x_T − x_B`, `B = A + T`. -/
theorem addC_ysum {qA qT : ZMod p × ZMod p} (hne : qA.1 ≠ qT.1) :
    qT.2 + (addC qA qT).2 = slopeC qA qT * (qT.1 - (addC qA qT).1) := by
  rw [addC_snd]
  have := slopeC_mul hne
  linear_combination this

/-- `x_T − x_B = x_A + 2·x_T − ℓ²`. -/
theorem addC_xdiff (qA qT : ZMod p × ZMod p) :
    qT.1 - (addC qA qT).1 = qA.1 + 2 * qT.1 - slopeC qA qT ^ 2 := by
  rw [addC_fst]; ring

/-! ## The integer run's values from the conditions before them -/

section Values

variable {nb kap K : Nat} [Fact (2 ^ nb - K).Prime]

theorem pos_p : 0 < 2 ^ nb - K := (Fact.out : (2 ^ nb - K).Prime).pos

instance : NeZero (2 ^ nb - K) := ⟨(pos_p (nb := nb) (K := K)).ne'⟩

/-- A reduced difference, as the value of the difference. -/
theorem sub_val_eq (a b : ZMod (2 ^ nb - K)) :
    (a.val + (2 ^ nb - K) - b.val) % (2 ^ nb - K) = (a - b).val := by
  have hb := ZMod.val_lt b
  have e : (((a.val + (2 ^ nb - K) - b.val) % (2 ^ nb - K) : ℕ) : ZMod (2 ^ nb - K)) = a - b := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]
  rw [← e, ZMod.val_cast_of_lt (Nat.mod_lt _ pos_p)]

/-- **The first subtraction**: `x − tx`, reduced, when exact. -/
theorem subVal_eq (hKk : K ≤ 2 ^ kap) {a b : ZMod (2 ^ nb - K)}
    (h : SubOk nb kap K b.val a.val) : subVal nb kap K b.val a.val = (a - b).val := by
  rw [subVal_mod hKk (ZMod.val_lt b) (ZMod.val_lt a) h, sub_val_eq]

/-- **The slope**, when both subtractions are exact. -/
theorem affL_eq (hKk : K ≤ 2 ^ kap) {qA qT : ZMod (2 ^ nb - K) × ZMod (2 ^ nb - K)}
    (c1 : SubOk nb kap K qT.1.val qA.1.val) (c2 : SubOk nb kap K qT.2.val qA.2.val) :
    affL nb kap K qA.1.val qA.2.val qT.1.val qT.2.val = (slopeC qA qT).val := by
  unfold affL slopeC
  rw [subVal_eq hKk c2, subVal_eq hKk c1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- A wrap addition of a reduced number to a value, as the value of the sum. -/
theorem wrap_val_eq {R : Nat} (hR : R < 2 ^ nb - K) (d : ZMod (2 ^ nb - K))
    (h : AddOk nb kap K R d.val) :
    wrapVal nb kap 0 K R d.val = ((R : ZMod (2 ^ nb - K)) + d).val := by
  rw [wrapVal_mod hR (ZMod.val_lt d) h, ZMod.val_add, ZMod.val_cast_of_lt hR]

/-- The third table, `3·tx` reduced, is `3` times the entry's `x`. -/
theorem t3_cast (a : ZMod (2 ^ nb - K)) :
    ((3 * a.val % (2 ^ nb - K) : ℕ) : ZMod (2 ^ nb - K)) = 3 * a := by
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; norm_num

/-- The second mask, `p − r` reduced, is `−r`. -/
theorem rn_cast (R : Nat) (hR : R < 2 ^ nb - K) :
    ((((2 ^ nb - K) - R) % (2 ^ nb - K) : ℕ) : ZMod (2 ^ nb - K)) = -(R : ZMod (2 ^ nb - K)) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hR.le, ZMod.natCast_self, zero_sub]

/-- **`x` after the two additions**: `r + x − tx + 3·tx`, reduced, when the subtraction and both
additions are exact. -/
theorem x3_eq (hKk : K ≤ 2 ^ kap) {qA qT : ZMod (2 ^ nb - K) × ZMod (2 ^ nb - K)} {R : Nat}
    (hR : R < 2 ^ nb - K) (c1 : SubOk nb kap K qT.1.val qA.1.val)
    (c5 : AddOk nb kap K R (subVal nb kap K qT.1.val qA.1.val))
    (c6 : AddOk nb kap K (3 * qT.1.val % (2 ^ nb - K))
      (wrapVal nb kap 0 K R (subVal nb kap K qT.1.val qA.1.val))) :
    wrapVal nb kap 0 K (3 * qT.1.val % (2 ^ nb - K))
        (wrapVal nb kap 0 K R (subVal nb kap K qT.1.val qA.1.val)) =
      ((R : ZMod (2 ^ nb - K)) + qA.1 + 2 * qT.1).val := by
  rw [subVal_eq hKk c1] at c5 c6 ⊢
  rw [wrap_val_eq hR _ c5] at c6 ⊢
  rw [wrap_val_eq (Nat.mod_lt _ pos_p) _ c6, t3_cast]
  congr 1; ring

/-- **`x` after the square-subtract and the second mask is `x_T − x_B`**, `B = A + T`, and the
multiplication's output is `y_T + y_B`, when every operation before is exact. -/
theorem x5_y2_eq {kap gw hw rr : Nat} {sg t : Nat → Nat} (hKk : K ≤ 2 ^ kap)
    (hn2 : nb / 2 + nb / 2 = nb) (hK : K ≤ 2 ^ nb) (ht : ∀ i, t i ≤ nb)
    (hcK : (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j : ℤ) = K)
    {qA qT : ZMod (2 ^ nb - K) × ZMod (2 ^ nb - K)} {R : Nat} (hR : R < 2 ^ nb - K)
    (hne : qA.1 ≠ qT.1)
    (c1 : SubOk nb kap K qT.1.val qA.1.val) (c2 : SubOk nb kap K qT.2.val qA.2.val)
    (c5 : AddOk nb kap K R (subVal nb kap K qT.1.val qA.1.val))
    (c6 : AddOk nb kap K (3 * qT.1.val % (2 ^ nb - K))
      (wrapVal nb kap 0 K R (subVal nb kap K qT.1.val qA.1.val)))
    (c7 : SquareSubExact sg t nb kap K gw hw rr (affL nb kap K qA.1.val qA.2.val qT.1.val qT.2.val)
      (wrapVal nb kap 0 K (3 * qT.1.val % (2 ^ nb - K))
        (wrapVal nb kap 0 K R (subVal nb kap K qT.1.val qA.1.val))))
    (c8 : squareSubVal sg t nb kap K gw hw rr (affL nb kap K qA.1.val qA.2.val qT.1.val qT.2.val)
      (wrapVal nb kap 0 K (3 * qT.1.val % (2 ^ nb - K))
        (wrapVal nb kap 0 K R (subVal nb kap K qT.1.val qA.1.val))) < 2 ^ nb - K)
    (c9 : AddOk nb kap K (((2 ^ nb - K) - R) % (2 ^ nb - K))
      (squareSubVal sg t nb kap K gw hw rr (affL nb kap K qA.1.val qA.2.val qT.1.val qT.2.val)
        (wrapVal nb kap 0 K (3 * qT.1.val % (2 ^ nb - K))
          (wrapVal nb kap 0 K R (subVal nb kap K qT.1.val qA.1.val))))) :
    affX5 nb kap K gw hw rr sg t qA.1.val qA.2.val qT.1.val qT.2.val
        (3 * qT.1.val % (2 ^ nb - K)) R (((2 ^ nb - K) - R) % (2 ^ nb - K)) =
      (qT.1 - (addC qA qT).1).val ∧
    affY2 nb kap K gw hw rr sg t qA.1.val qA.2.val qT.1.val qT.2.val
        (3 * qT.1.val % (2 ^ nb - K)) R (((2 ^ nb - K) - R) % (2 ^ nb - K)) =
      (qT.2 + (addC qA qT).2).val := by
  have hL := affL_eq hKk c1 c2
  have hx3 := x3_eq hKk hR c1 c5 c6
  have hLn : affL nb kap K qA.1.val qA.2.val qT.1.val qT.2.val < 2 ^ nb := by
    rw [hL]; have := ZMod.val_lt (slopeC qA qT); omega
  have ex4 := squareSub_zmod hn2 hK hLn ht hcK c7
  generalize hX4 : squareSubVal sg t nb kap K gw hw rr _ _ = X4 at c8 c9 ex4
  rw [hx3, ZMod.natCast_zmod_val, hL, ZMod.natCast_zmod_val] at ex4
  have hx5 : affX5 nb kap K gw hw rr sg t qA.1.val qA.2.val qT.1.val qT.2.val
      (3 * qT.1.val % (2 ^ nb - K)) R (((2 ^ nb - K) - R) % (2 ^ nb - K)) =
      (qT.1 - (addC qA qT).1).val := by
    unfold affX5
    rw [hX4]
    rw [← ZMod.val_cast_of_lt c8] at c9 ⊢
    rw [wrap_val_eq (Nat.mod_lt _ pos_p) _ c9, rn_cast R hR, ex4, addC_xdiff]
    congr 1; ring
  refine ⟨hx5, ?_⟩
  unfold affY2
  rw [hx5, hL, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, addC_ysum hne, mul_comm]

end Values

/-! ## Counting over triples -/

section Triples

variable {α β : Type*}

/-- **Counting the first coordinate**: when each pair of the others has at most `c` first
coordinates meeting `P`. -/
theorem card_triple_A (PA : Finset α) (PT : Finset β) (N c : Nat) (P : α → β → Nat → Prop)
    [∀ a b r, Decidable (P a b r)]
    (h : ∀ b ∈ PT, ∀ r < N, (PA.filter (fun a ↦ P a b r)).card ≤ c) :
    ((PA ×ˢ (PT ×ˢ range N)).filter (fun z ↦ P z.1 z.2.1 z.2.2)).card ≤ PT.card * N * c := by
  rw [card_filter, sum_product]
  simp_rw [sum_product]
  rw [sum_comm]
  calc ∑ b ∈ PT, ∑ a ∈ PA, ∑ r ∈ range N, (if P a b r then 1 else 0)
      = ∑ b ∈ PT, ∑ r ∈ range N, (PA.filter (fun a ↦ P a b r)).card := by
        refine sum_congr rfl fun b _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun r _ ↦ (card_filter _ _).symm
    _ ≤ ∑ b ∈ PT, ∑ r ∈ range N, c :=
        sum_le_sum fun b hb ↦ sum_le_sum fun r hr ↦ h b hb r (mem_range.mp hr)
    _ = PT.card * N * c := by rw [sum_const, sum_const, card_range, smul_eq_mul, smul_eq_mul]; ring

/-- **Counting the third coordinate**: when each pair of the first two has at most `c` third
coordinates meeting `P`. -/
theorem card_triple_R (PA : Finset α) (PT : Finset β) (N c : Nat) (P : α → β → Nat → Prop)
    [∀ a b r, Decidable (P a b r)]
    (h : ∀ a ∈ PA, ∀ b ∈ PT, ((range N).filter (fun r ↦ P a b r)).card ≤ c) :
    ((PA ×ˢ (PT ×ˢ range N)).filter (fun z ↦ P z.1 z.2.1 z.2.2)).card ≤
      PA.card * PT.card * c := by
  rw [card_filter, sum_product]
  simp_rw [sum_product]
  calc ∑ a ∈ PA, ∑ b ∈ PT, ∑ r ∈ range N, (if P a b r then 1 else 0)
      = ∑ a ∈ PA, ∑ b ∈ PT, ((range N).filter (fun r ↦ P a b r)).card := by
        exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ (card_filter _ _).symm
    _ ≤ ∑ a ∈ PA, ∑ b ∈ PT, c := sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ h a ha b hb
    _ = PA.card * PT.card * c := by rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]; ring

/-- **Counting the first two coordinates**: when at most `c` pairs meet `P`, whatever the third. -/
theorem card_triple_AT (PA : Finset α) (PT : Finset β) (N c : Nat) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)]
    (h : ((PA ×ˢ PT).filter (fun z ↦ P z.1 z.2)).card ≤ c) :
    ((PA ×ˢ (PT ×ˢ range N)).filter (fun z ↦ P z.1 z.2.1)).card ≤ N * c := by
  have e : (PA ×ˢ (PT ×ˢ range N)).filter (fun z ↦ P z.1 z.2.1) =
      ((PA ×ˢ PT).filter (fun z ↦ P z.1 z.2) ×ˢ range N).map
        ⟨fun z ↦ (z.1.1, z.1.2, z.2), fun a b h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2⟩ := by
    ext ⟨a, b, r⟩
    simp only [mem_filter, mem_product, mem_map, Prod.exists]
    constructor
    · rintro ⟨⟨ha, hb, hr⟩, hP⟩; exact ⟨a, b, r, ⟨⟨⟨ha, hb⟩, hP⟩, hr⟩, rfl⟩
    · rintro ⟨a', b', r', ⟨⟨⟨ha, hb⟩, hP⟩, hr⟩, h⟩
      cases h
      exact ⟨⟨ha, hb, hr⟩, hP⟩
  rw [e, card_map, card_product, card_range, mul_comm]
  exact Nat.mul_le_mul_left _ h

end Triples

/-! ## Fibers of points -/

section Fibers

variable {p : Nat} [Fact p.Prime] {W : WeierstrassCurve.Affine (ZMod p)}

/-- The values of a predicate on reduced numbers, counted on the field. -/
theorem card_val_le (Q : Nat → Prop) [DecidablePred Q] :
    ((univ : Finset (ZMod p)).filter (fun x ↦ Q x.val)).card ≤ ((range p).filter Q).card := by
  refine card_le_card_of_injOn (fun x ↦ x.val) (fun x hx ↦ ?_)
    (fun a _ b _ h ↦ ZMod.val_injective _ h)
  simp only [mem_coe, mem_filter, mem_univ, true_and, mem_range] at hx ⊢
  exact ⟨ZMod.val_lt x, hx⟩

/-- A translate or a reflection of the field counts its predicate the same. -/
theorem card_affine_le (Q : ZMod p → Prop) [DecidablePred Q] (s c : ZMod p) (hs : s = 1 ∨ s = -1) :
    ((univ : Finset (ZMod p)).filter (fun x ↦ Q (s * x + c))).card ≤
      ((univ : Finset (ZMod p)).filter Q).card := by
  refine card_le_card_of_injOn (fun x ↦ s * x + c) (fun x hx ↦ ?_) (fun a _ b _ h ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢; exact hx
  · simp only at h
    rcases hs with rfl | rfl
    · simpa using h
    · simpa using h

/-- **At most two points of a set of points have their `x` meeting `Q`, per value.** -/
theorem card_x_fiber {PA : Finset (ZMod p × ZMod p)} (hPA : PA ⊆ curvePts W) (Q : ZMod p → Prop)
    [DecidablePred Q] :
    (PA.filter (fun q ↦ Q q.1)).card ≤ 2 * ((univ : Finset (ZMod p)).filter Q).card := by
  refine (card_le_card (t := ((univ : Finset (ZMod p)).filter Q).biUnion
    (fun x ↦ (curvePts W).filter (fun q ↦ q.1 = x))) fun q hq ↦ ?_).trans
    (card_biUnion_le.trans ?_)
  · simp only [mem_filter] at hq
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨q.1, hq.2, hPA hq.1, rfl⟩
  · calc ∑ x ∈ (univ : Finset (ZMod p)).filter Q, ((curvePts W).filter (fun q ↦ q.1 = x)).card
        ≤ ∑ _x ∈ (univ : Finset (ZMod p)).filter Q, 2 := sum_le_sum fun x _ ↦ card_pts_x W x
      _ = 2 * ((univ : Finset (ZMod p)).filter Q).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **At most three points of a set of points have their `y` meeting `Q`, per value.** -/
theorem card_y_fiber (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {PA : Finset (ZMod p × ZMod p)} (hPA : PA ⊆ curvePts W) (Q : ZMod p → Prop) [DecidablePred Q] :
    (PA.filter (fun q ↦ Q q.2)).card ≤ 3 * ((univ : Finset (ZMod p)).filter Q).card := by
  refine (card_le_card (t := ((univ : Finset (ZMod p)).filter Q).biUnion
    (fun y ↦ (curvePts W).filter (fun q ↦ q.2 = y))) fun q hq ↦ ?_).trans
    (card_biUnion_le.trans ?_)
  · simp only [mem_filter] at hq
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨q.2, hq.2, hPA hq.1, rfl⟩
  · calc ∑ y ∈ (univ : Finset (ZMod p)).filter Q, ((curvePts W).filter (fun q ↦ q.2 = y)).card
        ≤ ∑ _y ∈ (univ : Finset (ZMod p)).filter Q, 3 :=
          sum_le_sum fun y _ ↦ card_pts_y W ha₁ ha₂ ha₃ y
      _ = 3 * ((univ : Finset (ZMod p)).filter Q).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Through `B = A + T`**: the points `A` of a set, `x` not `T`'s, with `A + T` meeting `Q`, are
at most the nonsingular points meeting `Q`. -/
theorem card_B_fiber (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {PA : Finset (ZMod p × ZMod p)} (hPA : PA ⊆ nsPts W) {qT : ZMod p × ZMod p}
    (hT : qT ∈ nsPts W) (Q : ZMod p × ZMod p → Prop) [DecidablePred Q] :
    (PA.filter (fun q ↦ q.1 ≠ qT.1 ∧ Q (addC q qT))).card ≤ ((nsPts W).filter Q).card := by
  refine card_le_card_of_injOn (fun q ↦ addC q qT) (fun q hq ↦ ?_) (fun a ha b hb h ↦ ?_)
  · simp only [mem_coe, mem_filter] at hq ⊢
    exact ⟨addC_mem ha₁ ha₂ ha₃ (hPA hq.1) hT hq.2.1, hq.2.2⟩
  · simp only [mem_coe, mem_filter] at ha hb
    exact addC_inj ha₁ ha₂ ha₃ (hPA ha.1) (hPA hb.1) hT ha.2.1 hb.2.1 h

/-- **Pairs of points with differences in a set** whose `x` differences are nonzero: at most four
per difference. -/
theorem card_diff_fiber (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    {PA PT : Finset (ZMod p × ZMod p)} (hPA : PA ⊆ curvePts W) (hPT : PT ⊆ curvePts W)
    (B : Finset (ZMod p × ZMod p)) (hB : ∀ b ∈ B, b.1 ≠ 0) :
    ((PA ×ˢ PT).filter (fun z ↦ (z.1.1 - z.2.1, z.1.2 - z.2.2) ∈ B)).card ≤ 4 * B.card := by
  refine (card_le_card (t := B.biUnion (fun b ↦ (curvePts W ×ˢ curvePts W).filter
    (fun qq ↦ qq.1.1 - qq.2.1 = b.1 ∧ qq.1.2 - qq.2.2 = b.2))) fun z hz ↦ ?_).trans
    (card_biUnion_le.trans ?_)
  · simp only [mem_filter, mem_product] at hz
    simp only [mem_biUnion, mem_filter, mem_product]
    exact ⟨_, hz.2, ⟨hPA hz.1.1, hPT hz.1.2⟩, rfl, rfl⟩
  · calc ∑ b ∈ B, ((curvePts W ×ˢ curvePts W).filter
          (fun qq ↦ qq.1.1 - qq.2.1 = b.1 ∧ qq.1.2 - qq.2.2 = b.2)).card
        ≤ ∑ _b ∈ B, 4 := sum_le_sum fun b hb ↦ card_pairs_diff W ha₁ ha₂ ha₃ h2 h3 (hB b hb) b.2
      _ = 4 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

end Fibers

/-! ## The window's condition and its sites -/

/-- The parameters of a point addition's arithmetic. -/
structure WinPar where
  nb : Nat
  kap : Nat
  del : Nat
  tau : Nat
  K : Nat
  gPad : Nat
  gTr : Nat
  gG : Nat
  gFix : Nat
  gw : Nat
  hw : Nat
  rr : Nat
  sg : Nat → Nat
  t : Nat → Nat

/-- **The recorded division is exact and leaves no sign** on `(u, v)`: the record of `u`, the
division's replay on `v`, and its phase comparisons. -/
def DivOk (P : WinPar) (u v : Nat) : Prop :=
  RecExact P.nb P.gPad P.gTr P.K P.gG u ∧
  DivExact P.nb P.kap P.tau P.gFix P.K
    (recA P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K)))
    (recM P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K))) v (3 * P.gG) ∧
  DivSign P.nb P.kap P.del P.tau P.gFix P.K
    (recA P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K)))
    (recM P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K))) v (3 * P.gG)

/-- **The recorded multiplication is exact and leaves no sign** on `(u, l)`. -/
def MulOk (P : WinPar) (u l : Nat) : Prop :=
  RecExact P.nb P.gPad P.gTr P.K P.gG u ∧
  MulExact P.nb P.kap P.tau P.gFix P.K
    (recA P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K)))
    (recM P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K))) l (3 * P.gG) ∧
  MulSign P.nb P.kap P.del P.tau P.gFix P.K
    (recA P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K)))
    (recM P.nb P.gPad P.gTr (2 ^ P.nb - P.K) (2 * u + (2 ^ P.nb - P.K))) l (3 * P.gG)

/-- **A point addition's window is good** on integer inputs: `x` not the entry's, and the integer
run exact and leaving no sign, with the third table `3·tx` and the masks `r` and `−r`. -/
def WinOk (P : WinPar) (x y tx ty r : Nat) : Prop :=
  (x : ZMod (2 ^ P.nb - P.K)) ≠ tx ∧
  AffIntOk P.nb P.kap P.tau P.K P.gPad P.gTr P.gG P.gFix P.gw P.hw P.rr P.sg P.t x y tx ty
    (3 * tx % (2 ^ P.nb - P.K)) r (((2 ^ P.nb - P.K) - r) % (2 ^ P.nb - P.K)) ∧
  AffSignOk P.nb P.kap P.del P.tau P.K P.gPad P.gTr P.gG P.gFix P.gw P.hw P.rr P.sg P.t x y tx ty
    (3 * tx % (2 ^ P.nb - P.K)) r (((2 ^ P.nb - P.K) - r) % (2 ^ P.nb - P.K))

section Sites

variable (P : WinPar) (qA qT : ZMod (2 ^ P.nb - P.K) × ZMod (2 ^ P.nb - P.K)) (R : Nat)

/-- The sites of a point addition's window, each the first of its operations to fail. -/
def E0 : Prop := qA.1 = qT.1
def E1 : Prop := ¬ (SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ wrapOk P.nb P.kap P.del 0 P.K qT.1.val
    (complVal P.nb P.kap P.K qA.1.val))
def E2 : Prop := ¬ (SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ wrapOk P.nb P.kap P.del 0 P.K qT.2.val
    (complVal P.nb P.kap P.K qA.2.val))
def ED : Prop := qA.1 ≠ qT.1 ∧ SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧
    SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ ¬ DivOk P (subVal P.nb P.kap P.K qT.1.val qA.1.val)
    (subVal P.nb P.kap P.K qT.2.val qA.2.val)
def E4 : Prop := SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ ¬ wrapOk P.nb P.kap P.del 0 P.K R
    (subVal P.nb P.kap P.K qT.1.val qA.1.val)
def E5 : Prop := SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧
    ¬ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)
def E6 : Prop := SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧
    AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧
    ¬ (AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
    (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧
    wrapOk P.nb P.kap P.del 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K))
    (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))
def EQ : Prop := SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ qA.1 ≠ qT.1 ∧ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧ AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧ ¬ (SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ squareSubOk P.sg P.t P.nb P.kap P.del P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) < (2 ^ P.nb - P.K))
def E9 : Prop := (SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ qA.1 ≠ qT.1 ∧ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧ AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧ SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) < (2 ^ P.nb - P.K)) ∧ ¬ AddOk P.nb P.kap P.K (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)) (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))
def E7 : Prop := (SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ qA.1 ≠ qT.1 ∧ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧ AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧ SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) < (2 ^ P.nb - P.K)) ∧ ¬ wrapOk P.nb P.kap P.del 0 P.K (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)) (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))
def EM : Prop := ((SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ qA.1 ≠ qT.1 ∧ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧ AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧ SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) < (2 ^ P.nb - P.K)) ∧ AddOk P.nb P.kap P.K (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)) (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))) ∧ ¬ MulOk P (affX5 P.nb P.kap P.K P.gw P.hw P.rr P.sg P.t qA.1.val qA.2.val qT.1.val qT.2.val (3 * qT.1.val % (2 ^ P.nb - P.K)) R (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K))) (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val)
def E12 : Prop := ((SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ qA.1 ≠ qT.1 ∧ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧ AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧ SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) < (2 ^ P.nb - P.K)) ∧ AddOk P.nb P.kap P.K (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)) (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))) ∧ ¬ (SubOk P.nb P.kap P.K qT.2.val (affY2 P.nb P.kap P.K P.gw P.hw P.rr P.sg P.t qA.1.val qA.2.val qT.1.val qT.2.val (3 * qT.1.val % (2 ^ P.nb - P.K)) R (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K))) ∧ wrapOk P.nb P.kap P.del 0 P.K qT.2.val (complVal P.nb P.kap P.K (affY2 P.nb P.kap P.K P.gw P.hw P.rr P.sg P.t qA.1.val qA.2.val qT.1.val qT.2.val (3 * qT.1.val % (2 ^ P.nb - P.K)) R (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)))))
def E13 : Prop := ((SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ qA.1 ≠ qT.1 ∧ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧ AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧ SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) < (2 ^ P.nb - P.K)) ∧ AddOk P.nb P.kap P.K (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)) (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))) ∧ ¬ (SubOk P.nb P.kap P.K qT.1.val (affX5 P.nb P.kap P.K P.gw P.hw P.rr P.sg P.t qA.1.val qA.2.val qT.1.val qT.2.val (3 * qT.1.val % (2 ^ P.nb - P.K)) R (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K))) ∧ wrapOk P.nb P.kap P.del 0 P.K qT.1.val (complVal P.nb P.kap P.K (affX5 P.nb P.kap P.K P.gw P.hw P.rr P.sg P.t qA.1.val qA.2.val qT.1.val qT.2.val (3 * qT.1.val % (2 ^ P.nb - P.K)) R (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)))))
def E14 : Prop := ((SubOk P.nb P.kap P.K qT.1.val qA.1.val ∧ SubOk P.nb P.kap P.K qT.2.val qA.2.val ∧ qA.1 ≠ qT.1 ∧ AddOk P.nb P.kap P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val) ∧ AddOk P.nb P.kap P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)) ∧ SquareSubExact P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))) ∧ (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val)))) < (2 ^ P.nb - P.K)) ∧ AddOk P.nb P.kap P.K (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K)) (squareSubVal P.sg P.t P.nb P.kap P.K P.gw P.hw P.rr (affL P.nb P.kap P.K qA.1.val qA.2.val qT.1.val qT.2.val) (wrapVal P.nb P.kap 0 P.K (3 * qT.1.val % (2 ^ P.nb - P.K)) (wrapVal P.nb P.kap 0 P.K R (subVal P.nb P.kap P.K qT.1.val qA.1.val))))) ∧ SubOk P.nb P.kap P.K qT.1.val (affX5 P.nb P.kap P.K P.gw P.hw P.rr P.sg P.t qA.1.val qA.2.val qT.1.val qT.2.val (3 * qT.1.val % (2 ^ P.nb - P.K)) R (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K))) ∧ ¬ NegOk P.nb P.kap P.tau P.K (subVal P.nb P.kap P.K qT.1.val (affX5 P.nb P.kap P.K P.gw P.hw P.rr P.sg P.t qA.1.val qA.2.val qT.1.val qT.2.val (3 * qT.1.val % (2 ^ P.nb - P.K)) R (((2 ^ P.nb - P.K) - R) % (2 ^ P.nb - P.K))))

/-- **A window that fails fails at one of its sites.** -/
theorem sites_of_not_winOk [Fact (2 ^ P.nb - P.K).Prime]
    (h : ¬ WinOk P qA.1.val qA.2.val qT.1.val qT.2.val R) :
    E0 P qA qT ∨ E1 P qA qT ∨ E2 P qA qT ∨ ED P qA qT ∨ E4 P qA qT R ∨ E5 P qA qT R ∨
      E6 P qA qT R ∨ EQ P qA qT R ∨ E9 P qA qT R ∨ E7 P qA qT R ∨ EM P qA qT R ∨
      E12 P qA qT R ∨ E13 P qA qT R ∨ E14 P qA qT R := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h0, h1, h2, hD, h4, h5, h6, hQ, h9, h7, hM, h12, h13, h14⟩ := hc
  simp only [E0, E1, E2, ED, E4, E5, E6, DivOk] at h0 h1 h2 hD h4 h5 h6
  simp only [EQ, E9, E7, EM, E12, E13, E14, MulOk] at hQ h9 h7 hM h12 h13 h14
  push Not at h0 h1 h2 hD h4 h5 h6 hQ h9 h7 hM h12 h13 h14
  apply h
  have hne : qA.1 ≠ qT.1 := h0
  obtain ⟨c1, s1⟩ := h1
  obtain ⟨c2, s2⟩ := h2
  obtain ⟨c3, c4, s3⟩ := hD hne c1 c2
  have s4 := h4 c1
  have c5 := h5 c1
  obtain ⟨c6, s5⟩ := h6 c1 c5
  obtain ⟨c7, s6, c8⟩ := hQ c1 c2 hne c5 c6
  have c9 := h9 ⟨c1, c2, hne, c5, c6, c7, c8⟩
  have s7 := h7 ⟨c1, c2, hne, c5, c6, c7, c8⟩
  obtain ⟨c10, c11, s8⟩ := hM ⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩
  obtain ⟨c12, s9⟩ := h12 ⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩
  obtain ⟨c13, s10⟩ := h13 ⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩
  have c14 := h14 ⟨⟨c1, c2, hne, c5, c6, c7, c8⟩, c9⟩ c13
  refine ⟨by rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val], ⟨c1, c2, c3, c4, c5, c6, c7, c8,
    c9, c10, c11, c12, c13, c14⟩, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩⟩

end Sites

end FormalRV.Audit.IonQ.Failure
