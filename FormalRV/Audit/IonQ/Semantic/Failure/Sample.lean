import FormalRV.Audit.IonQ.Semantic.Failure.Masks

/-!
# The paper's masks and the failure bound over them

The sample space of the paper's randomized window setup (arXiv:2609.05625v1, Algorithm 1, and
the mask `R` of `AffineAdd`): the first window's mask (the random start with the first table's
mask) avoiding the point at infinity on every address, each point addition's table mask likewise,
and each point addition's mask `R` below `p`.

* `S0`, `MT`, `Omega`, `offOf`, `ROf`: the masks; `card_S0_ge`, `card_MT_ge`: at least `r − 2^w0`
  and `r − 2^wWin` of them;
* `Aof`, `Tof`, `BadW`, `bad_imp`: point addition `m`'s points and its bad samples, which fail
  `WindowCount.WinOk`;
* `card_bad_le`: a window's bad samples are sent injectively to the other masks and a failing triple
  (`WindowCount.card_not_winOk`); `card_omega`: the sample space's size;
* `prob_fail_le`, `hp_masks`: **the integer event fails with probability at most
  `nWin·(winA/S + winR/p + 4·(QD + QM)/(S·M))`** over the paper's masks, uniformly weighted.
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

/-! ## Coordinates of points -/

/-- The coordinates of a point, `(0, 0)` at infinity. -/
def ptC {p : Nat} {W : WeierstrassCurve.Affine (ZMod p)} : W.Point → ZMod p × ZMod p
  | .zero => (0, 0)
  | .some x y _ => (x, y)

theorem ptC_mem {p : Nat} [Fact p.Prime] {W : WeierstrassCurve.Affine (ZMod p)} {P : W.Point}
    (h : P ≠ 0) : ptC P ∈ nsPts W := by
  rcases P with _ | ⟨x, y, hP⟩
  · exact absurd rfl h
  · exact (mem_nsPts W).mpr hP

theorem ptC_inj {p : Nat} {W : WeierstrassCurve.Affine (ZMod p)} {P Q : W.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : ptC P = ptC Q) : P = Q := by
  rcases P with _ | ⟨x, y, hP'⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x', y', hQ'⟩
  · exact absurd rfl hQ
  simp only [ptC, Prod.mk.injEq] at h
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact h

/-- Multiples of a point of order `r` by `c + s`, `s < r`, are equal only for equal `s`. -/
theorem smul_cancel {G : Type*} [AddCommGroup G] {g : G} {r c s s' : Nat} (hord : addOrderOf g = r)
    (hs : s < r) (hs' : s' < r) (h : (c + s) • g = (c + s') • g) : s = s' := by
  rw [nsmul_eq_nsmul_iff_modEq, hord] at h
  have := Nat.ModEq.add_left_cancel' c h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at this

/-- A residue below `r` with `r ∣ c + s` is `−c` reduced. -/
theorem eq_of_dvd_add {r c s : Nat} (hs : s < r) (h : r ∣ c + s) : s = (r - c % r) % r := by
  have hz : ((c + s : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have he : ((s : ℕ) : ZMod r) = (((r - c % r) % r : ℕ) : ZMod r) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ (by omega)).le, ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub, eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, hz]
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs, Nat.mod_mod] at hv
  exact hv

/-- Residues below `r` avoiding `−c` for each of `N` values: at least `r − N`. -/
theorem card_avoid_ge (r N : Nat) (c : Nat → Nat) :
    r - N ≤ ((univ : Finset (Fin r)).filter (fun s ↦ ∀ a < N, ¬ r ∣ c a + s.val)).card := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun s ↦ ∀ a < N, ¬ r ∣ c a + s.val)
  rw [card_univ, Fintype.card_fin] at h
  rcases Nat.eq_zero_or_pos r with hr | hr
  · omega
  have hneg : ((univ : Finset (Fin r)).filter
      (fun s ↦ ¬ ∀ a < N, ¬ r ∣ c a + s.val)).card ≤ N := by
    refine (card_le_card (t := (range N).image
      (fun a ↦ (⟨(r - c a % r) % r, Nat.mod_lt _ hr⟩ : Fin r))) fun s hs ↦ ?_).trans
      (card_image_le.trans (card_range N).le)
    simp only [mem_filter, mem_univ, true_and, not_forall, not_not] at hs
    obtain ⟨a, ha, hd⟩ := hs
    exact mem_image.mpr ⟨a, mem_range.mpr ha, Fin.ext (eq_of_dvd_add s.isLt hd).symm⟩
  omega

/-! ## The masks -/

variable (v : String → Nat) (r : Nat)

/-- The first window's masks: residues avoiding `−c` for every address of the first lookup (the
paper's random start and first table mask in one). -/
def S0 : Type := {s : Fin r // ∀ a < 2 ^ v "w0", ¬ r ∣ iqChunk v 0 a + s.val}

/-- Point addition `m`'s table masks: residues avoiding `−c` for every address of its window. -/
def MT (m : Nat) : Type := {μ : Fin r // ∀ a < 2 ^ v "wWin", ¬ r ∣ iqChunk v (m + 1) a + μ.val}

noncomputable instance : Fintype (S0 v r) := Subtype.fintype _
noncomputable instance (m : Nat) : Fintype (MT v r m) := Subtype.fintype _

/-- **The paper's sample space**: the first window's mask, and for each point addition its table's
mask and its mask `R` below `p`. -/
abbrev Omega : Type := S0 v r × ((m : Fin (v "nWin")) → MT v r m × Fin (iqP v))


theorem card_S0_ge : r - 2 ^ v "w0" ≤ Fintype.card (S0 v r) := by
  show r - 2 ^ v "w0" ≤ Fintype.card {s : Fin r // ∀ a < 2 ^ v "w0", ¬ r ∣ iqChunk v 0 a + s.val}
  rw [Fintype.card_subtype]
  exact card_avoid_ge r _ (iqChunk v 0)

theorem card_MT_ge (m : Nat) : r - 2 ^ v "wWin" ≤ Fintype.card (MT v r m) := by
  show r - 2 ^ v "wWin" ≤
    Fintype.card {μ : Fin r // ∀ a < 2 ^ v "wWin", ¬ r ∣ iqChunk v (m + 1) a + μ.val}
  rw [Fintype.card_subtype]
  exact card_avoid_ge r _ (iqChunk v (m + 1))

variable {v r}

/-- The windows' masks of a sample: the first window's, then each point addition's table's. -/
def offOf (ω : Omega v r) (k : Nat) : Nat :=
  if k = 0 then ω.1.1.val else if h : k - 1 < v "nWin" then (ω.2 ⟨k - 1, h⟩).1.1.val else 0

/-- The masks `R` of a sample. -/
def ROf (ω : Omega v r) (m : Nat) : Nat :=
  if h : m < v "nWin" then (ω.2 ⟨m, h⟩).2.val else 0

/-- A sample's masks of the point additions other than `m`. -/
def restOf (m : Fin (v "nWin")) (ω : Omega v r) :
    (j : {j : Fin (v "nWin") // j ≠ m}) → MT v r j.1 × Fin (iqP v) := fun j ↦ ω.2 j.1

/-- The table masks of the point additions before `m`, summed, read from the others' masks. -/
def sigmaOf (m : Fin (v "nWin"))
    (rest : (j : {j : Fin (v "nWin") // j ≠ m}) → MT v r j.1 × Fin (iqP v)) : Nat :=
  ∑ i ∈ range m.val, if h : i < v "nWin" then
    (if h2 : (⟨i, h⟩ : Fin (v "nWin")) ≠ m then (rest ⟨⟨i, h⟩, h2⟩).1.1.val else 0) else 0

/-- **The masks before point addition `m`**: the first window's and the table masks before. -/
theorem offSum_eq (m : Fin (v "nWin")) (ω : Omega v r) :
    offSum (offOf ω) (m.val + 1) = ω.1.1.val + sigmaOf m (restOf m ω) := by
  unfold offSum sigmaOf
  rw [sum_range_succ', show offOf ω 0 = ω.1.1.val from ite_eq_left rfl, add_comm]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have him := mem_range.mp hi
  have hin : i < v "nWin" := lt_trans him m.isLt
  have hne : (⟨i, hin⟩ : Fin (v "nWin")) ≠ m := fun h ↦ by
    rw [← h] at him; exact lt_irrefl _ him
  rw [dite_eq_left hin, dite_eq_left hne]
  unfold offOf restOf
  rw [ite_eq_right (Nat.add_one_ne_zero i), dite_eq_left (by omega)]
  rfl

/-! ## A window's bad samples -/

/-- The window's modulus is the point's. -/
instance factWinPar (v : String → Nat) [h : Fact (iqP v).Prime] :
    Fact (Nat.Prime (2 ^ (winPar v).nb - (winPar v).K)) := h

section Window

variable [Fact (iqP v).Prime] {W : WeierstrassCurve.Affine (ZMod (iqP v))} {Gpt : W.Point}
  {aenv : Omega v r → ArrEnv}

/-- The address window `m + 1` reads from the exponent word `E`. -/
def addrOf (v : String → Nat) (m E : Nat) : Nat :=
  E % 2 ^ blkPos (iqWid v) (m + 2) / 2 ^ blkPos (iqWid v) (m + 1)

/-- The scalar the read bits before window `m + 1` stand for. -/
def cOf (v : String → Nat) (m E : Nat) : Nat :=
  iqVal v (blkPos (iqWid v) (m + 1)) (E % 2 ^ blkPos (iqWid v) (m + 1))

/-- The accumulator's point before point addition `m`. -/
noncomputable def Aof (Gpt : W.Point) (m : Fin (v "nWin")) (E : Nat) (ω : Omega v r) : W.Point :=
  (cOf v m E + offSum (offOf ω) (m.val + 1)) • Gpt

/-- The table's point point addition `m` adds. -/
noncomputable def Tof (Gpt : W.Point) (m : Fin (v "nWin")) (E : Nat) (ω : Omega v r) : W.Point :=
  (iqChunk v (m.val + 1) (addrOf v m E) + (ω.2 m).1.1.val) • Gpt

/-- **Point addition `m` is bad on a sample**: the windows before are good and its own is not. -/
def BadW (aenv : Omega v r → ArrEnv) (m : Fin (v "nWin")) (E : Nat) (ω : Omega v r) : Prop :=
  IqIntEx (aenv ω) v (m.val + 1) (E % 2 ^ blkPos (iqWid v) (m.val + 1)) ∧
    ¬ IqWinInt (aenv ω) v m.val (addrOf v m E)
      (iqPt (aenv ω) v (m.val + 1) (E % 2 ^ blkPos (iqWid v) (m.val + 1)))

/-- **A bad sample's points and mask fail the window's condition**: both points are affine, and
the triple of their coordinates and the mask is not `WinOk`. -/
theorem bad_imp (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (hM : ∀ ω, MaskedArrays (aenv ω) v W Gpt (offOf ω) (ROf ω)) (m : Fin (v "nWin")) {E : Nat}
    {ω : Omega v r} (h : BadW aenv m E ω) :
    Aof Gpt m E ω ≠ 0 ∧ Tof Gpt m E ω ≠ 0 ∧
      ¬ WinOk (winPar v) (ptC (Aof Gpt m E ω)).1.val (ptC (Aof Gpt m E ω)).2.val
        (ptC (Tof Gpt m E ω)).1.val (ptC (Tof Gpt m E ω)).2.val (ROf ω m.val) := by
  obtain ⟨hex, hw⟩ := h
  have hm := m.isLt
  obtain ⟨x, y, hP, hd, hPG⟩ := iqPt_traj ha₁ ha₂ ha₃ (hM ω).tab (m.val + 1) (by omega) (by omega)
    _ (Nat.mod_lt _ (by positivity)) hex
  have hA : Aof Gpt m E ω = .some x y hP := by
    unfold Aof cOf; rw [← hPG]
  have ha : addrOf v m E < 2 ^ v "wWin" := by
    unfold addrOf
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm (v "wWin"),
      show blkPos (iqWid v) (m.val + 1) + v "wWin" = blkPos (iqWid v) (m.val + 2) from rfl]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨htx, hty, hT, hTG⟩ := (hM ω).tab (m.val + 1) (by omega) (addrOf v m E)
    (by simpa [iqWid] using! ha)
  have hT' : Tof Gpt m E ω = .some _ _ hT := by
    unfold Tof; rw [hTG]
    congr 2
    unfold offOf; rw [ite_eq_right (Nat.add_one_ne_zero _), dite_eq_left (by omega)]
    rfl
  refine ⟨by rw [hA]; exact WeierstrassCurve.Affine.Point.some_ne_zero hP,
    by rw [hT']; exact WeierstrassCurve.Affine.Point.some_ne_zero hT, fun hok ↦ hw ?_⟩
  rw [hd]
  rw [hA, hT'] at hok
  simp only [ptC] at hok
  rw [ZMod.val_cast_of_lt htx, ZMod.val_cast_of_lt hty] at hok
  exact winInt_of (hM ω) hm ha (ZMod.val_lt x) (ZMod.val_lt y) hok

/-- The masks of the point additions other than `m`. -/
abbrev Rest (v : String → Nat) (r : Nat) (m : Fin (v "nWin")) : Type :=
  (j : {j : Fin (v "nWin") // j ≠ m}) → MT v r j.1 × Fin (iqP v)

/-- **A window's bad samples, counted**: each is sent, injectively, to its other masks and a
failing triple of the window (`WindowCount.card_not_winOk`), the accumulator's points of the first
mask and the table's points of the window's mask. -/
theorem card_bad_le (F : WinFacts (winPar v) W) (hord : addOrderOf Gpt = r)
    (hM : ∀ ω, MaskedArrays (aenv ω) v W Gpt (offOf ω) (ROf ω)) (m : Fin (v "nWin")) (E : Nat) :
    ((univ : Finset (Omega v r)).filter (BadW aenv m E)).card ≤
      Fintype.card (Rest v r m) * (Fintype.card (MT v r m) * iqP v * winA (winPar v) +
        Fintype.card (S0 v r) * Fintype.card (MT v r m) * winR (winPar v) +
        iqP v * (4 * (QD (winPar v) + QM (winPar v)))) := by
  set PA : Rest v r m → Finset (ZMod (iqP v) × ZMod (iqP v)) := fun rest ↦
    ((univ : Finset (S0 v r)).image
      (fun s ↦ ptC ((cOf v m E + (s.1.val + sigmaOf m rest)) • Gpt))).filter (· ∈ nsPts W)
    with hPA
  set PT : Finset (ZMod (iqP v) × ZMod (iqP v)) :=
    ((univ : Finset (MT v r m)).image
      (fun μ ↦ ptC ((iqChunk v (m.val + 1) (addrOf v m E) + μ.1.val) • Gpt))).filter
      (· ∈ nsPts W) with hPT
  have hPAs : ∀ rest, PA rest ⊆ nsPts W := fun rest q hq ↦ (mem_filter.mp hq).2
  have hPTs : PT ⊆ nsPts W := fun q hq ↦ (mem_filter.mp hq).2
  have hPAc : ∀ rest, (PA rest).card ≤ Fintype.card (S0 v r) := fun rest ↦
    (card_filter_le _ _).trans (card_image_le.trans (le_of_eq (card_univ)))
  have hPTc : PT.card ≤ Fintype.card (MT v r m) :=
    (card_filter_le _ _).trans (card_image_le.trans (le_of_eq (card_univ)))
  refine (card_le_card_of_injOn (t := (univ : Finset (Rest v r m)).sigma (fun rest ↦
      ((PA rest) ×ˢ (PT ×ˢ range (iqP v))).filter (fun z ↦
        ¬ WinOk (winPar v) z.1.1.val z.1.2.val z.2.1.1.val z.2.1.2.val z.2.2)))
    (fun ω ↦ (⟨restOf m ω, (ptC (Aof Gpt m E ω), ptC (Tof Gpt m E ω), ROf ω m.val)⟩ :
      Σ _ : Rest v r m, (ZMod (iqP v) × ZMod (iqP v)) × (ZMod (iqP v) × ZMod (iqP v)) × Nat))
    (fun ω hω ↦ ?_) (fun ω1 h1 ω2 h2 h ↦ ?_)).trans ?_
  · -- a bad sample's image is a failing triple
    have hω' : BadW aenv m E ω := (mem_filter.mp (mem_coe.mp hω)).2
    obtain ⟨hA, hT, hw⟩ := bad_imp F.a1 F.a2 F.a3 hM m hω'
    refine mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_product.mpr ⟨?_,
      mem_product.mpr ⟨?_, mem_range.mpr ?_⟩⟩, hw⟩⟩)
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨ω.1, mem_univ _, by
        beta_reduce; unfold Aof; rw [offSum_eq]⟩, ptC_mem hA⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨(ω.2 m).1, mem_univ _, rfl⟩, ptC_mem hT⟩
    · beta_reduce; unfold ROf; rw [dite_eq_left m.isLt]; exact (ω.2 m).2.isLt
  · -- the image determines the sample
    obtain ⟨hA1, hT1, -⟩ := bad_imp F.a1 F.a2 F.a3 hM m (mem_filter.mp (mem_coe.mp h1)).2
    obtain ⟨hA2, hT2, -⟩ := bad_imp F.a1 F.a2 F.a3 hM m (mem_filter.mp (mem_coe.mp h2)).2
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨hrest, hqA, hqT, hR⟩ := h
    have hrest' : ∀ j (hj : j ≠ m), ω1.2 j = ω2.2 j := fun j hj ↦ congrFun hrest ⟨j, hj⟩
    -- the window's table mask
    have hTe := ptC_inj hT1 hT2 hqT
    unfold Tof at hTe
    have hμ := smul_cancel hord (ω1.2 m).1.1.isLt (ω2.2 m).1.1.isLt hTe
    -- the window's mask
    have hRm : (ω1.2 m).2 = (ω2.2 m).2 := by
      unfold ROf at hR; rw [dite_eq_left m.isLt, dite_eq_left m.isLt] at hR; exact Fin.ext hR
    have hm : ω1.2 m = ω2.2 m := Prod.ext (Subtype.ext (Fin.ext hμ)) hRm
    -- the first window's mask
    have hAe := ptC_inj hA1 hA2 hqA
    unfold Aof at hAe
    rw [offSum_eq, offSum_eq, hrest, ← add_assoc, ← add_assoc,
      add_comm (cOf v m E) (ω1.1.1.val), add_comm (cOf v m E) (ω2.1.1.val), add_assoc,
      add_assoc, add_comm (ω1.1.1.val), add_comm (ω2.1.1.val)] at hAe
    have hs := smul_cancel hord ω1.1.1.isLt ω2.1.1.isLt hAe
    refine Prod.ext (Subtype.ext (Fin.ext hs)) (funext fun j ↦ ?_)
    by_cases hj : j = m
    · subst hj; exact hm
    · exact hrest' j hj
  · rw [card_sigma]
    refine (sum_le_sum fun rest _ ↦ (card_not_winOk F (PA rest) PT (hPAs rest) hPTs).trans
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPTc))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hPAc rest) hPTc))) le_rfl)).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    exact le_rfl

/-- **The sample space's size**: the first window's masks, point addition `m`'s, and the others'. -/
theorem card_omega (m : Fin (v "nWin")) :
    Fintype.card (Omega v r) =
      Fintype.card (S0 v r) * (Fintype.card (MT v r m) * iqP v) * Fintype.card (Rest v r m) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.prod_eq_mul_prod_subtype_ne
    (fun j : Fin (v "nWin") ↦ Fintype.card (MT v r j × Fin (iqP v))) m, Fintype.card_pi,
    Fintype.card_prod, Fintype.card_fin]
  ring

/-- **A failing integer event fails at one of the windows' bad samples.** -/
theorem card_fail_le (E : Nat) (hE : E < 2 ^ blkPos (iqWid v) (v "nWin" + 1)) :
    ((univ : Finset (Omega v r)).filter
      (fun ω ↦ ¬ IqIntEx (aenv ω) v (v "nWin" + 1) E)).card ≤
      ∑ m : Fin (v "nWin"), ((univ : Finset (Omega v r)).filter (BadW aenv m E)).card := by
  refine (card_le_card fun ω hω ↦ ?_).trans card_biUnion_le
  simp only [mem_filter, mem_univ, true_and] at hω
  obtain ⟨m, hm, h1, h2⟩ := first_bad_window (v "nWin" + 1) E hE hω
  exact mem_biUnion.mpr ⟨⟨m, by omega⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩

/-- **The probability over the paper's masks that the integer event fails**: at most the sum over
the point additions of `winA/|S₀| + winR/p + 4·(QD + QM)/(|S₀|·|M_m|)`. -/
theorem prob_fail_le (F : WinFacts (winPar v) W) (hord : addOrderOf Gpt = r)
    (hM : ∀ ω, MaskedArrays (aenv ω) v W Gpt (offOf ω) (ROf ω)) (E : Nat)
    (hE : E < 2 ^ blkPos (iqWid v) (v "nWin" + 1)) :
    (((univ : Finset (Omega v r)).filter
      (fun ω ↦ ¬ IqIntEx (aenv ω) v (v "nWin" + 1) E)).card : ℝ) / Fintype.card (Omega v r) ≤
      ∑ m : Fin (v "nWin"), ((winA (winPar v) : ℝ) / Fintype.card (S0 v r) +
        (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) /
          (Fintype.card (S0 v r) * Fintype.card (MT v r m))) := by
  have hsum : (((univ : Finset (Omega v r)).filter
      (fun ω ↦ ¬ IqIntEx (aenv ω) v (v "nWin" + 1) E)).card : ℝ) ≤
      ∑ m : Fin (v "nWin"), ((Fintype.card (Rest v r m) *
        (Fintype.card (MT v r m) * iqP v * winA (winPar v) +
          Fintype.card (S0 v r) * Fintype.card (MT v r m) * winR (winPar v) +
          iqP v * (4 * (QD (winPar v) + QM (winPar v)))) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_fail_le E hE).trans
      (sum_le_sum fun m _ ↦ card_bad_le F hord hM m E)
  rcases Nat.eq_zero_or_pos (Fintype.card (Omega v r)) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    exact sum_nonneg fun m _ ↦ by positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [mul_comm, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    have hc := card_omega (v := v) (r := r) m
    rw [hc] at hpos
    have hS : 0 < Fintype.card (S0 v r) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (S0 v r)) with h | h
      · rw [h] at hpos; simp at hpos
      · exact h
    have hMm : 0 < Fintype.card (MT v r m) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (MT v r m)) with h | h
      · rw [h] at hpos; simp at hpos
      · exact h
    have hp : 0 < iqP v := (Fact.out : (iqP v).Prime).pos
    rw [hc]
    push_cast
    field_simp

/-- **The failure bound over the paper's masks**, uniformly weighted: every exponent word's
integer event fails with probability at most `nWin·(winA/S + winR/p + 4·(QD + QM)/(S·M))`, `S` and
`M` lower bounds on the number of first-window and table masks. -/
theorem hp_masks (F : WinFacts (winPar v) W) (hord : addOrderOf Gpt = r)
    (hM : ∀ ω, MaskedArrays (aenv ω) v W Gpt (offOf ω) (ROf ω)) (Smin Mmin : Nat)
    (hS : Smin ≤ Fintype.card (S0 v r)) (hMm : ∀ m : Fin (v "nWin"), Mmin ≤ Fintype.card (MT v r m))
    (hSp : 0 < Smin) (hMp : 0 < Mmin) (E : Nat) (hE : E < 2 ^ blkPos (iqWid v) (v "nWin" + 1)) :
    ∑ ω : Omega v r, (1 / (Fintype.card (Omega v r) : ℝ)) *
        (if IqIntEx (aenv ω) v (v "nWin" + 1) E then 0 else 1) ≤
      (v "nWin" : ℝ) * ((winA (winPar v) : ℝ) / Smin + (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) / (Smin * Mmin)) := by
  have hsum : ∑ ω : Omega v r, (1 / (Fintype.card (Omega v r) : ℝ)) *
      (if IqIntEx (aenv ω) v (v "nWin" + 1) E then 0 else 1) =
      (((univ : Finset (Omega v r)).filter
        (fun ω ↦ ¬ IqIntEx (aenv ω) v (v "nWin" + 1) E)).card : ℝ) /
        Fintype.card (Omega v r) := by
    rw [← mul_sum, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one,
      one_div_mul_eq_div]
  rw [hsum]
  refine (prob_fail_le F hord hM E hE).trans ?_
  have hS' : (0 : ℝ) < Smin := by exact_mod_cast hSp
  have hM' : (0 : ℝ) < Mmin := by exact_mod_cast hMp
  calc ∑ m : Fin (v "nWin"), ((winA (winPar v) : ℝ) / Fintype.card (S0 v r) +
        (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) /
          (Fintype.card (S0 v r) * Fintype.card (MT v r m)))
      ≤ ∑ _m : Fin (v "nWin"), ((winA (winPar v) : ℝ) / Smin + (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) / (Smin * Mmin)) := by
        refine sum_le_sum fun m _ ↦ ?_
        have hSc : (Smin : ℝ) ≤ Fintype.card (S0 v r) := by exact_mod_cast hS
        have hMc : (Mmin : ℝ) ≤ Fintype.card (MT v r m) := by exact_mod_cast hMm m
        refine add_le_add (add_le_add ?_ le_rfl) ?_
        · exact div_le_div_of_nonneg_left (by positivity) hS' hSc
        · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hSc hMc hM'.le (by positivity))
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Window

end FormalRV.Audit.IonQ.Failure
