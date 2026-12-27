import FormalRV.Compile.Passes.Ccz.CczChain
import FormalRV.Compile.Passes.Ccz.CczSource

/-!
# Pairing ppmc's `CCZ` branches with the teleportation's (docs §8.12)

A source branch is a tuple of seven units' outcomes (`Fusion.TBits`), of weight
`4⁻⁷ · ¼` per quarter that runs.  It is paired (`cczPhi`) with the target branch whose surgery
outcomes are the first three units' first outcomes, whose readout outcomes are their second, and
whose fired fix-ups' outcomes are the unit's quarter outcomes and the second outcome of unit
`4`, `5` or `6`; it takes the part `cczPart` of that branch.  `ccz_fibre`: the parts of every
target branch sum to one, since the sum over its source branches factorises over the units.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.Compile.Passes.Fusion (TBits tbitsL tbWt quadB)

instance instDecEqUnitP : DecidableEq Unit := fun a b ↦ isTrue (by cases a; cases b; rfl)
instance instDecEqI6 : DecidableEq I6 := instDecidableEqProd
instance instDecEqI6B3 : DecidableEq (I6 × (Bool × Bool × Bool)) := instDecidableEqProd
instance instDecEqI8 : DecidableEq ((I6 × (Bool × Bool × Bool)) × (Bool × Bool × Bool)) :=
  instDecidableEqProd
instance instDecEqI9 : DecidableEq I9 := instDecidableEqProd

/-- A unit's outcomes in a tuple. -/
def tbAt (bs : List TBits) (n : Nat) : TBits := bs.getD n ⟨false, false, false, false, false, false⟩

/-- **The target branch a source branch is paired with.** -/
def cczPhi (bs : List TBits) : I9 :=
  ((((((((((), (tbAt bs 0).x), (tbAt bs 1).x), (tbAt bs 2).x), (tbAt bs 0).z),
      (tbAt bs 1).z), (tbAt bs 2).z),
    ((tbAt bs 0).q₀, (tbAt bs 0).q₁, if (tbAt bs 0).x then (tbAt bs 3).z else false)),
    ((tbAt bs 1).q₀, (tbAt bs 1).q₁, if (tbAt bs 1).x then (tbAt bs 4).z else false)),
    ((tbAt bs 2).q₀, (tbAt bs 2).q₁, if (tbAt bs 2).x then (tbAt bs 5).z else false))

/-- The units' outcome lists: the fourth to sixth are negative. -/
def cczLs : List (List TBits) :=
  [tbitsL false, tbitsL false, tbitsL false, tbitsL true, tbitsL true, tbitsL true, tbitsL false]

/-- The units' branch weights. -/
noncomputable def cczWs : List (TBits → ℂ) :=
  [tbWt false, tbWt false, tbWt false, tbWt true, tbWt true, tbWt true, tbWt false]

/-- The weight of the target branch a source branch is paired with. -/
noncomputable def cczPhiWt (bs : List TBits) : ℂ :=
  cczWt (cma (cczPhi bs).1.1.1) (cmb (cczPhi bs).1.1.1) (cmc (cczPhi bs).1.1.1)

/-- **The part of its target branch a source branch takes**: the ratio of their weights. -/
noncomputable def cczPart (bs : List TBits) : ℂ := Layout.prodEval cczWs bs / cczPhiWt bs

theorem cczWt_ne (ma mb mc : Bool) : cczWt ma mb mc ≠ 0 := by
  cases ma <;> cases mb <;> cases mc <;> simp [cczWt]

theorem cczPart_mul (bs : List TBits) : cczPart bs * cczPhiWt bs = Layout.prodEval cczWs bs :=
  div_mul_cancel₀ _ (cczWt_ne _ _ _)

theorem mem_prodL_cons {α : Type*} {L : List α} {Ls : List (List α)} {bs : List α} :
    bs ∈ prodL (L :: Ls) ↔ ∃ a ∈ L, ∃ t ∈ prodL Ls, bs = a :: t := by
  simp only [prodL, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, t, ht, rfl⟩; exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩; exact ⟨a, ha, t, ht, rfl⟩

theorem mem_prodL7 {bs : List TBits} (h : bs ∈ prodL cczLs) :
    ∃ b₁ ∈ tbitsL false, ∃ b₂ ∈ tbitsL false, ∃ b₃ ∈ tbitsL false, ∃ b₄ ∈ tbitsL true,
      ∃ b₅ ∈ tbitsL true, ∃ b₆ ∈ tbitsL true, ∃ b₇ ∈ tbitsL false,
        bs = [b₁, b₂, b₃, b₄, b₅, b₆, b₇] := by
  obtain ⟨b₁, h₁, t₁, ht₁, rfl⟩ := mem_prodL_cons.mp h
  obtain ⟨b₂, h₂, t₂, ht₂, rfl⟩ := mem_prodL_cons.mp ht₁
  obtain ⟨b₃, h₃, t₃, ht₃, rfl⟩ := mem_prodL_cons.mp ht₂
  obtain ⟨b₄, h₄, t₄, ht₄, rfl⟩ := mem_prodL_cons.mp ht₃
  obtain ⟨b₅, h₅, t₅, ht₅, rfl⟩ := mem_prodL_cons.mp ht₄
  obtain ⟨b₆, h₆, t₆, ht₆, rfl⟩ := mem_prodL_cons.mp ht₅
  obtain ⟨b₇, h₇, t₇, ht₇, rfl⟩ := mem_prodL_cons.mp ht₆
  simp only [prodL, List.mem_singleton] at ht₇
  subst ht₇
  exact ⟨b₁, h₁, b₂, h₂, b₃, h₃, b₄, h₄, b₅, h₅, b₆, h₆, b₇, h₇, rfl⟩

/-- Every source branch's target branch is one of the teleportation's. -/
theorem cczPhi_mem {bs : List TBits} (h : bs ∈ prodL cczLs) : cczPhi bs ∈ cczJ := by
  obtain ⟨b₁, h₁, b₂, h₂, b₃, h₃, b₄, -, b₅, -, b₆, -, b₇, -, rfl⟩ := mem_prodL7 h
  have hv : ∀ {b : TBits} (e : Bool), b ∈ tbitsL false → b.x = false →
      (b.q₀, b.q₁, if b.x then e else false) = (false, false, false) := by
    intro b e hb hx
    obtain ⟨h0, -⟩ := Fusion.mem_tbitsL hb
    obtain ⟨hq₀, hq₁⟩ := h0 hx
    simp [hq₀, hq₁, hx]
  exact mem_cczJ _ _ _ _ (fun hx ↦ hv _ h₁ hx) (fun hx ↦ hv _ h₂ hx) (fun hx ↦ hv _ h₃ hx)

theorem sum_filter_ite {α : Type*} (P : α → Prop) [DecidablePred P] (f : α → ℂ) :
    ∀ l : List α, ((l.filter fun x ↦ decide (P x)).map f).sum =
      (l.map fun x ↦ if P x then f x else 0).sum
  | [] => rfl
  | x :: l => by
      by_cases hx : P x
      · simp [hx, sum_filter_ite P f l]
      · simp [hx, sum_filter_ite P f l]

theorem ite_mul_ite {p q : Prop} [Decidable p] [Decidable q] (a b : ℂ) :
    (if p then a else 0) * (if q then b else 0) = if p ∧ q then a * b else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ite_ne_zero' {c : Prop} [Decidable c] {w : ℂ} (h : (if c then w else 0) ≠ 0) : c := by
  by_contra hc
  rw [ite_eq_right hc] at h
  exact h rfl

theorem ite_cases {C : Prop} [Decidable C] {x W : ℂ} (h₁ : C → x = W) (h₂ : ¬ C → x = 0) :
    x = if C then W else 0 := by
  by_cases hC : C
  · rw [ite_eq_left hC]; exact h₁ hC
  · rw [ite_eq_right hC]; exact h₂ hC

set_option maxHeartbeats 4000000 in
/-- **The parts of a target branch sum to one.** -/
theorem ccz_fibre (j : I9) (hj : j ∈ cczJ) :
    (((prodL cczLs).filter (fun bs ↦ decide (cczPhi bs = j))).map cczPart).sum = 1 := by
  obtain ⟨hv₁, hv₂, hv₃⟩ := mem_cczJ_inv hj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟩, ma⟩, mb⟩, mc⟩, sx⟩, sy⟩, sz⟩, ⟨a₁, β₁, e₁⟩⟩, ⟨a₂, β₂, e₂⟩⟩, ⟨a₃, β₃, e₃⟩⟩ := j
  simp only [cma, cmb, cmc, Prod.mk.injEq] at hv₁ hv₂ hv₃
  -- the conditions, one per unit
  set g₁ : TBits → ℂ := fun b ↦
    if b.x = ma ∧ b.z = sx ∧ b.q₀ = a₁ ∧ b.q₁ = β₁ then tbWt false b else 0 with hg₁
  set g₂ : TBits → ℂ := fun b ↦
    if b.x = mb ∧ b.z = sy ∧ b.q₀ = a₂ ∧ b.q₁ = β₂ then tbWt false b else 0 with hg₂
  set g₃ : TBits → ℂ := fun b ↦
    if b.x = mc ∧ b.z = sz ∧ b.q₀ = a₃ ∧ b.q₁ = β₃ then tbWt false b else 0 with hg₃
  set g₄ : TBits → ℂ := fun b ↦ if (if ma then b.z else false) = e₁ then tbWt true b else 0 with hg₄
  set g₅ : TBits → ℂ := fun b ↦ if (if mb then b.z else false) = e₂ then tbWt true b else 0 with hg₅
  set g₆ : TBits → ℂ := fun b ↦ if (if mc then b.z else false) = e₃ then tbWt true b else 0 with hg₆
  have hiff : ∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : TBits,
      cczPhi [b₁, b₂, b₃, b₄, b₅, b₆, b₇] =
        ((((((((((), ma), mb), mc), sx), sy), sz), (a₁, β₁, e₁)), (a₂, β₂, e₂)), (a₃, β₃, e₃)) ↔
      (b₁.x = ma ∧ b₁.z = sx ∧ b₁.q₀ = a₁ ∧ b₁.q₁ = β₁) ∧
      (b₂.x = mb ∧ b₂.z = sy ∧ b₂.q₀ = a₂ ∧ b₂.q₁ = β₂) ∧
      (b₃.x = mc ∧ b₃.z = sz ∧ b₃.q₀ = a₃ ∧ b₃.q₁ = β₃) ∧
      (if ma then b₄.z else false) = e₁ ∧ (if mb then b₅.z else false) = e₂ ∧
      (if mc then b₆.z else false) = e₃ := by
    intro b₁ b₂ b₃ b₄ b₅ b₆ b₇
    simp only [cczPhi, tbAt, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq,
      true_and, and_assoc]
    constructor
    · rintro ⟨h1x, h2x, h3x, h1z, h2z, h3z, h1a, h1b, h1e, h2a, h2b, h2e, h3a, h3b, h3e⟩
      subst h1x h2x h3x
      exact ⟨rfl, h1z, h1a, h1b, rfl, h2z, h2a, h2b, rfl, h3z, h3a, h3b, h1e, h2e, h3e⟩
    · rintro ⟨h1x, h1z, h1a, h1b, h2x, h2z, h2a, h2b, h3x, h3z, h3a, h3b, h1e, h2e, h3e⟩
      subst h1x h2x h3x
      exact ⟨rfl, rfl, rfl, h1z, h2z, h3z, h1a, h1b, h1e, h2a, h2b, h2e, h3a, h3b, h3e⟩
  have hpt : ∀ bs ∈ prodL cczLs,
      (if cczPhi bs = ((((((((((), ma), mb), mc), sx), sy), sz), (a₁, β₁, e₁)), (a₂, β₂, e₂)),
          (a₃, β₃, e₃)) then cczPart bs else 0) =
        Layout.prodEval [g₁, g₂, g₃, g₄, g₅, g₆, tbWt false] bs * (cczWt ma mb mc)⁻¹ := by
    intro bs hbs
    obtain ⟨b₁, -, b₂, -, b₃, -, b₄, -, b₅, -, b₆, -, b₇, -, rfl⟩ := mem_prodL7 hbs
    have hprod : Layout.prodEval [g₁, g₂, g₃, g₄, g₅, g₆, tbWt false] [b₁, b₂, b₃, b₄, b₅, b₆, b₇] =
        if cczPhi [b₁, b₂, b₃, b₄, b₅, b₆, b₇] =
          ((((((((((), ma), mb), mc), sx), sy), sz), (a₁, β₁, e₁)), (a₂, β₂, e₂)), (a₃, β₃, e₃))
        then Layout.prodEval cczWs [b₁, b₂, b₃, b₄, b₅, b₆, b₇] else 0 := by
      rw [if_congr (hiff b₁ b₂ b₃ b₄ b₅ b₆ b₇) rfl rfl]
      refine ite_cases (fun hC ↦ ?_) (fun hC ↦ ?_)
      · obtain ⟨⟨h1x, h1z, h1a, h1b⟩, ⟨h2x, h2z, h2a, h2b⟩, ⟨h3x, h3z, h3a, h3b⟩, h4, h5, h6⟩ := hC
        simp only [Layout.prodEval, cczWs, hg₁, hg₂, hg₃, hg₄, hg₅, hg₆, h1x, h1z, h1a, h1b, h2x,
          h2z, h2a, h2b, h3x, h3z, h3a, h3b, h4, h5, h6, and_self, ite_true, mul_one]
      · simp only [Layout.prodEval, hg₁, hg₂, hg₃, hg₄, hg₅, hg₆, mul_one]
        by_contra hne
        apply hC
        simp only [mul_ne_zero_iff] at hne
        obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := hne
        exact ⟨ite_ne_zero' n1, ite_ne_zero' n2, ite_ne_zero' n3, ite_ne_zero' n4, ite_ne_zero' n5,
          ite_ne_zero' n6⟩
    rw [hprod]
    split_ifs with h
    · rw [cczPart, cczPhiWt, h, div_eq_mul_inv]
      rfl
    · simp
  rw [sum_filter_ite, List.map_congr_left hpt, List.sum_map_mul_right,
    sum_prodL cczLs [g₁, g₂, g₃, g₄, g₅, g₆, tbWt false] rfl]
  -- the seven factors
  have hS₁ : ((tbitsL false).map g₁).sum = 1 / 4 * (if ma then 1 / 4 else 1) := by
    rw [hg₁]
    cases ma
    · obtain ⟨rfl, rfl, -⟩ := hv₁ rfl
      cases sx <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
    · cases sx <;> cases a₁ <;> cases β₁ <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
  have hS₂ : ((tbitsL false).map g₂).sum = 1 / 4 * (if mb then 1 / 4 else 1) := by
    rw [hg₂]
    cases mb
    · obtain ⟨rfl, rfl, -⟩ := hv₂ rfl
      cases sy <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
    · cases sy <;> cases a₂ <;> cases β₂ <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
  have hS₃ : ((tbitsL false).map g₃).sum = 1 / 4 * (if mc then 1 / 4 else 1) := by
    rw [hg₃]
    cases mc
    · obtain ⟨rfl, rfl, -⟩ := hv₃ rfl
      cases sz <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
    · cases sz <;> cases a₃ <;> cases β₃ <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
  have hS₄ : ((tbitsL true).map g₄).sum = if ma then 1 / 2 else 1 := by
    rw [hg₄]
    cases ma
    · obtain ⟨-, -, rfl⟩ := hv₁ rfl
      simp [tbitsL, Fusion.quadB, tbWt]; norm_num
    · cases e₁ <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
  have hS₅ : ((tbitsL true).map g₅).sum = if mb then 1 / 2 else 1 := by
    rw [hg₅]
    cases mb
    · obtain ⟨-, -, rfl⟩ := hv₂ rfl
      simp [tbitsL, Fusion.quadB, tbWt]; norm_num
    · cases e₂ <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
  have hS₆ : ((tbitsL true).map g₆).sum = if mc then 1 / 2 else 1 := by
    rw [hg₆]
    cases mc
    · obtain ⟨-, -, rfl⟩ := hv₃ rfl
      simp [tbitsL, Fusion.quadB, tbWt]; norm_num
    · cases e₃ <;> simp [tbitsL, Fusion.quadB, tbWt] <;> norm_num
  have hS₇ : ((tbitsL false).map (tbWt false)).sum = 1 := by
    simp [tbitsL, Fusion.quadB, tbWt]; norm_num
  simp only [cczLs, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil]
  rw [hS₁, hS₂, hS₃, hS₄, hS₅, hS₆, hS₇]
  cases ma <;> cases mb <;> cases mc <;> simp [cczWt] <;> norm_num

end FormalRV.Compile.Passes.Layout
