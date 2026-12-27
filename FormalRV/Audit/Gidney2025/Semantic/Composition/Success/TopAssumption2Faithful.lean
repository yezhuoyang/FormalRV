import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopAssumption2
import FormalRV.Shor.EkeraHastad.ModularFourier
import FormalRV.QParamSpec.Basis.Readout.AdaptiveReadout

/-!
# Faithfulness of the ideal masked mass (theorem T8)

This module proves theorem T8 of finding S2, stage 6. `maskedIdealMass u` (`TopAssumption2`) is defined
on the instance's values only; with no mask (`maskBits = 0`) and no truncation (`shT = 0`) it is the
Ekerå–Håstad good-pair probability `idealMass u`:

  `maskedIdealMass_unmasked : maskedIdealMass u = idealMass u`.

## The route

The frequency word `M < 2^(mx+my)` is the pair `j = M mod 2^mx`, `k = M div 2^mx`
(`sum_range_pow_add_split`). For one `M` (`maskedIdealMass_fibres_unmasked`) the exponent word `y < 2^m`
is the pair `a = y mod 2^mx`, `b = y div 2^mx`; the measured word `eI u (y, 0)` is the residue
`g^a · h^b mod N`, whose cast to `ZMod N` is the unit label `g^(a − d·b)` because `h · g^d ≡ 1`
(`unitLabel_eq_natCast`); the kernel `kappa u y M` is the conjugate of the amplitude of
`ModularFourier.modular_fourier_sum_eq_ehProb` times `2^m` (`neg_phase_eq_conj_phase`), and conjugating
every term leaves `normSq` of a sum (`normSq_sum_conj_div`); an output word outside the image of the
label has an empty fibre (`sum_normSq_fibres_reindex`). Finite sums only; no program object.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)

/-- `U^(a − d·b) = U^a · ((U^d)⁻¹)^b` in a group. -/
private theorem zpow_sub_mul_inv_pow {G : Type*} [Group G] (U : G) (a d b : ℕ) :
    U ^ ((a : ℤ) - (d : ℤ) * (b : ℤ)) = U ^ a * ((U ^ d)⁻¹) ^ b := by
  rw [inv_pow, ← pow_mul,
    show (d : ℤ) * (b : ℤ) = ((d * b : ℕ) : ℤ) from (Nat.cast_mul d b).symm,
    zpow_natCast_sub_natCast, div_eq_mul_inv]

/-- With `h · g^d ≡ 1 (mod N)` the unit label `g^(a − d·b)` is the cast of the residue
`g^a · h^b mod N`. -/
private theorem unitLabel_eq_natCast (g h N d : ℕ) (hg : g.Coprime N)
    (hh : h * g ^ d % N = 1) (a b : ℕ) :
    ((ZMod.unitOfCoprime g hg ^ ((a : ℤ) - (d : ℤ) * (b : ℤ)) : (ZMod N)ˣ) : ZMod N) =
      ((g ^ a * h ^ b % N : ℕ) : ZMod N) := by
  have e1 : ((h * g ^ d % N : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := congrArg Nat.cast hh
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at e1
  have e2 : (h : ZMod N) * ((ZMod.unitOfCoprime g hg ^ d : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    exact e1
  have e3 : (h : ZMod N) = (((ZMod.unitOfCoprime g hg ^ d)⁻¹ : (ZMod N)ˣ) : ZMod N) :=
    Units.eq_inv_of_mul_eq_one_right e2
  rw [zpow_sub_mul_inv_pow (ZMod.unitOfCoprime g hg) a d b, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← e3, ZMod.coe_unitOfCoprime,
    ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

/-- The negative Fourier phase of a pair is the conjugate of its positive phase. -/
private theorem neg_phase_eq_conj_phase (Q L a b j k : ℕ) :
    Complex.exp (((-(2 * Real.pi *
        ((a : ℝ) * j / (2 : ℝ) ^ Q + (b : ℝ) * k / (2 : ℝ) ^ L)) : ℝ) : ℂ) * Complex.I) =
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((((a * j : ℕ)) : ℂ) / (2 : ℂ) ^ Q + (((b * k : ℕ)) : ℂ) / (2 : ℂ) ^ L))) := by
  have hx : 2 * (Real.pi : ℂ) * Complex.I *
        ((((a * j : ℕ)) : ℂ) / (2 : ℂ) ^ Q + (((b * k : ℕ)) : ℂ) / (2 : ℂ) ^ L) =
      (((2 * Real.pi * ((a : ℝ) * j / (2 : ℝ) ^ Q + (b : ℝ) * k / (2 : ℝ) ^ L) : ℝ)) : ℂ) *
        Complex.I := by
    push_cast
    ring
  rw [hx, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  rw [Complex.ofReal_neg]
  ring

/-- Conjugating every term and dividing it by a real `D` divides `normSq` of the sum by `D²`. -/
private theorem normSq_sum_conj_div {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (D : ℝ)
    (h : ∀ x ∈ s, g x = (starRingEnd ℂ) (f x) / (D : ℂ)) :
    Complex.normSq (∑ x ∈ s, g x) = Complex.normSq (∑ x ∈ s, f x) / (D * D) := by
  have hs : ∑ x ∈ s, (starRingEnd ℂ) (f x) = (starRingEnd ℂ) (∑ x ∈ s, f x) :=
    (map_sum (starRingEnd ℂ) f s).symm
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, hs, Complex.normSq_div, Complex.normSq_conj,
    Complex.normSq_ofReal]

/-- The fibre masses of a natural label `F < N`, summed over every `e0 < N`, are the fibre masses
of a label `lab = c ∘ F` summed over its image, when `c` is injective below `N`: a value outside
the image has an empty fibre. The amplitudes `g` are the conjugates of `f` over a real `D`. -/
private theorem sum_normSq_fibres_reindex {ι Z : Type*} [DecidableEq Z] (s : Finset ι) (N : ℕ)
    (F : ι → ℕ) (lab : ι → Z) (c : ℕ → Z)
    (hF : ∀ x ∈ s, F x < N) (hlab : ∀ x ∈ s, lab x = c (F x))
    (hc : ∀ a, a < N → ∀ b, b < N → c a = c b → a = b)
    (f g : ι → ℂ) (D : ℝ) (hfg : ∀ x ∈ s, g x = (starRingEnd ℂ) (f x) / (D : ℂ)) :
    ∑ e0 ∈ Finset.range N,
        Complex.normSq (∑ x ∈ s.filter (fun x ↦ F x = e0), f x) / (D * D) =
      ∑ z ∈ s.image lab, Complex.normSq (∑ x ∈ s.filter (fun x ↦ lab x = z), g x) := by
  have h1 : ∑ e0 ∈ Finset.range N,
        Complex.normSq (∑ x ∈ s.filter (fun x ↦ F x = e0), f x) / (D * D) =
      ∑ e0 ∈ s.image F,
        Complex.normSq (∑ x ∈ s.filter (fun x ↦ F x = e0), f x) / (D * D) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_range.mpr (hF x hx)
    · intro e _ hnot
      have hempty : s.filter (fun x ↦ F x = e) = ∅ :=
        Finset.filter_eq_empty_iff.mpr
          (fun x hx hxe ↦ hnot (Finset.mem_image.mpr ⟨x, hx, hxe⟩))
      rw [hempty, Finset.sum_empty, Complex.normSq_zero, zero_div]
  refine h1.trans ?_
  refine Finset.sum_nbij c ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨x, hx, hlab x hx⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact hc _ (hF x hx) _ (hF y hy) hab
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact ⟨F x, Finset.mem_coe.mpr (Finset.mem_image_of_mem F hx), (hlab x hx).symm⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    have hfilter : s.filter (fun y ↦ lab y = c (F x)) = s.filter (fun y ↦ F y = F x) := by
      refine Finset.filter_congr (fun y hy ↦ ?_)
      rw [hlab y hy]
      exact ⟨fun hyx ↦ hc _ (hF y hy) _ (hF x hx) hyx, fun hyx ↦ congrArg c hyx⟩
    rw [hfilter, normSq_sum_conj_div (s.filter (fun y ↦ F y = F x)) f g D
      (fun y hy ↦ hfg y (Finset.mem_filter.mp hy).1)]

/-- A word `M < 2^(a+b)` is the pair `M mod 2^a < 2^a`, `M div 2^a < 2^b`. -/
private theorem sum_range_pow_add_split (a b : ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ M ∈ Finset.range (2 ^ (a + b)), G (M % 2 ^ a) (M / 2 ^ a) =
      ∑ j ∈ Finset.range (2 ^ a), ∑ k ∈ Finset.range (2 ^ b), G j k := by
  calc ∑ M ∈ Finset.range (2 ^ (a + b)), G (M % 2 ^ a) (M / 2 ^ a)
      = ∑ M ∈ Finset.range (2 ^ a * 2 ^ b), G (M % 2 ^ a) (M / 2 ^ a) := by rw [pow_add]
    _ = ∑ k ∈ Finset.range (2 ^ b), ∑ j ∈ Finset.range (2 ^ a),
          G ((j + 2 ^ a * k) % 2 ^ a) ((j + 2 ^ a * k) / 2 ^ a) :=
        FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ a)
          (fun M ↦ G (M % 2 ^ a) (M / 2 ^ a)) (2 ^ b)
    _ = ∑ k ∈ Finset.range (2 ^ b), ∑ j ∈ Finset.range (2 ^ a), G j k := by
        refine Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
        have hj' : j < 2 ^ a := Finset.mem_range.mp hj
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj',
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hj', Nat.zero_add]
    _ = ∑ j ∈ Finset.range (2 ^ a), ∑ k ∈ Finset.range (2 ^ b), G j k := Finset.sum_comm

/-- The fibre masses of the two-base residue `g^a · h^b mod N` over the exponent rectangle, read
by the positive Fourier kernel, are `ehProb`: `ModularFourier.modular_fourier_sum_eq_ehProb` with
the unit labels replaced by the residues (`h · g^d ≡ 1`) and the amplitudes by their conjugates. -/
private theorem pair_fibres_eq_ehProb (g h N ℓ m Q d j k : ℕ) (hQ : ℓ + m = Q)
    (hg : g.Coprime N) (hN : 1 < N) (hh : h * g ^ d % N = 1) (hd : d < 2 ^ m)
    (hguard : ∀ t : ℕ, t < 2 ^ Q + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1) :
    ∑ e0 ∈ Finset.range N,
        Complex.normSq (∑ ab ∈ ((Finset.range (2 ^ Q)).product (Finset.range (2 ^ ℓ))).filter
            (fun ab : ℕ × ℕ ↦ g ^ ab.1 * h ^ ab.2 % N = e0),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((((ab.1 * j : ℕ)) : ℂ) / (2 : ℂ) ^ Q + (((ab.2 * k : ℕ)) : ℂ) / (2 : ℂ) ^ ℓ))) /
          ((2 : ℝ) ^ (2 * ℓ + m) * (2 : ℝ) ^ (2 * ℓ + m)) =
      ehProb ℓ m d j k := by
  subst hQ
  have key := FormalRV.Shor.EkeraHastad.ModularFourier.modular_fourier_sum_eq_ehProb
    g N ℓ m d j k hg hN hd hguard
  dsimp only at key
  have hF : ∀ ab : ℕ × ℕ, g ^ ab.1 * h ^ ab.2 % N < N :=
    fun ab ↦ Nat.mod_lt _ (by omega)
  have hlab : ∀ ab : ℕ × ℕ,
      ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * (ab.2 : ℤ)) : (ZMod N)ˣ) : ZMod N) =
        ((g ^ ab.1 * h ^ ab.2 % N : ℕ) : ZMod N) :=
    fun ab ↦ unitLabel_eq_natCast g h N d hg hh ab.1 ab.2
  have hc : ∀ a : ℕ, a < N → ∀ b : ℕ, b < N → (a : ZMod N) = (b : ZMod N) → a = b := by
    intro a ha b hb hab
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    exact hab
  have hfg : ∀ ab : ℕ × ℕ,
      Complex.exp (((-(2 * Real.pi *
        ((ab.1 : ℝ) * j / (2 : ℝ) ^ (ℓ + m) + (ab.2 : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
          Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ) =
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((((ab.1 * j : ℕ)) : ℂ) / (2 : ℂ) ^ (ℓ + m) +
            (((ab.2 * k : ℕ)) : ℂ) / (2 : ℂ) ^ ℓ))) /
        (((2 : ℝ) ^ (2 * ℓ + m) : ℝ) : ℂ) := by
    intro ab
    rw [neg_phase_eq_conj_phase (ℓ + m) ℓ ab.1 ab.2 j k, Complex.ofReal_pow]
  refine Eq.trans (sum_normSq_fibres_reindex _ N
    (fun ab : ℕ × ℕ ↦ g ^ ab.1 * h ^ ab.2 % N) _ (Nat.cast : ℕ → ZMod N) ?_ ?_ ?_
    (fun ab : ℕ × ℕ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((((ab.1 * j : ℕ)) : ℂ) / (2 : ℂ) ^ (ℓ + m) + (((ab.2 * k : ℕ)) : ℂ) / (2 : ℂ) ^ ℓ)))
    _ ((2 : ℝ) ^ (2 * ℓ + m)) ?_) key
  · exact fun ab _ ↦ hF ab
  · exact fun ab _ ↦ hlab ab
  · exact hc
  · exact fun ab _ ↦ hfg ab

/-- **One frequency word, unmasked and untruncated.** With `maskBits = 0` and `shT = 0` the
mass of the frequency words `M` on the ideal state, summed over the measured output word, is the
Ekerå–Håstad probability `ehProb` of the pair `(M mod 2^mx, M div 2^mx)`. -/
theorem maskedIdealMass_fibres_unmasked (u : String → Nat)
    (hmb : u "maskBits" = 0) (hsh : u "shT" = 0)
    (hxy : u "mx" + u "my" = u "m") (hyx : u "my" ≤ u "mx")
    (hg : (u "baseG").Coprime (u "modN")) (hN : 1 < u "modN")
    (hh : u "baseH" * u "baseG" ^ u "ehLogD" % u "modN" = 1)
    (hd : u "ehLogD" < 2 ^ (u "mx" - u "my"))
    (hguard : ∀ t : Nat, t < 2 ^ u "mx" + u "ehLogD" * (2 ^ u "my" - 1) →
      t = 0 ∨ u "baseG" ^ t % u "modN" ≠ 1) (M : Nat) :
    ∑ e0 ∈ Finset.range (tModN u),
        Complex.normSq (∑ x ∈ (PrimesFramed.SxQ u).filter (fun x ↦ eI u x = e0), kappa u x.1 M) /
          ((2 : ℝ) ^ (2 * u "m") * (2 : ℝ) ^ u "maskBits") =
      ehProb (u "my") (u "mx" - u "my") (u "ehLogD") (M % 2 ^ u "mx") (M / 2 ^ u "mx") := by
  have hL : u "my" + (u "mx" - u "my") = u "mx" := by omega
  have hQpos : 0 < 2 ^ u "mx" := Nat.two_pow_pos _
  have hT : tModN u = u "modN" := by
    unfold tModN
    rw [hsh, pow_zero, Nat.div_one]
  have hden : (2 : ℝ) ^ (2 * u "m") * (2 : ℝ) ^ u "maskBits" =
      (2 : ℝ) ^ (2 * u "my" + (u "mx" - u "my")) *
        (2 : ℝ) ^ (2 * u "my" + (u "mx" - u "my")) := by
    rw [hmb, pow_zero, mul_one, ← pow_add]
    congr 1
    omega
  have hmodP : ∀ a b : ℕ, a < 2 ^ u "mx" → (a + 2 ^ u "mx" * b) % 2 ^ u "mx" = a := by
    intro a b ha
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdivP : ∀ a b : ℕ, a < 2 ^ u "mx" → (a + 2 ^ u "mx" * b) / 2 ^ u "mx" = b := by
    intro a b ha
    rw [Nat.add_mul_div_left _ _ hQpos, Nat.div_eq_of_lt ha, Nat.zero_add]
  -- the family: the exponent word below `2^m`, the mask value `0`
  have hmemS : ∀ x : ℕ × ℕ, x ∈ PrimesFramed.SxQ u ↔ x.1 < 2 ^ u "m" ∧ x.2 = 0 := by
    intro x
    simp only [PrimesFramed.SxQ, hmb, pow_zero, Finset.mem_product, Finset.mem_range, Nat.lt_one_iff]
  -- the measured word of a member is the exact residue
  have heI : ∀ x : ℕ × ℕ, x.2 = 0 → eI u x =
      u "baseG" ^ (x.1 % 2 ^ u "mx") * u "baseH" ^ (x.1 / 2 ^ u "mx") % u "modN" := by
    intro x hx2
    unfold eI fExact
    rw [hT, hx2, hsh, pow_zero, Nat.div_one, Nat.zero_add, Nat.mod_mod]
  -- one fibre: the exponent word `y` is the pair `(y mod 2^mx, y div 2^mx)`
  have hinner : ∀ e0 : ℕ,
      ∑ x ∈ (PrimesFramed.SxQ u).filter (fun x ↦ eI u x = e0), kappa u x.1 M =
        ∑ ab ∈ ((Finset.range (2 ^ u "mx")).product (Finset.range (2 ^ u "my"))).filter
            (fun ab : ℕ × ℕ ↦ u "baseG" ^ ab.1 * u "baseH" ^ ab.2 % u "modN" = e0),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((((ab.1 * (M % 2 ^ u "mx") : ℕ)) : ℂ) / (2 : ℂ) ^ u "mx" +
              (((ab.2 * (M / 2 ^ u "mx") : ℕ)) : ℂ) / (2 : ℂ) ^ u "my")) := by
    intro e0
    refine Finset.sum_nbij' (fun x : ℕ × ℕ ↦ (x.1 % 2 ^ u "mx", x.1 / 2 ^ u "mx"))
      (fun ab : ℕ × ℕ ↦ (ab.1 + 2 ^ u "mx" * ab.2, 0)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hxe⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hs⟩ := (hmemS x).mp hxS
      have h1 : x.1 % 2 ^ u "mx" < 2 ^ u "mx" := Nat.mod_lt _ hQpos
      have h2 : x.1 / 2 ^ u "mx" < 2 ^ u "my" :=
        Nat.div_lt_of_lt_mul (by rw [← pow_add, hxy]; exact hy)
      have h3 : u "baseG" ^ (x.1 % 2 ^ u "mx") * u "baseH" ^ (x.1 / 2 ^ u "mx") % u "modN" =
          e0 := (heI x hs).symm.trans hxe
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩, h3⟩
    · intro ab hab
      obtain ⟨habP, habe⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp habP
      have ha' : ab.1 < 2 ^ u "mx" := Finset.mem_range.mp ha
      have hb' : ab.2 < 2 ^ u "my" := Finset.mem_range.mp hb
      have h1 : ab.1 + 2 ^ u "mx" * ab.2 < 2 ^ u "m" := by
        rw [← hxy, pow_add]
        calc ab.1 + 2 ^ u "mx" * ab.2
            < 2 ^ u "mx" + 2 ^ u "mx" * ab.2 := Nat.add_lt_add_right ha' _
          _ = 2 ^ u "mx" * (ab.2 + 1) := by ring
          _ ≤ 2 ^ u "mx" * 2 ^ u "my" := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hb')
      have h2 : eI u (ab.1 + 2 ^ u "mx" * ab.2, 0) =
          u "baseG" ^ ((ab.1 + 2 ^ u "mx" * ab.2) % 2 ^ u "mx") *
            u "baseH" ^ ((ab.1 + 2 ^ u "mx" * ab.2) / 2 ^ u "mx") % u "modN" :=
        heI (ab.1 + 2 ^ u "mx" * ab.2, 0) rfl
      rw [hmodP ab.1 ab.2 ha', hdivP ab.1 ab.2 ha'] at h2
      exact Finset.mem_filter.mpr ⟨(hmemS _).mpr ⟨h1, rfl⟩, h2.trans habe⟩
    · intro x hx
      obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, hs⟩ := (hmemS x).mp hxS
      exact Prod.ext (Nat.mod_add_div x.1 (2 ^ u "mx")) hs.symm
    · intro ab hab
      obtain ⟨habP, -⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, -⟩ := Finset.mem_product.mp habP
      have ha' : ab.1 < 2 ^ u "mx" := Finset.mem_range.mp ha
      exact Prod.ext (hmodP ab.1 ab.2 ha') (hdivP ab.1 ab.2 ha')
    · intro x _
      rfl
  rw [hT, hden]
  refine Eq.trans (Finset.sum_congr rfl (fun e0 _ ↦ ?_))
    (pair_fibres_eq_ehProb (u "baseG") (u "baseH") (u "modN") (u "my") (u "mx" - u "my")
      (u "mx") (u "ehLogD") (M % 2 ^ u "mx") (M / 2 ^ u "mx") hL hg hN hh hd hguard)
  rw [hinner e0]

/-- **T8, faithfulness.** With no mask (`maskBits = 0`) and no truncation (`shT = 0`) the mass
`maskedIdealMass` is the Ekerå–Håstad good-pair probability `idealMass`. -/
theorem maskedIdealMass_unmasked (u : String → Nat)
    (hmb : u "maskBits" = 0) (hsh : u "shT" = 0)
    (hxy : u "mx" + u "my" = u "m") (hyx : u "my" ≤ u "mx")
    (hg : (u "baseG").Coprime (u "modN")) (hN : 1 < u "modN")
    (hh : u "baseH" * u "baseG" ^ u "ehLogD" % u "modN" = 1)
    (hd : u "ehLogD" < 2 ^ (u "mx" - u "my"))
    (hguard : ∀ t : Nat, t < 2 ^ u "mx" + u "ehLogD" * (2 ^ u "my" - 1) →
      t = 0 ∨ u "baseG" ^ t % u "modN" ≠ 1) :
    maskedIdealMass u = idealMass u := by
  unfold maskedIdealMass maskedIdealMassOn idealMass
  refine Eq.trans ?_ (sum_range_pow_add_split (u "mx") (u "my") _)
  refine Finset.sum_congr rfl (fun M _ ↦ ?_)
  have hfib := maskedIdealMass_fibres_unmasked u hmb hsh hxy hyx hg hN hh hd hguard M
  by_cases hgood : goodM u M
  · have hgood' : EHGoodPair (u "mx" - u "my") (u "my") (u "ehLogD") (M % 2 ^ u "mx")
        (M / 2 ^ u "mx") ∧ M % 2 ^ u "mx" ≠ 0 := hgood
    exact Eq.trans (ite_eq_left hgood) (Eq.trans hfib (ite_eq_left hgood').symm)
  · have hgood' : ¬ (EHGoodPair (u "mx" - u "my") (u "my") (u "ehLogD") (M % 2 ^ u "mx")
        (M / 2 ^ u "mx") ∧ M % 2 ^ u "mx" ≠ 0) := hgood
    exact Eq.trans (ite_eq_right hgood) (ite_eq_right hgood').symm

#verify_clean maskedIdealMass_fibres_unmasked
#verify_clean maskedIdealMass_unmasked

end FormalRV.Audit.Gidney2025.TopFramed
