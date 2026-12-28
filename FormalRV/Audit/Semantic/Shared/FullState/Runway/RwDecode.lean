import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwEnc
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Decoding a runway register

A register of `P` pieces of `L = G + cm` wires holds the integer `Σ piece_p · 2^(p·G)` (`decN`, with
pieces `pcN` and digits `digN`): each piece's top `cm` wires (its runway) overlap the next piece's
low wires. `rwEncN g t` writes `g` with runway digits `t`. Every pattern is exactly one encoding
(`rwEnc_inj`, `rwEnc_surj`), read back as its decoded integer modulo `M = 2^(P·G + cm)` and its
digits; the decoded integer is `g` itself once `g` is at least the runway digits' weighted sum
(`decN_rwEnc`). Adding into each piece modulo its width (`addPN`) adds to the decoded integer modulo
`M` while no non-top piece overflows (`decN_addPN`, `no_overflow`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Runway

open scoped BigOperators

/-- piece `p` of a register of `L`-wire pieces -/
def pcN (L x p : Nat) : Nat := (x >>> (p * L)) % 2 ^ L

/-- the decoded integer: piece `p` at weight `2^(p*G)` -/
def decN (P G L x : Nat) : Nat := ∑ p ∈ Finset.range P, pcN L x p * 2 ^ (p * G)

/-- the runway digits: each non-top piece's wires above `G` -/
def digN (P G L x : Nat) : Nat :=
  ∑ p ∈ Finset.range (P - 1), (pcN L x p >>> G) * 2 ^ (p * (L - G))

/-- add `A p` into piece `p`, each piece modulo `2^L` -/
def addPN (P L x : Nat) (A : Nat → Nat) : Nat :=
  ∑ p ∈ Finset.range P, (pcN L x p + A p) % 2 ^ L * 2 ^ (p * L)

/-! ### Base-`2^L` digits -/

theorem digits_lt {L n : Nat} {a : Nat → Nat} (ha : ∀ p < n, a p < 2 ^ L) :
    ∑ p ∈ Finset.range n, a p * 2 ^ (p * L) < 2 ^ (n * L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun p hp ↦ ha p (by omega))
    have h2 : a n * 2 ^ (n * L) ≤ (2 ^ L - 1) * 2 ^ (n * L) :=
      Nat.mul_le_mul_right _ (by have := ha n (by omega); omega)
    rw [Nat.sub_mul, Nat.one_mul, ← pow_add, show L + n * L = (n + 1) * L by ring] at h2
    have : 2 ^ (n * L) ≤ 2 ^ ((n + 1) * L) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    omega

/-- piece `q` of a sum of `L`-wire pieces is its `q`-th summand -/
theorem pcN_digits {L n : Nat} {a : Nat → Nat} (ha : ∀ p < n, a p < 2 ^ L) {q : Nat}
    (hq : q < n) : pcN L (∑ p ∈ Finset.range n, a p * 2 ^ (p * L)) q = a q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt := digits_lt (fun p hp ↦ ha p (by omega) : ∀ p < n, a p < 2 ^ L)
    unfold pcN
    rw [Nat.shiftRight_eq_div_pow]
    rcases Nat.lt_or_ge q n with h | h
    · have e : a n * 2 ^ (n * L) = 2 ^ (q * L) * (2 ^ L * (a n * 2 ^ ((n - q - 1) * L))) := by
        obtain ⟨d, hd⟩ : ∃ d, n = q + 1 + d := ⟨n - q - 1, by omega⟩
        rw [show n - q - 1 = d by omega, hd]
        ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      have := ih (fun p hp ↦ ha p (by omega)) h
      unfold pcN at this
      rwa [Nat.shiftRight_eq_div_pow] at this
    · obtain rfl : q = n := by omega
      rw [Nat.mul_comm (a q), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt,
        Nat.zero_add, Nat.mod_eq_of_lt (ha q (by omega))]

/-- the base-`2^w` digits of `t` below `n` reassemble `t mod 2^(n*w)` -/
theorem digits_mod (w t : Nat) : ∀ n,
    ∑ p ∈ Finset.range n, (t >>> (p * w)) % 2 ^ w * 2 ^ (p * w) = t % 2 ^ (n * w) := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show (n + 1) * w = n * w + w by ring, pow_add, Nat.mod_mul,
      Nat.shiftRight_eq_div_pow]
    ring

/-! ### The encoding's pieces and digits -/

theorem rwPieces_sum (G cm P g t : Nat) : ∀ n,
    rwPiecesN G cm P g t n = ∑ p ∈ Finset.range n, rwPieceN G cm P g t p * 2 ^ (p * (G + cm))
  | 0 => by simp [rwPiecesN]
  | n + 1 => by rw [rwPiecesN, Finset.sum_range_succ, rwPieces_sum G cm P g t n]

theorem pred_mul_add {P G : Nat} (hP : 0 < P) : (P - 1) * G + G = P * G := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hP]

theorem rwPiece_lt_all {G cm P g t p : Nat} (hp : p < P) :
    rwPieceN G cm P g t p < 2 ^ (G + cm) := by
  by_cases h : p + 1 < P
  · exact rwPiece_lt h
  · unfold rwPieceN
    rw [ite_eq_right h]
    have h1 := rwUpper_lt G cm P g t p
    obtain rfl : p = P - 1 := by omega
    have := pred_mul_add (G := G) (show 0 < P by omega)
    rwa [show P * G + cm - (P - 1) * G = G + cm by omega] at h1

theorem rwEnc_sum (G cm P g t : Nat) :
    rwEncN G cm P g t = ∑ p ∈ Finset.range P, rwPieceN G cm P g t p * 2 ^ (p * (G + cm)) :=
  rwPieces_sum G cm P g t P

theorem rwEnc_lt (G cm P g t : Nat) : rwEncN G cm P g t < 2 ^ (P * (G + cm)) := by
  rw [rwEnc_sum]; exact digits_lt (fun p hp ↦ rwPiece_lt_all hp)

theorem pcN_rwEnc {G cm P g t p : Nat} (hp : p < P) :
    pcN (G + cm) (rwEncN G cm P g t) p = rwPieceN G cm P g t p := by
  rw [rwEnc_sum]; exact pcN_digits (fun q hq ↦ rwPiece_lt_all hq) hp

/-- a non-top piece's wires above `G` are its runway digit -/
theorem rwPiece_digit {G cm P g t p : Nat} (hp : p + 1 < P) :
    rwPieceN G cm P g t p >>> G = rwDigitN cm t p := by
  unfold rwPieceN
  rw [ite_eq_left hp, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add]

theorem digN_rwEnc {G cm P g t : Nat} (ht : t < 2 ^ ((P - 1) * cm)) :
    digN P G (G + cm) (rwEncN G cm P g t) = t := by
  unfold digN
  rw [Nat.add_sub_cancel_left]
  have h : ∀ p ∈ Finset.range (P - 1), (pcN (G + cm) (rwEncN G cm P g t) p >>> G) *
      2 ^ (p * cm) = (t >>> (p * cm)) % 2 ^ cm * 2 ^ (p * cm) := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [pcN_rwEnc (by omega), rwPiece_digit (by omega)]
    rfl
  rw [Finset.sum_congr rfl h, digits_mod, Nat.mod_eq_of_lt ht]

/-! ### The decoded integer of an encoding -/

theorem rwDsum_sum (G cm t : Nat) : ∀ n,
    rwDsumN G cm t n = ∑ p ∈ Finset.range n, rwDigitN cm t p * 2 ^ ((p + 1) * G)
  | 0 => by simp [rwDsumN]
  | n + 1 => by rw [rwDsumN, Finset.sum_range_succ, rwDsum_sum G cm t n]

/-- the encoded integer less the digits below runway `k`, modulo `M` -/
def rwGN (G cm P g t k : Nat) : Nat :=
  (g + 2 ^ (P * G + cm) * rwDsumN G cm t k - rwDsumN G cm t k) % 2 ^ (P * G + cm)

theorem rwUpper_eq (G cm P g t k : Nat) :
    rwUpperN G cm P g t k = rwGN G cm P g t k >>> (k * G) := rfl

/-- the next runway's digit is a multiple of `2^((k+1)G)`: the two agree below it -/
theorem rwGN_low {G cm P g t k : Nat} (hk : k + 1 < P) :
    rwGN G cm P g t (k + 1) % 2 ^ ((k + 1) * G) = rwGN G cm P g t k % 2 ^ ((k + 1) * G) := by
  have hD : 2 ^ ((k + 1) * G) ∣ 2 ^ (P * G + cm) :=
    Nat.pow_dvd_pow 2 (by have := Nat.mul_le_mul_right G (show k + 1 ≤ P by omega); omega)
  unfold rwGN
  rw [Nat.mod_mod_of_dvd _ hD, Nat.mod_mod_of_dvd _ hD]
  set M := 2 ^ (P * G + cm)
  set ds := rwDsumN G cm t k
  set e := rwDigitN cm t k * 2 ^ ((k + 1) * G)
  have hs : rwDsumN G cm t (k + 1) = ds + e := rfl
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have h1 : M * (ds + e) = M * ds + M * e := by ring
  have h2 : (M - 1) * e + e = M * e := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
  have h3 : ds ≤ M * ds := Nat.le_mul_of_pos_left ds (by omega)
  rw [hs, show g + M * (ds + e) - (ds + e) = (g + M * ds - ds) + (M - 1) * e by omega,
    Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _), Nat.mul_zero,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

/-- below runway `k`, the reduced integer is the pieces' value bits -/
theorem rwGN_lowbits {G cm P g t : Nat} : ∀ k, k + 1 ≤ P →
    rwGN G cm P g t k % 2 ^ (k * G) =
      ∑ p ∈ Finset.range k, rwUpperN G cm P g t p % 2 ^ G * 2 ^ (p * G) := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro hk
    rw [rwGN_low (by omega), show (k + 1) * G = k * G + G by ring, pow_add, Nat.mod_mul,
      ih (by omega), Finset.sum_range_succ, rwUpper_eq, Nat.shiftRight_eq_div_pow]
    ring

/-- the decoded integer of an encoding: the reduced integer plus the runway digits -/
theorem decN_rwEnc_eq {G cm P g t : Nat} (hP : 0 < P) :
    decN P G (G + cm) (rwEncN G cm P g t) =
      rwGN G cm P g t (P - 1) + rwDsumN G cm t (P - 1) := by
  unfold decN
  have hpc : ∀ p ∈ Finset.range P, pcN (G + cm) (rwEncN G cm P g t) p * 2 ^ (p * G) =
      rwPieceN G cm P g t p * 2 ^ (p * G) := fun p hp ↦ by
    rw [pcN_rwEnc (Finset.mem_range.mp hp)]
  rw [Finset.sum_congr rfl hpc]
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_range_succ]
  have hlow : ∀ p ∈ Finset.range Q, rwPieceN G cm (Q + 1) g t p * 2 ^ (p * G) =
      rwUpperN G cm (Q + 1) g t p % 2 ^ G * 2 ^ (p * G) +
        rwDigitN cm t p * 2 ^ ((p + 1) * G) := fun p hp ↦ by
    have hp := Finset.mem_range.mp hp
    unfold rwPieceN
    rw [ite_eq_left (by omega)]
    ring
  have htop : rwPieceN G cm (Q + 1) g t Q = rwUpperN G cm (Q + 1) g t Q := by
    unfold rwPieceN; rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hlow, Finset.sum_add_distrib, ← rwGN_lowbits Q (by omega),
    ← rwDsum_sum, htop, rwUpper_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_add_div (rwGN G cm (Q + 1) g t Q) (2 ^ (Q * G))
  rw [Nat.mul_comm (rwGN G cm (Q + 1) g t Q / 2 ^ (Q * G))]
  omega

/-- the decoded integer of an encoding is its integer modulo `M` -/
theorem decN_rwEnc_mod {G cm P g t : Nat} (hP : 0 < P) (hg : g < 2 ^ (P * G + cm)) :
    decN P G (G + cm) (rwEncN G cm P g t) % 2 ^ (P * G + cm) = g := by
  rw [decN_rwEnc_eq hP]
  unfold rwGN
  set M := 2 ^ (P * G + cm)
  set ds := rwDsumN G cm t (P - 1)
  have h3 : ds ≤ M * ds := Nat.le_mul_of_pos_left ds (Nat.two_pow_pos _)
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]

/-- an integer at least its runway digits decodes exactly -/
theorem decN_rwEnc {G cm P g t : Nat} (hP : 0 < P) (hg : g < 2 ^ (P * G + cm))
    (hds : rwDsumN G cm t (P - 1) ≤ g) :
    decN P G (G + cm) (rwEncN G cm P g t) = g := by
  rw [decN_rwEnc_eq hP]
  unfold rwGN
  set M := 2 ^ (P * G + cm)
  set ds := rwDsumN G cm t (P - 1)
  rw [show g + M * ds - ds = (g - ds) + M * ds by
      have : ds ≤ M * ds := Nat.le_mul_of_pos_left ds (Nat.two_pow_pos _)
      omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- the runway digits' weighted sum stays below `2^(nG + cm + 1)` -/
theorem rwDsum_bound {G cm t : Nat} (hG : 0 < G) : ∀ n,
    rwDsumN G cm t n + 2 ^ cm ≤ 2 ^ (n * G + cm + 1) := by
  intro n
  induction n with
  | zero => simp [rwDsumN, pow_succ]
  | succ n ih =>
    have hd : rwDigitN cm t n < 2 ^ cm := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h1 : rwDigitN cm t n * 2 ^ ((n + 1) * G) ≤ (2 ^ cm - 1) * 2 ^ ((n + 1) * G) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ (n * G + cm + 1) ≤ 2 ^ ((n + 1) * G + cm) :=
      Nat.pow_le_pow_right (by omega) (by rw [Nat.succ_mul]; omega)
    have h3 : 2 ^ ((n + 1) * G + cm + 1) = 2 * (2 ^ cm * 2 ^ ((n + 1) * G)) := by ring
    have h4 : 2 ^ ((n + 1) * G + cm) = 2 ^ cm * 2 ^ ((n + 1) * G) := by ring
    have h5 : 2 ^ cm ≤ 2 ^ cm * 2 ^ ((n + 1) * G) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have h6 : 0 < 2 ^ ((n + 1) * G) := Nat.two_pow_pos _
    rw [Nat.sub_mul, Nat.one_mul] at h1
    rw [rwDsumN, h3]
    omega

/-! ### Every pattern is one encoding -/

theorem rwEnc_inj {G cm P g g' t t' : Nat} (hP : 0 < P) (hg : g < 2 ^ (P * G + cm))
    (hg' : g' < 2 ^ (P * G + cm)) (ht : t < 2 ^ ((P - 1) * cm)) (ht' : t' < 2 ^ ((P - 1) * cm))
    (h : rwEncN G cm P g t = rwEncN G cm P g' t') : g = g' ∧ t = t' := by
  refine ⟨?_, ?_⟩
  · rw [← decN_rwEnc_mod (t := t) hP hg, ← decN_rwEnc_mod (t := t') hP hg', h]
  · rw [← digN_rwEnc (G := G) (g := g) ht, ← digN_rwEnc (G := G) (g := g') ht', h]

theorem enc_card {G cm P : Nat} (hP : 0 < P) :
    2 ^ (P * G + cm) * 2 ^ ((P - 1) * cm) = 2 ^ (P * (G + cm)) := by
  rw [← pow_add]
  congr 1
  have := pred_mul_add (G := cm) hP
  rw [Nat.mul_add]
  omega

/-- every register pattern is the encoding of its decoded integer and its digits -/
theorem rwEnc_surj {G cm P x : Nat} (hP : 0 < P) (hx : x < 2 ^ (P * (G + cm))) :
    rwEncN G cm P (decN P G (G + cm) x % 2 ^ (P * G + cm)) (digN P G (G + cm) x) = x := by
  classical
  set S := (Finset.range (2 ^ (P * G + cm)) ×ˢ Finset.range (2 ^ ((P - 1) * cm))).image
    (fun a : Nat × Nat ↦ rwEncN G cm P a.1 a.2)
  have hsub : S ⊆ Finset.range (2 ^ (P * (G + cm))) := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (rwEnc_lt G cm P a.1 a.2)
  have hcard : (Finset.range (2 ^ (P * (G + cm)))).card ≤ S.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range, enc_card hP]
    intro a ha b hb hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at ha hb
    obtain ⟨h1, h2⟩ := rwEnc_inj hP ha.1 hb.1 ha.2 hb.2 hab
    exact Prod.ext h1 h2
  have hS := Finset.eq_of_subset_of_card_le hsub hcard
  have hxS : x ∈ S := by rw [hS]; exact Finset.mem_range.mpr hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
  simp only [Finset.mem_product, Finset.mem_range] at ha
  rw [decN_rwEnc_mod hP ha.1, digN_rwEnc ha.2]

/-! ### Adding into the pieces -/

theorem addPN_lt (P L x : Nat) (A : Nat → Nat) : addPN P L x A < 2 ^ (P * L) :=
  digits_lt (fun _ _ ↦ Nat.mod_lt _ (Nat.two_pow_pos _))

theorem pcN_addPN {P L x p : Nat} {A : Nat → Nat} (hp : p < P) :
    pcN L (addPN P L x A) p = (pcN L x p + A p) % 2 ^ L :=
  pcN_digits (fun _ _ ↦ Nat.mod_lt _ (Nat.two_pow_pos _)) hp

/-- while no non-top piece overflows, adding into the pieces adds to the decoded integer,
modulo `M` -/
theorem decN_addPN {P G cm x : Nat} {A : Nat → Nat} (hP : 0 < P)
    (hno : ∀ p, p + 1 < P → pcN (G + cm) x p + A p < 2 ^ (G + cm)) :
    decN P G (G + cm) (addPN P (G + cm) x A) % 2 ^ (P * G + cm) =
      (decN P G (G + cm) x + ∑ p ∈ Finset.range P, A p * 2 ^ (p * G)) %
        2 ^ (P * G + cm) := by
  unfold decN
  have hpc : ∀ p ∈ Finset.range P, pcN (G + cm) (addPN P (G + cm) x A) p * 2 ^ (p * G) =
      (pcN (G + cm) x p + A p) % 2 ^ (G + cm) * 2 ^ (p * G) := fun p hp ↦ by
    rw [pcN_addPN (Finset.mem_range.mp hp)]
  rw [Finset.sum_congr rfl hpc, ← Finset.sum_add_distrib]
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∀ p ∈ Finset.range Q, (pcN (G + cm) x p + A p) % 2 ^ (G + cm) * 2 ^ (p * G) =
      pcN (G + cm) x p * 2 ^ (p * G) + A p * 2 ^ (p * G) := fun p hp ↦ by
    rw [Nat.mod_eq_of_lt (hno p (by have := Finset.mem_range.mp hp; omega))]
    ring
  rw [Finset.sum_congr rfl hlow]
  set c := pcN (G + cm) x Q + A Q
  have hsplit : c * 2 ^ (Q * G) = c % 2 ^ (G + cm) * 2 ^ (Q * G) +
      2 ^ ((Q + 1) * G + cm) * (c / 2 ^ (G + cm)) := by
    have := Nat.mod_add_div c (2 ^ (G + cm))
    have e : 2 ^ ((Q + 1) * G + cm) = 2 ^ (G + cm) * 2 ^ (Q * G) := by ring
    rw [e]
    calc c * 2 ^ (Q * G) = (c % 2 ^ (G + cm) + 2 ^ (G + cm) * (c / 2 ^ (G + cm))) *
        2 ^ (Q * G) := by rw [this]
      _ = _ := by ring
  rw [show pcN (G + cm) x Q * 2 ^ (Q * G) + A Q * 2 ^ (Q * G) = c * 2 ^ (Q * G) by ring,
    hsplit, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

/-- the pieces of `T` below `2^(P*G)`, each at its weight, reassemble `T` -/
theorem pieces_of_value {P G T : Nat} (hT : T < 2 ^ (P * G)) :
    ∑ p ∈ Finset.range P, (T >>> (p * G)) % 2 ^ G * 2 ^ (p * G) = T := by
  rw [digits_mod, Nat.mod_eq_of_lt hT]

/-- a piece whose digit leaves room for `n` additions below `2^G` does not overflow -/
theorem no_overflow {G cm c a n : Nat} (hd : c >>> G + n < 2 ^ cm) (ha : a ≤ n * (2 ^ G - 1)) :
    c + a < 2 ^ (G + cm) := by
  rw [Nat.shiftRight_eq_div_pow] at hd
  have h1 : c < 2 ^ G * (c / 2 ^ G + 1) := by
    have := Nat.lt_mul_div_succ c (Nat.two_pow_pos G)
    exact this
  have hG : 1 ≤ 2 ^ G := Nat.one_le_two_pow
  have h2 : 2 ^ G * (c / 2 ^ G + 1) + n * (2 ^ G - 1) ≤ 2 ^ G * (c / 2 ^ G + 1 + n) := by
    have : n * (2 ^ G - 1) ≤ n * 2 ^ G := Nat.mul_le_mul_left _ (by omega)
    have e : 2 ^ G * (c / 2 ^ G + 1 + n) = 2 ^ G * (c / 2 ^ G + 1) + n * 2 ^ G := by ring
    omega
  have h3 : 2 ^ G * (c / 2 ^ G + 1 + n) ≤ 2 ^ G * 2 ^ cm := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add]
  omega

end FormalRV.Audit.Shared.Runway

#verify_clean FormalRV.Audit.Shared.Runway.pcN_digits
#verify_clean FormalRV.Audit.Shared.Runway.decN_rwEnc_eq
#verify_clean FormalRV.Audit.Shared.Runway.decN_rwEnc_mod
#verify_clean FormalRV.Audit.Shared.Runway.decN_rwEnc
#verify_clean FormalRV.Audit.Shared.Runway.rwEnc_surj
#verify_clean FormalRV.Audit.Shared.Runway.decN_addPN
