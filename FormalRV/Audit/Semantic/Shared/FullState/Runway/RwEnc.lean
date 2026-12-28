import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwMath

/-!
# The oblivious-runway encoding of a register value

This module defines the oblivious-runway encoding as natural numbers. A register has `P` pieces of
`L = G + cm` wires; piece `p < P - 1` holds `G` value bits and a `cm`-bit runway digit (`rwDigitN`),
and the top piece holds the rest. The encoding `rwEncN` of `g` with runway digits `t` subtracts
every digit, at its runway's weight (`rwDsumN`), from the parts above it (`rwUpperN`), modulo `2^M`
with `M = P*G + cm`; its pieces are `rwPieceN` and `rwPiecesN`. The module proves the step and bound
lemmas the decoder uses (`rwUpper_step`, `rwPieces_lt`, `rwPart_step`, `rwPart_zero`, `rwPart_top`,
`rwPart_lt`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Runway

/-- runway digit `q` of the packed digits `t` -/
def rwDigitN (cm t q : Nat) : Nat := (t >>> (q * cm)) % 2 ^ cm

/-- the digits below runway `p`, each at its runway's weight -/
def rwDsumN (G cm t : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => rwDsumN G cm t p + rwDigitN cm t p * 2 ^ ((p + 1) * G)

/-- the part at and above piece `p` -/
def rwUpperN (G cm P g t p : Nat) : Nat :=
  ((g + 2 ^ (P * G + cm) * rwDsumN G cm t p - rwDsumN G cm t p) % 2 ^ (P * G + cm)) >>> (p * G)

/-- piece `p`: its value bits and runway digit, or the whole top part -/
def rwPieceN (G cm P g t p : Nat) : Nat :=
  if p + 1 < P then rwUpperN G cm P g t p % 2 ^ G + 2 ^ G * rwDigitN cm t p
  else rwUpperN G cm P g t p

/-- the first `n` pieces, each at its place `2^(p·L)` -/
def rwPiecesN (G cm P g t : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => rwPiecesN G cm P g t p + rwPieceN G cm P g t p * 2 ^ (p * (G + cm))

/-- the whole encoding -/
def rwEncN (G cm P g t : Nat) : Nat := rwPiecesN G cm P g t P

/-- at one piece the encoding is the value itself, reduced modulo `2^(G + cm)` -/
theorem rwEncN_one (G cm g t : Nat) : rwEncN G cm 1 g t = g % 2 ^ (G + cm) := by
  simp [rwEncN, rwPiecesN, rwPieceN, rwUpperN, rwDsumN]

/-- after `k` insertions: the first `k` pieces, then the upper part -/
def rwPartN (G cm P g t k : Nat) : Nat :=
  rwPiecesN G cm P g t k + rwUpperN G cm P g t k * 2 ^ (k * (G + cm))

/-- a new digit above the old ones leaves the old digits -/
theorem rwDigitN_extend {cm t d q k : Nat} (ht : t < 2 ^ (k * cm)) (hq : q < k) :
    rwDigitN cm (t + 2 ^ (k * cm) * d) q = rwDigitN cm t q := by
  unfold rwDigitN
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < cm
  · simp only [hj, decide_true, Bool.true_and]
    have hlt : q * cm + j < k * cm := by
      have : (q + 1) * cm ≤ k * cm := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    rw [show q * cm + j = q * cm + j by rfl]
    have h1 : (t + 2 ^ (k * cm) * d) / 2 ^ (q * cm + j) % 2 = t / 2 ^ (q * cm + j) % 2 := by
      have hk : 2 ^ (k * cm) = 2 ^ (q * cm + j) * 2 ^ (k * cm - (q * cm + j)) := by
        rw [← pow_add]; congr 1; omega
      rw [hk, show t + 2 ^ (q * cm + j) * 2 ^ (k * cm - (q * cm + j)) * d =
        t + 2 ^ (q * cm + j) * (2 ^ (k * cm - (q * cm + j)) * d) by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
      have hpos : 0 < k * cm - (q * cm + j) := by omega
      rw [Nat.add_mod, show 2 ^ (k * cm - (q * cm + j)) * d % 2 = 0 by
        rw [Nat.mul_mod, show 2 ^ (k * cm - (q * cm + j)) % 2 = 0 by
          rw [show k * cm - (q * cm + j) = (k * cm - (q * cm + j) - 1) + 1 by omega, pow_succ]
          simp]
        simp, Nat.add_zero, Nat.mod_mod]
    exact h1
  · simp [hj]

/-- the new digit reads back -/
theorem rwDigitN_new {cm t d k : Nat} (ht : t < 2 ^ (k * cm)) (hd : d < 2 ^ cm) :
    rwDigitN cm (t + 2 ^ (k * cm) * d) k = d := by
  unfold rwDigitN
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    show k * cm = k * cm by rfl, Nat.div_eq_of_lt ht, Nat.zero_add, Nat.mod_eq_of_lt hd]

end FormalRV.Audit.Shared.Runway

namespace FormalRV.Audit.Shared.Runway

/-- two lifts of the same signed difference agree modulo `M` -/
theorem lift_mod_eq {M x y c c' : Nat} (hc : y ≤ x + c) (hc' : y ≤ x + c') (hd : M ∣ c)
    (hd' : M ∣ c') : (x + c - y) % M = (x + c' - y) % M := by
  have h : ((x + c - y : Nat) : ℤ) % M = ((x + c' - y : Nat) : ℤ) % M := by
    rw [Nat.cast_sub hc, Nat.cast_sub hc']
    obtain ⟨a, rfl⟩ := hd
    obtain ⟨b, rfl⟩ := hd'
    push_cast
    rw [show (x : ℤ) + M * a - y = (x - y) + M * a by ring,
      show (x : ℤ) + M * b - y = (x - y) + M * b by ring, Int.add_mul_emod_self_left,
      Int.add_mul_emod_self_left]
  exact_mod_cast h

/-- a reduced lift, lifted again, is the same difference -/
theorem lift_mod_mod {M x y z c c' : Nat} (hM : 0 < M) (hc : y ≤ x + c) (hc' : z ≤ (x + c - y) % M
    + c')
    (hc'' : y + z ≤ x + M * (y + z)) (hd : M ∣ c) (hd' : M ∣ c') :
    ((x + c - y) % M + c' - z) % M = (x + M * (y + z) - (y + z)) % M := by
  have h : (((x + c - y) % M + c' - z : Nat) : ℤ) % M =
      ((x + M * (y + z) - (y + z) : Nat) : ℤ) % M := by
    rw [Nat.cast_sub hc', Nat.cast_sub hc'', Nat.cast_add, Int.natCast_emod, Nat.cast_sub hc]
    obtain ⟨a, rfl⟩ := hd
    obtain ⟨b, rfl⟩ := hd'
    push_cast
    rw [show ((x : ℤ) + M * a - y) % M + M * b - z = ((x + M * a - y) % M - z) + M * b by ring,
      Int.add_mul_emod_self_left, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _),
      ← Int.sub_emod,
      show (x : ℤ) + M * a - y - z = (x - (y + z)) + M * a by ring, Int.add_mul_emod_self_left,
      show (x : ℤ) + M * (y + z) - (y + z) = (x - (y + z)) + M * (y + z) by ring,
      Int.add_mul_emod_self_left]
  exact_mod_cast h

end FormalRV.Audit.Shared.Runway

namespace FormalRV.Audit.Shared.Runway

theorem rwDsumN_extend {G cm t d k : Nat} (ht : t < 2 ^ (k * cm)) :
    ∀ n, n ≤ k → rwDsumN G cm (t + 2 ^ (k * cm) * d) n = rwDsumN G cm t n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro hn; rw [rwDsumN, rwDsumN, ih (by omega), rwDigitN_extend ht (by omega)]

/-- inserting runway `k` with digit `d`: the part above it loses `d`, modulo its width -/
theorem rwUpper_step {G cm P g t d k : Nat} (hk : k + 1 < P) (ht : t < 2 ^ (k * cm))
    (hd : d < 2 ^ cm) :
    rwUpperN G cm P g (t + 2 ^ (k * cm) * d) (k + 1) =
      (rwUpperN G cm P g t k / 2 ^ G + 2 ^ (P * G + cm - (k + 1) * G) * d - d)
        % 2 ^ (P * G + cm - (k + 1) * G) := by
  have haM : (k + 1) * G ≤ P * G + cm := by
    have := Nat.mul_le_mul_right G (show k + 1 ≤ P by omega)
    omega
  have hD' : rwDsumN G cm (t + 2 ^ (k * cm) * d) (k + 1) =
      rwDsumN G cm t k + d * 2 ^ ((k + 1) * G) := by
    rw [rwDsumN, rwDsumN_extend ht k le_rfl, rwDigitN_new ht hd]
  set M := P * G + cm with hM
  set a := (k + 1) * G with ha
  set W := M - a with hW
  set D := rwDsumN G cm t k with hD
  have haW : a + W = M := by omega
  have hpos : 0 < 2 ^ M := Nat.two_pow_pos _
  set X := (g + 2 ^ M * D - D) % 2 ^ M with hX
  have hXlt : X < 2 ^ (a + W) := by rw [haW]; exact Nat.mod_lt _ hpos
  have hlift : (g + 2 ^ M * (D + d * 2 ^ a) - (D + d * 2 ^ a)) % 2 ^ M =
      (X + 2 ^ (a + W) * d - d * 2 ^ a) % 2 ^ (a + W) := by
    rw [haW]
    have hle1 : D ≤ g + 2 ^ M * D := le_trans (Nat.le_mul_of_pos_left D hpos) (Nat.le_add_left _ _)
    have hle2 : d * 2 ^ a ≤ X + 2 ^ M * d := by
      have : d * 2 ^ a ≤ 2 ^ M * d := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) haM)
      omega
    have hle3 : D + d * 2 ^ a ≤ g + 2 ^ M * (D + d * 2 ^ a) :=
      le_trans (Nat.le_mul_of_pos_left _ hpos) (Nat.le_add_left _ _)
    exact (lift_mod_mod hpos hle1 hle2 hle3 (dvd_mul_right _ _) (dvd_mul_right _ _)).symm
  unfold rwUpperN
  rw [hD', hlift, Nat.shiftRight_eq_div_pow, sub_shift hXlt, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add, show k * G + G = a by rw [ha]; ring]

end FormalRV.Audit.Shared.Runway

namespace FormalRV.Audit.Shared.Runway

theorem rwUpper_lt (G cm P g t k : Nat) :
    rwUpperN G cm P g t k < 2 ^ (P * G + cm - k * G) := by
  unfold rwUpperN
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hk : k * G ≤ P * G + cm
  · apply Nat.div_lt_of_lt_mul
    rw [← pow_add, show k * G + (P * G + cm - k * G) = P * G + cm by omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [Nat.div_eq_of_lt]; · exact Nat.two_pow_pos _
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem rwUpper_extend {G cm P g t d k q : Nat} (ht : t < 2 ^ (k * cm)) (hq : q ≤ k) :
    rwUpperN G cm P g (t + 2 ^ (k * cm) * d) q = rwUpperN G cm P g t q := by
  unfold rwUpperN; rw [rwDsumN_extend ht q hq]

theorem rwPiece_extend {G cm P g t d k q : Nat} (ht : t < 2 ^ (k * cm)) (hq : q < k) :
    rwPieceN G cm P g (t + 2 ^ (k * cm) * d) q = rwPieceN G cm P g t q := by
  unfold rwPieceN; rw [rwUpper_extend ht (by omega), rwDigitN_extend ht hq]

theorem rwPieces_extend {G cm P g t d k : Nat} (ht : t < 2 ^ (k * cm)) :
    ∀ n, n ≤ k → rwPiecesN G cm P g (t + 2 ^ (k * cm) * d) n = rwPiecesN G cm P g t n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro hn; rw [rwPiecesN, rwPiecesN, ih (by omega), rwPiece_extend ht (by omega)]

theorem rwPiece_lt {G cm P g t q : Nat} (hq : q + 1 < P) :
    rwPieceN G cm P g t q < 2 ^ (G + cm) := by
  unfold rwPieceN; rw [ite_eq_left hq]
  have h1 : rwUpperN G cm P g t q % 2 ^ G < 2 ^ G := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : rwDigitN cm t q < 2 ^ cm := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h3 : 2 ^ G * rwDigitN cm t q ≤ 2 ^ G * (2 ^ cm - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, Nat.mul_sub, Nat.mul_one] at *
  have : 2 ^ G ≤ 2 ^ G * 2 ^ cm := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem rwPieces_lt {G cm P g t : Nat} : ∀ n, n + 1 ≤ P →
    rwPiecesN G cm P g t n < 2 ^ (n * (G + cm)) := by
  intro n
  induction n with
  | zero => intro _; simp [rwPiecesN]
  | succ n ih =>
    intro hn
    rw [rwPiecesN, show (n + 1) * (G + cm) = n * (G + cm) + (G + cm) by ring, pow_add]
    have h1 := ih (by omega)
    have h2 : rwPieceN G cm P g t n ≤ 2 ^ (G + cm) - 1 := by
      have := rwPiece_lt (G := G) (cm := cm) (g := g) (t := t) (show n + 1 < P by omega); omega
    have h3 : rwPieceN G cm P g t n * 2 ^ (n * (G + cm)) ≤
        (2 ^ (G + cm) - 1) * 2 ^ (n * (G + cm)) := Nat.mul_le_mul_right _ h2
    rw [Nat.sub_mul, Nat.one_mul] at h3
    have : 2 ^ (n * (G + cm)) ≤ 2 ^ (G + cm) * 2 ^ (n * (G + cm)) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [Nat.mul_comm (2 ^ (n * (G + cm)))]
    omega

/-- the partial encoding's bits above the `k`-th piece's value bits are the upper part's -/
theorem rwPart_high {G cm P g t k : Nat} (hk : k + 1 ≤ P) :
    rwPartN G cm P g t k / 2 ^ (k * (G + cm) + G) = rwUpperN G cm P g t k / 2 ^ G := by
  unfold rwPartN
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm (rwUpperN G cm P g t k),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (rwPieces_lt k hk),
    Nat.zero_add]

theorem rwPart_low {G cm P g t k : Nat} (hk : k + 1 ≤ P) :
    rwPartN G cm P g t k % 2 ^ (k * (G + cm) + G) =
      rwPiecesN G cm P g t k + 2 ^ (k * (G + cm)) * (rwUpperN G cm P g t k % 2 ^ G) := by
  unfold rwPartN
  rw [Nat.mul_comm (rwUpperN G cm P g t k)]
  exact mod_split (rwPieces_lt k hk)

/-- one insertion, on the partial encoding -/
theorem rwPart_step {G cm P g t d k : Nat} (hk : k + 1 < P) (ht : t < 2 ^ (k * cm))
    (hd : d < 2 ^ cm) :
    rwPartN G cm P g (t + 2 ^ (k * cm) * d) (k + 1) =
      rwPartN G cm P g t k % 2 ^ (k * (G + cm) + G) + 2 ^ (k * (G + cm) + G) *
        (d + 2 ^ cm * ((rwPartN G cm P g t k / 2 ^ (k * (G + cm) + G)
          + 2 ^ (P * G + cm - (k + 1) * G) * d - d) % 2 ^ (P * G + cm - (k + 1) * G))) := by
  rw [rwPart_low (by omega), rwPart_high (by omega), ← rwUpper_step hk ht hd]
  unfold rwPartN
  rw [rwPiecesN, rwPieces_extend ht k le_rfl]
  unfold rwPieceN
  rw [ite_eq_left hk, rwUpper_extend ht le_rfl, rwDigitN_new ht hd]
  rw [show (k + 1) * (G + cm) = k * (G + cm) + G + cm by ring, pow_add, pow_add]
  ring

theorem rwPart_zero {G cm P g t : Nat} (hg : g < 2 ^ (P * G + cm)) : rwPartN G cm P g t 0 = g := by
  simp [rwPartN, rwPiecesN, rwUpperN, rwDsumN, Nat.mod_eq_of_lt hg]

theorem rwPart_top {G cm P g t : Nat} (hP : 0 < P) :
    rwPartN G cm P g t (P - 1) = rwEncN G cm P g t := by
  unfold rwEncN rwPartN
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel, rwPiecesN]
  unfold rwPieceN
  rw [ite_eq_right (by omega)]

end FormalRV.Audit.Shared.Runway

namespace FormalRV.Audit.Shared.Runway

theorem rwPart_lt {G cm P g t k : Nat} (hk : k + 1 ≤ P) (hkG : k * G ≤ P * G + cm) :
    rwPartN G cm P g t k < 2 ^ (k * (G + cm) + (P * G + cm - k * G)) := by
  unfold rwPartN
  have h1 := rwPieces_lt (G := G) (cm := cm) (g := g) (t := t) k hk
  have h2 := rwUpper_lt G cm P g t k
  have h3 : rwUpperN G cm P g t k * 2 ^ (k * (G + cm)) ≤
      (2 ^ (P * G + cm - k * G) - 1) * 2 ^ (k * (G + cm)) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul, Nat.one_mul] at h3
  rw [pow_add]
  have : 2 ^ (k * (G + cm)) ≤ 2 ^ (P * G + cm - k * G) * 2 ^ (k * (G + cm)) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [Nat.mul_comm (2 ^ (k * (G + cm)))]
  omega

end FormalRV.Audit.Shared.Runway

#verify_clean FormalRV.Audit.Shared.Runway.rwUpper_step
#verify_clean FormalRV.Audit.Shared.Runway.rwPart_step
