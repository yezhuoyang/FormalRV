import FormalRV.Audit.Gidney2025.Semantic.Validation.PointContext

/-!
# The lookup tables of a point, laid out in blocks

The constructed tables `Tanf` and `Tbar` of an instance of Gidney2025's program, for any point with
the window widths `w1 = 6`, `w3 = 3`, `w4 = 5` and `W3a = W3b = 7`. A point gives the numbers of
`Layout`; the three RSA-2048 points (Gidney2025, Gidney2025Fixed, AliceBob) are three such records.

Prime `i`'s stride of `Tanf` holds, with `0` elsewhere:

    L1  [0, offL3c)                          a = 6, W = D         loop-1 windows
    L3c [offL3c, offL3c + 64)                a = 6, W = ell + 1   gpAt(i)^addr % pAt(i)
    L3a [offL3c + 960, offL3c + 3200)        a = 6, W = ell + 1   negated loop-3 windows q = (u+2)*7 + k
    L3b [offL3b + 3584, offL3b + 12544)      a = 6, W = ell + 1   the coherent pair's blocks 2*idx + cube
    L4  [offL4, offL4 + 64*W4)               a = 5, W = f + 1     loop-4 contribution blocks 2*j + cube

A block at base `t` holds `anfTab a W g` for its function `g`, so the program's `lookupVal` reads
back `g` (`WitnessTables.anfFoldN_anfTab`). `Tbar` is the transposed table `tbarOf` over `Tanf`. The
top table is block `P`'s L1 region.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.BlockTables

open FormalRV.Audit.Gidney2025.WitnessTables (anfTab tbarOf)
open FormalRV.Audit.Gidney2025.HoareLoop1Lookup (delta)
open FormalRV.Audit.Gidney2025.HoareContributionValues (windowContribution windowContribution_le)
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.PointContext (v3a f3c f3b1)
open FormalRV.Shor.Witness (RSA2048.N)

/-- The numbers a point fixes, named as the program's variables. -/
structure Layout where
  /-- Primes of the residue system. -/
  P : Nat
  /-- Exponent bits read by loop 1. -/
  mx : Nat
  /-- Windows of loop 1. -/
  W1 : Nat
  /-- Bits of a logarithm. -/
  D : Nat
  /-- Bits of a prime. -/
  ell : Nat
  /-- Fraction bits of the accumulator. -/
  f : Nat
  /-- Windows of loop 4. -/
  W4 : Nat
  /-- Truncated bits of the modulus. -/
  shT : Nat
  /-- The truncated modulus `N / 2 ^ shT`. -/
  trunc : Nat
  /-- Entries of `Tanf` per prime. -/
  stride : Nat
  /-- Offset of block L3c. -/
  offL3c : Nat
  /-- Offset of blocks L3b. -/
  offL3b : Nat
  /-- Offset of blocks L4. -/
  offL4 : Nat

namespace Layout

/-- The blocks lie one after the other in a stride, and the words fit the transposed table. -/
structure Fits (s : Layout) : Prop where
  l1 : s.W1 * 64 ≤ s.offL3c
  l3a : s.offL3c + 3200 ≤ s.offL3b + 3584
  l3b : s.offL3b + 12544 ≤ s.offL4
  l4 : s.offL4 + s.W4 * 64 ≤ s.stride
  ell : (s.ell + 1) * 8 ≤ 4096
  f : (s.f + 1) * 4 ≤ 4096
  trunc_pos : 0 < s.trunc
  trunc_le : s.trunc ≤ 2 ^ (s.f + 1)
  trunc_eq : RSA2048.N / 2 ^ s.shT = s.trunc

/-! ## §1  The block functions -/

section functions
variable (s : Layout) (TB : Tables)

/-- L1 block `j` of prime `i`: the `lookup1(P, mx, D, w1, i, j, ·)` entry, the window logarithm
of prime `i` minus that of prime `i - 1`. -/
noncomputable def f1 (i j : Nat) : Nat → Nat := delta TB s.P s.W1 s.D 6 i j

/-- L3a block `q = j*7 + k`: the negated loop-3 window `(2^(ell+1) - (p - v) % p) % 2^(ell+1)`. -/
noncomputable def f3a (i q a : Nat) : Nat :=
  (2 ^ (s.ell + 1) - (TB.pr i - v3a TB i (q / 7) (q % 7) a) % TB.pr i) % 2 ^ (s.ell + 1)

/-- L3b block `q = 2*idx + cube`: cube 1 is `f3b1`, cube 0 its complement. -/
noncomputable def f3b (i q a : Nat) : Nat :=
  if q % 2 = 1 then f3b1 TB i (q / 2) a
  else (2 ^ (s.ell + 1) - (TB.pr i - f3b1 TB i (q / 2) a)) % 2 ^ (s.ell + 1)

/-- The `lookup4Val(w4, i, j, addr)` value. -/
noncomputable def wc4 (i j a : Nat) : Nat := windowContribution TB s.P RSA2048.N s.shT 5 i j a

/-- L4 block `q = 2*j + cube` of the truncated contribution `lookup4Val(w4, i, j, addr)`. -/
noncomputable def f4 (i q a : Nat) : Nat :=
  if q % 2 = 0 then
    (2 ^ (s.f + 1) - (s.trunc - s.wc4 TB i (q / 2) a) % s.trunc) % 2 ^ (s.f + 1)
  else 2 ^ (s.f + 1) - (s.trunc - (s.trunc - s.wc4 TB i (q / 2) a) % s.trunc)

theorem f3b_c1 (i idx a : Nat) : s.f3b TB i (2 * idx + 1) a = f3b1 TB i idx a := by
  unfold f3b
  rw [ite_eq_left (show (2 * idx + 1) % 2 = 1 by omega), show (2 * idx + 1) / 2 = idx by omega]

theorem f3b_c0 (i idx a : Nat) :
    s.f3b TB i (2 * idx) a =
      (2 ^ (s.ell + 1) - (TB.pr i - f3b1 TB i idx a)) % 2 ^ (s.ell + 1) := by
  unfold f3b
  rw [ite_eq_right (show ¬ (2 * idx % 2 = 1) by omega), show 2 * idx / 2 = idx by omega]

/-- A contribution is below the truncated modulus. -/
theorem wc4_lt (h : s.Fits) (i j a : Nat) : s.wc4 TB i j a < s.trunc := by
  have hle := windowContribution_le TB s.P RSA2048.N s.shT 5 i j a
  rw [h.trunc_eq] at hle
  have := h.trunc_pos
  unfold wc4; omega

/-! ## §2  The tables -/

/-- Offset `r` of prime `i`'s stride: the word of the block `r` falls in, or `0`. -/
noncomputable def tanfAt (i r : Nat) : Nat :=
  if r < s.offL3c then anfTab 6 s.D (s.f1 TB i (r / 64)) (r % 64)
  else if r < s.offL3c + 64 then anfTab 6 (s.ell + 1) (f3c TB i) (r - s.offL3c)
  else if s.offL3c + 960 ≤ r ∧ r < s.offL3c + 3200 then
    anfTab 6 (s.ell + 1) (s.f3a TB i ((r - (s.offL3c + 64)) / 64)) ((r - (s.offL3c + 64)) % 64)
  else if s.offL3b + 3584 ≤ r ∧ r < s.offL3b + 12544 then
    anfTab 6 (s.ell + 1) (s.f3b TB i ((r - s.offL3b) / 64)) ((r - s.offL3b) % 64)
  else if s.offL4 ≤ r ∧ r < s.offL4 + s.W4 * 64 then
    anfTab 5 (s.f + 1) (s.f4 TB i ((r - s.offL4) / 32)) ((r - s.offL4) % 32)
  else 0

/-- `Tanf`: entry `x` is offset `x % stride` of prime `x / stride`'s stride. -/
noncomputable def tanf (x : Nat) : Nat := s.tanfAt TB (x / s.stride) (x % s.stride)

/-- The split width of a phase block: `w4 // 2 = 2` for the loop-4 bases, `w3 = 3` otherwise. -/
def splitWidth (base : Nat) : Nat := if s.offL4 ≤ base % s.stride then 2 else 3

/-- `Tbar`: the transposed phase table over `tanf`. -/
noncomputable def tbar (tanf : Nat → Nat) : Nat → Nat := tbarOf s.splitWidth 8 tanf

/-- The table `tanf` holds the blocks of every prime and the top table. -/
def Holds (tanf : Nat → Nat) : Prop :=
  ∀ i ≤ s.P, ∀ r < s.stride, tanf (i * s.stride + r) = s.tanfAt TB i r

end functions

variable {s : Layout} {TB : Tables} {tanf : Nat → Nat}

/-- An offset within a stride, read back from the entry. -/
theorem stride_split (i : Nat) {r : Nat} (hr : r < s.stride) :
    (i * s.stride + r) / s.stride = i ∧ (i * s.stride + r) % s.stride = r := by
  have h0 : 0 < s.stride := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem tanf_holds (s : Layout) (TB : Tables) : s.Holds TB (s.tanf TB) := by
  intro i _ r hr
  obtain ⟨h1, h2⟩ := stride_split (s := s) i hr
  unfold tanf
  rw [h1, h2]

theorem splitWidth_lo (h : s.Fits) (i : Nat) {r : Nat} (hr : r < s.offL4) :
    2 ^ s.splitWidth (i * s.stride + r) = 8 := by
  have := h.l4
  rw [splitWidth, (stride_split i (by omega)).2, ite_eq_right (by omega)]
  rfl

theorem splitWidth_hi (i : Nat) {r : Nat} (h : s.offL4 ≤ r) (hr : r < s.stride) :
    2 ^ s.splitWidth (i * s.stride + r) = 4 := by
  rw [splitWidth, (stride_split i hr).2, ite_eq_left h]
  rfl

/-! ## §3  The block at each base -/

section blocks
variable (h : s.Fits) (ht : s.Holds TB tanf)
include h ht

theorem tab_L1 (i j : Nat) (hj : j < s.W1) (hi : i ≤ s.P) :
    ∀ t, t < 2 ^ 6 → tanf (i * s.stride + j * 64 + t) = anfTab 6 s.D (s.f1 TB i j) t := by
  intro t hs
  have hs' : t < 64 := by simpa using hs
  obtain ⟨h1, h2, h3, h4⟩ := And.intro h.l1 (And.intro h.l3a (And.intro h.l3b h.l4))
  rw [Nat.add_assoc, ht i hi _ (by omega), tanfAt, ite_eq_left (by omega),
    show (j * 64 + t) / 64 = j by omega, show (j * 64 + t) % 64 = t by omega]

theorem tab_L3c (i : Nat) (hi : i ≤ s.P) :
    ∀ t, t < 2 ^ 6 → tanf (i * s.stride + s.offL3c + t) = anfTab 6 (s.ell + 1) (f3c TB i) t := by
  intro t hs
  have hs' : t < 64 := by simpa using hs
  obtain ⟨h1, h2, h3, h4⟩ := And.intro h.l1 (And.intro h.l3a (And.intro h.l3b h.l4))
  rw [Nat.add_assoc, ht i hi _ (by omega), tanfAt, ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem tab_L3a (i q : Nat) (hq : 14 ≤ q) (hq' : q < 49) (hi : i ≤ s.P) :
    ∀ t, t < 2 ^ 6 → tanf (i * s.stride + (s.offL3c + 64) + q * 64 + t) =
      anfTab 6 (s.ell + 1) (s.f3a TB i q) t := by
  intro t hs
  have hs' : t < 64 := by simpa using hs
  obtain ⟨h1, h2, h3, h4⟩ := And.intro h.l1 (And.intro h.l3a (And.intro h.l3b h.l4))
  rw [Nat.add_assoc, Nat.add_assoc, ht i hi _ (by omega), tanfAt, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
    show (q * 64 + t) / 64 = q by omega, show (q * 64 + t) % 64 = t by omega]

theorem tab_L3b (i q : Nat) (hq : 56 ≤ q) (hq' : q < 196) (hi : i ≤ s.P) :
    ∀ t, t < 2 ^ 6 → tanf (i * s.stride + s.offL3b + q * 64 + t) =
      anfTab 6 (s.ell + 1) (s.f3b TB i q) t := by
  intro t hs
  have hs' : t < 64 := by simpa using hs
  obtain ⟨h1, h2, h3, h4⟩ := And.intro h.l1 (And.intro h.l3a (And.intro h.l3b h.l4))
  rw [Nat.add_assoc, Nat.add_assoc, ht i hi _ (by omega), tanfAt, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, show (q * 64 + t) / 64 = q by omega,
    show (q * 64 + t) % 64 = t by omega]

theorem tab_L4 (i q : Nat) (hq : q < 2 * s.W4) (hi : i ≤ s.P) :
    ∀ t, t < 2 ^ 5 → tanf (i * s.stride + s.offL4 + q * 32 + t) =
      anfTab 5 (s.f + 1) (s.f4 TB i q) t := by
  intro t hs
  have hs' : t < 32 := by simpa using hs
  obtain ⟨h1, h2, h3, h4⟩ := And.intro h.l1 (And.intro h.l3a (And.intro h.l3b h.l4))
  rw [Nat.add_assoc, Nat.add_assoc, ht i hi _ (by omega), tanfAt, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left, show (q * 32 + t) / 32 = q by omega,
    show (q * 32 + t) % 32 = t by omega]

end blocks

end Layout

#verify_clean Layout.tab_L4

end FormalRV.Audit.Gidney2025.BlockTables
