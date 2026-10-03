/-
  FormalRV.Audit.Gidney2025.WitnessTables — the two table families a `lookupPP` witness needs.

  §1–§3  `anfTab`: the per-block ANF coefficient word.  Bit `b < W` of `anfTab a W f s` is the XOR
         of bit `b` of `f t` over the selectors `t < 2^a` that are submasks of `s` on the low `a`
         bits.  `anfFoldN_anfTab` is Möbius inversion over that subset lattice, applied bitwise:
         the `.prog`'s `anfFold(2^a, a, W, tOff, addr)` over such a table returns `f addr % 2^W`.
  §4     `tbarOf`: the transposed phase table, with its bit law `tbarOf_bit`.

  ⚠ ARGUMENT ORDER.  `anfFoldN` multiplies by `subProd addr s a` — the `.prog`'s
  `isSubmask(a, s, addr)` — which is `1` iff the SELECTOR `s` is a submask of the ADDRESS `addr` on
  the low `a` bits.  `subB x t m` below is that predicate as a `Bool`, superset `x` first.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.AnfFoldValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.WitnessTables

open FormalRV.QParamSpec.BasisRail
  (bitN xorNN xorNN_lt testBit_xorNN bitWord bitWord_lt testBit_bitWord div_mod_two_eq_bit)
open FormalRV.Audit.Gidney2025.SubmaskPP (subProd subFactor)
open FormalRV.Audit.Gidney2025.AnfFold (anfFoldN)

/-! ## §1.  XOR folds and the submask predicate -/

/-- XOR of the Boolean family `g` over `t < n`, accumulated in increasing `t`. -/
def xfold (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xfold g n ^^ g n

theorem xfold_succ (g : Nat → Bool) (n : Nat) : xfold g (n + 1) = (xfold g n ^^ g n) := rfl

theorem xfold_congr {g g' : Nat → Bool} : ∀ {n : Nat}, (∀ t, t < n → g t = g' t) →
    xfold g n = xfold g' n
  | 0, _ => rfl
  | n + 1, h => by
      rw [xfold_succ, xfold_succ, xfold_congr (fun t ht => h t (by omega)), h n (by omega)]

theorem xfold_add (g : Nat → Bool) (m : Nat) : ∀ n : Nat,
    xfold g (m + n) = (xfold g m ^^ xfold (fun t => g (m + t)) n)
  | 0 => by rw [Nat.add_zero]; exact (Bool.xor_false _).symm
  | n + 1 => by
      rw [← Nat.add_assoc, xfold_succ, xfold_succ, xfold_add g m n, Bool.xor_assoc]

theorem xfold_xor (g g' : Nat → Bool) : ∀ n : Nat,
    xfold (fun t => g t ^^ g' t) n = (xfold g n ^^ xfold g' n)
  | 0 => rfl
  | n + 1 => by
      rw [xfold_succ, xfold_succ, xfold_succ, xfold_xor g g' n]
      cases xfold g n <;> cases xfold g' n <;> cases g n <;> cases g' n <;> rfl

theorem xfold_false : ∀ n : Nat, xfold (fun _ => false) n = false
  | 0 => rfl
  | n + 1 => by rw [xfold_succ, xfold_false n]; rfl

/-- `t` is a submask of `x` on the low `m` bits. -/
def subB (x t : Nat) : Nat → Bool
  | 0 => true
  | m + 1 => subB x t m && (!Nat.testBit t m || Nat.testBit x m)

theorem subB_succ (x t m : Nat) :
    subB x t (m + 1) = (subB x t m && (!Nat.testBit t m || Nat.testBit x m)) := rfl

theorem subB_congr {x x' t t' : Nat} : ∀ {m : Nat},
    (∀ j, j < m → Nat.testBit x j = Nat.testBit x' j) →
    (∀ j, j < m → Nat.testBit t j = Nat.testBit t' j) → subB x t m = subB x' t' m
  | 0, _, _ => rfl
  | m + 1, hx, ht => by
      rw [subB_succ, subB_succ, subB_congr (fun j hj => hx j (by omega))
        (fun j hj => ht j (by omega)), hx m (by omega), ht m (by omega)]

/-- ★ the `.prog`'s `isSubmask(m, t, x)` (Lean `subProd x t m`) is the indicator of `subB x t m`. -/
theorem subProd_eq_subB (x t : Nat) : ∀ m : Nat, subProd x t m = if subB x t m then 1 else 0
  | 0 => rfl
  | m + 1 => by
      show subProd x t m * subFactor x t m = _
      rw [subProd_eq_subB x t m, subB_succ]
      unfold subFactor bitN
      cases subB x t m <;> cases Nat.testBit t m <;> cases Nat.testBit x m <;> rfl

/-! ## §2.  Möbius inversion over the subsets of the low `a` bits, as a Boolean identity -/

/-- the zeta transform over the low `a` bits: XOR of `h t` over the submasks `t < 2^a` of `s`. -/
def zeta (a : Nat) (h : Nat → Bool) (s : Nat) : Bool :=
  xfold (fun t => subB s t a && h t) (2 ^ a)

theorem zeta_congr (a : Nat) {h h' : Nat → Bool} (hh : ∀ t, t < 2 ^ a → h t = h' t)
    (s : Nat) : zeta a h s = zeta a h' s :=
  xfold_congr (fun t ht => by rw [hh t ht])

theorem zeta_xor (a : Nat) (h h' : Nat → Bool) (s : Nat) :
    zeta a (fun t => h t ^^ h' t) s = (zeta a h s ^^ zeta a h' s) := by
  unfold zeta
  rw [← xfold_xor]
  exact xfold_congr (fun t _ => by
    show (subB s t a && (h t ^^ h' t)) = ((subB s t a && h t) ^^ (subB s t a && h' t))
    cases subB s t a <;> cases h t <;> cases h' t <;> rfl)

theorem zeta_zero (h : Nat → Bool) (s : Nat) : zeta 0 h s = h 0 := by
  show (false ^^ (true && h 0)) = h 0
  cases h 0 <;> rfl

/-- below `2^a` the top bit is clear, so adding it to the lattice changes nothing. -/
theorem zeta_succ_low (a : Nat) (h : Nat → Bool) (s : Nat) (hs : s < 2 ^ a) :
    zeta (a + 1) h s = zeta a h s := by
  have h1 : xfold (fun t => subB s t (a + 1) && h t) (2 ^ a)
      = xfold (fun t => subB s t a && h t) (2 ^ a) := by
    apply xfold_congr
    intro t ht
    rw [subB_succ, Nat.testBit_lt_two_pow ht]
    simp
  have h2 : xfold (fun t => subB s (2 ^ a + t) (a + 1) && h (2 ^ a + t)) (2 ^ a) = false := by
    rw [← xfold_false (2 ^ a)]
    apply xfold_congr
    intro t ht
    rw [subB_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ht,
      Nat.testBit_lt_two_pow hs]
    simp
  unfold zeta
  rw [Nat.pow_succ, Nat.mul_two, xfold_add, h1, h2, Bool.xor_false]

/-- with the top bit set, both halves of the lattice contribute. -/
theorem zeta_succ_high (a : Nat) (h : Nat → Bool) (s : Nat) (hs : s < 2 ^ a) :
    zeta (a + 1) h (2 ^ a + s) = (zeta a h s ^^ zeta a (fun t => h (2 ^ a + t)) s) := by
  have hlow : ∀ t, subB (2 ^ a + s) t a = subB s t a := fun _ =>
    subB_congr (fun j hj => Nat.testBit_two_pow_add_gt hj s) (fun _ _ => rfl)
  have h1 : xfold (fun t => subB (2 ^ a + s) t (a + 1) && h t) (2 ^ a)
      = xfold (fun t => subB s t a && h t) (2 ^ a) := by
    apply xfold_congr
    intro t ht
    rw [subB_succ, Nat.testBit_lt_two_pow ht, hlow t]
    simp
  have h2 : xfold (fun t => subB (2 ^ a + s) (2 ^ a + t) (a + 1) && h (2 ^ a + t)) (2 ^ a)
      = xfold (fun t => subB s t a && h (2 ^ a + t)) (2 ^ a) := by
    apply xfold_congr
    intro t ht
    have hc : subB (2 ^ a + s) (2 ^ a + t) a = subB s t a :=
      subB_congr (fun j hj => Nat.testBit_two_pow_add_gt hj s)
        (fun j hj => Nat.testBit_two_pow_add_gt hj t)
    rw [subB_succ, hc, Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow ht, Nat.testBit_lt_two_pow hs]
    simp
  unfold zeta
  rw [Nat.pow_succ, Nat.mul_two, xfold_add, h1, h2]

/-- ★★★★★ **MÖBIUS INVERSION OVER GF(2)**: the zeta transform over the low `a` bits is an
involution on every address `x < 2^a`. -/
theorem zeta_zeta (a : Nat) :
    ∀ (g : Nat → Bool) (x : Nat), x < 2 ^ a → zeta a (zeta a g) x = g x := by
  induction a with
  | zero =>
      intro g x hx
      have hx0 : x = 0 := by rw [Nat.pow_zero] at hx; omega
      subst hx0
      rw [zeta_zero, zeta_zero]
  | succ a ih =>
      intro g x hx
      have hlowg : ∀ t, t < 2 ^ a → zeta (a + 1) g t = zeta a g t :=
        fun t ht => zeta_succ_low a g t ht
      have hbase : ∀ y, y < 2 ^ a → zeta a (zeta (a + 1) g) y = g y := by
        intro y hy
        rw [zeta_congr a hlowg y]
        exact ih g y hy
      by_cases hxa : x < 2 ^ a
      · rw [zeta_succ_low a _ x hxa]
        exact hbase x hxa
      · obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ a + y := ⟨x - 2 ^ a, by omega⟩
        have hy : y < 2 ^ a := by rw [Nat.pow_succ] at hx; omega
        have hhigh : ∀ t, t < 2 ^ a →
            zeta (a + 1) g (2 ^ a + t) = (zeta a g t ^^ zeta a (fun u => g (2 ^ a + u)) t) :=
          fun t ht => zeta_succ_high a g t ht
        rw [zeta_succ_high a _ y hy, hbase y hy, zeta_congr a hhigh y, zeta_xor, ih g y hy,
          ih (fun u => g (2 ^ a + u)) y hy]
        cases g y <;> simp

/-! ## §3.  `anfTab` and the fold that reads it -/

/-- ★ the ANF coefficient word of block entry `s`, `W` bits wide: bit `b` is the XOR of bit `b`
of `f t` over the submasks `t < 2^a` of `s`. -/
def anfTab (a W : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  bitWord (fun b => zeta a (fun t => Nat.testBit (f t) b) s) W

theorem anfTab_lt (a W : Nat) (f : Nat → Nat) (s : Nat) : anfTab a W f s < 2 ^ W :=
  bitWord_lt _ W

theorem testBit_anfTab (a W : Nat) (f : Nat → Nat) (s b : Nat) (hb : b < W) :
    Nat.testBit (anfTab a W f s) b = zeta a (fun t => Nat.testBit (f t) b) s :=
  testBit_bitWord _ W b hb

theorem anfFoldN_lt (tanf : Nat → Nat) (a W tOff addr : Nat) :
    ∀ n, anfFoldN tanf a W tOff addr n < 2 ^ W
  | 0 => Nat.two_pow_pos W
  | n + 1 => by
      show xorNN W _ _ < 2 ^ W
      exact xorNN_lt W _ _

/-- bit `b < W` of the fold is the XOR of the table bits over the submasks of `addr` read so far. -/
theorem testBit_anfFoldN (tanf : Nat → Nat) (a W tOff addr b : Nat) (hb : b < W) :
    ∀ n, Nat.testBit (anfFoldN tanf a W tOff addr n) b
      = xfold (fun s => subB addr s a && Nat.testBit (tanf (tOff + s)) b) n
  | 0 => Nat.zero_testBit b
  | n + 1 => by
      show Nat.testBit (xorNN W (anfFoldN tanf a W tOff addr n)
        (subProd addr n a * tanf (tOff + n))) b = _
      rw [testBit_xorNN _ _ W b hb, testBit_anfFoldN tanf a W tOff addr b hb n, xfold_succ,
        subProd_eq_subB]
      cases subB addr n a <;> simp

/-- ★★★★★★ **AN ANF TABLE REPRODUCES ANY FUNCTION THROUGH `anfFoldN`.**  If block `tOff` of
`Tanf` holds `anfTab a W f`, the fold over all `2^a` selectors returns `f addr` truncated to `W`
bits, for every address `addr < 2^a`. -/
theorem anfFoldN_anfTab (tanf : Nat → Nat) (a W tOff : Nat) (f : Nat → Nat)
    (htab : ∀ s, s < 2 ^ a → tanf (tOff + s) = anfTab a W f s)
    (addr : Nat) (haddr : addr < 2 ^ a) :
    anfFoldN tanf a W tOff addr (2 ^ a) = f addr % 2 ^ W := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow]
  by_cases hb : b < W
  · have hz : xfold (fun s => subB addr s a && Nat.testBit (tanf (tOff + s)) b) (2 ^ a)
        = zeta a (zeta a (fun t => Nat.testBit (f t) b)) addr :=
      xfold_congr (fun s hs => by rw [htab s hs, testBit_anfTab a W f s b hb])
    rw [testBit_anfFoldN tanf a W tOff addr b hb, decide_eq_true hb, Bool.true_and, hz,
      zeta_zeta a _ addr haddr]
  · have hlt : anfFoldN tanf a W tOff addr (2 ^ a) < 2 ^ b :=
      Nat.lt_of_lt_of_le (anfFoldN_lt tanf a W tOff addr _)
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt, decide_eq_false hb, Bool.false_and]

/-- the same, for a function whose values already fit in `W` bits. -/
theorem anfFoldN_anfTab_of_lt (tanf : Nat → Nat) (a W tOff : Nat) (f : Nat → Nat)
    (htab : ∀ s, s < 2 ^ a → tanf (tOff + s) = anfTab a W f s)
    (hf : ∀ t, t < 2 ^ a → f t < 2 ^ W)
    (addr : Nat) (haddr : addr < 2 ^ a) :
    anfFoldN tanf a W tOff addr (2 ^ a) = f addr := by
  rw [anfFoldN_anfTab tanf a W tOff f htab addr haddr, Nat.mod_eq_of_lt (hf addr haddr)]

/-- ⚠ anti-vacuity: on two address bits the ANF of the identity is `0, 1, 2, 0` (the top
coefficient cancels), and the fold over that table reads back `3` at address `3`. -/
theorem anfTab_is_satisfiable :
    anfTab 2 2 (fun t => t) 1 = 1 ∧ anfTab 2 2 (fun t => t) 2 = 2
      ∧ anfTab 2 2 (fun t => t) 3 = 0
      ∧ anfFoldN (anfTab 2 2 (fun t => t)) 2 2 0 3 (2 ^ 2) = 3 := by
  decide

/-! ## §4.  The transposed phase table -/

/-- ★ entry `J = base*4096 + r` with split width `h = hOf base` holds at bit `mH < K` the bit
`r / 2^h` of `tanf (base + r % 2^h + 2^h*mH)`. -/
def tbarOf (hOf : Nat → Nat) (K : Nat) (tanf : Nat → Nat) (J : Nat) : Nat :=
  bitWord (fun mH => Nat.testBit
      (tanf (J / 4096 + J % 4096 % 2 ^ hOf (J / 4096) + 2 ^ hOf (J / 4096) * mH))
      (J % 4096 / 2 ^ hOf (J / 4096))) K

theorem tbarOf_lt (hOf : Nat → Nat) (K : Nat) (tanf : Nat → Nat) (J : Nat) :
    tbarOf hOf K tanf J < 2 ^ K :=
  bitWord_lt _ K

theorem tbarOf_testBit (hOf : Nat → Nat) (K : Nat) (tanf : Nat → Nat) (base b mL mH : Nat)
    (hmL : mL < 2 ^ hOf base) (hr : b * 2 ^ hOf base + mL < 4096) (hmH : mH < K) :
    Nat.testBit (tbarOf hOf K tanf (base * 4096 + b * 2 ^ hOf base + mL)) mH
      = Nat.testBit (tanf (base + mL + 2 ^ hOf base * mH)) b := by
  have hdiv : (base * 4096 + b * 2 ^ hOf base + mL) / 4096 = base := by omega
  have hmod : (base * 4096 + b * 2 ^ hOf base + mL) % 4096 = b * 2 ^ hOf base + mL := by omega
  have hlo : (b * 2 ^ hOf base + mL) % 2 ^ hOf base = mL := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmL]
  have hhi : (b * 2 ^ hOf base + mL) / 2 ^ hOf base = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hmL,
      Nat.zero_add]
  unfold tbarOf
  rw [testBit_bitWord _ K mH hmH, hdiv, hmod, hlo, hhi]

theorem shr_mod_two_eq (x k : Nat) : (x >>> k) % 2 = if Nat.testBit x k then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, div_mod_two_eq_bit]

/-- ★★★★★ **THE TRANSPOSED TABLE'S BIT LAW**, in the `bit(e,k) = (e >>> k) % 2` form. -/
theorem tbarOf_bit (hOf : Nat → Nat) (K : Nat) (tanf : Nat → Nat) (base b mL mH : Nat)
    (hmL : mL < 2 ^ hOf base) (hr : b * 2 ^ hOf base + mL < 4096) (hmH : mH < K) :
    (tbarOf hOf K tanf (base * 4096 + b * 2 ^ hOf base + mL) >>> mH) % 2
      = (tanf (base + mL + 2 ^ hOf base * mH) >>> b) % 2 := by
  rw [shr_mod_two_eq, shr_mod_two_eq, tbarOf_testBit hOf K tanf base b mL mH hmL hr hmH]

/-- the same law in the rail's `bitN` form. -/
theorem tbarOf_bitN (hOf : Nat → Nat) (K : Nat) (tanf : Nat → Nat) (base b mL mH : Nat)
    (hmL : mL < 2 ^ hOf base) (hr : b * 2 ^ hOf base + mL < 4096) (hmH : mH < K) :
    bitN (tbarOf hOf K tanf (base * 4096 + b * 2 ^ hOf base + mL)) mH
      = bitN (tanf (base + mL + 2 ^ hOf base * mH)) b := by
  unfold bitN
  rw [tbarOf_testBit hOf K tanf base b mL mH hmL hr hmH]

#verify_clean zeta_zeta
#verify_clean anfFoldN_anfTab
#verify_clean anfFoldN_anfTab_of_lt
#verify_clean anfTab_is_satisfiable
#verify_clean tbarOf_testBit
#verify_clean tbarOf_bit
#verify_clean tbarOf_bitN

end FormalRV.Audit.Gidney2025.WitnessTables
