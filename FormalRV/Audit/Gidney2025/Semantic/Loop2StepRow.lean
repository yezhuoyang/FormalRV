/-
  FormalRV.Audit.Gidney2025.Semantic.Loop2StepRow — `gLoop2Step`, the long-division step.

      gadget gLoop2Step[q: dlogBase + 3*(n+2), c: cb + 2*n - 1](n, cl, modulus, dlogBase, cb):
        @ shift(dlogBase): addConstNoCarry(n+1, 2^(n+1) - modulus*2^(n-cl), cb)
        @ shift(dlogBase): conditionalAddPNC(n, 3*n+1, modulus*2^(n-cl), cb+n)

      ensures  {{ |loop2Step(cl, modulus, x, n)⟩_q[dlogBase+1, dlogBase+3*(n+2)+1 : 3) }}

  ★ THE FOUR PIECES WERE ALREADY BUILT; THIS FILE IS THE JOIN.
    * `ConstAdders.MxLC_gLoop2Step`    — the channel, as a mixture ledger over `cb`
    * `AddConstIsAddition`             — each statement's DATA MAP is the corresponding adder gate
    * `Loop2Arith`                     — and those two adders compute `loop2Step` (validated first)
    * `CarryClean`                     — the intermediate state's carries are |0⟩

  ★★ §1 IS THE MISSING GLUE AND IT IS ONE LEMMA.  `Gate.applyNat (shiftGate b g)` IS
  `shiftMap b (Gate.applyNat g)` — the two shift functions of this tree (which take their argument
  in OPPOSITE order, `q + b` vs `off + q`) meet here.  With it, `shiftMap_comp` (which has NO side
  condition) collapses `l2sMap1`/`l2sMap2` into the shift of a SINGLE base-zero map, and every
  base-zero lemma transports for free.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.ConstAdders
import FormalRV.Audit.Gidney2025.Semantic.AddConstIsAddition
import FormalRV.Audit.Gidney2025.Semantic.CarryClean
import FormalRV.Audit.Gidney2025.Semantic.Loop2Arith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.Loop2StepRow

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.MeasAdder (shiftMap shiftMap_at shiftMap_below shiftMap_comp shiftMap_id
  vCas vFwd vMFirst vRevSeg)
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate)
open FormalRV.BQAlgo (prepareConstRead prepareMaskedConstRead carry_idx read_idx target_idx
  adder_input_F Gate.applyNat)
open FormalRV.Audit.Gidney2025.ConstAdders (l2D l2P l2sMap1 l2sMap2)
open FormalRV.Audit.Gidney2025.AddConstIsAddition (addConstAll_eq_addConstGate_off_carry
  condAddAll_eq_condAddGate_off_band adder_input_F_target)
open FormalRV.Audit.Gidney2025.CarryClean (ncChain_carry_clean)
open FormalRV.Audit.Gidney2025.AddConstIsAddition (Ptw_prepareConstRead)
open FormalRV.QParamSpec.MeasAdder (Cng Frm Cng_vMFirst Cng_vRevSeg Cng_vCas Cng_vFwd
  Frm_vMFirst Frm_vRevSeg Frm_vCas Frm_vFwd)
open FormalRV.BQAlgo (addConstGate conditionalAddConstGate addConstGate_state_eq_general
  prepareConstRead_preserves_outside prepareMaskedConstRead_preserves_outside
  condAddGate_state_eq_tight)

/-! ## §1 ★★★★★★★ THE TWO SHIFT FUNCTIONS MEET

⚠ THEY TAKE THEIR ARGUMENT IN OPPOSITE ORDER — `shiftGate` emits `q + b`, `GateLang.gateShift`
emits `off + q` — and that is exactly why this bridge is worth stating once instead of being
re-derived at every use. -/

theorem applyNat_shiftGate_eq_shiftMap (b : Nat) (g : Gate) :
    Gate.applyNat (shiftGate b g) = shiftMap b (Gate.applyNat g) := by
  funext f i
  rw [applyNat_shiftGate b g f i]
  rfl

/-! ## §2 …SO EACH STATEMENT'S MAP IS THE SHIFT OF A BASE-ZERO MAP

⚠ THE FOUR FACTORS ARE NAMED, NOT INLINED, FOR THE REASON `ConstAdders` §19 already records:
`shiftMap_comp`'s higher-order unifier splits a composite at the WRONG point (it happily takes
`F := id`).  Naming them and passing them EXPLICITLY pins the split. -/

/-- statement one's constant-read gate. -/
noncomputable def l2P1 (m cl modulus : Nat) : Gate :=
  prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus)

/-- …and the measured-adder value chain it conjugates. -/
noncomputable def l2V1 (m : Nat) : BasisFn → BasisFn :=
  fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))

/-- statement two's masked constant-read gate. -/
noncomputable def l2P2 (m cl modulus : Nat) : Gate :=
  prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)

noncomputable def l2V2 (m : Nat) : BasisFn → BasisFn :=
  fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h)))

/-- statement one's data map at base zero. -/
noncomputable def l2sB1 (m cl modulus : Nat) : BasisFn → BasisFn :=
  fun g => Gate.applyNat (l2P1 m cl modulus) (l2V1 m (Gate.applyNat (l2P1 m cl modulus) g))

/-- statement two's, likewise. -/
noncomputable def l2sB2 (m cl modulus : Nat) : BasisFn → BasisFn :=
  fun g => Gate.applyNat (l2P2 m cl modulus) (l2V2 m (Gate.applyNat (l2P2 m cl modulus) g))

theorem l2sMap1_eq_shift (dlogBase m cl modulus : Nat) :
    l2sMap1 dlogBase m cl modulus = shiftMap dlogBase (l2sB1 m cl modulus) := by
  have h1 : l2sB1 m cl modulus
      = (fun g => Gate.applyNat (l2P1 m cl modulus)
          ((fun f => l2V1 m (Gate.applyNat (l2P1 m cl modulus) f)) g)) := rfl
  rw [h1,
    shiftMap_comp dlogBase (fun f => l2V1 m (Gate.applyNat (l2P1 m cl modulus) f))
      (Gate.applyNat (l2P1 m cl modulus)),
    shiftMap_comp dlogBase (Gate.applyNat (l2P1 m cl modulus)) (l2V1 m),
    ← applyNat_shiftGate_eq_shiftMap]
  rfl

theorem l2sMap2_eq_shift (dlogBase m cl modulus : Nat) :
    l2sMap2 dlogBase m cl modulus = shiftMap dlogBase (l2sB2 m cl modulus) := by
  have h1 : l2sB2 m cl modulus
      = (fun g => Gate.applyNat (l2P2 m cl modulus)
          ((fun f => l2V2 m (Gate.applyNat (l2P2 m cl modulus) f)) g)) := rfl
  rw [h1,
    shiftMap_comp dlogBase (fun f => l2V2 m (Gate.applyNat (l2P2 m cl modulus) f))
      (Gate.applyNat (l2P2 m cl modulus)),
    shiftMap_comp dlogBase (Gate.applyNat (l2P2 m cl modulus)) (l2V2 m),
    ← applyNat_shiftGate_eq_shiftMap]
  rfl

/-- ★★★★★★ **THE WHOLE GADGET'S MAP IS THE SHIFT OF ONE BASE-ZERO MAP.** -/
theorem l2sMap_eq_shift (dlogBase m cl modulus : Nat) :
    (fun f => l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus f))
      = shiftMap dlogBase (fun f => l2sB2 m cl modulus (l2sB1 m cl modulus f)) := by
  rw [shiftMap_comp dlogBase (l2sB1 m cl modulus) (l2sB2 m cl modulus),
    l2sMap1_eq_shift, l2sMap2_eq_shift]

/-! ## §3 ★★★★★★★ STATEMENT ONE'S **FULL** OUTPUT STATE

⚠ NOT ONLY THE TARGET REGISTER.  The next statement's arithmetic lemma
(`condAddGate_state_eq_tight`) takes an `adder_input_F` — reads at `|0⟩`, carries at `|0⟩` — so a
target-bits-only reading would not compose.  The two halves are:
  * OFF the carries, `AddConstIsAddition` §4 turns the measured chain into `addConstGate`, whose
    `_state_eq_general` is a FULL state equality;
  * AT the carries, `CarryClean.ncChain_carry_clean` gives `false`, and `adder_input_F` is `false`
    there too.  They meet. -/

theorem adder_input_carry (n a b i : Nat) : adder_input_F n a b (carry_idx i) = false := by
  show (match (3 * i + 2) % 3 with
        | 0 => decide ((3 * i + 2) / 3 < n) && Nat.testBit a ((3 * i + 2) / 3)
        | 1 => decide ((3 * i + 2) / 3 < n) && Nat.testBit b ((3 * i + 2) / 3)
        | _ => false) = false
  rw [show (3 * i + 2) % 3 = 2 from by omega]

theorem prep1_carry (m cl modulus : Nat) (f : BasisFn) (i : Nat) :
    Gate.applyNat (l2P1 m cl modulus) f (carry_idx i) = f (carry_idx i) :=
  prepareConstRead_preserves_outside (m + 1 + 2) (l2D (m + 2) cl modulus) f (carry_idx i)
    (fun j _ => by unfold read_idx carry_idx; omega)

theorem prep2_carry (m cl modulus : Nat) (f : BasisFn) (i : Nat) :
    Gate.applyNat (l2P2 m cl modulus) f (carry_idx i) = f (carry_idx i) :=
  prepareMaskedConstRead_preserves_outside (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1) f
    (carry_idx i) (fun j _ => by unfold read_idx carry_idx; omega)

/-- ★★★★★★★ **`addConstNoCarry(n+1, D, ·)`'s DATA MAP, AS A STATE.** -/
theorem l2sB1_state (m cl modulus x : Nat)
    (hD : l2D (m + 2) cl modulus < 2 ^ (m + 3)) (hx : x < 2 ^ (m + 3)) :
    l2sB1 m cl modulus (adder_input_F (m + 3) 0 x)
      = adder_input_F (m + 3) 0 ((x + l2D (m + 2) cl modulus) % 2 ^ (m + 3)) := by
  funext q
  by_cases hc : q % 3 = 2
  · obtain ⟨i, rfl⟩ : ∃ i, q = carry_idx i := ⟨q / 3, by unfold carry_idx; omega⟩
    rw [l2sB1, prep1_carry, l2V1,
      ncChain_carry_clean (m + 1) _
        (fun j => by rw [prep1_carry]; exact adder_input_carry (m + 3) 0 x j) i,
      adder_input_carry (m + 3) 0 _ i]
  · have hq : ∀ mm, q ≠ carry_idx mm := fun mm he => hc (by rw [he]; unfold carry_idx; omega)
    rw [l2sB1, l2V1, l2P1,
      addConstAll_eq_addConstGate_off_carry (m + 1) (l2D (m + 2) cl modulus) _ q hq,
      addConstGate_state_eq_general (m + 3) (l2D (m + 2) cl modulus) x (by omega) hD hx]

/-! ## §4 ★★★★★★★ STATEMENT TWO'S **FULL** OUTPUT STATE

⚠ ITS FLAG IS A DATA WIRE OF STATEMENT ONE'S REGISTER, not an ancilla: `conditionalAddPNC(n, 3n+1,
…)` reads wire `3*(m+2)+1`, which is TARGET BIT `m+2` — i.e. exactly `bit(y, n)` in `l2fix`.  That
is why the input here is an `adder_input_F` UPDATED at the flag, and why the output is too. -/

/-- ★★★★★★★ **`conditionalAddPNC(n, 3n+1, P, ·)`'s DATA MAP, AS A STATE.** -/
theorem l2sB2_state (m cl modulus y : Nat) (flag : Bool)
    (hP : l2P (m + 2) cl modulus < 2 ^ (m + 2)) (hy : y < 2 ^ (m + 2)) :
    l2sB2 m cl modulus (update (adder_input_F (m + 2) 0 y) (3 * (m + 2) + 1) flag)
      = update (adder_input_F (m + 2) 0
          ((y + (if flag then l2P (m + 2) cl modulus else 0)) % 2 ^ (m + 2)))
          (3 * (m + 2) + 1) flag := by
  have hin : ∀ j, Gate.applyNat (l2P2 m cl modulus)
      (update (adder_input_F (m + 2) 0 y) (3 * (m + 2) + 1) flag) (carry_idx j) = false := by
    intro j
    rw [prep2_carry, update_apply, if_neg (by unfold carry_idx; omega)]
    exact adder_input_carry (m + 2) 0 y j
  funext q
  by_cases hc : q % 3 = 2
  · obtain ⟨i, rfl⟩ : ∃ i, q = carry_idx i := ⟨q / 3, by unfold carry_idx; omega⟩
    rw [l2sB2, prep2_carry, l2V2, ncChain_carry_clean m _ hin i,
      update_apply, if_neg (by unfold carry_idx; omega), adder_input_carry (m + 2) 0 _ i]
  · have hq : ∀ mm, mm < m + 2 → q ≠ carry_idx mm :=
      fun mm _ he => hc (by rw [he]; unfold carry_idx; omega)
    rw [l2sB2, l2V2, l2P2,
      condAddAll_eq_condAddGate_off_band m (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)
        (fun mm _ => by unfold carry_idx; omega) _ q hq,
      condAddGate_state_eq_tight (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1) y flag
        (by omega) hP hy (by omega)]

/-! ## §5 LOCALITY — the two statements have DIFFERENT widths, so each must be read on its own band

⚠ `addConstNoCarry` runs at width `n+1` and `conditionalAddPNC` at width `n`, over a register of
`n+2` cells.  So neither `_state` lemma above applies to the WHOLE register directly: §5 supplies
the two halves that let them, `Cng` (agree below `B` ⇒ agree below `B`) and `Frm` (fix above `B`),
both of which the value chain already has cell by cell in `MeasAdderClassical`. -/

theorem Cng_comp (B : Nat) (F G : BasisFn → BasisFn) (hF : Cng B F) (hG : Cng B G) :
    Cng B (fun f => G (F f)) :=
  fun f g h k hk => hG _ _ (fun j hj => hF f g h j hj) k hk

theorem Frm_comp (B : Nat) (F G : BasisFn → BasisFn) (hF : Frm B F) (hG : Frm B G) :
    Frm B (fun f => G (F f)) := by
  intro f k hk
  show G (F f) k = f k
  rw [hG _ k hk, hF f k hk]

theorem Cng_l2V1 (m : Nat) : Cng (3 * (m + 3)) (l2V1 m) := by
  intro f g hfg
  exact Cng_vMFirst (by omega) _ _
    (Cng_vRevSeg (m + 1) (by omega) (m + 1) _ _
      (Cng_vCas (m + 1 + 2) (fun p _ => by omega) _ _ (Cng_vFwd (m + 1) (by omega) f g hfg)))

theorem Frm_l2V1 (m : Nat) : Frm (3 * (m + 3)) (l2V1 m) := by
  intro f k hk
  show vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) f))) k = f k
  rw [Frm_vMFirst (B := 3 * (m + 3)) (by omega) _ k hk,
    Frm_vRevSeg (B := 3 * (m + 3)) (m + 1) (by omega) (m + 1) _ k hk,
    Frm_vCas (B := 3 * (m + 3)) (m + 1 + 2) (fun p _ => by omega) _ k hk,
    Frm_vFwd (B := 3 * (m + 3)) (m + 1) (by omega) f k hk]

theorem Cng_prep1 (m cl modulus : Nat) :
    Cng (3 * (m + 3)) (Gate.applyNat (l2P1 m cl modulus)) :=
  fun f g h k hk =>
    Ptw_prepareConstRead (m + 1 + 2) (l2D (m + 2) cl modulus) f g k (h k hk)

theorem Frm_prep1 (m cl modulus : Nat) :
    Frm (3 * (m + 3)) (Gate.applyNat (l2P1 m cl modulus)) :=
  fun f k hk =>
    prepareConstRead_preserves_outside (m + 1 + 2) (l2D (m + 2) cl modulus) f k
      (fun j hj => by unfold read_idx; omega)

/-- ⚠ THE FACTORS ARE PINNED EXPLICITLY.  With `_`s the unifier takes the inner factor to be
`fun f => f` and proves a different (true, useless) statement — the same trap `ConstAdders` §19
records for `MxLC_seq'`. -/
theorem Cng_l2sB1 (m cl modulus : Nat) : Cng (3 * (m + 3)) (l2sB1 m cl modulus) := by
  have h : l2sB1 m cl modulus
      = (fun f => Gate.applyNat (l2P1 m cl modulus)
          ((fun g => l2V1 m (Gate.applyNat (l2P1 m cl modulus) g)) f)) := rfl
  rw [h]
  exact Cng_comp (3 * (m + 3)) (fun g => l2V1 m (Gate.applyNat (l2P1 m cl modulus) g))
    (Gate.applyNat (l2P1 m cl modulus))
    (Cng_comp (3 * (m + 3)) (Gate.applyNat (l2P1 m cl modulus)) (l2V1 m)
      (Cng_prep1 m cl modulus) (Cng_l2V1 m))
    (Cng_prep1 m cl modulus)

theorem Frm_l2sB1 (m cl modulus : Nat) : Frm (3 * (m + 3)) (l2sB1 m cl modulus) := by
  have h : l2sB1 m cl modulus
      = (fun f => Gate.applyNat (l2P1 m cl modulus)
          ((fun g => l2V1 m (Gate.applyNat (l2P1 m cl modulus) g)) f)) := rfl
  rw [h]
  exact Frm_comp (3 * (m + 3)) (fun g => l2V1 m (Gate.applyNat (l2P1 m cl modulus) g))
    (Gate.applyNat (l2P1 m cl modulus))
    (Frm_comp (3 * (m + 3)) (Gate.applyNat (l2P1 m cl modulus)) (l2V1 m)
      (Frm_prep1 m cl modulus) (Frm_l2V1 m))
    (Frm_prep1 m cl modulus)

/-! ## §6 THE BIT SPLIT — the one piece of `Nat` arithmetic the join needs

Both `l2sub` and `l2fix` have the shape `(high part) + (low part mod 2^k)`, so reading a bit of
either is a case split at `k`. -/

theorem sub_mod_self (Y k : Nat) : Y - Y % 2 ^ k = 2 ^ k * (Y / 2 ^ k) := by
  have h := Nat.div_add_mod Y (2 ^ k)
  omega

theorem sub_mod_zero (Y k : Nat) : (Y - Y % 2 ^ k) % 2 ^ k = 0 := by
  rw [sub_mod_self, Nat.mul_mod_right]

theorem testBit_split (k A B i : Nat) (hA : A % 2 ^ k = 0) (hB : B < 2 ^ k) :
    Nat.testBit (A + B) i = if i < k then Nat.testBit B i else Nat.testBit A i := by
  have hA' : 2 ^ k * (A / 2 ^ k) = A := by
    have hdm := Nat.div_add_mod A (2 ^ k)
    rw [hA, Nat.add_zero] at hdm
    exact hdm
  by_cases hi : i < k
  · rw [if_pos hi]
    have h1 : Nat.testBit (A + B) i = Nat.testBit ((A + B) % 2 ^ k) i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    have h2 : Nat.testBit B i = Nat.testBit (B % 2 ^ k) i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    rw [h1, h2, Nat.add_mod, hA, Nat.zero_add, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  · rw [if_neg hi]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
    rw [Nat.testBit_add, Nat.testBit_add]
    congr 1
    conv_lhs => rw [← hA']
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hB, Nat.add_zero]

/-- the high half of a value is unchanged by clearing its low `k` bits. -/
theorem testBit_sub_low (Y k i : Nat) (hi : k ≤ i) :
    Nat.testBit (Y - Y % 2 ^ k) i = Nat.testBit Y i := by
  have hle : Y % 2 ^ k ≤ Y := Nat.mod_le _ _
  have hsplit := testBit_split k (Y - Y % 2 ^ k) (Y % 2 ^ k) i (sub_mod_zero Y k)
    (Nat.mod_lt _ (by positivity))
  rw [show Y - Y % 2 ^ k + Y % 2 ^ k = Y from by omega, if_neg (by omega)] at hsplit
  exact hsplit.symm

/-! ## §7 STATEMENT ONE, ON THE **WHOLE** `n+2`-CELL REGISTER

⚠ Its width is `n+1`, the register's is `n+2`.  `Cng` carries the `_state` lemma onto the low
band and `Frm` leaves the top cell alone — which is exactly why the `l2sub` `define` reads
`(x - x%2^(n+1)) + …` rather than a bare `mod`. -/

/-- the value after statement one, as a `Nat` — `l2sub`'s own shape. -/
def l2Y (m cl modulus x : Nat) : Nat :=
  (x - x % 2 ^ (m + 3)) + (x % 2 ^ (m + 3) + l2D (m + 2) cl modulus) % 2 ^ (m + 3)

theorem adder_input_apply (n a b q : Nat) :
    adder_input_F n a b q
      = (match q % 3 with
         | 0 => decide (q / 3 < n) && Nat.testBit a (q / 3)
         | 1 => decide (q / 3 < n) && Nat.testBit b (q / 3)
         | _ => false) := rfl

theorem l2Y_lowbit (m cl modulus x i : Nat) (hi : i < m + 3) :
    Nat.testBit (l2Y m cl modulus x) i
      = Nat.testBit ((x % 2 ^ (m + 3) + l2D (m + 2) cl modulus) % 2 ^ (m + 3)) i := by
  rw [l2Y, testBit_split (m + 3) _ _ i (sub_mod_zero x (m + 3))
    (Nat.mod_lt _ (by positivity)), if_pos hi]

theorem l2Y_highbit (m cl modulus x i : Nat) (hi : m + 3 ≤ i) :
    Nat.testBit (l2Y m cl modulus x) i = Nat.testBit x i := by
  rw [l2Y, testBit_split (m + 3) _ _ i (sub_mod_zero x (m + 3))
    (Nat.mod_lt _ (by positivity)), if_neg (by omega)]
  exact testBit_sub_low x (m + 3) i hi

/-- ★★★★★★ **STATEMENT ONE, ON THE WIDE REGISTER.** -/
theorem l2sB1_wide (m cl modulus x : Nat)
    (hD : l2D (m + 2) cl modulus < 2 ^ (m + 3)) :
    l2sB1 m cl modulus (adder_input_F (m + 4) 0 x)
      = adder_input_F (m + 4) 0 (l2Y m cl modulus x) := by
  have hagree : ∀ k, k < 3 * (m + 3) →
      adder_input_F (m + 4) 0 x k = adder_input_F (m + 3) 0 (x % 2 ^ (m + 3)) k := by
    intro k hk
    rw [adder_input_apply, adder_input_apply]
    have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]; simp
    · rw [h3]
      simp [Nat.testBit_mod_two_pow, show k / 3 < m + 4 from by omega,
        show k / 3 < m + 3 from by omega]
    · rw [h3]
  funext q
  by_cases hq : q < 3 * (m + 3)
  · rw [Cng_l2sB1 m cl modulus _ _ hagree q hq,
      l2sB1_state m cl modulus (x % 2 ^ (m + 3)) hD (Nat.mod_lt _ (by positivity)),
      adder_input_apply, adder_input_apply]
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]; simp
    · rw [h3, l2Y_lowbit m cl modulus x (q / 3) (by omega)]
      simp [show q / 3 < m + 3 from by omega, show q / 3 < m + 4 from by omega]
    · rw [h3]
  · rw [Frm_l2sB1 m cl modulus _ q (by omega), adder_input_apply, adder_input_apply]
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]
    · rw [h3, l2Y_highbit m cl modulus x (q / 3) (by omega)]
    · rw [h3]

end FormalRV.Audit.Gidney2025.Loop2StepRow
