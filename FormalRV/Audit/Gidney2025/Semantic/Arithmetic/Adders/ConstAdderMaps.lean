/-
  FormalRV.Audit.Gidney2025.Semantic.ConstAdderMaps —
  ★★★★★★★ **THE TWO CONSTANT-ADDER DATA MAPS, AT AN ARBITRARY CONSTANT.**

  `Gidney2025.prog`'s long-division loop and its inverse are built from the SAME two units:

      addConstNoCarry(n+1, D, …)          — `cB1 m D`,  width `m+3`
      conditionalAddPNC(n, 3n+1, P, …)    — `cB2 m P`,  width `m+2`, flag = target bit `n`

  `gLoop2Step` runs `cB2 ∘ cB1`; `gUnloop2Step` runs `cB1 ∘ cB2` with different constants.  So the
  state lemmas, the locality lemmas and the bit split are stated ONCE here, over the constant, and
  BOTH rows are instances.  (Before this file they were written into `Loop2StepRow` with
  `l2D`/`l2P` baked in, which would have forced a second copy for the inverse.)

  ★ §1 IS THE GLUE THE WHOLE LANE TURNS ON.  `Gate.applyNat (shiftGate b g)` **IS**
  `shiftMap b (Gate.applyNat g)` — this tree's two shift functions take their argument in OPPOSITE
  order (`q + b` vs `off + q`), and with the bridge `shiftMap_comp` (no side condition) collapses a
  whole offset conjugation into the shift of a single base-zero map.

  ⚠⚠ **NEITHER `_state` LEMMA CARRIES A BOUND ON ITS CONSTANT, AND THAT IS DELIBERATE.**  The
  arithmetic lemmas underneath (`addConstGate_state_eq_general`, `condAddGate_state_eq_tight`) do
  carry `c < 2^bits`, and both blocks' `requires` ADMIT a constant that reaches `2^bits` exactly
  (at `modulus = 0`).  §0's two congruences remove the bound instead of assuming it: the gates read
  only the constant's low `bits` bits, so `c` may be replaced by `c % 2^bits` for free.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.AddConstIsAddition
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.CarryClean
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.ConstAdderMaps

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Examples.MeasAdder.Spec (shiftMap shiftMap_at shiftMap_below shiftMap_comp shiftMap_id
  vCas vFwd vMFirst vRevSeg Cng Frm Cng_vMFirst Cng_vRevSeg Cng_vCas Cng_vFwd
  Frm_vMFirst Frm_vRevSeg Frm_vCas Frm_vFwd)
open FormalRV.Arithmetic (shiftGate applyNat_shiftGate)
open FormalRV.BQAlgo (prepareConstRead prepareMaskedConstRead carry_idx read_idx target_idx
  adder_input_F Gate.applyNat addConstGate conditionalAddConstGate addConstGate_state_eq_general
  prepareConstRead_preserves_outside prepareMaskedConstRead_preserves_outside
  condAddGate_state_eq_tight)
open FormalRV.Audit.Gidney2025.AddConstIsAddition (addConstAll_eq_addConstGate_off_carry
  condAddAll_eq_condAddGate_off_band adder_input_F_target Ptw_prepareConstRead)
open FormalRV.Audit.Gidney2025.CarryClean (ncChain_carry_clean)

/-! ## §1 ★★★★★★★ THE TWO SHIFT FUNCTIONS MEET -/

theorem applyNat_shiftGate_eq_shiftMap (b : Nat) (g : Gate) :
    Gate.applyNat (shiftGate b g) = shiftMap b (Gate.applyNat g) := by
  funext f i
  rw [applyNat_shiftGate b g f i]
  rfl

/-! ## §0b THE CONSTANT MAY BE REDUCED MOD `2^bits`

⚠⚠ **THE `requires` OF BOTH BLOCKS ADMITS A CONSTANT EQUAL TO `2^bits`** (`modulus = 0`), where
the arithmetic lemmas' `c < 2^bits` fails.  The blocks are still TRUE there — both readings are the
identity — so the fix is to remove the bound, not to assume `0 < modulus`, which neither `requires`
states.  Both gates read only `c.testBit p` for `p < bits`. -/

theorem prepareConstRead_congr : ∀ (bits c d : Nat),
    (∀ p, p < bits → Nat.testBit c p = Nat.testBit d p) →
    prepareConstRead bits c = prepareConstRead bits d
  | 0,     _, _, _ => rfl
  | k + 1, c, d, h => by
      show Gate.seq (prepareConstRead k c) (if c.testBit k then Gate.X (read_idx k) else Gate.I)
        = Gate.seq (prepareConstRead k d) (if d.testBit k then Gate.X (read_idx k) else Gate.I)
      rw [prepareConstRead_congr k c d (fun p hp => h p (by omega)), h k (by omega)]

theorem prepareConstRead_mod (bits c : Nat) :
    prepareConstRead bits c = prepareConstRead bits (c % 2 ^ bits) :=
  prepareConstRead_congr bits c (c % 2 ^ bits)
    (fun p hp => by rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and])

theorem prepareMaskedConstRead_congr (flag : Nat) : ∀ (bits c d : Nat),
    (∀ p, p < bits → Nat.testBit c p = Nat.testBit d p) →
    prepareMaskedConstRead bits c flag = prepareMaskedConstRead bits d flag
  | 0,     _, _, _ => rfl
  | k + 1, c, d, h => by
      show Gate.seq (prepareMaskedConstRead k c flag)
          (if c.testBit k then Gate.CX flag (read_idx k) else Gate.I)
        = Gate.seq (prepareMaskedConstRead k d flag)
          (if d.testBit k then Gate.CX flag (read_idx k) else Gate.I)
      rw [prepareMaskedConstRead_congr flag k c d (fun p hp => h p (by omega)), h k (by omega)]

theorem prepareMaskedConstRead_mod (bits c flag : Nat) :
    prepareMaskedConstRead bits c flag = prepareMaskedConstRead bits (c % 2 ^ bits) flag :=
  prepareMaskedConstRead_congr flag bits c (c % 2 ^ bits)
    (fun p hp => by rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and])

/-! ## §2 THE TWO MAPS

⚠ THE FACTORS ARE NAMED, NOT INLINED, FOR THE REASON `ConstAdders` §19 records: `shiftMap_comp`'s
higher-order unifier splits a composite at the WRONG point (it takes `F := id`). -/

/-- the unconditional adder's constant-read gate, at width `m+3`. -/
noncomputable def cP1 (m D : Nat) : Gate := prepareConstRead (m + 1 + 2) D

/-- …and the measured-adder value chain it conjugates. -/
noncomputable def cV1 (m : Nat) : BasisFn → BasisFn :=
  fun h => vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) h)))

/-- the conditional adder's masked constant-read gate, at width `m+2`; its FLAG is target bit
`m+2`, a data wire of the WIDER register — that is `bit(y, n)` in the `.prog`'s `define`. -/
noncomputable def cP2 (m P : Nat) : Gate :=
  prepareMaskedConstRead (m + 2) P (3 * (m + 2) + 1)

noncomputable def cV2 (m : Nat) : BasisFn → BasisFn :=
  fun h => vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m h)))

/-- `addConstNoCarry(m+3, D, ·)`'s data map at base zero. -/
noncomputable def cB1 (m D : Nat) : BasisFn → BasisFn :=
  fun g => Gate.applyNat (cP1 m D) (cV1 m (Gate.applyNat (cP1 m D) g))

/-- `conditionalAddPNC(m+2, 3(m+2)+1, P, ·)`'s, likewise. -/
noncomputable def cB2 (m P : Nat) : BasisFn → BasisFn :=
  fun g => Gate.applyNat (cP2 m P) (cV2 m (Gate.applyNat (cP2 m P) g))

/-! ## §3 EACH MAP AT AN OFFSET IS THE SHIFT OF ITS BASE-ZERO SELF -/

theorem cB1_shift (b m D : Nat) :
    (fun g => Gate.applyNat (shiftGate b (cP1 m D))
        (shiftMap b (cV1 m) (Gate.applyNat (shiftGate b (cP1 m D)) g)))
      = shiftMap b (cB1 m D) := by
  have h1 : cB1 m D
      = (fun g => Gate.applyNat (cP1 m D)
          ((fun f => cV1 m (Gate.applyNat (cP1 m D) f)) g)) := rfl
  rw [h1,
    shiftMap_comp b (fun f => cV1 m (Gate.applyNat (cP1 m D) f)) (Gate.applyNat (cP1 m D)),
    shiftMap_comp b (Gate.applyNat (cP1 m D)) (cV1 m),
    ← applyNat_shiftGate_eq_shiftMap]

theorem cB2_shift (b m P : Nat) :
    (fun g => Gate.applyNat (shiftGate b (cP2 m P))
        (shiftMap b (cV2 m) (Gate.applyNat (shiftGate b (cP2 m P)) g)))
      = shiftMap b (cB2 m P) := by
  have h1 : cB2 m P
      = (fun g => Gate.applyNat (cP2 m P)
          ((fun f => cV2 m (Gate.applyNat (cP2 m P) f)) g)) := rfl
  rw [h1,
    shiftMap_comp b (fun f => cV2 m (Gate.applyNat (cP2 m P) f)) (Gate.applyNat (cP2 m P)),
    shiftMap_comp b (Gate.applyNat (cP2 m P)) (cV2 m),
    ← applyNat_shiftGate_eq_shiftMap]

/-! ## §4 ★★★★★★★ EACH MAP'S **FULL** OUTPUT STATE

⚠ NOT ONLY THE TARGET REGISTER.  The other statement's arithmetic lemma takes an `adder_input_F` —
reads at `|0⟩`, carries at `|0⟩` — so a target-bits-only reading would not compose.  Off the
carries `AddConstIsAddition` turns the measured chain into the adder gate; AT the carries
`CarryClean.ncChain_carry_clean` gives `false`, and `adder_input_F` is `false` there too. -/

theorem adder_input_carry (n a b i : Nat) : adder_input_F n a b (carry_idx i) = false := by
  show (match (3 * i + 2) % 3 with
        | 0 => decide ((3 * i + 2) / 3 < n) && Nat.testBit a ((3 * i + 2) / 3)
        | 1 => decide ((3 * i + 2) / 3 < n) && Nat.testBit b ((3 * i + 2) / 3)
        | _ => false) = false
  rw [show (3 * i + 2) % 3 = 2 from by omega]

theorem adder_input_apply (n a b q : Nat) :
    adder_input_F n a b q
      = (match q % 3 with
         | 0 => decide (q / 3 < n) && Nat.testBit a (q / 3)
         | 1 => decide (q / 3 < n) && Nat.testBit b (q / 3)
         | _ => false) := rfl

theorem prep1_carry (m D : Nat) (f : BasisFn) (i : Nat) :
    Gate.applyNat (cP1 m D) f (carry_idx i) = f (carry_idx i) :=
  prepareConstRead_preserves_outside (m + 1 + 2) D f (carry_idx i)
    (fun j _ => by unfold read_idx carry_idx; omega)

theorem prep2_carry (m P : Nat) (f : BasisFn) (i : Nat) :
    Gate.applyNat (cP2 m P) f (carry_idx i) = f (carry_idx i) :=
  prepareMaskedConstRead_preserves_outside (m + 2) P (3 * (m + 2) + 1) f
    (carry_idx i) (fun j _ => by unfold read_idx carry_idx; omega)

/-- ★★★★★★★ **`addConstNoCarry(m+3, D, ·)`'s DATA MAP, AS A STATE.**  ⚠ NO BOUND ON `D`. -/
theorem cB1_state (m D x : Nat) (hx : x < 2 ^ (m + 3)) :
    cB1 m D (adder_input_F (m + 3) 0 x)
      = adder_input_F (m + 3) 0 ((x + D) % 2 ^ (m + 3)) := by
  funext q
  by_cases hc : q % 3 = 2
  · obtain ⟨i, rfl⟩ : ∃ i, q = carry_idx i := ⟨q / 3, by unfold carry_idx; omega⟩
    rw [cB1, prep1_carry, cV1,
      ncChain_carry_clean (m + 1) _
        (fun j => by rw [prep1_carry]; exact adder_input_carry (m + 3) 0 x j) i,
      adder_input_carry (m + 3) 0 _ i]
  · have hq : ∀ mm, q ≠ carry_idx mm := fun mm he => hc (by rw [he]; unfold carry_idx; omega)
    rw [cB1, cV1, cP1, prepareConstRead_mod (m + 1 + 2) D,
      addConstAll_eq_addConstGate_off_carry (m + 1) (D % 2 ^ (m + 1 + 2)) _ q hq,
      addConstGate_state_eq_general (m + 1 + 2) (D % 2 ^ (m + 1 + 2)) x
        (by omega) (Nat.mod_lt _ (by positivity)) hx,
      show (x + D % 2 ^ (m + 1 + 2)) % 2 ^ (m + 1 + 2) = (x + D) % 2 ^ (m + 3) from by
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.add_mod]]

/-- ★★★★★★★ **`conditionalAddPNC(m+2, 3(m+2)+1, P, ·)`'s DATA MAP, AS A STATE.**  ⚠ NO BOUND
ON `P`. -/
theorem cB2_state (m P y : Nat) (flag : Bool) (hy : y < 2 ^ (m + 2)) :
    cB2 m P (update (adder_input_F (m + 2) 0 y) (3 * (m + 2) + 1) flag)
      = update (adder_input_F (m + 2) 0 ((y + (if flag then P else 0)) % 2 ^ (m + 2)))
          (3 * (m + 2) + 1) flag := by
  have hin : ∀ j, Gate.applyNat (cP2 m P)
      (update (adder_input_F (m + 2) 0 y) (3 * (m + 2) + 1) flag) (carry_idx j) = false := by
    intro j
    rw [prep2_carry, update_apply, if_neg (by unfold carry_idx; omega)]
    exact adder_input_carry (m + 2) 0 y j
  funext q
  by_cases hc : q % 3 = 2
  · obtain ⟨i, rfl⟩ : ∃ i, q = carry_idx i := ⟨q / 3, by unfold carry_idx; omega⟩
    rw [cB2, prep2_carry, cV2, ncChain_carry_clean m _ hin i,
      update_apply, if_neg (by unfold carry_idx; omega), adder_input_carry (m + 2) 0 _ i]
  · have hq : ∀ mm, mm < m + 2 → q ≠ carry_idx mm :=
      fun mm _ he => hc (by rw [he]; unfold carry_idx; omega)
    rw [cB2, cV2, cP2, prepareMaskedConstRead_mod (m + 2) P (3 * (m + 2) + 1),
      condAddAll_eq_condAddGate_off_band m (P % 2 ^ (m + 2)) (3 * (m + 2) + 1)
        (fun mm _ => by unfold carry_idx; omega) _ q hq,
      condAddGate_state_eq_tight (m + 2) (P % 2 ^ (m + 2)) (3 * (m + 2) + 1) y flag
        (by omega) (Nat.mod_lt _ (by positivity)) hy (by omega),
      show (y + (if flag then P % 2 ^ (m + 2) else 0)) % 2 ^ (m + 2)
          = (y + (if flag then P else 0)) % 2 ^ (m + 2) from by
        cases flag with
        | false => rfl
        | true =>
            simp only [if_pos]
            conv_lhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.add_mod]]

/-! ## §5 LOCALITY — the two maps have DIFFERENT widths, so each is read on its own band

⚠ `cB2`'s band must reach the FLAG (`3*m+8`, not `3*(m+2)`), because the masked prep READS wire
`3*(m+2)+1`.  That is the whole difference from `cB1`, and the reason `Ptw` is the wrong notion
for it (`AddConstIsAddition` §6). -/

theorem Cng_comp (B : Nat) (F G : BasisFn → BasisFn) (hF : Cng B F) (hG : Cng B G) :
    Cng B (fun f => G (F f)) :=
  fun f g h k hk => hG _ _ (fun j hj => hF f g h j hj) k hk

theorem Frm_comp (B : Nat) (F G : BasisFn → BasisFn) (hF : Frm B F) (hG : Frm B G) :
    Frm B (fun f => G (F f)) := by
  intro f k hk
  show G (F f) k = f k
  rw [hG _ k hk, hF f k hk]

theorem Cng_cV1 (m : Nat) : Cng (3 * (m + 3)) (cV1 m) := by
  intro f g hfg
  exact Cng_vMFirst (by omega) _ _
    (Cng_vRevSeg (m + 1) (by omega) (m + 1) _ _
      (Cng_vCas (m + 1 + 2) (fun p _ => by omega) _ _ (Cng_vFwd (m + 1) (by omega) f g hfg)))

theorem Frm_cV1 (m : Nat) : Frm (3 * (m + 3)) (cV1 m) := by
  intro f k hk
  show vMFirst (vRevSeg (m + 1) (m + 1) (vCas (m + 1 + 2) (vFwd (m + 1) f))) k = f k
  rw [Frm_vMFirst (B := 3 * (m + 3)) (by omega) _ k hk,
    Frm_vRevSeg (B := 3 * (m + 3)) (m + 1) (by omega) (m + 1) _ k hk,
    Frm_vCas (B := 3 * (m + 3)) (m + 1 + 2) (fun p _ => by omega) _ k hk,
    Frm_vFwd (B := 3 * (m + 3)) (m + 1) (by omega) f k hk]

theorem Cng_prep1 (m D : Nat) : Cng (3 * (m + 3)) (Gate.applyNat (cP1 m D)) :=
  fun f g h k hk => Ptw_prepareConstRead (m + 1 + 2) D f g k (h k hk)

theorem Frm_prep1 (m D : Nat) : Frm (3 * (m + 3)) (Gate.applyNat (cP1 m D)) :=
  fun f k hk =>
    prepareConstRead_preserves_outside (m + 1 + 2) D f k (fun j hj => by unfold read_idx; omega)

/-- ⚠ THE FACTORS ARE PINNED EXPLICITLY.  With `_`s the unifier takes the inner factor to be
`fun f => f` and proves a different (true, useless) statement. -/
theorem Cng_cB1 (m D : Nat) : Cng (3 * (m + 3)) (cB1 m D) := by
  have h : cB1 m D
      = (fun f => Gate.applyNat (cP1 m D)
          ((fun g => cV1 m (Gate.applyNat (cP1 m D) g)) f)) := rfl
  rw [h]
  exact Cng_comp (3 * (m + 3)) (fun g => cV1 m (Gate.applyNat (cP1 m D) g))
    (Gate.applyNat (cP1 m D))
    (Cng_comp (3 * (m + 3)) (Gate.applyNat (cP1 m D)) (cV1 m) (Cng_prep1 m D) (Cng_cV1 m))
    (Cng_prep1 m D)

theorem Frm_cB1 (m D : Nat) : Frm (3 * (m + 3)) (cB1 m D) := by
  have h : cB1 m D
      = (fun f => Gate.applyNat (cP1 m D)
          ((fun g => cV1 m (Gate.applyNat (cP1 m D) g)) f)) := rfl
  rw [h]
  exact Frm_comp (3 * (m + 3)) (fun g => cV1 m (Gate.applyNat (cP1 m D) g))
    (Gate.applyNat (cP1 m D))
    (Frm_comp (3 * (m + 3)) (Gate.applyNat (cP1 m D)) (cV1 m) (Frm_prep1 m D) (Frm_cV1 m))
    (Frm_prep1 m D)

theorem Cng_cV2 (m : Nat) : Cng (3 * m + 8) (cV2 m) := by
  intro f g hfg
  exact Cng_vMFirst (by omega) _ _
    (Cng_vRevSeg m (by omega) m _ _
      (Cng_vCas (m + 2) (fun p _ => by omega) _ _ (Cng_vFwd m (by omega) f g hfg)))

theorem Frm_cV2 (m : Nat) : Frm (3 * m + 8) (cV2 m) := by
  intro f k hk
  show vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m f))) k = f k
  rw [Frm_vMFirst (B := 3 * m + 8) (by omega) _ k hk,
    Frm_vRevSeg (B := 3 * m + 8) m (by omega) m _ k hk,
    Frm_vCas (B := 3 * m + 8) (m + 2) (fun p _ => by omega) _ k hk,
    Frm_vFwd (B := 3 * m + 8) m (by omega) f k hk]

/-- ⚠ THE FLAG IS INSIDE THE BAND, so this is `applyNat_congr_lt` on a WELL-TYPED gate rather
than a pointwise argument — the masked prep is genuinely not `Ptw`. -/
theorem Cng_prep2 (m P : Nat) : Cng (3 * m + 8) (Gate.applyNat (cP2 m P)) := by
  have hwt : FormalRV.BQAlgo.Gate.WellTyped (3 * m + 8)
      (prepareMaskedConstRead (m + 2) P (3 * (m + 2) + 1)) :=
    FormalRV.BQAlgo.prepareMaskedConstRead_wt_at (3 * m + 8) (m + 2) _ (3 * (m + 2) + 1)
      (by omega) (by omega) (by omega)
      (fun j _ => by unfold FormalRV.BQAlgo.read_idx; omega)
  intro f g h k hk
  exact FormalRV.Arithmetic.applyNat_congr_lt (3 * m + 8) _ hwt f g h k hk

theorem Frm_prep2 (m P : Nat) : Frm (3 * m + 8) (Gate.applyNat (cP2 m P)) :=
  fun f k hk =>
    prepareMaskedConstRead_preserves_outside (m + 2) P (3 * (m + 2) + 1) f k
      (fun j hj => by unfold read_idx; omega)

theorem Cng_cB2 (m P : Nat) : Cng (3 * m + 8) (cB2 m P) := by
  have h : cB2 m P
      = (fun f => Gate.applyNat (cP2 m P)
          ((fun g => cV2 m (Gate.applyNat (cP2 m P) g)) f)) := rfl
  rw [h]
  exact Cng_comp (3 * m + 8) (fun g => cV2 m (Gate.applyNat (cP2 m P) g))
    (Gate.applyNat (cP2 m P))
    (Cng_comp (3 * m + 8) (Gate.applyNat (cP2 m P)) (cV2 m) (Cng_prep2 m P) (Cng_cV2 m))
    (Cng_prep2 m P)

theorem Frm_cB2 (m P : Nat) : Frm (3 * m + 8) (cB2 m P) := by
  have h : cB2 m P
      = (fun f => Gate.applyNat (cP2 m P)
          ((fun g => cV2 m (Gate.applyNat (cP2 m P) g)) f)) := rfl
  rw [h]
  exact Frm_comp (3 * m + 8) (fun g => cV2 m (Gate.applyNat (cP2 m P) g))
    (Gate.applyNat (cP2 m P))
    (Frm_comp (3 * m + 8) (Gate.applyNat (cP2 m P)) (cV2 m) (Frm_prep2 m P) (Frm_cV2 m))
    (Frm_prep2 m P)

/-! ## §6 THE BIT SPLIT — the one piece of `Nat` arithmetic the join needs

Both `l2sub`/`l2fix` and `u2borrow`/`u2add` have the shape `(high part) + (low part mod 2^k)`, so
reading a bit of any of them is a case split at `k`. -/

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

theorem testBit_sub_low (Y k i : Nat) (hi : k ≤ i) :
    Nat.testBit (Y - Y % 2 ^ k) i = Nat.testBit Y i := by
  have hle : Y % 2 ^ k ≤ Y := Nat.mod_le _ _
  have hsplit := testBit_split k (Y - Y % 2 ^ k) (Y % 2 ^ k) i (sub_mod_zero Y k)
    (Nat.mod_lt _ (by positivity))
  rw [show Y - Y % 2 ^ k + Y % 2 ^ k = Y from by omega, if_neg (by omega)] at hsplit
  exact hsplit.symm

/-! ## §7 ★★★★★★ EACH MAP ON THE **WHOLE** `m+4`-CELL REGISTER

The `.prog`'s `define`s are written `(x − x%2^k) + (…)%2^k` precisely BECAUSE each unit is narrower
than the register: the high cells are inherited, not computed.  That shape falls out here. -/

/-- what `cB1 m D` does to the whole register: `l2sub`'s and `u2add`'s shape. -/
def wideAdd (m D x : Nat) : Nat :=
  (x - x % 2 ^ (m + 3)) + (x % 2 ^ (m + 3) + D) % 2 ^ (m + 3)

/-- …and `cB2 m P`'s: `l2fix`'s and `u2borrow`'s. -/
def wideCond (m P Y : Nat) : Nat :=
  (Y - Y % 2 ^ (m + 2))
    + (Y % 2 ^ (m + 2) + (if Nat.testBit Y (m + 2) then P else 0)) % 2 ^ (m + 2)

theorem wideAdd_lowbit (m D x i : Nat) (hi : i < m + 3) :
    Nat.testBit (wideAdd m D x) i
      = Nat.testBit ((x % 2 ^ (m + 3) + D) % 2 ^ (m + 3)) i := by
  rw [wideAdd, testBit_split (m + 3) _ _ i (sub_mod_zero x (m + 3))
    (Nat.mod_lt _ (by positivity)), if_pos hi]

theorem wideAdd_highbit (m D x i : Nat) (hi : m + 3 ≤ i) :
    Nat.testBit (wideAdd m D x) i = Nat.testBit x i := by
  rw [wideAdd, testBit_split (m + 3) _ _ i (sub_mod_zero x (m + 3))
    (Nat.mod_lt _ (by positivity)), if_neg (by omega)]
  exact testBit_sub_low x (m + 3) i hi

theorem wideCond_lowbit (m P Y i : Nat) (hi : i < m + 2) :
    Nat.testBit (wideCond m P Y) i
      = Nat.testBit ((Y % 2 ^ (m + 2)
          + (if Nat.testBit Y (m + 2) then P else 0)) % 2 ^ (m + 2)) i := by
  rw [wideCond, testBit_split (m + 2) _ _ i (sub_mod_zero Y (m + 2))
    (Nat.mod_lt _ (by positivity)), if_pos hi]

theorem wideCond_highbit (m P Y i : Nat) (hi : m + 2 ≤ i) :
    Nat.testBit (wideCond m P Y) i = Nat.testBit Y i := by
  rw [wideCond, testBit_split (m + 2) _ _ i (sub_mod_zero Y (m + 2))
    (Nat.mod_lt _ (by positivity)), if_neg (by omega)]
  exact testBit_sub_low Y (m + 2) i hi

/-- ★★★★★★ **THE UNCONDITIONAL ADDER, ON A REGISTER OF ANY WIDTH `W ≥ m+3`.**

⚠⚠ **THE WIDTH IS A PARAMETER BECAUSE A CALLER RUNS THIS UNIT INSIDE A WIDER REGISTER.**  Fixing
`W = m+4` (the unit's own register) is what makes `gLoop2Step`'s block-level row UNCITABLE by
`gLoop2`: at trip `u` the loop feeds values up to `32×` the step's binder `x < 2^(n+2)`
(measured: worst overshoot `509` against `16` at `D=9, cl=2, md=3`).  ★ The identity itself is
indifferent — 172,608 states checked, 129,456 of them OUTSIDE the binder, zero mismatches — so the
composition is a LOCALITY fact, not new arithmetic. -/
theorem cB1_wideAt (m D x W : Nat) (hW : m + 3 ≤ W) :
    cB1 m D (adder_input_F W 0 x) = adder_input_F W 0 (wideAdd m D x) := by
  have hagree : ∀ k, k < 3 * (m + 3) →
      adder_input_F W 0 x k = adder_input_F (m + 3) 0 (x % 2 ^ (m + 3)) k := by
    intro k hk
    rw [adder_input_apply, adder_input_apply]
    have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]; simp
    · rw [h3]
      simp [Nat.testBit_mod_two_pow, show k / 3 < W from by omega,
        show k / 3 < m + 3 from by omega]
    · rw [h3]
  funext q
  by_cases hq : q < 3 * (m + 3)
  · rw [Cng_cB1 m D _ _ hagree q hq,
      cB1_state m D (x % 2 ^ (m + 3)) (Nat.mod_lt _ (by positivity)),
      adder_input_apply, adder_input_apply]
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]; simp
    · rw [h3, wideAdd_lowbit m D x (q / 3) (by omega)]
      simp [show q / 3 < m + 3 from by omega, show q / 3 < W from by omega]
    · rw [h3]
  · rw [Frm_cB1 m D _ q (by omega), adder_input_apply, adder_input_apply]
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]
    · rw [h3, wideAdd_highbit m D x (q / 3) (by omega)]
    · rw [h3]

/-- ★★★★★★ **THE CONDITIONAL ADDER, ON A REGISTER OF ANY WIDTH `W ≥ m+3`.**  ⚠ Its flag
`3*(m+2)+1` IS target bit `m+2`, so the register must reach that cell — hence `m+3 ≤ W`, the same
bound as `cB1`. -/
theorem cB2_wideAt (m P Y W : Nat) (hW : m + 3 ≤ W) :
    cB2 m P (adder_input_F W 0 Y) = adder_input_F W 0 (wideCond m P Y) := by
  have hagree : ∀ k, k < 3 * m + 8 →
      adder_input_F W 0 Y k
        = update (adder_input_F (m + 2) 0 (Y % 2 ^ (m + 2))) (3 * (m + 2) + 1)
            (Nat.testBit Y (m + 2)) k := by
    intro k hk
    rw [update_apply]
    by_cases hf : k = 3 * (m + 2) + 1
    · rw [if_pos hf, hf, adder_input_apply,
        show (3 * (m + 2) + 1) % 3 = 1 from by omega,
        show (3 * (m + 2) + 1) / 3 = m + 2 from by omega]
      simp [show m + 2 < W from by omega]
    · rw [if_neg hf, adder_input_apply, adder_input_apply]
      have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · rw [h3]; simp
      · rw [h3]
        simp [Nat.testBit_mod_two_pow, show k / 3 < W from by omega,
          show k / 3 < m + 2 from by omega]
      · rw [h3]
  funext q
  by_cases hq : q < 3 * m + 8
  · rw [Cng_cB2 m P _ _ hagree q hq,
      cB2_state m P (Y % 2 ^ (m + 2)) (Nat.testBit Y (m + 2)) (Nat.mod_lt _ (by positivity)),
      update_apply]
    by_cases hf : q = 3 * (m + 2) + 1
    · rw [if_pos hf, hf, adder_input_apply,
        show (3 * (m + 2) + 1) % 3 = 1 from by omega,
        show (3 * (m + 2) + 1) / 3 = m + 2 from by omega,
        wideCond_highbit m P Y (m + 2) (le_refl _)]
      simp [show m + 2 < W from by omega]
    · rw [if_neg hf, adder_input_apply, adder_input_apply]
      have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · rw [h3]; simp
      · rw [h3, wideCond_lowbit m P Y (q / 3) (by omega)]
        simp [Nat.testBit_mod_two_pow, show q / 3 < W from by omega,
          show q / 3 < m + 2 from by omega]
      · rw [h3]
  · rw [Frm_cB2 m P _ q (by omega), adder_input_apply, adder_input_apply]
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]
    · rw [h3, wideCond_highbit m P Y (q / 3) (by omega)]
    · rw [h3]

/-- the unit's OWN register — the instance both step rows use. -/
theorem cB1_wide (m D x : Nat) :
    cB1 m D (adder_input_F (m + 4) 0 x) = adder_input_F (m + 4) 0 (wideAdd m D x) :=
  cB1_wideAt m D x (m + 4) (by omega)

theorem cB2_wide (m P Y : Nat) :
    cB2 m P (adder_input_F (m + 4) 0 Y) = adder_input_F (m + 4) 0 (wideCond m P Y) :=
  cB2_wideAt m P Y (m + 4) (by omega)

/-! ## §8 THE INPUT ENCODING AT AN OFFSET — shared by both rows -/

theorem input_shiftAt (dlogBase W xv : Nat) :
    (fun i => FormalRV.QParamSpec.QParamSpec.writeBits
        (FormalRV.QParamSpec.BasisRail.strideWires (dlogBase + 1) 3 W) xv
        (fun _ => false) (i + dlogBase))
      = adder_input_F W 0 xv := by
  funext i
  by_cases hi : ∃ j, j < W ∧ i = 1 + 3 * j
  · obtain ⟨j, hj, rfl⟩ := hi
    rw [show 1 + 3 * j + dlogBase = dlogBase + 1 + 3 * j from by omega,
      FormalRV.QParamSpec.BasisRail.writeBits_stride_at (dlogBase + 1) 3 xv (by omega)
        W _ j hj,
      adder_input_apply, show (1 + 3 * j) % 3 = 1 from by omega,
      show (1 + 3 * j) / 3 = j from by omega]
    simp [hj]
  · have hoff : ∀ k, k < W → i + dlogBase ≠ dlogBase + 1 + 3 * k := by
      intro k hk he; exact hi ⟨k, hk, by omega⟩
    rw [FormalRV.QParamSpec.BasisRail.writeBits_stride_off (dlogBase + 1) 3 xv W _ _ hoff,
      adder_input_apply]
    have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]; simp
    · rw [h3]
      have : ¬ (i / 3 < W) := fun hlt => hi ⟨i / 3, hlt, by omega⟩
      simp [this]
    · rw [h3]

/-- the unit's OWN cell count — the instance both step rows use. -/
theorem input_shift (dlogBase m xv : Nat) :
    (fun i => FormalRV.QParamSpec.QParamSpec.writeBits
        (FormalRV.QParamSpec.BasisRail.strideWires (dlogBase + 1) 3 (m + 4)) xv
        (fun _ => false) (i + dlogBase))
      = adder_input_F (m + 4) 0 xv :=
  input_shiftAt dlogBase (m + 4) xv

/-! ## §V ANTI-VACUITY — ★★ THE COUNTEREXAMPLE THAT JUSTIFIES THE `requires` REPAIR

⚠⚠ `gLoop2Step` and `gUnloop2Step` shipped with `requires` clauses that DO NOT separate the record
band from the data band: both say only `cb + 2*n - 1 ≤ dim`, so `cb = dlogBase + 1` — target bit 0
of the very register the `ensures` describes — was admitted.

★ THE MECHANISM, AT THE SMALLEST SCALE THAT SHOWS IT.  A released record slot ends in a 50/50
MIXTURE (`bandMix … 1`), and **no computational-basis projector fixes a 50/50 mixture** — whichever
bit the `ensures` demands of that wire, the support fact `P · ρ = ρ` fails.  So under overlap the
`ensures` is not merely unprovable, it is FALSE.

⇒ the artifact now carries `dlogBase + 3*(n+2) ≤ cb` in both blocks, which is exactly the `hqcb`
the two rows already needed. -/

section AntiVacuity

open FormalRV.Examples.MeasAdder.Spec (bandMix)
open FormalRV.QParamSpec.BasisRail (pureOf)
open Matrix

/-- the released slot's own channel, spelled out: `bandMix … 1` is a HALF-AND-HALF mixture of the
core and the core with that slot flipped (`FormalRV.Examples.MeasAdder.Spec.bandMix_one_is_the_release` pins that this IS
the shipped release cell, so this is the artifact's mechanism, not an analogy). -/
theorem bandMix_one (g : BasisFn) :
    bandMix 1 0 1 g = ((1 : ℂ) / 2) • (pureOf 1 g + pureOf 1 (update g 0 true)) := rfl

/-- ★★★★★ **A RELEASED SLOT IS MIXED, AND NO BASIS PROJECTOR FIXES IT.**  Whatever bit the
`ensures` demands of a wire that doubles as a record slot, the support fact `P · ρ = ρ` FAILS — so
under overlap the `ensures` is not merely unprovable, it is FALSE.  ⚠ THIS is the counterexample
that justifies adding `dlogBase + 3*(n+2) ≤ cb` to both blocks' `requires`. -/
theorem overlap_refutes_the_ensures :
    BaseUCom.proj 0 1 false * bandMix 1 0 1 (fun _ => false)
      ≠ bandMix 1 0 1 (fun _ => false) := by
  have hf0 : BaseUCom.proj 0 1 false * pureOf 1 (fun _ => false) = pureOf 1 (fun _ => false) :=
    FormalRV.QParamSpec.BasisRail.pad_u_pureOf 1 0 false _ (by norm_num) rfl
  have hpos : BaseUCom.proj 0 1 true * pureOf 1 (update (fun _ => false) 0 true)
      = pureOf 1 (update (fun _ => false) 0 true) :=
    FormalRV.QParamSpec.BasisRail.pad_u_pureOf 1 0 true _ (by norm_num) rfl
  have hf1 : BaseUCom.proj 0 1 false * pureOf 1 (update (fun _ => false) 0 true) = 0 := by
    conv_lhs => rw [← hpos]
    rw [← Matrix.mul_assoc]
    show pad_u 1 0 (BaseUCom.bool_to_matrix false) * pad_u 1 0 (BaseUCom.bool_to_matrix true)
        * pureOf 1 (update (fun _ => false) 0 true) = 0
    rw [pad_u_mul_pad_u]
    show pad_u 1 0 (proj0 * proj1) * _ = 0
    rw [proj0_mul_proj1, pad_u_zero, Matrix.zero_mul]
  intro hEq
  rw [bandMix_one, Matrix.mul_smul, Matrix.mul_add, hf0, hf1, add_zero] at hEq
  -- `(1/2) • |0><0| = (1/2) • (|0><0| + |1><1|)` — read at entry `(1,1)`: `0 = 1/2`
  have h11 := congrArg (fun M => M ⟨1, by norm_num⟩ ⟨1, by norm_num⟩) hEq
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, pureOf, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.univ_unique, Finset.sum_singleton] at h11
  norm_num [f_to_vec, FormalRV.Framework.basis_vector, funbool_to_nat, update] at h11

end AntiVacuity

end FormalRV.Audit.Gidney2025.ConstAdderMaps
