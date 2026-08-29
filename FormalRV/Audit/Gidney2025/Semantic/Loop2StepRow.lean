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
import FormalRV.Audit.Gidney2025.Semantic.Loop2Value
import FormalRV.QParamSpec.Corpus.StridedBand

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
open FormalRV.Audit.Gidney2025.ConstAdders (l2D l2P l2sMap1 l2sMap2 l2sCom1 l2sCom2)
open FormalRV.Audit.Gidney2025.AddConstIsAddition (addConstAll_eq_addConstGate_off_carry
  condAddAll_eq_condAddGate_off_band adder_input_F_target)
open FormalRV.Audit.Gidney2025.CarryClean (ncChain_carry_clean)
open FormalRV.Audit.Gidney2025.AddConstIsAddition (Ptw_prepareConstRead)
open FormalRV.QParamSpec.MeasAdder (Cng Frm Cng_vMFirst Cng_vRevSeg Cng_vCas Cng_vFwd
  Frm_vMFirst Frm_vRevSeg Frm_vCas Frm_vFwd)
open FormalRV.BQAlgo (addConstGate conditionalAddConstGate addConstGate_state_eq_general
  prepareConstRead_preserves_outside prepareMaskedConstRead_preserves_outside
  condAddGate_state_eq_tight)
open FormalRV.QParamSpec.QParamSpec (writeBits SExpr Band Ctx Writer Defn)
open FormalRV.QParamSpec.QParamSpec.Meaning (basisOf specTriple)
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.CorpusRail (pureOf valN_var valN_add valN_mul valN_lit valN_toN
  writer_proj_support)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.CorpusRail (strideWires writeBits_stride_at writeBits_stride_off)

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

/-- ⚠⚠ **THE `requires` ADMITS `modulus = 0`, AND THERE `l2D = 2^(n+1)` — NOT `< 2^(n+1)`.**
`addConstGate_state_eq_general` carries `c < 2^bits`, so a naive route would need `0 < modulus`,
which `70_Gidney2025.prog` does NOT state.  The block is still TRUE there (both readings are the
identity); what is needed is that the gate only ever looks at `c`'s low `bits` bits. -/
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

/-- ★★★★★★★ **`addConstNoCarry(n+1, D, ·)`'s DATA MAP, AS A STATE.** -/
theorem l2sB1_state (m cl modulus x : Nat) (hx : x < 2 ^ (m + 3)) :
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
    rw [l2sB1, l2V1, l2P1, prepareConstRead_mod (m + 1 + 2) (l2D (m + 2) cl modulus),
      addConstAll_eq_addConstGate_off_carry (m + 1)
        (l2D (m + 2) cl modulus % 2 ^ (m + 1 + 2)) _ q hq,
      addConstGate_state_eq_general (m + 1 + 2) (l2D (m + 2) cl modulus % 2 ^ (m + 1 + 2)) x
        (by omega) (Nat.mod_lt _ (by positivity)) hx,
      show (x + l2D (m + 2) cl modulus % 2 ^ (m + 1 + 2)) % 2 ^ (m + 1 + 2)
          = (x + l2D (m + 2) cl modulus) % 2 ^ (m + 3) from by
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.add_mod]]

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
theorem l2sB1_wide (m cl modulus x : Nat) :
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
      l2sB1_state m cl modulus (x % 2 ^ (m + 3)) (Nat.mod_lt _ (by positivity)),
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

/-! ## §8 STATEMENT TWO, ON THE **WHOLE** REGISTER

⚠ ITS BAND MUST REACH THE FLAG.  `conditionalAddPNC(n, 3n+1, …)` READS wire `3*(m+2)+1`, so the
locality bound is `3*m+8`, not `3*(m+2)`.  That is the whole difference from §7 and it is the
reason `Ptw` is the wrong notion for the masked prep (`AddConstIsAddition` §6). -/

theorem Cng_l2V2 (m : Nat) : Cng (3 * m + 8) (l2V2 m) := by
  intro f g hfg
  exact Cng_vMFirst (by omega) _ _
    (Cng_vRevSeg m (by omega) m _ _
      (Cng_vCas (m + 2) (fun p _ => by omega) _ _ (Cng_vFwd m (by omega) f g hfg)))

theorem Frm_l2V2 (m : Nat) : Frm (3 * m + 8) (l2V2 m) := by
  intro f k hk
  show vMFirst (vRevSeg m m (vCas (m + 2) (vFwd m f))) k = f k
  rw [Frm_vMFirst (B := 3 * m + 8) (by omega) _ k hk,
    Frm_vRevSeg (B := 3 * m + 8) m (by omega) m _ k hk,
    Frm_vCas (B := 3 * m + 8) (m + 2) (fun p _ => by omega) _ k hk,
    Frm_vFwd (B := 3 * m + 8) m (by omega) f k hk]

/-- ⚠ THE FLAG IS INSIDE THE BAND, so this is `applyNat_congr_lt` on a WELL-TYPED gate rather
than a pointwise argument — the masked prep is genuinely not `Ptw`. -/
theorem Cng_prep2 (m cl modulus : Nat) :
    Cng (3 * m + 8) (Gate.applyNat (l2P2 m cl modulus)) := by
  have hwt : FormalRV.BQAlgo.Gate.WellTyped (3 * m + 8)
      (prepareMaskedConstRead (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)) :=
    FormalRV.BQAlgo.prepareMaskedConstRead_wt_at (3 * m + 8) (m + 2) _ (3 * (m + 2) + 1)
      (by omega) (by omega) (by omega)
      (fun j _ => by unfold FormalRV.BQAlgo.read_idx; omega)
  intro f g h k hk
  exact FormalRV.Arithmetic.applyNat_congr_lt (3 * m + 8) _ hwt f g h k hk

theorem Frm_prep2 (m cl modulus : Nat) :
    Frm (3 * m + 8) (Gate.applyNat (l2P2 m cl modulus)) :=
  fun f k hk =>
    prepareMaskedConstRead_preserves_outside (m + 2) (l2P (m + 2) cl modulus) (3 * (m + 2) + 1)
      f k (fun j hj => by unfold read_idx; omega)

theorem Cng_l2sB2 (m cl modulus : Nat) : Cng (3 * m + 8) (l2sB2 m cl modulus) := by
  have h : l2sB2 m cl modulus
      = (fun f => Gate.applyNat (l2P2 m cl modulus)
          ((fun g => l2V2 m (Gate.applyNat (l2P2 m cl modulus) g)) f)) := rfl
  rw [h]
  exact Cng_comp (3 * m + 8) (fun g => l2V2 m (Gate.applyNat (l2P2 m cl modulus) g))
    (Gate.applyNat (l2P2 m cl modulus))
    (Cng_comp (3 * m + 8) (Gate.applyNat (l2P2 m cl modulus)) (l2V2 m)
      (Cng_prep2 m cl modulus) (Cng_l2V2 m))
    (Cng_prep2 m cl modulus)

theorem Frm_l2sB2 (m cl modulus : Nat) : Frm (3 * m + 8) (l2sB2 m cl modulus) := by
  have h : l2sB2 m cl modulus
      = (fun f => Gate.applyNat (l2P2 m cl modulus)
          ((fun g => l2V2 m (Gate.applyNat (l2P2 m cl modulus) g)) f)) := rfl
  rw [h]
  exact Frm_comp (3 * m + 8) (fun g => l2V2 m (Gate.applyNat (l2P2 m cl modulus) g))
    (Gate.applyNat (l2P2 m cl modulus))
    (Frm_comp (3 * m + 8) (Gate.applyNat (l2P2 m cl modulus)) (l2V2 m)
      (Frm_prep2 m cl modulus) (Frm_l2V2 m))
    (Frm_prep2 m cl modulus)

/-- the value after BOTH statements, as a `Nat` — `l2fix`'s own shape. -/
def l2Z (m cl modulus Y : Nat) : Nat :=
  (Y - Y % 2 ^ (m + 2))
    + (Y % 2 ^ (m + 2)
        + (if Nat.testBit Y (m + 2) then l2P (m + 2) cl modulus else 0)) % 2 ^ (m + 2)

theorem l2Z_lowbit (m cl modulus Y i : Nat) (hi : i < m + 2) :
    Nat.testBit (l2Z m cl modulus Y) i
      = Nat.testBit ((Y % 2 ^ (m + 2)
          + (if Nat.testBit Y (m + 2) then l2P (m + 2) cl modulus else 0)) % 2 ^ (m + 2)) i := by
  rw [l2Z, testBit_split (m + 2) _ _ i (sub_mod_zero Y (m + 2))
    (Nat.mod_lt _ (by positivity)), if_pos hi]

theorem l2Z_highbit (m cl modulus Y i : Nat) (hi : m + 2 ≤ i) :
    Nat.testBit (l2Z m cl modulus Y) i = Nat.testBit Y i := by
  rw [l2Z, testBit_split (m + 2) _ _ i (sub_mod_zero Y (m + 2))
    (Nat.mod_lt _ (by positivity)), if_neg (by omega)]
  exact testBit_sub_low Y (m + 2) i hi

/-- ★★★★★★ **STATEMENT TWO, ON THE WIDE REGISTER.** -/
theorem l2sB2_wide (m cl modulus Y : Nat) (hP : l2P (m + 2) cl modulus < 2 ^ (m + 2)) :
    l2sB2 m cl modulus (adder_input_F (m + 4) 0 Y)
      = adder_input_F (m + 4) 0 (l2Z m cl modulus Y) := by
  have hagree : ∀ k, k < 3 * m + 8 →
      adder_input_F (m + 4) 0 Y k
        = update (adder_input_F (m + 2) 0 (Y % 2 ^ (m + 2))) (3 * (m + 2) + 1)
            (Nat.testBit Y (m + 2)) k := by
    intro k hk
    rw [update_apply]
    by_cases hf : k = 3 * (m + 2) + 1
    · rw [if_pos hf, hf, adder_input_apply,
        show (3 * (m + 2) + 1) % 3 = 1 from by omega,
        show (3 * (m + 2) + 1) / 3 = m + 2 from by omega]
      simp
    · rw [if_neg hf, adder_input_apply, adder_input_apply]
      have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · rw [h3]; simp
      · rw [h3]
        simp [Nat.testBit_mod_two_pow, show k / 3 < m + 4 from by omega,
          show k / 3 < m + 2 from by omega]
      · rw [h3]
  funext q
  by_cases hq : q < 3 * m + 8
  · rw [Cng_l2sB2 m cl modulus _ _ hagree q hq,
      l2sB2_state m cl modulus (Y % 2 ^ (m + 2)) (Nat.testBit Y (m + 2)) hP
        (Nat.mod_lt _ (by positivity)),
      update_apply]
    by_cases hf : q = 3 * (m + 2) + 1
    · rw [if_pos hf, hf, adder_input_apply,
        show (3 * (m + 2) + 1) % 3 = 1 from by omega,
        show (3 * (m + 2) + 1) / 3 = m + 2 from by omega,
        l2Z_highbit m cl modulus Y (m + 2) (le_refl _)]
      simp
    · rw [if_neg hf, adder_input_apply, adder_input_apply]
      have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · rw [h3]; simp
      · rw [h3, l2Z_lowbit m cl modulus Y (q / 3) (by omega)]
        simp [Nat.testBit_mod_two_pow, show q / 3 < m + 4 from by omega,
          show q / 3 < m + 2 from by omega]
      · rw [h3]
  · rw [Frm_l2sB2 m cl modulus _ q (by omega), adder_input_apply, adder_input_apply]
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]
    · rw [h3, l2Z_highbit m cl modulus Y (q / 3) (by omega)]
    · rw [h3]

/-! ## §9 ★★★★★★★ THE TWO STATEMENTS, COMPOSED, ARE `loop2Step`

⚠ `Loop2Arith` did the arithmetic and was NUMERICALLY VALIDATED FIRST (173,712 states, 498
settings, 0 mismatches, four mutation controls rejecting).  What §9 adds is that the two `Nat`
functions it names are the ones this circuit actually computes. -/

theorem l2P_is_thr (n cl modulus : Nat) :
    l2P n cl modulus = FormalRV.Audit.Gidney2025.Loop2Arith.l2thrNat cl modulus n := rfl

theorem l2Y_is_l2sub (m cl modulus x : Nat)
    (hthr : FormalRV.Audit.Gidney2025.Loop2Arith.l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    l2Y m cl modulus x
      = FormalRV.Audit.Gidney2025.Loop2Arith.l2subNat cl modulus x (m + 2) :=
  FormalRV.Audit.Gidney2025.Loop2Arith.l2sub_is_addConst cl modulus x (m + 2) hthr

theorem l2Z_is_l2fix (m cl modulus Y : Nat) :
    l2Z m cl modulus Y
      = FormalRV.Audit.Gidney2025.Loop2Arith.l2fixNat cl modulus Y (m + 2) :=
  FormalRV.Audit.Gidney2025.Loop2Arith.l2fix_is_condAdd cl modulus Y (m + 2)

/-- ★★★★★★★ **THE WHOLE GADGET'S DATA MAP, AT BASE ZERO, IS `loop2Step`.** -/
theorem l2sBoth_state (m cl modulus x : Nat)
    (hthr : FormalRV.Audit.Gidney2025.Loop2Arith.l2thrNat cl modulus (m + 2) < 2 ^ (m + 2)) :
    l2sB2 m cl modulus (l2sB1 m cl modulus (adder_input_F (m + 4) 0 x))
      = adder_input_F (m + 4) 0
          (FormalRV.Audit.Gidney2025.Loop2Arith.loop2StepNat cl modulus x (m + 2)) := by
  have hP : l2P (m + 2) cl modulus < 2 ^ (m + 2) := hthr
  rw [l2sB1_wide m cl modulus x, l2sB2_wide m cl modulus _ hP, l2Z_is_l2fix,
    l2Y_is_l2sub m cl modulus x hthr]
  rfl

/-! ## §10 THE DATA MAP AT THE OFFSET — §9 transported by `shiftMap`

★ This is where §1 pays: the whole gadget's map is `shiftMap dlogBase` of the base-zero map, so
reading it at `dlogBase + 1 + 3j` is `shiftMap_at` and then §9. -/

theorem l2Input_shift (dlogBase m xv : Nat) :
    (fun i => writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false)
        (i + dlogBase))
      = adder_input_F (m + 4) 0 xv := by
  funext i
  by_cases hi : ∃ j, j < m + 4 ∧ i = 1 + 3 * j
  · obtain ⟨j, hj, rfl⟩ := hi
    rw [show 1 + 3 * j + dlogBase = dlogBase + 1 + 3 * j from by omega,
      writeBits_stride_at (dlogBase + 1) 3 xv (by omega) (m + 4) _ j hj,
      adder_input_apply, show (1 + 3 * j) % 3 = 1 from by omega,
      show (1 + 3 * j) / 3 = j from by omega]
    simp [hj]
  · have hoff : ∀ k, k < m + 4 → i + dlogBase ≠ dlogBase + 1 + 3 * k := by
      intro k hk he; exact hi ⟨k, hk, by omega⟩
    rw [writeBits_stride_off (dlogBase + 1) 3 xv (m + 4) _ _ hoff, adder_input_apply]
    have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [h3]; simp
    · rw [h3]
      have : ¬ (i / 3 < m + 4) := fun hlt => hi ⟨i / 3, hlt, by omega⟩
      simp [this]
    · rw [h3]

/-- ★★★★★★★ **THE GADGET'S DATA MAP, AT EVERY TARGET WIRE OF THE STRIDED BAND.** -/
theorem l2Map_target (dlogBase m cl modulus xv j : Nat)
    (hthr : FormalRV.Audit.Gidney2025.Loop2Arith.l2thrNat cl modulus (m + 2) < 2 ^ (m + 2))
    (hj : j < m + 4) :
    l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus
        (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false)))
        (dlogBase + 1 + 3 * j)
      = Nat.testBit
          (FormalRV.Audit.Gidney2025.Loop2Arith.loop2StepNat cl modulus xv (m + 2)) j := by
  have hcomp := congrFun (l2sMap_eq_shift dlogBase m cl modulus)
    (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false))
  rw [show dlogBase + 1 + 3 * j = (1 + 3 * j) + dlogBase from by omega]
  rw [hcomp, shiftMap_at, l2Input_shift, l2sBoth_state m cl modulus xv hthr,
    adder_input_apply, show (1 + 3 * j) % 3 = 1 from by omega,
    show (1 + 3 * j) / 3 = j from by omega]
  simp [hj]

/-! ## §11 ★★★★★★★ THE ROW

`specTriple_of_basis_mixture` is the driver a MEASURING row needs: what a mixture owes is a
SUPPORT fact, not an equality.  ★ Note what the support only asks for — agreement BELOW `cb`,
which is exactly where the data band lives. -/

qparmspec_def gL2SReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2Step"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gL2SReq_is_a_full_triple :
    (gL2SReq.assumes.isSome && gL2SReq.ensures.isSome) = true := rfl

def l2SLo : SExpr := (SExpr.var "dlogBase").add (.lit 1)
def l2SHi : SExpr :=
  ((SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "n").add (.lit 2)))).add (.lit 1)
def l2SBand : Band := .strided .q l2SLo l2SHi (.lit 3)
def l2SVal : SExpr :=
  SExpr.app "loop2Step" [.var "cl", .var "modulus", .var "x", .var "n"]

theorem l2s_binders :
    gL2SReq.binders = [("x", some ((SExpr.lit 2).pow ((SExpr.var "n").add (.lit 2))))] := rfl

theorem l2s_assumes : gL2SReq.assumes = some { ket := .w (.ketE (.var "x") l2SBand) } := rfl

theorem l2s_ensures : gL2SReq.ensures = some { ket := .w (.ketE l2SVal l2SBand) } := rfl

set_option maxHeartbeats 8000000 in
/-- ★★★★★★★ **`70_Gidney2025`'s `gLoop2Step` MEETS ITS SPEC.**  The long-division step's register
ends holding `loop2Step(cl, modulus, x, n)`, at every `x`.

⚠ THE HYPOTHESES ARE THE BLOCK'S OWN `requires`, AND BOTH ARITHMETIC CONJUNCTS ARE SPENT:
`cl ≤ n` on the `SExpr.sub` inside `l2thr` (`Loop2Value`), and `modulus * 2^(n-cl) < 2^n` on the
add-versus-subtract reconciliation (`Loop2Arith` §2).  ★ `2 ≤ n` is carried by the shape `n = m+2`.

★★ NUMERICALLY VALIDATED BEFORE IT WAS PROVED: 173,712 states over 498 admissible settings, zero
mismatches, four mutation controls rejecting (`Loop2Arith`'s header). -/
theorem gLoop2Step_correct (F : Nat) (c : Ctx) (dim m cl modulus dlogBase cb : Nat)
    (hclC : c.lookupVar "cl" = ((cl : Nat) : ℂ))
    (hmdC : c.lookupVar "modulus" = ((modulus : Nat) : ℂ))
    (hdbC : c.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ))
    (hnC : c.lookupVar "n" = ((m + 2 : Nat) : ℂ))
    -- the `requires`, VERBATIM
    (hcln : cl ≤ m + 2)
    (hthr : modulus * 2 ^ ((m + 2) - cl) < 2 ^ (m + 2))
    (hqcb : dlogBase + (3 * m + 12) ≤ cb) (hcbd : cb + (2 * m + 3) ≤ dim) :
    specTriple gL2SReq gDefs (F + 4) c dim
      (Com.useq (l2sCom1 dim dlogBase m cl modulus cb)
        (l2sCom2 dim dlogBase m cl modulus cb)) := by
  refine FormalRV.QParamSpec.CorpusMeasAdder.specTriple_of_basis_mixture
    gL2SReq gDefs (F + 4) c dim _ _ _ rfl rfl rfl ?_
  rw [l2s_binders]
  intro xv _
  set cc : Ctx := c.withVar "x" ((xv : Nat) : ℂ) with hcc
  have hcl : cc.lookupVar "cl" = ((cl : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hclC
  have hmd : cc.lookupVar "modulus" = ((modulus : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hmdC
  have hdb : cc.lookupVar "dlogBase" = ((dlogBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hdbC
  have hn : cc.lookupVar "n" = ((m + 2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnC
  have hx : cc.lookupVar "x" = ((xv : Nat) : ℂ) := by rw [hcc]; rfl
  have vcl : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "cl") = ((cl : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hcl
  have vmd : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "modulus") = ((modulus : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hmd
  have vdb : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "dlogBase") = ((dlogBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hdb
  have vn : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "n") = ((m + 2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hn
  have vx : ∀ f, SExpr.evalF gDefs f cc (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hx
  have hLo : ∀ f, SExpr.evalF gDefs f cc l2SLo = ((dlogBase + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ dlogBase 1 (vdb _) (valN_lit _ _ _ _)
  have hHi : ∀ f, SExpr.evalF gDefs f cc l2SHi
      = ((dlogBase + 3 * (m + 4) + 1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (dlogBase + 3 * (m + 4)) 1
      (valN_add _ _ _ _ _ dlogBase (3 * (m + 4))
        (vdb _)
        (valN_mul _ _ _ _ _ 3 (m + 4) (valN_lit _ _ _ _)
          (valN_add _ _ _ _ _ (m + 2) 2 (vn _) (valN_lit _ _ _ _))))
      (valN_lit _ _ _ _)
  have hSt : ∀ f, SExpr.evalF gDefs f cc (SExpr.lit 3) = ((3 : Nat) : ℂ) :=
    fun f => valN_lit _ _ _ _
  have hband : Band.wires gDefs (F + 4) cc l2SBand
      = strideWires (dlogBase + 1) 3 (m + 4) := by
    rw [l2SBand, FormalRV.QParamSpec.CorpusRail.wires_strided_q gDefs (F + 4) cc _ _ _
      (dlogBase + 1) (dlogBase + 3 * (m + 4) + 1) 3 (hLo _) (hHi _) (hSt _) (by omega),
      show (dlogBase + 3 * (m + 4) + 1 - (dlogBase + 1) + 3 - 1) / 3 = m + 4 from by omega]
  have hbasis : basisOf gDefs (F + 4) cc (Writer.ketE (SExpr.var "x") l2SBand) (fun _ => false)
      = writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false) := by
    simp only [basisOf, hband, valN_toN (vx _)]
  have hrec : ∀ i, i < 2 * m + 3 →
      writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false) (cb + i) = false := by
    intro i _
    rw [writeBits_stride_off (dlogBase + 1) 3 xv (m + 4) _ (cb + i)
      (fun k hk he => by omega)]
  have hval : SExpr.evalF gDefs (F + 4) cc l2SVal
      = ((FormalRV.Audit.Gidney2025.Loop2Arith.loop2StepNat cl modulus xv (m + 2) : Nat) : ℂ) :=
    FormalRV.Audit.Gidney2025.Loop2Arith.gLoop2Step_value F cc _ _ _ _ cl modulus xv (m + 2)
      (vcl _) (vmd _) (vx _) (vn _) hcln
  have hthr2 : FormalRV.Audit.Gidney2025.Loop2Arith.l2thrNat cl modulus (m + 2) < 2 ^ (m + 2) :=
    hthr
  refine Exists.intro (FormalRV.QParamSpec.MeasAdder.bandMix dim cb (2 * m + 3)
      ((fun f => l2sMap2 dlogBase m cl modulus (l2sMap1 dlogBase m cl modulus f))
        (writeBits (strideWires (dlogBase + 1) 3 (m + 4)) xv (fun _ => false))))
    (And.intro (FormalRV.QParamSpec.CorpusMeasAdder.bandMix_conjT dim cb (2 * m + 3) _)
      (And.intro ?_ ?_))
  · refine FormalRV.QParamSpec.CorpusMeasAdder.bandMix_support dim cb _ (2 * m + 3) _ ?_
    intro h hh
    refine writer_proj_support gDefs (F + 4) cc dim _ rfl h ?_
    intro q hq
    obtain ⟨j, hj, hq1, hq2⟩ :=
      FormalRV.QParamSpec.CorpusStridedBand.writerCells_strided_mem gDefs (F + 4) cc _ _ _ _
        (dlogBase + 1) (dlogBase + 3 * (m + 4) + 1) 3 (m + 4)
        (FormalRV.Audit.Gidney2025.Loop2Arith.loop2StepNat cl modulus xv (m + 2))
        (hLo _) (hHi _) (hSt _) (by omega) (by omega) hval q hq
    refine ⟨by omega, ?_⟩
    rw [hq1, hq2, hh (dlogBase + 1 + 3 * j) (by omega)]
    exact l2Map_target dlogBase m cl modulus xv j hthr2 hj
  · show c_eval (Com.useq (l2sCom1 dim dlogBase m cl modulus cb)
        (l2sCom2 dim dlogBase m cl modulus cb))
        (pureOf dim (basisOf gDefs (F + 4) cc
          (Writer.ketE (SExpr.var "x") l2SBand) (fun _ => false))) = _
    rw [hbasis]
    exact FormalRV.Audit.Gidney2025.ConstAdders.MxLC_gLoop2Step dim m cl modulus dlogBase cb
      hqcb hcbd _ hrec

end FormalRV.Audit.Gidney2025.Loop2StepRow
