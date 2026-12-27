import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdRound
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareArith
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.ModelAdd
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Curve

/-!
# The point addition computes the reduced affine sum

The model's admission of window `m + 1` asks `AddExact`: its step is the reduced affine sum of
the point it starts from and the table's entry.  This module proves `AddExact` from statements
about integers alone: the integer run of the chain of steps is exact (`IqAddInt`), the tables and
masks are reduced with the third table three times the first and the two masks opposite
(`IqTabs`), and facts of the paper's point the arithmetic uses (`IqPoint`).

* `stW`: the registers `x`, `y` and the lookups' two registers written over a word; `clrX_tx`,
  `subAtX_x`, `subAtX_y`, `addAtX_x`, `maskX_x`, `negX_x`, `sqSubX_x`, `lookX_both`, `lookX_one`:
  each step of the chain changes them; `recOk_of`, `gcdDiv_stW`, `gcdMul_stW`: the record, a
  replay and the inverse record.
* `affSteps_T`: the 23 steps as one change of the word.
* `affL`, `affX5`, `affY2`, `affOut`, `AffIntOk`: the chain's integer run and when it is exact;
  **`aff_word`**: the chain takes the registers to the run's `x` and `y`.
* **`affOut_sum`**: the run is the reduced affine sum modulo `p = 2^nb − cc`.
* `IqAddInt`, `IqPoint`, `IqTabs`, **`iq_addExact`**: the model's `AddExact` at every point in
  reduced coordinates whose `x` is not the entry's.
* `IqField`, `IqSecp`, `iqField_dig`, `iqPoint_field`, `iqPoint_secp`: secp256k1's field, the paper's
  point on it, and the point's facts decided at their values.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.Symbolic (tableOf)
open FormalRV.Audit.IonQ.Compilation.Admission (IqAdm)
open FormalRV.Audit.IonQ.Driver (iqQ iqXw iqAnc iqCtl)

/-! ## The registers of a point addition over a word -/

/-- **The registers of a point addition written over a word**: `x` on `[nb + 1, 2·nb + 1)`, `y`
on `[0, nb + 1)`, the lookups' registers `tx` on `[2·nb + 9 + 2·gM, 3·nb + 9 + 2·gM)` and `ty` on
`[nb + 1 + gM, 2·nb + 1 + gM)`. -/
def stW (nb gM x y tx ty : Nat) (B : Word) : Word :=
  seg (nb + 1) nb x.testBit (seg 0 (nb + 1) y.testBit
    (seg (2 * nb + 9 + 2 * gM) nb tx.testBit (seg (nb + 1 + gM) nb ty.testBit B)))

section St

variable {nb gM : Nat}

theorem stW_x (x y tx ty v : Nat) (B : Word) :
    seg (nb + 1) nb v.testBit (stW nb gM x y tx ty B) = stW nb gM v y tx ty B := by
  unfold stW; rw [seg_idem]

theorem stW_y (hg : nb ≤ gM) {x y tx ty v : Nat} (hv : v < 2 ^ nb) (hy : y < 2 ^ nb) (B : Word) :
    seg 0 nb v.testBit (stW nb gM x y tx ty B) = stW nb gM x v tx ty B := by
  unfold stW
  rw [seg_comm (b := 0) (n := nb) (b' := nb + 1) (n' := nb) (by omega)]
  congr 1
  funext u
  simp only [seg]
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega) | skip
  · rw [Nat.testBit_lt_two_pow (show y < 2 ^ (u - 0) from lt_of_lt_of_le hy
      (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (show v < 2 ^ (u - 0) from lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem stW_y1 (x y tx ty v : Nat) (B : Word) :
    seg 0 (nb + 1) v.testBit (stW nb gM x y tx ty B) = stW nb gM x v tx ty B := by
  unfold stW
  rw [seg_comm (b := 0) (n := nb + 1) (b' := nb + 1) (n' := nb) (by omega), seg_idem]

theorem stW_tx (hg : nb ≤ gM) (x y tx ty v : Nat) (B : Word) :
    seg (2 * nb + 9 + 2 * gM) nb v.testBit (stW nb gM x y tx ty B) =
      stW nb gM x y v ty B := by
  unfold stW
  rw [seg_comm (b := 2 * nb + 9 + 2 * gM) (n := nb) (b' := nb + 1) (n' := nb) (by omega),
    seg_comm (b := 2 * nb + 9 + 2 * gM) (n := nb) (b' := 0) (n' := nb + 1) (by omega), seg_idem]

theorem stW_ty (hg : nb ≤ gM) (x y tx ty v : Nat) (B : Word) :
    seg (nb + 1 + gM) nb v.testBit (stW nb gM x y tx ty B) = stW nb gM x y tx v B := by
  unfold stW
  rw [seg_comm (b := nb + 1 + gM) (n := nb) (b' := nb + 1) (n' := nb) (by omega),
    seg_comm (b := nb + 1 + gM) (n := nb) (b' := 0) (n' := nb + 1) (by omega),
    seg_comm (b := nb + 1 + gM) (n := nb) (b' := 2 * nb + 9 + 2 * gM) (n' := nb) (by omega),
    seg_idem]

theorem stW_rx (x y tx ty : Nat) (B : Word) :
    regVal (nb + 1) nb (stW nb gM x y tx ty B) = x % 2 ^ nb :=
  regVal_eq_mod fun i hi ↦ by unfold stW; rw [seg_at hi]

theorem stW_ry (x y tx ty : Nat) (B : Word) :
    regVal 0 (nb + 1) (stW nb gM x y tx ty B) = y % 2 ^ (nb + 1) :=
  regVal_eq_mod fun i hi ↦ by unfold stW; rw [seg_out (by omega), seg_at hi]

theorem stW_ry' (x y tx ty : Nat) (B : Word) :
    regVal 0 nb (stW nb gM x y tx ty B) = y % 2 ^ nb :=
  regVal_eq_mod fun i hi ↦ by unfold stW; rw [seg_out (by omega), seg_at (by omega)]

theorem stW_rtx (hg : nb ≤ gM) (x y tx ty : Nat) (B : Word) :
    regVal (2 * nb + 9 + 2 * gM) nb (stW nb gM x y tx ty B) = tx % 2 ^ nb :=
  regVal_eq_mod fun i hi ↦ by
    unfold stW; rw [seg_out (by omega), seg_out (by omega), seg_at hi]

theorem stW_rty (hg : nb ≤ gM) (x y tx ty : Nat) (B : Word) :
    regVal (nb + 1 + gM) nb (stW nb gM x y tx ty B) = ty % 2 ^ nb :=
  regVal_eq_mod fun i hi ↦ by
    unfold stW; rw [seg_out (by omega), seg_out (by omega), seg_out (by omega), seg_at hi]

theorem stW_off (x y tx ty : Nat) (B : Word) {w : Nat} (h1 : w < nb + 1 ∨ 2 * nb + 1 ≤ w)
    (h0 : nb + 1 ≤ w) (h2 : w < 2 * nb + 9 + 2 * gM ∨ 3 * nb + 9 + 2 * gM ≤ w)
    (h3 : w < nb + 1 + gM ∨ 2 * nb + 1 + gM ≤ w) : stW nb gM x y tx ty B w = B w := by
  unfold stW; rw [seg_out (by omega), seg_out (by omega), seg_out (by omega), seg_out (by omega)]

/-! ## The chain's steps on the registers -/

theorem zero_testBit_fun : (fun _ : Nat ↦ false) = (0 : Nat).testBit := by
  funext i; simp

theorem clrX_tx (hg : nb ≤ gM) (x y tx ty : Nat) (B : Word) :
    clrX (2 * nb + 9 + 2 * gM) nb (stW nb gM x y tx ty B) = stW nb gM x y 0 ty B := by
  unfold clrX; rw [zero_testBit_fun, stW_tx hg]

theorem clrX_ty (hg : nb ≤ gM) (x y tx ty : Nat) (B : Word) :
    clrX (nb + 1 + gM) nb (stW nb gM x y tx ty B) = stW nb gM x y tx 0 B := by
  unfold clrX; rw [zero_testBit_fun, stW_ty hg]

theorem subAtX_x (hg : nb ≤ gM) (kap K x y tx ty : Nat) (B : Word) :
    subAtX nb kap K (2 * nb + 9 + 2 * gM) (nb + 1) (stW nb gM x y tx ty B) =
      stW nb gM (subVal nb kap K (tx % 2 ^ nb) (x % 2 ^ nb)) y tx ty B := by
  unfold subAtX; rw [stW_rtx hg, stW_rx, stW_x]

theorem subAtX_y (hg : nb ≤ gM) (kap K x y tx ty : Nat) (B : Word)
    (hy : y < 2 ^ nb) (hv : subVal nb kap K (ty % 2 ^ nb) (y % 2 ^ nb) < 2 ^ nb) :
    subAtX nb kap K (nb + 1 + gM) 0 (stW nb gM x y tx ty B) =
      stW nb gM x (subVal nb kap K (ty % 2 ^ nb) (y % 2 ^ nb)) tx ty B := by
  unfold subAtX; rw [stW_rty hg, stW_ry', stW_y hg hv hy]

theorem addAtX_x (hg : nb ≤ gM) (kap K x y tx ty : Nat) (B : Word) :
    addAtX nb kap K (2 * nb + 9 + 2 * gM) (nb + 1) (stW nb gM x y tx ty B) =
      stW nb gM (wrapVal nb kap 0 K (tx % 2 ^ nb) (x % 2 ^ nb)) y tx ty B := by
  unfold addAtX; rw [stW_rtx hg, stW_rx, stW_x]

theorem maskX_x (kap K M x y tx ty : Nat) (B : Word) :
    maskX nb kap K M (stW nb gM x y tx ty B) =
      stW nb gM (wrapVal nb kap 0 K M (x % 2 ^ nb)) y tx ty B := by
  unfold maskX; rw [stW_rx, stW_x]

theorem negX_x (kap tau K x y tx ty : Nat) (B : Word) :
    negX nb kap tau K (nb + 1) (stW nb gM x y tx ty B) =
      stW nb gM (negVal nb kap tau K (x % 2 ^ nb)) y tx ty B := by
  unfold negX; rw [stW_rx, stW_x]

theorem sqSubX_x (sg t : Nat → Nat) (kap K gw hw rr x y tx ty : Nat) (B : Word) :
    sqSubX sg t nb kap K gw hw rr 0 (nb + 1) (stW nb gM x y tx ty B) =
      stW nb gM (squareSubVal sg t nb kap K gw hw rr (y % 2 ^ (nb + 1)) (x % 2 ^ nb)) y tx ty
        B := by
  unfold sqSubX; rw [stW_ry, stW_rx, stW_x]

/-- **A lookup into the clear registers**: with the control set, the two registers take the
tables' entries at the address. -/
theorem lookX_both (hg : nb ≤ gM) (txf tyf : Nat → Nat) (d addrB ctl x y : Nat) (B : Word)
    (hc : B ctl = true) (hci : ctl < nb + 1 ∨ 3 * nb + 9 + 2 * gM ≤ ctl) (hc0 : nb + 1 ≤ ctl)
    (ha : 3 * nb + 9 + 2 * gM ≤ addrB) :
    lookX txf tyf d nb nb addrB (2 * nb + 9 + 2 * gM) (nb + 1 + gM) ctl (stW nb gM x y 0 0 B) =
      stW nb gM x y (txf (regVal addrB d B)) (tyf (regVal addrB d B)) B := by
  have hr : regVal addrB d (stW nb gM x y 0 0 B) = regVal addrB d B :=
    regVal_congr fun i hi ↦ stW_off _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  unfold lookX
  rw [hr, stW_off _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), hc]
  funext w
  unfold xorWord stW
  simp only [seg, Bool.true_and]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

/-- A lookup into the first clear register only. -/
theorem lookX_one (hg : nb ≤ gM) (txf : Nat → Nat) (d addrB ctl x y ty : Nat) (B : Word)
    (hc : B ctl = true) (hci : ctl < nb + 1 ∨ 3 * nb + 9 + 2 * gM ≤ ctl) (hc0 : nb + 1 ≤ ctl)
    (ha : 3 * nb + 9 + 2 * gM ≤ addrB) :
    lookX txf (fun _ ↦ 0) d nb 0 addrB (2 * nb + 9 + 2 * gM) 0 ctl (stW nb gM x y 0 ty B) =
      stW nb gM x y (txf (regVal addrB d B)) ty B := by
  have hr : regVal addrB d (stW nb gM x y 0 ty B) = regVal addrB d B :=
    regVal_congr fun i hi ↦ stW_off _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  unfold lookX
  rw [hr, stW_off _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), hc]
  funext w
  unfold xorWord stW
  simp only [seg, Bool.true_and]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

/-! ## The recorded division and multiplication on the registers -/

/-- The record's own condition follows from its invariant: before each group its six flag wires
are clear. -/
theorem recOk_of {n pad tr M nG K uB wB zB x : Nat} (L : RecLay n pad M nG uB wB zB)
    (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ n) (hx : x < 2 ^ n)
    (hfit : ∀ k ≤ 3 * nG, RecFits n pad tr (2 ^ n - K) (2 * x + (2 ^ n - K)) k) {g : Word}
    (hg : RecStart M uB wB zB x g) : recOk n pad tr M nG K uB wB zB g :=
  fun j hj i hi ↦ (recInv_groups L hfit (recInv_pre (tr := tr) L hK1 hK hx hg) j
    (by omega)).2.2.2.2.1 i hi

/-- The words a point addition's registers are written over are clear on the GCD's registers
above `x` and the lookups' registers, and on its six flag wires. -/
def BaseClean (nb gM : Nat) (B : Word) : Prop :=
  ∀ w, (2 * nb + 1 ≤ w ∧ w < nb + 1 + gM) ∨ (2 * nb + 1 + gM ≤ w ∧ w < nb + 7 + 2 * gM) →
    B w = false

/-- The GCD's registers in a point addition. -/
theorem gcdLay_aff {nb pad gM nG : Nat} (hg : nb + 2 ≤ gM)
    (hfl : ∀ j < nG, gcdD nb pad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ gM) :
    GcdLay nb pad gM nG (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM) 0 :=
  ⟨⟨by omega, by omega, by omega, hg, hfl⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

theorem recStart_stW {nb gM x y : Nat} (hg : nb ≤ gM) (hx : x < 2 ^ nb) {B : Word}
    (hB : BaseClean nb gM B) :
    RecStart gM (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM) x (stW nb gM x y 0 0 B) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun i hi ↦ ?_⟩
  · unfold stW
    rw [seg_out (by omega), seg_out (by omega), seg_out (by omega)]
    by_cases h : q < nb
    · rw [seg_at h]; simp
    · rw [seg_out (by omega), hB _ (Or.inr ⟨by omega, by omega⟩)]
  · unfold stW
    by_cases h : q < nb
    · rw [seg_at h]
    · rw [seg_out (by omega), seg_out (by omega), seg_out (by omega), seg_out (by omega),
        hB _ (Or.inl ⟨by omega, by omega⟩),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
          (by omega)))]
  · unfold stW
    rw [seg_out (by omega), seg_out (by omega), seg_out (by omega), seg_out (by omega),
      hB _ (Or.inr ⟨by omega, by omega⟩)]

set_option maxHeartbeats 4000000 in
/-- **The recorded division on the registers**: `y` becomes `c`, `c·x = y`. -/
theorem gcdDiv_stW {nb pad tr kap del tau nFix K gM nG x y : Nat} {c : ZMod (2 ^ nb - K)}
    (tape : Nat → Bool) (hg : nb + 2 ≤ gM)
    (hfl : ∀ j < nG, gcdD nb pad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ gM)
    (hn : 1 ≤ nb) (hk : kap ≤ nb) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ nb) (hnG : 1 ≤ nG)
    (hD : ∀ k ≤ 3 * nG, 2 ≤ gcdD nb pad k) (hx : x < 2 ^ nb) (hy : y < 2 ^ nb - K)
    (hc : c * x = y) (hR : RecExact nb pad tr K nG x)
    (hdv : DivExact nb kap tau nFix K (recA nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K)))
      (recM nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K))) y (3 * nG))
    {B : Word} (hB : BaseClean nb gM B) :
    gcdUnrecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
        ((gcdDivPart tape nb kap del tau nFix K gM nG (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
          (2 * nb + 9 + 2 * gM) 0).X
          (gcdRecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
            (stW nb gM x y 0 0 B))) =
      stW nb gM x c.val 0 0 B := by
  have L := gcdLay_aff (pad := pad) hg hfl
  have hs := recStart_stW (y := y) (by omega) hx hB
  rw [gcdDiv_round tape L hn hk hKo hK hnG hD hx hy hc hR hdv hs
    (recOk_of L.rl (by omega) hK hx hR.1 hs)
    (fun i hi ↦ by
      unfold stW
      rw [seg_out (by omega), seg_out (by omega), seg_at hi]; simp)
    (fun i hi ↦ by unfold stW; rw [seg_out (by omega), seg_at hi]),
    stW_y1]

set_option maxHeartbeats 4000000 in
/-- **The recorded multiplication on the registers**: `y` becomes `x·y`. -/
theorem gcdMul_stW {nb pad tr kap del tau nFix K gM nG x y : Nat}
    (tape : Nat → Bool) (hg : nb + 2 ≤ gM)
    (hfl : ∀ j < nG, gcdD nb pad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ gM)
    (hn : 1 ≤ nb) (hk : kap ≤ nb) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ nb) (hnG : 2 ≤ nG)
    (hD : ∀ k ≤ 3 * nG, 2 ≤ gcdD nb pad k) (hx : x < 2 ^ nb) (hy : y < 2 ^ nb - K)
    (hR : RecExact nb pad tr K nG x)
    (hml : MulExact nb kap tau nFix K (recA nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K)))
      (recM nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K))) y (3 * nG))
    {B : Word} (hB : BaseClean nb gM B) :
    gcdUnrecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
        ((gcdMulPart tape nb kap del tau nFix K gM nG (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
          (2 * nb + 9 + 2 * gM) 0).X
          (gcdRecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
            (stW nb gM x y 0 0 B))) =
      stW nb gM x ((x : ZMod (2 ^ nb - K)) * y).val 0 0 B := by
  have L := gcdLay_aff (pad := pad) hg hfl
  have hs := recStart_stW (y := y) (by omega) hx hB
  rw [gcdMul_round tape L hn hk hKo hK hnG hD hx hy hR hml hs
    (recOk_of L.rl (by omega) hK hx hR.1 hs)
    (fun i hi ↦ by
      unfold stW
      rw [seg_out (by omega), seg_out (by omega), seg_at hi]; simp)
    (fun i hi ↦ by unfold stW; rw [seg_out (by omega), seg_at hi]),
    stW_y1]

end St

/-! ## The chain as one change of the word -/

set_option maxHeartbeats 4000000 in
/-- **The point addition's chain of steps, as one change of the word.** -/
theorem affSteps_T (ae : ArrEnv) (tape : Nat → Bool) (nb gM w0 wWin kap del tau rho K gPad gTr gG
    gFix gwid hwid bRec bRpl bSq vw zw wi tOff : Nat) (sg t : Nat → Nat)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Circ)
    (T : Word) :
    stepsT (affSteps ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl
      bSq vw zw wi tOff sg t c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
      c20 c21 c22 c23) T =
    clrX (nb + 1 + gM) nb (clrX (2 * nb + 9 + 2 * gM) nb (negX nb kap tau K (nb + 1)
    (subAtX nb kap K (2 * nb + 9 + 2 * gM) (nb + 1) (subAtX nb kap K (nb + 1 + gM) 0
    (lookX (fun a ↦ tableOf ae "Tx" (tOff + 0 + a)) (fun a ↦ tableOf ae "Ty" (tOff + 0 + a)) wWin
      nb nb (3 * nb + 9 + 2 * gM) (2 * nb + 9 + 2 * gM) (nb + 1 + gM)
      (3 * nb + 9 + 2 * gM + 2 * w0)
    (gcdUnrecordW nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
    ((gcdMulPart tape nb kap del tau gFix K gM gG (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
      (2 * nb + 9 + 2 * gM) 0).X
    (gcdRecordW nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
    (maskX nb kap K (maskVal ae 1 wi)
    (sqSubX sg t nb kap K gwid hwid rho 0 (nb + 1)
    (clrX (2 * nb + 9 + 2 * gM) nb
    (addAtX nb kap K (2 * nb + 9 + 2 * gM) (nb + 1)
    (lookX (fun a ↦ tableOf ae "T3" (tOff + 0 + a)) (fun _ ↦ 0) wWin nb 0 (3 * nb + 9 + 2 * gM)
      (2 * nb + 9 + 2 * gM) 0 (3 * nb + 9 + 2 * gM + 2 * w0)
    (maskX nb kap K (maskVal ae 0 wi)
    (gcdUnrecordW nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
    ((gcdDivPart tape nb kap del tau gFix K gM gG (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
      (2 * nb + 9 + 2 * gM) 0).X
    (gcdRecordW nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
    (clrX (nb + 1 + gM) nb
    (subAtX nb kap K (nb + 1 + gM) 0
    (clrX (2 * nb + 9 + 2 * gM) nb
    (subAtX nb kap K (2 * nb + 9 + 2 * gM) (nb + 1)
    (lookX (fun a ↦ tableOf ae "Tx" (tOff + 0 + a)) (fun a ↦ tableOf ae "Ty" (tOff + 0 + a)) wWin
      nb nb (3 * nb + 9 + 2 * gM) (2 * nb + 9 + 2 * gM) (nb + 1 + gM)
      (3 * nb + 9 + 2 * gM + 2 * w0) T)))))))))))))))))))))) := rfl

/-! ## The point addition's integer run -/

/-- The slope of the point addition's integer run: `y − ty` over `x − tx` modulo `2^nb − K`. -/
noncomputable def affL (nb kap K x y tx ty : Nat) : Nat :=
  ((Run.subVal nb kap K ty y : ZMod (2 ^ nb - K)) *
    (Run.subVal nb kap K tx x : ZMod (2 ^ nb - K))⁻¹).val

/-- `x` after the square-subtract and the two masks. -/
noncomputable def affX5 (nb kap K gw hw rr : Nat) (sg t : Nat → Nat) (x y tx ty t3 r rn : Nat) :
    Nat :=
  wrapVal nb kap 0 K rn (squareSubVal sg t nb kap K gw hw rr (affL nb kap K x y tx ty)
    (wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x))))

/-- `y` after the multiplication. -/
noncomputable def affY2 (nb kap K gw hw rr : Nat) (sg t : Nat → Nat) (x y tx ty t3 r rn : Nat) :
    Nat :=
  ((affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn : ZMod (2 ^ nb - K)) *
    affL nb kap K x y tx ty).val

/-- **The point addition's integer run**: the new `x` and `y`. -/
noncomputable def affOut (nb kap tau K gw hw rr : Nat) (sg t : Nat → Nat)
    (x y tx ty t3 r rn : Nat) : Nat × Nat :=
  (negVal nb kap tau K (Run.subVal nb kap K tx (affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn)),
    Run.subVal nb kap K ty (affY2 nb kap K gw hw rr sg t x y tx ty t3 r rn))

/-- **When the point addition's integer run is exact**: each modular operation, the square-subtract
(reduced), and the two recorded GCDs with their replays. -/
def AffIntOk (nb kap tau K gPad gTr gG gFix gw hw rr : Nat) (sg t : Nat → Nat)
    (x y tx ty t3 r rn : Nat) : Prop :=
  Run.SubOk nb kap K tx x ∧ Run.SubOk nb kap K ty y ∧
    RecExact nb gPad gTr K gG (Run.subVal nb kap K tx x) ∧
    DivExact nb kap tau gFix K
      (recA nb gPad gTr (2 ^ nb - K) (2 * Run.subVal nb kap K tx x + (2 ^ nb - K)))
      (recM nb gPad gTr (2 ^ nb - K) (2 * Run.subVal nb kap K tx x + (2 ^ nb - K)))
      (Run.subVal nb kap K ty y) (3 * gG) ∧
    Run.AddOk nb kap K r (Run.subVal nb kap K tx x) ∧
    Run.AddOk nb kap K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x)) ∧
    SquareSubExact sg t nb kap K gw hw rr (affL nb kap K x y tx ty)
      (wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x))) ∧
    squareSubVal sg t nb kap K gw hw rr (affL nb kap K x y tx ty)
      (wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x))) < 2 ^ nb - K ∧
    Run.AddOk nb kap K rn (squareSubVal sg t nb kap K gw hw rr (affL nb kap K x y tx ty)
      (wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x)))) ∧
    RecExact nb gPad gTr K gG (affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn) ∧
    MulExact nb kap tau gFix K
      (recA nb gPad gTr (2 ^ nb - K)
        (2 * affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn + (2 ^ nb - K)))
      (recM nb gPad gTr (2 ^ nb - K)
        (2 * affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn + (2 ^ nb - K)))
      (affL nb kap K x y tx ty) (3 * gG) ∧
    Run.SubOk nb kap K ty (affY2 nb kap K gw hw rr sg t x y tx ty t3 r rn) ∧
    Run.SubOk nb kap K tx (affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn) ∧
    Run.NegOk nb kap tau K
      (Run.subVal nb kap K tx (affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn))

set_option maxHeartbeats 16000000 in
/-- **The point addition's chain on the registers**: from `x`, `y` and the lookups' registers
clear, over a word clear on the GCD's registers with the flag set, the chain leaves the integer
run's `x` and `y` and the lookups' registers clear, when the run is exact, the operands are
reduced and `x` is not the entry's. -/
theorem aff_word (ae : ArrEnv) (tape : Nat → Bool) {nb gM w0 wWin kap del tau rho K gPad gTr gG
    gFix gwid hwid bRec bRpl bSq vw zw wi tOff : Nat} {sg t : Nat → Nat}
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Circ}
    {x y : Nat} {B : Word} [Fact (2 ^ nb - K).Prime]
    (hg : nb + 4 ≤ gM) (hn : 1 ≤ nb) (hk : kap ≤ nb) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ nb)
    (hKk : K ≤ 2 ^ kap) (hnG : 2 ≤ gG)
    (hfl : ∀ j < gG, gcdD nb gPad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ gM)
    (hD : ∀ k ≤ 3 * gG, 2 ≤ gcdD nb gPad k)
    (hB : BaseClean nb gM B) (hctl : B (3 * nb + 9 + 2 * gM + 2 * w0) = true)
    (hx : x < 2 ^ nb - K) (hy : y < 2 ^ nb - K)
    (htx : tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) < 2 ^ nb - K)
    (hty : tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) < 2 ^ nb - K)
    (ht3 : tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) < 2 ^ nb - K)
    (hr : maskVal ae 0 wi < 2 ^ nb - K) (hrn : maskVal ae 1 wi < 2 ^ nb - K)
    (hne : (x : ZMod (2 ^ nb - K)) ≠
      (tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) : ZMod (2 ^ nb - K)))
    (hok : AffIntOk nb kap tau K gPad gTr gG gFix gwid hwid rho sg t x y
      (tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
      (tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
      (tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
      (maskVal ae 0 wi) (maskVal ae 1 wi)) :
    stepsT (affSteps ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl
      bSq vw zw wi tOff sg t c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
      c20 c21 c22 c23) (stW nb gM x y 0 0 B) =
    stW nb gM (affOut nb kap tau K gwid hwid rho sg t x y
        (tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (maskVal ae 0 wi) (maskVal ae 1 wi)).1
      (affOut nb kap tau K gwid hwid rho sg t x y
        (tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (maskVal ae 0 wi) (maskVal ae 1 wi)).2 0 0 B := by
  have hp1 : 2 ^ nb - K ≤ 2 ^ nb := Nat.sub_le _ _
  have hp0 : 0 < 2 ^ nb - K := by
    have := (Fact.out : (2 ^ nb - K).Prime).pos; exact this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hok
  unfold affOut affY2 affX5 affL at *
  rw [affSteps_T]
  rw [lookX_both (by omega) _ _ _ _ _ _ _ _ hctl (by omega) (by omega) (le_refl _)]
  generalize hTx : tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) = Tx at *
  generalize hTy : tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) = Ty at *
  generalize hT3 : tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) = T3 at *
  generalize hR : maskVal ae 0 wi = r at *
  generalize hRn : maskVal ae 1 wi = rn at *
  -- the two subtractions
  have bx1 : Run.subVal nb kap K Tx x < 2 ^ nb - K := by
    rw [subVal_mod hKk htx hx h1]; exact Nat.mod_lt _ hp0
  have by1 : Run.subVal nb kap K Ty y < 2 ^ nb - K := by
    rw [subVal_mod hKk hty hy h2]; exact Nat.mod_lt _ hp0
  rw [subAtX_x (by omega), Nat.mod_eq_of_lt (show Tx < 2 ^ nb by omega),
    Nat.mod_eq_of_lt (show x < 2 ^ nb by omega), clrX_tx (by omega),
    subAtX_y (by omega) _ _ _ _ _ _ _ (by omega)
      (by rw [Nat.mod_eq_of_lt (show Ty < 2 ^ nb by omega),
        Nat.mod_eq_of_lt (show y < 2 ^ nb by omega)]; omega),
    Nat.mod_eq_of_lt (show Ty < 2 ^ nb by omega), Nat.mod_eq_of_lt (show y < 2 ^ nb by omega),
    clrX_ty (by omega)]
  generalize hx1 : Run.subVal nb kap K Tx x = x1 at *
  generalize hy1 : Run.subVal nb kap K Ty y = y1 at *
  -- the division
  have ex1 : (x1 : ZMod (2 ^ nb - K)) = x - Tx := by
    rw [← hx1, subVal_mod hKk htx hx h1, ZMod.natCast_mod, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self]; ring
  have hx10 : (x1 : ZMod (2 ^ nb - K)) ≠ 0 := by
    rw [ex1]; exact sub_ne_zero.mpr hne
  have hc : ((y1 : ZMod (2 ^ nb - K)) * (x1 : ZMod (2 ^ nb - K))⁻¹) * x1 = y1 := by
    rw [mul_assoc, inv_mul_cancel₀ hx10, mul_one]
  rw [gcdDiv_stW tape (by omega) hfl hn hk hKo hK (by omega) hD (by omega) by1 hc h3 h4 hB]
  generalize hl : ((y1 : ZMod (2 ^ nb - K)) * (x1 : ZMod (2 ^ nb - K))⁻¹).val = l at *
  have bl : l < 2 ^ nb - K := by rw [← hl]; exact ZMod.val_lt _
  -- the first mask, the second lookup, the addition, the square-subtract, the second mask
  rw [maskX_x, Nat.mod_eq_of_lt (show x1 < 2 ^ nb by omega)]
  have bx2 : wrapVal nb kap 0 K r x1 < 2 ^ nb - K := by
    rw [wrapVal_mod hr bx1 h5]; exact Nat.mod_lt _ hp0
  generalize hx2 : wrapVal nb kap 0 K r x1 = x2 at *
  rw [lookX_one (by omega) _ _ _ _ _ _ _ _ hctl (by omega) (by omega) (le_refl _)]
  rw [hT3, addAtX_x (by omega), Nat.mod_eq_of_lt (show T3 < 2 ^ nb by omega),
    Nat.mod_eq_of_lt (show x2 < 2 ^ nb by omega)]
  have bx3 : wrapVal nb kap 0 K T3 x2 < 2 ^ nb - K := by
    rw [wrapVal_mod ht3 bx2 h6]; exact Nat.mod_lt _ hp0
  generalize hx3 : wrapVal nb kap 0 K T3 x2 = x3 at *
  rw [clrX_tx (by omega), sqSubX_x,
    Nat.mod_eq_of_lt (show l < 2 ^ (nb + 1) by rw [pow_succ]; omega),
    Nat.mod_eq_of_lt (show x3 < 2 ^ nb by omega)]
  generalize hx4 : squareSubVal sg t nb kap K gwid hwid rho l x3 = x4 at *
  rw [maskX_x, Nat.mod_eq_of_lt (show x4 < 2 ^ nb by omega)]
  have bx5 : wrapVal nb kap 0 K rn x4 < 2 ^ nb - K := by
    rw [wrapVal_mod hrn h8 h9]; exact Nat.mod_lt _ hp0
  generalize hx5 : wrapVal nb kap 0 K rn x4 = x5 at *
  -- the multiplication
  rw [gcdMul_stW tape (by omega) hfl hn hk hKo hK hnG hD (by omega) bl h10 h11 hB]
  generalize hy2 : ((x5 : ZMod (2 ^ nb - K)) * l).val = y2 at *
  have by2 : y2 < 2 ^ nb - K := by rw [← hy2]; exact ZMod.val_lt _
  -- the third lookup, the two subtractions, the negation and the clearings
  rw [lookX_both (by omega) _ _ _ _ _ _ _ _ hctl (by omega) (by omega) (le_refl _)]
  rw [hTx, hTy]
  have by3 : Run.subVal nb kap K Ty y2 < 2 ^ nb - K := by
    rw [subVal_mod hKk hty by2 h12]; exact Nat.mod_lt _ hp0
  have bx6 : Run.subVal nb kap K Tx x5 < 2 ^ nb - K := by
    rw [subVal_mod hKk htx bx5 h13]; exact Nat.mod_lt _ hp0
  rw [subAtX_y (by omega) _ _ _ _ _ _ _ (by omega)
      (by rw [Nat.mod_eq_of_lt (show Ty < 2 ^ nb by omega),
        Nat.mod_eq_of_lt (show y2 < 2 ^ nb by omega)]; omega),
    Nat.mod_eq_of_lt (show Ty < 2 ^ nb by omega), Nat.mod_eq_of_lt (show y2 < 2 ^ nb by omega),
    subAtX_x (by omega), Nat.mod_eq_of_lt (show Tx < 2 ^ nb by omega),
    Nat.mod_eq_of_lt (show x5 < 2 ^ nb by omega), negX_x,
    Nat.mod_eq_of_lt (show Run.subVal nb kap K Tx x5 < 2 ^ nb by omega), clrX_tx (by omega),
    clrX_ty (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The integer run computes the reduced affine sum** modulo `p = 2^nb − K`, when exact, on
reduced operands with `x` not the entry's, the third table three times the first and the two
masks opposite. -/
theorem affOut_sum {nb kap tau K gPad gTr gG gFix gw hw rr : Nat} {sg t : Nat → Nat}
    {x y tx ty t3 r rn : Nat} [Fact (2 ^ nb - K).Prime]
    (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ nb) (hKk : K ≤ 2 ^ kap) (hn2 : nb / 2 + nb / 2 = nb)
    (ht : ∀ i, t i ≤ nb) (hcK : (∑ j ∈ Finset.range 5, dSign (sg j) * 2 ^ t j : ℤ) = K)
    (htop : topAll nb tau (2 ^ nb - K) = true)
    (hx : x < 2 ^ nb - K) (hy : y < 2 ^ nb - K) (htx : tx < 2 ^ nb - K) (hty : ty < 2 ^ nb - K)
    (ht3 : t3 < 2 ^ nb - K) (hr : r < 2 ^ nb - K) (hrn : rn < 2 ^ nb - K)
    (hne : (x : ZMod (2 ^ nb - K)) ≠ tx)
    (h3 : (t3 : ZMod (2 ^ nb - K)) = 3 * tx) (hm : (rn : ZMod (2 ^ nb - K)) = -r)
    (hok : AffIntOk nb kap tau K gPad gTr gG gFix gw hw rr sg t x y tx ty t3 r rn) :
    affOut nb kap tau K gw hw rr sg t x y tx ty t3 r rn = affSum (2 ^ nb - K) x y tx ty := by
  have hp0 : 0 < 2 ^ nb - K := (Fact.out : (2 ^ nb - K).Prime).pos
  haveI : NeZero (2 ^ nb - K) := ⟨by omega⟩
  obtain ⟨h1, h2, -, -, h5, h6, h7, h8, h9, -, -, h12, h13, h14⟩ := hok
  unfold affOut affY2 affX5 affL at *
  have cast_sub : ∀ {a b : Nat}, a < 2 ^ nb - K → b < 2 ^ nb - K →
      (((a + (2 ^ nb - K) - b) % (2 ^ nb - K) : ℕ) : ZMod (2 ^ nb - K)) = a - b := by
    intro a b ha hb
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have bx1 := subVal_mod hKk htx hx h1
  have by1 := subVal_mod hKk hty hy h2
  have lx1 : Run.subVal nb kap K tx x < 2 ^ nb - K := by rw [bx1]; exact Nat.mod_lt _ hp0
  have ex1 : (Run.subVal nb kap K tx x : ZMod (2 ^ nb - K)) = x - tx := by
    rw [bx1, cast_sub hx htx]
  have ey1 : (Run.subVal nb kap K ty y : ZMod (2 ^ nb - K)) = y - ty := by
    rw [by1, cast_sub hy hty]
  generalize hL : ((Run.subVal nb kap K ty y : ZMod (2 ^ nb - K)) *
    (Run.subVal nb kap K tx x : ZMod (2 ^ nb - K))⁻¹) = L at *
  have eL : L = ((y : ZMod (2 ^ nb - K)) - ty) * ((x : ZMod (2 ^ nb - K)) - tx)⁻¹ := by
    rw [← hL, ex1, ey1]
  have hL1 : L * ((x : ZMod (2 ^ nb - K)) - tx) = y - ty := by
    rw [eL, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_one]
  have lL : L.val < 2 ^ nb - K := ZMod.val_lt _
  have eLv : ((L.val : ℕ) : ZMod (2 ^ nb - K)) = L := ZMod.natCast_zmod_val L
  -- the masks, the addition and the square-subtract
  have bx2 := wrapVal_mod hr lx1 h5
  have lx2 : wrapVal nb kap 0 K r (Run.subVal nb kap K tx x) < 2 ^ nb - K := by
    rw [bx2]; exact Nat.mod_lt _ hp0
  have bx3 := wrapVal_mod ht3 lx2 h6
  have lx3 : wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x)) <
      2 ^ nb - K := by rw [bx3]; exact Nat.mod_lt _ hp0
  have ex4 := squareSub_zmod hn2 hK (by omega) ht hcK h7
  have bx5 := wrapVal_mod hrn h8 h9
  generalize hX4 : squareSubVal sg t nb kap K gw hw rr L.val
    (wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x))) = X4 at *
  rw [bx3, bx2, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, ex1, eLv]
    at ex4
  generalize hX5 : wrapVal nb kap 0 K rn X4 = X5 at *
  have lx5 : X5 < 2 ^ nb - K := by rw [bx5]; exact Nat.mod_lt _ hp0
  have ex5 : (X5 : ZMod (2 ^ nb - K)) = x + 2 * tx - L ^ 2 := by
    rw [bx5, ZMod.natCast_mod, Nat.cast_add, ex4, hm, h3]; ring
  -- the multiplication, the subtractions and the negation
  have ey2 : ((((X5 : ZMod (2 ^ nb - K)) * ((L.val : ℕ) : ZMod (2 ^ nb - K))).val : ℕ) :
      ZMod (2 ^ nb - K)) = X5 * L := by rw [ZMod.natCast_zmod_val, eLv]
  have ly2 : (((X5 : ZMod (2 ^ nb - K)) * ((L.val : ℕ) : ZMod (2 ^ nb - K))).val) < 2 ^ nb - K :=
    ZMod.val_lt _
  have by3 := subVal_mod hKk hty ly2 h12
  have bx6 := subVal_mod hKk htx lx5 h13
  have lx6 : Run.subVal nb kap K tx X5 < 2 ^ nb - K := by rw [bx6]; exact Nat.mod_lt _ hp0
  have bx7 := negVal_mod hK1 (by omega) lx6 htop h14
  unfold affSum
  rw [← eL]
  refine Prod.ext ?_ ?_
  · show negVal nb kap tau K (Run.subVal nb kap K tx X5) = _
    rw [bx7, ← val_of_lt (Nat.mod_lt _ hp0)]
    congr 1
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), ZMod.natCast_self, bx6, cast_sub lx5 htx, ex5]
    ring
  · show Run.subVal nb kap K ty _ = _
    rw [by3, ← val_of_lt (Nat.mod_lt _ hp0)]
    congr 1
    rw [cast_sub ly2 hty, ey2, ex5]
    linear_combination (-1 : ZMod (2 ^ nb - K)) * hL1

/-! ## The model's step is the reduced affine sum -/

/-- The table entries and masks window `m + 1` reads at the address `a`. -/
noncomputable abbrev iqTx (aenv : ArrEnv) (v : String → Nat) (m a : Nat) : Nat :=
  tableOf aenv "Tx" (2 ^ v "w0" + m * 2 ^ v "wWin" + a)

noncomputable abbrev iqTy (aenv : ArrEnv) (v : String → Nat) (m a : Nat) : Nat :=
  tableOf aenv "Ty" (2 ^ v "w0" + m * 2 ^ v "wWin" + a)

noncomputable abbrev iqT3 (aenv : ArrEnv) (v : String → Nat) (m a : Nat) : Nat :=
  tableOf aenv "T3" (2 ^ v "w0" + m * 2 ^ v "wWin" + a)

/-- **When window `m + 1`'s integer run is exact** at the point `(x, y)` and the address `a`. -/
def IqAddInt (aenv : ArrEnv) (v : String → Nat) (m a x y : Nat) : Prop :=
  AffIntOk (v "nb") (v "kappa") (v "tauz") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix")
    (v "gwid") (v "hwid") (v "rho") (iqSg v) (iqTc v) x y (iqTx aenv v m a) (iqTy aenv v m a)
    (iqT3 aenv v m a) (maskVal aenv 0 m) (maskVal aenv 1 m)

/-- The facts of the paper's point the chain's arithmetic uses beyond the row's `requires`: each
group's stored flags above every later width of the record, the record's widths at least `2`,
the square-subtract's signed digits spelling the modulus' constant, and the modulus' top `tauz`
bits equal to its low bit. -/
structure IqPoint (v : String → Nat) : Prop where
  fl : ∀ j < v "gG", gcdD (v "nb") (v "gPad") (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ v "gM"
  wd : ∀ k ≤ 3 * v "gG", 2 ≤ gcdD (v "nb") (v "gPad") k
  dig : (∑ j ∈ Finset.range 5, dSign (iqSg v j) * 2 ^ iqTc v j : ℤ) = v "cc"
  sh : ∀ i, iqTc v i ≤ v "nb"
  top : topAll (v "nb") (v "tauz") (2 ^ v "nb" - v "cc") = true

/-- **secp256k1's field and the paper's approximations**: the values the arithmetic's facts read,
the binary GCD's apart. -/
structure IqField (v : String → Nat) : Prop where
  nb : v "nb" = 256
  cc : v "cc" = 2 ^ 32 + 977
  kappa : v "kappa" = 65
  delta : v "delta" = 32
  tauz : v "tauz" = 32
  hwid : v "hwid" = 33
  gwid : v "gwid" = 65
  rho : v "rho" = 32
  d0 : v "tcD0" = 32
  d1 : v "tcD1" = 10
  d2 : v "tcD2" = 6
  d3 : v "tcD3" = 4
  d4 : v "tcD4" = 0
  e0 : v "tcE0" = 0
  e1 : v "tcE1" = 0
  e2 : v "tcE2" = 1
  e3 : v "tcE3" = 0
  e4 : v "tcE4" = 0

/-- **The paper's point**: secp256k1's field with the paper's binary GCD. -/
structure IqSecp (v : String → Nat) : Prop extends IqField v where
  gPad : v "gPad" = 37
  gTr : v "gTr" = 77
  gG : v "gG" = 134
  gM : v "gM" = 346

theorem gcdD_secp_fl : ∀ j < 134, gcdD 256 37 (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ 346 := by
  unfold gcdD; decide

theorem gcdD_secp_wd : ∀ k ≤ 3 * 134, 2 ≤ gcdD 256 37 k := by
  unfold gcdD; decide

theorem topAll_secp : topAll 256 32 (2 ^ 256 - (2 ^ 32 + 977)) = true := by decide

/-- The square-subtract's signed digits spell secp256k1's constant. -/
theorem iqField_dig {v : String → Nat} (h : IqField v) :
    (∑ j ∈ Finset.range 5, dSign (iqSg v j) * 2 ^ iqTc v j : ℤ) = v "cc" := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iqSg, iqTc, h.d0, h.d1, h.d2, h.d3,
    h.d4, h.e0, h.e1, h.e2, h.e3, h.e4, h.cc, dSign]
  norm_num

/-- **The facts of a point on secp256k1's field** whose record's stored flags stay above its widths
and whose widths are at least two. -/
theorem iqPoint_field {v : String → Nat} (h : IqField v)
    (fl : ∀ j < v "gG", gcdD (v "nb") (v "gPad") (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ v "gM")
    (wd : ∀ k ≤ 3 * v "gG", 2 ≤ gcdD (v "nb") (v "gPad") k) : IqPoint v := by
  refine ⟨fl, wd, iqField_dig h, fun i ↦ ?_, ?_⟩
  · rcases i with _ | _ | _ | _ | _ | i <;> simp [iqTc, h.d0, h.d1, h.d2, h.d3, h.d4, h.nb]
  · rw [h.nb, h.tauz, h.cc]; exact topAll_secp

/-- **The facts of the point at secp256k1**, decided. -/
theorem iqPoint_secp {v : String → Nat} (h : IqSecp v) : IqPoint v :=
  iqPoint_field h.toIqField (by rw [h.nb, h.gPad, h.gG, h.gM]; exact gcdD_secp_fl)
    (by rw [h.nb, h.gPad, h.gG]; exact gcdD_secp_wd)

/-- The tables and masks of window `m + 1` at the address `a` are reduced, the third table is three
times the first, and the two masks are opposite. -/
structure IqTabs (aenv : ArrEnv) (v : String → Nat) (m a : Nat) : Prop where
  tx : iqTx aenv v m a < iqP v
  ty : iqTy aenv v m a < iqP v
  t3 : iqT3 aenv v m a < iqP v
  rp : maskVal aenv 0 m < iqP v
  rn : maskVal aenv 1 m < iqP v
  t3x : (iqT3 aenv v m a : ZMod (iqP v)) = 3 * iqTx aenv v m a
  neg : (maskVal aenv 1 m : ZMod (iqP v)) = -maskVal aenv 0 m

set_option maxHeartbeats 4000000 in
/-- **A word with a window's start data**: its registers are `x` and `y` over itself, it is clear
on the GCD's registers, its flag is set, its window holds the address, and its other quantum
wires are the data's. -/
theorem iqT_facts (v : String → Nat) {a x y : Nat} (A : IqAdm v) (hxn : x < 2 ^ v "nb")
    (hyn : y < 2 ^ v "nb") (ha : a < 2 ^ v "wWin") {B : Word}
    (hT : ∀ w < iqQ v, B w = iqW v (ptData v x y) a w) :
    B = stW (v "nb") (v "gM") x y 0 0 B ∧ BaseClean (v "nb") (v "gM") B ∧
      B (3 * v "nb" + 9 + 2 * v "gM" + 2 * v "w0") = true ∧
      regVal (3 * v "nb" + 9 + 2 * v "gM") (v "wWin") B = a ∧
      ∀ w, ¬ (iqXw v ≤ w ∧ w < iqXw v + v "w0") → w < iqQ v →
        B w = (ptData v x y).testBit w := by
  have hnb := A.nb4; have hmK := A.mKap; have hww := A.ww; have hw2 := A.w2
  have hctlQ : 2 * (v "nb" + 1) ≤ iqCtl v := by simp only [iqCtl, iqXw]; omega
  have hd : ∀ w, ¬ (iqXw v ≤ w ∧ w < iqXw v + v "w0") → w < iqQ v →
      B w = (ptData v x y).testBit w := fun w h1 h2 ↦ by
    rw [hT w h2]; unfold iqW; rw [ite_eq_right h1, ite_eq_left h2]
  have hdb := ptData_testBit v (by omega : x < 2 ^ (v "nb" + 1))
    (by omega : y < 2 ^ (v "nb" + 1)) hctlQ
  have hb : ∀ {z D q : Nat}, z < 2 ^ D → D ≤ q → z.testBit q = false := fun hz hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))
  refine ⟨?_, fun w hw ↦ ?_, ?_, ?_, hd⟩
  · unfold stW
    symm
    rw [seg_self (b := v "nb" + 1 + v "gM") (n := v "nb") (a := (0 : Nat).testBit) (f := B)
        (fun i hi ↦ by
          rw [hd _ (by simp only [iqXw]; omega) (by simp only [iqQ]; omega), hdb,
            ite_eq_right (by omega), ite_eq_right (by omega),
            decide_eq_false (by simp only [iqCtl, iqXw]; omega)];
          simp),
      seg_self (b := 2 * v "nb" + 9 + 2 * v "gM") (n := v "nb") (a := (0 : Nat).testBit) (f := B)
        (fun i hi ↦ by
          rw [hd _ (by simp only [iqXw]; omega) (by simp only [iqQ]; omega), hdb,
            ite_eq_right (by omega), ite_eq_right (by omega),
            decide_eq_false (by simp only [iqCtl, iqXw]; omega)];
          simp),
      seg_self (b := 0) (n := v "nb" + 1) (a := y.testBit) (f := B)
        (fun i hi ↦ by
          rw [hd _ (by simp only [iqXw]; omega) (by simp only [iqQ]; omega), hdb, ite_eq_left (by omega),
            Nat.zero_add]),
      seg_self (b := v "nb" + 1) (n := v "nb") (a := x.testBit) (f := B)
        (fun i hi ↦ by
          rw [hd _ (by simp only [iqXw]; omega) (by simp only [iqQ]; omega), hdb, ite_eq_right (by omega),
            ite_eq_left (by omega), show v "nb" + 1 + i - (v "nb" + 1) = i by omega])]
  · rw [hd _ (by simp only [iqXw]; omega) (by simp only [iqQ]; omega), hdb, ite_eq_right (by omega)]
    split_ifs with h
    · exact hb hxn (by omega)
    · exact decide_eq_false (by simp only [iqCtl, iqXw]; omega)
  · rw [hd _ (by simp only [iqXw]; omega) (by simp only [iqQ]; omega), hdb, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp [iqCtl, iqXw]
  · rw [regVal_eq_mod (a := a) (fun i hi ↦ by
      rw [hT _ (by simp only [iqQ]; omega)]; unfold iqW
      rw [ite_eq_left (by simp only [iqXw]; omega)]
      congr 1; simp only [iqXw]; omega), Nat.mod_eq_of_lt ha]

set_option maxHeartbeats 16000000 in
/-- **Window `m + 1` computes exactly when its integer run is exact**: from a point `(x, y)` in
reduced coordinates whose `x` is not the entry's, the model's step is the reduced affine sum with
the entry. -/
theorem iq_addExact (aenv : ArrEnv) (v : String → Nat) (m a x y : Nat) [hP : Fact (iqP v).Prime]
    (A : IqAdm v) (P : IqPoint v) (T : IqTabs aenv v m a) (ha : a < 2 ^ v "wWin")
    (hx : x < iqP v) (hy : y < iqP v) (hne : (x : ZMod (iqP v)) ≠ iqTx aenv v m a)
    (hok : IqAddInt aenv v m a x y) : AddExact aenv v m a (ptData v x y) := by
  haveI : Fact (2 ^ v "nb" - v "cc").Prime := hP
  have hnb := A.nb4; have hmK := A.mKap; have hkap := A.kapHalf; have hww := A.ww
  have hw2 := A.w2; have hcc := A.cc1; have hck := A.cck
  have hP0 : 0 < iqP v := hP.out.pos
  have hcc2 : v "cc" < 2 ^ v "nb" := by unfold iqP at hP0; omega
  have hkk : v "cc" ≤ 2 ^ v "kappa" := by omega
  have hxn : x < 2 ^ v "nb" := by unfold iqP at hx; omega
  have hyn : y < 2 ^ v "nb" := by unfold iqP at hy; omega
  refine ⟨x, y, hx, hy, rfl, hne, ?_⟩
  generalize hBd : iqW v (ptData v x y) a = B
  have hctlQ : 2 * (v "nb" + 1) ≤ iqCtl v := by simp only [iqCtl, iqXw]; omega
  have hdb := ptData_testBit v (by omega : x < 2 ^ (v "nb" + 1))
    (by omega : y < 2 ^ (v "nb" + 1)) hctlQ
  have hb : ∀ {z D q : Nat}, z < 2 ^ D → D ≤ q → z.testBit q = false := fun hz hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))
  obtain ⟨hB0, hBc, hctl, hreg, hd⟩ :=
    iqT_facts v A hxn hyn ha (B := B) (fun w _ ↦ by rw [← hBd])
  have hw := aff_word aenv falseTape (nb := v "nb") (gM := v "gM") (w0 := v "w0")
    (wWin := v "wWin") (kap := v "kappa") (del := v "delta") (tau := v "tauz") (rho := v "rho")
    (K := v "cc") (gPad := v "gPad") (gTr := v "gTr") (gG := v "gG") (gFix := v "gFix")
    (gwid := v "gwid") (hwid := v "hwid") (bRec := v "bRec") (bRpl := v "bRpl") (bSq := v "bSq")
    (vw := v "nb" + 2) (zw := iqZw v) (wi := m) (tOff := 2 ^ v "w0" + m * 2 ^ v "wWin")
    (sg := iqSg v) (t := iqTc v) (c1 := .skip) (c2 := .skip) (c3 := .skip) (c4 := .skip)
    (c5 := .skip) (c6 := .skip) (c7 := .skip) (c8 := .skip) (c9 := .skip) (c10 := .skip)
    (c11 := .skip) (c12 := .skip) (c13 := .skip) (c14 := .skip) (c15 := .skip) (c16 := .skip)
    (c17 := .skip) (c18 := .skip) (c19 := .skip) (c20 := .skip) (c21 := .skip) (c22 := .skip)
    (c23 := .skip) (x := x) (y := y) (B := B) (by omega) (by omega) (by omega) hcc
    (le_of_lt hcc2) hkk A.gG2 P.fl P.wd hBc hctl hx hy
    (by rw [hreg, Nat.add_zero]; exact T.tx) (by rw [hreg, Nat.add_zero]; exact T.ty)
    (by rw [hreg, Nat.add_zero]; exact T.t3) T.rp T.rn (by rw [hreg, Nat.add_zero]; exact hne)
    (by rw [hreg, Nat.add_zero]; exact hok)
  rw [hreg] at hw
  simp only [Nat.add_zero] at hw
  have hsum := affOut_sum (gPad := v "gPad") (gTr := v "gTr") (gG := v "gG") (gFix := v "gFix")
    (kap := v "kappa") (tau := v "tauz") (gw := v "gwid") (hw := v "hwid") (rr := v "rho")
    (by omega) (le_of_lt hcc2) hkk (by have := A.even; omega) P.sh P.dig P.top hx hy T.tx T.ty
    T.t3 T.rp T.rn hne T.t3x T.neg hok
  rw [hsum] at hw
  -- the chain's word
  have e : stepsT (iqS aenv falseTape v m) B = stW (v "nb") (v "gM")
      (affSum (iqP v) x y (iqTx aenv v m a) (iqTy aenv v m a)).1
      (affSum (iqP v) x y (iqTx aenv v m a) (iqTy aenv v m a)).2 0 0 B := by
    conv_lhs => rw [hB0]
    exact hw
  haveI : NeZero (iqP v) := ⟨by omega⟩
  have hval : ∀ z : ZMod (iqP v), z.val < 2 ^ v "nb" := fun z ↦
    lt_of_lt_of_le (ZMod.val_lt z) (by unfold iqP; omega)
  have hXl : (affSum (iqP v) x y (iqTx aenv v m a) (iqTy aenv v m a)).1 < 2 ^ v "nb" := by
    simp only [affSum]; exact hval _
  have hYl : (affSum (iqP v) x y (iqTx aenv v m a) (iqTy aenv v m a)).2 < 2 ^ v "nb" := by
    simp only [affSum]; exact hval _
  unfold addNx
  rw [hBd, e]
  generalize (affSum (iqP v) x y (iqTx aenv v m a) (iqTy aenv v m a)).1 = X at hXl ⊢
  generalize (affSum (iqP v) x y (iqTx aenv v m a) (iqTy aenv v m a)).2 = Y at hYl ⊢
  have hPd : ptData v X Y < 2 ^ iqQ v := by
    unfold ptData
    have h1 : 2 ^ (v "nb" + 1) * X + Y < 2 ^ (2 * (v "nb" + 1)) := by
      have : 2 ^ (2 * (v "nb" + 1)) = 2 ^ (v "nb" + 1) * 2 ^ (v "nb" + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have : X + 1 ≤ 2 ^ (v "nb" + 1) := by rw [pow_succ]; omega
      have : Y < 2 ^ (v "nb" + 1) := by rw [pow_succ]; omega
      nlinarith
    have h2 : 2 ^ (2 * (v "nb" + 1)) ≤ 2 ^ iqCtl v := Nat.pow_le_pow_right (by norm_num) hctlQ
    have h3 : 2 ^ iqQ v = 2 * 2 ^ iqCtl v := by
      rw [← pow_succ']; simp only [iqQ, iqCtl, iqXw]; congr 1; omega
    omega
  have hdb' := ptData_testBit v (by omega : X < 2 ^ (v "nb" + 1))
    (by omega : Y < 2 ^ (v "nb" + 1)) hctlQ
  rw [regVal_eq_mod (a := ptData v X Y) (fun i hi ↦ ?_), Nat.mod_eq_of_lt hPd]
  rw [hdb' i, Nat.zero_add]
  have hQ : iqQ v = 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" := rfl
  have hC : iqCtl v = 3 * v "nb" + 9 + 2 * v "gM" + 2 * v "w0" := rfl
  by_cases hwa : iqWin v i ∨ (iqAnc v ≤ i ∧ i < iqAnc v + (v "wWin" - 1))
  · rw [ite_eq_left hwa]
    simp only [iqWin, iqAnc, iqXw] at hwa
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact (decide_eq_false (by omega)).symm
  · rw [ite_eq_right hwa]
    simp only [iqWin, iqAnc, iqXw] at hwa
    by_cases h1 : i < v "nb" + 1
    · rw [ite_eq_left h1]
      unfold stW
      rw [seg_out (by omega), seg_in (b := 0) (n := v "nb" + 1) (by omega) (by omega),
        Nat.sub_zero]
    · rw [ite_eq_right h1]
      by_cases h2 : i < 2 * (v "nb" + 1)
      · rw [ite_eq_left h2]
        by_cases h3 : i < 2 * v "nb" + 1
        · unfold stW
          rw [seg_in (by omega) (by omega)]
        · rw [stW_off _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
            hd i (by simp only [iqXw]; omega) hi, hdb, ite_eq_right h1, ite_eq_left h2,
            show i - (v "nb" + 1) = v "nb" by omega, hb hxn (le_refl _), hb hXl (le_refl _)]
      · rw [ite_eq_right h2]
        by_cases h4 : (2 * v "nb" + 9 + 2 * v "gM" ≤ i ∧ i < 3 * v "nb" + 9 + 2 * v "gM") ∨
            (v "nb" + 1 + v "gM" ≤ i ∧ i < 2 * v "nb" + 1 + v "gM")
        · have hz : stW (v "nb") (v "gM") X Y 0 0 B i = false := by
            unfold stW
            rcases h4 with h4 | h4
            · rw [seg_out (by omega), seg_out (by omega), seg_in h4.1 (by omega)]; simp
            · rw [seg_out (by omega), seg_out (by omega), seg_out (by omega),
                seg_in h4.1 (by omega)]
              simp
          rw [hz]
          exact (decide_eq_false (by omega)).symm
        · rw [stW_off _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
            hd i (by simp only [iqXw]; omega) hi, hdb, ite_eq_right h1, ite_eq_right h2]

#verify_clean aff_word
#verify_clean affOut_sum
#verify_clean iq_addExact
#verify_clean iqPoint_secp

end FormalRV.Audit.IonQ.Compilation.Exact
