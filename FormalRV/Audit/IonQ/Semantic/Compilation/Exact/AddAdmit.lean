import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdSign
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.AddValue

/-!
# The model's admission of a point addition, from integers

The model admits window `m + 1`'s data when its chain meets its parts' conditions for no sign,
holds the entries where it clears, keeps the window and leaves the rest clear (`AddOk`), and
computes the reduced affine sum (`AddExact`, read in `AddValue`).  This module reads `AddOk` the
same way: from the integer run being exact (`AffIntOk`) and leaving no sign (`AffSignOk`: each
wrap addition's truncated comparison is its carry).

* `gcdDivP_stW`, `gcdMulP_stW`: the record's condition and the replays', on the registers.
* `AffSignOk`, **`aff_ok`**: the chain's parts' conditions and its clearings' entries.
* `IqAddSign`, **`iq_addOk`**: the model's `AddOk`; **`iq_admit`**: with `AddValue.iq_addExact`,
  the model's admission of window `m + 1` at every reduced point whose `x` is not the entry's.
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

set_option maxHeartbeats 4000000 in
/-- **The recorded division leaves no sign on the registers**: the record's condition and the
division's, from the integer record's fit and the division's steps. -/
theorem gcdDivP_stW {nb pad tr kap del tau nFix K gM nG x y : Nat} {c : ZMod (2 ^ nb - K)}
    (tape : Nat → Bool) (hg : nb + 2 ≤ gM)
    (hfl : ∀ j < nG, gcdD nb pad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ gM)
    (hn : 1 ≤ nb) (hk : kap ≤ nb) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ nb) (hnG : 1 ≤ nG)
    (hD : ∀ k ≤ 3 * nG, 2 ≤ gcdD nb pad k) (hx : x < 2 ^ nb) (hy : y < 2 ^ nb - K)
    (hc : c * x = y) (hR : RecExact nb pad tr K nG x)
    (hdv : DivExact nb kap tau nFix K (recA nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K)))
      (recM nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K))) y (3 * nG))
    (hsg : DivSign nb kap del tau nFix K (recA nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K)))
      (recM nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K))) y (3 * nG))
    {B : Word} (hB : BaseClean nb gM B) :
    recOk nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM) (stW nb gM x y 0 0 B) ∧
    (gcdDivPart tape nb kap del tau nFix K gM nG (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
        (2 * nb + 9 + 2 * gM) 0).P
      (gcdRecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
        (stW nb gM x y 0 0 B)) := by
  have L := gcdLay_aff (pad := pad) hg hfl
  have hs := recStart_stW (y := y) (by omega) hx hB
  obtain ⟨hfit, hnw, hend⟩ := hR
  have hK1 : 1 ≤ K := by omega
  have hp : (2 ^ nb - K) % 2 = 1 := by
    have : 2 ^ nb % 2 = 0 := by
      rw [show nb = (nb - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  refine ⟨recOk_of L.rl hK1 hK hx hfit hs, ?_⟩
  have hu0z : ((2 ^ nb - K : ℕ) : ZMod (2 ^ nb - K)) = 0 := ZMod.natCast_self _
  have hw0z : ((2 * x + (2 ^ nb - K) : ℕ) : ZMod (2 ^ nb - K)) = 2 * x := by
    push_cast; rw [hu0z, add_zero]
  obtain ⟨F1, -, -, F4, F5⟩ := gcdRecordW_done (tr := tr) L.rl hK1 hK hx
    (by have := hD (3 * nG) le_rfl; omega) hfit hend hs
  generalize hRd : gcdRecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
    (stW nb gM x y 0 0 B) = R at F1 F4 F5
  have hRab : abW nb (2 * nb + 9 + 2 * gM) 0 0 y R = R := by
    unfold abW
    rw [seg_self (b := 2 * nb + 9 + 2 * gM) (n := nb) (a := (0 : Nat).testBit) (f := R)
        (fun i hi ↦ by
          rw [F5 _ (by omega) (by omega) (by omega)]
          unfold stW
          rw [seg_out (by omega), seg_out (by omega), seg_at hi]),
      seg_self (b := 0) (n := nb + 1) (a := y.testBit) (f := R)
        (fun i hi ↦ by
          rw [F5 _ (by omega) (by omega) (by omega)]
          unfold stW
          rw [seg_out (by omega), seg_at hi])]
  have hz := divAB_zmod (tau := tau) (nFix := nFix) hn hk hKo hK (by omega) (by omega) hu0z hw0z
    hy hc hfit hnw hdv
  rw [← hRab]
  exact gcdDiv_P tape L.rl L.pl hnG F4 F1 (by omega)
    (fun k h1 h2 ↦ ⟨by have := (hz k h1 h2).2.2.1; omega, by have := (hz k h1 h2).2.2.2; omega⟩)
    hsg

set_option maxHeartbeats 4000000 in
/-- **The recorded multiplication leaves no sign on the registers.** -/
theorem gcdMulP_stW {nb pad tr kap del tau nFix K gM nG x y : Nat}
    (tape : Nat → Bool) (hg : nb + 2 ≤ gM)
    (hfl : ∀ j < nG, gcdD nb pad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ gM)
    (hn : 1 ≤ nb) (hk : kap ≤ nb) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ nb) (hnG : 2 ≤ nG)
    (hD : ∀ k ≤ 3 * nG, 2 ≤ gcdD nb pad k) (hx : x < 2 ^ nb) (hy : y < 2 ^ nb - K)
    (hR : RecExact nb pad tr K nG x)
    (hml : MulExact nb kap tau nFix K (recA nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K)))
      (recM nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K))) y (3 * nG))
    (hsg : MulSign nb kap del tau nFix K (recA nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K)))
      (recM nb pad tr (2 ^ nb - K) (2 * x + (2 ^ nb - K))) y (3 * nG))
    {B : Word} (hB : BaseClean nb gM B) :
    recOk nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM) (stW nb gM x y 0 0 B) ∧
    (gcdMulPart tape nb kap del tau nFix K gM nG (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
        (2 * nb + 9 + 2 * gM) 0).P
      (gcdRecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
        (stW nb gM x y 0 0 B)) := by
  have L := gcdLay_aff (pad := pad) hg hfl
  have hs := recStart_stW (y := y) (by omega) hx hB
  obtain ⟨hfit, hnw, hend⟩ := hR
  have hK1 : 1 ≤ K := by omega
  have hp : (2 ^ nb - K) % 2 = 1 := by
    have : 2 ^ nb % 2 = 0 := by
      rw [show nb = (nb - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    omega
  refine ⟨recOk_of L.rl hK1 hK hx hfit hs, ?_⟩
  obtain ⟨F1, -, -, F4, F5⟩ := gcdRecordW_done (tr := tr) L.rl hK1 hK hx
    (by have := hD (3 * nG) le_rfl; omega) hfit hend hs
  generalize hRd : gcdRecordW nb pad tr gM nG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
    (stW nb gM x y 0 0 B) = R at F1 F4 F5
  have hRab : abW nb (2 * nb + 9 + 2 * gM) 0 0 y R = R := by
    unfold abW
    rw [seg_self (b := 2 * nb + 9 + 2 * gM) (n := nb) (a := (0 : Nat).testBit) (f := R)
        (fun i hi ↦ by
          rw [F5 _ (by omega) (by omega) (by omega)]
          unfold stW
          rw [seg_out (by omega), seg_out (by omega), seg_at hi]),
      seg_self (b := 0) (n := nb + 1) (a := y.testBit) (f := R)
        (fun i hi ↦ by
          rw [F5 _ (by omega) (by omega) (by omega)]
          unfold stW
          rw [seg_out (by omega), seg_at hi])]
  have hz := mulAB_zmod (tau := tau) (nFix := nFix) hn hk hKo hK (by omega) (by omega) hy hfit
    hnw hend hml
  rw [← hRab]
  exact gcdMul_P tape L.rl L.pl hnG F4 F1
    (fun d hd ↦ ⟨by have := (hz d (by omega)).2.2.1; omega,
      by have := (hz d (by omega)).2.2.2; omega⟩) hsg

/-! ## The chain's conditions on the registers -/

/-- **When the point addition's integer run leaves no sign**: each wrap addition's truncated
comparison is its carry, in the modular operations, the masks, the square-subtract and the two
replays. -/
def AffSignOk (nb kap del tau K gPad gTr gG gFix gw hw rr : Nat) (sg t : Nat → Nat)
    (x y tx ty t3 r rn : Nat) : Prop :=
  wrapOk nb kap del 0 K tx (complVal nb kap K x) ∧
    wrapOk nb kap del 0 K ty (complVal nb kap K y) ∧
    DivSign nb kap del tau gFix K
      (recA nb gPad gTr (2 ^ nb - K) (2 * Run.subVal nb kap K tx x + (2 ^ nb - K)))
      (recM nb gPad gTr (2 ^ nb - K) (2 * Run.subVal nb kap K tx x + (2 ^ nb - K)))
      (Run.subVal nb kap K ty y) (3 * gG) ∧
    wrapOk nb kap del 0 K r (Run.subVal nb kap K tx x) ∧
    wrapOk nb kap del 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x)) ∧
    squareSubOk sg t nb kap del K gw hw rr (affL nb kap K x y tx ty)
      (wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x))) ∧
    wrapOk nb kap del 0 K rn (squareSubVal sg t nb kap K gw hw rr (affL nb kap K x y tx ty)
      (wrapVal nb kap 0 K t3 (wrapVal nb kap 0 K r (Run.subVal nb kap K tx x)))) ∧
    MulSign nb kap del tau gFix K
      (recA nb gPad gTr (2 ^ nb - K)
        (2 * affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn + (2 ^ nb - K)))
      (recM nb gPad gTr (2 ^ nb - K)
        (2 * affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn + (2 ^ nb - K)))
      (affL nb kap K x y tx ty) (3 * gG) ∧
    wrapOk nb kap del 0 K ty (complVal nb kap K (affY2 nb kap K gw hw rr sg t x y tx ty t3 r rn)) ∧
    wrapOk nb kap del 0 K tx (complVal nb kap K (affX5 nb kap K gw hw rr sg t x y tx ty t3 r rn))

set_option maxHeartbeats 40000000 in
/-- **The point addition's chain meets its conditions on the registers**: its parts' conditions
for no sign and its clearings' entries hold, when the integer run is exact and leaves no sign,
over a word clear on the GCD's, the square-subtract's and the lookups' scratch. -/
theorem aff_ok (ae : ArrEnv) (tape : Nat → Bool) {nb gM w0 wWin kap del tau rho K gPad gTr gG
    gFix gwid hwid bRec bRpl bSq zw wi tOff cx : Nat} {sg t : Nat → Nat}
    {x y : Nat} {B : Word} [Fact (2 ^ nb - K).Prime]
    (hg : nb + 4 ≤ gM) (hn : 1 ≤ nb) (hk : kap ≤ nb) (hKo : K % 2 = 1) (hK : K ≤ 2 ^ nb)
    (hKk : K ≤ 2 ^ kap) (hnG : 2 ≤ gG)
    (hfl : ∀ j < gG, gcdD nb gPad (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ gM)
    (hD : ∀ k ≤ 3 * gG, 2 ≤ gcdD nb gPad k)
    (hz1 : nb + 4 + zw ≤ gM) (hz2 : nb + gwid ≤ gM) (hz3 : hwid ≤ nb)
    (hB : BaseClean nb gM B) (hctl : B (3 * nb + 9 + 2 * gM + 2 * w0) = true)
    (hanc : ∀ i < wWin, B (3 * nb + 9 + 2 * gM + w0 + i) = false)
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
      (maskVal ae 0 wi) (maskVal ae 1 wi))
    (hsg : AffSignOk nb kap del tau K gPad gTr gG gFix gwid hwid rho sg t x y
      (tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
      (tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
      (tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
      (maskVal ae 0 wi) (maskVal ae 1 wi)) :
    stepsP (affSteps ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl
      bSq (nb + 2) zw wi tOff sg t .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip
      .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip)
      (stW nb gM x y 0 0 B) ∧
    stepsHold true (affEnt cx nb
        (tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B))
        (tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B)))
      (affSteps ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl
      bSq (nb + 2) zw wi tOff sg t .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip
      .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip) cx
      (stW nb gM x y 0 0 B) := by
  have hp1 : 2 ^ nb - K ≤ 2 ^ nb := Nat.sub_le _ _
  have hp0 : 0 < 2 ^ nb - K := (Fact.out : (2 ^ nb - K).Prime).pos
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hok
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hsg
  unfold affY2 affX5 affL at *
  simp only [affSteps, stepsP, stepsHold, lookPart, subAtPart, maskPart, addAtPart, sqSubPart,
    recPart, unrecPart, Part.inSlot, Run.negPart]
  rw [lookX_both (by omega) _ _ _ _ _ _ _ _ hctl (by omega) (by omega) (le_refl _)]
  generalize hTx : tableOf ae "Tx" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) = Tx at *
  generalize hTy : tableOf ae "Ty" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) = Ty at *
  generalize hT3 : tableOf ae "T3" (tOff + 0 + regVal (3 * nb + 9 + 2 * gM) wWin B) = T3 at *
  generalize hR : maskVal ae 0 wi = r at *
  generalize hRn : maskVal ae 1 wi = rn at *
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
  have ex1 : (x1 : ZMod (2 ^ nb - K)) = x - Tx := by
    rw [← hx1, subVal_mod hKk htx hx h1, ZMod.natCast_mod, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self]; ring
  have hx10 : (x1 : ZMod (2 ^ nb - K)) ≠ 0 := by
    rw [ex1]; exact sub_ne_zero.mpr hne
  have hc : ((y1 : ZMod (2 ^ nb - K)) * (x1 : ZMod (2 ^ nb - K))⁻¹) * x1 = y1 := by
    rw [mul_assoc, inv_mul_cancel₀ hx10, mul_one]
  have hdP := gcdDivP_stW (del := del) tape (by omega) hfl hn hk hKo hK (by omega) hD (by omega)
    by1 hc h3 h4 s3 hB
  rw [gcdDiv_stW tape (by omega) hfl hn hk hKo hK (by omega) hD (by omega) by1 hc h3 h4 hB]
  generalize hl : ((y1 : ZMod (2 ^ nb - K)) * (x1 : ZMod (2 ^ nb - K))⁻¹).val = l at *
  have bl : l < 2 ^ nb - K := by rw [← hl]; exact ZMod.val_lt _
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
  have hmP := gcdMulP_stW (del := del) tape (by omega) hfl hn hk hKo hK hnG hD (by omega) bl
    h10 h11 s8 hB
  rw [gcdMul_stW tape (by omega) hfl hn hk hKo hK hnG hD (by omega) bl h10 h11 hB]
  generalize hy2 : ((x5 : ZMod (2 ^ nb - K)) * l).val = y2 at *
  have by2 : y2 < 2 ^ nb - K := by rw [← hy2]; exact ZMod.val_lt _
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
    Nat.mod_eq_of_lt (show Run.subVal nb kap K Tx x5 < 2 ^ nb by omega), clrX_tx (by omega)]
  -- the registers' bits and values
  have btx : ∀ {x y tx ty : Nat} {i : Nat}, i < nb →
      stW nb gM x y tx ty B (2 * nb + 9 + 2 * gM + i) = tx.testBit i := fun hi ↦ by
    unfold stW; rw [seg_out (by omega), seg_out (by omega), seg_at hi]
  have bty : ∀ {x y tx ty : Nat} {i : Nat}, i < nb →
      stW nb gM x y tx ty B (nb + 1 + gM + i) = ty.testBit i := fun hi ↦ by
    unfold stW; rw [seg_out (by omega), seg_out (by omega), seg_out (by omega), seg_at hi]
  have boff : ∀ {x y tx ty : Nat} {w : Nat}, (w < nb + 1 ∨ 2 * nb + 1 ≤ w) → nb + 1 ≤ w →
      (w < 2 * nb + 9 + 2 * gM ∨ 3 * nb + 9 + 2 * gM ≤ w) →
      (w < nb + 1 + gM ∨ 2 * nb + 1 + gM ≤ w) → stW nb gM x y tx ty B w = B w :=
    fun h1 h0 h2 h3 ↦ stW_off _ _ _ _ _ h1 h0 h2 h3
  have hanc' : ∀ {x y tx ty : Nat}, ∀ i < wWin,
      stW nb gM x y tx ty B (3 * nb + 9 + 2 * gM + w0 + i) = false := fun i hi ↦ by
    rw [boff (by omega) (by omega) (by omega) (by omega)]; exact hanc i hi
  have m1 : ∀ {v : Nat}, v < 2 ^ nb - K → v % 2 ^ nb = v := fun h ↦ Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨hanc', ?_, ?_, hdP.1, hdP.2, trivial, ⟨fun i hi ↦ ?_, ?_⟩, hanc', ?_,
    ⟨fun j hj ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩,
    ⟨fun i hi ↦ ?_, ?_⟩, hmP.1, hmP.2, trivial, hanc', ?_, ?_, trivial, trivial⟩,
    fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, trivial⟩
  · rw [stW_rtx (by omega), stW_rx, m1 htx, m1 hx]; exact s1
  · rw [stW_rty (by omega), stW_ry', m1 hty, m1 hy]; exact s2
  · rw [btx hi]; simp
  · rw [stW_rx, m1 bx1]; exact s4
  · rw [stW_rtx (by omega), stW_rx, m1 ht3, m1 bx2]; exact s5
  · rw [boff (by omega) (by omega) (by omega) (by omega)]; exact hB _ (Or.inr ⟨by omega, by omega⟩)
  · by_cases h : i < nb
    · rw [bty h]; simp
    · rw [boff (by omega) (by omega) (by omega) (by omega)]
      exact hB _ (Or.inr ⟨by omega, by omega⟩)
  · rw [boff (by omega) (by omega) (by omega) (by omega)]; exact hB _ (Or.inr ⟨by omega, by omega⟩)
  · rw [boff (by omega) (by omega) (by omega) (by omega)]; exact hB _ (Or.inl ⟨by omega, by omega⟩)
  · rw [btx (by omega)]; simp
  · rw [stW_ry, stW_rx, Nat.mod_eq_of_lt (show l < 2 ^ (nb + 1) by rw [pow_succ]; omega),
      m1 bx3]
    exact s6
  · rw [btx hi]; simp
  · rw [stW_rx, m1 h8]; exact s7
  · rw [stW_rty (by omega), stW_ry', m1 hty, m1 by2]; exact s9
  · rw [stW_rtx (by omega), stW_rx, m1 htx, m1 bx5]; exact s10
  · rw [btx hm]; unfold affEnt; rw [ite_eq_left rfl]; simp
  · rw [bty hm]; unfold affEnt; rw [ite_eq_right (by omega), ite_eq_left rfl]; simp
  · rw [btx hm]; unfold affEnt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
  · rw [btx hm]; unfold affEnt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
  · rw [bty hm]; unfold affEnt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-! ## The model's admission -/

/-- **When window `m + 1`'s integer run leaves no sign** at the point `(x, y)` and the address
`a`. -/
def IqAddSign (aenv : ArrEnv) (v : String → Nat) (m a x y : Nat) : Prop :=
  AffSignOk (v "nb") (v "kappa") (v "delta") (v "tauz") (v "cc") (v "gPad") (v "gTr") (v "gG")
    (v "gFix") (v "gwid") (v "hwid") (v "rho") (iqSg v) (iqTc v) x y (iqTx aenv v m a)
    (iqTy aenv v m a) (iqT3 aenv v m a) (maskVal aenv 0 m) (maskVal aenv 1 m)

set_option maxHeartbeats 40000000 in
/-- **Window `m + 1` admits its data when its integer run is exact and leaves no sign**: on every
word with the data of a reduced point whose `x` is not the entry's, the chain meets its parts'
conditions, holds the entries where it clears, keeps the window, and leaves the ancillas and
every wire off the registers clear. -/
theorem iq_addOk (aenv : ArrEnv) (v : String → Nat) (dim m a x y : Nat)
    [hP : Fact (iqP v).Prime] (A : IqAdm v) (P : IqPoint v) (T : IqTabs aenv v m a)
    (ha : a < 2 ^ v "wWin") (hx : x < iqP v) (hy : y < iqP v)
    (hne : (x : ZMod (iqP v)) ≠ iqTx aenv v m a) (hok : IqAddInt aenv v m a x y)
    (hsg : IqAddSign aenv v m a x y) : AddOk aenv v dim m a (ptData v x y) := by
  haveI : Fact (2 ^ v "nb" - v "cc").Prime := hP
  have hnb := A.nb4; have hmK := A.mKap; have hkap := A.kapHalf; have hww := A.ww
  have hw2 := A.w2; have hcc := A.cc1; have hck := A.cck; have hmR := A.mRho
  have hmGw := A.mGw; have hmG := A.mG; have hgw := A.gw; have hgwF := A.gwFit
  have hP0 : 0 < iqP v := hP.out.pos
  have hcc2 : v "cc" < 2 ^ v "nb" := by unfold iqP at hP0; omega
  have hkk : v "cc" ≤ 2 ^ v "kappa" := by omega
  have hxn : x < 2 ^ v "nb" := by unfold iqP at hx; omega
  have hyn : y < 2 ^ v "nb" := by unfold iqP at hy; omega
  have hzw : v "nb" + 4 + iqZw v ≤ v "gM" := by
    unfold iqZw; simp only [Nat.max_def]; split_ifs <;> omega
  have hctlQ : 2 * (v "nb" + 1) ≤ iqCtl v := by simp only [iqCtl, iqXw]; omega
  have hdb := ptData_testBit v (by omega : x < 2 ^ (v "nb" + 1))
    (by omega : y < 2 ^ (v "nb" + 1)) hctlQ
  intro W hW
  obtain ⟨hB0, hBc, hctl, hreg, hd⟩ := iqT_facts v A hxn hyn ha (B := W)
    (fun w hw ↦ hW w (Or.inl hw))
  have hanc : ∀ i < v "wWin", W (3 * v "nb" + 9 + 2 * v "gM" + v "w0" + i) = false := by
    intro i hi
    rw [hd _ (by simp only [iqXw]; omega) (by simp only [iqQ]; omega), hdb, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact decide_eq_false (by simp only [iqCtl, iqXw]; omega)
  have hw := aff_word aenv falseTape (nb := v "nb") (gM := v "gM") (w0 := v "w0")
    (wWin := v "wWin") (kap := v "kappa") (del := v "delta") (tau := v "tauz") (rho := v "rho")
    (K := v "cc") (gPad := v "gPad") (gTr := v "gTr") (gG := v "gG") (gFix := v "gFix")
    (gwid := v "gwid") (hwid := v "hwid") (bRec := v "bRec") (bRpl := v "bRpl") (bSq := v "bSq")
    (vw := v "nb" + 2) (zw := iqZw v) (wi := m) (tOff := 2 ^ v "w0" + m * 2 ^ v "wWin")
    (sg := iqSg v) (t := iqTc v) (c1 := .skip) (c2 := .skip) (c3 := .skip) (c4 := .skip)
    (c5 := .skip) (c6 := .skip) (c7 := .skip) (c8 := .skip) (c9 := .skip) (c10 := .skip)
    (c11 := .skip) (c12 := .skip) (c13 := .skip) (c14 := .skip) (c15 := .skip) (c16 := .skip)
    (c17 := .skip) (c18 := .skip) (c19 := .skip) (c20 := .skip) (c21 := .skip) (c22 := .skip)
    (c23 := .skip) (x := x) (y := y) (B := W) (by omega) (by omega) (by omega) hcc
    (le_of_lt hcc2) hkk A.gG2 P.fl P.wd hBc hctl hx hy
    (by rw [hreg, Nat.add_zero]; exact T.tx) (by rw [hreg, Nat.add_zero]; exact T.ty)
    (by rw [hreg, Nat.add_zero]; exact T.t3) T.rp T.rn (by rw [hreg, Nat.add_zero]; exact hne)
    (by rw [hreg, Nat.add_zero]; exact hok)
  have hk := aff_ok aenv falseTape (nb := v "nb") (gM := v "gM") (w0 := v "w0")
    (wWin := v "wWin") (kap := v "kappa") (del := v "delta") (tau := v "tauz") (rho := v "rho")
    (K := v "cc") (gPad := v "gPad") (gTr := v "gTr") (gG := v "gG") (gFix := v "gFix")
    (gwid := v "gwid") (hwid := v "hwid") (bRec := v "bRec") (bRpl := v "bRpl") (bSq := v "bSq")
    (zw := iqZw v) (wi := m) (tOff := 2 ^ v "w0" + m * 2 ^ v "wWin")
    (cx := affCx (iqQ v + iqRec v (m + 1)) (v "nb") (v "wWin") (v "kappa") (v "delta")
      (v "tauz") (v "bRec") (v "bRpl") (v "bSq"))
    (sg := iqSg v) (t := iqTc v) (x := x) (y := y) (B := W) (by omega) (by omega) (by omega) hcc
    (le_of_lt hcc2) hkk A.gG2 P.fl P.wd hzw (by omega) (by omega) hBc hctl hanc hx hy
    (by rw [hreg, Nat.add_zero]; exact T.tx) (by rw [hreg, Nat.add_zero]; exact T.ty)
    (by rw [hreg, Nat.add_zero]; exact T.t3) T.rp T.rn (by rw [hreg, Nat.add_zero]; exact hne)
    (by rw [hreg, Nat.add_zero]; exact hok) (by rw [hreg, Nat.add_zero]; exact hsg)
  rw [hreg] at hw hk
  simp only [Nat.add_zero] at hw hk
  rw [affOut_sum (gPad := v "gPad") (gTr := v "gTr") (gG := v "gG") (gFix := v "gFix")
    (kap := v "kappa") (tau := v "tauz") (gw := v "gwid") (hw := v "hwid") (rr := v "rho")
    (by omega) (le_of_lt hcc2) hkk (by have := A.even; omega) P.sh P.dig P.top hx hy T.tx T.ty
    T.t3 T.rp T.rn hne T.t3x T.neg hok] at hw
  generalize (affSum (2 ^ v "nb" - v "cc") x y (iqTx aenv v m a) (iqTy aenv v m a)).1 = X at hw
  generalize (affSum (2 ^ v "nb" - v "cc") x y (iqTx aenv v m a) (iqTy aenv v m a)).2 = Y at hw
  have eT : stepsT (iqS aenv falseTape v m) W = stW (v "nb") (v "gM") X Y 0 0 W := by
    conv_lhs => rw [hB0]
    exact hw
  have hoff : ∀ w, (w < v "nb" + 1 ∨ 2 * v "nb" + 1 ≤ w) → v "nb" + 1 ≤ w →
      (w < 2 * v "nb" + 9 + 2 * v "gM" ∨ 3 * v "nb" + 9 + 2 * v "gM" ≤ w) →
      (w < v "nb" + 1 + v "gM" ∨ 2 * v "nb" + 1 + v "gM" ≤ w) →
      stepsT (iqS aenv falseTape v m) W w = W w := fun w h1 h0 h2 h3 ↦ by
    rw [eT]; exact stW_off _ _ _ _ _ h1 h0 h2 h3
  refine ⟨?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, fun w hw h1 h2 h3 ↦ ?_⟩
  · show stepsP (iqS aenv falseTape v m) W
    rw [hB0]
    exact hk.1
  · show stepsT (iqS aenv falseTape v m) W (iqAnc v + i) = false
    rw [hoff _ (by simp only [iqAnc, iqXw]; omega) (by simp only [iqAnc, iqXw]; omega)
      (by simp only [iqAnc, iqXw]; omega) (by simp only [iqAnc, iqXw]; omega)]
    exact hanc i (by omega)
  · unfold AffHold
    dsimp only
    have ec : stepsT (iqS aenv falseTape v m) W (3 * v "nb" + 9 + 2 * v "gM" + 2 * v "w0") =
        true := by
      rw [hoff _ (by omega) (by omega) (by omega) (by omega)]; exact hctl
    have ea : regVal (3 * v "nb" + 9 + 2 * v "gM") (v "wWin") (stepsT (iqS aenv falseTape v m) W)
        = a := by
      rw [← hreg]
      exact regVal_congr fun i hi ↦ hoff _ (by omega) (by omega) (by omega) (by omega)
    rw [show affDesc aenv falseTape (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa") (v "delta")
      (v "tauz") (v "rho") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix") (v "gwid") (v "hwid")
      (v "bRec") (v "bRpl") (v "bSq") (v "nb" + 2) (iqZw v) m (2 ^ v "w0" + m * 2 ^ v "wWin")
      (iqSg v) (iqTc v) = iqS aenv falseTape v m from rfl, ec, ea, hB0]
    exact hk.2
  · show stepsT (iqS aenv falseTape v m) W (iqXw v + i) = W (iqXw v + i)
    exact hoff _ (by simp only [iqXw]; omega) (by simp only [iqXw]; omega)
      (by simp only [iqXw]; omega) (by simp only [iqXw]; omega)
  · show stepsT (iqS aenv falseTape v m) W w = false
    unfold iqKeep at h1
    simp only [iqWin, iqAnc, iqXw] at h2 h3
    rw [eT]
    by_cases hr : (2 * v "nb" + 9 + 2 * v "gM" ≤ w ∧ w < 3 * v "nb" + 9 + 2 * v "gM") ∨
        (v "nb" + 1 + v "gM" ≤ w ∧ w < 2 * v "nb" + 1 + v "gM")
    · unfold stW
      rcases hr with hr | hr
      · rw [seg_out (by omega), seg_out (by omega), seg_in hr.1 (by omega)]; simp
      · rw [seg_out (by omega), seg_out (by omega), seg_out (by omega), seg_in hr.1 (by omega)]
        simp
    · rw [stW_off _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        hd _ (by simp only [iqXw]; omega) hw, hdb, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact decide_eq_false (by simp only [iqCtl, iqXw] at h1 ⊢; omega)

/-- **Window `m + 1` of the model admits a reduced point whose `x` is not the entry's** when its
integer run is exact and leaves no sign: the model's admission is a statement about integers. -/
theorem iq_admit (aenv : ArrEnv) (v : String → Nat) (dim m a x y : Nat)
    [Fact (iqP v).Prime] (A : IqAdm v) (P : IqPoint v) (T : IqTabs aenv v m a)
    (ha : a < 2 ^ v "wWin") (hx : x < iqP v) (hy : y < iqP v)
    (hne : (x : ZMod (iqP v)) ≠ iqTx aenv v m a) (hok : IqAddInt aenv v m a x y)
    (hsg : IqAddSign aenv v m a x y) : (iqMdl aenv v dim).G (m + 1) a (ptData v x y) :=
  ⟨iq_addOk aenv v dim m a x y A P T ha hx hy hne hok hsg,
    iq_addExact aenv v m a x y A P T ha hx hy hne hok⟩

#verify_clean aff_ok
#verify_clean iq_addOk
#verify_clean iq_admit

end FormalRV.Audit.IonQ.Compilation.Exact
