import FormalRV.Audit.Beverland2022.Semantic.Composition.SourceSuccess
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Recycled.Chain

/-!
# Beverland 2022: the final branch family, from the actions of its statements

Beverland's driver `bvRecycled` is Zhou2025's `zhRecycled` at one piece (`gSep = bits`,
`pieceLen = bits + cm`, `wExp = 5`), except that its two preparations are the coset preparation
`cosetPrepFromZero(bits + cm, …)` instead of the runway preparation `gePrepareRunways(bits, …)`.
At one piece the two preparations have the same action: the runway register is one piece of
`bits + cm` wires, its admitted input the coset preparation's (`bv_prZ0N`) and its branches the
coset branches `k + j·N`, `j < 2^cm` (`bv_prOut`). So the shared chain (`zh_chain`) gives
Beverland's final branch family from the coset preparations' actions (`bv_chain`), and with it the
family equation `SourceSuccess` assumed (`bv_source_success_of_actions`).

The hypotheses here are statements about single calls and the point: the coset preparations',
the window Hadamards' and the multiplications' actions, the window loop as `Semiclassical.qpeLoop`,
and the point's arithmetic. `Composition/Program` discharges every one but the point's: the parsed
program lowers to these statements (`Composition/Lower.bv_prog_lower`) and their rows give the
actions (`bv_source_success`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.Audit.Shared.WordContract (word setRegN testBit_setRegN PairAction MargAction)
open FormalRV.Audit.SharedGadgets.FullState (prepZeroN)
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.Audit.Shared.Semiclassical (qpeW qpeLoop qpePhi qpeRegs qpeRecs qpeRecs_mem
  QPELayout)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open Matrix

/-- At one piece the runway register is one piece. -/
theorem bv_one_piece {bits : Nat} (hb : 0 < bits) : (bits + bits - 1) / bits = 1 :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

/-- **At one piece the runway preparation's admitted input is the coset preparation's.** -/
theorem bv_prZ0N {bits cm pb ob add : Nat} (hb : 0 < bits) (hpo : pb + (bits + cm) ≤ ob)
    (hoa : ob + (bits + cm) ≤ add) (z : Nat) :
    Runway.prZ0N bits cm bits pb ob add z = prepZeroN (bits + cm) pb ob add z := by
  unfold FormalRV.Audit.SharedGadgets.Runway.prZ0N
  rw [bv_one_piece hb, Nat.one_mul]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_setRegN]
  split_ifs with hq
  · rw [Nat.zero_testBit]
    unfold prepZeroN
    rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_right (by omega),
      testBit_setRegN, ite_eq_left hq, Nat.zero_testBit]
  · rfl

/-- **At one piece the runway preparation's branches are the coset branches** `k + j·N`. -/
theorem bv_prOut {dim bits cm N k pb ob add : Nat} (hb : 0 < bits) (hk : k < N)
    (hN : N < 2 ^ bits) (z : Nat) :
    FormalRV.Audit.SharedGadgets.Runway.prOut dim bits cm bits N k pb ob add z =
      hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) pb ob add z) pb (bits + cm) (k + j * N)) := by
  unfold FormalRV.Audit.SharedGadgets.Runway.prOut FormalRV.Audit.SharedGadgets.Runway.prOutN
  rw [bv_one_piece hb, Nat.one_mul, Nat.one_mul]
  congr 1
  refine Finset.sum_congr rfl (fun t ht ↦ ?_)
  have ht' : t < 2 ^ cm := Finset.mem_range.mp ht
  rw [Nat.mod_eq_of_lt ht', Nat.div_eq_of_lt ht', FormalRV.Audit.Shared.Runway.rwEncN_one]
  have hlt : k + t * N < 2 ^ (bits + cm) := by
    have h1 : k + t * N < (t + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (t + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul_right N ht'
    have h3 : 2 ^ cm * N < 2 ^ cm * 2 ^ bits := Nat.mul_lt_mul_of_pos_left hN (Nat.two_pow_pos cm)
    rw [pow_add, mul_comm (2 ^ bits)]
    omega
  rw [Nat.mod_eq_of_lt hlt]

/-- **The coset preparation's action is the one-piece runway preparation's.** -/
theorem bv_prep_pairAction {dim bits cm N k pb ob add : Nat} (hb : 0 < bits) (hk : k < N)
    (hN : N < 2 ^ bits) (hpo : pb + (bits + cm) ≤ ob) (hoa : ob + (bits + cm) ≤ add)
    (C : BaseCom dim)
    (p : PairAction C (fun z ↦ prepZeroN (bits + cm) pb ob add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) pb ob add z) pb (bits + cm) (k + j * N)))) :
    PairAction C (fun z ↦ FormalRV.Audit.SharedGadgets.Runway.prZ0N bits cm bits pb ob add z)
      (FormalRV.Audit.SharedGadgets.Runway.prOut dim bits cm bits N k pb ob add) := by
  have e1 : (fun z ↦ FormalRV.Audit.SharedGadgets.Runway.prZ0N bits cm bits pb ob add z) =
      fun z ↦ prepZeroN (bits + cm) pb ob add z := funext (bv_prZ0N hb hpo hoa)
  have e2 : Runway.prOut dim bits cm bits N k pb ob add = fun z ↦ hadS cm •
      ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) pb ob add z) pb (bits + cm) (k + j * N)) :=
    funext (bv_prOut hb hk hN)
  rw [e1, e2]
  exact p

/-- **Beverland's prefix and window loop leave the final branch family**: the two coset
preparations, the control flip and `nM` windows, the multiplications' records forgotten, all `nE`
exponent bits read, the registers GE2021's `physT` after `nM` windows at one piece. -/
theorem bv_chain {dim : Nat} (T : Nat → Nat) {bits cm N pb wb ob add az xw wE ctrl R0 nE : Nat}
    {nZ X wM nW tSize nM nA : Nat} (hb : 0 < bits) (hN1 : 1 < N) (hN : N < 2 ^ bits)
    (hpw : pb + (bits + cm + 1) ≤ wb) (hwo : wb + (bits + cm + 1) ≤ ob)
    (hoa : ob + bits + cm ≤ add) (haz : add + bits + cm + 1 ≤ az) (hzx : az + nZ ≤ xw)
    (hxc : xw + wE ≤ ctrl) (hrec : ctrl + 1 + nM * X ≤ R0) (hfit : R0 + nE ≤ dim)
    (hnA : 0 < nA) (h2 : nE ≤ 2 * nA) (hcov : ∀ k < nM, k * wE < nE) (hexp : nE ≤ nM * wE)
    (C1 C2 : BaseCom dim) (Mf : Nat → BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prepZeroN (bits + cm) pb ob add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) pb ob add z) pb (bits + cm) (1 + j * N))))
    (p2 : PairAction C2 (fun z ↦ prepZeroN (bits + cm) wb ob add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) wb ob add z) wb (bits + cm) (0 + j * N))))
    (hH : ∀ k < nM, PairAction (FormalRV.QParam.Ex1.hBandCom dim xw (qpeW wE nE k))
      (fun z ↦ setRegN z xw (qpeW wE nE k) 0)
      (fun z ↦ hadS (qpeW wE nE k) • ∑ a ∈ Finset.range (2 ^ qpeW wE nE k),
        word dim (setRegN z xw (qpeW wE nE k) a)))
    (hM : ∀ k < nM, MargAction (Mf k)
      (Runway.mrPreN 1 (bits + cm) pb wb ob az nZ ctrl (ctrl + 1 + k * X) X)
      (restWires dim (WordContract.gapWires dim (ctrl + 1 + k * X) (ctrl + 1 + k * X + X)))
      (Driver.mulOut T 1 bits (bits + cm) pb wb ob az nZ ctrl xw k nW tSize
        wE wM (ctrl + 1 + k * X) X)) :
    forgetRest dim (qpeRecs dim (ctrl + 1) X nM)
        (c_eval (qpeLoop dim xw R0 nA wE nE Mf nM) (c_eval (Com.embedU (BaseUCom.X ctrl))
          (c_eval C2 (c_eval C1 (word dim 0 * (word dim 0)ᴴ))))) =
      ∑ r ∈ Finset.range (2 ^ nE),
        qpePhi dim (2 ^ ctrl) pb wb (1 * (bits + cm)) xw wE R0 nE
            (qpeRegs T 1 bits (bits + cm) cm N wE wM nW tSize nM) (1 * cm) nA nE r *
          (qpePhi dim (2 ^ ctrl) pb wb (1 * (bits + cm)) xw wE R0 nE
            (qpeRegs T 1 bits (bits + cm) cm N wE wM nW tSize nM) (1 * cm) nA nE r)ᴴ :=
  FormalRV.Audit.SharedGadgets.Driver.zh_chain T (bits := bits) (G := bits) (cm := cm) (N := N)
    (pb := pb) (wb := wb) (ob := ob) (add := add) (az := az) (xw := xw) (wE := wE) (ctrl := ctrl)
    (R0 := R0) (nE := nE) (P := 1) (L := bits + cm) (nZ := nZ) (X := X) (wM := wM) (nW := nW)
    (tSize := tSize) (nM := nM) (nA := nA) (bv_one_piece hb).symm rfl (by omega) (by omega)
    (by omega) hzx hxc hoa hrec hfit (by omega) hnA h2 hcov hexp C1 C2 Mf
    (bv_prep_pairAction hb (by omega) hN (by omega) (by omega) C1 p1)
    (bv_prep_pairAction hb (by omega) hN (by omega) (by omega) C2 p2) hH hM

/-- **Beverland's source success, from the actions of its statements.** The state the two coset
preparations, the control flip and the `nM` windows leave reads an outcome recoverable by Ekerå's
lattice step with probability at least `1 − (√ehTail + √(2K/2^cm))²`, `K = 2·nM·(nW + 2)`: the
family equation of `bv_source_success_of_family` is `bv_chain`. -/
theorem bv_source_success_of_actions {dim : Nat} (T : Nat → Nat)
    {bits cm N g gInv p q d pb wb ob add az xw wE ctrl R0 nZ X wM nW tSize nM ℓ m A r₀ : Nat}
    (c : Ctx) (hb : 0 < bits) (hN : N < 2 ^ bits)
    (hpw : pb + (bits + cm + 1) ≤ wb) (hwo : wb + (bits + cm + 1) ≤ ob)
    (hoa : ob + bits + cm ≤ add) (haz : add + bits + cm + 1 ≤ az) (hzx : az + nZ ≤ xw)
    (hxc : xw + wE ≤ ctrl) (hrec : ctrl + 1 + nM * X ≤ R0) (hfit : R0 + (ℓ + m + ℓ) ≤ dim)
    (hcov : ∀ k < nM, k * wE < ℓ + m + ℓ)
    (hcm0 : 0 < cm) (hcmb : cm < bits) (hN1 : 1 < N)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : N = p * q) (hodd : N % 2 = 1)
    (hD : 2 * (d + 2 ^ m + 1) = p + q)
    (hg : g.Coprime N) (hInv : g * gInv % N = 1 % N)
    (hcap : N ≤ 2 ^ (1 * bits))
    (hcover : FormalRV.Audit.Shared.Runway.vwWidthN 1 bits (bits + cm) ≤ nW * wM)
    (hT : ∀ k < nM, ∀ pass < 2, ∀ j < nW, ∀ a < 2 ^ (wE + wM),
      T (((2 * k + pass) * nW + j) * tSize + a) =
        Runway.tableRwN 1 N g gInv wE wM bits (bits + cm) (ℓ + m) ((ℓ + m) + ℓ) k pass j a)
    (hℓ : 0 < ℓ) (hexp : (ℓ + m) + ℓ ≤ nM * wE) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m)
    (C1 C2 : BaseCom dim) (Mf : Nat → BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prepZeroN (bits + cm) pb ob add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) pb ob add z) pb (bits + cm) (1 + j * N))))
    (p2 : PairAction C2 (fun z ↦ prepZeroN (bits + cm) wb ob add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN (bits + cm) wb ob add z) wb (bits + cm) (0 + j * N))))
    (hH : ∀ k < nM, PairAction (FormalRV.QParam.Ex1.hBandCom dim xw (qpeW wE (ℓ + m + ℓ) k))
      (fun z ↦ setRegN z xw (qpeW wE (ℓ + m + ℓ) k) 0)
      (fun z ↦ hadS (qpeW wE (ℓ + m + ℓ) k) • ∑ a ∈ Finset.range (2 ^ qpeW wE (ℓ + m + ℓ) k),
        word dim (setRegN z xw (qpeW wE (ℓ + m + ℓ) k) a)))
    (hM : ∀ k < nM, MargAction (Mf k)
      (Runway.mrPreN 1 (bits + cm) pb wb ob az nZ ctrl (ctrl + 1 + k * X) X)
      (restWires dim (WordContract.gapWires dim (ctrl + 1 + k * X) (ctrl + 1 + k * X + X)))
      (Driver.mulOut T 1 bits (bits + cm) pb wb ob az nZ ctrl xw k nW tSize
        wE wM (ctrl + 1 + k * X) X)) :
    GidneyEkera2021.Runway.rwComplBound (ehTail ℓ m A r₀) (2 * nM * (1 * nW + 1 + 1)) cm ≤
      ∑ w ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
        if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit w) (ℓ + m))
            (bitWord (fun j ↦ Nat.testBit w ((ℓ + m) + j)) ℓ)
        then (bandReadsProb dim ((List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j)) w
          (c_eval (qpeLoop dim xw R0 (ℓ + m) wE (ℓ + m + ℓ) Mf nM)
            (c_eval (Com.embedU (BaseUCom.X ctrl))
              (c_eval C2 (c_eval C1 (word dim 0 * (word dim 0)ᴴ)))))).re
        else 0 := by
  have hfam := bv_chain T (pb := pb) (wb := wb) (ob := ob) (add := add) (az := az) (xw := xw)
    (wE := wE) (ctrl := ctrl) (R0 := R0) (nE := ℓ + m + ℓ) (nZ := nZ) (X := X) (wM := wM)
    (nW := nW) (tSize := tSize) (nM := nM) (nA := ℓ + m) hb hN1 hN hpw hwo hoa haz hzx hxc hrec
    hfit (by omega) (by omega) hcov hexp C1 C2 Mf p1 p2 hH hM
  have LY : QPELayout pb wb (1 * (bits + cm)) xw wE R0 (ℓ + m + ℓ) :=
    Driver.zh_layout (ctrl := ctrl) (by omega) (by omega) hxc (by omega)
  have hmem := qpeRecs_mem dim (ctrl + 1) X nM (by omega)
  exact bv_source_success_of_family T (K := 2 ^ ctrl) c LY
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by omega) (by omega) (by omega) hfit hb hcm0
    hcmb hN1 hpp hqq hpq hNpq hodd hD hg hInv hcap hcover hT hℓ hexp hsum hguard hℓm hA hr0 hr _
    (qpeRecs dim (ctrl + 1) X nM) (fun w hw ↦ by have := hmem w hw; omega)
    (fun w hw ↦ Or.inl (by have := hmem w hw; omega)) hfam

#verify_clean bv_one_piece
#verify_clean bv_prZ0N
#verify_clean bv_prOut
#verify_clean bv_prep_pairAction
#verify_clean bv_chain
#verify_clean bv_source_success_of_actions

end FormalRV.Audit.Beverland2022.Semantic
