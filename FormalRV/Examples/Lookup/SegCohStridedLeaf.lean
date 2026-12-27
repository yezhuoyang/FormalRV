import FormalRV.Examples.Lookup.SegCohGenLayout
import FormalRV.QParamSpec.Basis.Rail

/-!
# The table-loop leaf over a strided target band

This module restates and proves `SegCohAssemble.leafMatG_basis` and `SegCohAssemble.XCov_leafComG`, the two
leaf facts that assume a contiguous target band, over the strided target set `{ posB + posS * m | m < W }`
(`leafMatG_basis_stride`, `XCov_leafComG_stride`), using the strided support predicate `hitFromS`. From them
it builds the strided data map `xorStride`, the realiser family `QopS` (`hQopS_holds`; it equals `QopG` at
stride one, `QopS_one_is_QopG`) and the depth-`d` run at a strided separated layout
(`segChanG_run_at_a_strided_layout`). It shows that `1 ≤ posStride` is a real hypothesis by refuting the
strided basis law at `posStride = 0` (`strideBasisClaim_fails_at_posStride_zero`), and checks at
`posStride = 2` against a non-constant table that the leaf elaborates to the strided fold and that the run's
hypotheses have a model (`segChanG_run_at_a_strided_layout_is_satisfiable`).
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.Examples.Lookup.StridedLeaf

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.SegCohNonConst
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohSpecSide
open FormalRV.Examples.Lookup.RealiserGeneric
open FormalRV.Examples.Lookup.SegCohAssemble
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_skip)
open Matrix

/-! ## §0 The strided support set

`FormalRV/QParamSpec/Basis/Rail/BandsAndLoops.lean` already ships `strideWires a st n = (List.range n).map (a + st * ·)`
and its two reads.  `hitFromS` is the *predicate* form of a SUFFIX of that list — "wire `w` is
cell `m` of the strided band for some `m` in `[lo, W)` whose table bit is set" — which is exactly
the condition the PARTIAL fold `leafMatG … n` (trips `k < n`, i.e. cells `m ≥ W - n`) flips. -/

/-- `w` is a set-bit cell of the strided band at some index in `[lo, W)`. -/
def hitFromS (posB posS W lo z w : Nat) : Bool :=
  (List.range W).any
    (fun m => decide (lo ≤ m) && decide (w = posB + posS * m) && Nat.testBit z m)

/-- the whole band: `lo = 0`. -/
abbrev hitS (posB posS W z w : Nat) : Bool := hitFromS posB posS W 0 z w

theorem hitFromS_eq_true_iff (posB posS W lo z w : Nat) :
    hitFromS posB posS W lo z w = true
      ↔ ∃ m, m < W ∧ lo ≤ m ∧ w = posB + posS * m ∧ Nat.testBit z m = true := by
  constructor
  · intro h
    obtain ⟨m, hm, hp⟩ := List.any_eq_true.mp h
    rw [List.mem_range] at hm
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hp
    exact ⟨m, hm, hp.1.1, hp.1.2, hp.2⟩
  · rintro ⟨m, hm, hlo, hw, hb⟩
    refine List.any_eq_true.mpr ⟨m, List.mem_range.mpr hm, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨⟨hlo, hw⟩, hb⟩

theorem hitFromS_false_of (posB posS W lo z w : Nat)
    (h : ∀ m, m < W → lo ≤ m → w ≠ posB + posS * m) :
    hitFromS posB posS W lo z w = false := by
  rw [Bool.eq_false_iff]
  intro hc
  obtain ⟨m, hm, hlo, hw, -⟩ := (hitFromS_eq_true_iff posB posS W lo z w).mp hc
  exact h m hm hlo hw

/-- the EMPTY suffix — the state before any trip of the loop. -/
theorem hitFromS_top (posB posS W z w : Nat) : hitFromS posB posS W W z w = false :=
  hitFromS_false_of posB posS W W z w (fun m hm hlo => absurd hm (by omega))

/-- **ONE TRIP OF THE LOOP** — the suffix `[L, W)` is the suffix `[L+1, W)` plus cell `L`.
    NO injectivity here: this is a statement about INDICES, not about wires. -/
theorem hitFromS_step (posB posS W L z w : Nat) (hL : L < W) :
    hitFromS posB posS W L z w
      = (hitFromS posB posS W (L + 1) z w
          || (decide (w = posB + posS * L) && Nat.testBit z L)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hitFromS_eq_true_iff]
  constructor
  · rintro ⟨m, hm, hlo, hw, hb⟩
    rcases Nat.eq_or_lt_of_le hlo with he | hlt
    · exact Or.inr ⟨by rw [hw, he], by rw [he]; exact hb⟩
    · exact Or.inl ⟨m, hm, hlt, hw, hb⟩
  · rintro (⟨m, hm, hlo, hw, hb⟩ | ⟨hw, hb⟩)
    · exact ⟨m, hm, by omega, hw, hb⟩
    · exact ⟨L, hL, le_rfl, hw, hb⟩

/-- the band the predicate describes IS `FormalRV/QParamSpec/Basis/Rail.lean`'s `strideWires`. -/
theorem hitS_mem_strideWires (posB posS W z w : Nat) (hz : ∀ m, m < W → Nat.testBit z m = true) :
    hitS posB posS W z w = true ↔ w ∈ FormalRV.QParamSpec.BasisRail.strideWires posB posS W := by
  rw [hitFromS_eq_true_iff]
  simp only [FormalRV.QParamSpec.BasisRail.strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨m, hm, -, hw, -⟩; exact ⟨m, hm, hw.symm⟩
  · rintro ⟨m, hm, hw⟩; exact ⟨m, hm, Nat.zero_le _, hw.symm, hz m hm⟩

/-- `posStride = 1` collapses the strided predicate to `xorBand`'s contiguous one, so nothing
    below is a SECOND rail beside the shipped one — it is a generalisation of it. -/
theorem hitS_one (posB W z w : Nat) :
    hitS posB 1 W z w = decide ((posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [hitFromS_eq_true_iff, decide_eq_true_eq, Nat.one_mul]
  constructor
  · rintro ⟨m, hm, -, hw, hb⟩
    exact ⟨⟨by omega, by omega⟩, by rw [show w - posB = m from by omega]; exact hb⟩
  · rintro ⟨⟨h1, h2⟩, hb⟩
    exact ⟨w - posB, by omega, Nat.zero_le _, by omega, hb⟩

/-! ## §1 `leafMatG_basis` at an arbitrary `posStride`

WHAT CHANGED, HYPOTHESIS BY HYPOTHESIS, against `SegCohAssemble.leafMatG_basis`:
* `hpos : posB + W ≤ dim`                 ⟶  `hdim : ∀ m < W . posB + posS*m < dim`
* `hne  : ¬(posB ≤ ctl ∧ ctl < posB + W)` ⟶  `hctlOff : ∀ m < W . ctl ≠ posB + posS*m`
* `htgt : … = posB + m`                   ⟶  `htgt : … = posB + posS*m`
* **NEW** `hposS : 0 < posS`.  It is used in EXACTLY ONE PLACE — `hgtgt`, the fact that trip `k`'s
  target has not ALREADY been flipped by an earlier trip.  At `posS = 0` every trip targets the
  same wire and that fact is FALSE; §7 turns that into a refutation. -/

theorem leafMatG_basis_stride (dim W posB posS segL segS ctl z : Nat)
    (hctl : ctl < dim) (hposS : 0 < posS)
    (hdim : ∀ m, m < W → posB + posS * m < dim)
    (hctlOff : ∀ m, m < W → ctl ≠ posB + posS * m)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m) :
    ∀ n, n ≤ W → ∀ f : BasisFn,
      leafMatG dim W posB posS segL segS ctl z n * f_to_vec dim f
        = f_to_vec dim (fun w => xor (f w) (hitFromS posB posS W (W - n) z w && f ctl)) := by
  intro n
  induction n with
  | zero =>
      intro _ f
      rw [leafMatG_zero, Matrix.one_mul, Nat.sub_zero]
      refine f_to_vec_congr dim _ _ (fun i _ => ?_)
      rw [hitFromS_top posB posS W z i, Bool.false_and, Bool.xor_false]
  | succ n ih =>
      intro hn f
      have hLW : W - 1 - n < W := by omega
      have hIH := ih (by omega) f
      rw [show W - n = (W - 1 - n) + 1 from by omega] at hIH
      rw [show W - (n + 1) = W - 1 - n from by omega]
      have hFctl : hitFromS posB posS W ((W - 1 - n) + 1) z ctl = false :=
        hitFromS_false_of _ _ _ _ _ _ (fun m hm _ => hctlOff m hm)
      have hFtgt : hitFromS posB posS W ((W - 1 - n) + 1) z (posB + posS * (W - 1 - n)) = false := by
        refine hitFromS_false_of _ _ _ _ _ _ (fun m hm hlo hw => ?_)
        have h1 : posS * (W - 1 - n) = posS * m := by omega
        have h2 : W - 1 - n = m := Nat.eq_of_mul_eq_mul_left hposS h1
        omega
      set gm : BasisFn :=
        fun w => xor (f w) (hitFromS posB posS W ((W - 1 - n) + 1) z w && f ctl) with hgm
      have hgc : gm ctl = f ctl := by
        simp only [hgm]; rw [hFctl, Bool.false_and, Bool.xor_false]
      have hgt : gm (posB + posS * (W - 1 - n)) = f (posB + posS * (W - 1 - n)) := by
        simp only [hgm]; rw [hFtgt, Bool.false_and, Bool.xor_false]
      rw [leafMatG_succ, Matrix.mul_assoc, hIH, htgt (W - 1 - n) hLW]
      by_cases hb : Nat.testBit z (W - 1 - n) = true
      · rw [ite_eq_left hb,
          f_to_vec_CNOT_proved dim ctl (posB + posS * (W - 1 - n)) gm hctl
            (hdim _ hLW) (hctlOff _ hLW)]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        rw [hitFromS_step posB posS W (W - 1 - n) z i hLW, hb, Bool.and_true]
        by_cases hi : i = posB + posS * (W - 1 - n)
        · subst hi
          rw [update_eq, hgt, hgc, hFtgt]
          simp
        · rw [update_neq _ _ _ _ hi, decide_eq_false hi, Bool.or_false]
      · have hbf : Nat.testBit z (W - 1 - n) = false := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right hb, Matrix.one_mul]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        rw [hitFromS_step posB posS W (W - 1 - n) z i hLW, hbf, Bool.and_false, Bool.or_false]

/-! ## §2 `XCov_leafComG` at an arbitrary `posStride`

NO `0 < posS` here.  `XCov` only ever needs "wire `w` is none of the wires the fold touches",
and that is the STRIDED-SET-COMPLEMENT hypothesis `hS`; it never has to distinguish the cells
from each other.  (Compare `FormalRV/QParamSpec/Basis/Rail.lean`'s `writeBits_stride_off`, which is likewise free of
`0 < st` where `writeBits_stride_at` is not.) -/

theorem XCov_leafComG_stride (dim W posB posS segL segS : Nat)
    (hdim : ∀ m, m < W → posB + posS * m < dim)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m)
    (w ct' z : Nat) (hw : w < dim) (hS : ∀ m, m < W → w ≠ posB + posS * m) (hct : ct' < dim)
    (hSc : ∀ m, m < W → ct' ≠ posB + posS * m) (hne : w ≠ ct') :
    ∀ n, n ≤ W → XCov dim w (leafComG dim W posB posS segL segS ct' z n) := by
  intro n
  induction n with
  | zero => intro _; exact XCov_skip dim w
  | succ n ih =>
      intro hn
      have hLW : W - 1 - n < W := by omega
      rw [leafComG_succ]
      refine XCov_useq dim w _ _ (ih (by omega)) ?_
      by_cases hb : Nat.testBit z (W - 1 - n) = true
      · rw [ite_eq_left hb, htgt (W - 1 - n) hLW]
        exact XCov_CNOT dim w ct' (posB + posS * (W - 1 - n)) hw hct (hdim _ hLW)
          (hSc _ hLW) hne (hS _ hLW)
      · rw [ite_eq_right hb]; exact XCov_skip dim w

#print axioms hitFromS_step
#print axioms leafMatG_basis_stride
#print axioms XCov_leafComG_stride

/-! ## §3 The strided data map — `xorBand`'s twin

`RealiserGeneric.xorBand posB W z` is the CONTIGUOUS QROM write.  `xorStride` is the same write
onto the strided cells.  `hitS` does not mention `f` at all, so `LocalMap` and `Blind` are as
cheap here as they were there — the stride costs nothing on this rail. -/

/-- the QROM write of the Nat table entry `z` onto the STRIDED position band. -/
def xorStride (posB posS W z : Nat) (f : BasisFn) : BasisFn :=
  fun w => if hitS posB posS W z w then !f w else f w

/-- the leaf write family of an arbitrary Nat table, at an arbitrary stride. -/
def tableWordS (posB posS W : Nat) (T : Nat → Nat) : Nat → BasisFn → BasisFn :=
  fun wb => xorStride posB posS W (T wb)

theorem LocalMap_xorStride (dim posB posS W z : Nat) :
    LocalMap dim (xorStride posB posS W z) := by
  intro f g hfg i hi
  show (if hitS posB posS W z i then !f i else f i)
      = (if hitS posB posS W z i then !g i else g i)
  rw [hfg i hi]

theorem Blind_xorStride (posB posS W z w : Nat)
    (hw : ∀ m, m < W → w ≠ posB + posS * m) :
    Blind (xorStride posB posS W z) w := by
  have hf : hitS posB posS W z w = false :=
    hitFromS_false_of _ _ _ _ _ _ (fun m hm _ => hw m hm)
  have hnf : ¬ (hitS posB posS W z w = true) := by rw [hf]; simp
  intro f x
  funext u
  show (if hitS posB posS W z u then !((update f w x) u) else (update f w x) u)
      = (update (fun v => if hitS posB posS W z v then !f v else f v) w x) u
  by_cases hu : u = w
  · subst hu
    rw [ite_eq_right hnf, update_eq, update_eq]
  · rw [update_neq _ _ _ _ hu, update_neq _ _ _ _ hu]

theorem Blind_tableWordS (posB posS W : Nat) (T : Nat → Nat) :
    ∀ wb w, (∀ m, m < W → w ≠ posB + posS * m) → Blind (tableWordS posB posS W T wb) w :=
  fun wb w hw => Blind_xorStride posB posS W (T wb) w hw

/-- **`posStride = 1` IS THE SHIPPED MAP.**  So §3–§6 do not fork the rail. -/
theorem xorStride_one_is_xorBand (posB W z : Nat) :
    xorStride posB 1 W z = xorBand posB W z := by
  funext f w
  show (if hitS posB 1 W z w then !f w else f w)
      = (if (posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB) then !f w else f w)
  rw [hitS_one posB W z w]
  by_cases hc : (posB ≤ w ∧ w < posB + W) ∧ Nat.testBit z (w - posB) = true
  · rw [decide_eq_true hc, ite_eq_left hc]; rfl
  · rw [decide_eq_false hc, ite_eq_right hc]; rfl

theorem tableWordS_one_is_tableWord (posB W : Nat) (T : Nat → Nat) :
    tableWordS posB 1 W T = tableWord posB W T := by
  funext wb; exact xorStride_one_is_xorBand posB W (T wb)

/-! ## §4 The strided leaf is the generic realiser at the table row -/

theorem leafMatG_is_ctlMat_stride (dim W posB posS segL segS ctl z : Nat)
    (hctl : ctl < dim) (hposS : 0 < posS)
    (hdim : ∀ m, m < W → posB + posS * m < dim)
    (hctlOff : ∀ m, m < W → ctl ≠ posB + posS * m)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m) :
    leafMatG dim W posB posS segL segS ctl z W
      = ctlMat dim ctl (xorStride posB posS W z) := by
  refine matrix_eq_of_f_to_vec _ _ (fun f => ?_)
  rw [leafMatG_basis_stride dim W posB posS segL segS ctl z hctl hposS hdim hctlOff htgt
      W le_rfl f,
    CtlOp_ctlMat dim ctl (xorStride posB posS W z) hctl (LocalMap_xorStride dim posB posS W z) f,
    Nat.sub_self]
  refine f_to_vec_congr dim _ _ (fun i _ => ?_)
  show xor (f i) (hitS posB posS W z i && f ctl)
      = (cond (f ctl) (xorStride posB posS W z f) f) i
  by_cases hc : f ctl = true
  · rw [hc]
    show xor (f i) (hitS posB posS W z i && true) = (xorStride posB posS W z f) i
    show xor (f i) (hitS posB posS W z i && true)
        = (if hitS posB posS W z i then !f i else f i)
    cases hh : hitS posB posS W z i <;> simp
  · have hc' : f ctl = false := Bool.eq_false_iff.mpr hc
    rw [hc']
    show xor (f i) (hitS posB posS W z i && false) = f i
    simp

/-! ## §5 The realiser family at an arbitrary stride — `QopG`'s twin -/

noncomputable def QopS (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat) :
    Nat → Nat → Nat → Square dim
  | 0,     ct', wb' => leafMatG dim W posB posS segL segS ct' (T wb') W
  | e + 1, ct', wb' => ctlMat dim ct' (wordMap addrB (tableWordS posB posS W T) (e + 1) wb')

theorem QopS_is_ctlMat (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat)
    (hposS : 0 < posS) (hdim : ∀ m, m < W → posB + posS * m < dim)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m) :
    ∀ (e ct' wb' : Nat), ct' < dim → (∀ m, m < W → ct' ≠ posB + posS * m) →
      QopS dim W posB posS segL segS addrB T e ct' wb'
        = ctlMat dim ct' (wordMap addrB (tableWordS posB posS W T) e wb')
  | 0,     ct', wb', hct, hne => by
      show leafMatG dim W posB posS segL segS ct' (T wb') W = _
      rw [leafMatG_is_ctlMat_stride dim W posB posS segL segS ct' (T wb') hct hposS hdim hne htgt]
      rfl
  | _ + 1, _, _, _, _ => rfl

theorem hQopS_holds (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat)
    (hposS : 0 < posS) (hdim : ∀ m, m < W → posB + posS * m < dim)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m)
    (d : Nat) (haddr : ∀ j, j < d → addrB + j < dim) :
    ∀ e ct' wb', e ≤ d → ct' < dim → (∀ m, m < W → ct' ≠ posB + posS * m) →
      CtlOp dim ct' (QopS dim W posB posS segL segS addrB T e ct' wb')
        (wordMap addrB (tableWordS posB posS W T) e wb') := by
  intro e ct' wb' he hct hne
  rw [QopS_is_ctlMat dim W posB posS segL segS addrB T hposS hdim htgt e ct' wb' hct hne]
  exact CtlOp_ctlMat dim ct' _ hct
    (wordMap_local dim addrB (tableWordS posB posS W T)
      (fun wb => LocalMap_xorStride dim posB posS W (T wb)) e wb' (fun j hj => haddr j (by omega)))

/-- `QopS` at `posStride = 1` IS the shipped `QopG`. -/
theorem QopS_one_is_QopG (dim W posB segL segS addrB : Nat) (T : Nat → Nat) :
    QopS dim W posB 1 segL segS addrB T = QopG dim W posB 1 segL segS addrB T := by
  funext e ct' wb'
  cases e with
  | zero => rfl
  | succ e => show ctlMat dim ct' (wordMap addrB (tableWordS posB 1 W T) (e+1) wb') = _
              rw [tableWordS_one_is_tableWord]
              rfl

/-! ## §6 The depth-`d` run at a strided separated layout

THE HYPOTHESES ARE THE BLOCK'S OWN `requires`, VERBATIM
(`FormalRV/Examples/Lookup/Lookup.prog:29-38`):
  conjunct 3  `1 ≤ posStride`                    ⟶ `hposS`
  conjunct 5  `addrBase + d ≤ ancBase`           ⟶ `haa`
  conjunct 6  `ancBase + d ≤ posBase`            ⟶ `hap`
  conjunct 7  `posBase + posStride * W ≤ ctlW`   ⟶ `hpc`
`hpc` is where the stride finally pays: the whole strided SPAN, not the cell count, has to sit
below the control wire.  At `posStride = 1` it is the shipped `posB + W ≤ ct`. -/

theorem segChanG_run_at_a_strided_layout
    (d W addrB ancB posB posS sl ss ct cb wb dim : Nat) (T : Nat → Nat)
    (hposS : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hanc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v = v)
    (hrec : ∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v = v) :
    c_eval (segChanG dim addrB ancB (leafFamT dim W posB posS sl ss T) d ct cb wb) (v * vᴴ)
      = mix dim (recBand cb d)
          (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
            ((QopS dim W posB posS sl ss addrB T d ct wb * v)
              * (QopS dim W posB posS sl ss addrB T d ct wb * v)ᴴ)) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  -- THE ONE ARITHMETIC FACT THE STRIDE NEEDS: every cell is below the control wire.
  have hcell : ∀ m, m < W → posB + posS * m < ct := by
    intro m hm
    have h1 : posS * (m + 1) ≤ posS * W := Nat.mul_le_mul (le_refl posS) hm
    rw [Nat.mul_succ] at h1
    omega
  have hdim : ∀ m, m < W → posB + posS * m < dim := fun m hm => by
    have := hcell m hm; omega
  refine segChan_run_gen (dim := dim) (addrB := addrB) (ancB := ancB)
    (leaf := leafFamT dim W posB posS sl ss T)
    (word := tableWordS posB posS W T)
    (Qop := QopS dim W posB posS sl ss addrB T)
    (S := fun w => ∀ m, m < W → w ≠ posB + posS * m)
    (fun wb' w hw => Blind_tableWordS posB posS W T wb' w hw)
    (fun ct' wb' x => leafComG_pure dim W posB posS sl ss ct' (T wb') W x)
    (fun w ct' wb' hw hS hct' hSc hne =>
      XCov_leafComG_stride dim W posB posS sl ss hdim htgt w ct' (T wb')
        hw hS hct' hSc hne W le_rfl)
    d ct cb wb v
    (fun e ct' wb' he _hle hct' hSc =>
      hQopS_holds dim W posB posS sl ss addrB T hposS hdim htgt d
        (fun j hj => by omega) e ct' wb' he hct' hSc)
    haa (by omega) (by omega) (by omega) hcc hcd
    (fun m hm => by have := hcell m hm; omega)
    (fun j hj m hm => by omega)
    (fun j hj m hm => by omega)
    ?_ hanc hrec
  · intro r hr m hm
    have hb := recBand_bounds cb d r hr
    have := hcell m hm
    omega

#print axioms xorStride_one_is_xorBand
#print axioms leafMatG_is_ctlMat_stride
#print axioms QopS_is_ctlMat
#print axioms hQopS_holds
#print axioms QopS_one_is_QopG
#print axioms segChanG_run_at_a_strided_layout

/-! ## §7 `1 ≤ posStride` is a real hypothesis, not a convenience

The question the task asked: is `hposS` needed, or is it an artefact of the proof?  It is NEEDED.
At `posStride = 0` every trip of the table loop targets the SAME wire `posBase`, so a row with
TWO set bits emits `CX(ctl, posB) ; CX(ctl, posB)` — the IDENTITY — while the strided basis law
claims the wire is flipped ONCE.  §7 turns that into a refutation at `W = 2`, `z = 3`.

EVERY OTHER HYPOTHESIS OF `leafMatG_basis_stride` HOLDS AT THE REFUTING POINT
(`the_stride_zero_point_satisfies_every_other_hypothesis`), so the refutation is attributable to
`hposS` alone. -/

/-- the basis law of §1, as a standalone `Prop` so it can be refuted. -/
def StrideBasisClaim (dim W posB posS segL segS ctl z : Nat) : Prop :=
  ∀ n, n ≤ W → ∀ f : BasisFn,
    leafMatG dim W posB posS segL segS ctl z n * f_to_vec dim f
      = f_to_vec dim (fun w => xor (f w) (hitFromS posB posS W (W - n) z w && f ctl))

/-- §1 says exactly this claim, whenever `0 < posS`. -/
theorem strideBasisClaim_of_posStride_pos (dim W posB posS segL segS ctl z : Nat)
    (hctl : ctl < dim) (hposS : 0 < posS)
    (hdim : ∀ m, m < W → posB + posS * m < dim)
    (hctlOff : ∀ m, m < W → ctl ≠ posB + posS * m)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + posS * m) :
    StrideBasisClaim dim W posB posS segL segS ctl z :=
  leafMatG_basis_stride dim W posB posS segL segS ctl z hctl hposS hdim hctlOff htgt

/-- basis states with different codes are different vectors. -/
theorem f_to_vec_ne_of_code_ne (dim : Nat) (f g : BasisFn)
    (h : funbool_to_nat dim f ≠ funbool_to_nat dim g) : f_to_vec dim f ≠ f_to_vec dim g := by
  intro he
  have h1 : f_to_vec dim f ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ 0 = 1 :=
    f_to_vec_apply_eq dim f _ 0 rfl
  have h2 : f_to_vec dim g ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ 0 = 0 :=
    f_to_vec_apply_ne dim g _ 0 h
  rw [he, h2] at h1
  exact absurd h1 (by norm_num)

/-- the refuting basis state: wire 0 clear, wire 1 (the control) set. -/
def fZ : BasisFn := fun w => decide (w = 1)

/-- AT `posStride = 0` BOTH TRIPS TARGET WIRE `0`. -/
theorem leafMatG_at_stride_zero_is_two_cnots :
    leafMatG 2 2 0 0 1 0 1 3 2
      = uc_eval (BaseUCom.CNOT 1 0 : BaseUCom 2)
          * (uc_eval (BaseUCom.CNOT 1 0 : BaseUCom 2) * (1 : Square 2)) := by
  have s1 : leafMatG 2 2 0 0 1 0 1 3 2
      = (if Nat.testBit 3 (2 - 1 - 1)
          then uc_eval (BaseUCom.CNOT 1 (leafTgt 0 0 1 0 (2 - 1 - 1)) : BaseUCom 2)
          else 1) * leafMatG 2 2 0 0 1 0 1 3 1 := leafMatG_succ 2 2 0 0 1 0 1 3 1
  have s0 : leafMatG 2 2 0 0 1 0 1 3 1
      = (if Nat.testBit 3 (2 - 1 - 0)
          then uc_eval (BaseUCom.CNOT 1 (leafTgt 0 0 1 0 (2 - 1 - 0)) : BaseUCom 2)
          else 1) * leafMatG 2 2 0 0 1 0 1 3 0 := leafMatG_succ 2 2 0 0 1 0 1 3 0
  rw [s1, s0, leafMatG_zero,
    ite_eq_left (show Nat.testBit 3 (2 - 1 - 1) = true from by decide),
    ite_eq_left (show Nat.testBit 3 (2 - 1 - 0) = true from by decide),
    show leafTgt 0 0 1 0 (2 - 1 - 1) = 0 from rfl,
    show leafTgt 0 0 1 0 (2 - 1 - 0) = 0 from rfl]

/-- …so the leaf is the IDENTITY on the refuting state, not a flip. -/
theorem leafMatG_at_stride_zero_fixes_fZ :
    leafMatG 2 2 0 0 1 0 1 3 2 * f_to_vec 2 fZ = f_to_vec 2 fZ := by
  rw [leafMatG_at_stride_zero_is_two_cnots, Matrix.mul_one, Matrix.mul_assoc,
    f_to_vec_CNOT_proved 2 1 0 fZ (by norm_num) (by norm_num) (by norm_num),
    f_to_vec_CNOT_proved 2 1 0 _ (by norm_num) (by norm_num) (by norm_num)]
  refine f_to_vec_congr 2 _ _ (fun i hi => ?_)
  interval_cases i <;> rfl

theorem the_stride_zero_point_satisfies_every_other_hypothesis :
    (1 : Nat) < 2
      ∧ (∀ m, m < 2 → 0 + 0 * m < 2)
      ∧ (∀ m, m < 2 → (1 : Nat) ≠ 0 + 0 * m)
      ∧ (∀ m, m < 2 → leafTgt 0 0 1 0 m = 0 + 0 * m) := by
  refine ⟨by norm_num, fun m hm => by omega, fun m hm => by omega, fun m hm => ?_⟩
  show 0 + 0 * (m / 1) + 0 * (m % 1) = 0 + 0 * m
  omega

/-- **THE STRIDED BASIS LAW IS FALSE AT `posStride = 0`.** -/
theorem strideBasisClaim_fails_at_posStride_zero : ¬ StrideBasisClaim 2 2 0 0 1 0 1 3 := by
  intro h
  have hcl := h 2 le_rfl fZ
  rw [leafMatG_at_stride_zero_fixes_fZ] at hcl
  exact (f_to_vec_ne_of_code_ne 2 fZ _ (by decide)) hcl

/-! ## §8 The controls — `posStride = 2`, a non-constant table, against the real parse

Everything below runs against `lkGadgets`, the `prog_env` read out of
`FormalRV/Examples/Lookup/Lookup.prog` — not against a hand-built circuit. -/

/-- a table that is NOT constant: `T[k] = k + 1`. -/
def aenvNC : ArrEnv := [("T", fun k => k + 1)]

theorem aenvNC_is_not_constant : ¬ ∃ t0, ∀ k, k < 8 → arrAt aenvNC "T" k = t0 := by
  rintro ⟨t0, ht⟩
  have h0 : (0 : Nat) + 1 = t0 := ht 0 (by norm_num)
  have h1 : (1 : Nat) + 1 = t0 := ht 1 (by norm_num)
  omega

/-- the block's `htgt` conjunct, at `posBase = 4`, `posStride = 2`, `segLen = W = 3`. -/
theorem stride_two_htgt : ∀ m, m < 3 → leafTgt 4 2 3 0 m = 4 + 2 * m := by decide

/-- the REAL elaboration of the leaf at stride 2 — `SegCohAssemble.segLeaf_elab_gen`
    instantiated, so the fold below is the one the `.prog` actually emits. -/
theorem stride_two_leaf_elaborates_to_the_strided_fold :
    elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 2 3 0 10 6 0)
      = unrollAsc (fun k =>
          if Nat.testBit (arrAt aenvNC "T" (0 + 6)) (3 - 1 - k)
          then Circ.CX (.lit 10) (.lit (leafTgt 4 2 3 0 (3 - 1 - k)))
          else Circ.skip) 3 :=
  segLeaf_elab_gen lkGadgets 3 4 2 3 0 10 6 0 [] aenvNC 0

/-- **THE EMITTED TARGETS ARE GENUINELY `{4, 6, 8}`** — the strided set, MSB-first.
    `T[6] = 7`, so all three bits fire. -/
theorem stride_two_leaf_lits :
    cxLits (elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 2 3 0 10 6 0))
      = [(10, 8), (10, 6), (10, 4)] := by decide

/-- …and that target list IS `FormalRV/QParamSpec/Basis/Rail.lean`'s `strideWires 4 2 3`, reversed (MSB-first). -/
theorem stride_two_targets_are_strideWires :
    (cxLits (elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 2 3 0 10 6 0))).map Prod.snd
      = (FormalRV.QParamSpec.BasisRail.strideWires 4 2 3).reverse := by decide

/-- **AND IT IS NOT THE CONTIGUOUS LEAF** — same everything, `posStride = 1`, gives `{4,5,6}`. -/
theorem stride_two_leaf_is_not_the_contiguous_leaf :
    cxLits (elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 2 3 0 10 6 0))
      ≠ cxLits (elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 1 3 0 10 6 0)) := by decide

theorem the_contiguous_leaf_lits :
    cxLits (elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 1 3 0 10 6 0))
      = [(10, 6), (10, 5), (10, 4)] := by decide

/-- **AND THE TABLE IS REALLY READ** — a different row gives a different leaf. -/
theorem the_strided_leaf_depends_on_the_table_row :
    cxLits (elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 2 3 0 10 6 0))
      ≠ cxLits (elabAt lkGadgets aenvNC 3 [] (segLeaf 3 4 2 3 0 10 5 0)) := by decide

/-- the strided data map is not the contiguous one either. -/
theorem xorStride_two_is_not_xorBand :
    xorStride 4 2 3 7 (fun _ => false) 8 = true ∧ xorBand 4 3 7 (fun _ => false) 8 = false := by
  constructor
  · show (if hitS 4 2 3 7 8 then !false else false) = true
    rw [ite_eq_left ((hitFromS_eq_true_iff 4 2 3 0 7 8).mpr ⟨2, by norm_num, Nat.zero_le 2,
      by norm_num, by decide⟩)]
    rfl
  · decide

/-! ### §8a Anti-vacuity — the whole hypothesis bundle of §6 has a model at stride 2 -/

/-- the model: `d = 1`, `W = 3`, addr `[0,1)`, anc `[1,2)`, pos `{4,6,8}`, `ctlW = 10`,
    `cb = 11`, `dim = 12` — every conjunct of the block's `requires` that §6 uses. -/
theorem the_strided_layout_bundle_has_a_model :
    (0 < 2) ∧ (0 + 1 ≤ 1) ∧ (1 + 1 ≤ 4) ∧ (4 + 2 * 3 ≤ 10) ∧ (10 < 11) ∧ (11 + 2 ^ 1 ≤ 12 + 1)
      ∧ (∀ m, m < 3 → leafTgt 4 2 3 0 m = 4 + 2 * m)
      ∧ ¬ (∀ m, m < 3 → leafTgt 4 2 3 0 m = 4 + m) := by decide

/-- the input state of the model: address wire 0 set, anc wire 1 and record wire 11 clear. -/
def fS : BasisFn := fun w => decide (w = 0)

theorem segChanG_run_at_a_strided_layout_is_satisfiable :
    ∃ (d W addrB ancB posB posS sl ss ct cb wb dim : Nat) (T : Nat → Nat)
      (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      posS = 2 ∧ 1 < posS ∧ (¬ ∃ t0, ∀ k, k < 2 ^ d → T k = t0) ∧ v ≠ 0
        ∧ c_eval (segChanG dim addrB ancB (leafFamT dim W posB posS sl ss T) d ct cb wb) (v * vᴴ)
            = mix dim (recBand cb d)
                (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
                  ((QopS dim W posB posS sl ss addrB T d ct wb * v)
                    * (QopS dim W posB posS sl ss addrB T d ct wb * v)ᴴ)) := by
  refine ⟨1, 3, 0, 1, 4, 2, 3, 0, 10, 11, 6, 12, (fun k => k + 1), f_to_vec 12 fS,
    rfl, by norm_num, ?_, f_to_vec_ne_zero 12 fS, ?_⟩
  · rintro ⟨t0, ht⟩
    have h0 : (0 : Nat) + 1 = t0 := ht 0 (by norm_num)
    have h1 : (1 : Nat) + 1 = t0 := ht 1 (by norm_num)
    omega
  · refine segChanG_run_at_a_strided_layout 1 3 0 1 4 2 3 0 10 11 6 12 (fun k => k + 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      stride_two_htgt _ ?_ ?_
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [proj_false_on_f_to_vec 12 (1 + 0) (by norm_num) fS, ite_eq_right (by decide)]
    · intro r hr
      have hb := recBand_bounds 11 1 r hr
      have hr11 : r = 11 := by omega
      subst hr11
      rw [proj_false_on_f_to_vec 12 11 (by norm_num) fS, ite_eq_right (by decide)]

#print axioms strideBasisClaim_of_posStride_pos
#print axioms strideBasisClaim_fails_at_posStride_zero
#print axioms xorStride_two_is_not_xorBand
#print axioms the_strided_layout_bundle_has_a_model
#print axioms stride_two_htgt
#print axioms stride_two_leaf_elaborates_to_the_strided_fold
#print axioms stride_two_leaf_lits
#print axioms stride_two_targets_are_strideWires
#print axioms stride_two_leaf_is_not_the_contiguous_leaf
#print axioms the_strided_leaf_depends_on_the_table_row
#print axioms segChanG_run_at_a_strided_layout_is_satisfiable

end FormalRV.Examples.Lookup.StridedLeaf
