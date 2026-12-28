import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddIds
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddSupport
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromChain
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookupWords

/-!
# The three rows of `gLaRunwayAt` in sequence

This module composes lookup, runway add and unlookup, each used only through its row, into the
action of `gLaRunwayAt` (`la_chainS`, `la_chainV`, `la_chainG`, `la_chain`). It proves the frames
over the lookup's records that the runway add needs while those records wait to be forgotten
(`la_fClr`, `la_fSum`), and that after the three rows the pieces hold `runwayLookupAdd` and
everything else is as it came in (`la_final`).
-/

set_option autoImplicit false

/-! ### `gLaRunwayAt`: the three rows in sequence -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

section LAChain

variable {dim W g L P rb ob w ab anc pl ph ctrl cb tOff : Nat} {T : Nat → Nat}

/-- after the runway add: the pieces hold `runwayLookupAdd`, the entry still in the addend -/
theorem la_x2_eq (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat)
    (hY : T (tOff + getRegN z ab w) < 2 ^ W) :
    laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T z =
      setRegN (posXorN ob 1 g (L + 1) (laPreN P L ob w anc pl ph ctrl cb W z)
        (T (tOff + getRegN z ab w)) W) rb (P * L)
        (rlaN P L g (getRegN z rb (P * L)) (T (tOff + getRegN z ab w))) := by
  unfold laX2
  rw [la_A2 G z]
  unfold rwSumNO
  rw [la_sum_eq G z hY, la_x1_eq G z]

theorem la_regions (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (q : Nat) :
    (rb ≤ q ∧ q < rb + P * L) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (anc ≤ q ∧ q < anc + w) ∨ (pl ≤ q ∧ q < pl + 2 ^ (w / 2)) ∨
      (ph ≤ q ∧ q < ph + 2 ^ (w - w / 2)) ∨ q = ctrl ∨ (cb ≤ q ∧ q < cb + 2 ^ w - 1) ∨
      (cb + 2 ^ w - 1 ≤ q ∧ q < cb + laM w W) ∨
      (q < rb ∨ (rb + P * L ≤ q ∧ q < ob) ∨ (ob + P * (L + 1) ≤ q ∧ q < anc) ∨
        (anc + w ≤ q ∧ q < pl) ∨ (pl + 2 ^ (w / 2) ≤ q ∧ q < ph) ∨
        (ph + 2 ^ (w - w / 2) ≤ q ∧ q < ctrl) ∨
        (ctrl < q ∧ q < cb) ∨ cb + laM w W ≤ q) := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have := Nat.two_pow_pos w
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  omega

/-- the unlookup admits the word after the runway add -/
theorem la_A3 (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat)
    (hY : T (tOff + getRegN z ab w) < 2 ^ W) :
    unlPreN W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab pl ph tOff (cb + 2 ^ w - 1) T
      (laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T z) =
      laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T z := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have := Nat.two_pow_pos w
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  have hinj : PosInj ob 1 g (L + 1) W := la_posInj hg hgL
  rw [la_x2_eq G z hY]
  have hga : getRegN (setRegN (posXorN ob 1 g (L + 1)
      (laPreN P L ob w anc pl ph ctrl cb W z) (T (tOff + getRegN z ab w)) W) rb (P * L)
      (rlaN P L g (getRegN z rb (P * L)) (T (tOff + getRegN z ab w)))) ab w = getRegN z ab w :=
    getRegN_congr (fun j hj ↦ by
      rw [testBit_setRegN_out (by omega), testBit_posXorN_off _ _ _ _ _ _ W _ (fun i hi he ↦ by
        have := la_pos_band G hi; omega), laPre_keep G z _ (Or.inr (Or.inl ⟨by omega, by omega⟩))])
  unfold unlPreN
  rw [hga]
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ i, i < W ∧ q = posWireN ob 1 g (L + 1) i
  · obtain ⟨i, hi, rfl⟩ := hq
    have o := la_pos_band G hi
    rw [testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hi, testBit_setRegN_out (by omega),
      testBit_posXorN_at _ _ _ _ _ _ W _ hinj hi,
      laPre_zero G z _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))]
    simp
  · push Not at hq
    rw [testBit_posSetN_off _ _ _ _ _ _ _ q hq]
    rcases la_regions G q with h | h | h | h | h | h | h | h | h <;>
      simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
        testBit_posXorN_off _ _ _ _ _ _ W q hq, laPre_zero G z]

/-- after the three rows: the pieces hold `runwayLookupAdd`, everything else as it came in -/
theorem la_final (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) (z : Nat)
    (hY : T (tOff + getRegN z ab w) < 2 ^ W) :
    laX3 P L g rb ob w W ab anc pl ph ctrl tOff cb T z =
      setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T z) cb (cb + laM w W - cb) 0 := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have := Nat.two_pow_pos w
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  have hinj : PosInj ob 1 g (L + 1) W := la_posInj hg hgL
  unfold laX3
  rw [la_x2_eq G z hY]
  unfold unlQN laQN
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ i, i < W ∧ q = posWireN ob 1 g (L + 1) i
  · obtain ⟨i, hi, rfl⟩ := hq
    have o := la_pos_band G hi
    simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
      testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hi, laClrN]
  · push Not at hq
    rcases la_regions G q with h | h | h | h | h | h | h | h | h <;>
      simp (disch := omega) only [laClrN, laPreN, testBit_setRegN_out, testBit_setRegN_in,
        Nat.zero_testBit, testBit_posSetN_off _ _ _ _ _ _ _ q hq,
        testBit_posXorN_off _ _ _ _ _ _ W q hq]

theorem la_lt (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) {z : Nat} (hz : z < 2 ^ dim) :
    laPreN P L ob w anc pl ph ctrl cb W z < 2 ^ dim ∧
    laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z < 2 ^ dim ∧
    laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T z < 2 ^ dim := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have := Nat.two_pow_pos w
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  have h0 : laPreN P L ob w anc pl ph ctrl cb W z < 2 ^ dim :=
    setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega))
      (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have h1 : laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z < 2 ^ dim :=
    setRegN_lt (posXorN_lt (setRegN_lt h0 (by omega)) (fun i hi ↦ by
      have := la_pos_band G hi; omega)) (by omega)
  exact ⟨h0, h1, setRegN_lt (rwClear_lt h1 (by omega)) (by omega)⟩

/-! #### Frames over the lookup's records -/

/-- the carry clear neither reads nor writes the lookup's records -/
theorem la_fClr (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) :
    BandFrame (fun x ↦ rwClearN P L ob x) cb (cb + 2 ^ w - 1) := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  exact bandFrame_setRegSN0 _ _ _ _ _ (Nat.succ_pos L) (fun i hi ↦ Or.inl (by
    have := Nat.mul_le_mul_left (L + 1) (show i + 1 ≤ P by omega)
    have e2 : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
    rw [Nat.mul_add, Nat.mul_one] at this
    omega))

/-- the runway sum neither reads nor writes the lookup's records -/
theorem la_fSum0 (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) :
    BandFrame (fun x ↦ rwSumNO P L rb ob x) cb (cb + 2 ^ w - 1) := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have e2 : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
  refine bandFrame_setRegN_dep rb (P * L) cb _ (fun y ↦ rwSumSO L rb ob y P)
    (Or.inl (by omega)) (fun x y hxy ↦ ?_)
  show rwSumSO L rb ob x P = rwSumSO L rb ob y P
  unfold rwSumSO
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  have h1 : k * L + L ≤ P * L := by
    have := Nat.mul_le_mul_right L (show k + 1 ≤ P by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have h2 : (L + 1) * k + (L + 1) ≤ (L + 1) * P := by
    have := Nat.mul_le_mul_left (L + 1) (show k + 1 ≤ P by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have e3 : k * (L + 1) = (L + 1) * k := Nat.mul_comm _ _
  unfold rwTermO
  rw [getRegN_congr (fun j hj ↦ hxy _ (Or.inl (by omega))),
    getRegN_congr (y := y) (fun j hj ↦ hxy (ob + k * (L + 1) + j) (Or.inl (by omega)))]

theorem la_fSum (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) :
    BandFrame (fun x ↦ rwSumNO P L rb ob (rwClearN P L ob x)) cb (cb + 2 ^ w - 1) :=
  (la_fClr G).comp (la_fSum0 G)

theorem la_fPreU (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) :
    BandFrame (unlPreN W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab pl ph tOff
      (cb + 2 ^ w - 1) T) cb (cb + 2 ^ w - 1) := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have hinj : PosInj ob 1 g (L + 1) W := la_posInj hg hgL
  have hh := ((bandFrame_setRegN pl (2 ^ (w / 2)) 0 cb (cb + 2 ^ w - 1) (Or.inl (by omega))).comp
    (bandFrame_setRegN ph (2 ^ (w - w / 2)) 0 cb (cb + 2 ^ w - 1) (Or.inl (by omega)))).comp
    (bandFrame_setRegN (cb + 2 ^ w - 1) (W + pprM (w / 2) + pprM (w - w / 2)) 0 cb
      (cb + 2 ^ w - 1) (Or.inr le_rfl))
  exact bandFrame_posXor hinj (fun i hi ↦ Or.inl (by have := la_pos_band G hi; omega)) _ hh _
    (fun x y hxy ↦ by
      rw [posGetN_congr (fun i hi ↦ hh.2 x y hxy _ (Or.inl (by have := la_pos_band G hi; omega))),
        getRegN_congr (y := y) (fun j hj ↦ hxy _ (Or.inl (by omega)))])

theorem la_fOutU (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb) :
    BandFrame (fun x ↦ setRegN (unlQN W ob 1 g (L + 1) (w / 2) (w - w / 2) pl ph x)
      (cb + 2 ^ w - 1) (cb + laM w W - (cb + 2 ^ w - 1)) 0) cb (cb + 2 ^ w - 1) := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have hinj : PosInj ob 1 g (L + 1) W := la_posInj hg hgL
  have hh := (bandFrame_setRegN pl (2 ^ (w / 2)) 0 cb (cb + 2 ^ w - 1) (Or.inl (by omega))).comp
    (bandFrame_setRegN ph (2 ^ (w - w / 2)) 0 cb (cb + 2 ^ w - 1) (Or.inl (by omega)))
  have hq := bandFrame_posXor hinj (fun i hi ↦ Or.inl (by have := la_pos_band G hi; omega)) _ hh
    (fun x ↦ Nat.xor (posGetN ob 1 g (L + 1)
      (setRegN (setRegN x pl (2 ^ (w / 2)) 0) ph (2 ^ (w - w / 2)) 0) W) 0)
    (fun x y hxy ↦ by
      show Nat.xor (posGetN ob 1 g (L + 1)
          (setRegN (setRegN x pl (2 ^ (w / 2)) 0) ph (2 ^ (w - w / 2)) 0) W) 0 =
        Nat.xor (posGetN ob 1 g (L + 1)
          (setRegN (setRegN y pl (2 ^ (w / 2)) 0) ph (2 ^ (w - w / 2)) 0) W) 0
      rw [posGetN_congr (x := setRegN (setRegN x pl (2 ^ (w / 2)) 0) ph (2 ^ (w - w / 2)) 0)
        (y := setRegN (setRegN y pl (2 ^ (w / 2)) 0) ph (2 ^ (w - w / 2)) 0)
        (fun i hi ↦ hh.2 x y hxy _ (Or.inl (by have := la_pos_band G hi; omega)))])
  exact hq.comp (bandFrame_setRegN _ _ 0 cb (cb + 2 ^ w - 1) (Or.inr le_rfl))

/-! #### The chain -/

/-- **The three steps compose, the lookup given by its step alone**: on inputs precomposed
with any word map `v`, a command that takes the superposition of the inputs to the superposition
of the words after the lookup (`laX1`), its records forgotten, followed by the runway add and
the unlookup through their rows. The lookup's own row is not read, so any lookup with this step
composes: GE2021's unary one (`la_chainV`) and a lookup with another work band. -/
theorem la_chainS (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb)
    (hTW : ∀ a, a < 2 ^ w → T (tOff + a) < 2 ^ W) (C1 C2 C3 : BaseCom dim)
    (inp2 : Nat → Nat) (h2 : PairAction C2 inp2 (fun z ↦ word dim (rwSumNO P L rb ob (inp2 z))))
    (hI : BandFrame inp2 cb (cb + 2 ^ w - 1))
    (hS : BandFrame (fun x ↦ rwSumNO P L rb ob (inp2 x)) cb (cb + 2 ^ w - 1))
    (v : Nat → Nat) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (hfix : ∀ z, inp2 (laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z)) =
      laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z))
    (h3 : MargAction C3
      (unlPreN W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab pl ph tOff (cb + 2 ^ w - 1) T)
      (restWires dim (gapWires dim (cb + 2 ^ w - 1)
        (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2))))
      (fun z ↦ setRegN (unlQN W ob 1 g (L + 1) (w / 2) (w - w / 2) pl ph z)
        (cb + 2 ^ w - 1) (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2) -
          (cb + 2 ^ w - 1)) 0))
    (α : Nat → ℂ)
    (s1 : forgetRest dim (restWires dim (gapWires dim cb (cb + 2 ^ w - 1)))
        (c_eval C1 (wordKet dim (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α *
          (wordKet dim (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z)) α *
        (wordKet dim (fun z ↦ laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z)) α)ᴴ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + laM w W)))
      (c_eval (Com.useq C1 (Com.useq C2 C3))
        (wordKet dim (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α *
          (wordKet dim (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T (v z)) cb
          (cb + laM w W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T (v z)) cb
          (cb + laM w W - cb) 0) α)ᴴ := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos w
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  have eHI : cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2) = cb + laM w W := by
    rw [hM]; omega
  rw [eHI] at h3
  have hY : ∀ z, T (tOff + getRegN z ab w) < 2 ^ W := fun z ↦ hTW _ (getRegN_lt z ab w)
  have hR1 : ∀ v ∈ restWires dim (gapWires dim cb (cb + 2 ^ w - 1)),
      cb ≤ v ∧ v < cb + 2 ^ w - 1 := fun v hv ↦ (mem_gapRest (by omega) v).mp hv
  have hR2 : ∀ v ∈ restWires dim (gapWires dim (cb + 2 ^ w - 1) (cb + laM w W)),
      cb + 2 ^ w - 1 ≤ v ∧ v < cb + laM w W := fun v hv ↦ (mem_gapRest (by omega) v).mp hv
  have fSum := la_fSum G
  have fPre := la_fPreU (tOff := tOff) (T := T) G
  have fOut := la_fOutU G
  have hρ1 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C1 _
    (wordKet_posSemidef dim (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α)
  have s2 := (MargAction.of_pair h2).afterS (fun x ↦ inp2 x = x) (by simp)
    (gapRest_lt (by omega)) (fun v hv ↦ hI.setFrame (hR1 v hv).1 (hR1 v hv).2)
    (fun _ _ hx ↦ hx) (fun x _ _ v hv ↦ hS.1 x v (hR1 v hv).1 (hR1 v hv).2)
    (fun x _ _ ↦ hS.clr _ hR1 x) (fun _ _ _ v hv ↦ by simp at hv) _ hρ1 α
    (fun z ↦ laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z))
    (fun z hz ↦ ⟨(la_lt G (hv z hz)).2.1, hfix z⟩) s1
  rw [List.nil_append] at s2
  have hx2 : (fun z ↦ rwSumNO P L rb ob
      (inp2 (laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z)))) =
      fun z ↦ laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T (v z) :=
    funext (fun z ↦ by rw [hfix z]; unfold laX2; rw [la_A2 G (v z)])
  rw [hx2] at s2
  have hρ2 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C2 _ hρ1
  have s3 := h3.afterS
    (fun x ↦ unlPreN W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab pl ph tOff
      (cb + 2 ^ w - 1) T x = x) (gapRest_lt (by omega)) (gapRest_lt (by omega))
    (fun v hv ↦ fPre.setFrame (hR1 v hv).1 (hR1 v hv).2) (fun _ _ hx ↦ hx)
    (fun x _ _ v hv ↦ fOut.1 x v (hR1 v hv).1 (hR1 v hv).2)
    (fun x _ _ ↦ fOut.clr _ hR1 x)
    (fun x _ _ v hv ↦ by
      have := hR2 v hv
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
    _ hρ2 α (fun z ↦ laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T (v z))
    (fun z hz ↦ ⟨(la_lt G (hv z hz)).2.2, la_A3 G (v z) (hY (v z))⟩) s2
  have hfun : (fun z ↦ setRegN (unlQN W ob 1 g (L + 1) (w / 2) (w - w / 2) pl ph
      (laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T (v z))) (cb + 2 ^ w - 1)
      (cb + laM w W - (cb + 2 ^ w - 1)) 0) =
      (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T (v z)) cb
        (cb + laM w W - cb) 0) :=
    funext (fun z ↦ la_final G (v z) (hY (v z)))
  rw [c_eval_useq, c_eval_useq, forgetRest_perm dim (gapRest_split2 (a := cb)
    (b := cb + 2 ^ w - 1) (by omega) (by omega) (show cb + laM w W ≤ dim by omega)), s3, hfun]

/-- **The three rows compose**, on inputs precomposed with any word map `v`: lookup, runway
add, unlookup, each only through its row. The runway row's input map `inp2` is any map that
neither reads nor writes the lookup's records and fixes the word the lookup produced. -/
theorem la_chainV (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb)
    (hTW : ∀ a, a < 2 ^ w → T (tOff + a) < 2 ^ W) (C1 C2 C3 : BaseCom dim)
    (h1 : MargAction C1 (uqPreN anc cb w) (restWires dim (gapWires dim cb (cb + 2 ^ w - 1)))
      (fun z ↦ setRegN (uqQN W ob 1 g (L + 1) ab anc ctrl 0 tOff w T z) cb
        (cb + 2 ^ w - 1 - cb) 0))
    (inp2 : Nat → Nat) (h2 : PairAction C2 inp2 (fun z ↦ word dim (rwSumNO P L rb ob (inp2 z))))
    (hI : BandFrame inp2 cb (cb + 2 ^ w - 1))
    (hS : BandFrame (fun x ↦ rwSumNO P L rb ob (inp2 x)) cb (cb + 2 ^ w - 1))
    (v : Nat → Nat) (hv : ∀ z, z < 2 ^ dim → v z < 2 ^ dim)
    (hfix : ∀ z, inp2 (laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z)) =
      laX1 P L g ob w W ab anc pl ph ctrl tOff cb T (v z))
    (h3 : MargAction C3
      (unlPreN W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab pl ph tOff (cb + 2 ^ w - 1) T)
      (restWires dim (gapWires dim (cb + 2 ^ w - 1)
        (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2))))
      (fun z ↦ setRegN (unlQN W ob 1 g (L + 1) (w / 2) (w - w / 2) pl ph z)
        (cb + 2 ^ w - 1) (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2) -
          (cb + 2 ^ w - 1)) 0))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + laM w W)))
      (c_eval (Com.useq C1 (Com.useq C2 C3))
        (wordKet dim (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α *
          (wordKet dim (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T (v z)) cb
          (cb + laM w W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T (v z)) cb
          (cb + laM w W - cb) 0) α)ᴴ := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos w
  have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
  have hR1 : ∀ v ∈ restWires dim (gapWires dim cb (cb + 2 ^ w - 1)),
      cb ≤ v ∧ v < cb + 2 ^ w - 1 := fun v hv ↦ (mem_gapRest (by omega) v).mp hv
  exact la_chainS G hTW C1 C2 C3 inp2 h2 hI hS v hv hfix h3 α
    (h1.on_wordKet (gapRest_lt (by omega))
      (fun z ↦ laPreN P L ob w anc pl ph ctrl cb W (v z)) α
      (fun z hz ↦ ⟨(la_lt (tOff := tOff) (T := T) G (hv z hz)).1, la_A1 G (v z)⟩)
      (fun z _ q hq ↦ by
        have := hR1 q hq
        simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit]))

/-- **The three rows compose**: lookup, runway add, unlookup, each only through its row.
The runway row's input map `inp2` is any map that neither reads nor writes the lookup's
records and fixes the word the lookup produced. -/
theorem la_chainG (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb)
    (hTW : ∀ a, a < 2 ^ w → T (tOff + a) < 2 ^ W) (C1 C2 C3 : BaseCom dim)
    (h1 : MargAction C1 (uqPreN anc cb w) (restWires dim (gapWires dim cb (cb + 2 ^ w - 1)))
      (fun z ↦ setRegN (uqQN W ob 1 g (L + 1) ab anc ctrl 0 tOff w T z) cb
        (cb + 2 ^ w - 1 - cb) 0))
    (inp2 : Nat → Nat) (h2 : PairAction C2 inp2 (fun z ↦ word dim (rwSumNO P L rb ob (inp2 z))))
    (hI : BandFrame inp2 cb (cb + 2 ^ w - 1))
    (hS : BandFrame (fun x ↦ rwSumNO P L rb ob (inp2 x)) cb (cb + 2 ^ w - 1))
    (hfix : ∀ z, inp2 (laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z) =
      laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z)
    (h3 : MargAction C3
      (unlPreN W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab pl ph tOff (cb + 2 ^ w - 1) T)
      (restWires dim (gapWires dim (cb + 2 ^ w - 1)
        (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2))))
      (fun z ↦ setRegN (unlQN W ob 1 g (L + 1) (w / 2) (w - w / 2) pl ph z)
        (cb + 2 ^ w - 1) (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2) -
          (cb + 2 ^ w - 1)) 0))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + laM w W)))
      (c_eval (Com.useq C1 (Com.useq C2 C3))
        (wordKet dim (laPreN P L ob w anc pl ph ctrl cb W) α *
          (wordKet dim (laPreN P L ob w anc pl ph ctrl cb W) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T z) cb
          (cb + laM w W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T z) cb
          (cb + laM w W - cb) 0) α)ᴴ := by
  exact la_chainV G hTW C1 C2 C3 h1 inp2 h2 hI hS id (fun _ h ↦ h) hfix h3 α

/-- **The three rows compose**: lookup, runway add, unlookup, each only through its row. -/
theorem la_chain (G : LAGeom dim W g L P rb ob w ab anc pl ph ctrl cb)
    (hTW : ∀ a, a < 2 ^ w → T (tOff + a) < 2 ^ W) (C1 C2 C3 : BaseCom dim)
    (h1 : MargAction C1 (uqPreN anc cb w) (restWires dim (gapWires dim cb (cb + 2 ^ w - 1)))
      (fun z ↦ setRegN (uqQN W ob 1 g (L + 1) ab anc ctrl 0 tOff w T z) cb
        (cb + 2 ^ w - 1 - cb) 0))
    (h2 : PairAction C2 (fun z ↦ rwClearN P L ob z)
      (fun z ↦ word dim (rwSumNO P L rb ob (rwClearN P L ob z))))
    (h3 : MargAction C3
      (unlPreN W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab pl ph tOff (cb + 2 ^ w - 1) T)
      (restWires dim (gapWires dim (cb + 2 ^ w - 1)
        (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2))))
      (fun z ↦ setRegN (unlQN W ob 1 g (L + 1) (w / 2) (w - w / 2) pl ph z)
        (cb + 2 ^ w - 1) (cb + 2 ^ w - 1 + W + pprM (w / 2) + pprM (w - w / 2) -
          (cb + 2 ^ w - 1)) 0))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + laM w W)))
      (c_eval (Com.useq C1 (Com.useq C2 C3))
        (wordKet dim (laPreN P L ob w anc pl ph ctrl cb W) α *
          (wordKet dim (laPreN P L ob w anc pl ph ctrl cb W) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T z) cb
          (cb + laM w W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (laQN P L g rb ob w ab anc pl ph ctrl tOff T z) cb
          (cb + laM w W - cb) 0) α)ᴴ := by
  exact la_chainG G hTW C1 C2 C3 h1 (fun z ↦ rwClearN P L ob z) h2 (la_fClr G) (la_fSum G)
    (la_A2 G) h3 α

#verify_clean la_A3
#verify_clean la_final
#verify_clean la_fSum0
#verify_clean la_chainS
#verify_clean la_chainV
#verify_clean la_chainG
#verify_clean la_chain

end LAChain

end FormalRV.Audit.SharedGadgets.FullState
