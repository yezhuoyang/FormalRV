import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundChain
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Cascade

/-!
# Round's label maps and sign phases

This module defines the round's four label maps and sign phases (`piA`, `piS`, `piB`, `phV`, `phB`) and the
facts `round_chain` needs about them: which wires each map keeps, that each map and phase reads only wires off
HalfA's record band (`piA_congr`, `piS_congr`, `piB_congr`, `phV_congr`, `phB_congr`), and the canonical
reading of a label carrying the vent's record word (`canonV`). `RLink` and `SwapT` are the vent's placement
and the swap's word map.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareConstAddCoherent (mem_strideWires writeBits_ite1)
open HoareUnloop3RoundLowering (ventBase ventValues halfBValues withCb withCb_ne)
open HoareLoop4LawNumeric (bindValues)
open HoareAddNoCarryCoherent (recs mem_recs)
open ReadoutGraphSupport (Meets)

/-! ### The callee value maps -/

/-- HalfB's values at saved bits `ms`. -/
def vbOf (v : String → Nat) (ms : Nat) : String → Nat := bindValues (halfBValues v) "ms" ms

/-- The vent's values at record word `R`. -/
def vvOf (v : String → Nat) (R : Nat) : String → Nat := bindValues (ventValues v) "mr" R

theorem vb_ne (v : String → Nat) (ms : Nat) (s : String) (h1 : s ≠ "cb") (h2 : s ≠ "ms") :
    vbOf v ms s = v s := by
  simp only [vbOf, bindValues, if_neg h2, halfBValues, withCb_ne v _ s h1]

theorem vb_cb (v : String → Nat) (ms : Nat) : vbOf v ms "cb" = hEnd v := by
  simp [vbOf, bindValues, halfBValues, withCb, hEnd]

theorem vb_ms (v : String → Nat) (ms : Nat) : vbOf v ms "ms" = ms := by
  simp [vbOf, bindValues]

theorem vb_bw (v : String → Nat) (ms : Nat) : bandWidth (vbOf v ms) = bandWidth v := by
  unfold bandWidth
  rw [vb_ne v ms "w3" (by decide) (by decide), vb_ne v ms "ell" (by decide) (by decide)]

theorem vb_dlogLo (v : String → Nat) (ms : Nat) : dlogLo (vbOf v ms) = dlogLo v := by
  unfold dlogLo
  simp only [vb_ne v ms "dlogBase" (by decide) (by decide), vb_ne v ms "W3a" (by decide)
    (by decide), vb_ne v ms "u2" (by decide) (by decide), vb_ne v ms "w3" (by decide) (by decide)]

theorem vv_fields (v : String → Nat) (R : Nat) :
    vvOf v R "mBase" = ventBase v ∧ vvOf v R "stride" = 1 ∧ vvOf v R "width" = v "ell" + 1 ∧
    vvOf v R "tgtBase" = v "helpBase" + 1 ∧ vvOf v R "tgtStride" = 3 ∧ vvOf v R "mr" = R ∧
    vvOf v R "dim" = v "dim" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [vvOf, bindValues, ventValues]

/-! ### Bands -/

/-- HalfA's record band. -/
def bandA (v : String → Nat) : List Nat := recs (v "cb") (v "W3b" * bandWidth v)

/-- HalfB's record band. -/
def bandB (v : String → Nat) (ms : Nat) : List Nat :=
  recs (vbOf v ms "cb") (vbOf v ms "W3b" * bandWidth (vbOf v ms))

theorem mem_bandA (v : String → Nat) (w : Nat) :
    w ∈ bandA v ↔ v "cb" ≤ w ∧ w < v "cb" + v "W3b" * bandWidth v := by
  unfold bandA; rw [mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨w - v "cb", by omega, by omega⟩

theorem mem_bandB (v : String → Nat) (ms w : Nat) :
    w ∈ bandB v ms ↔ hEnd v ≤ w ∧ w < hEnd v + v "W3b" * bandWidth v := by
  unfold bandB
  rw [mem_recs, vb_cb, vb_bw, vb_ne v ms "W3b" (by decide) (by decide)]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨w - hEnd v, by omega, by omega⟩

/-! ### Maps and phases -/

/-- The vent's record cells. -/
def LVc (v : String → Nat) (R : Nat) : List (Nat × Bool) := QParamSpec.Hoare.wordBandCells (ventBase v) (v "ell" + 1) R

/-- HalfA's exit map. -/
noncomputable def piA (v : String → Nat) (tanf : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  hLab v (bitWord f (v "dim")) (xW v f) (rW v f) (accN v tanf (xW v f) (rW v f) (v "W3b"))

/-- The swap's word map. -/
def swT (v : String → Nat) (z : Nat) : Nat :=
  GEFullStatePilot.swapRegSN z (v "resBase" + 1) 3 (v "helpBase" + 1) 3 (v "ell" + 1)

/-- The swap's label map. -/
def piS (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  fun q ↦ (swT v (bitWord f (v "dim"))).testBit q

/-- HalfB's exit map. -/
noncomputable def piB (v : String → Nat) (ms : Nat) (tanf : Nat → Nat) (f : Nat → Bool) :
    Nat → Bool :=
  hLabB (vbOf v ms) (vbOf v ms "ms") (bitWord f (v "dim")) (xW (vbOf v ms) f) (rW (vbOf v ms) f)
    (accNB (vbOf v ms) tanf (aW (vbOf v ms) f) (xW (vbOf v ms) f) (rW (vbOf v ms) f) (v "W3b"))

/-- The vent's sign on a label. -/
noncomputable def phV (v : String → Nat) (R : Nat) (f : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ HoareVentFull.cnt (vvOf v R) (bitWord f (v "dim")) (v "ell" + 1)

/-- HalfB's wrap phase on a label. -/
noncomputable def phB (v : String → Nat) (ms : Nat) (tanf : Nat → Nat) (f : Nat → Bool) : ℂ :=
  phiK (vbOf v ms) tanf (vbOf v ms "ms") (aW (vbOf v ms) f) (xW (vbOf v ms) f) (rW (vbOf v ms) f)
    (v "W3b")

/-- The low residue word a label holds (the swap moves it to the accumulator). -/
def resLow (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun k ↦ f (v "resBase" + 1 + 3 * k)) (v "ell" + 1)

/-- The vent's record band sits between the half registers and HalfA's records; the swapped
residue slots sit below the accumulator. -/
structure RLink (v : String → Nat) : Prop where
  vent_lo : v "top" ≤ ventBase v
  vent_hi : ventBase v + (v "ell" + 1) ≤ v "cb"
  res_help2 : v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase"

/-- The swap's word map, as its parsed row states it. -/
structure SwapT (v : String → Nat) : Prop where
  res : ∀ z, ∀ i < v "ell" + 1,
    (swT v z).testBit (v "resBase" + 1 + 3 * i) = z.testBit (v "helpBase" + 1 + 3 * i)
  help : ∀ z, ∀ i < v "ell" + 1,
    (swT v z).testBit (v "helpBase" + 1 + 3 * i) = z.testBit (v "resBase" + 1 + 3 * i)
  off : ∀ z q, (∀ i < v "ell" + 1, q ≠ v "resBase" + 1 + 3 * i) →
    (∀ i < v "ell" + 1, q ≠ v "helpBase" + 1 + 3 * i) → (swT v z).testBit q = z.testBit q

/-! ### HalfA's map -/

section halfA
variable (v : String → Nat) (tanf : Nat → Nat) (h : HLay v)
include h

theorem xW_congr (f f' : Nat → Bool) (hoff : ∀ w, w < v "dim" → w < v "top" → f w = f' w) :
    xW v f = xW v f' := by
  have hh := h.all
  exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hoff _ (by omega) (by omega))

theorem rW_congr (f f' : Nat → Bool) (hoff : ∀ w, w < v "dim" → w < v "top" → f w = f' w) :
    rW v f = rW v f' := by
  have hh := h.all
  exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hoff _ (by omega) (by omega))

theorem piA_off (f : Nat → Bool) (hf : Meets (cellsA v) f) (q : Nat) (hq : q < v "dim")
    (hn : ¬ (v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
      (q - (v "helpBase" + 1)) % 3 = 0)) : piA v tanf f q = f q := by
  unfold piA
  rw [hLab_acc v h _ _ _ _ 0 q hn]
  exact canonA v f hf q hq

theorem piA_rail1 (f : Nat → Bool) (i : Nat) (hi : i < v "ell" + 1) :
    piA v tanf f (v "helpBase" + 1 + 3 * i) =
      (accN v tanf (xW v f) (rW v f) (v "W3b")).testBit i := by
  unfold piA
  exact hLab_rail1 v h _ _ _ _ i hi

theorem piA_congr (f f' : Nat → Bool) (hoff : ∀ w, w < v "dim" → f w = f' w) :
    ∀ w, w < v "dim" → piA v tanf f w = piA v tanf f' w := by
  intro w _
  have hb : bitWord f (v "dim") = bitWord f' (v "dim") :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ hoff
  unfold piA
  rw [hb, xW_congr v h f f' (fun q hq _ ↦ hoff q hq), rW_congr v h f f' (fun q hq _ ↦ hoff q hq)]

end halfA

/-! ### The vent -/

theorem canonV (v : String → Nat) (R : Nat) (f : Nat → Bool) (hf : Meets (LVc v R) f) (q : Nat)
    (hq : q < v "dim") : HoareVentFull.lab (vvOf v R) (bitWord f (v "dim")) q = f q := by
  have hw := (meets_wc _ _ _ f).mp hf
  obtain ⟨e1, e2, e3, -, -, e6, e7⟩ := vv_fields v R
  unfold HoareVentFull.lab
  rw [e1, e2, e3, e6, e7, writeBits_ite1, writeBits_ite1]
  by_cases c1 : ventBase v ≤ q ∧ q < ventBase v + (v "ell" + 1)
  · rw [if_pos c1, ← hw _ (by omega), show ventBase v + (q - ventBase v) = q by omega]
  · rw [if_neg c1, if_pos (by omega), Nat.sub_zero, testBit_bitWord _ _ _ hq]

theorem phV_congr (v : String → Nat) (R : Nat) (h : HLay v) (f f' : Nat → Bool)
    (hoff : ∀ w, w < v "dim" → w ∉ bandA v → f w = f' w) : phV v R f = phV v R f' := by
  have hh := h.all
  obtain ⟨-, -, -, e4, e5, -, -⟩ := vv_fields v R
  unfold phV
  congr 1
  unfold HoareVentFull.cnt
  congr 1
  apply List.filter_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [e4, e5, testBit_bitWord _ _ _ (by omega), testBit_bitWord _ _ _ (by omega),
    hoff _ (by omega) (by rw [mem_bandA]; omega)]

/-! ### The swap -/

section swap
variable (v : String → Nat) (hT : SwapT v) (h : HLay v)
include hT h

theorem piS_res (f : Nat → Bool) (i : Nat) (hi : i < v "ell" + 1) :
    piS v f (v "resBase" + 1 + 3 * i) = f (v "helpBase" + 1 + 3 * i) := by
  have hh := h.all
  unfold piS
  rw [hT.res _ i hi, testBit_bitWord _ _ _ (by omega)]

theorem piS_help (f : Nat → Bool) (i : Nat) (hi : i < v "ell" + 1) :
    piS v f (v "helpBase" + 1 + 3 * i) = f (v "resBase" + 1 + 3 * i) := by
  have hh := h.all
  unfold piS
  rw [hT.help _ i hi, testBit_bitWord _ _ _ (by omega)]

theorem piS_off (f : Nat → Bool) (q : Nat) (hq : q < v "dim")
    (h1 : ∀ i < v "ell" + 1, q ≠ v "resBase" + 1 + 3 * i)
    (h2 : ∀ i < v "ell" + 1, q ≠ v "helpBase" + 1 + 3 * i) : piS v f q = f q := by
  unfold piS
  rw [hT.off _ q h1 h2, testBit_bitWord _ _ _ hq]

theorem piS_keepA (f : Nat → Bool) (w : Nat) (hw : w ∈ bandA v) : piS v f w = f w := by
  have hh := h.all
  have := (mem_bandA v w).mp hw
  exact piS_off v hT h f w (by omega) (fun i hi ↦ by omega) (fun i hi ↦ by omega)

theorem piS_congr (f f' : Nat → Bool) (hoff : ∀ w, w < v "dim" → w ∉ bandA v → f w = f' w) :
    ∀ w, w < v "dim" → w ∉ bandA v → piS v f w = piS v f' w := by
  have hh := h.all
  intro w hw hwn
  have offA (q : Nat) (hq : q < v "top") : f q = f' q :=
    hoff q (by omega) (by rw [mem_bandA]; omega)
  by_cases c1 : ∃ i < v "ell" + 1, w = v "resBase" + 1 + 3 * i
  · obtain ⟨i, hi, rfl⟩ := c1
    rw [piS_res v hT h f i hi, piS_res v hT h f' i hi, offA _ (by omega)]
  by_cases c2 : ∃ i < v "ell" + 1, w = v "helpBase" + 1 + 3 * i
  · obtain ⟨i, hi, rfl⟩ := c2
    rw [piS_help v hT h f i hi, piS_help v hT h f' i hi, offA _ (by omega)]
  push Not at c1 c2
  rw [piS_off v hT h f w hw c1 c2, piS_off v hT h f' w hw c1 c2]
  exact hoff w hw hwn

end swap

/-! ### HalfB's map -/

section halfB
variable (v : String → Nat) (ms : Nat) (tanf : Nat → Nat) (h : HLay v)
  (hB : HLayB (vbOf v ms))
include h hB

theorem vb_links :
    vbOf v ms "top" = v "top" ∧ vbOf v ms "cb" = v "cb" + v "W3b" * bandWidth v ∧
    vbOf v ms "dim" = v "dim" ∧ vbOf v ms "W3b" = v "W3b" ∧ bandWidth (vbOf v ms) = bandWidth v :=
  ⟨vb_ne v ms "top" (by decide) (by decide), by rw [vb_cb]; rfl,
    vb_ne v ms "dim" (by decide) (by decide), vb_ne v ms "W3b" (by decide) (by decide),
    vb_bw v ms⟩

theorem piB_keepA (f : Nat → Bool) (w : Nat) (hw : w ∈ bandA v) : piB v ms tanf f w = f w := by
  have hh := h.all
  have hb := hB.all
  obtain ⟨l1, l2, l3, l4, l5⟩ := vb_links v ms h hB
  have := (mem_bandA v w).mp hw
  unfold piB
  rw [hLabB_ite]
  simp (disch := omega) only [if_pos, if_neg, if_true, if_false, Nat.sub_zero]
  exact testBit_bitWord _ _ _ (by omega)

theorem piB_congr (f f' : Nat → Bool) (hoff : ∀ w, w < v "dim" → w ∉ bandA v → f w = f' w) :
    ∀ w, w < v "dim" → w ∉ bandA v → piB v ms tanf f w = piB v ms tanf f' w := by
  have hh := h.all
  have hb := hB.all
  obtain ⟨l1, l2, l3, l4, l5⟩ := vb_links v ms h hB
  intro w hw hwn
  have offT (q : Nat) (hq : q < vbOf v ms "top") : f q = f' q :=
    hoff q (by omega) (by rw [mem_bandA]; omega)
  have hx : xW (vbOf v ms) f = xW (vbOf v ms) f' :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ offT _ (by omega))
  have hr : rW (vbOf v ms) f = rW (vbOf v ms) f' :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ offT _ (by omega))
  have ha : aW (vbOf v ms) f = aW (vbOf v ms) f' :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ offT _ (by omega))
  unfold piB
  rw [hx, hr, ha, hLabB_ite, hLabB_ite]
  by_cases c10 : hEnd (vbOf v ms) ≤ w ∧ w < hEnd (vbOf v ms) + (vbOf v ms "dim" - hEnd (vbOf v ms))
  · have e : (bitWord f (v "dim") >>> hEnd (vbOf v ms)).testBit (w - hEnd (vbOf v ms)) =
        (bitWord f' (v "dim") >>> hEnd (vbOf v ms)).testBit (w - hEnd (vbOf v ms)) := by
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        show hEnd (vbOf v ms) + (w - hEnd (vbOf v ms)) = w by omega,
        testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw]
      exact hoff w hw hwn
    simp only [if_pos c10]
    rw [e]
  · simp only [if_neg c10]
    by_cases c11 : 0 ≤ w ∧ w < 0 + vbOf v ms "cb"
    · rw [Nat.sub_zero, testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw, hoff w hw hwn]
    · simp only [if_neg c11]

theorem phB_congr (f f' : Nat → Bool) (hoff : ∀ w, w < v "dim" → w ∉ bandA v → f w = f' w) :
    phB v ms tanf f = phB v ms tanf f' := by
  have hh := h.all
  have hb := hB.all
  obtain ⟨l1, l2, l3, l4, l5⟩ := vb_links v ms h hB
  have offT (q : Nat) (hq : q < vbOf v ms "top") : f q = f' q :=
    hoff q (by omega) (by rw [mem_bandA]; omega)
  have hx : xW (vbOf v ms) f = xW (vbOf v ms) f' :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ offT _ (by omega))
  have hr : rW (vbOf v ms) f = rW (vbOf v ms) f' :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ offT _ (by omega))
  have ha : aW (vbOf v ms) f = aW (vbOf v ms) f' :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ offT _ (by omega))
  unfold phB
  rw [hx, hr, ha]

end halfB

#verify_clean vb_ne
#verify_clean canonV
#verify_clean phV_congr
#verify_clean piA_congr
#verify_clean piS_congr
#verify_clean piB_keepA
#verify_clean piB_congr
#verify_clean phB_congr

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
