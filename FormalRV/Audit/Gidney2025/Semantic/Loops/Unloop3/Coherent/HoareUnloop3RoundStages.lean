import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundMaps

/-!
# Round chain at the round's own maps

This module instantiates `round_chain` at the round's own maps (`round_stages`). The four callee facts enter
as the pair actions a caller reads from the callees' parsed rows (HalfA and HalfB on their members, the vent
on labels carrying its record word, the swap on all words); every admission the chain needs is derived here
from the round's input labels.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareConstAddCoherent (mem_strideWires)
open HoareUnloop3RoundLowering (ventBase)
open ReadoutGraphSupport (Meets)

/-! ### Cell-list quantifiers -/

theorem zc_all (ws : List Nat) (P : Nat → Prop) (h : ∀ q ∈ ws, P q) : ∀ p ∈ zc ws, P p.1 := by
  intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h q hq

theorem wc_all (a n m : Nat) (P : Nat → Prop) (h : ∀ t < n, P (a + t)) :
    ∀ p ∈ wordBandCells a n m, P p.1 := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp; exact h t (List.mem_range.mp ht)

theorem app_all (L M : List (Nat × Bool)) (P : Nat → Prop) (hL : ∀ p ∈ L, P p.1)
    (hM : ∀ p ∈ M, P p.1) : ∀ p ∈ L ++ M, P p.1 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hL p hp
  · exact hM p hp

theorem stride_all (a s n : Nat) (P : Nat → Prop) (h : ∀ j < n, P (a + s * j)) :
    ∀ q ∈ strideWires a s n, P q := by
  intro q hq; obtain ⟨j, hj, rfl⟩ := (mem_strideWires _ _ _ _).mp hq; exact h j hj

theorem stride1_all (a n : Nat) (P : Nat → Prop) (h : ∀ j < n, P (a + j)) :
    ∀ q ∈ strideWires a 1 n, P q :=
  stride_all a 1 n P (fun j hj ↦ by rw [one_mul]; exact h j hj)

theorem cellsA_all (v : String → Nat) (P : Nat → Prop) (h1 : P (slotA v)) (h2 : P (flag v))
    (h3 : ∀ i < v "ell" + 1, P (v "helpBase" + 2 + 3 * i))
    (h4 : ∀ i < v "ell" + 1, P (v "helpBase" + 1 + 3 * i))
    (h5 : ∀ i < v "ell" + 1, P (v "helpBase" + 3 * i))
    (h6 : ∀ t < 2 ^ (2 * v "w3"), P (v "ppBase" + t))
    (h7 : ∀ t < 2 * v "w3", P (v "addrBase" + t))
    (h8 : ∀ t < v "W3b" * bandWidth v, P (v "cb" + t)) : ∀ p ∈ cellsA v, P p.1 := by
  unfold cellsA
  refine app_all _ _ P (app_all _ _ P (app_all _ _ P (app_all _ _ P (app_all _ _ P
    (app_all _ _ P (zc_all _ P ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [h1, h2]
  · exact zc_all _ P (stride_all _ _ _ P h3)
  · exact zc_all _ P (stride_all _ _ _ P h4)
  · exact zc_all _ P (stride_all _ _ _ P h5)
  · exact zc_all _ P (stride1_all _ _ P h6)
  · exact zc_all _ P (stride1_all _ _ P h7)
  · exact zc_all _ P (stride1_all _ _ P h8)

theorem cellsB_all (w : String → Nat) (P : Nat → Prop) (h1 : ∀ t < w "W3b", P (slotB0 w + t))
    (h2 : P (flag w)) (h3 : ∀ i < w "ell" + 1, P (w "helpBase" + 2 + 3 * i))
    (h5 : ∀ i < w "ell" + 1, P (w "helpBase" + 3 * i))
    (h6 : ∀ t < 2 ^ (2 * w "w3"), P (w "ppBase" + t))
    (h7 : ∀ t < 2 * w "w3", P (w "addrBase" + t))
    (h8 : ∀ t < w "W3b" * bandWidth w, P (w "cb" + t)) : ∀ p ∈ cellsB w, P p.1 := by
  unfold cellsB
  refine app_all _ _ P (app_all _ _ P (app_all _ _ P (app_all _ _ P (app_all _ _ P
    (app_all _ _ P (wc_all _ _ _ P h1) ?_) ?_) ?_) ?_) ?_) ?_
  · exact zc_all _ P (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; exact h2)
  · exact zc_all _ P (stride_all _ _ _ P h3)
  · exact zc_all _ P (stride_all _ _ _ P h5)
  · exact zc_all _ P (stride1_all _ _ P h6)
  · exact zc_all _ P (stride1_all _ _ P h7)
  · exact zc_all _ P (stride1_all _ _ P h8)

/-! ### HalfB's value map, read as the round's -/

theorem vb_eqs (v : String → Nat) (ms : Nat) :
    vbOf v ms "helpBase" = v "helpBase" ∧ vbOf v ms "resBase" = v "resBase" ∧
    vbOf v ms "ppBase" = v "ppBase" ∧ vbOf v ms "addrBase" = v "addrBase" ∧
    vbOf v ms "w3" = v "w3" ∧ vbOf v ms "ell" = v "ell" ∧ vbOf v ms "top" = v "top" ∧
    vbOf v ms "W3b" = v "W3b" ∧ vbOf v ms "dim" = v "dim" ∧
    vbOf v ms "modulus" = v "modulus" ∧ flag (vbOf v ms) = flag v ∧
    slotB0 (vbOf v ms) = slotB0 v ∧ vbOf v ms "cb" = v "cb" + v "W3b" * bandWidth v ∧
    bandWidth (vbOf v ms) = bandWidth v := by
  have e (s : String) (h1 : s ≠ "cb") (h2 : s ≠ "ms") := vb_ne v ms s h1 h2
  refine ⟨e _ (by decide) (by decide), e _ (by decide) (by decide), e _ (by decide) (by decide),
    e _ (by decide) (by decide), e _ (by decide) (by decide), e _ (by decide) (by decide),
    e _ (by decide) (by decide), e _ (by decide) (by decide), e _ (by decide) (by decide),
    e _ (by decide) (by decide), ?_, ?_, by rw [vb_cb]; rfl, vb_bw v ms⟩
  · unfold flag
    rw [e "helpBase" (by decide) (by decide), e "ell" (by decide) (by decide)]
  · unfold slotB0
    rw [e "recBase" (by decide) (by decide), e "W3a" (by decide) (by decide),
      e "u2" (by decide) (by decide), e "W3b" (by decide) (by decide)]

/-! ### The stages at the round's maps -/

section stages
variable (v : String → Nat) (ms R : Nat) (tanf : Nat → Nat) (h : HLay v)
  (hB : HLayB (vbOf v ms)) (L : RLink v) (hT : SwapT v)
include h hB L hT

theorem lab3_keep (f : Nat → Bool) (hf : Meets (cellsA v) f) (q : Nat) (hq : q < v "dim")
    (h1 : ∀ i < v "ell" + 1, q ≠ v "resBase" + 1 + 3 * i)
    (h2 : ∀ i < v "ell" + 1, q ≠ v "helpBase" + 1 + 3 * i) :
    piS v (piA v tanf f) q = f q := by
  rw [piS_off v hT h _ q hq h1 h2]
  apply piA_off v tanf h f hf q hq
  intro hc
  exact h2 ((q - (v "helpBase" + 1)) / 3) (by omega) (by omega)

theorem lab3_accW (f : Nat → Bool) (hf : Meets (cellsA v) f) :
    HoareUnloop3StepCells.accW (vbOf v ms) (piS v (piA v tanf f)) = resLow v f := by
  have hh := h.all
  have hrh := L.res_help2
  obtain ⟨e1, e2, -, -, -, e6, -⟩ := vb_eqs v ms
  unfold HoareUnloop3StepCells.accW resLow
  rw [e1, e6]
  apply FormalRV.QParamSpec.Hoare.bitWord_congr
  intro k hk
  rw [show v "helpBase" + (3 * k + 1) = v "helpBase" + 1 + 3 * k by ring,
    piS_help v hT h _ k hk]
  apply piA_off v tanf h f hf _ (by omega)
  intro hc
  omega

/-- The round's four stages at its own maps, from the four callee pair actions. -/
theorem round_stages (cmdA cmdV cmdS cmdB : BaseCom (v "dim"))
    (rA : ∀ p ∈ hIdx v, ∀ q ∈ hIdx v,
      forgetRest (v "dim") (bandA v) (c_eval cmdA
        (outerOf (v "dim") (hLab v p.1 p.2.1 p.2.2 0) (hLab v q.1 q.2.1 q.2.2 0))) =
      forgetRest (v "dim") (bandA v) (outerOf (v "dim")
        (hLab v p.1 p.2.1 p.2.2 (accN v tanf p.2.1 p.2.2 (v "W3b")))
        (hLab v q.1 q.2.1 q.2.2 (accN v tanf q.2.1 q.2.2 (v "W3b")))))
    (rV : ∀ z z', z < 2 ^ v "dim" → z' < 2 ^ v "dim" →
      c_eval cmdV (outerOf (v "dim") (HoareVentFull.lab (vvOf v R) z)
        (HoareVentFull.lab (vvOf v R) z')) =
      ((-1 : ℂ) ^ HoareVentFull.cnt (vvOf v R) z (v "ell" + 1) *
        star ((-1 : ℂ) ^ HoareVentFull.cnt (vvOf v R) z' (v "ell" + 1))) •
        outerOf (v "dim") (HoareVentFull.lab (vvOf v R) z) (HoareVentFull.lab (vvOf v R) z'))
    (rS : GEWordContract.PairAction cmdS id (fun z ↦ GEWordContract.word (v "dim") (swT v z)))
    (rB : ∀ p ∈ hbIdxS (vbOf v ms), ∀ q ∈ hbIdxS (vbOf v ms),
      forgetRest (v "dim") (bandB v ms) (c_eval cmdB (outerOf (v "dim")
        (hLabB (vbOf v ms) (vbOf v ms "ms") p.1 p.2.1 p.2.2.1 p.2.2.2)
        (hLabB (vbOf v ms) (vbOf v ms "ms") q.1 q.2.1 q.2.2.1 q.2.2.2))) =
      forgetRest (v "dim") (bandB v ms)
        ((phiK (vbOf v ms) tanf (vbOf v ms "ms") p.2.2.2 p.2.1 p.2.2.1 (v "W3b") *
          star (phiK (vbOf v ms) tanf (vbOf v ms "ms") q.2.2.2 q.2.1 q.2.2.1 (v "W3b"))) •
        outerOf (v "dim")
          (hLabB (vbOf v ms) (vbOf v ms "ms") p.1 p.2.1 p.2.2.1
            (accNB (vbOf v ms) tanf p.2.2.2 p.2.1 p.2.2.1 (v "W3b")))
          (hLabB (vbOf v ms) (vbOf v ms "ms") q.1 q.2.1 q.2.2.1
            (accNB (vbOf v ms) tanf q.2.2.2 q.2.1 q.2.2.1 (v "W3b")))))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab0 : ι → Nat → Bool)
    (h0A : ∀ x ∈ S, Meets (cellsA v) (lab0 x)) (h0V : ∀ x ∈ S, Meets (LVc v R) (lab0 x))
    (h0B : ∀ x ∈ S, Meets (cellsB (vbOf v ms)) (lab0 x))
    (h0r : ∀ x ∈ S, resLow v (lab0 x) < v "modulus") :
    forgetRest (v "dim") (bandB v ms ++ bandA v)
      (c_eval (Com.useq cmdA (Com.useq cmdV (Com.useq cmdS cmdB))) (superOf (v "dim") S a lab0)) =
    forgetRest (v "dim") (bandB v ms ++ bandA v)
      (superOf (v "dim") S
        (fun x ↦ a x * phV v R (piA v tanf (lab0 x)) * phB v ms tanf (piS v (piA v tanf (lab0 x))))
        (fun x ↦ piB v ms tanf (piS v (piA v tanf (lab0 x))))) := by
  have hh := h.all
  have hb := hB.all
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := vb_eqs v ms
  have hrh := L.res_help2
  have vlo := L.vent_lo
  have vhi := L.vent_hi
  have mA := mem_bandA v
  have mB := mem_bandB v ms
  have hPQ : vbOf v ms "W3b" * bandWidth (vbOf v ms) = v "W3b" * bandWidth v := by rw [e8, e14]
  have hdim : ∀ q, q ∈ bandA v → q < v "dim" := fun q hq ↦ by have := (mA q).mp hq; omega
  apply round_chain (bandA v) (bandB v ms) hdim
    (fun q hq ↦ by have := (mB q).mp hq; omega)
    cmdA cmdV cmdS cmdB (cellsA v) (LVc v R) (cellsB (vbOf v ms))
    (cellsA_all v (fun q ↦ q < v "dim") (by omega) (by omega) (fun i hi ↦ by omega)
      (fun i hi ↦ by omega)
      (fun i hi ↦ by omega) (fun t ht ↦ by omega) (fun t ht ↦ by omega) (fun t ht ↦ by omega))
    (wc_all _ _ _ (fun q ↦ q < v "dim") (fun t ht ↦ by omega))
    (cellsB_all _ (fun q ↦ q < v "dim") (fun t ht ↦ by omega) (by omega) (fun i hi ↦ by omega)
      (fun i hi ↦ by omega) (fun t ht ↦ by omega) (fun t ht ↦ by omega) (fun t ht ↦ by omega))
    (wc_all _ _ _ (fun q ↦ ∀ w ∈ bandA v, q ≠ w) (fun t ht w hw ↦ by have := (mA w).mp hw; omega))
    (cellsB_all _ (fun q ↦ ∀ w ∈ bandA v, q ≠ w) (fun t ht w hw ↦ by have := (mA w).mp hw; omega)
      (fun w hw ↦ by have := (mA w).mp hw; omega)
      (fun i hi w hw ↦ by have := (mA w).mp hw; omega)
      (fun i hi w hw ↦ by have := (mA w).mp hw; omega)
      (fun t ht w hw ↦ by have := (mA w).mp hw; omega)
      (fun t ht w hw ↦ by have := (mA w).mp hw; omega)
      (fun t ht w hw ↦ by have := (mA w).mp hw; omega))
    (accBand (vbOf v ms)) (accBad (vbOf v ms))
    (stride_all _ _ _ _ (fun j hj ↦ by omega))
    (fun w hw ↦ stride_all _ _ _ _ (fun j hj ↦ by have := (mA w).mp hw; omega))
    (piA v tanf) (piS v) (piB v ms tanf) (phV v R) (phB v ms tanf)
  -- HalfA's rows
  · intro f g hf hg
    have hp : (bitWord f (v "dim"), xW v f, rW v f) ∈ hIdx v := by
      simp only [hIdx, Finset.mem_product, Finset.mem_range]
      exact ⟨bitWord_lt _ _, bitWord_lt _ _, bitWord_lt _ _⟩
    have hq : (bitWord g (v "dim"), xW v g, rW v g) ∈ hIdx v := by
      simp only [hIdx, Finset.mem_product, Finset.mem_range]
      exact ⟨bitWord_lt _ _, bitWord_lt _ _, bitWord_lt _ _⟩
    rw [outerOf_congr f _ g _ (fun q hq ↦ (canonA v f hf q hq).symm)
      (fun q hq ↦ (canonA v g hg q hq).symm)]
    exact rA (bitWord f (v "dim"), xW v f, rW v f) hp (bitWord g (v "dim"), xW v g, rW v g) hq
  · exact piA_congr v tanf h
  -- the vent's rows
  · intro f g hf hg
    have e := rV (bitWord f (v "dim")) (bitWord g (v "dim")) (bitWord_lt _ _) (bitWord_lt _ _)
    rw [outerOf_congr (HoareVentFull.lab (vvOf v R) (bitWord f (v "dim"))) f
      (HoareVentFull.lab (vvOf v R) (bitWord g (v "dim"))) g (canonV v R f hf)
      (canonV v R g hg)] at e
    exact e
  · exact fun f f' hoff ↦ phV_congr v R h f f' hoff
  -- the swap's rows
  · intro f g
    have hw (u : Nat → Bool) : f_to_vec (v "dim") u = GEWordContract.word (v "dim")
        (bitWord u (v "dim")) := by
      unfold GEWordContract.word
      exact FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun q hq ↦ (testBit_bitWord u _ q hq).symm)
    unfold outerOf
    rw [hw f, hw g]
    exact rS _ _ (bitWord_lt _ _) (bitWord_lt _ _)
  · exact piS_keepA v hT h
  · exact piS_congr v hT h
  -- HalfB's rows
  · intro f g hf haf hg hag
    have mem (u : Nat → Bool) (hu : AvoidsBand (accBand (vbOf v ms)) (accBad (vbOf v ms)) u) :
        (bitWord u (v "dim"), xW (vbOf v ms) u, rW (vbOf v ms) u, aW (vbOf v ms) u) ∈
          hbIdxS (vbOf v ms) := by
      simp only [hbIdxS, Finset.mem_product, Finset.mem_range]
      refine ⟨by rw [e9]; exact bitWord_lt _ _, bitWord_lt _ _, bitWord_lt _ _, ?_⟩
      exact (acc_avoids_iff _ u).mp hu
    have cB (u : Nat → Bool) (hu : Meets (cellsB (vbOf v ms)) u) :
        ∀ q, q < v "dim" → u q = hLabB (vbOf v ms) (vbOf v ms "ms") (bitWord u (v "dim"))
          (xW (vbOf v ms) u) (rW (vbOf v ms) u) (aW (vbOf v ms) u) q := by
      intro q hq
      have := canonB (vbOf v ms) u hu q (by rw [e9]; exact hq)
      rw [e9] at this
      exact this.symm
    rw [outerOf_congr f _ g _ (cB f hf) (cB g hg)]
    exact rB (bitWord f (v "dim"), xW (vbOf v ms) f, rW (vbOf v ms) f, aW (vbOf v ms) f) (mem f haf)
      (bitWord g (v "dim"), xW (vbOf v ms) g, rW (vbOf v ms) g, aW (vbOf v ms) g) (mem g hag)
  · exact fun f _ w hw ↦ piB_keepA v ms tanf h hB f w hw
  · exact piB_congr v ms tanf h hB
  · exact phB_congr v ms tanf h hB
  -- admissions of the input labels
  · exact h0A
  · intro x hx
    have hf := h0A x hx
    apply (meets_wc _ _ _ _).mpr
    intro t ht
    rw [piA_off v tanf h _ hf _ (by omega) (by omega)]
    exact (meets_wc _ _ _ _).mp (h0V x hx) t ht
  · intro x hx
    have hf := h0A x hx
    have hz := h0B x hx
    intro p hp
    have keep := cellsB_all (vbOf v ms) (fun q ↦ piS v (piA v tanf (lab0 x)) q = lab0 x q)
      (fun t ht ↦ lab3_keep v ms tanf h hB L hT _ hf _ (by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
      (lab3_keep v ms tanf h hB L hT _ hf _ (by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
      (fun i hi ↦ lab3_keep v ms tanf h hB L hT _ hf _ (by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
      (fun i hi ↦ lab3_keep v ms tanf h hB L hT _ hf _ (by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
      (fun t ht ↦ lab3_keep v ms tanf h hB L hT _ hf _ (by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
      (fun t ht ↦ lab3_keep v ms tanf h hB L hT _ hf _ (by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
      (fun t ht ↦ lab3_keep v ms tanf h hB L hT _ hf _ (by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega))
    rw [keep p hp]
    exact hz p hp
  · intro x hx
    apply (acc_avoids_iff _ _).mpr
    rw [lab3_accW v ms tanf h hB L hT _ (h0A x hx), e10]
    exact h0r x hx

end stages

#verify_clean cellsA_all
#verify_clean cellsB_all
#verify_clean vb_eqs
#verify_clean lab3_keep
#verify_clean lab3_accW
#verify_clean round_stages

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
