import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3HalfALabels
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.BandProjBasis

/-!
# Trips of gUnloop3HalfA through the parsed step row

This module runs the trips of `gUnloop3HalfA`, each through the parsed `gUnloop3Step` row
(`HoareUnloop3StepCells.source_row_closed`) at the trip's context on the mixed state of the loop: after `k`
trips, forgetting the record bands of those trips, the state is the half's family at the `k`-th accumulator
(`tripsA`). The step's `requires` at each trip is rebuilt from the half's parsed `requires` (`trip_blockAt`);
the saved reading of every trip is the spare slot, `0`. `piK` is the trip row's exit label map, and
`supported_avoids_of_marginal` transports band avoidance through a record-forgetting marginal.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareUnloop3StepCells (Member famIdx swOf Layout bandWidth rowFuel outLabel)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3HalfLowering (trip stepCmd)
open HoareUnloop3HalfCells (StepReq)
open HoareAddNoCarryCoherent (recs mem_recs)
open ReadoutGraphSupport (Meets Supported supported_of_satCells satCells_of_marginal
  meets_invariant marginal_stage evalLin)
open scoped BigOperators ComplexOrder

/-! ### Band avoidance through a record-forgetting marginal (the loop-4 parent's argument) -/

/-- A label reads none of the `bad` words on the band `ws`. -/
def AvoidsBand (ws : List Nat) (bad : Finset Nat) (u : Nat → Bool) : Prop :=
  ∀ m ∈ bad, ¬ ∀ p ∈ ws.zipIdx, u p.1 = Nat.testBit m p.2

theorem band_read_outer (dim : Nat) (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    (f g : Nat → Bool) (hf : ¬ ∀ p ∈ ws.zipIdx, f p.1 = Nat.testBit m p.2) :
    bandReadsProb dim ws m (outerOf dim f g) = 0 := by
  have hc : ¬ ∀ p ∈ ws.zipIdx, f p.1 = (fun j ↦ Nat.testBit m j) p.2 := hf
  unfold bandReadsProb outerOf
  rw [← Matrix.mul_assoc, FormalRV.QParamSpec.BasisBandProj.bandProj_mul_f_to_vec dim ws _ f hws,
    if_neg hc, Matrix.zero_mul, Matrix.trace_zero]

theorem band_read_pairs (dim : Nat) (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (hF : ∀ x ∈ T, w x ≠ 0 → ¬ ∀ p ∈ ws.zipIdx, F x p.1 = Nat.testBit m p.2) :
    bandReadsProb dim ws m (∑ x ∈ T, w x • outerOf dim (F x) (G x)) = 0 := by
  unfold bandReadsProb
  rw [Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases hw : w x = 0
  · simp [hw]
  · rw [Matrix.mul_smul, Matrix.trace_smul]
    have e := band_read_outer dim ws hws m (F x) (G x) (hF x hx hw)
    unfold bandReadsProb at e
    rw [e, smul_zero]

theorem band_read_diag (dim : Nat) (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    (sigma : DensityMat dim) (hpos : sigma.PosSemidef) (i : Fin (2 ^ dim))
    (hi : sigma i i ≠ 0) (hpat : ∀ p ∈ ws.zipIdx, labelOf dim i p.1 = Nat.testBit m p.2) :
    bandReadsProb dim ws m sigma ≠ 0 := by
  have hc : ∀ p ∈ ws.zipIdx, nat_to_funbool dim i.val p.1 = (fun j ↦ Nat.testBit m j) p.2 :=
    hpat
  unfold bandReadsProb
  rw [FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal dim ws _ hws, Matrix.trace]
  simp only [Matrix.diag, Matrix.diagonal_mul]
  intro hz
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin (2 ^ dim))),
      0 ≤ (if ∀ p ∈ ws.zipIdx, nat_to_funbool dim k.val p.1 = (fun j ↦ Nat.testBit m j) p.2
        then (1 : ℂ) else 0) * sigma k k := by
    intro k _
    apply mul_nonneg
    · split_ifs <;> norm_num
    · exact hpos.diag_nonneg
  have e := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i (Finset.mem_univ _)
  rw [if_pos hc, one_mul] at e
  exact hi e

/-- Band avoidance transports back through `forgetRest` of wires off the band, for a positive
state whose marginal is a pair sum of avoiding labels. -/
theorem supported_avoids_of_marginal {dim : Nat} {ι : Type} (K ws : List Nat)
    (hK : ∀ w ∈ K, w < dim) (hws : ∀ q ∈ ws, q < dim) (hdis : ∀ w ∈ K, ∀ q ∈ ws, q ≠ w)
    (bad : Finset Nat) (sigma : DensityMat dim) (hpos : sigma.PosSemidef)
    (T : Finset ι) (w : ι → ℂ) (F G : ι → Nat → Bool)
    (he : forgetRest dim K sigma =
      forgetRest dim K (∑ x ∈ T, w x • outerOf dim (F x) (G x)))
    (hmeet : ∀ x ∈ T, w x ≠ 0 → AvoidsBand ws bad (F x)) :
    Supported (AvoidsBand ws bad) sigma := by
  have hdiag : ∀ k, sigma k k ≠ 0 → AvoidsBand ws bad (labelOf dim k) := by
    intro k hk m hm hpat
    apply band_read_diag dim ws hws m sigma hpos k hk hpat
    rw [← FormalRV.QParamSpec.Hoare.bandReadsProb_forgetRest_eq ws K hK hdis m sigma, he,
      FormalRV.QParamSpec.Hoare.bandReadsProb_forgetRest_eq ws K hK hdis m]
    exact band_read_pairs dim ws hws m T w F G (fun x hx hw ↦ hmeet x hx hw m hm)
  intro i j hij
  obtain ⟨hi, hj⟩ := ReadoutGraphSupport.diag_nonzero_of_entry sigma hpos i j hij
  exact ⟨hdiag i hi, hdiag j hj⟩

theorem supported_and {dim : Nat} (A B : (Nat → Bool) → Prop) (sigma : DensityMat dim)
    (hA : Supported A sigma) (hB : Supported B sigma) :
    Supported (fun u ↦ A u ∧ B u) sigma := fun i j hij ↦
  ⟨⟨(hA i j hij).1, (hB i j hij).1⟩, ⟨(hA i j hij).2, (hB i j hij).2⟩⟩

/-- The step's accumulator rail. -/
def accBand (w : String → Nat) : List Nat := strideWires (w "helpBase" + 1) 3 (w "ell" + 1)

/-- The accumulator words at or above the modulus. -/
def accBad (w : String → Nat) : Finset Nat := Finset.Ico (w "modulus") (2 ^ (w "ell" + 1))

theorem acc_pattern (w : String → Nat) (u : Nat → Bool) (m : Nat) :
    (∀ p ∈ (accBand w).zipIdx, u p.1 = Nat.testBit m p.2) ↔
      ∀ k < w "ell" + 1, u (w "helpBase" + (3 * k + 1)) = m.testBit k := by
  unfold accBand
  constructor
  · intro h k hk
    have hm : (w "helpBase" + 1 + 3 * k, k) ∈
        (strideWires (w "helpBase" + 1) 3 (w "ell" + 1)).zipIdx := by
      rw [FormalRV.QParamSpec.CallFrame.zipIdx_strideWires]
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    have e := h _ hm
    rw [show w "helpBase" + 1 + 3 * k = w "helpBase" + (3 * k + 1) by omega] at e
    exact e
  · intro h p hp
    obtain ⟨hk, he⟩ := stride_zipIdx_mem _ _ _ p hp
    rw [he, show w "helpBase" + 1 + 3 * p.2 = w "helpBase" + (3 * p.2 + 1) by omega]
    exact h p.2 hk

/-- A label avoids the bad accumulator words exactly when its accumulator is below the modulus. -/
theorem acc_avoids_iff (w : String → Nat) (u : Nat → Bool) :
    AvoidsBand (accBand w) (accBad w) u ↔ HoareUnloop3StepCells.accW w u < w "modulus" := by
  unfold HoareUnloop3StepCells.accW
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h _ (Finset.mem_Ico.mpr ⟨hc, bitWord_lt _ _⟩)
    apply (acc_pattern w u _).mpr
    intro k hk
    exact (testBit_bitWord (fun k ↦ u (w "helpBase" + (3 * k + 1))) _ k hk).symm
  · intro h m hm hpat
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    have e : bitWord (fun k ↦ u (w "helpBase" + (3 * k + 1))) (w "ell" + 1) = m := by
      apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ hm2).mpr
      exact (acc_pattern w u m).mp hpat
    omega

/-! ### The accumulators -/

/-- Adding a table word encoded for the subtraction adder, then the add-back, is modular
addition. -/
theorem result_tab (bits p acc t : Nat) (hp : p ≤ 2 ^ bits) (hp0 : 0 < p) (ha : acc < p)
    (ht : t < p) :
    HoareModAddBackChain.result bits p
      ((acc + (2 ^ (bits + 1) - (p - t)) % 2 ^ (bits + 1)) % 2 ^ (bits + 1)) = (acc + t) % p := by
  have hpow : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ]; omega
  by_cases hz : t = 0
  · subst hz
    unfold HoareModAddBackChain.result HoareModAddBackChain.wrap
    have e1 : (2 ^ (bits + 1) - (p - 0)) % 2 ^ (bits + 1) = 2 ^ (bits + 1) - p :=
      Nat.mod_eq_of_lt (by omega)
    have e2 : (acc + (2 ^ (bits + 1) - p)) % 2 ^ (bits + 1) = acc + (2 ^ (bits + 1) - p) :=
      Nat.mod_eq_of_lt (by omega)
    have hdiv : (acc + (2 ^ (bits + 1) - p)) / 2 ^ bits = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hbit : (acc + (2 ^ (bits + 1) - p)).testBit bits = true := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [e1, e2, hbit, if_pos rfl, one_mul,
      show acc + (2 ^ (bits + 1) - p) + p = 2 ^ (bits + 1) + acc by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.add_zero, Nat.mod_eq_of_lt ha]
  · have e1 : (2 ^ (bits + 1) - (p - t)) % 2 ^ (bits + 1) = 2 ^ (bits + 1) - p + t :=
      by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have := HoareModAddBackChain.result_encoded_subtraction_mod bits p acc t hp ha ht
    rw [if_neg hz] at this
    rw [e1]
    exact this

/-- The half's accumulator after `k` trips. -/
noncomputable def accN (v : String → Nat) (tanf : Nat → Nat) (x r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => HoareModAddBackChain.result (v "ell") (v "modulus")
      ((accN v tanf x r k + AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1)
        (trip v false k "tOff") (winR v k r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3"))) %
          2 ^ (v "ell" + 1))

theorem accN_lt (v : String → Nat) (tanf tb : Nat → Nat) (h : HLay v)
    (hf : ∀ k2 < v "W3b", TripFacts v tanf tb k2) (x r : Nat) (hx : x < 2 ^ v "w3") :
    ∀ k, k ≤ v "W3b" → accN v tanf x r k < v "modulus"
  | 0, _ => by have := h.mod2; simp [accN]; omega
  | k + 1, hk => by
    have ih := accN_lt v tanf tb h hf x r hx k (by omega)
    have htab := (hf k (by omega)).tabA
    have hwin : winR v k r + 2 ^ v "w3" * x < 2 ^ (2 * v "w3") := by
      have h1 : winR v k r < 2 ^ v "w3" := Nat.mod_lt _ (Nat.two_pow_pos _)
      have h2 : 2 ^ (2 * v "w3") = 2 ^ v "w3" * 2 ^ v "w3" := by rw [two_mul, pow_add]
      have h3 : 2 ^ v "w3" * x + 2 ^ v "w3" ≤ 2 ^ v "w3" * 2 ^ v "w3" := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
      omega
    obtain ⟨hlt, heq⟩ := htab _ hwin
    unfold accN
    rw [heq, result_tab _ _ _ _ h.mod_le (by have := h.mod2; omega) ih hlt]
    exact Nat.mod_lt _ (by have := h.mod2; omega)

theorem accN_lt_pow (v : String → Nat) (tanf tb : Nat → Nat) (h : HLay v)
    (hf : ∀ k2 < v "W3b", TripFacts v tanf tb k2) (x r : Nat) (hx : x < 2 ^ v "w3") (k : Nat)
    (hk : k ≤ v "W3b") : accN v tanf x r k < 2 ^ (v "ell" + 1) := by
  have := accN_lt v tanf tb h hf x r hx k hk
  have := h.mod_le
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
  omega

/-! ### The trip's row map on the half's label -/

/-- The trip row's exit label map. -/
noncomputable def piK (v : String → Nat) (aenv : ArrEnv) (k : Nat) (u : Nat → Bool) :
    Nat → Bool :=
  outL (trip v false k) aenv 0 (canonOf (trip v false k) u)

/-- The trip row takes the half's label to the half's label at the next accumulator. -/
theorem piK_hLab (v : String → Nat) (aenv : ArrEnv) (h : HLay v) (k : Nat) (hk : k < v "W3b")
    (z x r a : Nat) (hx : x < 2 ^ v "w3") (hr : r < 2 ^ (v "W3b" * v "w3"))
    (ha : a < 2 ^ (v "ell" + 1)) :
    piK v aenv k (hLab v z x r a) = hLab v z x r (HoareModAddBackChain.result (v "ell")
      (v "modulus") ((a + AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (trip v false k "tOff") (winR v k r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3"))) %
          2 ^ (v "ell" + 1))) := by
  unfold piK outL
  rw [canon_hLab v h k hk z x r a hx ha]
  simp only [tr_ell, tr_modulus]
  have hsw : swOf (trip v false k) aenv (bitWord (hLab v z x r a) (v "dim"), x, winR v k r, a) =
      (a + AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (trip v false k "tOff") (winR v k r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3"))) %
          2 ^ (v "ell" + 1) := rfl
  rw [hsw]
  exact outL_hLab v h k hk z x r a _ hx hr

/-! ### The lowered half, trip by trip -/

noncomputable def tripsCmd (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (k : Nat) :
    BaseCom (v "dim") :=
  (List.range k).foldl (fun acc j ↦ Com.useq acc (stepCmd v false aenv tb j)) Com.cskip

theorem tripsCmd_succ (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (k : Nat) :
    tripsCmd v aenv tb (k + 1) = Com.useq (tripsCmd v aenv tb k) (stepCmd v false aenv tb k) := by
  simp [tripsCmd, List.range_succ, List.foldl_append]

theorem command_trips (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    HoareUnloop3HalfLowering.command v false aenv tb = tripsCmd v aenv tb (v "W3b") := rfl

/-- The step row's context at trip `k`. -/
def tripCtx (c : Ctx) (v : String → Nat) (k : Nat) : Ctx :=
  { c with vars := (["j", "k", "tOff", "rOff", "cb"].map
      (fun n ↦ (n, (trip v false k n : ℂ)))) ++ c.vars }

theorem tripCtx_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (k : Nat) : ∀ s, (tripCtx c v k).lookupVar s = (trip v false k s : ℂ) := by
  intro s
  by_cases h0 : s = "j"
  · subst s; simp [tripCtx, Ctx.lookupVar]
  by_cases h1 : s = "k"
  · subst s; simp [tripCtx, Ctx.lookupVar]
  by_cases h2 : s = "tOff"
  · subst s; simp [tripCtx, Ctx.lookupVar]
  by_cases h3 : s = "rOff"
  · subst s; simp [tripCtx, Ctx.lookupVar]
  by_cases h4 : s = "cb"
  · subst s; simp [tripCtx, Ctx.lookupVar]
  rw [HoareUnloop3HalfLowering.trip_ne v false k s h0 h1 h2 h3 h4]
  simpa [tripCtx, Ctx.lookupVar, h0, h1, h2, h3, h4, Ne.symm h0, Ne.symm h1, Ne.symm h2,
    Ne.symm h3, Ne.symm h4] using hv s

theorem tripCtx_arr (c : Ctx) (v : String → Nat) (k : Nat) (nm : String) (n : Nat) :
    (tripCtx c v k).lookupArr nm n = c.lookupArr nm n := rfl

theorem stepReq_bm {w : String → Nat} (h : StepReq w) (m : Nat) :
    StepReq (bindValues w "m" m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa [bindValues, bandWidth] using ‹_›

theorem tabNum_congr (w w' : String → Nat) (tanf : Nat → Nat) (T : Nat)
    (h3 : w' "w3" = w "w3") (he : w' "ell" = w "ell") (hm : w' "modulus" = w "modulus")
    (h : TabNum w tanf T) : TabNum w' tanf T := by
  unfold TabNum; rw [h3, he, hm]; exact h

theorem ventNum_congr (w w' : String → Nat) (tanf tb : Nat → Nat) (T : Nat)
    (h3 : w' "w3" = w "w3") (he : w' "ell" = w "ell") (h : VentNum w tanf tb T) :
    VentNum w' tanf tb T := by
  unfold VentNum HoareUnloop3StepCells.VentLaw at *; rw [h3, he]; exact h

/-- The trip's row, from the proved parsed step row, at every amplitude table with saved
reading `0`: its `requires` rebuilt from the half's. -/
theorem trip_blockAt (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (k : Nat)
    (hfk : TripFacts v (arrAt aenv "Tanf") tb k) (g : Nat → ℂ) :
    BlockAt ResourceProof.gU3SReq gDefs (rowFuel F (trip v false k))
      (rowCtx (tripCtx c v k) 0 g) (v "dim") (stepCmd v false aenv tb k) := by
  have hvR := tripCtx_values c v hv k
  have hB := (sourceRow_none _ _ _ _ _ _ rfl).mp
    (HoareUnloop3StepCells.source_row_closed F (tripCtx c v k) (trip v false k) aenv tb hvR
      (fun n ↦ by rw [tripCtx_arr]; exact ht n) (fun n ↦ by rw [tripCtx_arr]; exact hb n))
  apply blockAt_of_block _ _ _ _ hB 0 (by norm_num) g
  have hrf : rowFuel F (bindValues (trip v false k) "m" 0) = rowFuel F (trip v false k) := by
    simp [rowFuel, bindValues]
  rw [← hrf]
  exact step_requires_of F _ _ (arrAt aenv "Tanf") tb (rowCtx_values _ _ hvR 0 g)
    (fun n ↦ by rw [rowCtx_arr, tripCtx_arr]; exact ht n)
    (fun n ↦ by rw [rowCtx_arr, tripCtx_arr]; exact hb n) (stepReq_bm hfk.req 0)
    (by simpa [bindValues] using hfk.mod_le)
    (tabNum_congr v _ _ _ (by simp [bindValues]; rfl) (by simp [bindValues]; rfl)
      (by simp [bindValues]; rfl) (by simpa [bindValues] using hfk.tabA))
    (ventNum_congr v _ _ _ _ (by simp [bindValues]; rfl) (by simp [bindValues]; rfl)
      (by simpa [bindValues] using hfk.ventA))


/-! ### The loop invariant -/

theorem superOf_pairs {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    superOf dim S α F = ∑ p ∈ S ×ˢ S, (α p.1 * star (α p.2)) • outerOf dim (F p.1) (F p.2) := by
  unfold superOf
  rw [Finset.sum_product]

/-- The trip row's member, read off a label, keeps its windows and accumulator when the label
changes only at or above the half's records. -/
theorem canon_off (v : String → Nat) (h : HLay v) (k : Nat) (hk : k < v "W3b")
    (u u' : Nat → Bool) (hag : ∀ q, q < v "cb" → u q = u' q) :
    (canonOf (trip v false k) u).2 = (canonOf (trip v false k) u').2 := by
  have hh := h.all
  have hkw := kw_le v k (by omega)
  unfold canonOf winW HoareUnloop3StepCells.accW
  simp only [tr_dlogBase, tr_j, tr_w3, tr_resBase, tr_k, tr_helpBase, tr_ell]
  have e1 : bitWord (fun i ↦ u (v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 + 3 * i))
      (v "w3") = bitWord (fun i ↦ u' (v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 +
        3 * i)) (v "w3") :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hag _ (by omega))
  have e2 : bitWord (fun i ↦ u (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i))
      (v "w3") = bitWord (fun i ↦ u' (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 +
        3 * i)) (v "w3") :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hag _ (by omega))
  have e3 : bitWord (fun i ↦ u (v "helpBase" + (3 * i + 1))) (v "ell" + 1) =
      bitWord (fun i ↦ u' (v "helpBase" + (3 * i + 1))) (v "ell" + 1) :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hag _ (by omega))
  rw [e1, e2, e3]

section tripsA
variable (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
  (h : HLay v) (hf : ∀ k2 < v "W3b", TripFacts v (arrAt aenv "Tanf") tb k2)
  {ι : Type} (S : Finset ι) (α : ι → ℂ) (mem : ι → Nat × Nat × Nat)
  (hmem : ∀ i ∈ S, (mem i).2.1 < 2 ^ v "w3" ∧ (mem i).2.2 < 2 ^ (v "W3b" * v "w3"))
include hv ht hb h hf hmem

/-- After `k` trips, forgetting the record bands of those trips, the state is the half's
family at the `k`-th accumulator. Each trip is the parsed step row on the mixed state. -/
theorem tripsA : ∀ k, k ≤ v "W3b" →
    forgetRest (v "dim") (recs (v "cb") (k * bandWidth v))
      (c_eval (tripsCmd v aenv tb k)
        (superOf (v "dim") S α (fun i ↦ hLab v (mem i).1 (mem i).2.1 (mem i).2.2 0))) =
    forgetRest (v "dim") (recs (v "cb") (k * bandWidth v))
      (superOf (v "dim") S α (fun i ↦ hLab v (mem i).1 (mem i).2.1 (mem i).2.2
        (accN v (arrAt aenv "Tanf") (mem i).2.1 (mem i).2.2 k)))
  | 0, _ => by
    show forgetRest (v "dim") (recs (v "cb") (0 * bandWidth v)) (c_eval Com.cskip _) = _
    simp only [Nat.zero_mul, recs, List.range_zero, List.map_nil, forgetRest_nil]
    rfl
  | k + 1, hk => by
    have ih := tripsA k (by omega)
    have hh := h.all
    have hkl : k < v "W3b" := by omega
    have hks := ks_le v k hkl
    have hkw := kw_le v k (by omega)
    set Bk := recs (v "cb") (k * bandWidth v) with hBk
    set Bk1 := recs (v "cb") ((k + 1) * bandWidth v) with hBk1
    let Rk := recs (v "cb" + k * bandWidth v) (bandWidth v)
    have hk1 : (k + 1) * bandWidth v = k * bandWidth v + bandWidth v := Nat.succ_mul k _
    have memBk (w : Nat) : w ∈ Bk ↔ v "cb" ≤ w ∧ w < v "cb" + k * bandWidth v := by
      rw [hBk, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - v "cb", by omega, by omega⟩
    have memBk1 (w : Nat) : w ∈ Bk1 ↔ v "cb" ≤ w ∧ w < v "cb" + (k + 1) * bandWidth v := by
      rw [hBk1, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - v "cb", by omega, by omega⟩
    have memRk (w : Nat) : w ∈ Rk ↔
        v "cb" + k * bandWidth v ≤ w ∧ w < v "cb" + k * bandWidth v + bandWidth v := by
      show w ∈ recs _ _ ↔ _
      rw [mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - (v "cb" + k * bandWidth v), by omega, by omega⟩
    have hBkdim : ∀ w ∈ Bk, w < v "dim" := fun w hw ↦ by
      have := (memBk w).mp hw; omega
    have hRkdim : ∀ w ∈ Rk, w < v "dim" := fun w hw ↦ by
      have := (memRk w).mp hw; omega
    let tanf := arrAt aenv "Tanf"
    let M : ι → Nat → Bool := fun i ↦
      hLab v (mem i).1 (mem i).2.1 (mem i).2.2 (accN v tanf (mem i).2.1 (mem i).2.2 k)
    let sigma := c_eval (tripsCmd v aenv tb k)
      (superOf (v "dim") S α (fun i ↦ hLab v (mem i).1 (mem i).2.1 (mem i).2.2 0))
    let wt : ι × ι → ℂ := fun p ↦ α p.1 * star (α p.2)
    have he : forgetRest (v "dim") Bk sigma = forgetRest (v "dim") Bk
        (∑ p ∈ S ×ˢ S, wt p • outerOf (v "dim") (M p.1) (M p.2)) := by
      rw [← superOf_pairs]
      exact ih
    let wk := trip v false k
    let L := cells wk 0
    have hL : Layout wk := (hf k hkl).req.layout
    have hmemL (p : Nat × Bool) (hp : p ∈ L) :
        (∃ t < 2 * v "w3", p.1 = v "addrBase" + t) ∨
        (∃ t < 2 ^ (2 * v "w3"), p.1 = v "ppBase" + t) ∨
        (∃ i < v "ell" + 1, p.1 = v "helpBase" + 3 * i) ∨
        (∃ i < v "ell" + 1, p.1 = v "helpBase" + 2 + 3 * i) ∨ p.1 = flag v ∨
        (∃ t < bandWidth v, p.1 = v "cb" + k * bandWidth v + t) ∨ p.1 = slotA v := by
      simp only [L, cells, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
        wk, tr_addrBase, tr_w3, tr_ppBase, tr_helpBase, tr_ell, tr_flag, tr_bw] at hp
      rcases hp with ((((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl) |
        ⟨t, ht, rfl⟩) | rfl)
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, by rw [tr_cb]⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (tr_slot v h k hkl))))))
    have hLdim : ∀ p ∈ L, p.1 < v "dim" := by
      intro p hp
      rcases hmemL p hp with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨i, hi, e⟩ | ⟨i, hi, e⟩ | e |
        ⟨t, ht, e⟩ | e <;> rw [e] <;> omega
    have hdis : ∀ p ∈ L, ∀ w ∈ Bk, p.1 ≠ w := by
      intro p hp w hw
      have := (memBk w).mp hw
      rcases hmemL p hp with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨i, hi, e⟩ | ⟨i, hi, e⟩ | e |
        ⟨t, ht, e⟩ | e <;> rw [e] <;> omega
    have haccBand : ∀ q ∈ accBand wk, q < v "cb" := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have := List.mem_range.mp hj
      simp only [wk, tr_helpBase, tr_ell] at this ⊢
      omega
    have hdisA : ∀ w ∈ Bk, ∀ q ∈ accBand wk, q ≠ w := fun w hw q hq ↦ by
      have := (memBk w).mp hw; have := haccBand q hq; omega
    let Adm : (Nat → Bool) → Prop := fun u ↦
      Meets L u ∧ AvoidsBand (accBand wk) (accBad wk) u
    have hAdm : ∀ f f', (∀ w, w < v "dim" → w ∉ Bk → f w = f' w) → Adm f → Adm f' := by
      intro f f' hoff ⟨hm, ha⟩
      refine ⟨meets_invariant Bk L hLdim hdis f f' hoff hm, ?_⟩
      intro m hm' hpat
      apply ha m hm'
      intro p hp
      have hq := haccBand p.1 (List.fst_mem_of_mem_zipIdx hp)
      rw [hoff p.1 (by omega) (fun hw ↦ by have := (memBk _).mp hw; omega)]
      exact hpat p hp
    have hmemA : ∀ i ∈ S, Adm (M i) := by
      intro i hi
      obtain ⟨hx, hr⟩ := hmem i hi
      have hlt := accN_lt_pow v tanf tb h hf (mem i).2.1 (mem i).2.2 hx k (by omega)
      refine ⟨hLab_meets v h k hkl _ _ _ _, ?_⟩
      apply (acc_avoids_iff wk _).mpr
      rw [hLab_accW v h k hkl _ _ _ _ hlt]
      exact accN_lt v tanf tb h hf (mem i).2.1 (mem i).2.2 hx k (by omega)
    have hmeet : ∀ p ∈ S ×ˢ S, wt p ≠ 0 → Adm (M p.1) ∧ Adm (M p.2) :=
      fun p hp _ ↦ ⟨hmemA p.1 (Finset.mem_product.mp hp).1, hmemA p.2 (Finset.mem_product.mp hp).2⟩
    have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)
    have hsigma : Supported Adm sigma :=
      supported_and _ _ sigma
        (supported_of_satCells L hLdim sigma
          (satCells_of_marginal Bk hBkdim L hLdim hdis sigma hpos (S ×ˢ S) wt
            (fun p ↦ M p.1) (fun p ↦ M p.2) he (fun p hp hw ↦ ⟨(hmeet p hp hw).1.1,
              (hmeet p hp hw).2.1⟩)))
        (supported_avoids_of_marginal Bk (accBand wk) hBkdim
          (fun q hq ↦ by have := haccBand q hq; omega) hdisA (accBad wk) sigma hpos (S ×ˢ S)
          wt (fun p ↦ M p.1) (fun p ↦ M p.2) he (fun p hp hw ↦ (hmeet p hp hw).1.2))
    let pi : (Nat → Bool) → Nat → Bool := piK v aenv k
    have hkeep : ∀ u, Adm u → ∀ w ∈ Bk, pi u w = u w := by
      intro u _ w hw
      have := (memBk w).mp hw
      show outLabel wk 0 _ _ _ _ w = u w
      rw [outLabel_trip_low v h k (by omega) _ _ _ _ _ w this]
      exact testBit_bitWord u _ w (by show w < v "dim"; omega)
    have hpi : ∀ u u', Adm u → Adm u' → (∀ w, w < v "dim" → w ∉ Bk → u w = u' w) →
        ∀ w, w < v "dim" → w ∉ Bk → pi u w = pi u' w := by
      intro u u' _ _ hag w hw hwr
      have hoff (q : Nat) (hq : q < v "cb") : u q = u' q :=
        hag q (by omega) (fun hm ↦ by have := (memBk q).mp hm; omega)
      have hc := canon_off v h k hkl u u' hoff
      show outL wk aenv 0 (canonOf wk u) w = outL wk aenv 0 (canonOf wk u') w
      unfold outL
      have e : canonOf wk u' = ((canonOf wk u').1, (canonOf wk u).2) := by rw [hc]
      rw [e]
      have hsw : swOf wk aenv ((canonOf wk u').1, (canonOf wk u).2) =
          swOf wk aenv (canonOf wk u) := rfl
      rw [hsw]
      apply outLabel_congr_z
      show (bitWord u (v "dim")).testBit w = (bitWord u' (v "dim")).testBit w
      rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw]
      exact hag w hw hwr
    have hRkB : ∀ q ∈ HoareAddNoCarryCoherent.recs (wk "cb") (bandWidth wk), q ∈ Rk ++ Bk :=
      fun q hq ↦ List.mem_append_left _ hq
    have hRBdim : ∀ q ∈ Rk ++ Bk, q < wk "dim" := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hRkdim q hq
      · exact hBkdim q hq
    have rows : ∀ u u', Adm u → Adm u' →
        forgetRest (v "dim") (Rk ++ Bk)
          (evalLin (stepCmd v false aenv tb k) (outerOf (v "dim") u u')) =
          forgetRest (v "dim") (Rk ++ Bk) ((fun _ _ ↦ (1 : ℂ)) u u' • outerOf (v "dim") (pi u)
            (pi u')) := by
      intro u u' hu hu'
      have hr := row_clean 0 (tripCtx c v k) wk aenv (tripCtx_values c v hv k)
        (fun n ↦ by rw [tripCtx_arr]; exact ht n) hL (by show 0 < v "modulus"; omega) 0
        (stepCmd v false aenv tb k)
        (fun g ↦ trip_blockAt 0 c v aenv tb hv ht hb k (hf k hkl) g) (Rk ++ Bk) hRkB hRBdim
        u u' hu.1 hu'.1 ((acc_avoids_iff wk u).mp hu.2) ((acc_avoids_iff wk u').mp hu'.2)
      rw [ph_zero, ph_zero, star_one, mul_one] at hr
      exact hr
    have hstage := marginal_stage Bk Rk hBkdim hRkdim Adm hAdm
      (evalLin (stepCmd v false aenv tb k)) (fun _ _ ↦ (1 : ℂ)) pi hkeep hpi
      (fun _ _ _ _ _ _ _ _ _ ↦ rfl) rows sigma hsigma (S ×ˢ S) wt (fun p ↦ M p.1)
      (fun p ↦ M p.2) hmeet he
    have hfin : ∀ i ∈ S, pi (M i) = hLab v (mem i).1 (mem i).2.1 (mem i).2.2
        (accN v tanf (mem i).2.1 (mem i).2.2 (k + 1)) := by
      intro i hi
      obtain ⟨hx, hr⟩ := hmem i hi
      exact piK_hLab v aenv h k hkl _ _ _ _ hx hr
        (accN_lt_pow v tanf tb h hf (mem i).2.1 (mem i).2.2 hx k (by omega))
    have hsub : ∀ w ∈ Rk ++ Bk, w ∈ Bk1 := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · have := (memRk w).mp hw
        exact (memBk1 w).mpr ⟨by omega, by omega⟩
      · have := (memBk w).mp hw
        exact (memBk1 w).mpr ⟨by omega, by omega⟩
    have hfit : ∀ w ∈ Rk ++ Bk, w < v "dim" := hRBdim
    rw [tripsCmd_succ, FormalRV.Framework.BaseCom.c_eval_useq]
    show forgetRest (v "dim") Bk1 (c_eval (stepCmd v false aenv tb k) sigma) = _
    rw [← forgetRest_absorb_subset (v "dim") _ Bk1 hsub hfit
      (c_eval (stepCmd v false aenv tb k) sigma)]
    change forgetRest (v "dim") Bk1 (forgetRest (v "dim") (Rk ++ Bk)
      (evalLin (stepCmd v false aenv tb k) sigma)) = _
    rw [hstage, forgetRest_absorb_subset (v "dim") _ Bk1 hsub hfit, superOf_pairs]
    refine congrArg _ (Finset.sum_congr rfl (fun p hp ↦ ?_))
    obtain ⟨h1p, h2p⟩ := Finset.mem_product.mp hp
    rw [mul_one, hfin p.1 h1p, hfin p.2 h2p]

end tripsA

#verify_clean stepReq_bm
#verify_clean supported_avoids_of_marginal
#verify_clean acc_avoids_iff
#verify_clean result_tab
#verify_clean accN_lt
#verify_clean piK_hLab
#verify_clean tripCtx_values
#verify_clean trip_blockAt
#verify_clean canon_off
#verify_clean tripsA

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
