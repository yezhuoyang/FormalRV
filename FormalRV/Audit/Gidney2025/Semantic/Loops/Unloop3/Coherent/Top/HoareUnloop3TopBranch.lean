import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Top.HoareUnloop3TopProducts

/-!
# Pieces of the reverse third loop's closing tail

This module gives the pieces of the reverse third loop's closing tail: the copy through the cascade's row
(`cx_pair`, an involution on the tail's labels by `cp_cp`), the product registers of a copied label
(`pl_bands`), the tail's commands and admitted labels (`tailCmd`, `tailRecs`, `TailIn`, `tail_geo`), and the
cancellation of the X readout's sign against the vent's sign on every branch (`branch_cancel`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisCascade (cascActS cascActS_at cascActS_off)
open FormalRV.Audit.Gidney2025.LookupPP (ppAct ppAct_bands relAct)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppAct_off relAct_off ppUpto)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphSupport (evalLin pair_of_two_family)
open HoareUnloop3TopCells (TopLayout mzV mz_geometry)
open HoareDlogTables (Tables)

/-! ### The copy, from the cascade's row -/

theorem cx_pair (F : Nat) (c : Ctx) (v : String → Nat)
    (hg : HoareCascadeContract.Geometry (HoareUnloop3TopLowering.copyValues v))
    (f g : Nat → Bool) :
    c_eval (HoareUnloop3TopLowering.cxCmd v) (outerOf (v "dim") f g) =
      outerOf (v "dim") (cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3") f)
        (cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3") g) := by
  have hp := pair_of_two_family (evalLin (HoareUnloop3TopLowering.cxCmd v)) LinearMap.id f g id
    (cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3")) (fun _ ↦ 1) (fun β ↦ by
      have := HoareCascadeConsume.row_on_superposition F c
        (HoareUnloop3TopLowering.copyValues v) hg Finset.univ β (fun z ↦ if z then g else f) _
        (HoareCascadeContract.block F c (HoareUnloop3TopLowering.copyValues v))
      simpa only [mul_one, id] using this)
  simpa using hp

#verify_clean cx_pair

/-! ### The copy is an involution on the tail's labels -/

theorem cp_cp (v : String → Nat) (hsep : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" →
      v "dlogBase" + 1 + 3 * i ≠ v "addrBase" + 1 * k) (f : Nat → Bool) (q : Nat) :
    cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3")
      (cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3") f) q = f q := by
  have ht : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" → i ≠ k →
      v "addrBase" + 1 * i ≠ v "addrBase" + 1 * k := by intro i k _ _ h; omega
  by_cases hq : ∃ j < 2 * v "w3", q = v "addrBase" + 1 * j
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [cascActS_at _ _ _ _ _ _ j hj hsep ht, cascActS_at _ _ _ _ _ _ j hj hsep ht,
      cascActS_off _ _ _ _ _ _ _ (fun i _ he ↦ hsep j i hj (by omega) he)]
    cases f (v "addrBase" + 1 * j) <;> cases f (v "dlogBase" + 1 + 3 * j) <;> rfl
  · push Not at hq
    rw [cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ hq i hi),
      cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ hq i hi)]

/-! ### The product registers of a copied label -/

theorem pl_bands (v : String → Nat) (h : PLay v) (u : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), u (v "ppBase" + j) = false) :
    (∀ lo, lo < 2 ^ v "w3" → HoareUnloop3StepCells.productsLabel v u (v "ppBase" + lo) =
      ppUpto (bitWord (fun t ↦ u (v "addrBase" + t)) (2 * v "w3")) lo (v "w3")) ∧
    (∀ hi, hi < 2 ^ v "w3" → HoareUnloop3StepCells.productsLabel v u
        (v "ppBase" + 2 ^ v "w3" + hi) =
      ppUpto (bitWord (fun t ↦ u (v "addrBase" + t)) (2 * v "w3") / 2 ^ v "w3") hi (v "w3")) := by
  obtain ⟨hg1, hg2, hg3⟩ := h.pow
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  set A := bitWord (fun t ↦ u (v "addrBase" + t)) (2 * v "w3") with hA
  have lo : ∀ j < 2 ^ v "w3", u (v "ppBase" + j) = false := fun j hj ↦ hz j (by omega)
  have addrL (t : Nat) (ht : t < v "w3") :
      u (v "addrBase" + t) = (A % 2 ^ v "w3").testBit t := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, hA,
      testBit_bitWord _ _ _ (by omega)]
  have hi0 : ∀ j < 2 ^ v "w3", ppAct (v "w3") (v "addrBase") (v "ppBase") u
      (v "ppBase" + 2 ^ v "w3" + j) = false := by
    intro j hj
    rw [ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    simpa only [Nat.add_assoc] using hz (2 ^ v "w3" + j) (by omega)
  have addrH (t : Nat) (ht : t < v "w3") :
      ppAct (v "w3") (v "addrBase") (v "ppBase") u (v "addrBase" + v "w3" + t) =
        (A / 2 ^ v "w3").testBit t := by
    rw [ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
      (by rintro ⟨j, hj, he⟩; omega), ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      hA, testBit_bitWord _ _ _ (by omega)]
    congr 1; omega
  constructor
  · intro j hj
    unfold HoareUnloop3StepCells.productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ (v "ppBase" + j) (by rintro ⟨t, ht, he⟩; omega)]
    rw [(ppAct_bands _ _ _ _ h.w_pos hsL u lo addrL).1 j hj]
    exact GidneyEkera2021.SemanticProof.ppUpto_congr _ _ _ _ (fun k hk ↦ by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and])
  · intro j hj
    unfold HoareUnloop3StepCells.productsLabel
    exact (ppAct_bands _ _ _ _ h.w_pos hsH _ hi0 addrH).1 j hj

#verify_clean cp_cp
#verify_clean pl_bands

/-! ### The tail on a pair -/

/-- The tail's commands after the Z readout. -/
noncomputable def tailRest (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (HoareUnloop3TopLowering.cxCmd v) (.useq (HoareUnloop3StepLowering.ppLCmd v)
    (.useq (HoareUnloop3StepLowering.ppHCmd v) (.useq (HoareUnloop3TopLowering.ventCmd v tb)
      (.useq (HoareUnloop3TopLowering.relLCmd v) (.useq (HoareUnloop3TopLowering.relHCmd v)
        (HoareUnloop3TopLowering.cxCmd v))))))

/-- The whole tail. -/
noncomputable def tailCmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (HoareUnloop3TopLowering.mzCmd v) (.useq (HoareUnloop3TopLowering.mxCmd v) (tailRest v tb))

/-- The tail's records. -/
def tailRecs (v : String → Nat) : List Nat :=
  HoareAddNoCarryCoherent.recs (HoareUnloop3TopLowering.base v)
    (2 * v "ell" + 2 + 2 * HoareUnloop3StepCells.relW v)

/-- A data label the tail admits, at exponent `d`. -/
structure TailIn (T : Tables) (v : String → Nat) (f : Nat → Bool) (d : Nat) : Prop where
  rail : ∀ k < v "ell" + 1, f (v "helpBase" + 1 + 3 * k) = false
  recs : ∀ q, HoareUnloop3TopLowering.base v ≤ q →
    q < HoareUnloop3TopLowering.base v + (2 * v "ell" + 2 + 2 * HoareUnloop3StepCells.relW v) →
      f q = false
  addr : ∀ t < 2 * v "w3", f (v "addrBase" + t) = false
  pp : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false
  dlog : ∀ t < 2 * v "w3", f (v "dlogBase" + 1 + 3 * t) = d.testBit t
  res : ∀ k < v "ell" + 1, f (v "resBase" + 1 + 3 * k) =
    (T.gr (v "i") ^ (d % 2 ^ (2 * v "w3")) % T.pr (v "i")).testBit k

/-- The X readout's branch at record word `m`. -/
noncomputable def brX (v : String → Nat) (m : Nat) (f : Nat → Bool) : Nat → Bool :=
  HoareXReadoutInstrument.branch (v "resBase" + 1) 3 (HoareUnloop3TopLowering.base v + v "ell" + 1)
    (v "ell" + 1) m f

section tail
variable {T : Tables} (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
  (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (N : TopNum T v tanf tb)
include ht N

/-- The tail's geometry, from the top's layout. -/
theorem tail_geo : PLay v ∧
    (∀ k < v "ell" + 1, v "resBase" + 1 + 3 * k < v "dim") ∧
    HoareUnloop3TopLowering.base v + 2 * v "ell" + 2 +
      HoareUnloop3StepCells.relW v + HoareUnloop3StepCells.relW v ≤ v "dim" ∧
    v "ppBase" + 2 ^ (2 * v "w3") ≤ HoareUnloop3TopLowering.base v ∧
    v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase" ∧
    v "dlogBase" + 3 * (2 * v "w3") ≤ v "resBase" ∧
    HoareCascadeContract.Geometry (HoareUnloop3TopLowering.copyValues v) := by
  have lay := N.lay
  have h1 := lay.ell2; have h2 := lay.w_pos; have h3 := lay.W3a2; have h6 := lay.dlog_res
  have h7 := lay.res_help; have h8 := lay.help_addr; have h9 := lay.addr_pp
  have h10 := lay.pp_dim; have h11 := lay.band_rec; have h12 := lay.rec_top
  have h13 := lay.rec_dim; have h14 := lay.windows_D; have h16 := lay.pp_top
  have h17 := lay.top_cb
  have hwD : 2 * v "w3" ≤ v "D" := by
    have := Nat.mul_le_mul_right (v "w3") h3; omega
  have hb : HoareUnloop3TopLowering.base v = v "cb" + (v "W3a" - 2) * (2 * v "W3b" *
    HoareUnloop3StepCells.bandWidth v) := rfl
  have hpw := Nat.two_pow_pos (2 * v "w3"); have hpw1 := Nat.two_pow_pos (v "w3")
  unfold HoareUnloop3StepCells.relW
  refine ⟨⟨h2, h9, h10⟩, fun k hk ↦ by omega, by omega, by omega, h7, by omega,
    ⟨by show 0 < 3; omega, by show 0 < 1; omega, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun i j hi hj ↦ ?_⟩⟩
  · change v "dlogBase" + 1 + 3 * i < v "dim"; change i < 2 * v "w3" at hi; omega
  · change v "addrBase" + 1 * i < v "dim"; change i < 2 * v "w3" at hi; omega
  · change v "dlogBase" + 1 + 3 * i ≠ v "addrBase" + 1 * j
    change i < 2 * v "w3" at hi; change j < 2 * v "w3" at hj; omega

end tail

#verify_clean tail_geo

section tail2
variable {T : Tables} (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
  (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (N : TopNum T v tanf tb)
include ht N

/-- On one branch, the X readout's sign and the vent's sign of the copied product label
cancel. -/
theorem branch_cancel (u : Nat → Bool) (e m : Nat) (hu : TailIn T v u e) :
    let W := v "ell" + 1
    let F' := HoareUnloop3StepCells.productsLabel v
      (cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3") (brX v m u))
    HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m u *
      (∏ b ∈ Finset.range W, if m.testBit b then
        HoareUnloop3StepCells.ventSign v tb (v "ventC" * 4096) b F' else 1) = 1 := by
  intro W F'
  obtain ⟨hP, hres, hfit, hcut, hrh, hdl, hgeo⟩ := tail_geo c v tanf tb ht N
  have lay := N.lay
  have hbc : v "cb" ≤ HoareUnloop3TopLowering.base v := Nat.le_add_right _ _
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hsep : ∀ a b, a < W → b < W → v "resBase" + 1 + 3 * a ≠
      HoareUnloop3TopLowering.base v + v "ell" + 1 + b := by
    intro a b ha hb; have := lay.help_addr; have := lay.addr_pp; have := lay.pp_top
    have := lay.top_cb; omega
  set cp := cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3") with hcp
  -- the copied address is the exponent's low window
  have hsepC : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" →
      v "dlogBase" + 1 + 3 * i ≠ v "addrBase" + 1 * k := by
    intro i k hi hk; have := lay.help_addr; omega
  have htC : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" → i ≠ k →
      v "addrBase" + 1 * i ≠ v "addrBase" + 1 * k := by intro i k _ _ h; omega
  have hbrOff (q : Nat) (hq1 : ∀ k < W, q ≠ v "resBase" + 1 + 3 * k)
      (hq2 : ∀ k < W, q ≠ HoareUnloop3TopLowering.base v + v "ell" + 1 + k) :
      brX v m u q = u q := HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hq1 hq2
  have haddr (t : Nat) (hts : t < 2 * v "w3") :
      cp (brX v m u) (v "addrBase" + t) = e.testBit t := by
    have e1 := cascActS_at (v "dlogBase" + 1) 3 (v "addrBase") 1 (brX v m u) (2 * v "w3") t hts
      hsepC htC
    rw [Nat.one_mul] at e1
    rw [hcp, e1, hbrOff _ (fun k _ ↦ by have := lay.help_addr; omega)
      (fun k _ ↦ by have := lay.pp_top; have := lay.top_cb; have := lay.addr_pp; omega),
      hbrOff _ (fun k _ ↦ by omega)
      (fun k _ ↦ by
        have := lay.help_addr; have := lay.pp_top; have := lay.top_cb; have := lay.addr_pp; omega),
      hu.addr t hts, hu.dlog t hts]
    cases e.testBit t <;> rfl
  set ad := bitWord (fun t ↦ cp (brX v m u) (v "addrBase" + t)) (2 * v "w3") with had
  have hadv : ad = e % 2 ^ (2 * v "w3") := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow]
    by_cases hts : t < 2 * v "w3"
    · rw [had, testBit_bitWord _ _ _ hts, haddr t hts, decide_eq_true hts, Bool.true_and]
    · rw [had, testBit_bitWord_high _ _ _ (by omega), decide_eq_false hts, Bool.false_and]
  -- the product registers of the copied label
  have hpz : ∀ j < 2 ^ (2 * v "w3"), cp (brX v m u) (v "ppBase" + j) = false := by
    intro j hj
    rw [hcp, cascActS_off _ _ _ _ _ _ _ (fun i hi ↦ by have := lay.addr_pp; omega),
      hbrOff _ (fun k _ ↦ by have := lay.help_addr; have := lay.addr_pp; omega)
      (fun k _ ↦ by have := lay.pp_top; have := lay.top_cb; omega), hu.pp j hj]
  obtain ⟨hl, hh⟩ := pl_bands v hP _ hpz
  rw [← had] at hl hh
  have hlaw : HoareUnloop3StepCells.VentLaw v tanf tb (v "ventC") := fun b hb lo hlo hi hhi ↦
    N.ventBar b hb lo hlo hi hhi
  have hc := HoareUnloop3StepCells.vent_readout_cancel v tanf tb (v "ventC") m ad hlaw F'
    hl (fun hi hhi ↦ hh hi hhi)
  rw [hadv, N.ventVal _ (Nat.mod_lt _ (Nat.two_pow_pos _))] at hc
  refine Eq.trans ?_ hc
  congr 1
  rw [HoareUnloop3StepCells.sign_eq_prod]
  unfold HoareXReadoutInstrument.phase
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  rw [hu.res k (Finset.mem_range.mp hk)]

end tail2

#verify_clean branch_cancel

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
