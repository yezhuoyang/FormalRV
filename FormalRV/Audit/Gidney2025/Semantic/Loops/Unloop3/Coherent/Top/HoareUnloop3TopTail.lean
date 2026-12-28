import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Top.HoareUnloop3TopBranch
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareMzFramedRow

/-!
# Reverse third loop's closing tail on a pair of data labels

This module carries the reverse third loop's closing tail (Z readout of the helper rail, X readout of the
residue, copy, products, vent, releases, uncopy) on a pair of data labels, from the callees' parsed rows and
the inline readout gates: the readout's sign and the vent's sign cancel on every branch, and with the tail's
records forgotten the pair's residue is cleared (`tail_pair`). `mz_pair` shows that the Z readout leaves a
pair with a zero rail and zero records unchanged.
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
open ResourceProof (gDefs)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ReadoutGraphSupport (evalLin pair_of_two_family)
open HoareUnloop3TopCells (TopLayout mzV mz_geometry)
open HoareMzFramedRow (lin lout)
open HoareDlogTables (Tables)

/-! ### The Z readout of a zero rail, from its row -/

def mzCtx (v : String → Nat) : Ctx :=
  { vars := [("W", (mzV v "W" : ℂ)), ("base", (mzV v "base" : ℂ)), ("stride", (3 : ℂ)),
      ("cb", (mzV v "cb" : ℂ)), ("dim", (mzV v "dim" : ℂ))] }

theorem mzCtx_values (v : String → Nat) : HoareMzFramedRow.Values (mzCtx v) (mzV v) := by
  intro n hn
  simp only [HoareReadoutContracts.names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp [mzCtx, Ctx.lookupVar, mzV]

theorem lin_eq_lout (v : String → Nat) (G : HoareReadoutContracts.Geometry (mzV v)) (z q : Nat) :
    lin (mzV v) 0 z q = lout (mzV v) 0 z q := by
  by_cases hr : ∃ k < mzV v "W", q = mzV v "base" + mzV v "stride" * k
  · obtain ⟨k, hk, rfl⟩ := hr
    rw [HoareMzFramedRow.lin_rail (mzV v) G 0 z k hk, HoareMzFramedRow.lout_rail (mzV v) 0 z k hk]
    simp
  by_cases hc : ∃ k < mzV v "W", q = mzV v "cb" + k
  · obtain ⟨k, hk, rfl⟩ := hc
    rw [HoareMzFramedRow.lin_rec (mzV v) G 0 z k hk, HoareMzFramedRow.lout_rec (mzV v) G 0 z k hk]
    simp
  push Not at hr hc
  rw [HoareMzFramedRow.lin_off (mzV v) 0 z q (fun k hk ↦ ⟨hr k hk, hc k hk⟩),
    HoareMzFramedRow.lout_off (mzV v) 0 z q (fun k hk ↦ ⟨hr k hk, hc k hk⟩)]

/-- The Z readout, read from its parsed row, leaves a pair with a zero rail and zero records
unchanged. -/
theorem mz_pair (F : Nat) (v : String → Nat) (h : TopLayout v) (f g : Nat → Bool)
    (hfr : ∀ k < v "ell" + 1, f (v "helpBase" + 1 + 3 * k) = false)
    (hfc : ∀ k < v "ell" + 1, f (HoareUnloop3TopLowering.base v + k) = false)
    (hgr : ∀ k < v "ell" + 1, g (v "helpBase" + 1 + 3 * k) = false)
    (hgc : ∀ k < v "ell" + 1, g (HoareUnloop3TopLowering.base v + k) = false) :
    c_eval (HoareUnloop3TopLowering.mzCmd v) (outerOf (v "dim") f g) = outerOf (v "dim") f g := by
  set V := mzV v
  show c_eval (HoareUnloop3TopLowering.mzCmd v) (outerOf (V "dim") f g) = outerOf (V "dim") f g
  have G := mz_geometry v h
  have hvm := mzCtx_values v
  have hB := HoareMzFramedRow.block gDefs F (mzCtx v) V hvm
  unfold Block at hB
  rw [HoareMzFramedRow.row_binders] at hB
  -- the family equation at every amplitude table
  let vIn : (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ V "dim")) (Fin 1) ℂ :=
    ∑ z ∈ Finset.range (2 ^ V "dim"), (LinearMap.proj z).smulRight (f_to_vec (V "dim") (lin V 0 z))
  have fam : ∀ a : Nat → ℂ, c_eval (HoareUnloop3TopLowering.mzCmd v) (vIn a * (vIn a)ᴴ) =
      vIn a * (vIn a)ᴴ := by
    intro a
    let cc : Ctx := { (mzCtx v).withVar "x" ((0 : Nat) : ℂ) with amps := ("α", a) ::
      (mzCtx v).amps }
    have hcc : HoareMzFramedRow.Values cc V :=
      (hvm.bind "x" (by simp [HoareReadoutContracts.names]) _).amp "α" a
    have hx : cc.lookupVar "x" = ((0 : Nat) : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
    have hr := HoareMzFramedRow.requires_of_geometry gDefs F V cc hcc G
    have hBA := hB 0 (by
      rw [valN_toN (valN_pow gDefs F (mzCtx v) _ _ 2 (V "W") (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (hvm "W" (by simp [HoareReadoutContracts.names]))))]
      exact Nat.two_pow_pos _) a hr
    have hvIn : vIn a = ∑ z ∈ Finset.range (2 ^ V "dim"), a z • f_to_vec (V "dim") (lin V 0 z) := by
      simp [vIn, LinearMap.sum_apply]
    have hamp : ∀ z, cc.lookupAmp "α" z = a z := fun z ↦ by simp [cc, Ctx.lookupAmp]
    have hin : AssertionHolds gDefs F cc (V "dim") HoareMzFramedRow.mzRow.assumes
        (vIn a * (vIn a)ᴴ) := by
      rw [HoareMzFramedRow.row_assumes]
      apply satisfiesKetStab_of_eq
      rw [HoareMzFramedRow.fam_vector gDefs F cc V hcc _ rfl (lin V 0)
        (HoareMzFramedRow.basis_in gDefs F cc V hcc G 0 hx), hvIn]
      simp only [hamp]
    have hE := hBA _ hin
    rw [HoareMzFramedRow.row_ensures] at hE
    change satisfiesKetStab gDefs F cc (V "dim") (HoareMzFramedRow.fam HoareMzFramedRow.outW)
      _ at hE
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (HoareMzFramedRow.names_out gDefs F cc V hcc G),
      HoareMzFramedRow.fam_vector gDefs F cc V hcc _ rfl (lout V 0)
        (HoareMzFramedRow.basis_out gDefs F cc V hcc G 0 hx)] at hE
    change c_eval (MzOutcomes.mzChain (V "dim") (V "base") (V "stride") (V "cb") (V "W")) _ = _
    rw [hE, hvIn]
    have e : ∀ z, f_to_vec (V "dim") (lout V 0 z) = f_to_vec (V "dim") (lin V 0 z) :=
      fun z ↦ f_to_vec_congr _ _ _ (fun q _ ↦ (lin_eq_lout v G z q).symm)
    simp only [hamp, e]
  -- the pair of two members
  have hp := marginal_pair_of_pure_family (HoareUnloop3TopLowering.mzCmd v) [] vIn vIn
    (fun a ↦ by simp only [forgetRest_nil]; exact fam a)
  have key (z z' : Nat) (hz : z < 2 ^ V "dim") (hz' : z' < 2 ^ V "dim") :
      c_eval (HoareUnloop3TopLowering.mzCmd v) (outerOf (V "dim") (lin V 0 z) (lin V 0 z')) =
        outerOf (V "dim") (lin V 0 z) (lin V 0 z') := by
    have h1 := hp (Pi.single z 1) (Pi.single z' 1)
    simp (config := { zeta := false }) only [forgetRest_nil] at h1
    have single (x : Nat) (hx : x < 2 ^ V "dim") : vIn (Pi.single x 1) =
        f_to_vec (V "dim") (lin V 0 x) := by
      simp only [vIn, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hne; simp [Pi.single_apply, hne]
      · intro hn; exact absurd (Finset.mem_range.mpr hx) hn
    unfold outerOf
    rw [← single z hz, ← single z' hz']
    exact h1
  -- the data labels are members
  have mem (u : Nat → Bool) (hur : ∀ k < v "ell" + 1, u (v "helpBase" + 1 + 3 * k) = false)
      (huc : ∀ k < v "ell" + 1, u (HoareUnloop3TopLowering.base v + k) = false) :
      ∀ q, q < V "dim" → u q = lin V 0 (natOf (V "dim") u) q := by
    intro q hq
    by_cases hr : ∃ k < V "W", q = V "base" + V "stride" * k
    · obtain ⟨k, hk, rfl⟩ := hr
      rw [HoareMzFramedRow.lin_rail V G 0 _ k hk]
      simpa using! hur k hk
    by_cases hc : ∃ k < V "W", q = V "cb" + k
    · obtain ⟨k, hk, rfl⟩ := hc
      rw [HoareMzFramedRow.lin_rec V G 0 _ k hk]
      simpa using! huc k hk
    push Not at hr hc
    rw [HoareMzFramedRow.lin_off V 0 _ q (fun k hk ↦ ⟨hr k hk, hc k hk⟩),
      HoareMzFramedRow.spect_at V _ q hq, natOf_testBit _ _ _ hq]
  rw [outerOf_congr _ _ _ _ (mem f hfr hfc) (mem g hgr hgc),
    key _ _ (natOf_lt _ _) (natOf_lt _ _)]

#verify_clean mz_pair


section tail3
variable {T : Tables} (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
  (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (N : TopNum T v tanf tb)
include F ht N

/-- The tail on a pair of admitted data labels: with the tail's records forgotten, the pair's
residue is cleared and nothing else changes. -/
theorem tail_pair (f g : Nat → Bool) (d d' : Nat) (hf : TailIn T v f d) (hg : TailIn T v g d') :
    forgetRest (v "dim") (tailRecs v) (c_eval (tailCmd v tb) (outerOf (v "dim") f g)) =
      forgetRest (v "dim") (tailRecs v) (outerOf (v "dim") (brX v 0 f) (brX v 0 g)) := by
  obtain ⟨hP, hres, hfit, hcut, hrh, hdl, hgeo⟩ := tail_geo c v tanf tb ht N
  have lay := N.lay
  set bT := HoareUnloop3TopLowering.base v with hbT
  set W := v "ell" + 1 with hW
  set mr := bT + v "ell" + 1 with hmr
  set rb := bT + 2 * v "ell" + 2 with hrb
  set cp := cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3") with hcp
  set pl := HoareUnloop3StepCells.productsLabel v with hpl
  have hw3 : v "w3" + 1 ≤ 2 ^ v "w3" := Nat.lt_two_pow_self
  have hbc : v "cb" ≤ bT := Nat.le_add_right _ _
  have lp1 := lay.addr_pp; have lp2 := lay.pp_top; have lp3 := lay.top_cb
  have lp4 := lay.help_addr
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hsep : ∀ a b, a < W → b < W → v "resBase" + 1 + 3 * a ≠ mr + b := by
    intro a b ha hb; have := lay.help_addr; have := lay.addr_pp; have := lay.pp_top
    have := lay.top_cb; omega
  have hsepC : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" →
      v "dlogBase" + 1 + 3 * i ≠ v "addrBase" + 1 * k := by
    intro i k hi hk; have := lay.help_addr; omega
  -- the label facts along a branch
  have brOff (u : Nat → Bool) (m q : Nat) (hd : ∀ k < W, q ≠ v "resBase" + 1 + 3 * k)
      (hr : ∀ k < W, q ≠ mr + k) : brX v m u q = u q :=
    HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr
  have brRec (u : Nat → Bool) (m k : Nat) (hk : k < W) : brX v m u (mr + k) = m.testBit k :=
    HoareXReadoutInstrument.branch_record _ _ _ _ _ _ _ hk
  have brData (u : Nat → Bool) (m k : Nat) (hk : k < W) :
      brX v m u (v "resBase" + 1 + 3 * k) = false :=
    HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by decide) hsep k hk
  have cpOff (u : Nat → Bool) (q : Nat) (hq : ∀ i < 2 * v "w3", q ≠ v "addrBase" + 1 * i) :
      cp u q = u q := cascActS_off _ _ _ _ _ _ _ hq
  have plOff (u : Nat → Bool) (q : Nat) (hq : v "ppBase" + 2 ^ (2 * v "w3") ≤ q ∨ q < v "ppBase") :
      pl u q = u q := by
    have ha := lay.addr_pp
    have hg3 := (HoareUnloop3TopCells.pow3 (v "w3") lay.w_pos).2.2
    rw [hpl]; unfold HoareUnloop3StepCells.productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") lay.w_pos
      (by omega) _ _ (by rintro ⟨j, hj, he⟩; omega), ppAct_off (v "w3") (v "addrBase")
      (v "ppBase") lay.w_pos (by omega) _ _ (by rintro ⟨j, hj, he⟩; omega)]
  -- the pp band and the release records of a copied branch label
  have hppZ (u : Nat → Bool) (e m : Nat) (hu : TailIn T v u e) :
      ∀ j < 2 ^ (2 * v "w3"), cp (brX v m u) (v "ppBase" + j) = false := by
    intro j hj
    rw [cpOff _ _ (fun i hi ↦ by omega),
      brOff _ _ _ (fun k _ ↦ by omega)
      (fun k _ ↦ by omega), hu.pp j hj]
  have hrelZ (u : Nat → Bool) (e m : Nat) (hu : TailIn T v u e) :
      ∀ q, rb ≤ q → q < rb + HoareUnloop3StepCells.relW v + HoareUnloop3StepCells.relW v →
        cp (brX v m u) q = false := by
    intro q hq hd
    have := lay.addr_pp; have := lay.pp_top; have := lay.top_cb; have := lay.help_addr
    rw [cpOff _ _ (fun i hi ↦ by omega), brOff _ _ _ (fun k _ ↦ by omega) (fun k _ ↦ by omega)]
    exact hu.recs q (by omega) (by omega)
  -- (1)-(2) the two readouts
  have h1 := mz_pair F v lay f g hf.rail
    (fun k hk ↦ hf.recs _ (by omega) (by omega)) hg.rail
    (fun k hk ↦ hg.recs _ (by omega) (by omega))
  have h2 := HoareXReadoutInstrument.chain_pair (v "dim") W (v "resBase" + 1) 3 mr (by decide)
    (fun k hk ↦ hres k hk) (by omega) hsep f g
    (fun k hk ↦ hf.recs _ (by omega) (by omega)) (fun k hk ↦ hg.recs _ (by omega) (by omega))
  -- (3) per branch: copy, products, vent
  have hbr (m : Nat) : c_eval (HoareUnloop3TopLowering.ventCmd v tb)
      (c_eval (HoareUnloop3StepLowering.ppHCmd v) (c_eval (HoareUnloop3StepLowering.ppLCmd v)
        (c_eval (HoareUnloop3TopLowering.cxCmd v) (outerOf (v "dim") (brX v m f) (brX v m g))))) =
      (FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa
        (HoareUnloop3StepLowering.phaseMask v tb (v "ventC" * 4096)) (v "ppBase")
        (v "ppBase" + 2 ^ v "w3") mr W (2 ^ v "w3") (2 ^ v "w3")
        (pl (cp (brX v m f))) (pl (cp (brX v m g)))) •
        outerOf (v "dim") (pl (cp (brX v m f))) (pl (cp (brX v m g))) := by
    rw [cx_pair F c v hgeo]
    have e := pp_pair v hP _ _ (hppZ f d m hf) (hppZ g d' m hg)
    replace e := (c_eval_useq _ _ _).symm.trans e
    rw [e]
    have hg3 := (HoareUnloop3TopCells.pow3 (v "w3") lay.w_pos).2.2
    unfold HoareUnloop3TopLowering.ventCmd HoareUnloop3StepLowering.phaseCom
    exact FormalRV.Shor.ProgramAdapters.ParityGridPair.mpp_pair_any _ _ _ _ _ _ _ _ le_rfl (by omega)
      (by omega) _ _
  -- the coefficient of a branch
  have hcoef (m : Nat) :
      (HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m f *
        HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m g) *
      (FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa
        (HoareUnloop3StepLowering.phaseMask v tb (v "ventC" * 4096)) (v "ppBase")
        (v "ppBase" + 2 ^ v "w3") mr W (2 ^ v "w3") (2 ^ v "w3")
        (pl (cp (brX v m f))) (pl (cp (brX v m g)))) = 1 := by
    have hrecEq (u : Nat → Bool) (b : Nat) (hb : b < W) :
        pl (cp (brX v m u)) (mr + b) = m.testBit b := by
      rw [plOff _ _ (Or.inl (by omega)),
        cpOff _ _ (fun i hi ↦ by omega), brRec u m b hb]
    rw [FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa_agree _ _ _ _ _ _ _ _ _ (fun b hb ↦ by
      rw [hrecEq f b hb, hrecEq g b hb]), HoareUnloop3StepCells.grid_sign_self,
      HoareUnloop3StepCells.grid_sign_self]
    have ef : (∏ b ∈ Finset.range W, if pl (cp (brX v m f)) (mr + b) then
        HoareUnloop3StepCells.ventSign v tb (v "ventC" * 4096) b (pl (cp (brX v m f))) else 1) =
        ∏ b ∈ Finset.range W, if m.testBit b then
          HoareUnloop3StepCells.ventSign v tb (v "ventC" * 4096) b (pl (cp (brX v m f))) else 1 :=
      Finset.prod_congr rfl (fun b hb ↦ by rw [hrecEq f b (Finset.mem_range.mp hb)])
    have eg : (∏ b ∈ Finset.range W, if pl (cp (brX v m g)) (mr + b) then
        HoareUnloop3StepCells.ventSign v tb (v "ventC" * 4096) b (pl (cp (brX v m g))) else 1) =
        ∏ b ∈ Finset.range W, if m.testBit b then
          HoareUnloop3StepCells.ventSign v tb (v "ventC" * 4096) b (pl (cp (brX v m g))) else 1 :=
      Finset.prod_congr rfl (fun b hb ↦ by rw [hrecEq g b (Finset.mem_range.mp hb)])
    rw [ef, eg]
    have cf := branch_cancel c v tanf tb ht N f d m hf
    have cg := branch_cancel c v tanf tb ht N g d' m hg
    simp only at cf cg
    have sg : star (HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m g) =
        HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m g :=
      HoareXReadoutInstrument.phase_star _ _ _ _ _
    calc _ = (HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m f *
          ∏ b ∈ Finset.range W, if m.testBit b then HoareUnloop3StepCells.ventSign v tb
            (v "ventC" * 4096) b (pl (cp (brX v m f))) else 1) *
        star (HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m g *
          ∏ b ∈ Finset.range W, if m.testBit b then HoareUnloop3StepCells.ventSign v tb
            (v "ventC" * 4096) b (pl (cp (brX v m g))) else 1) := by
          rw [star_mul', sg]; ring
      _ = 1 := by rw [cf, cg, star_one, mul_one]
  -- (4) the assembly
  have hrelH : HoareUnloop3TopLowering.relHCmd v = PPRelease.ppReleaseCom (v "dim") (v "w3")
      (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") (rb + HoareUnloop3StepCells.relW v)
      PPRelease.lamCZ := by
    unfold HoareUnloop3TopLowering.relHCmd HoareUnloop3StepCells.relW
    rw [show bT + 2 * v "ell" + 2 + 2 ^ v "w3" - v "w3" - 1 =
      rb + (2 ^ v "w3" - v "w3" - 1) by omega]
  set relRecs := relRecsAt v rb with hRR
  have hRRmem : ∀ q ∈ relRecs, rb ≤ q ∧ q < rb + HoareUnloop3StepCells.relW v +
      HoareUnloop3StepCells.relW v ∧ q < v "dim" := by
    intro q hq
    rw [hRR, relRecsAt, List.mem_filter, HoareProductFamilyConsume.above, List.mem_filter,
      List.mem_range] at hq
    simp only [decide_eq_true_eq] at hq
    exact ⟨hq.1.2, hq.2, hq.1.1⟩
  have hcoef₂ (m : Nat) : (1 / 2 : ℂ) ^ W *
      ((HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m f *
        HoareXReadoutInstrument.phase (v "resBase" + 1) 3 W m g) *
      (FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa
        (HoareUnloop3StepLowering.phaseMask v tb (v "ventC" * 4096)) (v "ppBase")
        (v "ppBase" + 2 ^ v "w3") mr W (2 ^ v "w3") (2 ^ v "w3")
        (pl (cp (brX v m f))) (pl (cp (brX v m g))))) = (1 / 2 : ℂ) ^ W := by
    rw [hcoef m, mul_one]
  -- the state after the vent
  have hs2 : c_eval (HoareUnloop3TopLowering.ventCmd v tb)
      (c_eval (HoareUnloop3StepLowering.ppHCmd v) (c_eval (HoareUnloop3StepLowering.ppLCmd v)
        (c_eval (HoareUnloop3TopLowering.cxCmd v) (c_eval (HoareUnloop3TopLowering.mxCmd v)
          (c_eval (HoareUnloop3TopLowering.mzCmd v) (outerOf (v "dim") f g)))))) =
      ∑ m ∈ Finset.range (2 ^ W), (1 / 2 : ℂ) ^ W •
        outerOf (v "dim") (pl (cp (brX v m f))) (pl (cp (brX v m g))) := by
    rw [h1]
    change c_eval _ (c_eval _ (c_eval _ (c_eval _ (c_eval (HoareReadoutContracts.mxChain (v "dim")
      (v "resBase" + 1) 3 mr W) (outerOf (v "dim") f g))))) = _
    rw [h2]
    simp only [c_eval_smul, c_eval_finset_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    change (1 / 2 : ℂ) ^ W • ((HoareXReadoutInstrument.phase _ _ _ m f *
      HoareXReadoutInstrument.phase _ _ _ m g) • c_eval _ (c_eval _ (c_eval _ (c_eval _
        (outerOf (v "dim") (brX v m f) (brX v m g)))))) = _
    rw [hbr m, smul_smul, smul_smul, mul_assoc, hcoef₂]
  -- the state after the releases, with their records forgotten
  have hs3 : forgetRest (v "dim") relRecs (c_eval (HoareUnloop3TopLowering.relHCmd v)
      (c_eval (HoareUnloop3TopLowering.relLCmd v)
        (∑ m ∈ Finset.range (2 ^ W), (1 / 2 : ℂ) ^ W •
          outerOf (v "dim") (pl (cp (brX v m f))) (pl (cp (brX v m g)))))) =
      forgetRest (v "dim") relRecs (∑ m ∈ Finset.range (2 ^ W), (1 / 2 : ℂ) ^ W •
        outerOf (v "dim") (cp (brX v m f)) (cp (brX v m g))) := by
    simp only [c_eval_finset_sum, c_eval_smul]
    change c_eval (resetChain (v "dim") relRecs) _ = c_eval (resetChain (v "dim") relRecs) _
    simp only [c_eval_finset_sum, c_eval_smul]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    congr 1
    have e := rel_pair v hP rb (by omega) hfit (cp (brX v m f)) (cp (brX v m g))
      (hppZ f d m hf) (hppZ g d' m hg) (hrelZ f d m hf) (hrelZ g d' m hg)
    rw [c_eval_useq, ← hrelH] at e
    exact e
  -- the uncopy, through the cascade's row
  have hst := ReadoutGraphSupport.marginal_stage relRecs [] (fun q hq ↦ (hRRmem q hq).2.2)
    (by simp) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (evalLin (HoareUnloop3TopLowering.cxCmd v)) (fun _ _ ↦ 1) cp
    (fun u _ q hq ↦ cpOff u q (fun i hi ↦ by have := (hRRmem q hq).1; omega))
    (fun u u₁ _ _ hag q hq hqn ↦ by
      by_cases hta : ∃ j < 2 * v "w3", q = v "addrBase" + 1 * j
      · obtain ⟨j, hj, rfl⟩ := hta
        have htC : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" → i ≠ k →
            v "addrBase" + 1 * i ≠ v "addrBase" + 1 * k := by intro i k _ _ h; omega
        rw [hcp, cascActS_at _ _ _ _ _ _ j hj hsepC htC, cascActS_at _ _ _ _ _ _ j hj hsepC htC,
          hag _ hq hqn, hag (v "dlogBase" + 1 + 3 * j) (by omega) (fun hm ↦ by
            have := (hRRmem _ hm).1; have := lay.help_addr; omega)]
      · push Not at hta
        rw [cpOff u q hta, cpOff u₁ q hta, hag q hq hqn])
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun u u₁ _ _ ↦ by
      change forgetRest _ _ (c_eval _ _) = _
      rw [cx_pair F c v hgeo, one_smul])
    _ (fun _ _ _ ↦ ⟨trivial, trivial⟩) (Finset.range (2 ^ W)) (fun _ ↦ (1 / 2 : ℂ) ^ W)
    (fun m ↦ cp (brX v m f)) (fun m ↦ cp (brX v m g)) (fun _ _ _ ↦ ⟨trivial, trivial⟩) hs3
  simp only [List.nil_append, mul_one] at hst
  -- the whole tail
  have hsub : ∀ q ∈ relRecs, q ∈ tailRecs v := by
    intro q hq
    obtain ⟨h1q, h2q, -⟩ := hRRmem q hq
    rw [tailRecs, HoareAddNoCarryCoherent.mem_recs]
    exact ⟨q - bT, by omega, by omega⟩
  have hfitR : ∀ q ∈ relRecs, q < v "dim" := fun q hq ↦ (hRRmem q hq).2.2
  have hK : ∀ q ∈ tailRecs v, q < v "dim" := by
    intro q hq
    rw [tailRecs, HoareAddNoCarryCoherent.mem_recs] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    unfold HoareUnloop3StepCells.relW at hk hfit; omega
  show forgetRest (v "dim") (tailRecs v) (c_eval (HoareUnloop3TopLowering.cxCmd v)
    (c_eval (HoareUnloop3TopLowering.relHCmd v) (c_eval (HoareUnloop3TopLowering.relLCmd v)
      (c_eval (HoareUnloop3TopLowering.ventCmd v tb) (c_eval (HoareUnloop3StepLowering.ppHCmd v)
        (c_eval (HoareUnloop3StepLowering.ppLCmd v) (c_eval (HoareUnloop3TopLowering.cxCmd v)
          (c_eval (HoareUnloop3TopLowering.mxCmd v) (c_eval (HoareUnloop3TopLowering.mzCmd v)
            (outerOf (v "dim") f g)))))))))) = _
  rw [hs2, ← forgetRest_absorb_subset _ _ _ hsub hfitR]
  change forgetRest (v "dim") (tailRecs v) (forgetRest (v "dim") relRecs
    (evalLin (HoareUnloop3TopLowering.cxCmd v) _)) = _
  rw [hst, forgetRest_absorb_subset _ _ _ hsub hfitR]
  -- the uncopy undoes the copy, and every branch forgets to the same pair
  have hcc (u : Nat → Bool) (m : Nat) : cp (cp (brX v m u)) = brX v m u :=
    funext (fun q ↦ cp_cp v hsepC _ q)
  simp only [hcc]
  change c_eval (resetChain (v "dim") (tailRecs v)) _ = _
  rw [c_eval_finset_sum]
  have inT (q : Nat) : q ∈ tailRecs v ↔ bT ≤ q ∧
      q < bT + (2 * v "ell" + 2 + 2 * HoareUnloop3StepCells.relW v) := by
    rw [tailRecs, HoareAddNoCarryCoherent.mem_recs]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro h; exact ⟨q - bT, by omega, by omega⟩
  have offT (u : Nat → Bool) (m₁ : Nat) (q : Nat) (hn : q ∉ tailRecs v) :
      brX v m₁ u q = if ∃ k < W, q = v "resBase" + 1 + 3 * k then false else u q := by
    by_cases hd : ∃ k < W, q = v "resBase" + 1 + 3 * k
    · obtain ⟨k, hk, rfl⟩ := hd
      rw [ite_eq_left ⟨k, hk, rfl⟩, brData u m₁ k hk]
    · rw [ite_eq_right hd]
      push Not at hd
      exact brOff u m₁ q hd (fun k hk he ↦ hn ((inT q).mpr ⟨by omega, by omega⟩))
  have onT (u : Nat → Bool) (e : Nat) (hu : TailIn T v u e) (m₁ q : Nat) (hq : q ∈ tailRecs v) :
      brX v m₁ u q = if mr ≤ q ∧ q < mr + W then m₁.testBit (q - mr) else false := by
    obtain ⟨hq1, hq2⟩ := (inT q).mp hq
    by_cases hr : mr ≤ q ∧ q < mr + W
    · rw [ite_eq_left hr, show q = mr + (q - mr) by omega, brRec u m₁ _ (by omega)]
      congr 1; omega
    · rw [ite_eq_right hr, brOff u m₁ q (fun k _ ↦ by omega) (fun k hk ↦ by omega)]
      exact hu.recs q hq1 hq2
  have hcoll : ∀ m ∈ Finset.range (2 ^ W), c_eval (resetChain (v "dim") (tailRecs v))
      ((1 / 2 : ℂ) ^ W • outerOf (v "dim") (brX v m f) (brX v m g)) =
      (1 / 2 : ℂ) ^ W • forgetRest (v "dim") (tailRecs v)
        (outerOf (v "dim") (brX v 0 f) (brX v 0 g)) := by
    intro m _
    rw [c_eval_smul]
    congr 1
    change forgetRest _ _ _ = _
    apply HoareUnloop3StepCells.forgetRest_outerOf_congr (tailRecs v) hK
    · intro q _ hn; rw [offT f m q hn, offT f 0 q hn]
    · intro q _ hn; rw [offT g m q hn, offT g 0 q hn]
    · intro q hq; rw [onT f d hf m q hq, onT g d' hg m q hq]
    · intro q hq; rw [onT f d hf 0 q hq, onT g d' hg 0 q hq]
  rw [Finset.sum_congr rfl hcoll, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h2W : ((2 ^ W : Nat) : ℂ) * (1 / 2 : ℂ) ^ W = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  rw [h2W, one_smul]

end tail3

#verify_clean tail_pair

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
