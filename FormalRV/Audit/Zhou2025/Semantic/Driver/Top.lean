import FormalRV.Audit.Zhou2025.Semantic.Driver.Final
import FormalRV.Audit.Zhou2025.Semantic.Compilation.Requires
import FormalRV.Audit.Zhou2025.Semantic.Compilation.PrintedSpec

/-!
# ★★★ `zhou2025`, from its statements' rows

The source program lowers to the two runway preparations, the control flip and the window loop
(`Lower.prog_lower`); each callee enters through its row's action only (GE2021's
`pr_rowAction`, `had_rowAction`, `rm_rowAction`), every callee `requires` derived from the top
`requires` (`zh_src_req_of_requires`).  The window loop leaves the branch family
(`Loop.loop_family`); its records read GE2021's inverse-QFT distribution on the actual runway
family (`Final.records_read_ge`), which reads an outcome recoverable by Ekerå's lattice step with
probability at least `1 − ehTail − 2^{−ehB}` (`GERunway.rw_pure_selected_ge_recoverableJ`, the
coset floor `zhJ0`).

`zh_top_semantic` is the source row; `source_contract` discharges the compilation's
`SourceContract` from it.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace FormalRV.Audit.Zhou2025.Driver

open scoped ComplexOrder BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Zhou2025.Semantic (zhGadgets zhProgram zhDefs zhTop zhou_resource_definitions)
open FormalRV.Audit.Zhou2025.Compilation (zhP zhJ0 ZhSrcReq zh_src_req_of_requires)
open GEWordContract (word Cells PairAction)
open Matrix

/-! ## The `ensures` -/

/-- Zhou's `ensures`, as the reader parses it. -/
def zhOutputWriter : Writer :=
  .tensor (.tensor
    (.ketConst false (.range .q (.var "expWire") (.add (.var "expWire") (.var "wExp"))))
    (.ketConst false (.range .q (.var "addrZone") (.add (.var "addrZone")
      (.app "zoneStride" [.var "wExp", .var "wMul"])))))
    (.ketConst false (.range .q (.var "outBase") (.add (.var "outBase")
      (.app "outWidth" [.var "bits", .var "gSep", .var "pieceLen"]))))

theorem zhTop_ensures : zhTop.ensures = some { ket := .w zhOutputWriter } := rfl

/-- ★ **Zhou's `ensures` is cell support on the window wires, the zones and the output area.** -/
theorem zh_ensures_iff_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hg : 0 < v "gSep")
    (ρ : DensityMat (v "dim")) :
    AssertionHolds zhDefs (F + 6) c (v "dim") zhTop.ensures ρ ↔
      satCells (v "dim") (zeroBandCells (v "expWire") (v "wExp") ++
        (zeroBandCells (v "addrZone") (GEFullStatePilot.lwS (v "wExp") (v "wMul")) ++
          zeroBandCells (v "outBase") (zhP v * (v "pieceLen" + 1)))) ρ := by
  have x (f : Nat) (s : String) := valN_var zhDefs f c s (v s) (hv s)
  have hzr : ∀ (lo hi : SExpr) (a n : Nat), SExpr.evalF zhDefs (F + 6) c lo = (a : ℂ) →
      SExpr.evalF zhDefs (F + 6) c hi = ((a + n : Nat) : ℂ) →
      writerCells zhDefs (F + 6) c (.ketConst false (.range .q lo hi)) = zeroBandCells a n := by
    intro lo hi a n hl hh
    have hw := wires_range_q zhDefs (F + 6) c lo hi a (a + n) hl hh
    rw [Nat.add_sub_cancel_left] at hw
    simpa only [zeroBandCells, Nat.one_mul] using
      cellsEq_ketConst_stride zhDefs (F + 6) c false (.range .q lo hi) a 1 n hw
  have hzs : SExpr.evalF zhDefs (F + 6) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      ((GEFullStatePilot.lwS (v "wExp") (v "wMul") : Nat) : ℂ) :=
    FormalRV.Audit.GidneyEkera2021.HoareSourceLayoutValue.zone_stride_value (F + 3) _ _ c _ _
      (x _ "wExp") (x _ "wMul")
  have how := GEWordContract.slotWidth_value zhDefs "outWidth" GEFullStatePilot.new_outWidth_lookup
    GEFullStatePilot.new_pieceCount_lookup GEFullStatePilot.new_ceilDiv_lookup (F + 3) c _ _ _ _ _
    _ (x _ "bits") (x _ "gSep") (x _ "pieceLen") hg
  rw [zhTop_ensures]
  change satisfiesWriter zhDefs (F + 6) c (v "dim") zhOutputWriter ρ ↔ _
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ (by rfl)]
  unfold zhOutputWriter
  rw [writerCells_tensor, writerCells_tensor,
    hzr _ _ _ _ (x _ "expWire") (valN_add _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp")),
    hzr _ _ _ _ (x _ "addrZone") (valN_add _ _ _ _ _ _ _ (x _ "addrZone") hzs),
    hzr _ _ _ _ (x _ "outBase") (valN_add _ _ _ _ _ _ _ (x _ "outBase") how), List.append_assoc]

/-! ## The chain -/

/-- ★★★ **The prefix and the window loop leave the final branch family**: all `nE` exponent bits
read, the multiplications' records forgotten, the registers GE2021's `physT` after `nM` windows. -/
theorem zh_chain {dim : Nat} (T : Nat → Nat) {bits G cm N pb wb ob add az xw wE ctrl R0 nE : Nat}
    {P L nZ X wM nW tSize nM nA : Nat} (hP : P = (bits + G - 1) / G) (hL : L = G + cm)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hoa : ob + bits + cm ≤ add)
    (hrec : ctrl + 1 + nM * X ≤ R0) (hfit : R0 + nE ≤ dim) (hfitPL : bits + cm ≤ P * L)
    (hnA : 0 < nA) (h2 : nE ≤ 2 * nA) (hcov : ∀ k < nM, k * wE < nE) (hexp : nE ≤ nM * wE)
    (C1 C2 : BaseCom dim) (Mf : Nat → BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ GERunway.prZ0N bits cm G pb ob add z)
      (GERunway.prOut dim bits cm G N 1 pb ob add))
    (p2 : PairAction C2 (fun z ↦ GERunway.prZ0N bits cm G wb ob add z)
      (GERunway.prOut dim bits cm G N 0 wb ob add))
    (hH : ∀ k < nM, PairAction (FormalRV.QParam.Ex1.hBandCom dim xw (zW wE nE k))
      (fun z ↦ GEWordContract.setRegN z xw (zW wE nE k) 0)
      (fun z ↦ GEFullStatePilot.hadS (zW wE nE k) • ∑ a ∈ Finset.range (2 ^ zW wE nE k),
        word dim (GEWordContract.setRegN z xw (zW wE nE k) a)))
    (hM : ∀ k < nM, GEWordContract.MargAction (Mf k)
      (GERunway.mrPreN P L pb wb ob az nZ ctrl (ctrl + 1 + k * X) X)
      (restWires dim (GEWordContract.gapWires dim (ctrl + 1 + k * X) (ctrl + 1 + k * X + X)))
      (mulOut T P G L pb wb ob az nZ ctrl xw k nW tSize wE wM (ctrl + 1 + k * X) X)) :
    forgetRest dim (zhRecs dim (ctrl + 1) X nM)
        (c_eval (zhLoop dim xw R0 nA wE nE Mf nM) (c_eval (Com.embedU (BaseUCom.X ctrl))
          (c_eval C2 (c_eval C1 (word dim 0 * (word dim 0)ᴴ))))) =
      ∑ r ∈ Finset.range (2 ^ nE),
        zhPhi dim pb wb xw wE ctrl (P * L) R0 nE (zhRegs T P G L cm N wE wM nW tSize nM) (P * cm)
            nA nE r *
          (zhPhi dim pb wb xw wE ctrl (P * L) R0 nE (zhRegs T P G L cm N wE wM nW tSize nM)
            (P * cm) nA nE r)ᴴ := by
  subst hL
  have hPL1 : P * (G + cm + 1) = P * (G + cm) + P := by ring
  have h0 := prefix_state (bits := bits) (G := G) (cm := cm) (N := N) (pb := pb) (wb := wb)
    (ob := ob) (add := add) (xw := xw) (wE := wE) (ctrl := ctrl) (R0 := R0) (nE := nE) (dim := dim)
    T wM nW tSize nA (by rw [← hP]; omega) (by rw [← hP]; omega) hoa (by rw [← hP]; omega) hxc
    (by omega) (by omega) (by rw [← hP]; exact hfitPL) C1 C2 p1 p2
  rw [← hP] at h0
  have hloop := loop_family T (PL := P * (G + cm)) (c0 := ctrl + 1) rfl rfl hpw
    hwo hoz hzx hxc (Nat.lt_succ_self ctrl) hrec hfit hnA h2 hcov Mf hH hM _
    (GEWordContract.c_eval_posSemidef _ (GEWordContract.c_eval_posSemidef _
      (GEWordContract.c_eval_posSemidef _ (Matrix.posSemidef_self_mul_conjTranspose _)))) h0
    nM le_rfl
  rw [show zhPos wE nE nM = nE by unfold zhPos; omega] at hloop
  exact hloop

/-! ## The bound -/

section Bound

open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqftMat)

/-- The registers after the `numMults` windows, at the point. -/
abbrev zhRegsV (v : String → Nat) (T : Nat → Nat) : (Nat × Nat) × Nat → Nat × Nat :=
  zhRegs T (zhP v) (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp") (v "wMul")
    (v "numWinMul") (v "tSize") (v "numMults")

/-- The final branch of the records `r`, at the point. -/
noncomputable abbrev zhPhiV (v : String → Nat) (T : Nat → Nat) (r : Nat) : GEWordContract.Vec (v "dim") :=
  zhPhi (v "dim") (v "pBase") (v "wBase") (v "expWire") (v "wExp") (v "ctrl")
    (zhP v * v "pieceLen") (v "ctrl" + 1 + v "readBase") (v "nA" + v "ehL") (zhRegsV v T)
    (zhP v * v "cm") (v "nA") (v "nA" + v "ehL") r

/-- ★★★★ **The final family reads a recoverable outcome with probability at least
`1 − ehTail − 2^{−ehB}`, and has trace one.**  Any state whose retained part, the records `Bf`
below the readout forgotten, is the final branch family. -/
theorem zh_bound (v : String → Nat) (T tb : Nat → Nat) (R : ZhSrcReq v T tb) (c : Ctx)
    (ρ : DensityMat (v "dim")) (Bf : List Nat)
    (hBf : ∀ w ∈ Bf, w < v "ctrl" + 1 + v "readBase") (hBlt : ∀ w ∈ Bf, w < v "dim")
    (hfam : forgetRest (v "dim") Bf ρ = ∑ r ∈ Finset.range (2 ^ (v "nA" + v "ehL")),
      zhPhiV v T r * (zhPhiV v T r)ᴴ) :
    (1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" ≤
      ∑ w ∈ Finset.range (2 ^ (v "nA" + v "ehL")),
        if Recoverable (v "ehL") (v "ehM") (v "ehD") (v "ehA") (v "ehR0")
            (bitWord (Nat.testBit w) (v "nA")) (bitWord (fun j ↦ Nat.testBit w (v "nA" + j)) (v "ehL"))
        then (bandReadsProb (v "dim") ((List.range (v "nA" + v "ehL")).map
          (fun j ↦ v "ctrl" + 1 + v "readBase" + j)) w ρ).re else 0) ∧
      Matrix.trace ρ = 1 := by
  have R0 := R.toZhReq
  have hb := R0.bits
  have hwE := R0.wExp
  have hwM := R0.wMul
  have hgS := R0.gSep
  have hcm := R0.cm
  have hpiece := R0.piece
  have hnA := R0.nA
  have hL := R0.ehL
  have hM := R0.ehM
  have hPv : zhP v = 22 := by unfold zhP; rw [hb, hgS]
  have hnE : v "nA" + v "ehL" = 3029 := by rw [hnA, hL, hM]
  have hnMv : v "numMults" = 1010 := by rw [R0.nM, hnE, hwE]
  have hpw := R0.pw
  have hPL1 : zhP v * (v "pieceLen" + 1) = zhP v * v "pieceLen" + zhP v := by ring
  have hpwL : v "pBase" + zhP v * v "pieceLen" ≤ v "wBase" := by rw [hPL1] at hpw; omega
  have hwo := R0.wo
  have hoz := R0.oz
  have hzx := R0.zx
  have hxc := R0.xc
  have hwxL : v "wBase" + zhP v * v "pieceLen" ≤ v "expWire" := by
    have := Nat.two_pow_pos ((v "wExp" + v "wMul") / 2)
    have := Nat.two_pow_pos (v "wExp" + v "wMul" - (v "wExp" + v "wMul") / 2)
    rw [hPL1] at hwo hoz; omega
  have hrb := R0.rb
  have hrecS := R0.recS
  have hfitR := R0.fitR
  -- the virtual layout of the reference
  obtain ⟨xwV, hxwV⟩ : ∃ x, x = v "wBase" + zhP v * v "pieceLen" := ⟨_, rfl⟩
  obtain ⟨ctrlV, hctrlV⟩ : ∃ x, x = xwV + (v "nA" + v "ehL") := ⟨_, rfl⟩
  obtain ⟨dimV, hdimV⟩ : ∃ x, x = ctrlV + 1 := ⟨_, rfl⟩
  obtain ⟨p, q, hpp, hqq, hpq, hNpq, hD⟩ := R.factors
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hcop : (v "g").Coprime (v "N") := Nat.coprime_of_mul_modEq_one (v "gInv") R.ginv
  have hPG : v "bits" ≤ zhP v * v "gSep" := by rw [hPv, hb, hgS]; norm_num
  have hcap : v "N" ≤ 2 ^ (zhP v * v "gSep") :=
    le_of_lt (lt_of_lt_of_le R.Nbits (Nat.pow_le_pow_right (by norm_num) hPG))
  have hwrap : zhP v = 1 ∨ 2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1) ≤ zhJ0 v * v "N" := by
    refine Or.inr ?_
    have h1 := Nat.div_add_mod (2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1) + v "N" - 1) (v "N")
    have h2 := Nat.mod_lt (2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1) + v "N" - 1)
      (show 0 < v "N" by omega)
    show 2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1) ≤
      (2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1) + v "N" - 1) / v "N" * v "N"
    rw [Nat.mul_comm] at h1
    omega
  have hcover : GERunway.vwWidthN (zhP v) (v "gSep") (v "pieceLen") ≤ v "numWinMul" * v "wMul" := by
    have h := R.nWc
    have h1 := Nat.div_add_mod (GERunway.vwWidthN (zhP v) (v "gSep") (v "pieceLen") + v "wMul" - 1)
      (v "wMul")
    have h2 := Nat.mod_lt (GERunway.vwWidthN (zhP v) (v "gSep") (v "pieceLen") + v "wMul" - 1)
      (show 0 < v "wMul" by omega)
    rw [← h] at h1
    rw [Nat.mul_comm] at h1
    omega
  have htab : ∀ k < v "numMults", ∀ pass < 2, ∀ j < v "numWinMul",
      ∀ a < 2 ^ (v "wExp" + v "wMul"),
        T (((2 * k + pass) * v "numWinMul" + j) * v "tSize" + a) =
          GERunway.tableRwN (zhP v) (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
            (v "pieceLen") (v "nA") (v "nA" + v "ehL") k pass j a :=
    fun k hk pass hpass j hj a ha ↦ R.table k hk pass hpass j hj a (by rw [R.ts]; exact ha)
  have hregs := fun x ↦ zhRegs_lt T (zhP v) (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp")
    (v "wMul") (v "numWinMul") (v "tSize") hpiece (v "numMults") x
  -- the reference's bound
  have hJ := GERunway.rw_pure_selected_ge_recoverableJ dimV (zhP v) (v "gSep") (v "pieceLen") (v "cm")
    (v "N") (v "g") (v "gInv") p q (v "ehD") (v "wExp") (v "wMul") (v "numMults") (v "numWinMul")
    (v "tSize") (v "pBase") (v "wBase") xwV ctrlV (v "ehL") (v "ehM") (v "ehA") (v "ehR0") (v "ehB")
    (zhJ0 v) T hpiece (by rw [hPv]; norm_num) (by rw [hgS]; norm_num)
    (by rw [hpiece, hgS, hcm]; norm_num) (by rw [hpiece, hgS, hcm]; norm_num) hN1 hpp hqq hpq hNpq
    R.odd hD hcop R.ginv hcap hwrap hcover
    (fun k hk pass hpass j hj a ha ↦ by rw [← hnA]; exact htab k hk pass hpass j hj a ha)
    (by omega) (by omega) (by rw [hctrlV, hnA]) (by omega) (by omega)
    (by rw [hnMv, hwE, hL, hM]; norm_num) R.ehD
    (by rw [← hnA]; exact R.guard) (by rw [← hnA]; exact R.nA5) R.ehA R.ehR0 R.ehR0M R.budget
  dsimp only at hJ
  rw [← hnA] at hJ
  -- the driver's records read the reference's band, outcome by outcome
  have hdis : ∀ w ∈ Bf, ∀ q ∈ (List.range (v "nA" + v "ehL")).map (fun j ↦ v "ctrl" + 1 + v "readBase" + j),
      q ≠ w := by
    intro w hw q hq
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    have := hBf w hw
    omega
  have hread : ∀ w, w < 2 ^ (v "nA" + v "ehL") →
      bandReadsProb (v "dim") ((List.range (v "nA" + v "ehL")).map (fun j ↦ v "ctrl" + 1 + v "readBase" + j)) w ρ =
        bandReadsProb dimV ((List.range (v "nA" + v "ehL")).map (fun j ↦ xwV + j)) w
          ((giqftMat dimV 1 xwV (v "nA" + v "ehL") (v "nA") * ∑ x ∈ GERunway.ixSet (zhP v * v "cm") (v "nA" + v "ehL"),
              ((1 / (2 ^ (zhP v * v "cm") : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (v "nA" + v "ehL")) •
                word dimV (GERunway.rtwN (v "pBase") (v "wBase") xwV (v "nA" + v "ehL") ctrlV (zhP v * v "pieceLen")
                  (GERunway.physT T (zhP v) (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp")
                    (v "wMul") (v "numWinMul") (v "tSize") (v "numMults") x))) *
            (giqftMat dimV 1 xwV (v "nA" + v "ehL") (v "nA") * ∑ x ∈ GERunway.ixSet (zhP v * v "cm") (v "nA" + v "ehL"),
              ((1 / (2 ^ (zhP v * v "cm") : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (v "nA" + v "ehL")) •
                word dimV (GERunway.rtwN (v "pBase") (v "wBase") xwV (v "nA" + v "ehL") ctrlV (zhP v * v "pieceLen")
                  (GERunway.physT T (zhP v) (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp")
                    (v "wMul") (v "numWinMul") (v "tSize") (v "numMults") x)))ᴴ) := by
    intro w hw
    rw [← bandReadsProb_forgetRest_eq _ Bf hBlt hdis w ρ, hfam]
    exact records_read_ge T c hpiece hpwL hwxL R0.xc (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) w hw
  refine ⟨le_of_le_of_eq hJ (Finset.sum_congr rfl (fun w hw ↦ ?_)), ?_⟩
  · rw [hread w (Finset.mem_range.mp hw)]
  -- the trace
  have hnorm := (GERunway.rw_vector_errorJ T (nA := v "nA") (nE := v "nA" + v "ehL") (n := v "nA" + v "ehL") (J0 := zhJ0 v)
    (dim := dimV) (nM := v "numMults") (tSize := v "tSize") (wE := v "wExp") (g := v "g")
    (gInv := v "gInv") (pb := v "pBase") (wb := v "wBase") (xw := xwV) (ctrl := ctrlV) hpiece
    (by rw [hPv]; norm_num) (by rw [hgS]; norm_num) (by rw [hpiece, hgS, hcm]; norm_num)
    (by rw [hpiece, hgS, hcm]; norm_num) hN1 hcap hwrap R.ginv hcover htab (by omega) (by omega)
    (by omega) (by omega) _ (GERunway.normSq_amp (zhP v * v "cm") (v "nA" + v "ehL"))).2.1
  have hU := FormalRV.Audit.GidneyEkera2021.HoareIQFTIsometry.giqftMat_isometry dimV 1 xwV (v "nA" + v "ehL")
    (v "nA") one_pos (by omega) (Nat.mod_one _) (by omega) (by omega) (by omega)
  have hvalid := FormalRV.QParamSpec.BasisRecordStateValidity.pure_validState dimV _
    (by rw [FormalRV.QParamSpec.BasisPureEventDistance.sum_normSq_isometry _ hU]; exact hnorm)
  rw [← FormalRV.QParamSpec.BasisForget.trace_forgetRest (v "dim") Bf hBlt ρ,
    ← FormalRV.QParamSpec.Hoare.sum_bandReadsProb_eq_trace
      (show v "ctrl" + 1 + v "readBase" + (v "nA" + v "ehL") ≤ v "dim" by omega)]
  rw [← hvalid.2, ← FormalRV.QParamSpec.Hoare.sum_bandReadsProb_eq_trace
    (show xwV + (v "nA" + v "ehL") ≤ dimV by omega)]
  refine Finset.sum_congr rfl (fun w hw ↦ ?_)
  rw [FormalRV.QParamSpec.Hoare.strideWires_one_eq, FormalRV.QParamSpec.Hoare.strideWires_one_eq,
    ← hread w (Finset.mem_range.mp hw), bandReadsProb_forgetRest_eq _ Bf hBlt hdis w ρ]

end Bound

/-! ## The row -/

section Row

open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open GEWordContract (Binds bindCtx)

/-- ★★★★★ **`zhou2025`: the authored row, from its statements' rows.**  For every context
meeting the top `requires`, the parsed program lowers to a command that meets the parsed
`assumes`/`ensures`/`outcomes` and keeps states valid: the recycled-window readout reads an
outcome recoverable by Ekerå's lattice step with probability at least `1 − ehTail − 2^{−ehB}`. -/
theorem zh_top_semantic (F fuel : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhDefs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires) :
    ∃ B : BaseCom (v "dim"),
      (elabAt zhGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 60) env zhProgram).toBaseCom
        aenv (v "dim") venv 0 = some B ∧
      SemanticAt zhTop zhDefs (F + 6) c (v "dim") B := by
  have R := zh_src_req_of_requires F c v T tb hv hT hB hreq
  have R0 := R.toZhReq
  -- the point
  have hb := R0.bits
  have hwE := R0.wExp
  have hwM := R0.wMul
  have hgS := R0.gSep
  have hcm := R0.cm
  have hpiece := R0.piece
  have hW := R0.W
  have hnA := R0.nA
  have hL := R0.ehL
  have hM := R0.ehM
  have hPv : zhP v = 22 := by unfold zhP; rw [hb, hgS]
  have hnE : v "nA" + v "ehL" = 3029 := by rw [hnA, hL, hM]
  have hnMv : v "numMults" = 1010 := by rw [R0.nM, hnE, hwE]
  have hnWv : v "numWinMul" = 544 := by
    rw [R.nWc, hPv, hpiece, hgS, hcm, hwM]; rfl
  have hX : 2 * v "numWinMul" * GEFullStatePilot.laM (v "wExp" + v "wMul") (v "W") =
      v "windowRecords" := by
    rw [R0.wr, hwE, hwM, hW, hb]; rfl
  have hpw := R0.pw
  have hwo := R0.wo
  have hoz := R0.oz
  have hzx : v "addrZone" + GEFullStatePilot.lwS (v "wExp") (v "wMul") ≤ v "expWire" := R0.zx
  have hxc := R0.xc
  have hoa := R0.oa
  have hac := R0.ac
  have hfitR := R0.fitR
  have hrb := R0.rb
  have hrecS := R0.recS
  have hPL1 : zhP v * (v "pieceLen" + 1) = zhP v * v "pieceLen" + zhP v := by ring
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hrec : c.recBase = v "ctrl" + 1 := by
    obtain ⟨width, hw, hr⟩ := hrecord
    have hq : zhTop.qWidth = some (.add (.var "ctrl") (.lit 1)) := rfl
    rw [hq] at hw
    cases Option.some.inj hw
    simpa only [evalF_add_any, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_add, toN_natCast]
      using hr
  -- the callees' contexts
  let c1 := bindCtx c (GERunway.prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 1
    (v "gSep") (v "pBase") (v "outBase") (v "addBase"))
  have hc1 : Binds c1 (GERunway.prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 1
      (v "gSep") (v "pBase") (v "outBase") (v "addBase")) := by
    simp [c1, Binds, bindCtx, Ctx.lookupVar]
  let c2 := bindCtx c (GERunway.prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 0
    (v "gSep") (v "wBase") (v "outBase") (v "addBase"))
  have hc2 : Binds c2 (GERunway.prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 0
      (v "gSep") (v "wBase") (v "outBase") (v "addBase")) := by
    simp [c2, Binds, bindCtx, Ctx.lookupVar]
  let cH := fun k ↦ bindCtx c (GEFullStatePilot.hadBinds (v "dim") (v "expWire")
    (zWidth.eval (winEnv env k) aenv))
  have hcH : ∀ k, Binds (cH k) (GEFullStatePilot.hadBinds (v "dim") (v "expWire")
      (zWidth.eval (winEnv env k) aenv)) := fun k ↦ by
    simp [cH, Binds, bindCtx, Ctx.lookupVar]
  let cM := fun k ↦ bindCtx c (GERunway.rmBinds (v "dim") (v "wExp") (v "wMul") (v "W")
    (v "bits") (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
    (v "expWire") 0 k (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl")
    (v "ctrl" + 1 + k * v "windowRecords"))
  have hcM : ∀ k, Binds (cM k) (GERunway.rmBinds (v "dim") (v "wExp") (v "wMul") (v "W")
      (v "bits") (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
      (v "expWire") 0 k (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl")
      (v "ctrl" + 1 + k * v "windowRecords")) := fun k ↦ by
    simp [cM, Binds, bindCtx, Ctx.lookupVar]
  -- the program, lowered
  obtain ⟨C1, C2, Mf, hb1, hb2, hHf, hMf, hlow⟩ := prog_lower (v "dim") F fuel aenv env venv v
    hargs T tb hTT hTB c1 c2 hc1 hc2 cH cM hcH hcM (fun _ j ↦ hT j) (fun _ j ↦ hB j)
  -- the rows' actions
  have G1 : GERunway.PrGeom (v "dim") (v "bits") (v "cm") (v "gSep") (v "N") (v "Ninv") 1
      (v "pBase") (v "outBase") (v "addBase") :=
    ⟨by rw [hcm]; norm_num, by rw [hcm, hgS]; norm_num, by rw [hb]; norm_num, hN1, R.odd, R.Nbits,
      R.inv, R.Ninv, by rw [← hpiece, show (v "bits" + v "gSep" - 1) / v "gSep" = zhP v from rfl]; omega,
      hoa, by omega⟩
  have G2 : GERunway.PrGeom (v "dim") (v "bits") (v "cm") (v "gSep") (v "N") (v "Ninv") 0
      (v "wBase") (v "outBase") (v "addBase") :=
    ⟨by rw [hcm]; norm_num, by rw [hcm, hgS]; norm_num, by rw [hb]; norm_num, by omega, R.odd,
      R.Nbits, R.inv, R.Ninv,
      by rw [← hpiece, show (v "bits" + v "gSep" - 1) / v "gSep" = zhP v from rfl]; omega, hoa, by omega⟩
  have p1 := GERunway.pr_rowAction (fuel + 6 * (v "wExp" + v "wMul") + 36) _ _ _ _ _ _ _ _ _ _ c1
    hc1 G1 C1 hb1
  have p2 := GERunway.pr_rowAction (fuel + 6 * (v "wExp" + v "wMul") + 35) _ _ _ _ _ _ _ _ _ _ c2
    hc2 G2 C2 hb2
  have hcov : ∀ k < v "numMults", k * v "wExp" < v "nA" + v "ehL" := by
    intro k hk; rw [hnE, hwE]; rw [hnMv] at hk; omega
  have hzW : ∀ k < v "numMults", 0 < zW (v "wExp") (v "nA" + v "ehL") k := by
    intro k hk; have := hcov k hk; unfold zW; split_ifs <;> omega
  have hH : ∀ k < v "numMults", PairAction (FormalRV.QParam.Ex1.hBandCom (v "dim") (v "expWire")
      (zW (v "wExp") (v "nA" + v "ehL") k))
      (fun z ↦ GEWordContract.setRegN z (v "expWire") (zW (v "wExp") (v "nA" + v "ehL") k) 0)
      (fun z ↦ GEFullStatePilot.hadS (zW (v "wExp") (v "nA" + v "ehL") k) •
        ∑ a ∈ Finset.range (2 ^ zW (v "wExp") (v "nA" + v "ehL") k),
          word (v "dim") (GEWordContract.setRegN z (v "expWire")
            (zW (v "wExp") (v "nA" + v "ehL") k) a)) := by
    intro k hk
    have hw := width_eval env aenv v hargs k
    have h := GEFullStatePilot.had_rowAction F (v "dim") (v "expWire")
      (zWidth.eval (winEnv env k) aenv) (cH k) (hcH k) (by rw [hw]; exact hzW k hk)
      (by rw [hw]; have := zW_le (v "wExp") (v "nA" + v "ehL") k; omega) _ (hHf k)
    rw [hw] at h
    exact h
  have hTW : ∀ k < v "numMults", ∀ p, p < 2 → ∀ j, j < v "numWinMul" →
      ∀ a, a < 2 ^ (v "wExp" + v "wMul") →
        T (((2 * k + p) * v "numWinMul" + j) * v "tSize" + a) < 2 ^ v "W" := by
    intro k hk p hp j hj a ha
    rw [R.table k hk p hp j hj a (by rw [R.ts]; exact ha), hW]
    unfold GERunway.tableRwN
    exact lt_trans (Nat.mod_lt _ (by omega)) R.Nbits
  have hTab : ∀ k < v "numMults", ∀ p, p < 2 → ∀ j, j < v "numWinMul" →
      GEFullStatePilot.UNLTable (v "W") ((v "wExp" + v "wMul") / 2) (v "wExp" + v "wMul" - (v "wExp" + v "wMul") / 2)
        (((2 * k + p) * v "numWinMul" + j) * v "tSize") T tb := by
    intro k hk p hp j hj i hi lo hlo
    have h := R.phase _ (FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires.block_index_lt _ _
      k p j hk hp hj) i hi lo hlo
    unfold FormalRV.Audit.GidneyEkera2021.SemanticProof.tripOff
    exact h
  have hM : ∀ k < v "numMults", GEWordContract.MargAction (Mf k)
      (GERunway.mrPreN (zhP v) (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
        (GEFullStatePilot.lwS (v "wExp") (v "wMul")) (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords")
        (v "windowRecords"))
      (restWires (v "dim") (GEWordContract.gapWires (v "dim") (v "ctrl" + 1 + k * v "windowRecords")
        (v "ctrl" + 1 + k * v "windowRecords" + v "windowRecords")))
      (mulOut T (zhP v) (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "outBase")
        (v "addrZone") (GEFullStatePilot.lwS (v "wExp") (v "wMul")) (v "ctrl") (v "expWire") k
        (v "numWinMul") (v "tSize") (v "wExp") (v "wMul") (v "ctrl" + 1 + k * v "windowRecords")
        (v "windowRecords")) := by
    intro k hk
    have hkX : (k + 1) * v "windowRecords" ≤ v "numMults" * v "windowRecords" :=
      Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hkX
    have GM : GERunway.RMGeom (v "dim") (v "W") (v "bits") (v "gSep") (v "pieceLen") (v "pBase")
        (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 (v "numWinMul") (v "wExp")
        (v "wMul") (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords") :=
      ⟨by omega, by omega, by omega, R.nWc, hpw, hwo, hoz, hzx, by omega, by omega, by omega,
        by rw [hX]; omega, by omega, by omega, by rw [hpiece, hcm]; omega,
        by rw [hpiece, hcm, hgS]; norm_num, by rw [hW, hb]; norm_num,
        by rw [hW, hb, hgS]; norm_num⟩
    have h := GERunway.rm_rowAction F (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep")
      (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 k
      (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords") T
      (cM k) (hcM k) (fun j ↦ hT j) GM
      (fun g' ↦ GERunway.rm_req (F + 3 * ((v "bits" + v "gSep" - 1) / v "gSep" - 1) + 6) _
        ((hcM k).amp g') (fun j ↦ hT j) (fun j ↦ hB j) GM (hTW k hk) (hTab k hk)) (Mf k) (hMf k)
    rw [hX] at h
    have hg : (fun z ↦ GEWordContract.setRegN (GERunway.rmQN T ((v "bits" + v "gSep" - 1) / v "gSep")
        (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
        (GEFullStatePilot.lwS (v "wExp") (v "wMul")) (v "ctrl") (v "expWire" + 0 * v "wExp") k
        (v "numWinMul") (v "tSize") (v "wExp") (v "wMul") z) (v "ctrl" + 1 + k * v "windowRecords")
        (v "ctrl" + 1 + k * v "windowRecords" + v "windowRecords" -
          (v "ctrl" + 1 + k * v "windowRecords")) 0) =
        mulOut T (zhP v) (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "outBase")
          (v "addrZone") (GEFullStatePilot.lwS (v "wExp") (v "wMul")) (v "ctrl") (v "expWire") k
          (v "numWinMul") (v "tSize") (v "wExp") (v "wMul") (v "ctrl" + 1 + k * v "windowRecords")
          (v "windowRecords") := by
      funext z
      unfold mulOut
      rw [Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel_left]
    rw [hg] at h
    exact h
  -- the chain
  have hfam := zh_chain T (bits := v "bits") (G := v "gSep") (cm := v "cm") (N := v "N")
    (pb := v "pBase") (wb := v "wBase") (ob := v "outBase") (add := v "addBase")
    (az := v "addrZone") (xw := v "expWire") (wE := v "wExp") (ctrl := v "ctrl")
    (R0 := v "ctrl" + 1 + v "readBase") (nE := v "nA" + v "ehL") (P := zhP v) (L := v "pieceLen")
    (nZ := GEFullStatePilot.lwS (v "wExp") (v "wMul")) (X := v "windowRecords") (wM := v "wMul")
    (nW := v "numWinMul") (tSize := v "tSize") (nM := v "numMults") (nA := v "nA") rfl hpiece hpw
    hwo hoz hzx hxc hoa (by rw [hrb]) (by omega)
    (by rw [hpiece, hPv, hb, hcm, hgS]; norm_num) (by omega) (by omega) hcov
    (by rw [hnE, hnMv, hwE]; norm_num) C1 C2 Mf p1 p2 hH
    (fun k hk ↦ by simpa only [Nat.add_assoc] using hM k hk)
  -- the final state
  set B := zProgCom (v "dim") (v "numMults") (v "expWire") aenv env (v "ctrl" + 1) (v "ctrl") C1 C2
    Mf with hBd
  have hBeval : ∀ ρ, c_eval B ρ = c_eval (zhLoop (v "dim") (v "expWire")
      (v "ctrl" + 1 + v "readBase") (v "nA") (v "wExp") (v "nA" + v "ehL") Mf (v "numMults"))
      (c_eval (Com.embedU (BaseUCom.X (v "ctrl"))) (c_eval C2 (c_eval C1 ρ))) := by
    intro ρ
    simp only [hBd, zProgCom, c_eval_useq]
    rw [loopCom_eq (v "dim") aenv env v hargs (v "numMults") (v "ctrl" + 1) Mf]
  set ρf := c_eval B (word (v "dim") 0 * (word (v "dim") 0)ᴴ) with hρf
  have hfam' : forgetRest (v "dim") (zhRecs (v "dim") (v "ctrl" + 1) (v "windowRecords")
      (v "numMults")) ρf = ∑ r ∈ Finset.range (2 ^ (v "nA" + v "ehL")),
        zhPhiV v T r * (zhPhiV v T r)ᴴ := by
    rw [hρf, hBeval]
    exact hfam
  have hpsd : ρf.PosSemidef :=
    GEWordContract.c_eval_posSemidef _ (Matrix.posSemidef_self_mul_conjTranspose _)
  have hrecs := zhRecs_mem (v "dim") (v "ctrl" + 1) (v "windowRecords") (v "numMults")
    (by omega)
  have hBf : ∀ w ∈ zhRecs (v "dim") (v "ctrl" + 1) (v "windowRecords") (v "numMults"),
      w < v "ctrl" + 1 + v "readBase" := fun w hw ↦ by
    have := hrecs w hw; rw [hrb]; omega
  have hBlt : ∀ w ∈ zhRecs (v "dim") (v "ctrl" + 1) (v "windowRecords") (v "numMults"),
      w < v "dim" := fun w hw ↦ by have := hrecs w hw; omega
  obtain ⟨hbound0, htrace⟩ := zh_bound v T tb R c ρf _ hBf hBlt hfam'
  -- the `ensures`
  set Lc := zeroBandCells (v "expWire") (v "wExp") ++
    (zeroBandCells (v "addrZone") (GEFullStatePilot.lwS (v "wExp") (v "wMul")) ++
      zeroBandCells (v "outBase") (zhP v * (v "pieceLen" + 1))) with hLc
  have hLpos : ∀ p ∈ Lc, ((v "expWire" ≤ p.1 ∧ p.1 < v "expWire" + v "wExp") ∨
      (v "addrZone" ≤ p.1 ∧ p.1 < v "addrZone" + GEFullStatePilot.lwS (v "wExp") (v "wMul")) ∨
      (v "outBase" ≤ p.1 ∧ p.1 < v "outBase" + zhP v * (v "pieceLen" + 1))) ∧ p.2 = false := by
    intro p hp
    simp only [hLc, List.mem_append] at hp
    rcases hp with hp | hp | hp <;> obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;>
      exact ⟨by dsimp only; omega, rfl⟩
  have hLlt : ∀ p ∈ Lc, p.1 < v "dim" := fun p hp ↦ by have := (hLpos p hp).1; omega
  have hLdis : ∀ p ∈ Lc, ∀ w ∈ zhRecs (v "dim") (v "ctrl" + 1) (v "windowRecords")
      (v "numMults"), p.1 ≠ w := fun p hp w hw ↦ by
    have := (hLpos p hp).1; have := hrecs w hw; omega
  have hcells : ∀ (regs : Nat × Nat) (r : Nat), Cells Lc (zhWord (v "pBase") (v "wBase")
      (v "expWire") (v "wExp") (v "ctrl") (zhP v * v "pieceLen") (v "ctrl" + 1 + v "readBase")
      (v "nA" + v "ehL") regs 0 r) := by
    intro regs r p hp
    obtain ⟨hq, hp2⟩ := hLpos p hp
    rw [hp2, zhWord_bit]
    split_ifs <;> first | omega | simp
  have hsat : satCells (v "dim") Lc (∑ r ∈ Finset.range (2 ^ (v "nA" + v "ehL")),
      zhPhiV v T r * (zhPhiV v T r)ᴴ) := by
    unfold satCells
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    have hfix : cellsProj (v "dim") Lc * zhPhiV v T r = zhPhiV v T r := by
      unfold zhPhiV zhPhi
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [Matrix.mul_smul, GEFullStatePilot.cellsProj_word_of_cells hLlt (hcells _ r)]
    rw [← Matrix.mul_assoc, hfix, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hfix]
  have hens := satCells_of_forgetRest Lc _ hLlt hBlt hLdis ρf hpsd (by rw [hfam']; exact hsat)
  -- the outcome
  have hev := Compilation.eventProb_eq_band F c (v "dim") (v "readBase") (v "nA") (v "ehM")
    (v "ehL") (v "ehD") (v "ehA") (v "ehR0") (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) (hv _)
    (by rw [hrec]; omega) ρf
  have hbound : 1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" ≤
      (eventProb zhDefs (F + 6) c (v "dim") ρf Compilation.eventRec).re := by
    rw [hev]
    simp only [Complex.re_sum, apply_ite, Complex.zero_re]
    rw [hrec]
    exact hbound0
  -- the packaged row
  refine ⟨B, hlow, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_⟩
  intro ρ hρ
  have hρ0 := FormalRV.Audit.GidneyEkera2021.HoareInitialState.parsed_assumes_eq_zero zhDefs
    (F + 6) c (v "dim") (hv "dim") ρ hρ.1 hρ.2
  subst hρ0
  rw [GEFullStatePilot.zeroKet_word]
  refine ⟨⟨hpsd, htrace⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (zh_ensures_iff_cells F c v hv (by rw [hgS]; norm_num) _).mpr hens
  · rw [zhTop_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · unfold specOutcomes
    rw [Compilation.source_outcomes]
    change (SExpr.evalF zhDefs (F + 6) c
      FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.recBound).re ≤ _
    rw [zhou_resource_definitions,
      FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.recBound_value (F + 5) c (v "ehM")
        (v "ehL") (v "ehA") (v "ehR0") (v "ehB") (by have := R.nA5; omega) (hv _) (hv _) (hv _)
        (hv _) (hv _)]
    exact hbound

/-- The compilation's source is the driver's parse, gadget for gadget. -/
theorem source_gadgets_eq : Compilation.zhSourceGadgets = zhGadgets := rfl

theorem source_program_eq : Compilation.zhSourceProgram = zhProgram := rfl

/-- ★★★★★★ **The source contract holds**: every elaboration of the source program meets
`zhou2025`'s row, at every point meeting its `requires` with the tables given and the records at
`ctrl + 1`.  This is the premise `Compilation.SourceContract` of the artifact's theorems. -/
theorem source_contract (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhDefs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires) :
    Compilation.SourceContract F env aenv c (v "dim") :=
  Compilation.sourceContract_of_elab (venv := venv) (k := 6 * (v "wExp" + v "wMul") + 60)
    (fun f ↦ by
      obtain ⟨B, hl, hs⟩ := zh_top_semantic F f env venv aenv c v T tb hv hargs hrecord hTT hTB
        hT hB hreq
      refine ⟨B, ?_, hs⟩
      rw [source_gadgets_eq, source_program_eq, ← Nat.add_assoc]
      exact hl)

end Row

#verify_clean zhTop_ensures
#verify_clean zh_ensures_iff_cells
#verify_clean zh_chain
#verify_clean zh_bound
#verify_clean zh_top_semantic
#verify_clean source_contract

end FormalRV.Audit.Zhou2025.Driver
