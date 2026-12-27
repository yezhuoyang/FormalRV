import FormalRV.Audit.Textbook.Semantic.Compilation.ControlElimination.Top
import FormalRV.Audit.Textbook.Semantic.Compilation.Admission.Top
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesRow
import FormalRV.Descent.Passes.Ground.GroundChannel
import FormalRV.QParamSpec.Hoare.Semantic

import FormalRV.QParamSpec.Hoare.Basis.BasisCover

/-!
# Textbook Shor: the source row is a contract of the control-eliminated program

The row of `Shor.prog` is proved on the prepared input state (`specTriple`, `specOutcomesOf`:
`Semantic/Composition`, `Semantic/Readout/Outcomes`).  The pass chain's endpoint asks for a
contract on every valid state meeting the `assumes` (`SemanticAt`), of the program it compiled,
which is the control-eliminated one.  This module closes both gaps:

* `shAssW_pins`: the row's `assumes` names every wire, so a valid state meeting it is the
  prepared basis state (`FormalRV/QParamSpec/Hoare/Basis/BasisCover.lean`);
* that state is zero on the four wires control elimination adds, so the control-eliminated
  program's channel on it is the source's (`vanilla_ctrlElim_sound`);
* the output is a valid state: the control-eliminated program is admitted, hence trace
  preserving (`source_tracePres`);
* `elaborated_semantic`: at the order `j` (the row's guard `BasicSetting` holds at `r = j`) and
  under the row's `requires` there, every execution of the control-eliminated program meets the
  row's `assumes`, `ensures` and `outcomes`.

No hypothesis on `N` is added to the row's: the outcome row is taken at every modulus
(`vanillaShor_outcomes_direct`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## `shor`'s `assumes` pins its input -/

namespace FormalRV.QParamSpec.CorpusShorRow

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame (satCells satisfiesWriter_iff_satCells writerCells_tensor
  cellsEq_ketE_stride cellsEq_ketConst_stride)
open FormalRV.QParamSpec.Hoare (ValidState valid_satCells_cover)
open Matrix

/-- The cells of `shor`'s `assumes`: `|0⟩` on `q[0, m)`, `R` on `q[m, m+bits)`, `|0⟩` on
`q[m+bits, dim)`. -/
theorem shAssW_cells (de : DefEnv) (F : Nat) (cx : Ctx) (dim m bits R : Nat)
    (hm : SExpr.evalF de F cx (SExpr.var "m") = (m : ℂ))
    (hmb : SExpr.evalF de F cx ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : SExpr.evalF de F cx (SExpr.var "dim") = (dim : ℂ))
    (hR : toN (SExpr.evalF de F cx (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R) :
    writerCells de F cx shAssW =
      ((List.range m).map (fun i ↦ (0 + 1 * i, false)) ++
        (List.range bits).map (fun i ↦ (m + 1 * i, Nat.testBit R i))) ++
        (List.range (dim - (m + bits))).map (fun i ↦ (m + bits + 1 * i, false)) := by
  have hA : Band.wires de F cx (Band.range Space.q (SExpr.lit 0) (SExpr.var "m")) =
      strideWires 0 1 m := by
    rw [wires_range_q de F cx _ _ 0 m (evalF_lit_any de F cx 0) hm, Nat.sub_zero]
  have hB : Band.wires de F cx
      (Band.range Space.q (SExpr.var "m") ((SExpr.var "m").add (SExpr.var "bits"))) =
      strideWires m 1 bits := by
    rw [wires_range_q de F cx _ _ m (m + bits) hm hmb, Nat.add_sub_cancel_left]
  have hC : Band.wires de F cx
      (Band.range Space.q ((SExpr.var "m").add (SExpr.var "bits")) (SExpr.var "dim")) =
      strideWires (m + bits) 1 (dim - (m + bits)) :=
    wires_range_q de F cx _ _ (m + bits) dim hmb hd
  unfold shAssW
  rw [writerCells_tensor, writerCells_tensor,
    cellsEq_ketConst_stride de F cx false _ 0 1 m hA,
    cellsEq_ketE_stride de F cx _ _ m 1 bits R hB hR,
    cellsEq_ketConst_stride de F cx false _ (m + bits) 1 (dim - (m + bits)) hC]

/-- **`shor`'s `assumes` pins a valid state**: it is the basis state the writer denotes
(`shAssW_basis`). -/
theorem shAssW_pins (de : DefEnv) (F : Nat) (cx : Ctx) (dim m bits R : Nat)
    (hm : SExpr.evalF de F cx (SExpr.var "m") = (m : ℂ))
    (hmb : SExpr.evalF de F cx ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : SExpr.evalF de F cx (SExpr.var "dim") = (dim : ℂ))
    (hR : toN (SExpr.evalF de F cx (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (ρ : DensityMat dim) (hv : ValidState ρ) (h : satisfiesWriter de F cx dim shAssW ρ) :
    ρ = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign m bits R) *
          (f_to_vec dim (FormalRV.QParam.Ex1.bandAssign m bits R))ᴴ := by
  have hc : satCells dim (writerCells de F cx shAssW) ρ :=
    (satisfiesWriter_iff_satCells de F cx dim shAssW sh_assumes_isBasis ρ).mp h
  refine valid_satCells_cover _ _ ?_ hv hc
  intro q hq
  have hb : FormalRV.QParam.Ex1.bandAssign m bits R q =
      if m ≤ q ∧ q < m + bits then Nat.testBit R (q - m) else false := rfl
  rw [shAssW_cells de F cx dim m bits R hm hmb hd hR, hb]
  by_cases h1 : q < m
  · rw [ite_eq_right (by omega)]
    refine List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨q, List.mem_range.mpr h1, ?_⟩))
    show (0 + 1 * q, false) = (q, false)
    rw [Nat.zero_add, Nat.one_mul]
  · by_cases h2 : q < m + bits
    · rw [ite_eq_left ⟨by omega, h2⟩]
      refine List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨q - m, List.mem_range.mpr (by omega), ?_⟩))
      show (m + 1 * (q - m), Nat.testBit R (q - m)) = (q, Nat.testBit R (q - m))
      rw [show m + 1 * (q - m) = q from by omega]
    · rw [ite_eq_right (by omega)]
      refine List.mem_append_right _
        (List.mem_map.mpr ⟨q - (m + bits), List.mem_range.mpr (by omega), ?_⟩)
      show (m + bits + 1 * (q - (m + bits)), false) = (q, false)
      rw [show m + bits + 1 * (q - (m + bits)) = q from by omega]

end FormalRV.QParamSpec.CorpusShorRow

namespace FormalRV.Audit.Vanilla.Compilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.Passes.P2bContract
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes (vanillaShor_outcomes_direct evalF_var_fuel_blind)
open FormalRV.QParamSpec.CorpusShorRow.Modexp (shor_R_is_revN)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1 (bandAssign)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Examples.Shor.Compilation (sourceGadgets sourceProgram elaborated gadgets_ok
  shift_free)
open FormalRV.Audit.Vanilla.Compilation.ControlElimination (Wadd vanilla_ctrlElim_sound)
open FormalRV.Audit.Vanilla.Compilation.Admission (elaborated_admitted four_le_exponent)
open Matrix

/-- Every gadget of the control-eliminated library has a lowered form and no raw shift. -/
theorem elaborated_lib_ok :
    elaborated.1.all (fun d ↦ (dict d.body).isSome && rawShiftFree d.body) = true := by
  qppm_kernel_rfl

theorem elaborated_main_dict : (dict elaborated.2).isSome = true := by
  qppm_kernel_rfl

/-- **The source row, as a contract of the control-eliminated program.** -/
theorem elaborated_semantic (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (G : ShorGrounding shDefs Fs c m bits N aa ainv rec dim) (hrb : c.recBase = rec + m)
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (j : Nat) (hj : j < N)
    (hreq : SProp'.holds shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shShorReq.requires)
    (hg : SProp'.holds shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shAnt)
    (Cs : BaseCom dim)
    (hCs : GAt elaborated.1 [] dim (shorEnv m bits N aa ainv rec) 0 elaborated.2 Cs) :
    SemanticAt shShorReq shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim Cs := by
  have hN0 : 0 < N := by omega
  have hbasic := shAnt_decode shDefs Fs c m bits N aa ainv rec dim j G hN0 hg
  have hcons : SProp'.holds shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shCons := by
    rw [shor_requires_split] at hreq
    exact hreq hg
  obtain ⟨hm0, hbits, h2N, hinv, hrec, hdim, hane⟩ :=
    shCons_decode shDefs Fs c m bits N aa ainv rec dim G hN0 _ hcons
  have h4 : 4 ≤ m := four_le_exponent hbasic.1.1 hbasic.1.2 hane hbasic.2.2.1.1
  have hN1 : 1 < N := by have := hbasic.1.1; have := hbasic.1.2; omega
  -- back to the source as written
  obtain ⟨C, hC, hrel⟩ := vanilla_ctrlElim_sound [] dim m bits rec
    (shorEnv m bits N aa ainv rec) rfl rfl rfl h4 hrec hdim hCs
  obtain ⟨f, hf⟩ := hC
  have hlow : (elabAt shGadgets [] (f + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
      [] dim (shorEnv m bits N aa ainv rec) 0 = some C :=
    hf (f + 20 + 12) (by omega) (shorEnv m bits N aa ainv rec)
  -- the row, on the prepared state
  have hR : ∀ z : ℂ, toN (SExpr.evalF shDefs Fs (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = revN bits 1 := by
    intro z
    have h0 := shor_R_is_revN (Fs - (bits + 2)) (c.withVar "r" z) bits
      (by rw [evalF_var_fuel_blind shDefs _ Fs]; exact G.gbits _)
    rw [show Fs - (bits + 2) + (bits + 2) = Fs by omega] at h0
    exact h0
  have hmb : ∀ z : ℂ, SExpr.evalF shDefs Fs (c.withVar "r" z)
      ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ) :=
    fun z ↦ evalF_add_nat shDefs Fs _ _ _ m bits (G.gm z) (G.gbits z)
  have htri : specTriple shShorReq shDefs Fs c dim C :=
    WireA.shor_correct shDefs Fs c dim m bits N aa ainv rec (revN bits 1) f C hbits hrec hdim hN1
      h2N hinv rfl (fun z ↦ G.gm z) hmb (fun z ↦ G.gdim z)
      (fun z ↦ evalF_add_nat shDefs Fs _ _ _ (m + 4 * bits) 3
        (evalF_add_nat shDefs Fs _ _ _ m (4 * bits) (G.gm z)
          (evalF_mul_nat shDefs Fs _ _ _ 4 bits (evalF_lit_any _ _ _ _) (G.gbits z)))
        (evalF_lit_any _ _ _ _))
      (fun z ↦ evalF_add_nat shDefs Fs _ _ _ rec m (G.grec z) (G.gm z)) hR hlow
  have hjN : j < toN (SExpr.evalF shDefs Fs c (SExpr.var "N")) := by
    rw [valN_toN G.gNbare]; exact hj
  have hpre : Ket.toVec shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (.w shAssW)
      = f_to_vec dim (bandAssign m bits (revN bits 1)) :=
    shAssW_basis shDefs Fs _ dim m bits (revN bits 1) (G.gm _) (hmb _) (G.gdim _) (hR _)
  have hens := (sh_obligation shDefs Fs c dim C ▸ htri) j hjN
  rw [hpre] at hens
  have hout : specOutcomes shShorReq shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim
      (c_eval C (Ket.toVec shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (.w shAssW)
        * (Ket.toVec shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (.w shAssW))ᴴ)) :=
    vanillaShor_outcomes_direct Fs dim m bits N aa ainv rec c G hrb hFb hFm hbits hrec hdim hN1
      h2N hinv f C hlow j hjN hg
  rw [hpre] at hout
  -- the contract
  refine ⟨⟨_, sh_assumes, rfl⟩, ⟨_, sh_ensures, rfl⟩, fun ρ hρ ↦ ?_⟩
  obtain ⟨hv, hA, -⟩ := hρ
  have hsat : satisfiesWriter shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim shAssW ρ := hA
  have hρ0 := shAssW_pins shDefs Fs _ dim m bits (revN bits 1) (G.gm _) (hmb _) (G.gdim _) (hR _)
    ρ hv hsat
  subst hρ0
  have hcl : Clean (Wadd m bits) (f_to_vec dim (bandAssign m bits (revN bits 1)) *
      (f_to_vec dim (bandAssign m bits (revN bits 1)))ᴴ) := by
    refine clean_basis _ _ (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · simp only [Wadd, List.mem_cons, List.not_mem_nil, or_false] at hw
      omega
    · simp only [Wadd, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [bandAssign]
      rw [ite_eq_right (by omega)]
  have heq := hrel _ hcl
  have htr : TracePres Cs :=
    source_tracePres (rec + m + m) hdim (gadgetsOK_of_b gadgets_ok)
      (fun g d hd ↦ by
        have h := List.all_eq_true.mp elaborated_lib_ok d (List.mem_of_find?_eq_some hd)
        simp only [Bool.and_eq_true] at h
        exact ⟨Option.isSome_iff_exists.mp h.1, h.2⟩)
      9 (shorEnv m bits N aa ainv rec) elaborated.2 shift_free.1
      (elaborated_admitted (rec + m + m) [] (shorEnv m bits N aa ainv rec) m bits rec rfl rfl rfl
        (by omega) le_rfl)
      (Option.isSome_iff_exists.mp elaborated_main_dict) hCs
  refine ⟨⟨c_eval_psd_preserving Cs _ hv.1, (htr _).trans hv.2⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [heq]
    exact hens
  · rw [sh_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · rw [heq]
    exact hout

end FormalRV.Audit.Vanilla.Compilation

#verify_clean FormalRV.QParamSpec.CorpusShorRow.shAssW_pins
#verify_clean FormalRV.Audit.Vanilla.Compilation.elaborated_semantic
