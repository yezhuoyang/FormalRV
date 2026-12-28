import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwBound
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareRecoverEvent
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ReadoutRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRwCall
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.PrepareRunwaysRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Names

/-!
# `ge2021Ideal` with oblivious carry runways from its eight statements' rows

This module proves `rw_top_semantic`, the authored row of `ge2021Ideal` with runways. For every
context meeting the top `requires`, the program lowers to the eight commands its calls export; each
command meets its callee's row and nothing else about it is used, besides the two measuring leaves'
well-formedness, and every callee `requires` is derived from the top `requires`. The retained state
is the parsed inverse QFT applied to the actual runway family, which reads an outcome recoverable by
Ekerå's lattice step with probability at least `1 − ehTail − 2^{−ehB}`; `rw_event_eqRec` shows the
recoverable event reads the same records under the program's and the audit's tables.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## `ge2021Ideal` with oblivious carry runways, from its eight statements' rows

The program lowers to the eight commands its calls export; each command meets its
callee's row and nothing else about it is used (besides the two measuring leaves'
well-formedness, which their calls export). Every callee `requires` is derived from the top
`requires`. The retained state is the parsed inverse QFT applied to the actual runway family,
which reads an outcome recoverable by Ekerå's lattice step with probability at least
`1 − ehTail − 2^{−ehB}` (`rw_pure_selected_ge_recoverable`). -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open scoped ComplexOrder BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisPureEventDistance
open FormalRV.QParam.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.SharedGadgets
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.ResourceProof (measLaChainN)
open FormalRV.Audit.SharedGadgets.IQFT (iqftState)
open FormalRV.Audit.SharedGadgets.IQFTBit (IQFTParS)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- The recoverable event reads the same records under the program's and the audit's tables. -/
theorem rw_event_eqRec (F dim : Nat) (c : Ctx) (ρ : DensityMat dim) :
    eventProb newDefs F c dim ρ HoareReadoutEvent.eventRec =
      eventProb ResourceProof.geDefs F c dim ρ HoareReadoutEvent.eventRec := by
  rw [newDefs_eq_geDefs]

/-- **`ge2021Ideal` with runways: the authored row, from its eight statements' rows.** For
every context meeting the top `requires`, the parsed program lowers to a command that meets
the parsed `assumes`/`ensures`/`outcomes` and keeps states valid. -/
theorem rw_top_semantic (F fuel : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, newTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF newDefs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds newDefs (F + 6) c newTop.requires) :
    ∃ B : BaseCom (v "dim"),
      (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 50) env newProg).toBaseCom
        aenv (v "dim") venv 0 = some B ∧
      SemanticAt newTop newDefs (F + 6) c (v "dim") B := by
  have R := rw_req_of_requires F c v T tb hv hT hB hreq
  -- the top `requires`, in the rows' terms
  have hb := R.bits
  have hcm := R.cm
  have hcg := R.cmG
  have hG : 0 < v "gSep" := by omega
  have hL := R.piece
  have hN : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hn : 0 < v "numMults" * v "wExp" := Nat.mul_pos R.nM R.wE
  set P := (v "bits" + v "gSep" - 1) / v "gSep" with hPd
  have hP1 : 1 ≤ P := Nat.div_pos (by omega) hG
  have hPG : v "bits" ≤ P * v "gSep" := rwP_mul_ge hG
  have hPc : v "cm" ≤ P * v "cm" := Nat.le_mul_of_pos_left _ hP1
  have hfitPL : v "bits" + v "cm" ≤ P * v "pieceLen" := by
    rw [hL, Nat.mul_add]; omega
  have hPLle : P * v "pieceLen" ≤ P * (v "pieceLen" + 1) :=
    Nat.mul_le_mul_left P (by omega)
  have hMR : measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul") =
      topMR v := by
    simp only [topMR, measLaChainN, ResourceProof.measLookupAddN, ResourceProof.measUnlookN, laM,
      pprM]
    ring
  have hrec : c.recBase = v "ctrl" + 1 := by
    obtain ⟨width, hw, hr⟩ := hrecord
    rw [rwTop_qWidth, HoareSourceSemantic.declared_quantum_width] at hw
    cases Option.some.inj hw
    simpa only [evalF_add_any, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_add, toN_natCast]
      using hr
  have hrecS : v "recSlots" = topMR v + v "nA" + v "ehL" + P * (v "pieceLen" + 1) := by
    have h := R.recS
    rw [hMR] at h
    exact h
  have hfitR := R.fitR
  have hpw : v "pBase" + P * (v "pieceLen" + 1) ≤ v "wBase" := R.pw
  have hwo : v "wBase" + P * (v "pieceLen" + 1) ≤ v "outBase" := R.wo
  have hoz : v "outBase" + P * (v "pieceLen" + 1) ≤ v "addrZone" := R.oz
  have hzx : v "addrZone" + topNZ v ≤ v "expWire" := R.zx
  have hxc := R.xc
  have hoa := R.oa
  have hac := R.ac
  have hcd := R.cd
  have hexp : v "nA" + v "ehL" ≤ v "numMults" * v "wExp" := by
    rw [R.nMc]; exact rwP_mul_ge R.wE
  have hnE0 : 0 < v "nA" + v "ehL" := by have := R.nA; omega
  have hnA : v "nA" = v "ehL" + v "ehM" := R.nAeq
  have hodd := R.odd
  -- the callees' contexts and geometries
  let c1 := bindCtx c (prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "gSep")
    (v "pBase") (v "outBase") (v "addBase"))
  have hc1 : Binds c1 (prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "gSep")
      (v "pBase") (v "outBase") (v "addBase")) := by simp [c1, Binds, bindCtx, Ctx.lookupVar]
  let c2 := bindCtx c (prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "gSep")
    (v "wBase") (v "outBase") (v "addBase"))
  have hc2 : Binds c2 (prBinds (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "gSep")
      (v "wBase") (v "outBase") (v "addBase")) := by simp [c2, Binds, bindCtx, Ctx.lookupVar]
  let c3 := bindCtx c (hadBinds (v "dim") (v "expWire") (v "nA" + v "ehL"))
  have hc3 : Binds c3 (hadBinds (v "dim") (v "expWire") (v "nA" + v "ehL")) := by
    simp [c3, Binds, bindCtx, Ctx.lookupVar]
  let c5 := bindCtx c (meBinds (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep")
    (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire")
    (v "numMults") (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (v "ctrl" + 1) (v "nA"))
  have hc5 : Binds c5 (meBinds (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep")
      (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire")
      (v "numMults") (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (v "ctrl" + 1)
      (v "nA")) := by simp [c5, Binds, bindCtx, Ctx.lookupVar]
  let c6 := bindCtx c [("dim", v "dim"), ("expWire", v "expWire"), ("nE", v "nA" + v "ehL"),
    ("nA", v "nA")]
  have hc6 : IQFTParS c6 (v "expWire") (v "nA" + v "ehL") (v "nA") := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [c6, bindCtx, Ctx.lookupVar]
  have hd6 : c6.lookupVar "dim" = (v "dim" : ℂ) := by simp [c6, bindCtx, Ctx.lookupVar]
  let c7 := bindCtx c (erBinds (v "dim") 1 (v "expWire") (v "nA" + v "ehL")
    (v "ctrl" + 1 + topMR v))
  have hc7 : Binds c7 (erBinds (v "dim") 1 (v "expWire") (v "nA" + v "ehL")
      (v "ctrl" + 1 + topMR v)) := by
    simp [c7, Binds, bindCtx, Ctx.lookupVar]
  let c8 := bindCtx c (roBinds (v "dim") (v "bits") (v "gSep") (v "pieceLen") (v "pBase")
    (v "wBase") (v "numMults") (v "ctrl" + 1 + topMR v + (v "nA" + v "ehL")))
  have hc8 : Binds c8 (roBinds (v "dim") (v "bits") (v "gSep") (v "pieceLen") (v "pBase")
      (v "wBase") (v "numMults") (v "ctrl" + 1 + topMR v + (v "nA" + v "ehL"))) := by
    simp [c8, Binds, bindCtx, Ctx.lookupVar]
  have G1 : PrGeom (v "dim") (v "bits") (v "cm") (v "gSep") (v "N") (v "Ninv") 1 (v "pBase")
      (v "outBase") (v "addBase") :=
    ⟨hcm, hcg, hb, hN, hodd, R.Nbits, R.inv, R.Ninv, by rw [← hPd, ← hL]; omega, hoa,
      by omega⟩
  have G2 : PrGeom (v "dim") (v "bits") (v "cm") (v "gSep") (v "N") (v "Ninv") 0 (v "wBase")
      (v "outBase") (v "addBase") :=
    ⟨hcm, hcg, hb, by omega, hodd, R.Nbits, R.inv, R.Ninv, by rw [← hPd, ← hL]; omega, hoa,
      by omega⟩
  have hcbd : v "ctrl" + 1 + topMR v ≤ v "dim" := by omega
  have G5 : REGeom (v "dim") (v "W") (v "bits") (v "gSep") (v "pieceLen") (v "pBase")
      (v "wBase") (v "outBase") (v "addrZone") (v "expWire") (v "numMults") (v "numWinMul")
      (v "wExp") (v "wMul") (v "ctrl") (v "ctrl" + 1) (v "tSize") :=
    ⟨R.nM, R.nW, R.wE, R.wM, R.nWc, hpw, hwo, hoz, by unfold topNZ at hzx; omega, hxc, hcd,
      by omega, hcbd, hb, hG, by omega, by omega, R.W0, R.WP, R.ts⟩
  have G7 : ERGeom (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "ctrl" + 1 + topMR v) :=
    ⟨by omega, by omega, by omega⟩
  have G8 : ROGeomS (v "dim") (v "bits") (v "gSep") (v "pieceLen") (v "pBase") (v "wBase")
      (v "ctrl" + 1 + topMR v + (v "nA" + v "ehL")) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold roWS <;> rw [← hPd] <;> omega
  -- the table facts the mod-exp row's requires consumes
  have hTW : ∀ m, m < v "numMults" → ∀ p, p < 2 → ∀ k, k < v "numWinMul" →
      ∀ a, a < 2 ^ (v "wExp" + v "wMul") →
        T (((2 * m + p) * v "numWinMul" + k) * v "tSize" + a) < 2 ^ v "W" := by
    intro m hm p hp k hk a ha
    apply R.tbound
    have hbk := HoareArithmeticRequires.block_index_lt (v "numMults") (v "numWinMul") m p k hm hp hk
    have hmul := Nat.mul_le_mul_right (v "tSize") (Nat.succ_le_of_lt hbk)
    rw [R.ts] at hmul ⊢
    nlinarith
  have hTab : ∀ m, m < v "numMults" → ∀ p, p < 2 → ∀ k, k < v "numWinMul" →
      UNLTable (v "W") ((v "wExp" + v "wMul") / 2) (v "wExp" + v "wMul" - (v "wExp" + v "wMul") / 2)
        (((2 * m + p) * v "numWinMul" + k) * v "tSize") T tb := by
    intro m hm p hp k hk i hi lo hlo
    have h := R.phase _ (HoareArithmeticRequires.block_index_lt _ _ m p k hm hp hk) i hi lo hlo
    unfold SemanticProof.tripOff
    exact h
  -- the parsed calls
  obtain ⟨C1, hl1, hb1⟩ := pr_parsedCall (fuel + 6 * (v "wExp" + v "wMul") + 27) (v "dim")
    (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "gSep") (v "pBase") (v "outBase") (v "addBase")
    c1 hc1 aenv env venv
  obtain ⟨C2, hl2, hb2⟩ := pr_parsedCall (fuel + 6 * (v "wExp" + v "wMul") + 26) (v "dim")
    (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "gSep") (v "wBase") (v "outBase") (v "addBase")
    c2 hc2 aenv env venv
  obtain ⟨C3, hl3g, hb3⟩ := had_parsedCall F (fuel + 6 * (v "wExp" + v "wMul") + 44) (v "dim")
    (v "expWire") (v "nA" + v "ehL") c3 hc3 aenv env venv
  have hl3 := hl3g
  obtain ⟨C5, hl5, hb5⟩ := re_parsedCall F (fuel + 3) (v "dim") (v "wExp") (v "wMul") (v "W")
    (v "bits") (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
    (v "expWire") (v "numMults") (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl")
    (v "ctrl" + 1) (v "nA") T tb c5 hc5 aenv hTT hTB hT hB env venv
  obtain ⟨C6, hl6g, hb6⟩ := iqft_parsedCall F (fuel + 6 * (v "wExp" + v "wMul") + 36) (v "dim")
    (v "expWire") (v "nA" + v "ehL") (v "nA") c6 hc6 hd6 aenv env venv
  have hl6 := hl6g
  obtain ⟨C7, hl7g, hb7, ok7⟩ := er_parsedCall F (fuel + 6 * (v "wExp" + v "wMul") + 36)
    (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "ctrl" + 1 + topMR v) c7 hc7 G7 aenv env venv
  have hl7 := hl7g
  obtain ⟨C8, hl8g, hb8, ok8⟩ := ro_parsedCall F (fuel + 6 * (v "wExp" + v "wMul") + 40)
    (v "dim") (v "bits") (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "numMults")
    (v "ctrl" + 1 + topMR v + (v "nA" + v "ehL")) c8 hc8 G8 aenv env venv
  have hl8 := hl8g
  -- the statements lower to them
  have hev := hargs
  simp only [nexpr_eval] at hev
  have e0 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 7) env
      topSt0R).toBaseCom aenv (v "dim") venv 0 = some C1 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 7 =
      (fuel + 6 * (v "wExp" + v "wMul") + 48) + 1 by omega, topSt0R,
      call_args_any geGadgets "gePrepareRunways" ⟨_, rfl⟩ rfl _ aenv env topA0R topId rfl
      [v "bits", v "cm", v "N", v "Ninv", 1, v "gSep", v "pBase", v "outBase", v "addBase"]
      (by simp (disch := decide) only [topA0R, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 48 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 27 + 22 by omega]
    exact hl1
  have e1 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 6) env
      topSt1R).toBaseCom aenv (v "dim") venv 0 = some C2 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 6 =
      (fuel + 6 * (v "wExp" + v "wMul") + 47) + 1 by omega, topSt1R,
      call_args_any geGadgets "gePrepareRunways" ⟨_, rfl⟩ rfl _ aenv env topA1R topId rfl
      [v "bits", v "cm", v "N", v "Ninv", 0, v "gSep", v "wBase", v "outBase", v "addBase"]
      (by simp (disch := decide) only [topA1R, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 47 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 26 + 22 by omega]
    exact hl2
  have e2 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 5) env
      topSt2).toBaseCom aenv (v "dim") venv 0 = some C3 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 5 =
      (fuel + 6 * (v "wExp" + v "wMul") + 46) + 1 by omega, topSt2,
      call_args_any geGadgets "hadamards" ⟨_, rfl⟩ rfl _ aenv env topA2 topId rfl
      [v "expWire", v "nA" + v "ehL"]
      (by simp (disch := decide) only [topA2, topNE, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 46 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 44 + 3 by omega]
    exact hl3
  have e3 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 4) env
      topSt3).toBaseCom aenv (v "dim") venv 0 = some (gateCom (v "dim") (Gate.X (v "ctrl"))) := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 4 =
      (fuel + 6 * (v "wExp" + v "wMul") + 45) + 1 by omega, topSt3, FormalRV.QParam.elab_X,
      hargs "ctrl" (by decide)]
    simp [Circ.toBaseCom, nexpr_eval, gateCom]
  have e4 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 3) env
      topSt4).toBaseCom aenv (v "dim") venv 0 = some C5 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 3 =
      (fuel + 6 * (v "wExp" + v "wMul") + 44) + 1 by omega, topSt4,
      call_args_any geGadgets "gModExpIdealLoaded" ⟨_, rfl⟩ rfl _ aenv env topA4 topId rfl
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase",
        v "outBase", v "addrZone", v "expWire", v "numMults", v "numWin", v "numWinMul",
        v "tSize", v "ctrl", v "ctrl" + 1, v "nA"]
      (by simp (disch := decide) only [topA4, List.map, hev, nexpr_eval, topCB])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 44 + 1 =
      fuel + 3 + 6 * (v "wExp" + v "wMul") + 42 by omega]
    exact hl5
  have e5 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 2) env
      topSt5).toBaseCom aenv (v "dim") venv 0 = some C6 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 2 =
      (fuel + 6 * (v "wExp" + v "wMul") + 43) + 1 by omega, topSt5,
      call_args_any geGadgets "gIdealIQFT" ⟨_, rfl⟩ rfl _ aenv env topA5 topId rfl
      [v "expWire", v "nA" + v "ehL", v "nA"]
      (by simp (disch := decide) only [topA5, topNE, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 43 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 36 + 8 by omega]
    exact hl6
  have e6 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 1) env
      topSt6).toBaseCom aenv (v "dim") venv 0 = some C7 := by
    rw [topSt6, call_args_any geGadgets "gExpAllMeasure" ⟨_, rfl⟩ rfl _ aenv env topA6 topId rfl
      [1, v "expWire", v "nA" + v "ehL", v "ctrl" + 1 + topMR v]
      (by
        simp (disch := decide) only [topA6, topNE, List.map, hev, nexpr_eval, topCB]
        rw [topRecE_value env aenv v hargs])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 36 + 7 by omega]
    exact hl7
  have e7 : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 42 + 1) env
      topSt7).toBaseCom aenv (v "dim") venv 0 = some C8 := by
    rw [topSt7, call_args_any geGadgets "readout" ⟨_, rfl⟩ rfl _ aenv env topA7 topId rfl
      [v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase", v "numMults",
        v "ctrl" + 1 + topMR v + (v "nA" + v "ehL")]
      (by
        simp (disch := decide) only [topA7, List.map, hev, nexpr_eval, topCB]
        rw [topRecE_value env aenv v hargs]
        simp only [List.cons.injEq, and_true, true_and, topMR]
        omega)]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 40 + 3 by omega]
    exact hl8
  let B := Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq (gateCom (v "dim") (Gate.X (v "ctrl")))
    (Com.useq C5 (Com.useq C6 (Com.useq C7 C8))))))
  have hlow : (elabAt geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 50) env
      newProg).toBaseCom aenv (v "dim") venv 0 = some B := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 50 = (fuel + 6 * (v "wExp" + v "wMul") + 42) + 8
      by omega, rwProg_elab]
    exact toBaseCom_seq _ _ _ _ _ _ _ e0 (toBaseCom_seq _ _ _ _ _ _ _ e1
      (toBaseCom_seq _ _ _ _ _ _ _ e2 (toBaseCom_seq _ _ _ _ _ _ _ e3
        (toBaseCom_seq _ _ _ _ _ _ _ e4 (toBaseCom_seq _ _ _ _ _ _ _ e5
          (toBaseCom_seq _ _ _ _ _ _ _ e6 e7))))))
  -- the rows' actions
  have p1 := pr_rowAction (fuel + 6 * (v "wExp" + v "wMul") + 27) _ _ _ _ _ _ _ _ _ _ c1 hc1 G1
    C1 hb1
  have p2 := pr_rowAction (fuel + 6 * (v "wExp" + v "wMul") + 26) _ _ _ _ _ _ _ _ _ _ c2 hc2 G2
    C2 hb2
  have p3 := had_rowAction F _ _ _ c3 hc3 hnE0 (by omega) C3 hb3
  have p4 := gate_pairAction (v "dim") (Gate.X (v "ctrl")) (by
    show v "ctrl" < v "dim"; omega) (fun z ↦ z ^^^ 2 ^ v "ctrl")
    (fun z q _ ↦ x_gate_bits (v "ctrl") z q)
  have m5 := re_rowAction F (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep")
    (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire")
    (v "numMults") (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (v "ctrl" + 1) (v "nA")
    T c5 hc5 hT G5
    (fun g' ↦ re_req (F + 3 * ((v "bits" + v "gSep" - 1) / v "gSep" - 1) + 2 * v "numMults" + 8)
      (ampCtx c5 g') (hc5.amp g') hT hB G5 hTW hTab) C5 hb5
  have hlt6 : v "nA" < v "nA" + v "ehL" := by have := R.ehL; omega
  have hhi6 : v "nA" + v "ehL" - v "nA" ≤ v "nA" := by omega
  have i6 := iqft_rowAction F (v "dim") (v "expWire") (v "nA" + v "ehL") (v "nA") c6 hc6
    hd6 R.nA hlt6 hhi6 (by omega) C6 hb6
  have a7 : ∀ z, z < 2 ^ v "dim" →
      c_eval C7 (word (v "dim") (erPN (v "ctrl" + 1 + topMR v) (v "nA" + v "ehL") z) *
        (word (v "dim") (erPN (v "ctrl" + 1 + topMR v) (v "nA" + v "ehL") z))ᴴ) =
      word (v "dim") (erQN (v "expWire") (v "ctrl" + 1 + topMR v) (v "nA" + v "ehL") z) *
        (word (v "dim") (erQN (v "expWire") (v "ctrl" + 1 + topMR v) (v "nA" + v "ehL") z))ᴴ :=
      fun z hz ↦ by
    have h := er_rowAction F (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "ctrl" + 1 + topMR v)
      c7 hc7 G7 C7 ok7 hb7 z hz
    rw [Nat.mul_one] at h
    exact h
  have a8 := fun z hz ↦ ro_rowAction F (v "dim") (v "bits") (v "gSep") (v "pieceLen")
    (v "pBase") (v "wBase") (v "numMults") (v "ctrl" + 1 + topMR v + (v "nA" + v "ehL")) c8
    hc8 G8 C8 ok8 hb8 z hz
  -- the eight statements compose
  have GT : RwTopGeom (v "dim") (v "bits") (v "cm") P (v "pieceLen") (v "pBase") (v "wBase")
      (v "outBase") (v "addBase") (v "addrZone") (topNZ v) (v "expWire") (v "ctrl")
      (v "numMults" * v "wExp") (v "nA" + v "ehL") (topMR v) :=
    ⟨hn, hpw, hwo, hoz, hzx, hxc, hoa, hac, by omega⟩
  obtain ⟨hev8, hcl8, htr8, hpsd8⟩ := rw_top_chain (dim := v "dim") (bits := v "bits")
    (cm := v "cm") (N := v "N") (G := v "gSep") (L := v "pieceLen") (P := P) (pb := v "pBase")
    (wb := v "wBase") (ob := v "outBase") (add := v "addBase") (az := v "addrZone")
    (nZ := topNZ v) (xw := v "expWire") (ctrl := v "ctrl") (wE := v "wExp")
    (wM := v "wMul") (nM := v "numMults") (nW := v "numWinMul") (tSize := v "tSize")
    (nA := v "nA") (nE := v "nA" + v "ehL") (MR := topMR v)
    (ab := roA (v "pBase") (v "wBase") (v "numMults"))
    (RW := roWS (v "bits") (v "gSep") (v "pieceLen")) T GT rfl hL hfitPL rfl hexp (by omega)
    C1 C2 C3 (gateCom (v "dim") (Gate.X (v "ctrl"))) C5 C6 C7 C8 p1 p2 p3 _ p4
    (x_gate_set (v "ctrl")) m5 i6 ok7 a7 ok8 a8
  -- the rows' state is the parsed inverse QFT on the actual runway family
  set act := rwV5 (v "dim") T P (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp") (v "wMul")
    (v "numWinMul") (v "tSize") (v "pBase") (v "wBase") (v "expWire") (v "numMults") (v "ctrl")
    (v "nA" + v "ehL") with hactd
  set U := SemanticProof.giqftMat (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "nA") with hUd
  have hC6 : C6 = SemanticProof.giqftCom (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "nA") :=
    Option.some.inj (hl6g.symm.trans (SemanticProof.giqft_lower (v "dim") (v "expWire")
      (v "nA" + v "ehL") (v "nA") (fuel + 6 * (v "wExp" + v "wMul") + 36) venv env _ _ _
      MapExpr.idM rfl rfl rfl rfl))
  have i6g : PairAction (SemanticProof.giqftCom (v "dim") 1 (v "expWire") (v "nA" + v "ehL")
      (v "nA")) id (BandSup (v "dim") (v "expWire") (v "nA" + v "ehL")
        (iqftK 1 (v "nA") (v "nA" + v "ehL"))) := by
    have h := iqftState_bandSup (v "dim") (v "expWire") 1 (v "nA") (v "nA" + v "ehL") (by omega)
    rw [Nat.mul_one] at h
    rw [← hC6, ← h]; exact i6
  have href : rwV6 (v "dim") T P (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp") (v "wMul")
        (v "numWinMul") (v "tSize") (v "pBase") (v "wBase") (v "expWire") (v "numMults") (v "ctrl")
        (v "nA") (v "nA" + v "ehL") *
      (rwV6 (v "dim") T P (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp") (v "wMul")
        (v "numWinMul") (v "tSize") (v "pBase") (v "wBase") (v "expWire") (v "numMults") (v "ctrl")
        (v "nA") (v "nA" + v "ehL"))ᴴ = (U * act) * (U * act)ᴴ := by
    have h := i6g.on_sum (ixSet (P * v "cm") (v "nA" + v "ehL"))
      (fun _ ↦ topB4 (P * v "cm") (v "nA" + v "ehL"))
      (fun x ↦ rtwN (v "pBase") (v "wBase") (v "expWire") (v "nA" + v "ehL") (v "ctrl")
        (P * v "pieceLen") (physT T P (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp")
          (v "wMul") (v "numWinMul") (v "tSize") (v "numMults") x))
      (fun x _ ↦ ⟨rtw_lt (by omega) (by omega) (by omega) (by omega) _, rfl⟩)
    beta_reduce at h
    rw [SemanticProof.c_eval_giqftCom] at h
    rw [Matrix.conjTranspose_mul]
    simp only [← Matrix.mul_assoc] at h ⊢
    exact h.symm
  -- the vector-level bound, from the decoded requires
  obtain ⟨hnorm, hbound0⟩ := rw_top_bound v T tb R
  -- the outcome
  have hfitE : c.recBase + measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults")
      (v "numWinMul") + v "nA" + v "ehL" ≤ v "dim" := by
    rw [hrec, hMR]; omega
  have hbound : 1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" ≤
      (eventProb newDefs (F + 6) c (v "dim")
      (c_eval B (FormalRV.QParam.Ex1.zeroKet (v "dim") *
        (FormalRV.QParam.Ex1.zeroKet (v "dim"))ᴴ)) HoareReadoutEvent.eventRec).re := by
    rw [rw_event_eqRec, HoareReadoutEvent.eventProb_eq_exponent_band_of_geometryRec F c (v "dim")
      (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul") (v "nA") (v "ehM") (v "ehL")
      (v "ehD") (v "ehA") (v "ehR0") (hv "wExp") (hv "wMul") (hv "W") (hv "numMults")
      (hv "numWinMul") (hv "nA") (hv "ehM") (hv "ehL") (hv "ehD") (hv "ehA") (hv "ehR0") hfitE]
    simp only [Complex.re_sum, apply_ite, Complex.zero_re]
    refine le_of_le_of_eq hbound0 (Finset.sum_congr rfl (fun w hw ↦ ?_))
    rw [Finset.mem_range] at hw
    split_ifs
    · congr 1
      rw [zeroKet_word, hrec, hMR, ← strideWires_one_eq, ← strideWires_one_eq]
      exact ((hev8 w hw).trans (by rw [href])).symm
    · rfl
  -- the packaged row
  refine ⟨B, hlow, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_⟩
  intro ρ hρ
  have hρ0 := HoareInitialState.parsed_assumes_eq_zero newDefs (F + 6) c (v "dim") (hv "dim") ρ
    hρ.1 (by rw [← rwTop_assumes]; exact hρ.2)
  subst hρ0
  have hU : U.conjTranspose * U = 1 :=
    HoareIQFTIsometry.giqftMat_isometry (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "nA")
      Nat.one_pos R.nA (Nat.mod_one _) (by omega) (by omega) (by omega)
  have htrace : Matrix.trace (c_eval B (FormalRV.QParam.Ex1.zeroKet (v "dim") *
      (FormalRV.QParam.Ex1.zeroKet (v "dim"))ᴴ)) = 1 := by
    rw [zeroKet_word]
    refine htr8.trans ?_
    rw [href]
    exact (FormalRV.QParamSpec.BasisRecordStateValidity.pure_validState _ _
      (by rw [sum_normSq_isometry U hU]; exact hnorm)).2
  refine ⟨⟨by rw [zeroKet_word]; exact hpsd8, htrace⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [← List.append_assoc, zeroBandCells_split, Nat.add_sub_cancel' hexp] at hcl8
    exact (rw_ensures_iff_cells F c v hv hG _).mpr (by rw [zeroKet_word]; exact hcl8)
  · rw [rwTop_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · unfold specOutcomes
    rw [rwTop_outcomes, HoareReadoutEvent.outcomes_shapeRec]
    change (SExpr.evalF newDefs (F + 6) c HoareReadoutEvent.recBound).re ≤ _
    rw [newDefs_eq_geDefs, HoareReadoutEvent.recBound_value (F + 5) c (v "ehM") (v "ehL")
      (v "ehA") (v "ehR0") (v "ehB") (by have := R.nA5; omega) (hv _) (hv _) (hv _) (hv _) (hv _)]
    exact hbound

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_top_semantic
