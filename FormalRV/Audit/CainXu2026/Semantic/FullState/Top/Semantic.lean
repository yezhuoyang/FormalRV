import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Program
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.HoldCtrl

/-!
# Cain–Xu `cainxu2026` from its statements' rows

This module proves `cx_top_semantic`, the authored row of the Cain–Xu program `cainxu2026` from its
statements' rows: for every context meeting the top `requires`, the parsed program lowers to a
command that meets the program's `SemanticAt`, whose outcome clause is the production success bound.
It defines the zone band the composition clears (`cxNZ`) and the modexp records' count (`cxMR`).
-/

set_option autoImplicit false

/-! ## `cainxu2026` from its statements' rows

The whole parsed program lowers to the seven commands its calls and gate export, followed by its own
readout sweep. Each call's command meets its callee's row, and the composition uses nothing else
about it (besides the measuring leaf's well-formedness, which its call exports). Every callee
`requires` is encoded from facts the production decoders read off the top `requires`. The eight
statements compose through GE2021's `top_chain`, with the zone band taken from `ancZone` to the
end of the address zones; the retained state is production's Fourier reference, whose success the
production bound `fourier_success_of_top` controls. -/

namespace FormalRV.Audit.CainXu2026.CxTop

open FormalRV.Audit.CainXu2026
open scoped ComplexOrder BigOperators
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisReadout (roChain)
open FormalRV.QParam.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)
open FormalRV.Audit.CainXu2026.CxFullLeaves (cxNewDefs)
open FormalRV.Audit.SharedGadgets.IQFT (iqftState IQFTPar)
open FormalRV.Audit.CainXu2026.IQFT (iqxBinds)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Shor.EkeraHastad.Recover (ehTail)
open FormalRV.Audit.SharedGadgets.FullState (TopGeom topZc topOut5 topOut5_lt topV6 top_pre_fix
  topU4 topU4_bit x_gate_bits x_gate_set lwS laM pprM hadBinds prepZeroN CosetGeom MEGeom EMGeom
  emBinds emPN emQN ROGeom roA roA_le roW roPN roQN ro_action ro_comOK zeroKet_word
  iqftState_bandSup)
open FormalRV.Audit.Shared.FullState (topB4 hadS iqftK)
open FormalRV.Audit.GidneyEkera2021.FullState (had_rowAction)
open Matrix

/-- the zone band the composition clears: from `ancZone` to the end of the address zones -/
abbrev cxNZ (v : String → Nat) : Nat :=
  v "addrZone" + v "numWinMul" * lwS (v "wExp") (v "wMul") - v "ancZone"

/-- the mod-exp records' count -/
abbrev cxMR (v : String → Nat) : Nat :=
  v "numMults" * (2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W"))

/-- **`cainxu2026`'s authored row, from its statements' rows.** For every context meeting
the top `requires`, the parsed program lowers to a command that meets the parsed
`assumes`/`ensures`/`outcomes` and keeps states valid. -/
theorem cx_top_semantic
    (F fuel : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, sTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF cxNewDefs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds cxNewDefs (F + 6) c sTop.requires) :
    ∃ B : BaseCom (v "dim"),
      (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 48) env cxNewProg).toBaseCom
        aenv (v "dim") venv 0 = some B ∧
      SemanticAt sTop cxNewDefs (F + 6) c (v "dim") B := by
  -- the top `requires`, decoded by the production decoders
  have htop : SProp'.holds cxDefs (F + 6) c cxTopReq.requires := (top_req_iff (F + 6) c).mp hreq
  have htop5 : SProp'.holds cxDefs ((F + 1) + 5) c cxTopReq.requires := htop
  have htop3 : SProp'.holds cxDefs ((F + 3) + 3) c cxTopReq.requires := htop
  have hg := FormalRV.Audit.CainXu2026.HoareModExpInputLayout.topGeometry_of_top (F + 1) c v hv
    htop5
  obtain ⟨hp, hcm0, hodd, -⟩ :=
    FormalRV.Audit.CainXu2026.HoarePreparationRequires.conditions_of_top (F + 3) c v hv htop3
  have hq := FormalRV.Audit.CainXu2026.HoareIQFTRequires.conditions_of_top (F + 5) c v hv htop
  have hqL := hq.ehL_pos
  have hqle := hq.ehL_le
  have hqc := hq.cover
  have hqb := hq.band_fits
  obtain ⟨hnM, hnW, hgS, hL2, hgL, hanc, hzoneE⟩ :=
    FormalRV.Audit.CainXu2026.HoareIQFTAdmission.extra_conditions_of_top (F + 3) c v hv htop3
  have hs := FormalRV.Audit.CainXu2026.HoareSuccessConditions.scalars_of_top (F + 6) c v hv htop
  obtain ⟨hcover, hnwr⟩ :=
    FormalRV.Audit.CainXu2026.HoareArithmeticAdmission.windows_of_top (F + 1) c v hv htop5
  have htg := FormalRV.Audit.CainXu2026.HoareTerminalAdmission.terminal_geometry_of_top (F + 1) c
    v hv htop5
  have hrec : c.recBase = v "ctrlWire" + 1 := by
    obtain ⟨width, hw, hr⟩ := hrecord
    have hq : cxTopReq.qWidth = some ((SExpr.var "ctrlWire").add (.lit 1)) :=
      FormalRV.Audit.CainXu2026.HoareLayout.program_quantum_width
    rw [sTop_eq, hq] at hw
    cases Option.some.inj hw
    simpa only [evalF_add_any, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_add, toN_natCast]
      using hr
  -- the layout, in the rows' terms
  have hb : 0 < v "bits" := htg.bits_positive
  have hgb : v "gSep" = v "bits" := hg.gap
  have hLb : v "pieceLen" = v "bits" := hg.piece
  have hpieces : (v "bits" + v "gSep" - 1) / v "gSep" = 1 := by
    rw [hgb]; apply Nat.div_eq_of_lt_le <;> omega
  have hrw : (v "bits" + v "gSep" - 1) / v "gSep" * (2 * v "pieceLen" + 1) = 2 * v "bits" + 1 := by
    rw [hpieces, hLb, Nat.one_mul]
  have hroW : roW (v "bits") (v "gSep") (v "pieceLen") = 2 * v "bits" + 1 := hrw
  have hzs : FormalRV.Audit.CainXu2026.ResourceProof.zoneStrideN (v "wExp") (v "wMul") =
      lwS (v "wExp") (v "wMul") := rfl
  have hMR : FormalRV.Audit.CainXu2026.ResourceProof.measLaChainN (v "wExp") (v "wMul") (v "W")
      (v "numMults") (v "numWinMul") = cxMR v := by
    simp only [cxMR, FormalRV.Audit.CainXu2026.ResourceProof.measLaChainN,
      FormalRV.Audit.CainXu2026.ResourceProof.measLookupAddN,
      FormalRV.Audit.CainXu2026.ResourceProof.measUnlookupN,
      FormalRV.Audit.CainXu2026.ResourceProof.qromN,
      FormalRV.Audit.CainXu2026.ResourceProof.measPPReleaseN,
      FormalRV.Audit.CainXu2026.ResourceProof.toffPPN,
      FormalRV.Audit.CainXu2026.ResourceProof.halfLoN,
      FormalRV.Audit.CainXu2026.ResourceProof.halfHiN, laM, pprM]
    ring
  have hwidth : FormalRV.Audit.CainXu2026.HoareModExpInput.registerWidth v = 2 * v "bits" + 1 :=
    hg.width
  have hdw : v "pBase" + (2 * v "bits" + 1) ≤ v "wBase" := by
    have := hg.data_work; rw [hwidth] at this; exact this
  have hwa : v "wBase" + (2 * v "bits" + 1) ≤ v "ancZone" := by
    have := hg.work_ancilla; rw [hwidth] at this; exact this
  have haz : v "ancZone" + (2 * v "bits" + 1) ≤ v "addrZone" := by
    have := hg.ancilla_zone; rw [hwidth] at this; exact this
  have hzacc : v "addrZone" + v "numWinMul" * lwS (v "wExp") (v "wMul") ≤ v "accBase" := by
    have := hg.zone_scratch; rw [hzs] at this; exact this
  have had := hg.scratch_order
  have hax := hg.scratch_exponent
  have hxr := hg.exponent_copy
  have hrc := hg.copy_control
  have hfit : v "ctrlWire" + 1 + cxMR v + (v "nA" + v "ehL") + (2 * v "bits" + 1) ≤
      v "dim" := by
    have h1 := hg.records_fit
    have h2 := hg.record_slots
    rw [hwidth, hMR] at h2
    omega
  have hN := hp.modulus_gt_one
  have hcap := hp.coset_capacity
  -- the mod-exp row's `requires`, read off the production guard at its call context
  have hpre := FormalRV.Audit.CainXu2026.HoareModExpTables.modexp_pre_of_top (F + 1) c v T tb hv
    hT hB htop5
  let cm0 : Ctx := { FormalRV.Audit.CainXu2026.HoareModExpIQFT.modCtx c v with
    amps := ("α", fun _ ↦ 0) :: (FormalRV.Audit.CainXu2026.HoareModExpIQFT.modCtx c v).amps }
  have hcm0v : ∀ name, cm0.lookupVar name =
      (FormalRV.Audit.CainXu2026.HoareModExpIQFT.modValues v name : ℂ) :=
    FormalRV.Audit.CainXu2026.HoareModExpIQFT.modCtx_values c v hv
  have hmb : Binds cm0 (ModExp.mexBinds (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits")
      (v "gSep") (v "pieceLen") (v "lgPiece") (v "pBase") (v "wBase") (v "ancZone")
      (v "addrZone") (v "expWire") (v "numMults") (v "numWinMul") (v "tSize") (v "ctrlWire")
      (v "ctrlWire" + 1)) := by
    intro p hp'
    simp only [ModExp.mexBinds, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      simp [hcm0v, FormalRV.Audit.CainXu2026.HoareModExpIQFT.modValues]
  obtain ⟨G5, hTW, hTab, hMF⟩ := ModExp.mex_geom F cm0 hmb (fun j ↦ hT j) (fun j ↦ hB j)
    (modexp_req_of (F + 6) cm0 (hpre (fun _ ↦ 0)))
  -- the callees' contexts and geometries
  let c1 := bindCtx c (FormalRV.Audit.CainXu2026.CxCoset.cosetBinds "kOff" (v "dim") (v "bits")
    (v "cm") (v "N") (v "Ninv") 1 (v "pBase") (v "accBase") (v "addBase"))
  have hc1 : Binds c1 (FormalRV.Audit.CainXu2026.CxCoset.cosetBinds "kOff" (v "dim") (v "bits")
    (v "cm") (v "N") (v "Ninv")
      1 (v "pBase") (v "accBase") (v "addBase")) := by simp [c1, Binds, bindCtx, Ctx.lookupVar]
  let c2 := bindCtx c (FormalRV.Audit.CainXu2026.CxCoset.cosetBinds "kOff" (v "dim") (v "bits")
    (v "cm") (v "N") (v "Ninv") 0 (v "wBase") (v "accBase") (v "addBase"))
  have hc2 : Binds c2 (FormalRV.Audit.CainXu2026.CxCoset.cosetBinds "kOff" (v "dim") (v "bits")
    (v "cm") (v "N") (v "Ninv")
      0 (v "wBase") (v "accBase") (v "addBase")) := by simp [c2, Binds, bindCtx, Ctx.lookupVar]
  let c3 := bindCtx c (hadBinds (v "dim") (v "expWire") (v "nA" + v "ehL"))
  have hc3 : Binds c3 (hadBinds (v "dim") (v "expWire") (v "nA" + v "ehL")) := by
    simp [c3, Binds, bindCtx, Ctx.lookupVar]
  let c5 := bindCtx c (ModExp.mexBinds (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits")
    (v "gSep") (v "pieceLen") (v "lgPiece") (v "pBase") (v "wBase") (v "ancZone") (v "addrZone")
    (v "expWire") (v "numMults") (v "numWinMul") (v "tSize") (v "ctrlWire") (v "ctrlWire" + 1))
  have hc5 : Binds c5 (ModExp.mexBinds (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits")
      (v "gSep") (v "pieceLen") (v "lgPiece") (v "pBase") (v "wBase") (v "ancZone")
      (v "addrZone") (v "expWire") (v "numMults") (v "numWinMul") (v "tSize") (v "ctrlWire")
      (v "ctrlWire" + 1)) := by simp [c5, Binds, bindCtx, Ctx.lookupVar]
  let c6 := bindCtx c (iqxBinds (v "dim") (v "wExp") (v "expWire") (v "nA" + v "ehL") (v "nA")
    (v "bits") (v "gSep") (v "pieceLen") (v "wMul") (v "numWinMul") (v "ancZone") (v "addrZone"))
  have hc6 : Binds c6 (iqxBinds (v "dim") (v "wExp") (v "expWire") (v "nA" + v "ehL") (v "nA")
      (v "bits") (v "gSep") (v "pieceLen") (v "wMul") (v "numWinMul") (v "ancZone")
      (v "addrZone")) := by simp [c6, Binds, bindCtx, Ctx.lookupVar]
  let c7 := bindCtx c (emBinds (v "dim") 1 (v "expWire") (v "recBase") (v "nA" + v "ehL")
    (v "ctrlWire" + 1 + cxMR v))
  have hc7 : Binds c7 (emBinds (v "dim") 1 (v "expWire") (v "recBase") (v "nA" + v "ehL")
      (v "ctrlWire" + 1 + cxMR v)) := by simp [c7, Binds, bindCtx, Ctx.lookupVar]
  have G1 : CosetGeom (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "pBase")
      (v "accBase") (v "addBase") :=
    ⟨⟨hb, had, by omega⟩, hcm0, hp.padding, hN, hodd, hp.inverse, hp.inverse_fits,
      hp.modulus_fits, by omega⟩
  have G2 : CosetGeom (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "wBase")
      (v "accBase") (v "addBase") :=
    ⟨⟨hb, had, by omega⟩, hcm0, hp.padding, by omega, hodd, hp.inverse, hp.inverse_fits,
      hp.modulus_fits, by omega⟩
  have G7 : EMGeom (v "dim") 1 (v "expWire") (v "recBase") (v "nA" + v "ehL")
      (v "ctrlWire" + 1 + cxMR v) := ⟨by omega, by omega, by omega, by omega⟩
  have G8 : ROGeom (v "dim") (v "bits") (v "gSep") (v "pieceLen") (v "pBase") (v "wBase")
      (v "numMults") (v "ctrlWire" + 1 + cxMR v + (v "nA" + v "ehL")) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hroW] <;> omega
  have hab : roA (v "pBase") (v "wBase") (v "numMults") + (2 * v "bits" + 1) ≤
      v "ctrlWire" + 1 := by
    have := roA_le (nM := v "numMults") (show v "pBase" ≤ v "wBase" by omega)
    omega
  -- the parsed calls
  obtain ⟨C1, hl1, hb1⟩ :=
    FormalRV.Audit.CainXu2026.CxCoset.coset_parsedCall (fuel + 6 * (v "wExp" + v "wMul") + 27)
    (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "pBase") (v "accBase") (v "addBase")
    c1 hc1 aenv env venv
  obtain ⟨C2, hl2, hb2⟩ :=
    FormalRV.Audit.CainXu2026.CxCoset.coset_parsedCall (fuel + 6 * (v "wExp" + v "wMul") + 26)
    (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "wBase") (v "accBase") (v "addBase")
    c2 hc2 aenv env venv
  obtain ⟨C3, hl3, hb3⟩ := Transport.had_parsedCall F (fuel + 6 * (v "wExp" + v "wMul") + 42)
    (v "dim") (v "expWire") (v "nA" + v "ehL") c3 hc3 aenv env venv
  obtain ⟨C5, hl5, hb5⟩ := ModExp.mex_parsedCall F fuel (v "dim") (v "wExp") (v "wMul") (v "W")
    (v "bits") (v "gSep") (v "pieceLen") (v "lgPiece") (v "pBase") (v "wBase") (v "ancZone")
    (v "addrZone") (v "expWire") (v "numMults") (v "numWinMul") (v "tSize") (v "ctrlWire")
    (v "ctrlWire" + 1) T tb c5 hc5 aenv hTT hTB hT hB env venv
  obtain ⟨C6, hl6, hb6⟩ := IQFT.cxIQFT_parsedCall F (fuel + 6 * (v "wExp" + v "wMul") + 34)
    (v "dim") (v "wExp") (v "expWire") (v "nA" + v "ehL") (v "nA") (v "bits") (v "gSep")
    (v "pieceLen") (v "wMul") (v "numWinMul") (v "ancZone") (v "addrZone") c6
    (FormalRV.Audit.CainXu2026.IQFT.iqx_par hc6) (hc6.get "dim" (v "dim")) aenv env venv
  obtain ⟨C7, hl7, hb7, ok7⟩ := ExpMeasure.emx_parsedCall F (fuel + 6 * (v "wExp" + v "wMul") + 34)
    (v "dim") 1 (v "expWire") (v "recBase") (v "nA" + v "ehL") (v "ctrlWire" + 1 + cxMR v)
    c7 hc7 G7 aenv env venv
  -- the statements lower to them
  have hev := hargs
  simp only [nexpr_eval] at hev
  have hvI : ∀ (x : Nat) (name : String), name ≠ "i" →
      (GExpr.var name).eval (("i", x) :: env) aenv = (GExpr.var name).eval env aenv := by
    intro x name h
    simp [nexpr_eval, Ne.symm h]
  have hargsI : ∀ (x : Nat) (name : String), name ≠ "dim" →
      (GExpr.var name).eval (("i", x) :: env) aenv = Function.update v "i" x name := by
    intro x name h
    by_cases hi : name = "i"
    · subst hi; simp [nexpr_eval]
    · rw [Function.update_of_ne hi, hvI x name hi, hargs name h]
  have e0 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 7) env
      cxSt0).toBaseCom aenv (v "dim") venv 0 = some C1 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 7 =
      (fuel + 6 * (v "wExp" + v "wMul") + 46) + 1 by omega, cxSt0,
      call_args_any cxGadgets "cosetPrepFromZero" ⟨_, rfl⟩ rfl _ aenv env cxA0 cxId rfl
      [v "bits", v "cm", v "N", v "Ninv", 1, v "pBase", v "accBase", v "addBase"]
      (by simp (disch := decide) only [cxA0, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 46 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 27 + 20 by omega]
    exact hl1
  have e1 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 6) env
      cxSt1).toBaseCom aenv (v "dim") venv 0 = some C2 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 6 =
      (fuel + 6 * (v "wExp" + v "wMul") + 45) + 1 by omega, cxSt1,
      call_args_any cxGadgets "cosetPrepFromZero" ⟨_, rfl⟩ rfl _ aenv env cxA1 cxId rfl
      [v "bits", v "cm", v "N", v "Ninv", 0, v "wBase", v "accBase", v "addBase"]
      (by simp (disch := decide) only [cxA1, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 45 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 26 + 20 by omega]
    exact hl2
  have e2 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 5) env
      cxSt2).toBaseCom aenv (v "dim") venv 0 = some C3 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 5 =
      (fuel + 6 * (v "wExp" + v "wMul") + 44) + 1 by omega, cxSt2,
      call_args_any cxGadgets "hadamards" ⟨_, rfl⟩ rfl _ aenv env cxA2 cxId rfl
      [v "expWire", v "nA" + v "ehL"]
      (by simp (disch := decide) only [cxA2, cxNE, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 44 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 42 + 3 by omega]
    exact hl3
  have e3 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 4) env
      cxSt3).toBaseCom aenv (v "dim") venv 0 =
        some (gateCom (v "dim") (Gate.X (v "ctrlWire"))) := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 4 =
      (fuel + 6 * (v "wExp" + v "wMul") + 43) + 1 by omega, cxSt3, FormalRV.QParam.elab_X,
      hargs "ctrlWire" (by decide)]
    simp [Circ.toBaseCom, nexpr_eval, gateCom]
  have e4 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 3) env
      cxSt4).toBaseCom aenv (v "dim") venv 0 = some C5 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 3 =
      (fuel + 6 * (v "wExp" + v "wMul") + 42) + 1 by omega, cxSt4,
      call_args_any cxGadgets "cxModExp" ⟨_, rfl⟩ rfl _ aenv env cxA4 cxId rfl
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "lgPiece", v "pBase",
        v "wBase", v "ancZone", v "addrZone", v "expWire", v "numMults", v "numWinMul",
        v "tSize", v "ctrlWire", v "ctrlWire" + 1]
      (by simp (disch := decide) only [cxA4, List.map, hev, nexpr_eval, cxCB])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 42 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 43 by omega]
    exact hl5
  have e5 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 2) env
      cxSt5).toBaseCom aenv (v "dim") venv 0 = some C6 := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 2 =
      (fuel + 6 * (v "wExp" + v "wMul") + 41) + 1 by omega, cxSt5,
      call_args_any cxGadgets "cxIQFT" ⟨_, rfl⟩ rfl _ aenv env cxA5 cxId rfl
      [v "wExp", v "expWire", v "nA" + v "ehL", v "nA", v "bits", v "gSep", v "pieceLen",
        v "wMul", v "numWinMul", v "ancZone", v "addrZone"]
      (by simp (disch := decide) only [cxA5, cxNE, List.map, hev, nexpr_eval])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 41 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 34 + 8 by omega]
    exact hl6
  have e6 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 1) env
      cxSt6).toBaseCom aenv (v "dim") venv 0 = some C7 := by
    rw [cxSt6, call_args_any cxGadgets "cxExpMeasure" ⟨_, rfl⟩ rfl _ aenv env cxA6 cxId rfl
      [1, v "expWire", v "recBase", v "nA" + v "ehL", v "ctrlWire" + 1 + cxMR v]
      (by
        simp (disch := decide) only [cxA6, cxNE, List.map, hev, nexpr_eval, cxCB]
        rw [cxRecE_value env aenv v hargs])]
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 1 =
      fuel + 6 * (v "wExp" + v "wMul") + 34 + 7 by omega]
    exact hl7
  have e7 : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 40 + 1) env
      cxSt7).toBaseCom aenv (v "dim") venv 0 =
        some (roChain (v "dim") (roA (v "pBase") (v "wBase") (v "numMults"))
          (v "ctrlWire" + 1 + cxMR v + (v "nA" + v "ehL"))
          (roW (v "bits") (v "gSep") (v "pieceLen"))) := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 40 + 1 =
      (fuel + 6 * (v "wExp" + v "wMul") + 39) + 2 by omega]
    refine cxRo_lower _ _ _ _ _ env venv aenv
      (by simp (disch := decide) only [cxRoN, roW, nexpr_eval, hev]) (fun x ↦ ?_) (fun x ↦ ?_)
    · have h1 := hargsI x "pBase" (by decide)
      have h2 := hargsI x "wBase" (by decide)
      have h3 := hargsI x "numMults" (by decide)
      have h4 := hargsI x "i" (by decide)
      simp only [nexpr_eval] at h1 h2 h3 h4
      simp only [cxRoB, roA, nexpr_eval, h1, h2, h3, h4, Function.update_self]
      simp [Function.update_of_ne]
    · have hr := cxRecE_value (("i", x) :: env) aenv (Function.update v "i" x) (hargsI x)
      have h1 := hargsI x "ctrlWire" (by decide)
      have h3 := hargsI x "nA" (by decide)
      have h5 := hargsI x "ehL" (by decide)
      have h4 := hargsI x "i" (by decide)
      simp only [nexpr_eval] at h1 h3 h4 h5
      simp only [cxRoC, cxCB, nexpr_eval, h1, h3, h4, h5, hr, Function.update_self]
      simp only [Function.update_of_ne (show ("ctrlWire" : String) ≠ "i" by decide),
        Function.update_of_ne (show ("nA" : String) ≠ "i" by decide),
        Function.update_of_ne (show ("ehL" : String) ≠ "i" by decide),
        Function.update_of_ne (show ("numMults" : String) ≠ "i" by decide),
        Function.update_of_ne (show ("numWinMul" : String) ≠ "i" by decide),
        Function.update_of_ne (show ("wExp" : String) ≠ "i" by decide),
        Function.update_of_ne (show ("wMul" : String) ≠ "i" by decide),
        Function.update_of_ne (show ("W" : String) ≠ "i" by decide), cxMR]
      omega
  let C8 := roChain (v "dim") (roA (v "pBase") (v "wBase") (v "numMults"))
    (v "ctrlWire" + 1 + cxMR v + (v "nA" + v "ehL")) (roW (v "bits") (v "gSep") (v "pieceLen"))
  let B := Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq (gateCom (v "dim")
    (Gate.X (v "ctrlWire"))) (Com.useq C5 (Com.useq C6 (Com.useq C7 C8))))))
  have hlow : (elabAt cxGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 48) env
      cxNewProg).toBaseCom aenv (v "dim") venv 0 = some B := by
    rw [show fuel + 6 * (v "wExp" + v "wMul") + 48 = (fuel + 6 * (v "wExp" + v "wMul") + 40) + 8
      by omega, cxNewProg_elab]
    exact toBaseCom_seq _ _ _ _ _ _ _ e0 (toBaseCom_seq _ _ _ _ _ _ _ e1
      (toBaseCom_seq _ _ _ _ _ _ _ e2 (toBaseCom_seq _ _ _ _ _ _ _ e3
        (toBaseCom_seq _ _ _ _ _ _ _ e4 (toBaseCom_seq _ _ _ _ _ _ _ e5
          (toBaseCom_seq _ _ _ _ _ _ _ e6 e7))))))
  -- the rows' actions
  have p1 := FormalRV.Audit.CainXu2026.CxCoset.coset_rowAction
    (fuel + 6 * (v "wExp" + v "wMul") + 27) _ _ _ _ _ _ _ _ _ c1
    hc1 G1 C1 hb1
  have p2 := FormalRV.Audit.CainXu2026.CxCoset.coset_rowAction
    (fuel + 6 * (v "wExp" + v "wMul") + 26) _ _ _ _ _ _ _ _ _ c2
    hc2 G2 C2 hb2
  have p3 := had_rowAction F _ _ _ c3 hc3 (by omega) (by omega) C3
    (Transport.shared_back (b1 := GidneyEkera2021.FullState.newHad) (b2 := Transport.sHad)
      ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok Transport.sHad) (by apps_ok Transport.sHad) hb3)
  have p4 := gate_pairAction (v "dim") (Gate.X (v "ctrlWire")) (by
    show v "ctrlWire" < v "dim"; omega) (fun z ↦ z ^^^ 2 ^ v "ctrlWire")
    (fun z q _ ↦ x_gate_bits (v "ctrlWire") z q)
  have m5 := ModExp.mex_rowAction F (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep")
    (v "pieceLen") (v "lgPiece") (v "pBase") (v "wBase") (v "ancZone") (v "addrZone")
    (v "expWire") (v "numMults") (v "numWinMul") (v "tSize") (v "ctrlWire") (v "ctrlWire" + 1)
    T tb c5 hc5 hT hB G5 hTW hTab hMF C5 hb5
  have i6 := IQFT.iqx_rowAction F (v "dim") (v "wExp") (v "expWire") (v "nA" + v "ehL")
    (v "nA") (v "bits") (v "gSep") (v "pieceLen") (v "wMul") (v "numWinMul") (v "ancZone")
    (v "addrZone") c6 hc6 hq.nA_pos (by omega) (by omega) (by omega) hnW hgS hL2 hgL hanc hzoneE
    C6 hb6
  have a7 := fun z hz ↦ ExpMeasure.emx_rowAction F (v "dim") 1 (v "expWire") (v "recBase")
    (v "nA" + v "ehL") (v "ctrlWire" + 1 + cxMR v) c7 hc7 G7 C7 ok7 hb7 z hz
  simp only [Nat.mul_one] at a7
  have a8 : ∀ z, z < 2 ^ v "dim" →
      c_eval C8 (word (v "dim") (roPN (v "ctrlWire" + 1 + cxMR v + (v "nA" + v "ehL"))
        (2 * v "bits" + 1) z) * (word (v "dim") (roPN (v "ctrlWire" + 1 + cxMR v +
          (v "nA" + v "ehL")) (2 * v "bits" + 1) z))ᴴ) =
      word (v "dim") (roQN (roA (v "pBase") (v "wBase") (v "numMults"))
        (v "ctrlWire" + 1 + cxMR v + (v "nA" + v "ehL")) (2 * v "bits" + 1) z) *
        (word (v "dim") (roQN (roA (v "pBase") (v "wBase") (v "numMults"))
          (v "ctrlWire" + 1 + cxMR v + (v "nA" + v "ehL")) (2 * v "bits" + 1) z))ᴴ := by
    intro z _
    rw [← hroW]
    exact ro_action G8 z
  have ok8 : ComOK C8 := ro_comOK G8
  -- the prepared words are clear on the zone band
  have hU0 : ∀ e j j' q, v "ancZone" ≤ q →
      q < v "addrZone" + v "numWinMul" * lwS (v "wExp") (v "wMul") →
      (topU4 (v "bits") (v "N") (v "pBase") (v "wBase") (v "expWire") (v "nA" + v "ehL")
        (v "ctrlWire") e j j').testBit q = false := by
    intro e j j' q h1 h2
    rw [topU4_bit, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  -- the eight statements compose
  have GT : TopGeom (v "dim") (v "bits") (v "cm") (v "N") (v "pBase") (v "wBase") (v "accBase")
      (v "addBase") (v "ancZone") (cxNZ v) (v "expWire") (v "recBase") (v "ctrlWire")
      (v "nA" + v "ehL") (cxMR v) :=
    ⟨hb, hN, hcap, by omega, hdw, hwa, by simp only [cxNZ]; omega, had, hax, by omega, by omega,
      hfit⟩
  have GT' : TopGeom (v "dim") (v "bits") (v "cm") (v "N") (v "pBase") (v "wBase") (v "accBase")
      (v "addBase") (v "addrZone") (v "numWinMul" * lwS (v "wExp") (v "wMul")) (v "expWire")
      (v "recBase") (v "ctrlWire") (v "nA" + v "ehL") (cxMR v) :=
    ⟨hb, hN, hcap, by omega, hdw, by omega, hzacc, had, hax, by omega, by omega, hfit⟩
  obtain ⟨hev8, hcl8, htr8, hpsd8⟩ := top_chainS (dim := v "dim") (bits := v "bits")
    (cm := v "cm") (N := v "N") (pb := v "pBase") (wb := v "wBase") (acc := v "accBase")
    (add := v "addBase") (az := v "ancZone") (nZ := cxNZ v) (xw := v "expWire")
    (rb := v "recBase") (ctrl := v "ctrlWire") (wE := v "wExp") (wM := v "wMul")
    (nM := v "numMults") (nW := v "numWinMul") (tSize := v "tSize") (nA := v "nA")
    (nE := v "nA" + v "ehL") (MR := cxMR v) (ab := roA (v "pBase") (v "wBase") (v "numMults"))
    (RW := 2 * v "bits" + 1) T GT hxr rfl hab (by omega) hq.cover C1 C2 C3
    (gateCom (v "dim") (Gate.X (v "ctrlWire"))) C5 C6 C7 C8
    p1 p2 p3 _ p4 (x_gate_set (v "ctrlWire")) _ _ m5
    (fun e j j' ↦ by
      rw [setRegN_zero_self (fun S hS ↦ hU0 e j j' _ (by omega) (by rw [hrw] at hS; omega))]
      exact top_pre_fix GT' e j j')
    (fun e j j' ↦ by
      unfold topOut5
      rw [meQN_zone T (by omega) (by omega) (by rw [hrw]; omega) (by omega) (by omega)
        (hU0 e j j')])
    i6 ok7 a7 ok8 a8
  -- the rows' state is production's Fourier reference
  have hC6 : C6 = FormalRV.Audit.SharedGadgets.SemanticProof.giqftCom (v "dim") 1
      (v "expWire") (v "nA" + v "ehL") (v "nA") :=
    Option.some.inj (hl6.symm.trans (IQFT.cxIQFT_lower (fuel + 6 * (v "wExp" + v "wMul") + 34)
      (v "dim") (v "wExp") (v "expWire") (v "nA" + v "ehL") (v "nA") (v "bits") (v "gSep")
      (v "pieceLen") (v "wMul") (v "numWinMul") (v "ancZone") (v "addrZone") aenv env venv))
  have i6g : PairAction (FormalRV.Audit.SharedGadgets.SemanticProof.giqftCom (v "dim") 1
      (v "expWire") (v "nA" + v "ehL") (v "nA")) id (BandSup (v "dim") (v "expWire")
        (v "nA" + v "ehL") (iqftK 1 (v "nA") (v "nA" + v "ehL"))) := by
    have h := iqftState_bandSup (v "dim") (v "expWire") 1 (v "nA") (v "nA" + v "ehL") (by omega)
    rw [Nat.mul_one] at h
    rw [← hC6, ← h]
    exact i6
  have href : topV6S (v "dim") T (v "bits") (v "cm") (v "N") (v "pBase") (v "wBase")
        (v "ancZone") (cxNZ v) (v "ctrlWire") (v "expWire") (v "numMults") (v "wExp") (v "wMul")
        (v "numWinMul") (v "tSize") (cxMR v) (v "nA") (v "nA" + v "ehL") *
      (topV6S (v "dim") T (v "bits") (v "cm") (v "N") (v "pBase") (v "wBase")
        (v "ancZone") (cxNZ v) (v "ctrlWire") (v "expWire") (v "numMults") (v "wExp") (v "wMul")
        (v "numWinMul") (v "tSize") (cxMR v) (v "nA") (v "nA" + v "ehL"))ᴴ =
      FormalRV.Audit.CainXu2026.HoareFourierReference.fourierDensity v T := by
    have h := i6g.on_sum (FormalRV.Audit.Shared.Runway.ixSet (v "cm") (v "nA" + v "ehL"))
      (fun _ ↦ topB4 (v "cm") (v "nA" + v "ehL"))
      (fun x ↦ topOut5 T (v "bits") (v "pBase") (v "wBase") (v "ancZone") (cxNZ v)
        (v "ctrlWire") (v "expWire") (v "numMults") (v "wExp") (v "wMul") (v "numWinMul")
        (v "tSize") (cxMR v) (topU4 (v "bits") (v "N") (v "pBase") (v "wBase") (v "expWire")
          (v "nA" + v "ehL") (v "ctrlWire") x.2 x.1.1 x.1.2))
      (fun x _ ↦ ⟨topOut5_lt T hdw hwa (by simp only [cxNZ]; omega) (by omega)
        (lt_of_bits (fun q hq ↦ by
          rw [topU4_bit, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)])), rfl⟩)
    beta_reduce at h
    rw [cx_arith_eq T hN hcap hcover (by rw [hwidth] at hnwr; exact hnwr) hdw hwa
      (by simp only [cxNZ]; omega) (by omega) hq.cover,
      FormalRV.Audit.SharedGadgets.SemanticProof.c_eval_giqftCom, ← arith_vec_eq] at h
    exact h.symm
  -- the outcome
  have hbound : 1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" ≤
      (eventProb cxNewDefs (F + 6) c (v "dim")
      (c_eval B (FormalRV.QParam.Ex1.zeroKet (v "dim") *
        (FormalRV.QParam.Ex1.zeroKet (v "dim"))ᴴ))
      FormalRV.Audit.SharedGadgets.HoareReadoutEvent.eventRec).re := by
    rw [top_event_eq, FormalRV.Audit.CainXu2026.HoareReadoutEvent.probability_eq_records_of_top F
      c v hv htop hrec]
    have hbnd := FormalRV.Audit.CainXu2026.HoareSuccessBound.fourier_success_of_top (F + 1) c v T
      hv hT htop5
    refine le_of_le_of_eq hbnd (Finset.sum_congr rfl (fun word hw ↦ ?_))
    rw [Finset.mem_range] at hw
    split_ifs
    · congr 1
      have hm : FormalRV.Audit.SharedGadgets.HoareFinalCleanupRequires.measurementBase
          (FormalRV.Audit.CainXu2026.HoareTerminalAdmission.terminalValues v) =
          v "ctrlWire" + 1 + cxMR v := by
        rw [← hMR]; rfl
      rw [zeroKet_word, hm, ← strideWires_one_eq, ← strideWires_one_eq, ← href]
      exact (hev8 word hw).symm
    · rfl
  -- the ensures
  have hcells : satCells (v "dim") (zeroBandCells (v "expWire") (v "numMults" * v "wExp") ++
      FormalRV.Audit.CainXu2026.HoareFinalCleanup.scratchCells v)
      (c_eval B (word (v "dim") 0 * (word (v "dim") 0)ᴴ)) := by
    refine satCells_of_sub (v "dim") _ _ ?_ ?_ _ hcl8
    · intro p hp
      simp only [topZc, List.mem_append] at hp
      rcases hp with hp | hp | (hp | hp) | hp <;>
        obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp only <;>
        (try simp only [cxNZ] at hi) <;> omega
    · intro p hp
      simp only [FormalRV.Audit.CainXu2026.HoareFinalCleanup.scratchCells, List.mem_append] at hp
      simp only [topZc, List.mem_append]
      rcases hp with hp | ((hp | hp) | hp) | hp
      · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        by_cases hin : i < v "nA" + v "ehL"
        · exact Or.inl ((mem_zeroBandCells _ _ _).mpr ⟨i, hin, rfl⟩)
        · exact Or.inr (Or.inl ((mem_zeroBandCells _ _ _).mpr ⟨i - (v "nA" + v "ehL"), by omega,
            Prod.ext (by dsimp only; omega) rfl⟩))
      · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        exact Or.inr (Or.inr (Or.inl (Or.inl ((mem_zeroBandCells _ _ _).mpr ⟨i, by
          simp only [cxNZ]; omega, rfl⟩))))
      · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
        rw [hzs] at hi
        exact Or.inr (Or.inr (Or.inl (Or.inl ((mem_zeroBandCells _ _ _).mpr
          ⟨v "addrZone" - v "ancZone" + i, by simp only [cxNZ]; omega,
            Prod.ext (by dsimp only; omega) rfl⟩))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr hp)))
      · exact Or.inr (Or.inr (Or.inr hp))
  have hens : AssertionHolds cxNewDefs (F + 6) c (v "dim") sTop.ensures
      (c_eval B (word (v "dim") 0 * (word (v "dim") 0)ᴴ)) :=
    (top_ens_iff (F + 6) (v "dim") c _).mpr
      ((FormalRV.Audit.CainXu2026.HoareFinalCleanup.ensures_iff_cells (F + 1) c v hv htop5
        _).mpr hcells)
  -- the packaged row
  refine ⟨B, hlow, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_⟩
  intro ρ hρ
  have hρ0 := FormalRV.Audit.GidneyEkera2021.HoareInitialState.parsed_assumes_eq_zero cxNewDefs
    (F + 6) c (v "dim") (hv "dim") ρ hρ.1 hρ.2
  subst hρ0
  have htrace : Matrix.trace (c_eval B (FormalRV.QParam.Ex1.zeroKet (v "dim") *
      (FormalRV.QParam.Ex1.zeroKet (v "dim"))ᴴ)) = 1 := by
    rw [zeroKet_word]
    refine htr8.trans ?_
    rw [href]
    exact (FormalRV.Audit.CainXu2026.HoareReferenceValidity.fourier_validState_of_top (F + 1) c v
      T hv htop5).2
  refine ⟨⟨by rw [zeroKet_word]; exact hpsd8, htrace⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [zeroKet_word]; exact hens
  · rw [sTop_eq, FormalRV.Audit.CainXu2026.HoareFinalCleanup.ensures_shape]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · unfold specOutcomes
    rw [sTop_eq, FormalRV.Audit.CainXu2026.HoareReadoutEvent.outcomes_shape]
    have hrb : (SExpr.evalF cxDefs (F + 6) c
        FormalRV.Audit.SharedGadgets.HoareReadoutEvent.recBound).re =
        1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" :=
      FormalRV.Audit.CainXu2026.HoareReadoutEvent.recBound_value (F + 5) c (v "ehM") (v "ehL")
        (v "ehA") (v "ehR0") (v "ehB") (by have := hs.first_word; have := hs.first_width; omega)
        (hv "ehM") (hv "ehL") (hv "ehA") (hv "ehR0") (hv "ehB")
    change (SExpr.evalF cxDefs (F + 6) c
      FormalRV.Audit.SharedGadgets.HoareReadoutEvent.recBound).re ≤ _
    rw [hrb]
    exact hbound

#verify_clean cx_top_semantic

end FormalRV.Audit.CainXu2026.CxTop
