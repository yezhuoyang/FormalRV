import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupTableCircuit
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupPPRow

/-!
# Lookup circuit lowering and record footprint

This module lowers the actual parsed `lookupPP` call, which expands into power-product compute, ANF
XOR and measured release; argument values are substituted by the QParam elaborator. It pins
`powerProduct`'s body (`g25_pp_is_the_parse`), whose lowering is the shared `pp_lower`, pins
`lookupPP`'s own body and its two inlined calls (`lookupPPBody`, `lookupPP_is_the_parse`), and
proves that the whole body lowers to `lookupPPCom` (`lookupPP_call_lower`). Compute and release
lowering reuse the existing gadget proofs; the compute stage's record footprint
(`Frames_ppPrefixAct`) and basis actions are shared arithmetic support. The coherent source contract
is proved in `HoareLookupContract`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupPPRow`.
-/

open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.LookupPP

open FormalRV.Core
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisRail (pureOf toBaseCom_unrollAsc)
open FormalRV.Examples.Lookup.SegCohLowering
  (arrAt toBaseCom_seq_some toBaseCom_CX toBaseCom_CCX toBaseCom_X)
open FormalRV.Core.BaseCom (c_eval)
open FormalRV.Examples.MeasAdder.Spec (Frames)
open FormalRV.Core (update update_comm)
open FormalRV.Audit.SharedGadgets.SemanticProof (ppInnerCom ppOuterCom ppFold ppPrefixAct ppLoopE
  pp_lower)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §1.  `powerProduct`'s body, expression-parametric. -/

/-- **The transcription is `Gidney2025.prog`'s own `powerProduct`** — and it is
byte-identical to `GE2021.prog`'s, which is why the semantics is pure reuse. -/
theorem g25_pp_is_the_parse :
    (GadgetEnv.find gGadgets "powerProduct").map (·.body)
      = some (ppLoopE (.var "k") (.var "addrBase") (.var "ppBase")) := rfl

theorem g25_pp_params :
    (GadgetEnv.find gGadgets "powerProduct").map (·.params)
      = some ["k", "addrBase", "ppBase"] := rfl

/-! ## §2.  `lookupPP`'s own body, and the two inlined calls. -/

/-- the parsed body of `lookupPP`, verbatim. -/
def lookupPPBody : Circ :=
  Circ.seq
    (Circ.call "powerProduct"
      [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] (MapExpr.gen (GExpr.var "#i")))
    (Circ.seq
      (FormalRV.Audit.Gidney2025.TableLoop.tblLoopCirc (GExpr.var "a") (GExpr.var "W")
        (GExpr.var "ppBase") (GExpr.var "posBase") (GExpr.var "posStride") (GExpr.var "tOff"))
      (Circ.call "powerProductRelease"
        [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase", GExpr.var "cb"]
        (MapExpr.gen (GExpr.var "#i"))))

/-- **The transcription is the file.** -/
theorem lookupPP_is_the_parse :
    (GadgetEnv.find gGadgets "lookupPP").map (·.body) = some lookupPPBody := rfl

theorem lookupPP_params :
    (GadgetEnv.find gGadgets "lookupPP").map (·.params)
      = some ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff", "cb"] := rfl

/-- inlining `powerProduct` replaces its three parameters by literals. -/
theorem pp_substE (A AB PB : Nat) :
    (ppLoopE (.var "k") (.var "addrBase") (.var "ppBase")).substE
        (["k", "addrBase", "ppBase"].zip [GExpr.lit A, GExpr.lit AB, GExpr.lit PB])
      = ppLoopE (.lit A) (.lit AB) (.lit PB) := rfl

/-- …and inlining `powerProductRelease` replaces its four. -/
theorem pprel_substE (A AB PB CB : Nat) :
    (FormalRV.Audit.SharedGadgets.PPRelease.ppRelBody
        (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb")).substE
        (["k", "addrBase", "ppBase", "cb"].zip
          [GExpr.lit A, GExpr.lit AB, GExpr.lit PB, GExpr.lit CB])
      = FormalRV.Audit.SharedGadgets.PPRelease.ppRelBody
          (.lit A) (.lit AB) (.lit PB) (.lit CB) := rfl

/-! ## §3.  `lookupPP`'s whole body lowers.

Fuel: the body is `seq call₁ (seq tbl call₂)`, so at `gf + 12` the first call's inlined body meets
`pp_lower` at `(gf+4) + 6`, the table loop meets `tbl_loop_lower` at `(gf+6) + 4`, and the
second call's inlined body meets `rel_body_lower` at `gf + 9`. -/

/-- the whole gadget, as a command: compute the power products, XOR the selected table rows into
the output band, release the power products. -/
noncomputable def lookupPPCom (dim a W addrBase ppBase posBase posStride tOff cb : Nat)
    (tanf : Nat → Nat) : BaseCom dim :=
  Com.useq (SharedGadgets.HoarePowerProductCoh.command dim addrBase ppBase a)
    (Com.useq
      (FormalRV.Audit.Gidney2025.TableLoop.tblAllCom dim tanf tOff ppBase posBase posStride W
        (2 ^ a))
      (FormalRV.Audit.SharedGadgets.PPRelease.ppReleaseCom dim a addrBase ppBase cb
        FormalRV.Audit.SharedGadgets.PPRelease.lamCZ))

/-- Lower the actual parsed call, including capture-safe literal argument substitution.
The compute and release stages reuse their maintained lowering lemmas. -/
theorem lookupPP_call_lower (dim a W addrBase ppBase posBase posStride tOff cb gf : Nat)
    (aenv : ArrEnv) (env : VarEnv) (args : List GExpr)
    (hargs : args.map (fun e ↦ e.eval env aenv) =
      [a, W, addrBase, ppBase, posBase, posStride, tOff, cb]) :
    (elabAt gGadgets aenv (gf + 13) env
      (.call "lookupPP" args .idM)).toBaseCom aenv dim env 0
      = some (lookupPPCom dim a W addrBase ppBase posBase posStride tOff cb
          (arrAt aenv "Tanf")) := by
  -- the two gadget definitions, read from the file
  obtain ⟨dpp, hdpp⟩ : ∃ d, GadgetEnv.find gGadgets "powerProduct" = some d := ⟨_, rfl⟩
  obtain ⟨drl, hdrl⟩ : ∃ d, GadgetEnv.find gGadgets "powerProductRelease" = some d := ⟨_, rfl⟩
  have hppBody : dpp.body = ppLoopE (.var "k") (.var "addrBase") (.var "ppBase") := by
    have h := g25_pp_is_the_parse; rw [hdpp] at h; exact Option.some.inj h
  have hppParams : dpp.params = ["k", "addrBase", "ppBase"] := by
    have h := g25_pp_params; rw [hdpp] at h; exact Option.some.inj h
  have hrlBody : drl.body = FormalRV.Audit.SharedGadgets.PPRelease.ppRelBody
      (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") := by
    have h := FormalRV.Audit.Gidney2025.PPRelease.pprel_is_the_parse
    rw [hdrl] at h; exact Option.some.inj h
  have hrlParams : drl.params = ["k", "addrBase", "ppBase", "cb"] := by
    have h := FormalRV.Audit.Gidney2025.PPRelease.pprel_params
    rw [hdrl] at h; exact Option.some.inj h
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "lookupPP" = some d := ⟨_, rfl⟩
  have hb : d.body = lookupPPBody := by
    have hh := lookupPP_is_the_parse
    rw [hd] at hh
    exact Option.some.inj hh
  have hp : d.params = ["a", "W", "addrBase", "ppBase", "posBase", "posStride",
      "tOff", "cb"] := by
    have hh := lookupPP_params
    rw [hd] at hh
    exact Option.some.inj hh
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [GExpr.lit a, .lit W, .lit addrBase, .lit ppBase, .lit posBase,
        .lit posStride, .lit tOff, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using!
      congrArg (List.map GExpr.lit) hargs
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (gf + 12) env hd _ rfl, hb, hp, hlit]
  change (elabAt gGadgets aenv (gf + 12) env
    (.seq (.call "powerProduct" [.lit a, .lit addrBase, .lit ppBase] (.gen (.var "#i")))
      (.seq (FormalRV.Audit.Gidney2025.TableLoop.tblLoopCirc (.lit a) (.lit W)
        (.lit ppBase) (.lit posBase) (.lit posStride) (.lit tOff))
        (.call "powerProductRelease" [.lit a, .lit addrBase, .lit ppBase, .lit cb]
          (.gen (.var "#i")))))).toBaseCom aenv dim env 0 = _
  rw [FormalRV.QParam.elab_seq]
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
  · -- Stage 1: `powerProduct(a, addrBase, ppBase) @ id()`
    rw [FormalRV.QParam.elab_call_idM gGadgets aenv (gf + 10) env hdpp
        [GExpr.lit a, GExpr.lit addrBase, GExpr.lit ppBase] MapExpr.idm_isId,
      hppBody, hppParams]
    show (elabAt gGadgets aenv (gf + 10) env
        ((ppLoopE (.var "k") (.var "addrBase") (.var "ppBase")).substE
          (["k", "addrBase", "ppBase"].zip
            [GExpr.lit a,
             GExpr.lit addrBase,
             GExpr.lit ppBase]))).toBaseCom aenv dim env 0 = _
    rw [pp_substE]
    exact pp_lower dim addrBase ppBase a (gf + 4) (.lit a) (.lit addrBase) (.lit ppBase)
      aenv env rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [FormalRV.QParam.elab_seq]
    show _ = some (Com.useq _ _)
    refine toBaseCom_seq_some aenv dim env 0 _ _ _ _ ?_ ?_
    · -- Stage 2: the ANF table loop
      exact FormalRV.Audit.Gidney2025.TableLoop.tbl_loop_lower dim a tOff ppBase posBase posStride
        W (gf + 6) (.lit a) (.lit W) (.lit ppBase) (.lit posBase) (.lit posStride)
        (.lit tOff) aenv env env rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · -- Stage 3: `powerProductRelease(a, addrBase, ppBase, cb) @ id()`
      rw [FormalRV.QParam.elab_call_idM gGadgets aenv (gf + 9) env hdrl
          [GExpr.lit a, GExpr.lit addrBase, GExpr.lit ppBase, GExpr.lit cb]
          MapExpr.idm_isId, hrlBody, hrlParams]
      show (elabAt gGadgets aenv (gf + 9) env
          ((FormalRV.Audit.SharedGadgets.PPRelease.ppRelBody
              (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb")).substE
            (["k", "addrBase", "ppBase", "cb"].zip
              [GExpr.lit a,
               GExpr.lit addrBase,
               GExpr.lit ppBase,
               GExpr.lit cb]))).toBaseCom aenv dim env 0 = _
      rw [pprel_substE]
      exact SharedGadgets.PPRelease.rel_body_lower gGadgets dim a addrBase ppBase cb gf
        (.lit a) (.lit addrBase) (.lit ppBase) (.lit cb) aenv env env rfl rfl (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl)

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_is_the_parse
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_params
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.pp_substE
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.pprel_substE
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_call_lower

/-! ### §4a.  `powerProduct`'s act. -/

#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_write
#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_comp
#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_foldl
#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_ppInnerAct
#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_ppOuterAct
#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_ppFold
#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_ppPrefixAct

/-! ## Basis actions and the retained compute-stage footprint. -/

/-- …and the whole gadget's. -/
noncomputable def lookupPPAct (a W addrBase ppBase posBase posStride tOff : Nat)
    (tanf : Nat → Nat) : BasisFn → BasisFn :=
  fun f => SharedGadgets.LookupPP.relAct a addrBase ppBase
    (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W (2 ^ a)
      (SharedGadgets.LookupPP.ppAct a addrBase ppBase f))

#verify_clean FormalRV.Audit.SharedGadgets.LookupPP.Frames_ppAct

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.g25_pp_is_the_parse
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.g25_pp_params

end FormalRV.Audit.Gidney2025.LookupPP
