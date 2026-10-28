import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftStageContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryPlacement
import FormalRV.Audit.Gidney2025.Semantic.Composition.HoareTailRow

/-!
# Parsed body, lowering and geometry of `gQftMeasure`

This module keeps the source interface, lowering and geometry of the Fourier-measurement gadget
`gQftMeasure`: its parsed body (`body`, with `shape` checking the parse), the lowered command `command`
built from the kickback cells, the placed adders and the stages (`kick`, `trip`, `trips`), the lowering of
the parsed call (`call_lower`), well-formedness under the row's `Geometry` (`command_comOK`), and avoidance:
the command touches only the gradient, the data word and the record band (`Outside`, `kick_avoids`). It does
not prove the caller composition through callee bodies or callee-body locality; that composition is to be
rebuilt through the parsed pre/postconditions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareQftMeasureLowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some toBaseCom_CX toBaseCom_cif)
open ResourceProof (gGadgets gQftStage_defines)
open HoareQftStageContract (stageCom stage_comOK stage_avoids)
open FormalRV.Audit.Gidney2025.ConstAdders (addNoCarryComAt)
open FormalRV.Audit.Gidney2025.MeasAdderShared (ncCell)
open FormalRV.Examples.MeasAdder (fpCell relCom fixCom)
open FormalRV.Audit.Gidney2025.HoareAddNoCarryAvoids (addNoCarryComAt_avoids)

/-! ## §1 The parsed body -/

def params : List String := ["base", "w", "gradBase", "g", "cb"]

/-- `min(g, u+1)` as the parser prints it -/
def kickBound : GExpr :=
  .ifLt (.var "g") ((GExpr.var "u").add (.lit 1)) (.var "g") ((GExpr.var "u").add (.lit 1))

/-- `for 1 ≤ d < min(g, u+1): when c[cb + u - d]: CX(base + w - 1 - u, gradBase + 3*(g-d-1))` -/
def kickCirc : Circ :=
  .forRange "d" (.lit 1) kickBound
    (.cif (((GExpr.var "cb").add (.var "u")).sub (.var "d"))
      (.CX ((((GExpr.var "base").add (.var "w")).sub (.lit 1)).sub (.var "u"))
        ((GExpr.var "gradBase").add
          ((GExpr.lit 3).mul (((GExpr.var "g").sub (.var "d")).sub (.lit 1))))))

def adderArgs : List GExpr :=
  [.var "g", ((GExpr.var "cb").add (.var "w")).add
    (((GExpr.var "u").sub (.lit 1)).mul ((GExpr.var "g").sub (.lit 1)))]

def adderCirc : Circ := .embed (.var "gradBase") (.call "gidneyAddNoCarry" adderArgs .idM)

def lastStageArgs : List GExpr :=
  [.var "base", ((GExpr.var "w").sub (.lit 1)).sub (.var "u"), (GExpr.var "cb").add (.var "u")]

def tripCirc : Circ :=
  .seq kickCirc (.seq adderCirc (.seq kickCirc (.call "gQftStage" lastStageArgs .idM)))

def firstStageArgs : List GExpr := [.var "base", (GExpr.var "w").sub (.lit 1), .var "cb"]

def body : Circ :=
  .seq (.call "gQftStage" firstStageArgs .idM) (.forRange "u" (.lit 1) (.var "w") tripCirc)

theorem shape : ∃ d : GadgetDef, GadgetEnv.find gGadgets "gQftMeasure" = some d ∧
    d.params = params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

/-- the call's substitution at its five formals -/
def subst (base w gradBase g cb : Nat) : List (String × GExpr) :=
  [("base", .lit base), ("w", .lit w), ("gradBase", .lit gradBase), ("g", .lit g),
   ("cb", .lit cb)]

/-! ### the substituted body, spelled out -/

def kickBoundS (g : Nat) : GExpr :=
  .ifLt (.lit g) ((GExpr.var "u").add (.lit 1)) (.lit g) ((GExpr.var "u").add (.lit 1))

def kickBodyS (base w gradBase g cb : Nat) : Circ :=
  .cif (((GExpr.lit cb).add (.var "u")).sub (.var "d"))
    (.CX ((((GExpr.lit base).add (.lit w)).sub (.lit 1)).sub (.var "u"))
      ((GExpr.lit gradBase).add
        ((GExpr.lit 3).mul (((GExpr.lit g).sub (.var "d")).sub (.lit 1)))))

def kickCircS (base w gradBase g cb : Nat) : Circ :=
  .forRange "d" (.lit 1) (kickBoundS g) (kickBodyS base w gradBase g cb)

def adderArgsS (w g cb : Nat) : List GExpr :=
  [.lit g, ((GExpr.lit cb).add (.lit w)).add
    (((GExpr.var "u").sub (.lit 1)).mul ((GExpr.lit g).sub (.lit 1)))]

def adderCircS (w gradBase g cb : Nat) : Circ :=
  .embed (.lit gradBase) (.call "gidneyAddNoCarry" (adderArgsS w g cb) .idM)

def lastStageArgsS (base w cb : Nat) : List GExpr :=
  [.lit base, ((GExpr.lit w).sub (.lit 1)).sub (.var "u"), (GExpr.lit cb).add (.var "u")]

def tripCircS (base w gradBase g cb : Nat) : Circ :=
  .seq (kickCircS base w gradBase g cb)
    (.seq (adderCircS w gradBase g cb)
      (.seq (kickCircS base w gradBase g cb) (.call "gQftStage" (lastStageArgsS base w cb) .idM)))

def bodyS (base w gradBase g cb : Nat) : Circ :=
  .seq (.call "gQftStage" [.lit base, (GExpr.lit w).sub (.lit 1), .lit cb] .idM)
    (.forRange "u" (.lit 1) (.lit w) (tripCircS base w gradBase g cb))

theorem body_subst (base w gradBase g cb : Nat) :
    body.substE (subst base w gradBase g cb) = bodyS base w gradBase g cb := rfl

/-! ## §2 The lowered command -/

/-- one kickback cell: record `cb + u - d` controls `CX(base + w - 1 - u, gradBase + 3(g-d-1))` -/
noncomputable def kickCell (dim base w gradBase g cb u d : Nat) : BaseCom dim :=
  Com.meas (cb + u - d)
    (Com.embedU (BaseUCom.CNOT (base + w - 1 - u) (gradBase + 3 * (g - d - 1)))) Com.cskip

/-- the number of kickback cells of trip `u`: `min(g, u+1) - 1` -/
def kickTrips (g u : Nat) : Nat := (if g < u + 1 then g else u + 1) - 1

noncomputable def kick (dim base w gradBase g cb u : Nat) : BaseCom dim :=
  (List.range (kickTrips g u)).foldl
    (fun acc k ↦ Com.useq acc (kickCell dim base w gradBase g cb u (1 + k))) Com.cskip

/-- the record base of trip `u`'s adder -/
def adderRec (w g cb u : Nat) : Nat := cb + w + (u - 1) * (g - 1)

noncomputable def trip (dim base w gradBase g cb u : Nat) : BaseCom dim :=
  Com.useq (kick dim base w gradBase g cb u)
    (Com.useq (addNoCarryComAt dim gradBase g (adderRec w g cb u))
      (Com.useq (kick dim base w gradBase g cb u)
        (stageCom dim (base + (w - 1 - u)) (cb + u))))

noncomputable def trips (dim base w gradBase g cb : Nat) : BaseCom dim :=
  (List.range (w - 1)).foldl
    (fun acc k ↦ Com.useq acc (trip dim base w gradBase g cb (1 + k))) Com.cskip

/-- the whole lowered unit -/
noncomputable def command (dim base w gradBase g cb : Nat) : BaseCom dim :=
  Com.useq (stageCom dim (base + (w - 1)) cb) (trips dim base w gradBase g cb)

/-! ## §3 The lowering -/

theorem embed_lower {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off o : Nat) (b : Circ) :
    (Circ.embed (.lit o) b).toBaseCom aenv dim env off = b.toBaseCom aenv dim env (off + o) :=
  rfl

/-- the stage call at literal arguments, lowered under any environment -/
theorem stage_lower (dim base k mb G : Nat) (env venv : VarEnv) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 3) env
      (.call "gQftStage" [.lit base, .lit k, .lit mb] .idM)).toBaseCom aenv dim venv 0
      = some (stageCom dim (base + k) mb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gQftStage_defines
  rw [show G + 3 = G + 2 + 1 from rfl,
    FormalRV.QParam.elab_call_idM gGadgets aenv (G + 2) env hfind _ rfl, hparams, hbody]
  simp only [Circ.substE, FormalRV.Symbolic.NExpr.subst]
  rw [show G + 2 = G + 1 + 1 from rfl, elab_seq, elab_H, elab_measure]
  simp [Circ.toBaseCom, nexpr_eval, stageCom, writeCell]

/-- the stage call at any arguments evaluating to its formals -/
theorem stage_call_lower (dim G : Nat) (env venv : VarEnv) (aenv : ArrEnv) (args : List GExpr)
    (b k m : Nat) (he : args.map (fun e ↦ e.eval env aenv) = [b, k, m]) :
    (elabAt gGadgets aenv (G + 3) env (.call "gQftStage" args .idM)).toBaseCom aenv dim venv 0
      = some (stageCom dim (b + k) m) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = [.lit b, .lit k, .lit m] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd, -, -⟩ := gQftStage_defines
  have hc : elabAt gGadgets aenv (G + 3) env (.call "gQftStage" args .idM) =
      elabAt gGadgets aenv (G + 3) env (.call "gQftStage" [.lit b, .lit k, .lit m] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 2) env hd args rfl,
      elab_call_idM gGadgets aenv (G + 2) env hd [.lit b, .lit k, .lit m] rfl, hlit]
    rfl
  rw [hc]
  exact stage_lower dim b k m G env venv aenv

/-- the adder call at any arguments, lowered at the caller's data offset under any environment -/
theorem adder_call_lower (dim off n cb G : Nat) (env venv : VarEnv) (aenv : ArrEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [n, cb]) :
    (elabAt gGadgets aenv (G + 20) env (.call "gidneyAddNoCarry" args .idM)).toBaseCom
      aenv dim venv off = some (addNoCarryComAt dim off n cb) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = [.lit n, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "gidneyAddNoCarry" = some d := ⟨_, rfl⟩
  have hc : elabAt gGadgets aenv (G + 20) env (.call "gidneyAddNoCarry" args .idM) =
      elabAt gGadgets aenv (G + 20) env (.call "gidneyAddNoCarry" [.lit n, .lit cb] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 19) env hd args rfl,
      elab_call_idM gGadgets aenv (G + 19) env hd [.lit n, .lit cb] rfl, hlit]
    rfl
  rw [hc]
  exact MeasAdderShared.g_addNoCarry_lower dim off n cb G env venv aenv

/-- one kickback cell of trip `u` at `d` -/
theorem cell_lower (dim base w gradBase g cb u d G : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt gGadgets aenv (G + 2) (("d", d) :: ("u", u) :: env)
      (kickBodyS base w gradBase g cb)).toBaseCom aenv dim venv 0
      = some (kickCell dim base w gradBase g cb u d) := by
  rw [show G + 2 = G + 1 + 1 from rfl, kickBodyS, elab_cif, elab_CX]
  simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, List.find?_nil, Option.map_some,
    Option.getD_some, String.reduceBEq]
  rw [toBaseCom_cif _ _ _ _ _ _ (toBaseCom_CX _ _ _ _ _)]
  rfl

/-- the kickback loop of trip `u` -/
theorem kick_lower (dim base w gradBase g cb u G : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt gGadgets aenv (G + 3) (("u", u) :: env)
      (kickCircS base w gradBase g cb)).toBaseCom aenv dim venv 0
      = some (kick dim base w gradBase g cb u) := by
  rw [show G + 3 = G + 2 + 1 from rfl, kickCircS, elab_forRange]
  have hb : (kickBoundS g).eval (("u", u) :: env) aenv - (GExpr.lit 1).eval (("u", u) :: env) aenv
      = kickTrips g u := by
    simp [kickBoundS, kickTrips, nexpr_eval]
  rw [hb, kick, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  refine ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ (kickTrips g u) (fun k _ ↦ ?_)
  have h1 : (GExpr.lit 1).eval (("u", u) :: env) aenv + k = 1 + k := rfl
  rw [h1]
  exact cell_lower dim base w gradBase g cb u (1 + k) G aenv env venv

theorem adder_lower (dim base w gradBase g cb u G : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt gGadgets aenv (G + 21) (("u", u) :: env)
      (adderCircS w gradBase g cb)).toBaseCom aenv dim venv 0
      = some (addNoCarryComAt dim gradBase g (adderRec w g cb u)) := by
  rw [show G + 21 = G + 20 + 1 from rfl, adderCircS, elab_embed]
  show (elabAt gGadgets aenv (G + 20) (("u", u) :: env)
    (.call "gidneyAddNoCarry" (adderArgsS w g cb) .idM)).toBaseCom aenv dim venv
      (0 + (GExpr.lit gradBase).eval (("u", u) :: env) aenv) = _
  have h0 : 0 + (GExpr.lit gradBase).eval (("u", u) :: env) aenv = gradBase := by
    simp [nexpr_eval]
  rw [h0]
  exact adder_call_lower dim gradBase g (adderRec w g cb u) G _ venv aenv _
    (by simp [adderArgsS, adderRec, nexpr_eval])

/-- trip `u` -/
theorem trip_lower (dim base w gradBase g cb u G : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt gGadgets aenv (G + 23) (("u", u) :: env)
      (tripCircS base w gradBase g cb)).toBaseCom aenv dim venv 0
      = some (trip dim base w gradBase g cb u) := by
  rw [show G + 23 = G + 22 + 1 from rfl, tripCircS, elab_seq,
    show G + 22 = G + 21 + 1 from rfl, elab_seq, show G + 21 = G + 20 + 1 from rfl, elab_seq,
    trip]
  refine toBaseCom_seq_some _ _ _ _ _ _ _ _ (kick_lower dim base w gradBase g cb u (G + 19)
    aenv env venv) (toBaseCom_seq_some _ _ _ _ _ _ _ _
      (adder_lower dim base w gradBase g cb u G aenv env venv)
      (toBaseCom_seq_some _ _ _ _ _ _ _ _
        (kick_lower dim base w gradBase g cb u (G + 17) aenv env venv) ?_))
  exact stage_call_lower dim (G + 17) _ venv aenv _ base (w - 1 - u) (cb + u)
    (by simp [lastStageArgsS, nexpr_eval])

/-- the instantiated body -/
theorem instantiated_lower (dim base w gradBase g cb G : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt gGadgets aenv (G + 25) env (body.substE (subst base w gradBase g cb))).toBaseCom
      aenv dim env 0 = some (command dim base w gradBase g cb) := by
  rw [body_subst, show G + 25 = G + 24 + 1 from rfl, bodyS, elab_seq, elab_forRange, command]
  refine toBaseCom_seq_some _ _ _ _ _ _ _ _
    (stage_call_lower dim (G + 21) env env aenv _ base (w - 1) cb (by simp [nexpr_eval])) ?_
  have hn : (GExpr.lit w).eval env aenv - (GExpr.lit 1).eval env aenv = w - 1 := rfl
  rw [hn, trips, ← HoarePrimeLoopLowering.comAsc_eq_fold]
  refine ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (w - 1) (fun k _ ↦ ?_)
  have h1 : (GExpr.lit 1).eval env aenv + k = 1 + k := rfl
  rw [h1]
  exact trip_lower dim base w gradBase g cb (1 + k) (G + 1) aenv env env

/-- the parsed call, at any caller arguments evaluating to its formals -/
theorem call_lower (dim base w gradBase g cb G : Nat) (aenv : ArrEnv) (env : VarEnv)
    (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = [base, w, gradBase, g, cb]) :
    (elabAt gGadgets aenv (G + 26) env (.call "gQftMeasure" args .idM)).toBaseCom
      aenv dim env 0 = some (command dim base w gradBase g cb) := by
  obtain ⟨d, hd, hp, hb⟩ := shape
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit base, .lit w, .lit gradBase, .lit g, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 25) env hd args rfl, hp, hb, hl]
  exact instantiated_lower dim base w gradBase g cb G aenv env

/-! ## §4 Well-formedness -/

/-- the geometry the row's guard supplies -/
structure Geometry (dim base w gradBase g cb : Nat) : Prop where
  w_pos : 0 < w
  g2 : 2 ≤ g
  /-- the gradient band lies below the data word, or between the data word and the records -/
  grad_sep : gradBase + 3 * g ≤ base ∨ (base + w ≤ gradBase ∧ gradBase + 3 * g ≤ cb)
  base_cb : base + w ≤ cb
  cb_dim : cb + w + (w - 1) * (g - 1) ≤ dim

theorem cRz_wellTyped (dim q t : Nat) (lam : ℝ) (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    UCom.WellTyped dim (BaseUCom.controlled_Rz q t lam : BaseUCom dim) :=
  .seq (.app1 hq) (.seq (.app2 hq ht hqt) (.seq (.app1 ht) (.seq (.app2 hq ht hqt) (.app1 ht))))

theorem relCom_comOK (dim Q0 Q1 A CB : Nat) (lam : ℝ) (h0 : Q0 < dim) (h1 : Q1 < dim)
    (hA : A < dim) (hC : CB < dim) (h01 : Q0 ≠ Q1) :
    ComOK (relCom dim Q0 Q1 A CB lam) :=
  .useq (.embedU (.app1 hA)) (.useq (.meas hA (.embedU (.app1 hC)) .cskip)
    (.meas hC (.useq (.embedU (.app1 h1)) (.useq (.embedU (cRz_wellTyped dim Q0 Q1 lam h0 h1 h01))
      (.useq (.embedU (.app1 h1)) (.embedU (.app1 hA))))) .cskip))

theorem fpCell_comOK (dim off k : Nat) (hd : off + 3 * (k + 1) + 2 < dim) :
    ComOK (fpCell dim off k) := by
  cases k with
  | zero =>
    exact .useq (.embedU (BaseUCom.CCX_well_typed _ _ _ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
        (.embedU (.app2 (by omega) (by omega) (by omega))))
  | succ J =>
    have h1 : off + (3 * J + 2) < dim := by omega
    have h2 : off + (3 * (J + 1) + 2) < dim := by omega
    have h3 : off + 3 * (J + 1 + 1) < dim := by omega
    have h4 : off + (3 * (J + 1 + 1) + 1) < dim := by omega
    exact .useq (.embedU (BaseUCom.CCX_well_typed _ _ _ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 h1 h2 (by omega)))
        (.useq (.embedU (.app2 h2 h3 (by omega)))
          (.embedU (.app2 h2 h4 (by omega)))))

theorem ncCell_comOK (dim off N CB k : Nat) (hk : k < N - 1) (hd : off + 3 * N ≤ dim)
    (hc : CB + k < dim) : ComOK (ncCell dim off N CB k) := by
  unfold ncCell
  split
  · exact .useq (.embedU (.app2 (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
        (.useq (.embedU (.app1 (by omega)))
          (.useq (.meas (by omega) (.embedU (.app1 hc)) .cskip)
            (.meas hc (.useq (.embedU (.app1 (by omega)))
              (.useq (.embedU (cRz_wellTyped dim _ _ _ (by omega) (by omega) (by omega)))
                (.useq (.embedU (.app1 (by omega))) (.embedU (.app1 (by omega)))))) .cskip))))
  · rename_i hne
    have hm : 1 ≤ N - 2 - k := by omega
    exact .useq (.embedU (.app2 (by omega) (by omega) (by omega)))
      (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
        (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
          (relCom_comOK dim _ _ _ _ _ (by omega) (by omega) (by omega) hc (by omega))))

theorem addNoCarry_comOK (dim off W CB : Nat) (hd : off + 3 * W ≤ dim)
    (hc : CB + (W - 1) ≤ dim) : ComOK (addNoCarryComAt dim off W CB) := by
  unfold addNoCarryComAt
  refine .useq (comOK_foldl _ _ _ .cskip ?_) (.useq (comOK_foldl _ _ _ .cskip ?_)
    (comOK_foldl _ _ _ .cskip ?_))
  · intro k hk
    rw [List.mem_range] at hk
    exact fpCell_comOK dim off k (by omega)
  · intro k hk
    rw [List.mem_range] at hk
    exact .embedU (.app2 (by omega) (by omega) (by omega))
  · intro k hk
    rw [List.mem_range] at hk
    exact ncCell_comOK dim off W CB k hk hd (by omega)

theorem kick_comOK (dim base w gradBase g cb u : Nat) (h : Geometry dim base w gradBase g cb)
    (hu : u < w) : ComOK (kick dim base w gradBase g cb u) := by
  refine comOK_foldl _ _ _ .cskip (fun k hk ↦ ?_)
  rw [List.mem_range, kickTrips] at hk
  have := h.w_pos; have := h.g2; have := h.grad_sep; have := h.base_cb; have := h.cb_dim
  have hg : 3 * (g - (1 + k) - 1) < 3 * g := by omega
  exact .meas (by omega) (.embedU (.app2 (by omega) (by omega) (by omega))) .cskip

theorem trip_comOK (dim base w gradBase g cb u : Nat) (h : Geometry dim base w gradBase g cb)
    (hu : 1 ≤ u) (huw : u < w) : ComOK (trip dim base w gradBase g cb u) := by
  have := h.w_pos; have := h.g2; have := h.grad_sep; have := h.base_cb; have := h.cb_dim
  have hrec : adderRec w g cb u + (g - 1) ≤ dim := by
    unfold adderRec
    have : (u - 1) * (g - 1) + (g - 1) ≤ (w - 1) * (g - 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  exact .useq (kick_comOK dim base w gradBase g cb u h huw)
    (.useq (addNoCarry_comOK dim gradBase g _ (by omega) hrec)
      (.useq (kick_comOK dim base w gradBase g cb u h huw)
        (stage_comOK dim _ _ (by omega) (by omega))))

theorem command_comOK (dim base w gradBase g cb : Nat) (h : Geometry dim base w gradBase g cb) :
    ComOK (command dim base w gradBase g cb) := by
  have := h.w_pos; have := h.base_cb; have := h.cb_dim
  refine .useq (stage_comOK dim _ _ (by omega) (by omega)) (comOK_foldl _ _ _ .cskip ?_)
  intro k hk
  rw [List.mem_range] at hk
  exact trip_comOK dim base w gradBase g cb (1 + k) h (by omega) (by omega)

/-! ## §5 AVOIDANCE: the command touches only the gradient, the data word and the record band -/

/-- a wire outside everything the row names -/
structure Outside (base w gradBase g cb q : Nat) : Prop where
  grad : ∀ i, i < 3 * g → q ≠ gradBase + i
  data : ∀ i, i < w → q ≠ base + i
  record : ∀ i, i < w + (w - 1) * (g - 1) → q ≠ cb + i

/-- a wire trip `u` never touches: outside the gradient, the data word, the outcome slots and
trip `u`'s own adder records -/
structure OutsideTrip (base w gradBase g cb u q : Nat) : Prop where
  grad : ∀ i, i < 3 * g → q ≠ gradBase + i
  data : ∀ i, i < w → q ≠ base + i
  outcome : ∀ i, i < w → q ≠ cb + i
  adder : ∀ i, i < g - 1 → q ≠ adderRec w g cb u + i

theorem Outside.trip (base w gradBase g cb u q : Nat) (hu : 1 ≤ u) (huw : u < w)
    (ho : Outside base w gradBase g cb q) : OutsideTrip base w gradBase g cb u q where
  grad := ho.grad
  data := ho.data
  outcome := fun i hi ↦ ho.record i (by omega)
  adder := fun i hi ↦ by
    have hle : (u - 1) * (g - 1) + i < (w - 1) * (g - 1) := by
      have : (u - 1) * (g - 1) + (g - 1) ≤ (w - 1) * (g - 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have := ho.record (w + ((u - 1) * (g - 1) + i)) (by omega)
    unfold adderRec
    intro he; apply this; omega

/-- another trip's adder record is outside trip `u` -/
theorem OutsideTrip.of_other (base w gradBase g cb u u' i : Nat) (hg : 2 ≤ g)
    (hgb : gradBase + 3 * g ≤ base ∨ (base + w ≤ gradBase ∧ gradBase + 3 * g ≤ cb))
    (hbc : base + w ≤ cb) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (huw : u < w) (hu'w : u' < w) (hne : u ≠ u') (hi : i < g - 1) :
    OutsideTrip base w gradBase g cb u (adderRec w g cb u' + i) where
  grad := fun j hj ↦ by unfold adderRec; omega
  data := fun j hj ↦ by unfold adderRec; omega
  outcome := fun j hj ↦ by unfold adderRec; omega
  adder := fun j hj ↦ by
    unfold adderRec
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (u - 1) * (g - 1) + (g - 1) ≤ (u' - 1) * (g - 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have : (u' - 1) * (g - 1) + (g - 1) ≤ (u - 1) * (g - 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega

theorem kick_avoids (dim base w gradBase g cb u q : Nat) (hg : 2 ≤ g) (hu : u < w)
    (ho : OutsideTrip base w gradBase g cb u q) :
    ComAvoids q (kick dim base w gradBase g cb u) := by
  refine ComAvoids.foldl_range q _ _ (fun k hk ↦ ?_)
  have hk' : k + 1 < g ∧ k + 1 ≤ u := by
    rw [kickTrips] at hk
    split at hk <;> omega
  refine .meas _ ?_ (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨?_, ?_⟩)) .cskip
  · have := ho.outcome (u - (1 + k)) (by omega)
    intro he; apply this; omega
  · have := ho.data (w - 1 - u) (by omega)
    intro he; apply this; omega
  · exact ho.grad _ (by omega)


#verify_clean shape
#verify_clean body_subst
#verify_clean call_lower
#verify_clean command_comOK

end FormalRV.Audit.Gidney2025.HoareQftMeasureLowering
