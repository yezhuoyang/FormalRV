import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneL1Lower
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneWindow

/-!
# The lane window loop, lowered

`gWin(tBase, tStride, cStride, cb)` runs the first loop's `W1` windows over every lane at once: the
exponent slice copied onto the buffer, fanned out to each lane's address register, each lane's
window core, the fan-out and the copy again. Its parsed call lowers to the lanes' trip command
(`win_call_lower`), at any lane system whose registers, tables and record bands are the call's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Contract.CircIR (eval_var_here)

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets tailCopyWidth)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_CX)
open FormalRV.QParamSpec.BasisRail (gateCom ascGate toBaseCom_unrollAsc_gate)
open FormalRV.QParamSpec.BasisCascade (cascGateS)
open CxGenvCongr (callNames)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1CopyContract (width)

/-- `gWin`'s parsed definition -/
def winDef : GadgetDef := (GadgetEnv.find lGadgets "gWin").getD ⟨"", [], .skip, ""⟩

theorem win_find : GadgetEnv.find lGadgets "gWin" = some winDef := rfl

theorem win_params : winDef.params = ["tBase", "tStride", "cStride", "cb"] := rfl

/- the window's slice width, as parsed, is `ResourceProof.tailCopyWidth` -/

/-- the copy onto the buffer -/
def cascC : Circ :=
  .call "cxCascade" [tailCopyWidth, .lit 1, .add (.var "expBase") (.mul (.var "j") (.var "w1")),
    .lit 1, .var "bufBase"] .idM

/-- the fan-out onto every lane's address register -/
def fanC : Circ :=
  .forRange "i" (.lit 0) tailCopyWidth (.forRange "k" (.lit 0) (.var "K")
    (.CX (.add (.var "bufBase") (.var "i")) (.add (.add (.var "addrBase")
      (.mul (.sub (.sub (.var "K") (.lit 1)) (.var "k")) (.var "restStride"))) (.var "i"))))

/-- every lane's window core -/
def coresC (tB tS cS cb : Nat) : Circ :=
  .forRange "k" (.lit 0) (.var "K") (.call "gL1Core"
    [.var "j",
     .add (.var "dlogBase") (.mul (.sub (.sub (.var "K") (.lit 1)) (.var "k")) (.var "dlogStride")),
     .add (.var "addrBase") (.mul (.sub (.sub (.var "K") (.lit 1)) (.var "k")) (.var "restStride")),
     .add (.var "ppBase") (.mul (.sub (.sub (.var "K") (.lit 1)) (.var "k")) (.var "restStride")),
     .add (.lit tB) (.mul (.var "k") (.lit tS)),
     .add (.add (.lit cb) (.mul (.var "k") (.lit cS))) (.mul (.var "j")
       (.sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1")) (.mul (.lit 2) (.var "D")))
         (.lit 2)))] .idM)

/-- `gWin`'s body at literal arguments -/
def winSub (tB tS cS cb : Nat) : Circ :=
  .forRange "j" (.lit 0) (.var "W1")
    (.seq cascC (.seq fanC (.seq (coresC tB tS cS cb) (.seq fanC cascC))))

theorem win_subst (tB tS cS cb : Nat) :
    winDef.body.substE (winDef.params.zip [.lit tB, .lit tS, .lit cS, .lit cb]) =
      winSub tB tS cS cb := rfl

/-- the names the window reads from the caller -/
def winNames : List String :=
  ["W1", "w1", "m", "expBase", "bufBase", "K", "addrBase", "restStride", "dlogBase", "dlogStride",
    "ppBase", "D"]

theorem ascGate_congr (gt gt' : Nat → Gate) : ∀ n, (∀ k < n, gt k = gt' k) →
    ascGate gt n = ascGate gt' n
  | 0, _ => rfl
  | n + 1, h => by
    show Gate.seq (ascGate gt n) (gt n) = Gate.seq (ascGate gt' n) (gt' n)
    rw [ascGate_congr gt gt' n (fun k hk ↦ h k (by omega)), h n (by omega)]

theorem l1_ground : groundAfter lGadgets 30 (.call "gL1Core" [] .idM) = true := by decide

/-- an elaborated window core is ground, so it lowers alike at any environment -/
theorem l1_elab_ground (G : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) :
    isGround (elabAt lGadgets aenv (G + 30) env (.call "gL1Core" args .idM)) = true := by
  have hg : groundAfter lGadgets 30 (.call "gL1Core" args .idM) = true := by
    rw [show groundAfter lGadgets 30 (.call "gL1Core" args .idM) =
      groundAfter lGadgets 30 (.call "gL1Core" [] .idM) from rfl]
    exact l1_ground
  rw [elab_ge_of_groundAfter lGadgets aenv 30 env _ hg (by omega)]
  exact isGround_of_groundAfter lGadgets aenv 30 _ hg env

section win
variable (L : LaneSys) (aenv : ArrEnv) (env : VarEnv)
  (hv : ∀ s ∈ winNames, (GExpr.var s).eval env aenv = L.v s) (hK : L.v "K" = L.K)

include hv in
theorem hvj (j : Nat) (s : String) (hs : s ∈ winNames) :
    (GExpr.var s).eval (("j", j) :: env) aenv = L.v s := by
  rw [var_cons _ _ _ _ _ (by intro h; subst h; simp [winNames] at hs)]; exact hv s hs

include hv in
theorem wE_eval (j : Nat) : tailCopyWidth.eval (("j", j) :: env) aenv = width L.v j := by
  show (if (GExpr.var "w1").eval (("j", j) :: env) aenv <
      (GExpr.var "m").eval (("j", j) :: env) aenv - (GExpr.var "j").eval (("j", j) :: env) aenv *
        (GExpr.var "w1").eval (("j", j) :: env) aenv
    then (GExpr.var "w1").eval (("j", j) :: env) aenv
    else (GExpr.var "m").eval (("j", j) :: env) aenv - (GExpr.var "j").eval (("j", j) :: env) aenv *
        (GExpr.var "w1").eval (("j", j) :: env) aenv) = _
  rw [hvj L aenv env hv j "w1" (by simp [winNames]), hvj L aenv env hv j "m" (by simp [winNames]),
    eval_var_here]
  unfold width
  split <;> omega

include hv hK in
/-- the fan-out lowers to its gate tree -/
theorem fan_lower (G : Nat) (venv : VarEnv) (j : Nat)
    (had : ∀ k < L.K, L.ad k = L.v "addrBase" + (L.K - 1 - k) * L.v "restStride") :
    (elabAt gGadgets aenv (G + 3) (("j", j) :: env) fanC).toBaseCom aenv (L.v "dim") venv 0 =
      some (gateCom (L.v "dim") (L.fanGate (L.v "bufBase") j)) := by
  rw [fanC, elab_forRange]
  have hn : tailCopyWidth.eval (("j", j) :: env) aenv
      - (GExpr.lit 0).eval (("j", j) :: env) aenv =
      width L.v j := by
    rw [wE_eval L aenv env hv j]; rfl
  rw [hn]
  unfold LaneSys.fanGate
  have hgt : ∀ i, ascGate (fun k ↦ Gate.CX (L.v "bufBase" + i)
      (L.v "addrBase" + (L.K - 1 - k) * L.v "restStride" + i)) L.K =
        ascGate (fun k ↦ Gate.CX (L.v "bufBase" + i) (L.ad k + i)) L.K := fun i ↦
    ascGate_congr _ _ L.K (fun k hk ↦ by rw [had k hk])
  rw [show (fun i ↦ ascGate (fun k ↦ Gate.CX (L.v "bufBase" + i) (L.ad k + i)) L.K) =
    (fun i ↦ ascGate (fun k ↦ Gate.CX (L.v "bufBase" + i)
      (L.v "addrBase" + (L.K - 1 - k) * L.v "restStride" + i)) L.K) from
    funext fun i ↦ (hgt i).symm]
  refine toBaseCom_unrollAsc_gate aenv venv 0 _ _ (fun i ↦ ?_) (width L.v j)
  rw [elab_forRange]
  have hE (s : String) (hs : s ∈ winNames) (x : Nat) :
      (GExpr.var s).eval (("i", (GExpr.lit 0).eval (("j", j) :: env) aenv + i) :: ("j", j) :: env)
        aenv = L.v s := by
    rw [var_cons _ _ _ _ _ (by intro h; subst h; simp [winNames] at hs)]
    exact hvj L aenv env hv j s hs
  have hKn : (GExpr.var "K").eval (("i", (GExpr.lit 0).eval (("j", j) :: env) aenv + i) ::
      ("j", j) :: env) aenv - (GExpr.lit 0).eval (("i", (GExpr.lit 0).eval (("j", j) :: env) aenv + i) ::
      ("j", j) :: env) aenv = L.K := by
    rw [hE "K" (by simp [winNames]) 0, hK]; rfl
  rw [hKn]
  refine toBaseCom_unrollAsc_gate aenv venv 0 _ _ (fun k ↦ ?_) L.K
  rw [elab_CX]
  have hF (s : String) (hs : s ∈ winNames) :
      (GExpr.var s).eval (("k", (GExpr.lit 0).eval (("i", (GExpr.lit 0).eval (("j", j) :: env) aenv + i) ::
        ("j", j) :: env) aenv + k) :: ("i", (GExpr.lit 0).eval (("j", j) :: env) aenv + i) ::
        ("j", j) :: env) aenv = L.v s := by
    rw [var_cons _ _ _ _ _ (by intro h; subst h; simp [winNames] at hs)]
    exact hE s hs 0
  have ha : (GExpr.add (.var "bufBase") (.var "i")).eval (("k", (GExpr.lit 0).eval (("i",
      (GExpr.lit 0).eval (("j", j) :: env) aenv + i) :: ("j", j) :: env) aenv + k) :: ("i",
      (GExpr.lit 0).eval (("j", j) :: env) aenv + i) :: ("j", j) :: env) aenv =
        L.v "bufBase" + i := by
    show (GExpr.var "bufBase").eval _ aenv + (GExpr.var "i").eval _ aenv = _
    rw [hF "bufBase" (by simp [winNames]), var_cons _ _ _ _ _ (by decide), eval_var_here]
    show _ + (0 + i) = _; rw [Nat.zero_add]
  have hb : (GExpr.add (.add (.var "addrBase") (.mul (.sub (.sub (.var "K") (.lit 1)) (.var "k"))
      (.var "restStride"))) (.var "i")).eval (("k", (GExpr.lit 0).eval (("i",
      (GExpr.lit 0).eval (("j", j) :: env) aenv + i) :: ("j", j) :: env) aenv + k) :: ("i",
      (GExpr.lit 0).eval (("j", j) :: env) aenv + i) :: ("j", j) :: env) aenv =
        L.v "addrBase" + (L.K - 1 - k) * L.v "restStride" + i := by
    show (GExpr.var "addrBase").eval _ aenv + ((GExpr.var "K").eval _ aenv - 1 -
      (GExpr.var "k").eval _ aenv) * (GExpr.var "restStride").eval _ aenv +
        (GExpr.var "i").eval _ aenv = _
    rw [hF "addrBase" (by simp [winNames]), hF "K" (by simp [winNames]),
      hF "restStride" (by simp [winNames]), eval_var_here, var_cons _ _ _ _ _ (by decide), eval_var_here, hK]
    show _ + (_ - 1 - (0 + k)) * _ + (0 + i) = _
    rw [Nat.zero_add, Nat.zero_add]
  rw [ha, hb]
  exact toBaseCom_CX aenv _ venv _ _

include hv in
/-- the copy onto the buffer lowers to its gate tree -/
theorem casc_lower (G : Nat) (venv : VarEnv) (j : Nat) :
    (elabAt gGadgets aenv (G + 3) (("j", j) :: env) cascC).toBaseCom aenv (L.v "dim") venv 0 =
      some (gateCom (L.v "dim") (L.bufGate (L.v "bufBase") j)) := by
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "cxCascade" = some d := ⟨_, rfl⟩
  have h := SemanticProof.cxCascade_lower (L.v "dim") (width L.v j) 1
    (L.v "expBase" + j * L.v "w1") 1 (L.v "bufBase") G (("j", j) :: env) venv aenv
  rw [elab_call_idM gGadgets aenv (G + 2) _ hd _ rfl] at h
  rw [cascC, elab_call_idM gGadgets aenv (G + 2) _ hd _ rfl]
  have hl : [tailCopyWidth, GExpr.lit 1, .add (.var "expBase") (.mul (.var "j") (.var "w1")),
      .lit 1, .var "bufBase"].map (fun e ↦ GExpr.lit (e.eval (("j", j) :: env) aenv)) =
      [.lit (width L.v j), .lit 1, .lit (L.v "expBase" + j * L.v "w1"), .lit 1,
        .lit (L.v "bufBase")] := by
    simp only [List.map_cons, List.map_nil]
    rw [wE_eval L aenv env hv j]
    have h1 : (GExpr.add (.var "expBase") (.mul (.var "j") (.var "w1"))).eval (("j", j) :: env)
        aenv = L.v "expBase" + j * L.v "w1" := by
      show (GExpr.var "expBase").eval _ aenv + (GExpr.var "j").eval _ aenv *
        (GExpr.var "w1").eval _ aenv = _
      rw [hvj L aenv env hv j "expBase" (by simp [winNames]), eval_var_here,
        hvj L aenv env hv j "w1" (by simp [winNames])]
    rw [h1, hvj L aenv env hv j "bufBase" (by simp [winNames])]
    rfl
  rw [hl]
  exact h

include hv hK in
/-- every lane's window core, lane `0` first, lowers to the lanes' cores -/
theorem cores_lower (G : Nat) (venv : VarEnv) (j tB tS cS cb : Nat) (hD1 : 1 ≤ L.v "D")
    (hdl : ∀ k < L.K, L.dl k = L.v "dlogBase" + (L.K - 1 - k) * L.v "dlogStride")
    (had : ∀ k < L.K, L.ad k = L.v "addrBase" + (L.K - 1 - k) * L.v "restStride")
    (hpp : ∀ k < L.K, L.pp k = L.v "ppBase" + (L.K - 1 - k) * L.v "restStride")
    (htO : ∀ k < L.K, L.tO k = tB + k * tS) (hrc : ∀ k < L.K, L.rc k = cb + k * cS) :
    (elabAt lGadgets aenv (G + 31) (("j", j) :: env) (coresC tB tS cS cb)).toBaseCom aenv
      (L.v "dim") venv 0 = some (L.laneCores j aenv L.K) := by
  rw [coresC, elab_forRange]
  have hKn : (GExpr.var "K").eval (("j", j) :: env) aenv - (GExpr.lit 0).eval (("j", j) :: env) aenv
      = L.K := by
    rw [hvj L aenv env hv j "K" (by simp [winNames]), hK]; rfl
  rw [hKn, LaneSys.laneCores]
  refine (ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ L.K (fun k hk ↦ ?_)).trans
    (congrArg some (FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl _ _))
  set E := ("k", (GExpr.lit 0).eval (("j", j) :: env) aenv + k) :: ("j", j) :: env with hE
  have hF (s : String) (hs : s ∈ winNames) : (GExpr.var s).eval E aenv = L.v s := by
    rw [hE, var_cons _ _ _ _ _ (by intro h; subst h; simp [winNames] at hs)]
    exact hvj L aenv env hv j s hs
  have hk0 : (GExpr.var "k").eval E aenv = k := by rw [hE, eval_var_here]; show 0 + k = k; omega
  have hj0 : (GExpr.var "j").eval E aenv = j := by
    rw [hE, var_cons _ _ _ _ _ (by decide), eval_var_here]
  rw [FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ (l1_elab_ground G aenv E _) _ aenv venv E 0,
    l1_call_lower G (L.v "dim") aenv E _ j (L.dl k) (L.ad k) (L.pp k) (L.tO k)
      (L.rc k + j * recordStride L.v) (L.v "w1") (L.v "D") ?_ (hF "w1" (by simp [winNames]))
      (hF "D" (by simp [winNames])) hD1]
  · exact congrArg some (l1Com_core (L.vk k) j aenv)
  · have hp := Nat.lt_two_pow_self (n := L.v "w1")
    simp only [List.map_cons, List.map_nil]
    show [(GExpr.var "j").eval E aenv,
      (GExpr.var "dlogBase").eval E aenv + ((GExpr.var "K").eval E aenv - 1 -
        (GExpr.var "k").eval E aenv) * (GExpr.var "dlogStride").eval E aenv,
      (GExpr.var "addrBase").eval E aenv + ((GExpr.var "K").eval E aenv - 1 -
        (GExpr.var "k").eval E aenv) * (GExpr.var "restStride").eval E aenv,
      (GExpr.var "ppBase").eval E aenv + ((GExpr.var "K").eval E aenv - 1 -
        (GExpr.var "k").eval E aenv) * (GExpr.var "restStride").eval E aenv,
      tB + (GExpr.var "k").eval E aenv * tS,
      cb + (GExpr.var "k").eval E aenv * cS + (GExpr.var "j").eval E aenv *
        (2 ^ (GExpr.var "w1").eval E aenv - (GExpr.var "w1").eval E aenv +
          2 * (GExpr.var "D").eval E aenv - 2)] = _
    rw [hj0, hk0, hF "dlogBase" (by simp [winNames]), hF "K" (by simp [winNames]),
      hF "dlogStride" (by simp [winNames]), hF "addrBase" (by simp [winNames]),
      hF "restStride" (by simp [winNames]), hF "ppBase" (by simp [winNames]),
      hF "w1" (by simp [winNames]), hF "D" (by simp [winNames]), hK,
      hdl k hk, had k hk, hpp k hk, htO k hk, hrc k hk]
    rfl

include hv hK in
/-- one window: the copy, the fan-out, every lane's core, the fan-out and the copy -/
theorem win_cell_lower (G : Nat) (venv : VarEnv) (j tB tS cS cb : Nat) (hD1 : 1 ≤ L.v "D")
    (hdl : ∀ k < L.K, L.dl k = L.v "dlogBase" + (L.K - 1 - k) * L.v "dlogStride")
    (had : ∀ k < L.K, L.ad k = L.v "addrBase" + (L.K - 1 - k) * L.v "restStride")
    (hpp : ∀ k < L.K, L.pp k = L.v "ppBase" + (L.K - 1 - k) * L.v "restStride")
    (htO : ∀ k < L.K, L.tO k = tB + k * tS) (hrc : ∀ k < L.K, L.rc k = cb + k * cS) :
    (elabAt lGadgets aenv (G + 36) (("j", j) :: env)
      (.seq cascC (.seq fanC (.seq (coresC tB tS cS cb) (.seq fanC cascC))))).toBaseCom aenv
      (L.v "dim") venv 0 = some (L.winCmd (L.v "bufBase") j aenv) := by
  have hcasc : ∀ x ∈ callNames cascC, x ∈ g25Names := by
    intro x hx; simp [cascC, callNames, CxGenvCongr.resolved, isRev, dropRev] at hx; subst hx
    decide
  have hfan : ∀ x ∈ callNames fanC, x ∈ g25Names := by
    intro x hx; simp [fanC, callNames] at hx
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ venv 0 _ _ _ _ (by
    rw [lane_g25_elab aenv _ _ _ hcasc]; exact casc_lower L aenv env hv (G + 32) venv j) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ venv 0 _ _ _ _ (by
    rw [lane_g25_elab aenv _ _ _ hfan]; exact fan_lower L aenv env hv hK (G + 31) venv j had) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ venv 0 _ _ _ _
    (cores_lower L aenv env hv hK (G + 2) venv j tB tS cS cb hD1 hdl had hpp htO hrc) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv _ venv 0 _ _ _ _ (by
    rw [lane_g25_elab aenv _ _ _ hfan]; exact fan_lower L aenv env hv hK (G + 29) venv j had) ?_
  rw [lane_g25_elab aenv _ _ _ hcasc]
  exact casc_lower L aenv env hv (G + 29) venv j

include hv hK in
/-- the parsed call `gWin(tBase, tStride, cStride, cb)` lowers to the lanes' trip command -/
theorem win_call_lower (G : Nat) (args : List GExpr) (tB tS cS cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env aenv) = [tB, tS, cS, cb]) (hD1 : 1 ≤ L.v "D")
    (hdl : ∀ k < L.K, L.dl k = L.v "dlogBase" + (L.K - 1 - k) * L.v "dlogStride")
    (had : ∀ k < L.K, L.ad k = L.v "addrBase" + (L.K - 1 - k) * L.v "restStride")
    (hpp : ∀ k < L.K, L.pp k = L.v "ppBase" + (L.K - 1 - k) * L.v "restStride")
    (htO : ∀ k < L.K, L.tO k = tB + k * tS) (hrc : ∀ k < L.K, L.rc k = cb + k * cS) :
    (elabAt lGadgets aenv (G + 38) env (.call "gWin" args .idM)).toBaseCom aenv (L.v "dim") env 0 =
      some (L.tripCmd (L.v "bufBase") aenv (L.v "W1")) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit tB, .lit tS, .lit cS, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using! congrArg (List.map GExpr.lit) hargs
  rw [elab_call_idM lGadgets aenv (G + 37) env win_find args rfl, hlit, win_subst, winSub,
    elab_forRange]
  have hW : (GExpr.var "W1").eval env aenv - (GExpr.lit 0).eval env aenv = L.v "W1" := by
    rw [hv "W1" (by simp [winNames])]; rfl
  rw [hW, LaneSys.tripCmd]
  refine (ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (L.v "W1") (fun j _ ↦ ?_)).trans
    (congrArg some (FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl _ _))
  have h := win_cell_lower L aenv env hv hK G env ((GExpr.lit 0).eval env aenv + j) tB tS cS cb hD1
    hdl had hpp htO hrc
  rw [show (GExpr.lit 0).eval env aenv + j = j from Nat.zero_add j] at h ⊢
  exact h

end win

#verify_clean win_call_lower

end FormalRV.Audit.Gidney2025Fixed.Lanes
