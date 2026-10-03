import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoopAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoopOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualModularLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorCellLoop.certificateAt

noncomputable def certificate (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (hr : "r" ∉ site.freeVars [])
    (hj : "j" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (ShorLocalCallees.context dim D R M) 52 160
      ⟨site, []⟩ ⟨record, cmap⟩ off ShorStatements.modLoopStmt ShorCell.loopTarget :=
  CertifiedPacket.retarget
    (ShorCellLoop.certificateAt dim D R M cmap off site record hb hk hw hs hr hj)
    ShorCell.loop_pin.symm

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hob : "b" ∉ off.freeVars [])
    (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars [])
    (hos : "s" ∉ off.freeVars [])
    (hor : "r" ∉ off.freeVars [])
    (hoj : "j" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars [])
    (hsk : "k" ∉ site.freeVars [])
    (hsw : "w" ∉ site.freeVars [])
    (hss : "s" ∉ site.freeVars [])
    (hsr : "r" ∉ site.freeVars [])
    (hsj : "j" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars [])
    (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars [])
    (hrs : "s" ∉ record.freeVars [])
    (hrr : "r" ∉ record.freeVars [])
    (hrj : "j" ∉ record.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] +
      4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + ((1912 * (GExpr.var "bits").eval env [] + 309) *
      (GExpr.var "bits").eval env [] + 12) * (GExpr.var "m").eval env [] ≤ R)
    (hrec : R + record.eval env [] + ((5736 * (GExpr.var "bits").eval env [] + 927) *
      (GExpr.var "bits").eval env [] + 36) * (GExpr.var "m").eval env [] ≤ M)
    (hfit : M < dim) :
    (certificate dim D R M cmap off site record hsb hsk hsw hss hsr hsj).packet.conditions
      env :=
  ShorCellLoop.physical_admission dim D R M cmap off site record env
    hob hok how hos hor hoj hsb hsk hsw hss hsr hsj hrb hrk hrw hrs hrr hrj
    hdata hanc hrec hfit

variable (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
variable (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
variable (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
variable (hr : "r" ∉ site.freeVars []) (hj : "j" ∉ site.freeVars [])

theorem exits :
    (certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.after =
        ShorCellLoop.finalScope site ∧
      (certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.records =
        ShorCellLoop.finalRecords dim D R M cmap record :=
  ShorCellLoop.exits dim D R M cmap off site record hb hk hw hs hr hj

theorem isExact :
    (certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.isExact = true :=
  ShorCellLoop.isExact dim D R M cmap off site record hb hk hw hs hr hj

theorem error_zero (env : VarEnv) :
    ((certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.bounds env).error =
      0 :=
  (certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.error_zero
    (isExact dim D R M cmap off site record hb hk hw hs hr hj) env

theorem intervals (env : VarEnv) :
    (certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.lo env =
      R + record.eval env [] ∧
    (certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.hi env =
      R + record.eval env [] + ((5736 * (GExpr.var "bits").eval env [] + 927) *
        (GExpr.var "bits").eval env [] + 36) * (GExpr.var "m").eval env [] :=
  ShorCellLoop.intervals dim D R M cmap off site record hb hk hw hs hr hj env

#verify_clean certificate
#verify_clean physical_admission
#verify_clean exits
#verify_clean isExact
#verify_clean error_zero
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualModularLoop
