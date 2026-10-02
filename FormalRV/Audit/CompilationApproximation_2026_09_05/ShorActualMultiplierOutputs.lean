import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplierCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoopIntervals

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplier
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorShiftedMultiplierSyntax (gadget targetGadget)
open ShorShiftedMultiplierLayout
attribute [local irreducible] ShorShiftedMultiplierLoop.certificateAt

theorem exits (actual : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr)
    (ha : "b" ∉ actual.freeVars []) (haw : "w" ∉ actual.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    (called actual dim D R M cmap off site record ha haw hb hk hw).packet.after =
        ShorShiftedMultiplierLoop.finalScope site ∧
      (called actual dim D R M cmap off site record ha haw hb hk hw).packet.records =
        ShorShiftedMultiplierLoop.finalRecords dim D R M cmap record := by
  have h := ShorShiftedMultiplierLoop.exits (value actual) (.var "N") dim D R M cmap
    off site record (value_fresh actual ha) (by decide) (loop_hygiene site hw)
    (inside_site_fresh "b" site (by decide) (by decide) hb)
    (inside_site_fresh "k" site (by decide) (by decide) hk)
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    change (⟨_, []⟩ : CitedCallSemantics.Scope) = _
    rw [h.1]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    exact h.2

#verify_clean exits

theorem width_formula (actual : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr)
    (ha : "b" ∉ actual.freeVars []) (haw : "w" ∉ actual.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    (called actual dim D R M cmap off site record ha haw hb hk hw).width =
      .mul (.sub (.var "bits") (.lit 0)) (recordStep dim D R M) := by
  unfold called
  rw [CertifiedPacket.call_width]
  exact ShorShiftedMultiplierLoop.width_formula (value actual) (.var "N") dim D R M cmap
    off site record (value_fresh actual ha) (by decide) (loop_hygiene site hw)
    (inside_site_fresh "b" site (by decide) (by decide) hb)
    (inside_site_fresh "k" site (by decide) (by decide) hk)

#verify_clean width_formula

theorem isExact (actual : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr)
    (ha : "b" ∉ actual.freeVars []) (haw : "w" ∉ actual.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    (called actual dim D R M cmap off site record ha haw hb hk hw).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  exact ShorShiftedMultiplierLoop.isExact (value actual) (.var "N") dim D R M cmap
    off site record (value_fresh actual ha) (by decide) (loop_hygiene site hw)
    (inside_site_fresh "b" site (by decide) (by decide) hb)
    (inside_site_fresh "k" site (by decide) (by decide) hk)

#verify_clean isExact

theorem intervals (actual : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr)
    (ha : "b" ∉ actual.freeVars []) (haw : "w" ∉ actual.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) (env : VarEnv) :
    (called actual dim D R M cmap off site record ha haw hb hk hw).packet.lo env =
        R + record.eval env [] ∧
      (called actual dim D R M cmap off site record ha haw hb hk hw).packet.hi env =
        R + record.eval env [] +
          (2868 * (GExpr.var "bits").eval env [] + 189) * (GExpr.var "bits").eval env [] := by
  have h := ShorShiftedMultiplierLoop.intervals (value actual) (.var "N") dim D R M cmap
    off site record (value_fresh actual ha) (by decide) (loop_hygiene site hw)
    (inside_site_fresh "b" site (by decide) (by decide) hb)
    (inside_site_fresh "k" site (by decide) (by decide) hk) env
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact h.1
  · unfold called
    rw [CertifiedPacket.call_upper]
    exact h.2

#verify_clean intervals

theorem error_zero (actual : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr)
    (ha : "b" ∉ actual.freeVars []) (haw : "w" ∉ actual.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) (env : VarEnv) :
    ((called actual dim D R M cmap off site record ha haw hb hk hw).packet.bounds env).error = 0 :=
  (called actual dim D R M cmap off site record ha haw hb hk hw).packet.error_zero
    (isExact actual dim D R M cmap off site record ha haw hb hk hw) env

#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplier
