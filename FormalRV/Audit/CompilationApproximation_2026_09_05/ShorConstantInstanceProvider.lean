import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceCall

/-! Register checked symbolic constant-preparation bodies at their actual caller state. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

attribute [local irreducible] loop

noncomputable def provider (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  CitedBodyCatalog.catalog (context dim D R M)
    [entry cap op dim D R M off site record hygiene]

theorem provider_supplies (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) :
    provider cap op dim D R M off site record hygiene (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (ShorControlledPrep.gadget .constant)
      (ShorControlledPrep.targetGadget .constant) (args op) =
        some (CitedBodyCatalog.rekey (key_pin cap op off site record h hs)
          (entry cap op dim D R M off site record hygiene).certificate) := by
  change CitedBodyCatalog.lookup _ _ [_] = _
  rw [CitedBodyCatalog.lookup]
  dsimp only [entry]
  rw [dif_pos (key_pin cap op off site record h hs)]

theorem frontend_builds (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) :
    CitedPacketFrontend.build (context dim D R M)
      (provider cap op dim D R M off site record hygiene) (cap.sf + 3) (cap.tf + 3)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      (.call "!ctl!prepConst" (args op) MapExpr.idM)
      (.call "!ctl!prepConst" (args op) MapExpr.idM) =
        some (called cap op dim D R M off site record hygiene h hs) := by
  rw [CitedPacketFrontend.build_call]
  exact CitedPacketFrontend.cite_of_body (ctx := context dim D R M)
    (bodies := provider cap op dim D R M off site record hygiene)
    (sf := cap.sf + 2) (tf := cap.tf + 2) (s0 := ⟨site, []⟩)
    (r0 := ⟨record, cap.cmap⟩) (off := off) (args := args op)
    (ShorControlledPrep.source_lookup .constant) (ShorControlledPrep.target_lookup .constant)
    _ (provider_supplies cap op dim D R M off site record hygiene h hs)

#verify_clean provider
#verify_clean provider_supplies
#verify_clean frontend_builds

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
