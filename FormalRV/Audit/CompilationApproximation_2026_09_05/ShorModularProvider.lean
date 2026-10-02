import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularContracts
import FormalRV.QParamSpecPPM.CitedBodyCatalog

/-! The existing modular-adder packet is an actual production callee-provider entry.
This registers the checked formal-argument instance; it does not assert operand transport. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularProvider

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open CitedBodyCatalog

attribute [local irreducible] ShorModular.draft ShorModular.source ShorModular.target
  ShorModAdd.caller ShorModAdd.targetCaller

def key : Key :=
  ⟨30, 141, .lit 0, .lit 0, [], .lit 0, ShorModular.source, ShorModular.target⟩

def wanted : Key := request 30 141 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
  ShorModAdd.caller ShorModAdd.targetCaller ShorModular.parentArgs

theorem key_pin : key = wanted := by
  unfold key wanted request
  rw [← ShorModular.source_body_pin, ← ShorModular.target_body_pin]

noncomputable def entry (dim D R M : Nat) : Entry (context dim D R M) :=
  ⟨key, ShorModular.draft dim D R M⟩

noncomputable def body (dim D R M : Nat) : Certificate (context dim D R M) wanted :=
  rekey key_pin (entry dim D R M).certificate

noncomputable def provider (dim D R M : Nat) :
    CitedPacketFrontend.Bodies (context dim D R M) :=
  catalog (context dim D R M) [entry dim D R M]

theorem supplies (dim D R M : Nat) :
    provider dim D R M 30 141 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      ShorModAdd.caller ShorModAdd.targetCaller ShorModular.parentArgs =
        some (body dim D R M) := by
  change lookup (context dim D R M) wanted [entry dim D R M] = _
  simp only [lookup, entry, dif_pos key_pin, body]

theorem source_lookup (dim D R M : Nat) :
    (context dim D R M).gs.find "!ctl!cAddModN" = some ShorModAdd.caller := by
  qppm_kernel_rfl

theorem target_lookup (dim D R M : Nat) :
    (context dim D R M).pgs.find? (fun g ↦ g.name == "!ctl!cAddModN") =
      some ShorModAdd.targetCaller := by
  qppm_kernel_rfl

noncomputable def selected (dim D R M : Nat) :
    CitedPacketDraft.Draft (context dim D R M) 31 142
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) ShorModular.parentSource ShorModular.parentTarget :=
  CitedPacketDraft.call (source_lookup dim D R M) (target_lookup dim D R M)
    (body dim D R M)

theorem frontend_selects (dim D R M : Nat) :
    CitedPacketFrontend.cite (context dim D R M) (provider dim D R M) 30 141
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) "!ctl!cAddModN" ShorModular.parentArgs =
        some (selected dim D R M) :=
  CitedPacketFrontend.cite_of_body (ctx := context dim D R M) (bodies := provider dim D R M)
    (sf := 30) (tf := 141) (s0 := ⟨.lit 0, []⟩) (r0 := ⟨.lit 0, []⟩) (off := .lit 0)
    (args := ShorModular.parentArgs) (source_lookup dim D R M) (target_lookup dim D R M)
    (body dim D R M) (supplies dim D R M)

theorem frontend_builds (dim D R M : Nat) :
    CitedPacketFrontend.build (context dim D R M) (provider dim D R M) 31 142
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) ShorModular.parentSource ShorModular.parentTarget =
        some (selected dim D R M) := by
  simpa only [ShorModular.parentSource, ShorModular.parentTarget,
    CitedPacketFrontend.build_call] using frontend_selects dim D R M

theorem conditions_preserved (dim D R M : Nat) (env : VarEnv) :
    (selected dim D R M).conditions env = (ShorModular.called dim D R M).conditions env :=
  rfl

theorem bounds_preserved (dim D R M : Nat) (env : VarEnv) :
    (selected dim D R M).bounds env = (ShorModular.called dim D R M).bounds env := rfl

theorem incompatible_entry_refused (dim D R M sf tf : Nat)
    (s0 : CitedCallSemantics.Scope) (r0 : ContextualAllocation.Cursor) (off : GExpr)
    (g : GadgetDef) (pg : PPMGadget) (args : List GExpr)
    (different : sf ≠ 30 ∨ tf ≠ 141 ∨ s0.next ≠ .lit 0 ∨ r0.base ≠ .lit 0 ∨
      r0.cmap ≠ [] ∨ off ≠ .lit 0) :
    provider dim D R M sf tf s0 r0 off g pg args = none := by
  apply lookup_miss
  intro candidate member equal
  have hc : candidate = entry dim D R M := List.mem_singleton.mp member
  subst candidate
  rcases different with h | h | h | h | h | h
  · exact h (congrArg Key.sourceFuel equal).symm
  · exact h (congrArg Key.targetFuel equal).symm
  · exact h (congrArg Key.site equal).symm
  · exact h (congrArg Key.record equal).symm
  · exact h (congrArg Key.recordNames equal).symm
  · exact h (congrArg Key.offset equal).symm

#verify_clean key_pin
#verify_clean entry
#verify_clean body
#verify_clean supplies
#verify_clean source_lookup
#verify_clean target_lookup
#verify_clean selected
#verify_clean frontend_selects
#verify_clean frontend_builds
#verify_clean conditions_preserved
#verify_clean bounds_preserved
#verify_clean incompatible_entry_refused

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModularProvider
