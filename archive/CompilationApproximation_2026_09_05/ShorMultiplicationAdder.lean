import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarryLoops

/-! Retained adder at multiplication's actual base and live caller placement. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdder

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def args : List GExpr := [.var "bits", .lit 2, .var "__cw", .var "__anc"]

def majoritySource : Circ := .call "!ctl!majChain" args MapExpr.idM
def majorityTarget : QParamPPMAST := .call "!ctl!majChain" args MapExpr.idM
def umaSource : Circ := .call "!ctl!umaChainRev" args MapExpr.idM
def umaTarget : QParamPPMAST := .call "!ctl!umaChainRev" args MapExpr.idM

noncomputable def majority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") majoritySource majorityTarget :=
  CitedCallDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (ShorMultiplicationCarry.ascending (ShorMultiplicationCarry.standard cmap) dim D R M
      (.var "offset") (.var "bits") (.var "site") (.var "record") (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def unmajority (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      (majority dim D R M cmap).after (majority dim D R M cmap).records (.var "offset")
      umaSource umaTarget :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.callWithEntryBodies (g := ShorCarryChain.gadget .unmajority)
      (pg := ShorCarryChain.parentGadget .unmajority)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl)
      (ShorMultiplicationCarry.descending
        (ShorMultiplicationCarry.standard (majority dim D R M cmap).records.cmap) .uma
        dim D R M (.var "offset") (.var "bits")
        (majority dim D R M cmap).after.next (majority dim D R M cmap).records.base
        (by qppm_kernel_rfl))
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))

def source : Circ := .call "!ctl!adder" args MapExpr.idM
def target : QParamPPMAST := .call "!ctl!adder" args MapExpr.idM

noncomputable def draft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 25 135
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") source target :=
  CitedCallDraft.callWithEntryBodies (g := ShorAdder.gadget) (pg := ShorAdder.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (CitedCallDraft.seq (majority dim D R M cmap) (unmajority dim D R M cmap))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem actual_adder_pin :
    ShorModAdd.adderSource.substE
      (ShorModAdd.caller.params.zip ShorMultiplication.addArgs) = source := by
  qppm_kernel_rfl

def parameters (bits control scratch offset site record : Nat) : VarEnv :=
  [("bits", bits), ("__cw", control), ("__anc", scratch),
    ("offset", offset), ("site", site), ("record", record)]

theorem conditions (dim D R M bits control scratch offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch) (hcs : control ≠ scratch)
    (hanc : D + site + 206 * bits ≤ R)
    (hrec : R + record + 618 * bits ≤ M) (hfit : M < dim) :
    (draft dim D R M cmap).conditions (parameters bits control scratch offset site record) := by
  qppm_prepare_closed [context, parameters, args, ShorMultiplicationCarry.args,
    ShorMultiplicationCarry.cell, GExpr.subst]
  all_goals intros
  all_goals simp [context, parameters, args, ShorMultiplicationCarry.args,
    ShorMultiplicationCarry.cell, nexpr_eval, ProductionDraft.Context.cfgAt,
    ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart] at *
  all_goals omega

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    ((draft dim D R M cmap).bounds env).error = 0 :=
  (draft dim D R M cmap).error_zero (by qppm_kernel_rfl) env

#verify_clean majority
#verify_clean unmajority
#verify_clean draft
#verify_clean actual_adder_pin
#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdder
