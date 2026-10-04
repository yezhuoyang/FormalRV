import FormalRV.QParamSpecSys.Commands.GadgetSourceReuse

/-! The reuse gate must reject changes to boundaries, timing, operands, records and control
structure. These small kernel checks exercise source identity, not resource admission. -/
namespace FormalRV.QParamSpecSys.GadgetSourceReuseTests
open FormalRV.System.SysProg FormalRV.QParamSys.Parser GadgetSourceReuse
set_option autoImplicit false

def op : SysOp :=
  {kind := .gate1q 0, qubits := [Site.dataAt (.var "base")], startAt := ⟨.lit 7, .ns⟩}

def gadget : SysGadget :=
  {name := "leaf", formals := ["base"], span := ⟨.lit 50, .ns⟩,
    body := .forRange "i" (.lit 0) (.lit 2) ⟨.lit 10, .ns⟩ (.op op),
    totals := some ⟨.lit 2, .lit 0, .lit 0, .lit 0⟩}

def file : SysFile :=
  {header := {}, params := [], witness := [], gadgets := [gadget], body := .skip}

def changeOp (value : SysOp) : SysGadget :=
  {gadget with body := .forRange "i" (.lit 0) (.lit 2) ⟨.lit 10, .ns⟩ (.op value)}

def changed : List SysGadget :=
  [{gadget with name := "other"},
   {gadget with formals := ["different"]},
   {gadget with span := ⟨.lit 49, .ns⟩},
   {gadget with span := ⟨.lit 50, .us⟩},
   {gadget with totals := none},
   {gadget with totals := some ⟨.lit 3, .lit 0, .lit 0, .lit 0⟩},
   {gadget with body := .forRange "i" (.lit 0) (.lit 3) ⟨.lit 10, .ns⟩ (.op op)},
   {gadget with body := .forRange "i" (.lit 0) (.lit 2) ⟨.lit 11, .ns⟩ (.op op)},
   changeOp {op with kind := .gate1q 1},
   changeOp {op with qubits := [Site.ancAt (.var "base")]},
   changeOp {op with startAt := ⟨.lit 8, .ns⟩},
   changeOp {op with adaptive := true},
   changeOp {op with writes := [⟨.lit 0, .lit 0, .syndrome⟩]},
   changeOp {op with reads := [⟨.lit 0, .lit 0, .syndrome⟩]},
   changeOp {op with consumes := op.qubits},
   changeOp {op with work := [Site.ancAt (.lit 0)]},
   {gadget with body := .guard [⟨.lit 0, .lit 0, .syndrome⟩] gadget.body},
   {gadget with body := .call "child" [.var "base"] ⟨.lit 0, .ns⟩},
   {gadget with body := .skip}]

theorem unchanged : agrees file [gadget] = true := by decide +kernel

theorem mutations_rejected : changed.all (fun candidate ↦ !agrees file [candidate]) = true := by
  decide +kernel

theorem empty_rejected : agrees file [] = false := by decide +kernel

theorem missing_rejected : agrees {file with gadgets := []} [gadget] = false := by
  decide +kernel

theorem shadowed_rejected :
    agrees {file with gadgets := {gadget with span := ⟨.lit 49, .ns⟩} :: [gadget]}
      [gadget] = false := by decide +kernel

#verify_clean unchanged
#verify_clean mutations_rejected
#verify_clean empty_rejected
#verify_clean missing_rejected
#verify_clean shadowed_rejected
end FormalRV.QParamSpecSys.GadgetSourceReuseTests
