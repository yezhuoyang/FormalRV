import FormalRV.QParamSpecPPM.BoundContract

/-! One strict binding owner for the canonical GE2021 artifact. The file and definition
    environment are parsed and reflected once; all selections below require their actual row.
    These declarations bind obligations and bodies. They do not assert their correctness. -/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace FormalRV.Audit.GidneyEkera2021.QppmBindings

open FormalRV.QParamSpecPPM.BoundContract

qppm_authored_contracts_def bundle from
  "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"

def defs := bundle.defs

def file := bundle.file

def program : AuthoredContract := bundle.get .program (by decide)

def cosetPrepFromZero : AuthoredContract :=
  bundle.get (.gadget "cosetPrepFromZero") (by decide)

def mulAccConst : AuthoredContract :=
  bundle.get (.gadget "mulAccConst") (by decide)

def mulAccConstLow : AuthoredContract :=
  bundle.get (.gadget "mulAccConstLow") (by decide)

def mulFromLowConst : AuthoredContract :=
  bundle.get (.gadget "mulFromLowConst") (by decide)

def ctrlAddConst : AuthoredContract :=
  bundle.get (.gadget "ctrlAddConst") (by decide)

def addConstInto : AuthoredContract :=
  bundle.get (.gadget "addConstInto") (by decide)

def cPrepMasked : AuthoredContract :=
  bundle.get (.gadget "cPrepMasked") (by decide)

def cPrepConst : AuthoredContract :=
  bundle.get (.gadget "cPrepConst") (by decide)

def cxCascade : AuthoredContract :=
  bundle.get (.gadget "cxCascade") (by decide)

def accYSwapG : AuthoredContract :=
  bundle.get (.gadget "accYSwapG") (by decide)

def relocAdder : AuthoredContract :=
  bundle.get (.gadget "relocAdder") (by decide)

def relocMajChain : AuthoredContract :=
  bundle.get (.gadget "relocMajChain") (by decide)

def relocUmaChainRev : AuthoredContract :=
  bundle.get (.gadget "relocUmaChainRev") (by decide)

def cuccaroMAJ : AuthoredContract :=
  bundle.get (.gadget "cuccaroMAJ") (by decide)

def cuccaroUMA : AuthoredContract :=
  bundle.get (.gadget "cuccaroUMA") (by decide)

def hadamards : AuthoredContract :=
  bundle.get (.gadget "hadamards") (by decide)

def gModExpIdealLoaded : AuthoredContract :=
  bundle.get (.gadget "gModExpIdealLoaded") (by decide)

def gMultiplicationRwLoaded : AuthoredContract :=
  bundle.get (.gadget "gMultiplicationRwLoaded") (by decide)

def gMultiplyAddRwLoaded : AuthoredContract :=
  bundle.get (.gadget "gMultiplyAddRwLoaded") (by decide)

def gLaRwAtLoaded : AuthoredContract :=
  bundle.get (.gadget "gLaRwAtLoaded") (by decide)

def copyWindowTo : AuthoredContract :=
  bundle.get (.gadget "copyWindowTo") (by decide)

def gLaRunwayAt : AuthoredContract :=
  bundle.get (.gadget "gLaRunwayAt") (by decide)

def gRunwayAdd : AuthoredContract :=
  bundle.get (.gadget "gRunwayAdd") (by decide)

def unaryQROMSegCoh : AuthoredContract :=
  bundle.get (.gadget "unaryQROMSegCoh") (by decide)

def ge2021UnlookPhaseup : AuthoredContract :=
  bundle.get (.gadget "ge2021UnlookPhaseup") (by decide)

def ge2021Unlookup : AuthoredContract :=
  bundle.get (.gadget "ge2021Unlookup") (by decide)

def powerProduct : AuthoredContract :=
  bundle.get (.gadget "powerProduct") (by decide)

def powerProductRelease : AuthoredContract :=
  bundle.get (.gadget "powerProductRelease") (by decide)

def maskedPhaseParity : AuthoredContract :=
  bundle.get (.gadget "maskedPhaseParity") (by decide)

def gIdealIQFT : AuthoredContract :=
  bundle.get (.gadget "gIdealIQFT") (by decide)

def gIdealIQFTRead : AuthoredContract :=
  bundle.get (.gadget "gIdealIQFTRead") (by decide)

def gExpAllMeasure : AuthoredContract :=
  bundle.get (.gadget "gExpAllMeasure") (by decide)

def readout : AuthoredContract :=
  bundle.get (.gadget "readout") (by decide)

theorem contract_count : bundle.contracts.length = 34 := rfl

theorem program_selection : program.selection = .program := rfl

theorem program_uses_shared_definitions : program.defs = defs := rfl

/-- Every selected body and formal parameter list is that of its actual parsed declaration. -/
theorem all_body_bindings :
    bundle.contracts.map (fun c ↦ (c.selection, c.body, c.params)) =
      file.gadgets.map (fun g ↦ (Selection.gadget g.name, g.body, g.params)) ++
        [(Selection.program, file.prog, file.params)] := rfl

theorem selected_body_declared (selection : Selection)
    (present : (bundle.select? selection).isSome) :
    (selection, (bundle.get selection present).body, (bundle.get selection present).params) ∈
      file.gadgets.map (fun g ↦ (Selection.gadget g.name, g.body, g.params)) ++
        [(Selection.program, file.prog, file.params)] := by
  rw [← all_body_bindings]
  refine List.mem_map.mpr ⟨_, bundle.get_mem selection present, ?_⟩
  simp only [Bundle.get_selection]

#verify_clean contract_count
#verify_clean program_selection
#verify_clean program_uses_shared_definitions
#verify_clean all_body_bindings
#verify_clean selected_body_declared

end FormalRV.Audit.GidneyEkera2021.QppmBindings
