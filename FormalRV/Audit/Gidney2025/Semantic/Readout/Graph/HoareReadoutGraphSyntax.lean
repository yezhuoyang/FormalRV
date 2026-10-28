import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg

/-!
# The parsed `mxDescending` readout row

This module parses the coherent readout row of `mxDescending` from `Gidney2025.prog` as `row`, and the basis
row it strengthens, from `FormalRV/Examples/GidneyReadoutHistory/before_graph.prog`, as `oldRow`. It pins
the row's binders (`binders`), its guard as the old guard plus `top ≤ cb` (`guard`), its `assumes`,
`ensures`, `given` and `outcomes` clauses (`input`, `output`, `condition`, `outcome`), its resource line
(`resources`), and the gadget's parsed body (`actual_body`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphSourceCheck

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

qparmspec_def row from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "mxDescending"

qparmspec_def oldRow from
  "FormalRV/Examples/GidneyReadoutHistory/before_graph.prog"
  for "mxDescending"

prog_env gadgets from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"

def bound : SExpr := .pow (.lit 2) (.var "W")
def clean : SExpr := .app "mxClean"
  [.var "W", .var "base", .var "stride", .var "cb", .var "z"]
def data : SExpr := .app "mxPut"
  [.var "W", .var "base", .var "stride", .amp "β" (.var "z")]
def record : SExpr := .app "mxPut" [.var "W", .var "cb", .lit 1, .var "mr"]
def sign : SExpr := .app "mxSign" [.var "W", .var "mr", .amp "β" (.var "z")]
def fullBand : Band := .range .q (.lit 0) (.var "dim")
def recordBand : Band := .range .c (.sub (.var "cb") (.var "top"))
  (.sub (.add (.var "cb") (.var "W")) (.var "top"))

theorem binders : row.binders = [("mr", some bound), ("α", none), ("β", none)] := rfl

def strideGuard : SProp' := .cmp .lt (.lit 0) (.var "stride")
def dataGuard : SProp' := .allLt "k" (.var "W")
  (.cmp .lt (.add (.var "base") (.mul (.var "stride") (.var "k"))) (.var "dim"))
def recordGuard : SProp' := .cmp .le (.add (.var "cb") (.var "W")) (.var "dim")
def separatedGuard : SProp' := .allLt "i" (.var "W") (.allLt "j" (.var "W")
  (.cmp .ne (.add (.var "base") (.mul (.var "stride") (.var "i")))
    (.add (.var "cb") (.var "j"))))
def originGuard : SProp' := .cmp .le (.var "top") (.var "cb")

theorem old_guard : oldRow.requires =
    .and strideGuard (.and dataGuard (.and recordGuard separatedGuard)) := rfl

theorem new_guard : row.requires =
    .and strideGuard (.and dataGuard (.and recordGuard (.and separatedGuard originGuard))) := rfl

theorem guard (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SProp'.holds de fuel c row.requires ↔ SProp'.holds de fuel c oldRow.requires ∧
      SProp'.holds de fuel c (.cmp .le (.var "top") (.var "cb")) := by
  rw [new_guard, old_guard]
  simp only [SProp'.holds, originGuard, and_assoc]

def inputKet : Ket := .sum "z" (.pow (.lit 2) (.var "dim"))
  (.smul (.mul (.amp "α" (.var "z")) clean)
    (.w (.ketE (.add (.var "z") data) fullBand)))

def outputKet : Ket := .sum "z" (.pow (.lit 2) (.var "dim"))
  (.smul (.div (.mul (.mul (.amp "α" (.var "z")) clean) sign) (.sqrt bound))
    (.w (.ketE (.add (.var "z") record) fullBand)))

theorem input : row.assumes = some { ket := inputKet } := rfl

theorem output : row.ensures = some { ket := outputKet } := rfl

theorem condition : row.given = some (recordBand, .var "mr") := rfl

theorem outcome : row.outcomes = .prCmp recordBand (.var "mr") .eq (.div (.lit 1) bound) :=
  rfl

theorem resources : row.resource = [(.toffoli, .lit 0), (.t, .lit 0), (.rot, .lit 0),
    (.meas, .var "W"), (.clifford, .mul (.lit 2) (.var "W")),
    (.ops, .mul (.lit 3) (.var "W")), (.qubits, .var "W")] := rfl

def dataWire : GExpr := .add (.var "base") (.mul (.var "stride") (.var "k"))
def recordWire : GExpr := .add (.var "cb") (.var "k")
def body : Circ := .forRange "k" (.lit 0) (.var "W")
  (.seq (.H dataWire) (.seq (.measure dataWire recordWire) (.cif recordWire (.X dataWire))))

theorem actual_body : ∃ d : GadgetDef, GadgetEnv.find gadgets row.unit = some d ∧
    d.params = ["W", "base", "stride", "cb"] ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩

#print axioms binders
#print axioms guard
#print axioms old_guard
#print axioms new_guard
#print axioms input
#print axioms output
#print axioms condition
#print axioms outcome
#print axioms resources
#print axioms actual_body

end ReadoutGraphSourceCheck

end FormalRV.Audit.Gidney2025
