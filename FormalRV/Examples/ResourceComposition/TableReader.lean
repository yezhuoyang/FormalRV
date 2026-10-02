import FormalRV.QParamSys.FromSys
import FormalRV.QParamSys.TableMaxRoundTrip

/-! Actual native lowering of Table.qppm, using Cuccaro's authored machine only as
a reader fixture. The opaque rotation and unbound system tables have no physical
resource certificate here. The existing TableFile theorem certifies QEC resources. -/
namespace FormalRV.Examples.ResourceComposition.TableReader
open FormalRV.QParamSys FormalRV.System.SysProg FormalRV.QEC.Parametric

sys_def emitted from "FormalRV/Examples/ResourceComposition/TableReader.sysprog"
#sys_roundtrip "FormalRV/Examples/ResourceComposition/TableReader.sysprog"

def capacity : IdxExpr :=
  .mul (.var "n") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))

theorem header_preserved :
    emitted.totals = some ⟨.lit 9, .lit 0, capacity, capacity⟩ := by decide +kernel

theorem rotation_preserved :
    (Parser.opsOf emitted.body).map SysOp.kind =
      [.ppmRotate (.var "i") (.arr "tSynth" (.var "i")) (.lit 3)
        (.mul (.arr "tSynth" (.var "i")) (.lit 24))] := by decide +kernel

theorem loop_preserved : Parser.countLoopsOf emitted.body = 1 := by decide +kernel

#verify_clean header_preserved
#verify_clean rotation_preserved
#verify_clean loop_preserved
end FormalRV.Examples.ResourceComposition.TableReader
