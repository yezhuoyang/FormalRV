import FormalRV.Examples.EncoderPhase.ParallelGadgetOrdering
import FormalRV.Examples.EncoderPhase.ParallelReadout

/-! Operand, record, reader and large-address controls for automatic native ordering. -/
namespace FormalRV.Examples.EncoderPhase.NativeOrderingControls

set_option autoImplicit false

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemNativeIdentity SystemNativePairs ParallelGadgetOrdering

def leftCases : List (Identity 6) :=
  [.single 0 .h, .single 0 .s, .single 0 .sdg, .single 0 .x,
    .cnot 0 1, .cnot 1 0, .prepare [0, 1], .retire [0, 1], .measure 2 .m 0, .service]

def rightCases : List (Identity 6) :=
  [.single 3 .h, .single 3 .s, .single 3 .sdg, .single 3 .x,
    .cnot 3 4, .cnot 4 3, .prepare [3, 4], .retire [3, 4], .measure 5 .m 1, .service]

theorem all_native_pairs : leftCases.all (fun a ↦ rightCases.all (check a)) = true := by
  decide +kernel

theorem collisions_rejected :
    check (.cnot (0 : Fin 6) 1) (.cnot 0 2) = false ∧
    check (.prepare [(0 : Fin 6), 1]) (.single 1 .h) = false ∧
    check (.measure (0 : Fin 6) .m 0) (.measure 1 .m 0) = false ∧
    check (.cnot (0 : Fin 6) 0) .service = false ∧
    check (.single (0 : Fin 6) .s) (.single 0 .s) = false := by decide +kernel

def unsupported : SysOp := {raw.get ⟨1, by decide +kernel⟩ with kind := .gate1q 3}

theorem unsupported_rejected :
    SystemNativeOrdering.audit placement program.env [unsupported] = false := by decide +kernel

theorem wrong_addresses_rejected :
    SystemNativeOrdering.tied space program.env (raw.get ⟨1, by decide +kernel⟩)
      (.single ⟨5, by decide +kernel⟩ .h) = false ∧
    SystemNativeOrdering.tied space program.env (raw.get ⟨10, by decide +kernel⟩)
      (.measure ⟨4, by decide +kernel⟩ .m 1) = false := by decide +kernel

theorem readout_checked : SystemNativeOrdering.audit ParallelReadout.placement
    ParallelReadout.program.env ParallelReadout.raw = true := by decide +kernel

theorem large_address_check :
    check (.prepare [(100000 : Fin 100004), 100001]) (.cnot 100002 100003) = true ∧
    check (.prepare [(100000 : Fin 100004), 100001]) (.cnot 100001 100003) = false := by
  decide +kernel

def wideSpace : SystemPhysicalArena.Space := ⟨100004, 0⟩
def wideArena : SystemEncoder.Block 100002 := ⟨.anc, 0⟩
def widePlacement := (SystemPhysicalArena.certify wideSpace wideArena).get (by decide +kernel)
def sparseOp : SysOp :=
  { kind := .gate1q 0, qubits := [Site.ancAt (.lit 100003)], startAt := ⟨.lit 0, .ns⟩ }

theorem large_reader_check :
    SystemNativeOrdering.audit widePlacement (fun _ ↦ 0) [sparseOp] = true := by decide +kernel

#verify_clean all_native_pairs
#verify_clean collisions_rejected
#verify_clean unsupported_rejected
#verify_clean wrong_addresses_rejected
#verify_clean readout_checked
#verify_clean large_address_check
#verify_clean large_reader_check

end FormalRV.Examples.EncoderPhase.NativeOrderingControls
