import FormalRV.QEC.LatticeSurgery.SurgeryDemoMerge
import FormalRV.QEC.LatticeSurgery.SurgeryCorrect
import FormalRV.QEC.LogicalFinder

/-!
# Verified surface-code lattice-surgery CNOT and CCX magic injection

This module builds Z-type surgery gadgets on the surface code as X-type gadgets on the CSS dual code
(`surface3x2_dual`, `surface3x3_dual`), so the same `verify_surgery_gadget` checks them. It verifies
the joint Z̄₁Z̄₂ merge `surface3_zz_merge`, the CNOT schedule `surface3_cnot` (the ZZ-merge followed
by the XX-merge of `SurgeryDemoMerge`), and the joint Z̄₁Z̄₂Z̄₃ merge `surface3_zzz_merge`, which is
the measurement step of the CCX magic injection `surface3_ccx_injection`;
`cnot_and_ccx_injection_verified` combines them. The logical CCZ magic state at the injection port
is an assumed input, not a verified preparation.
-/

namespace FormalRV.LatticeSurgery.SurgeryDemoCNOT

open FormalRV.Framework
open FormalRV.Framework.LDPC
open FormalRV.QEC.LogicalFinder
open FormalRV.LatticeSurgery.SurgeryDemoMerge

/-! ## §1. CSS-dual codes (X- and Z-checks swapped) -/

/-- CSS dual of surface3 ⊕ surface3: measuring X̄ of this = measuring Z̄ of the original. -/
def surface3x2_dual : Framework.QECCode :=
  { n := 26, k := 2, d := 3, hx := surface3x2_qec.hz, hz := surface3x2_qec.hx }

/-- CSS dual of the three-patch code. -/
def surface3x3_dual : Framework.QECCode :=
  { n := 39, k := 3, d := 3, hx := surface3x3_qec.hz, hz := surface3x3_qec.hx }

/-- surface3 logical Z̄ support {0,3,6} (Z₀Z₃Z₆), length 13. -/
def supp036 : BoolVec :=
  [true, false, false, true, false, false, true, false, false, false, false, false, false]

def supp_Z1Z2 : BoolVec := supp036 ++ supp036
def supp_Z1Z2Z3 : BoolVec := supp036 ++ supp036 ++ supp036

/-! ## §2. The ZZ-merge (joint Z̄₁Z̄₂) — the CNOT's Z-merge -/

/-- **The ZZ-merge** of a lattice-surgery CNOT: measure the joint logical Z̄₁Z̄₂, built as an
    X-surgery on the CSS-dual code — discharged by the same `verify_surgery_gadget`. -/
def surface3_zz_merge : SurgeryGadget :=
  { data_code          := surface3x2_dual
    ancilla_n          := 1
    ancilla_hx         := [[true], [true]]
    ancilla_hz         := []
    conn_x             := [supp_Z1Z2, zero_vec 26]
    conn_z             := surface3x2_dual.hz.map (fun _ => [false])
    tau_s              := 2
    target_pauli       := supp_Z1Z2 ++ [false]
    span_witness       := (List.replicate surface3x2_dual.hx.length false) ++ [true, true]
    merged_qldpc_bound := 8 }

theorem surface3_zz_merge_verifies :
    SurgeryGadget.verify_surgery_gadget surface3_zz_merge = true := by decide

/-- Z̄₁Z̄₂ is a genuine joint logical Z: commutes with every X-check, outside the Z-rowspace. -/
theorem surface3_zz_merge_target_is_logical :
    (surface3x2_qec.hx.all (fun r => ! gf2dot r supp_Z1Z2)
      && ! inRowspace surface3x2_qec.hz supp_Z1Z2) = true := by decide

/-! ## §3. The full lattice-surgery CNOT = [ZZ-merge, XX-merge], both verified -/

/-- The CNOT schedule: a `ZZ`-merge (control–ancilla) then an `XX`-merge (ancilla–target).
    `surface3_xx_merge` (from `SurgeryDemoMerge`) is reused as the X-merge. -/
def surface3_cnot : List SurgeryGadget := [surface3_zz_merge, surface3_xx_merge]

/-- **The full lattice-surgery CNOT is verified**: every merge in its schedule passes the
    framework's structural verifier — a `decide`-checked, axiom-clean CNOT. -/
theorem surface3_cnot_verifies :
    SurgeryGadget.verify_surgery_schedule surface3_cnot = true := by decide

/-! ## §4. The ZZZ-merge (joint Z̄₁Z̄₂Z̄₃) -/

/-- **The joint Z̄₁Z̄₂Z̄₃ measurement** — the `measure ZZZ` of a CCX magic injection. -/
def surface3_zzz_merge : SurgeryGadget :=
  { data_code          := surface3x3_dual
    ancilla_n          := 1
    ancilla_hx         := [[true], [true]]
    ancilla_hz         := []
    conn_x             := [supp_Z1Z2Z3, zero_vec 39]
    conn_z             := surface3x3_dual.hz.map (fun _ => [false])
    tau_s              := 2
    target_pauli       := supp_Z1Z2Z3 ++ [false]
    span_witness       := (List.replicate surface3x3_dual.hx.length false) ++ [true, true]
    merged_qldpc_bound := 12 }

theorem surface3_zzz_merge_verifies :
    SurgeryGadget.verify_surgery_gadget surface3_zzz_merge = true := by decide +kernel

/-! ## §5. CCX (Toffoli) magic injection — assuming a logical magic state at a port

    Model: a logical |C̄CZ̄⟩ (equivalently four |T̄⟩) is assumed present at the port patch.
    The injection is the verified joint Z̄Z̄Z̄ measurement (`surface3_zzz_merge`) coupling the
    data to the port — the `measure ZZZ` step of the PPM-level CCX lowering
    `compileArithmeticGateToPPM (CCX a b t) = [useMagicT t, measurePauliKind Z [a,b,t],
    applyFrameUpdate t]` — followed by the outcome-controlled Pauli (X-frame) correction.
    The teleportation identity it realises (given the magic state) is
    `PPM.CCZGadgetTeleport.ccz_teleport_outcome_000`; the port's magic state is an assumed
    input, not verified-prepared. -/
def surface3_ccx_injection : List SurgeryGadget := [surface3_zzz_merge]

/-- **The CCX magic-injection measurement is verified** (the joint ZZZ port-merge passes the
    framework verifier), given the assumed logical magic state at the port. -/
theorem surface3_ccx_injection_verifies :
    SurgeryGadget.verify_surgery_schedule surface3_ccx_injection = true := by decide +kernel

/-! ## §6. Headline -/

/-- **Both a full lattice-surgery CNOT and a CCX magic injection are verified in the same
    framework** (`verify_surgery_schedule`). -/
theorem cnot_and_ccx_injection_verified :
    SurgeryGadget.verify_surgery_schedule surface3_cnot = true
    ∧ SurgeryGadget.verify_surgery_schedule surface3_ccx_injection = true :=
  ⟨surface3_cnot_verifies, surface3_ccx_injection_verifies⟩

end FormalRV.LatticeSurgery.SurgeryDemoCNOT
