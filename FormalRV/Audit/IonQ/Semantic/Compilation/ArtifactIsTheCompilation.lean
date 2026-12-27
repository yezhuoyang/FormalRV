import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P0
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P1
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P2
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P3
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P4
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P5
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P6
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactPins.P7

/-!
# `IonQ.qppm` is the pass chain's compilation of the inlined `IonQ.prog`

The OCaml driver `prepare_mapped_qppm --ccx-open` writes the artifact: progc's front end with one
added step, the source normalisation of the non-affine placements (`Map_inline`, mirrored and
proved sound in `Inlined`), then the verified pass chain.  Checked by the kernel
(`qppm_kernel_rfl`, no `native_decide`): the artifact's gadget bodies and its program body are the
chain's output on the inlined source with the plain-CCZ Toffoli form and its open windows
(`compileKW false .plainOpen`, S-CCX and S-CCX-open): each Toffoli consumes one regular `|CCZ>`
state, as the paper's factory supplies (arXiv:2609.05625v1, "Eastinthillation" factory: plain
`CCZ` states).  No Toffoli is decomposed into seven `T` gates.

The library has 80 gadgets and 1.9 MB of output.  Two things differ from the other audits' module
of this name, for size only:
* the artifact is bound for the kernel and not compiled (`Artifact`, `qppm_file_def_kernel`);
* the library is checked one gadget at a time (`ArtifactPins`, `pin_0` to `pin_79`) and put
  together by `compileGadgetsW_of_compiledAt`: the check of all bodies at once exceeds a worker's
  memory.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

/-- **Every gadget of the artifact is the compilation of the inlined source gadget of the same
name** by the rule-based pass chain with the plain-CCZ form (`compileGadgetsW false .plainOpen`). -/
theorem gadgets_are_the_compilation :
    compileGadgetsW false .plainOpen iqInlinedGadgets = some iqArtifact.gadgets := by
  refine compileGadgetsW_of_compiledAt false .plainOpen _ _
    (inlined_gadget_count.trans artifact_gadget_count.symm) ?_
  intro i hi
  rw [inlined_gadget_count] at hi
  match i, hi with
  | 0, _ => exact pin_0
  | 1, _ => exact pin_1
  | 2, _ => exact pin_2
  | 3, _ => exact pin_3
  | 4, _ => exact pin_4
  | 5, _ => exact pin_5
  | 6, _ => exact pin_6
  | 7, _ => exact pin_7
  | 8, _ => exact pin_8
  | 9, _ => exact pin_9
  | 10, _ => exact pin_10
  | 11, _ => exact pin_11
  | 12, _ => exact pin_12
  | 13, _ => exact pin_13
  | 14, _ => exact pin_14
  | 15, _ => exact pin_15
  | 16, _ => exact pin_16
  | 17, _ => exact pin_17
  | 18, _ => exact pin_18
  | 19, _ => exact pin_19
  | 20, _ => exact pin_20
  | 21, _ => exact pin_21
  | 22, _ => exact pin_22
  | 23, _ => exact pin_23
  | 24, _ => exact pin_24
  | 25, _ => exact pin_25
  | 26, _ => exact pin_26
  | 27, _ => exact pin_27
  | 28, _ => exact pin_28
  | 29, _ => exact pin_29
  | 30, _ => exact pin_30
  | 31, _ => exact pin_31
  | 32, _ => exact pin_32
  | 33, _ => exact pin_33
  | 34, _ => exact pin_34
  | 35, _ => exact pin_35
  | 36, _ => exact pin_36
  | 37, _ => exact pin_37
  | 38, _ => exact pin_38
  | 39, _ => exact pin_39
  | 40, _ => exact pin_40
  | 41, _ => exact pin_41
  | 42, _ => exact pin_42
  | 43, _ => exact pin_43
  | 44, _ => exact pin_44
  | 45, _ => exact pin_45
  | 46, _ => exact pin_46
  | 47, _ => exact pin_47
  | 48, _ => exact pin_48
  | 49, _ => exact pin_49
  | 50, _ => exact pin_50
  | 51, _ => exact pin_51
  | 52, _ => exact pin_52
  | 53, _ => exact pin_53
  | 54, _ => exact pin_54
  | 55, _ => exact pin_55
  | 56, _ => exact pin_56
  | 57, _ => exact pin_57
  | 58, _ => exact pin_58
  | 59, _ => exact pin_59
  | 60, _ => exact pin_60
  | 61, _ => exact pin_61
  | 62, _ => exact pin_62
  | 63, _ => exact pin_63
  | 64, _ => exact pin_64
  | 65, _ => exact pin_65
  | 66, _ => exact pin_66
  | 67, _ => exact pin_67
  | 68, _ => exact pin_68
  | 69, _ => exact pin_69
  | 70, _ => exact pin_70
  | 71, _ => exact pin_71
  | 72, _ => exact pin_72
  | 73, _ => exact pin_73
  | 74, _ => exact pin_74
  | 75, _ => exact pin_75
  | 76, _ => exact pin_76
  | 77, _ => exact pin_77
  | 78, _ => exact pin_78
  | 79, _ => exact pin_79
  | n + 80, h => exact absurd h (by omega)

/-- **The artifact's program body is the compilation of the inlined program.** -/
theorem program_is_the_compilation :
    (compileKW false .plainOpen iqInlinedProgram).map printed = some iqArtifact.prog := by
  qppm_kernel_rfl

#verify_clean gadgets_are_the_compilation
#verify_clean program_is_the_compilation

end FormalRV.Audit.IonQ.Compilation
