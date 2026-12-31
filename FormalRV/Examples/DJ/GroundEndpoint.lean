import FormalRV.Compile.Passes.Link.Files
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# DJ at a parameter point: the artifact on disk means its source

`Link.PrintedFrom.channel`, instantiated on `DJ.prog` and `DJ.qppm` at `n = 2, a = 1`. Every hypothesis is discharged by kernel evaluation:

- the artifact's program and gadget library are the compilation of the source's;
- the source's gadget library is well formed, and no source body uses a raw shift;
- the source body is admitted to call depth 2 (run checks, measurement and record ranges,
  and the retained-record branch `when c[i]`);
- the artifact's footprint is 18 ancilla sites and 54 records;
- the instantiated artifact makes no synthesis request.

The conclusion, `dj_artifact_means_source`: the artifact on disk denotes, under `groundDenote`, a
channel that no observable on the five data wires (the qubits `q[0,3)` and the records
`c[0,2)`) distinguishes from the source's, on every input clean on the used records.
The error is zero because DJ is Clifford.
-/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.GroundEndpoint

open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Core FormalRV.Core.BaseCom

prog_def djSource from "FormalRV/Examples/DJ/DJ.prog"
prog_env djGadgets from "FormalRV/Examples/DJ/DJ.prog"
qppm_file_def djArtifact from "FormalRV/Examples/DJ/DJ.qppm"

/-- The parameter point. -/
def env : VarEnv := [("n", 2), ("a", 1)]

/-- No array parameters. -/
def ae : ArrEnv := []

/-! ## The hypotheses, by evaluation -/

theorem program_is_the_compilation : (compileK djSource).map printed = some djArtifact.prog := by
  qppm_kernel_rfl

theorem gadgets_are_the_compilation : compileGadgets djGadgets = some djArtifact.gadgets := by
  qppm_kernel_rfl

theorem gadgets_ok : gadgetsOKB djGadgets = true := by
  qppm_kernel_rfl

theorem shift_free :
    (rawShiftFree djSource && djGadgets.all fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

/-- Five data wires, call depth 2. -/
theorem admitted :
    (dict djSource).map (fun R ↦ admitLB 5 ae (admitCallB djGadgets 5 ae (synthOKB 5 ae) 2)
      (synthOKB 5 ae) env 0 R) = some true := by
  qppm_kernel_rfl

/-- 18 ancilla sites from 5, 54 records from 23, the parity workspace at 77. -/
theorem fits :
    groundFit Synthesis.truncate djArtifact.gadgets 50 50 ae 5 23 77 env djArtifact.prog =
      some (18, 54) := by
  qppm_kernel_rfl

theorem request_free :
    (inst djArtifact.gadgets ae 50 env djArtifact.prog).map (fun G ↦ G.all ReqFree) =
      some true := by
  qppm_kernel_rfl

/-- The seven facts together. -/
theorem printed_from_source : Compile.Passes.Link.PrintedFrom djGadgets djSource djArtifact.gadgets
    djArtifact.prog ae env 5 18 54 2 50 50 :=
  ⟨program_is_the_compilation, gadgets_are_the_compilation, gadgets_ok, shift_free, admitted, fits,
    request_free⟩

/-! ## The endpoint -/

/-- **`DJ.qppm` means `DJ.prog` at `n = 2, a = 1`, exactly on the data.** -/
theorem dj_artifact_means_source :
    ∃ (actual Cs : BaseCom 78),
      groundDenote Synthesis.truncate djArtifact.gadgets 50 50 ae 78 5 23 77 env
        djArtifact.prog = some actual ∧
      GAt djGadgets ae 78 env 0 djSource Cs ∧
      OCapsule 78 5 77 23 (23 + 54) actual (c_eval Cs) 0 :=
  printed_from_source.channel

#verify_clean dj_artifact_means_source

end FormalRV.Examples.DJ.GroundEndpoint
