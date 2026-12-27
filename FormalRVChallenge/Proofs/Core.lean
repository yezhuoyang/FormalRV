import FormalRV.QParamSpec.Hoare
import FormalRV.QPE.QPEAmplitude
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.QEC.CSSCode
import FormalRV.QEC.LatticeSurgery.SurgeryCorrect
import FormalRV.QEC.Semantics.CanonicalSurgery
import FormalRV.Compile.SysPasses.Chain
import FormalRV.Compile.SysPasses.Syscall
import FormalRV.Resource.Runtime.LongestPath

/-!
# The headline theorems of the library, bound to their proofs

Each name stated in `FormalRVChallenge.Statements.Core` is given here the statement and the proof of
the library's theorem. The statement is not written a second time: `type_of%` takes it from the
theorem, so `lake comparator` compares the statement a reader sees there with the one the library
proves.
-/

namespace FormalRV.Headline

theorem hoare_seq : type_of% @QParamSpec.Hoare.Triple.seq := @QParamSpec.Hoare.Triple.seq

theorem hoare_range : type_of% @QParamSpec.Hoare.Triple.range := @QParamSpec.Hoare.Triple.range

theorem qpe_prob_peak_bound : type_of% @Framework.qpe_prob_peak_bound := @Framework.qpe_prob_peak_bound

theorem cuccaro_adder_correct_full : type_of% @Arithmetic.cuccaro_adder_correct_full :=
  @Arithmetic.cuccaro_adder_correct_full

theorem syndrome_circuit_implements_code : type_of% @QEC.CSSCode.syndrome_circuit_implements_code :=
  @QEC.CSSCode.syndrome_circuit_implements_code

theorem surgery_implements_logical_measurement :
    type_of% @Framework.SurgeryCorrect.surgery_implements_logical_measurement :=
  @Framework.SurgeryCorrect.surgery_implements_logical_measurement

theorem surgery_run_eq_source : type_of% @QEC.Semantics.CanonicalSurgery.run_eq_source :=
  @QEC.Semantics.CanonicalSurgery.run_eq_source

theorem surgery_runExtracted_eq_source :
    type_of% @QEC.Semantics.CanonicalSurgery.runExtracted_eq_source :=
  @QEC.Semantics.CanonicalSurgery.runExtracted_eq_source

theorem decode_reads_product : type_of% @QEC.Semantics.Instr.decode_reads_product :=
  @QEC.Semantics.Instr.decode_reads_product

theorem resource_sound : type_of% @Compile.SysPasses.Chain.resource_sound :=
  @Compile.SysPasses.Chain.resource_sound

theorem syscall_check_runs : type_of% @Compile.SysPasses.Syscall.check_runs :=
  @Compile.SysPasses.Syscall.check_runs

theorem longestPath_le_makespan : type_of% @Resource.Runtime.longestPath_le_makespan :=
  @Resource.Runtime.longestPath_le_makespan

theorem longestPath_attained : type_of% @Resource.Runtime.longestPath_attained :=
  @Resource.Runtime.longestPath_attained

theorem execution_meets_makespan : type_of% @Resource.Runtime.execution_meets_makespan :=
  @Resource.Runtime.execution_meets_makespan

end FormalRV.Headline
