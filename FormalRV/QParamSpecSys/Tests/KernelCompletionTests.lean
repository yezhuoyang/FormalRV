import FormalRV.QParamSpecSys.SourceChecks.KernelCompletion

namespace FormalRV.QParamSpecSys.KernelCompletionTests
open FormalRV.System.SysProg

private def timing : SysParams := ⟨1,1,1,1,1,1,1,1⟩
private def op : SysOp :=
  {kind := .gate1q 0, startAt := ⟨.lit 1, .ns⟩, qubits := [Site.dataAt (.lit 0)]}

theorem accepted : SourceCompletion.check timing [] [] [] 3 [] [] 0
    (.seq .skip (.op op)) 2 = true := by completion_by_kernel

theorem late_refused : SourceCompletion.check timing [] [] [] 3 [] [] 0
    (.seq .skip (.op op)) 1 = false := by decide +kernel

theorem abstract_tables (fields : List (String × Nat)) :
    SourceCompletion.check timing [] [] fields 3 [] [] 0
      (.seq .skip (.op op)) 2 = true := by completion_by_kernel

#verify_clean accepted
#verify_clean late_refused
#verify_clean abstract_tables
end FormalRV.QParamSpecSys.KernelCompletionTests
