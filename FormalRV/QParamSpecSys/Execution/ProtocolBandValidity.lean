import FormalRV.QParamSpecSys.Execution.Protocol

/-! A positive single record band is valid for arbitrary symbolic base and width.
Uniqueness follows from injectivity of index translation, without pairwise enumeration. -/
namespace FormalRV.QParamSpecSys.ProtocolBandValidity
open FormalRV.System.SysProg Protocol
set_option autoImplicit false

theorem single (env : String → Nat) (band : RecordBand) (positive : 0 < band.lenOf env) :
    bandsValid env [band] = true := by
  simp only [bandsValid, List.all_cons, List.all_nil, Bool.and_true, recordKeys,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · simp [bandKeys, positive.ne']
  · apply List.Nodup.map _ List.nodup_range
    intro a b equal
    exact Nat.add_left_cancel (congrArg Prod.snd equal)

#verify_clean single
end FormalRV.QParamSpecSys.ProtocolBandValidity
