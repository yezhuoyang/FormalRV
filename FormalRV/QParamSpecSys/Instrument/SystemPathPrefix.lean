import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths

/-! Exact prefix laws keep an arbitrary continuation language opaque. They let a source
proof prepend local service regions without expanding a caller's loops, guards or calls. -/
namespace FormalRV.QParamSpecSys.SystemPathPrefix
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace

theorem append_associative (a b c : Language) :
    append (append a b) c = append a (append b c) := by
  funext events
  apply propext
  constructor
  · rintro ⟨ab, ec, ⟨ea, eb, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨ea, eb ++ ec, ha, ⟨eb, ec, hb, hc, rfl⟩, List.append_assoc ..⟩
  · rintro ⟨ea, bc, ha, ⟨eb, ec, hb, hc, rfl⟩, rfl⟩
    exact ⟨ea ++ eb, ec, ⟨ea, eb, ha, hb, rfl⟩, hc, (List.append_assoc ..).symm⟩

theorem exact_append (a b : List Event) :
    append (fun events ↦ events = a) (fun events ↦ events = b) =
      (fun events ↦ events = a ++ b) := by
  funext events
  simp [SystemInstrumentPaths.append]

theorem empty_before (after : Language) : append SystemInstrumentPaths.empty after = after := by
  funext events
  simp [SystemInstrumentPaths.append, SystemInstrumentPaths.empty]

/-- Every operation in the prefix is retained with its original environment and offset. -/
theorem prepend (calls : CallLanguages) (env : SystemInstrument.Environment) (offset : Nat)
    (before : List SysOp) (after : SysProg) :
    paths calls env offset (before.foldr (fun op rest ↦ .seq (.op op) rest) after) =
      append (fun events ↦ events = before.map (fun op ↦ ⟨env, offset, op⟩))
        (paths calls env offset after) := by
  induction before with
  | nil => exact (empty_before _).symm
  | cons op rest ih =>
    change append (fun events ↦ events = [⟨env, offset, op⟩])
      (paths calls env offset (rest.foldr (fun op next ↦ .seq (.op op) next) after)) = _
    rw [ih, ← append_associative, exact_append]
    rfl

#verify_clean append_associative
#verify_clean exact_append
#verify_clean empty_before
#verify_clean prepend
end FormalRV.QParamSpecSys.SystemPathPrefix
