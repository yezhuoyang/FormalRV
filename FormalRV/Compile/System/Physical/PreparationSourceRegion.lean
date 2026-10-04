import FormalRV.Compile.System.Physical.PreparationRegion

/-! Source binding for a complete allocate-and-prepare QEC program. The declared code supplies
the requested stabilizers, logical Y and maintenance-round count. Unknown source statements,
different allocation/preparation bands or a non-single-block request cannot be skipped. -/
namespace FormalRV.Compile.PreparationSourceRegion

open FormalRV.QParamQEC.Syntax FormalRV.System.SysProg FormalRV.QParamSpecSys

def request (source : File) : Option Band :=
  match source.body.spine with
  | [.stmt (.alloc .logical band), .stmt (.prepState .yPlus prepared)] =>
    if band = prepared then some band else none
  | _ => none

theorem request_exact (source : File) (band : Band) (h : request source = some band) :
    source.body.spine = [.stmt (.alloc .logical band), .stmt (.prepState .yPlus band)] := by
  unfold request at h
  split at h
  next allocated prepared heq =>
    split at h
    · cases Option.some.inj h
      simp_all
    · cases h
  · cases h

def read (source : File) (code : CodeBlock) (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) := do
  let band ← request source
  if source.codes = [code] ∧ band.hi.eval env = band.lo.eval env + 1 then
    PreparationRegion.discover code code.d true timing env ops
  else none

theorem read_sound (source : File) (code : CodeBlock) (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) (block : SystemEncoder.Block (code.n - 2))
    (view : PreparationRegion.View (code.n - 2))
    (h : read source code timing env ops = some (block, view)) :
    ∃ band, source.codes = [code] ∧
      source.body.spine = [.stmt (.alloc .logical band), .stmt (.prepState .yPlus band)] ∧
      band.hi.eval env = band.lo.eval env + 1 ∧
      PreparationRegion.read code code.d true timing env block ops = some view := by
  obtain ⟨band, requested, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next checked =>
    exact ⟨band, checked.1, request_exact source band requested, checked.2,
      (PreparationRegion.discover_sound _ _ _ _ _ _ _ _ h).2⟩
  · cases h

#verify_clean request_exact
#verify_clean read_sound

end FormalRV.Compile.PreparationSourceRegion
