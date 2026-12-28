import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.QParamQEC.IdxRead

/-!
# Reparsing printed indices

Every accepted printed index is independently reparsed by the total precedence-climbing reader:
`check` and `checkRaw` are sound (`check_sound`, `checkRaw_sound`). Combined with the proved printer
folding law, this rules out arithmetic meaning collisions (including truncated subtraction, nested
powers and array indices) for checked renderings: `same_render_same_value` shows two checked indices
with the same rendering evaluate equally. It is an index-level inverse certificate, not a full file
grammar inverse.
-/

namespace FormalRV.Compile.ArtifactIndexParse

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC (parseIdx)

def check (e : IdxExpr) : Bool :=
  parseIdx (ArtifactSurface.index e) == some (ArtifactSurface.foldIndex e)

def checkRaw (e : IdxExpr) : Bool := parseIdx e.pretty == some e

theorem check_sound (e : IdxExpr) (h : check e = true) :
    parseIdx (ArtifactSurface.index e) = some (ArtifactSurface.foldIndex e) := by
  simpa [check] using h

theorem checkRaw_sound (e : IdxExpr) (h : checkRaw e = true) : parseIdx e.pretty = some e := by
  simpa [checkRaw] using h

/-- Equal checked renderings cannot change the value at any parameter environment. -/
theorem same_render_same_value (a b : IdxExpr) (ha : check a = true) (hb : check b = true)
    (same : ArtifactSurface.index a = ArtifactSurface.index b)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    a.eval env arrays = b.eval env arrays := by
  have hpa := check_sound a ha
  have hpb := check_sound b hb
  rw [same] at hpa
  have folded : ArtifactSurface.foldIndex a = ArtifactSurface.foldIndex b :=
    Option.some.inj (hpa.symm.trans hpb)
  rw [← ArtifactSurface.foldIndex_correct a, ← ArtifactSurface.foldIndex_correct b, folded]

#verify_clean check_sound
#verify_clean checkRaw_sound
#verify_clean same_render_same_value

end FormalRV.Compile.ArtifactIndexParse
