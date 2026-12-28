import FormalRV.QParamSpec.FromProg

/-!
# Check for program path resolution

This module checks `resolveProgPath`: `prog_def` reads a path relative to the repository root, and
the program it reads is not the empty circuit (`resolved_program_is_not_trivial`), so a resolver
that fell through to a missing file would fail here.
-/

namespace FormalRV.QParamSpec.PathResolveCheck

open FormalRV.QParam.GateLang

prog_def djByRepoRootPath from "FormalRV/Examples/DJ/DJLegacy.prog"

/-- The program read is not the empty circuit. -/
theorem resolved_program_is_not_trivial : djByRepoRootPath ≠ Circ.skip := by
  intro h
  cases h

end FormalRV.QParamSpec.PathResolveCheck
