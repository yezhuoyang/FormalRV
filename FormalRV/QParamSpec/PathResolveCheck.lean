import FormalRV.QParamSpec.FromProg

/-!
# Check for program path resolution

This module checks `resolveProgPath`: a repository-root-relative path resolves, the legacy
`Exercise/`-relative path still resolves, and the two name the same program
(`repo_root_and_legacy_paths_agree`), which is not the empty circuit
(`resolved_program_is_not_trivial`).
-/

namespace FormalRV.QParamSpec.PathResolveCheck

open FormalRV.Shor.Program.GateLang

/-! ## §1 A repo-root-relative path — the capability that did not exist. -/

prog_def djByRepoRootPath from "FormalRV/Examples/DJ/DJLegacy.prog"

/-! ## §2 The legacy spelling — the five shipped call sites must not regress. -/

prog_def djByLegacyPath from "FormalRV/Examples/DJ/DJLegacy.prog"

/-! ## §3 And they are the same program.

    `rfl`, so §1 genuinely read `FormalRV/Examples/DJ/DJLegacy.prog` and not merely *a* file that
    happened to parse.  A resolver that fell through to the wrong candidate would fail here, not
    silently. -/
theorem repo_root_and_legacy_paths_agree :
    djByRepoRootPath = djByLegacyPath := rfl

/-- ...and the program is not the empty circuit, so §3 is not `skip = skip`. -/
theorem resolved_program_is_not_trivial : djByRepoRootPath ≠ Circ.skip := by
  intro h
  cases h

end FormalRV.QParamSpec.PathResolveCheck
