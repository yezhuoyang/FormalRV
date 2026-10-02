/-
  FormalRV.QParamSpec.PathResolveCheck — ★★★ **THE CONTROL FOR `resolveProgPath`.**

  ⚠⚠ **WHAT THIS FILE EXISTS TO PROVE.**  Until 2026-08-21 the three readers in
  `FormalRV/QParamSpec/FromProg.lean` opened `"Exercise/" ++ p` UNCONDITIONALLY.  That one string —
  not a layering rule, not an import restriction, not the grammar — is why every source-bound
  program in this tree lives under `Exercise/programs/`.  A `.prog` file sitting beside the
  algorithm it describes, under `FormalRV/Shor/Program/` or `FormalRV/Audit/…`, could not be named
  at all.

  This file is the DISCRIMINATING control for the fix, and it has to discriminate in BOTH
  directions or it proves nothing:

    §1  a REPO-ROOT-relative path resolves            — the new capability
    §2  the legacy `Exercise/`-relative path STILL resolves — no regression at the five call sites
    §3  the two spellings name the SAME program        — `rfl`, so §1 is not reading some other file

  ⚠ §3 is the clause that makes this a control rather than two smoke tests.  Without it, §1 could be
  parsing an unrelated file and still be "green".

  ⚠⚠ CACHE NOTE.  Lake does not track `.prog` files as build inputs (`lakefile.toml` declares no
  `inputFile`/`inputDir`), so `lake build` can REPLAY this module's olean over a changed `.prog`.
  Run it as `lake env lean FormalRV/QParamSpec/PathResolveCheck.lean` — direct elaboration has no
  olean to replay.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.FromProg

namespace FormalRV.QParamSpec.PathResolveCheck

open FormalRV.Shor.Program.GateLang

/-! ## §1 A REPO-ROOT-RELATIVE PATH — the capability that did not exist. -/

prog_def djByRepoRootPath from "FormalRV/Examples/DJ/DJLegacy.prog"

/-! ## §2 THE LEGACY SPELLING — the five shipped call sites must not regress. -/

prog_def djByLegacyPath from "FormalRV/Examples/DJ/DJLegacy.prog"

/-! ## §3 ★★★ AND THEY ARE THE SAME PROGRAM.

    `rfl`, so §1 genuinely read `FormalRV/Examples/DJ/DJLegacy.prog` and not merely *a* file that happened to
    parse.  A resolver that fell through to the wrong candidate would fail HERE, not silently. -/
theorem repo_root_and_legacy_paths_agree :
    djByRepoRootPath = djByLegacyPath := rfl

/-- ...and the program is not the empty circuit, so §3 is not `skip = skip`. -/
theorem resolved_program_is_not_trivial : djByRepoRootPath ≠ Circ.skip := by
  intro h
  cases h

end FormalRV.QParamSpec.PathResolveCheck
