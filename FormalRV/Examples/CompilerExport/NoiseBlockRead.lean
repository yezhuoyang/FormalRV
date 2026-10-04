import FormalRV.Compile.Artifact.ArtifactRead

/-!
# The source reader parses a `noise` block

`ArtifactRead.source` reads a source's `noise` block into `SourceFile.noise`: its rate lines,
the program's counts `N_L`, `N_T` and `N_I` (the idle bound, kept as the first count `N_I`), and
the count functions, each body in the grammar
`compiler/lib/noise_count.ml` prints. A malformed block makes the whole read fail, as any other
unreadable header does.
-/

namespace FormalRV.CompilerArtifactTests.NoiseBlockRead

open FormalRV.Compile FormalRV.QParamQEC.Syntax

private def sample : String :=
  "code surface d=1\nparams n\n\n" ++
  "noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)\n" ++
  "        prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)\n" ++
  "        idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)\n" ++
  "        frame                      : Φ~ = Φ\n" ++
  "        N_L = NL_g(n) + (Σ i < (n // 2^1) . (if i = 0 then 2 else max(0, i - 1)))\n" ++
  "        N_T = 3 * NT_g(n)\n" ++
  "        N_I = V\n" ++
  "        NL_g(k) = 2 + synthBits[k]\n" ++
  "        NT_g(k) = 1\n\n" ++
  "program[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n"

private def expected : NoiseDecl :=
  { rates := [⟨["measure", "prepare |Y+>"], .rate "pL"⟩, ⟨["prepare |T>", "prepare |CCZ>"], .rate "pT"⟩,
      ⟨["idle"], .rate "pI"⟩, ⟨["frame"], .exact⟩]
    nL := .add (.app "NL_g" (.cons (.var "n") .nil))
      (.sum "i" (.fdiv (.var "n") (.pow (.lit 2) (.lit 1)))
        (.ite .eq (.var "i") (.lit 0) (.lit 2) (.max (.lit 0) (.sub (.var "i") (.lit 1)))))
    nT := .mul (.lit 3) (.app "NT_g" (.cons (.var "n") .nil))
    counts := [⟨"N_I", [], .var "V"⟩, ⟨"NL_g", ["k"], .add (.lit 2) (.idx "synthBits" (.var "k"))⟩,
      ⟨"NT_g", ["k"], .lit 1⟩] }

#guard (ArtifactRead.source sample).map (·.noise) == some (some expected)

-- Without a block there is no specification.
#guard (ArtifactRead.source "code surface d=1\n\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n").map
  (·.noise) == some none

-- A block missing `N_T`, an unknown instruction kind, a count named twice and an unparsed
-- body are each refused.
#guard (ArtifactRead.source (sample.replace "        N_T = 3 * NT_g(n)\n" "")).isNone
#guard (ArtifactRead.source (sample.replace "frame   " "teleport")).isNone
#guard (ArtifactRead.source (sample.replace "NT_g(k) = 1" "NL_g(k) = 1")).isNone
#guard (ArtifactRead.source (sample.replace "2 + synthBits[k]" "2 + + 1")).isNone

-- A block without `N_I` is refused; so are the product-form rate line, a step kind in the idle
-- form, and `idle` with `Φ~ = Φ`.
#guard (ArtifactRead.source (sample.replace "        N_I = V\n" "")).isNone
#guard (ArtifactRead.readNoiseRate "measure, prepare |Y+>      : ||(Φ~ - Φ)(ρ)||_1 <= pL·tr(ρ)".toList).isNone
#guard (ArtifactRead.readNoiseRate "measure : ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)".toList).isNone
#guard (ArtifactRead.readNoiseRate "idle : Φ~ = Φ".toList).isNone

-- A second block is refused.
#guard (ArtifactRead.source (sample.replace "program[" "noise   frame : Φ~ = Φ\n        N_L = 0\n        N_T = 0\n        N_I = 0\nprogram[")).isNone

end FormalRV.CompilerArtifactTests.NoiseBlockRead
