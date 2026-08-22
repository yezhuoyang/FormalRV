/-
  FormalRV.QParamSpecPPM.Pins
  ───────────────────────────
  **THE SOURCE-BOUND QParamPPM CORPUS — and the controls that make the binding mean something.**

  Each constant below IS the parse of its `.qppm` file, not a Lean term resembling it.

  ## What the controls establish, and why each is needed

  * §1 pins each program's SHAPE by `rfl` — a `qppm_def` that silently produced `.nop` would
    satisfy any theorem that never pinned it.
  * §2 pins that the RESOURCE line is checked: `specPPMCostOK` is `true` on the corpus, and the
    ⚠ negative controls below were RUN (not asserted) — perturbing `meas: 1 → 2` and
    `stmts: 2 → 5` in `20_ZZmerge.qppm` each made it `false`, and restoring made it `true`.
  * §3 pins `refusals = 0` — a resource claim about a silently-truncated program is worthless, and
    `refusals` is the counter that exists to make truncation visible.

  ⚠ **STALENESS.**  Editing a `.qppm` changes nothing Lake tracks.  The controls above were run
  with a CONTENT change to this file each time, which is the only sound way to know the binding is
  live rather than replayed.
-/
import FormalRV.QParamSpecPPM.FromQppm

namespace FormalRV.QParamSpecPPM

open FormalRV.QParamPPM FormalRV.Descent.CoherentPPM
open FormalRV.Shor.Program.GateLang FormalRV.PPM.Prog

qppm_def zzMerge from "FormalRV/QParamSpecPPM/QParamPPM/20_ZZmerge.qppm"

/-! ## §1. The parse has exactly the shape the file spells.

`measure Z[a] Z[b] -> c[0]` then `when c[0]: frame X[b]` — a joint measurement and its
outcome-conditioned frame, which is what a lattice-surgery merge IS. -/

theorem zzMerge_shape :
    zzMerge =
      .app (.measP [(PKind.z, .var "a"), (PKind.z, .var "b")] (.lit 0))
           (.cond (.lit 0) (.frameP [(PKind.x, .var "b")])) := rfl

/-- ★ It is not the empty program — the failure mode a silent parser would produce. -/
theorem zzMerge_is_not_nop : zzMerge ≠ .nop := by
  rw [zzMerge_shape]; exact fun h => by cases h

/-! ## §2. The resource line is CHECKED against the lowered program.

⚠ `magicCCZ: 0` in the file is EVIDENCE OF NOTHING — nothing in the `Circ → PPM` arrow emits
`.useCCZ`, so the key is refusal-satisfiable (`REFACTOR_PLAN_LOWER_LAYERS.md` §3.6 D5).  It is
written for completeness and must not be read as a claim. -/

/-! At `a = 0, b = 1` the program lowers to one measurement and one correction.
⚠ `#guard`, not `rfl`: `alloc` is `partial`, so the lowering does not reduce definitionally.
That is the honest instrument here, not a weaker one. -/
def zzBare : QppmFile := { prog := zzMerge }
#guard costOf (lowerAt zzBare [("a", 0), ("b", 1)] 4) == ⟨1, 1, 0, 0, 2⟩

/-! ★★ AND THE FILE'S OWN `resource` LINE IS SATISFIED — the whole point of the spec language. -/
def zzSpec : QppmFile :=
  { prog := zzMerge,
    resource? := some [("meas","1"),("correct","1"),("magicT","0"),("magicCCZ","0"),("stmts","2")] }
#guard specPPMCostOK zzSpec [("a", 0), ("b", 1)] 4 == true

/-! ⚠ AND IT FAILS ON A WRONG NUMBER — run, not asserted. Without this the check is vacuous. -/
def zzSpecWrong : QppmFile := { prog := zzMerge, resource? := some [("meas","2")] }
#guard specPPMCostOK zzSpecWrong [("a", 0), ("b", 1)] 4 == false

/-! ## §3. Nothing was dropped.

`refusals` counts the statements the lowering would DISCARD.  A resource claim about a truncated
program is worthless, so this is the companion every count needs. -/

#guard refusalsAt zzBare [("a", 0), ("b", 1)] == 0

end FormalRV.QParamSpecPPM
