/-
  FormalRV.Audit.CainXu2026.QclaNotBExact
  ───────────────────────────────────────
  **ONE GADGET, END TO END: THE `.qppm` UNIT'S CHANNEL *IS* THE `.prog` UNIT'S.**

  ★★★★ THIS IS THE FIRST UNIT ON THIS RAIL WHERE `hLower` — `CompilerCorrect`'s obligation (1) — IS
  ACTUALLY DISCHARGED, rather than assumed or measured.  Everything it rests on is a parse of a file
  on disk:

  | side | bound by | file |
  |---|---|---|
  | the source circuit | `ProgramProof.cxGadgets` (`prog_env`) | `80_CainXu2026.prog` |
  | the compiled artifact | `PPMTransport.cxQppm` (`qppm_file_def`) | `80_CainXu2026.qppm` |

  Neither is a Lean transcription, so this is not a theorem about a look-alike — the failure
  `DJTransport.lean`'s header names.

  ## THE UNIT

      gadget qclaNotB[q: qb + st*n](n, qb, st):        -- .prog
        for 0 <= k < n:  X(qb + st*k)

      gadget qclaNotB(n, qb, st):                      -- .qppm
        for 0 <= k < n:  frame X q[qb+st·k]

  ⚠ IT IS A PURE-FRAME UNIT, WHICH IS WHY IT IS FIRST AND NOT WHY IT IS EASY.  It writes no record
  and consumes no resource wire, so `CompilerCorrect.ppmSpecSat_of_resourceLocal`'s junk channel `J`
  is the IDENTITY (`resourceLocal_id`) and obligation (1) is plain channel agreement.  A unit that
  MEASURES needs the quarter-rotation channel identity at arbitrary wires, which does not exist yet
  — see `ExactLowering` §5.  **So this closes one unit, and does not generalise to the Examples.**

  ## ⚠⚠ WHAT IS *NOT* CLAIMED

  This file proves the CHANNELS agree.  It does not prove `qclaNotB`'s spec — that is
  `ppmSpecSat_of_resourceLocal`'s `hSrc`, the `.prog` triple, which is ASSUMED per the owner's
  framing and is not proved anywhere for this gadget.  Conflating "the compilation is faithful" with
  "the spec holds" is the exact confusion `AllArtifactsCompiled`'s header warns about.
-/
import FormalRV.Audit.CainXu2026.ProgramProof
import FormalRV.Audit.CainXu2026.PPMTransport
import FormalRV.QParamSpecPPM.ExactLowering

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.QclaNotBExact

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.Framework
open FormalRV.QParamSpecPPM.ExactLowering

/-! ## §1 THE TWO BODIES, LIFTED OUT OF THE TWO PARSES -/

/-- The wire the gadget acts on, `qb + st*k`.  ⚠ Written once and used on BOTH sides below, so the
two `rfl`s in §2 cannot accidentally be about different wires. -/
def wireE : GExpr := .add (.var "qb") (.mul (.var "st") (.var "k"))

/-- The SOURCE body, as `80_CainXu2026.prog` parses. -/
def srcBody : Option Circ :=
  (ProgramProof.cxGadgets.find? (fun g => g.name == "qclaNotB")).map (fun g => g.body)

/-- The COMPILED body, as `80_CainXu2026.qppm` parses. -/
def ppmBody : Option PPMSymN :=
  (PPMTransport.cxQppm.gadgets.find? (fun g => g.name == "qclaNotB")).map (fun g => g.body)

/-! ## §2 ★★★ BOTH SIDES ARE THE SHAPE `ExactLowering` §4c IS ABOUT — by `decide`, not by eye

⚠ THIS IS THE STEP THAT MAKES §3 A THEOREM ABOUT THE ARTIFACT.  §4c is stated for an arbitrary
loop variable, bounds and wire; without these two equations it would be a theorem about a SHAPE that
might occur nowhere.  Both are decided against the parses. -/

theorem srcBody_eq :
    srcBody = some (Circ.forRange "k" (.lit 0) (.var "n") (Circ.X wireE)) := by decide

/-- ★★ AND THE COMPILED SIDE, THROUGH THE REAL COMPILER — `toCircFresh`, at the offsets
`toCircFresh` itself starts from.  The `Circ.skip` and the `add (lit 0)` are the compiler's own
residue, not something assumed here. -/
theorem ppmBody_toCirc_eq :
    ppmBody.bind (toCircFresh (.lit 0) (.lit 0) (.lit 0))
      = some (Circ.forRange "k" (.lit 0) (.var "n")
          (Circ.seq Circ.skip (Circ.X (.add (.lit 0) wireE)))) := by decide

/-! ## §3 ★★★★★ **THE CHANNELS AGREE — `hLower` FOR THIS UNIT.** -/

/-- ★★★★★ **THE COMPILED `qclaNotB` AND THE SOURCE `qclaNotB` HAVE THE SAME CHANNEL**, at every
`dim`, every environment, every array environment and every placement offset.

★ THE PROOF IS §2 (the shapes, decided against the files) + `ExactLowering` §4c (the loop induction
and the leaf).  Nothing about what `qclaNotB` MEANS appears — which is the point of the compiler
framing. -/
theorem qclaNotB_channels_agree {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ Cp Cs : BaseCom dim,
      (ppmBody.bind (toCircFresh (.lit 0) (.lit 0) (.lit 0))).bind
          (fun c => c.toBaseCom aenv dim env off) = some Cp
      ∧ srcBody.bind (fun c => c.toBaseCom aenv dim env off) = some Cs
      ∧ CEq Cp Cs := by
  obtain ⟨X, Y, hX, hY, hXY⟩ :=
    cEq_forRange_frameX (dim := dim) aenv env off "k" (.lit 0) (.var "n") wireE
  exact ⟨X, Y, by simpa [ppmBody_toCirc_eq] using hX, by simpa [srcBody_eq] using hY, hXY⟩

/-! ## §4 ⚠ THE ANTI-VACUITY CONTROLS

Three ways this could be green and say nothing, all closed:

1. **`srcBody`/`ppmBody` could be `none`** — a `bind` over `none` makes §3's `∃` unprovable, not
   trivially true, so §2's two `decide`s are what rule it out.  They are stated as EQUALITIES to a
   `some`, so a missing gadget is a failed `decide`, not a vacuous pass.
2. **The two sides could be the same term** — they are not, and `ExactLowering` §4b exists precisely
   because they differ: the compiler emits a leading `Circ.skip` and an `add (lit 0)` wire that the
   source does not have.  §5 below exhibits the difference.
3. **`CEq` could be trivial** — it is equality of `c_eval`, and `c_eval` is the repo's density
   semantics; `cEq_cskip_left` is where the `skip` is actually discharged. -/

/-- ⚠⚠ **THE TWO CIRCUITS ARE NOT EQUAL AS TERMS.**  Without this, §3 could be read as "the
compiler is the identity on this gadget", which is false — it is `CEq`, agreement of CHANNELS, that
holds.  Same role `DJTransport.dj_artifact_differs_as_a_raw_term` plays for `railNorm`. -/
theorem compiled_differs_from_source_as_a_term :
    ppmBody.bind (toCircFresh (.lit 0) (.lit 0) (.lit 0)) ≠ srcBody := by decide

end FormalRV.Audit.CainXu2026.QclaNotBExact
