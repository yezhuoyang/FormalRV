import FormalRV.QParamSpecPPM.ProductionFrontend
import FormalRV.QParamSpecPPM.ProductionConditions

/-! End-to-end probe: can `ProductionFrontend.build` actually draft a program that contains a
`Circ.embed`?

`ProductionDraft.embed` being verified says the *combinator* composes. It does not say the
frontend can reach it: `buildDraft` has to compile the embed, match the scoped target against
`.embed`, draft the child at the shifted offset, and get the allocator comparison to agree. This
file checks the whole path on the smallest program that exercises it, at concrete parameters.

It goes further than existence: the generated conditions are discharged and an actual
`ScopedPacketProducer.Checked` certificate is obtained from the frontend, for both a bare
embedding and for `for j: embed (shift m) …`, which is `Shor.prog`'s modmult stage with the
callee replaced by a leaf.

⚠ What this does NOT show: that Shor's own conditions are dischargeable. Shor's embedded body is
a `call` to a 46-gadget environment, and its target is a five-thousand-line artifact; the
obligations there are a different order of magnitude from the ones proved here. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeEmbedFrontend

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ProductionDraft
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions

/-- A context with empty gadget environments: nothing here needs a callee. -/
def ctx : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], 8, 4, 6, .lit 4, .lit 4, .lit 6⟩

/-- The smallest program that exercises the new path: a coherent run under an embedding. The
shift is nonzero, so the run's actual data wire is `2`, not `0`. -/
def source : Circ := .embed (.lit 2) (.X (.lit 0))

/-- ★ **THE FRONTEND DRAFTS IT.** Before the offset generalisation this was `none`: `buildDraft`
had no `.embed` arm and `Draft` could not express a child at a shifted offset. -/
theorem embedded_program_drafts :
    (ProductionFrontend.build ctx 8 ⟨.lit 0, []⟩ (.lit 0) source).isSome = true := by
  rfl

/-- The generated draft, named. -/
noncomputable def generated : ProductionFrontend.Generated ctx 8 ⟨.lit 0, []⟩ (.lit 0) source :=
  (ProductionFrontend.build ctx 8 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

/-- ⚠ **THE EMBEDDING SURVIVED TO THE TARGET.** Without this the draft could be of some
embed-free program that happened to typecheck: the produced target really is an `.embed` node,
and its shift is the source's. -/
theorem target_is_an_embed :
    ∃ body : QParamPPMAST, generated.draft.out = .embed (.lit 2) body := by
  exact ⟨_, rfl⟩

/-- ⚠ **AND THE NEGATIVE CONTROL**: the same program without the embedding compiles to a
different target, so `target_is_an_embed` is not matching something an unshifted draft would also
produce. -/
theorem unembedded_target_differs :
    (ProductionFrontend.build ctx 8 ⟨.lit 0, []⟩ (.lit 0) (.X (.lit 0))).isSome = true ∧
      ∀ body : QParamPPMAST,
        ((ProductionFrontend.build ctx 8 ⟨.lit 0, []⟩ (.lit 0)
          (.X (.lit 0))).get (by rfl)).draft.out ≠ .embed (.lit 2) body := by
  refine ⟨rfl, ?_⟩
  intro body h
  exact QParamPPMAST.noConfusion h

/-! ## The obligations it generates are provable

Building a draft is not the same as discharging it. These are the conditions the embedded path
actually emits, proved rather than assumed. -/

/-- ★★ **THE GENERATED CONDITIONS HOLD**, at every environment (the program is closed). The run
certificate here is checked at offset `2`, not `0` — that is the obligation the generalisation
forced out, and this is it being discharged rather than dodged. -/
theorem conditions_hold (env : VarEnv) : generated.draft.conditions env := by
  qppm_discharge_conditions [ctx]

/-- ★★★ **AN ACTUAL PRODUCER CERTIFICATE FOR A PROGRAM CONTAINING AN EMBEDDING.** This is the
whole point of the exercise: `Checked` for an embedded source, obtained from the frontend rather
than hand-built, with every generated condition proved. -/
theorem embedded_program_is_checked (env : VarEnv) :
    ScopedPacketProducer.Checked ctx.gs ctx.compilerGs ctx.cfg ctx.ae ctx.dim ctx.D 8
      env ⟨.lit 0, []⟩ generated.draft.after 0 ctx.M
      (generated.draft.lo env) (generated.draft.hi env)
      source generated.stage.out (generated.draft.bounds env) :=
  generated.checked env (conditions_hold env)

/-! ## Shor's actual top-level shape

`CtrlDescend.shProgCtrlFree`'s modmult stage is `for j: embed (shift m) (call …)`. The loop over
an embedding is the combination that exercises the side condition the generalisation forced out:
the body is checked with `j` pushed onto the environment, so the offset must not name `j`. -/

/-- A loop whose body is an embedding, which is `Shor.prog`'s modmult stage with the callee
replaced by a leaf. -/
def loopSource : Circ := .forRange "j" (.lit 0) (.lit 3) (.embed (.lit 2) (.X (.lit 0)))

/-- ★★ **THE FRONTEND DRAFTS A LOOP OVER AN EMBEDDING.** -/
theorem looped_embed_drafts :
    (ProductionFrontend.build ctx 12 ⟨.lit 0, []⟩ (.lit 0) loopSource).isSome = true := by
  rfl

noncomputable def loopGenerated :
    ProductionFrontend.Generated ctx 12 ⟨.lit 0, []⟩ (.lit 0) loopSource :=
  (ProductionFrontend.build ctx 12 ⟨.lit 0, []⟩ (.lit 0) loopSource).get (by rfl)

/-- ⚠ The loop and the embedding both survive to the target, in that order. -/
theorem looped_target_shape :
    ∃ body : QParamPPMAST,
      loopGenerated.draft.out = .forRange "j" (.lit 0) (.lit 3) (.embed (.lit 2) body) :=
  ⟨_, rfl⟩

/-- ★★★ **ITS CONDITIONS HOLD TOO**, including the loop-binder side condition
`∀ k, off.eval ((j, lo+k) :: env) ae = off.eval env ae`. The offset here is closed, which is
exactly the case Shor is in — its embedding sits inside the loop body, not around it. -/
theorem loop_conditions_hold (env : VarEnv) : loopGenerated.draft.conditions env := by
  qppm_discharge_conditions [ctx]

/-- ★★★★ **AND A PRODUCER CERTIFICATE FOR IT.** -/
theorem looped_embed_is_checked (env : VarEnv) :
    ScopedPacketProducer.Checked ctx.gs ctx.compilerGs ctx.cfg ctx.ae ctx.dim ctx.D 12
      env ⟨.lit 0, []⟩ loopGenerated.draft.after 0 ctx.M
      (loopGenerated.draft.lo env) (loopGenerated.draft.hi env)
      loopSource loopGenerated.stage.out (loopGenerated.draft.bounds env) :=
  loopGenerated.checked env (loop_conditions_hold env)

#verify_clean embedded_program_drafts
#verify_clean target_is_an_embed
#verify_clean unembedded_target_differs
#verify_clean conditions_hold
#verify_clean embedded_program_is_checked
#verify_clean looped_embed_drafts
#verify_clean looped_target_shape
#verify_clean loop_conditions_hold
#verify_clean looped_embed_is_checked

end FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeEmbedFrontend
