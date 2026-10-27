import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Descent.Passes.MapInline.MapInlineSound
import FormalRV.Descent.Passes.MapInline.MapInlineReflect
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# The inlined Jacinto2026 source

The OCaml driver `prepare_mapped_qppm` inlines the adder's non-affine placements (`Map_inline`)
before the verified pass chain.  Its Lean mirror (`Descent/Passes/MapInline.mapInline`) does the
same to the parsed source, checked by the kernel:

* `mapInline_jc`: the parsed source (`jcGadgets`, `jcProgram`) inlines to `jcInlinedGadgets`,
  `jcInlinedProgram`; only `jcAdder`'s body changes, and the program body not at all
  (`inlined_program`);
* `inlined_lit`: the inlined gadgets as the literal list `jcInlinedLit` (`gadgets_eval_def`),
  which the admission proofs read;
* `inlined_gAt`: every command the inlined source eventually lowers to is one the source does
  (`MapInlineSound.mapInline_gAt`, its conditions decided here: `side_conditions`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.MapInline
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets jcProgram)

/-- The inlined gadgets. -/
def jcInlinedGadgets : GadgetEnv := ((mapInline jcGadgets jcProgram).map Prod.fst).getD []

/-- The inlined program body. -/
def jcInlinedProgram : Circ := ((mapInline jcGadgets jcProgram).map Prod.snd).getD .skip

/-- ★ **The Lean mirror of `Map_inline` inlines the source.** -/
theorem mapInline_jc : mapInline jcGadgets jcProgram = some (jcInlinedGadgets, jcInlinedProgram) := by
  qppm_kernel_rfl

-- The inlined gadgets as a literal list, for the proofs that read their bodies.
gadgets_eval_def jcInlinedLit := (mapInline jcGadgets jcProgram).map Prod.fst

theorem inlined_lit : jcInlinedGadgets = jcInlinedLit := by
  have h : (mapInline jcGadgets jcProgram).map Prod.fst = some jcInlinedLit := by qppm_kernel_rfl
  unfold jcInlinedGadgets
  rw [h]
  rfl

/-- The program body is unchanged by the inlining: it places nothing. -/
theorem inlined_program : jcInlinedProgram = jcProgram := by
  qppm_kernel_rfl

/-- The conditions of map inlining's soundness, on the source: the covered shapes, no implicit read
named like a formal, `#i` only inside maps. -/
theorem side_conditions :
    libOKB jcGadgets = true ∧ ambientOKB jcGadgets = true ∧ idxOKB jcGadgets = true ∧
      shapeB jcProgram = true ∧ noEmbed jcProgram = true ∧ idxFree jcProgram = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- ★★★ **Inlining kept the source's meaning**: every command the inlined source eventually lowers
to is one the source eventually lowers to. -/
theorem inlined_gAt (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (C : FormalRV.Framework.BaseCom dim) :
    GAt jcInlinedGadgets ae dim env off jcInlinedProgram C → GAt jcGadgets ae dim env off jcProgram C :=
  mapInline_gAt jcGadgets ae dim mapInline_jc (libOK_of_b side_conditions.1)
    (ambientOK_of_b side_conditions.2.1) (idxOK_of_b side_conditions.2.2.1)
    side_conditions.2.2.2.1 side_conditions.2.2.2.2.1 side_conditions.2.2.2.2.2 env off C

#verify_clean mapInline_jc
#verify_clean side_conditions
#verify_clean inlined_gAt
#verify_clean inlined_lit
#verify_clean inlined_program

end FormalRV.Audit.Jacinto2026.Compilation
