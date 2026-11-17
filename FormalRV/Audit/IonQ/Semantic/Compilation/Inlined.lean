import FormalRV.Audit.IonQ.Semantic.Bindings.Source
import FormalRV.Descent.Passes.MapInline.MapInlineSound
import FormalRV.Descent.Passes.MapInline.MapInlineReflect
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# The inlined IonQ source

The OCaml driver `prepare_mapped_qppm` inlines the calls placed by non-affine maps (`Map_inline`;
here the placements `tri`, `triS`, `cmpMap`, `triPad` and `pick3` of the measured adder's cells and
of the release cells) before the verified pass chain.  Its Lean mirror
(`Descent/Passes/MapInline.mapInline`) does the same to the parsed source, checked by the kernel:

* `mapInline_iq`: the parsed source (`iqGadgets`, `iqProgram`) inlines to `iqInlinedGadgets`,
  `iqInlinedProgram`;
* `side_conditions`: the source is in the shapes the soundness theorem covers (no reversed calls,
  `#i` only inside maps, no implicit read named like a formal);
* `inlined_gAt`: every command the inlined source eventually lowers to is one the source does
  (`MapInlineSound.mapInline_gAt`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.MapInline
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets iqProgram)

/-- The inlined gadgets. -/
def iqInlinedGadgets : GadgetEnv := ((mapInline iqGadgets iqProgram).map Prod.fst).getD []

/-- The inlined program body. -/
def iqInlinedProgram : Circ := ((mapInline iqGadgets iqProgram).map Prod.snd).getD .skip

/-- **The Lean mirror of `Map_inline` inlines the source.** -/
theorem mapInline_iq : mapInline iqGadgets iqProgram = some (iqInlinedGadgets, iqInlinedProgram) := by
  qppm_kernel_rfl

/-- The program body is unchanged by the inlining: it places nothing by a non-affine map. -/
theorem inlined_program : iqInlinedProgram = iqProgram := by
  qppm_kernel_rfl

/-- The conditions of map inlining's soundness, on the source: the covered shapes, no implicit read
named like a formal, `#i` only inside maps. -/
theorem side_conditions :
    libOKB iqGadgets = true ∧ ambientOKB iqGadgets = true ∧ idxOKB iqGadgets = true ∧
      shapeB iqProgram = true ∧ noEmbed iqProgram = true ∧ idxFree iqProgram = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- **Inlining kept the source's meaning**: every command the inlined source eventually lowers
to is one the source eventually lowers to. -/
theorem inlined_gAt (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (C : FormalRV.Framework.BaseCom dim) :
    GAt iqInlinedGadgets ae dim env off iqInlinedProgram C → GAt iqGadgets ae dim env off iqProgram C :=
  mapInline_gAt iqGadgets ae dim mapInline_iq (libOK_of_b side_conditions.1)
    (ambientOK_of_b side_conditions.2.1) (idxOK_of_b side_conditions.2.2.1)
    side_conditions.2.2.2.1 side_conditions.2.2.2.2.1 side_conditions.2.2.2.2.2 env off C

#verify_clean mapInline_iq
#verify_clean side_conditions
#verify_clean inlined_gAt
#verify_clean inlined_program

end FormalRV.Audit.IonQ.Compilation
