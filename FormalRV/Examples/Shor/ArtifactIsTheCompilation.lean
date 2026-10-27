import FormalRV.Descent.Passes.P2b.P2b
import FormalRV.Descent.Passes.P2b.P2bSlots
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# `Shor.qppm` and `ShorLegacy.qppm` are `(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` of their `.prog`

Both sides are parses of the stages on disk (`prog_env`/`prog_def` read the source, which is
already past P2a: the reader resolves the record base; `qppm_file_def` reads the artifact).
Neither unit uses `uncompute`, so P2c is the identity on them and the order of
`Progc.elaborate` (bases, record arguments, control elimination, reversal) is the order here.

The slot table is the existing `shSlots` and the program-level scratch the existing `shAnc`
(`Audit/Vanilla/Semantic/Composition/CtrlDescend.lean`); OCaml's `Ctrl_elim.slots` /
`outer_anc` are the same two rows and the same wire.

Every equation is checked by the kernel (`qppm_kernel_rfl`), with no `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)

namespace FormalRV.Examples.Shor.Compilation

prog_env sourceGadgets from "FormalRV/Examples/Shor/Shor.prog"
prog_def sourceProgram from "FormalRV/Examples/Shor/Shor.prog"
qppm_file_def artifact from "FormalRV/Examples/Shor/Shor.qppm"

/-- The unit after P2b. -/
def elaborated : SrcUnit := (ctrlElim shSlots shAnc (sourceGadgets, sourceProgram)).getD ([], .skip)

/-- P2b accepts the unit. -/
theorem ctrlElim_accepts :
    ctrlElim shSlots shAnc (sourceGadgets, sourceProgram) = some elaborated := by
  qppm_kernel_rfl

/-- ★★★ **Every gadget of the artifact is the compilation of the gadget of the same name of the
control-eliminated unit**, in the same order, with the same formals — the 25 source gadgets, then
the 21 `!ctl!` twins. -/
theorem gadgets_are_the_compilation :
    compileGadgets elaborated.1 = some artifact.gadgets := by
  qppm_kernel_rfl

/-- ★★★ **The artifact's program body is the compilation of the control-eliminated program.** -/
theorem program_is_the_compilation :
    (compileK elaborated.2).map printed = some artifact.prog := by
  qppm_kernel_rfl

/-- ★★★ **`Shor.qppm` is `(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` of `Shor.prog`.** -/
theorem artifact_is_the_compilation :
    compileWithCtrl shSlots shAnc (sourceGadgets, sourceProgram) =
      some (artifact.gadgets, artifact.prog) := by
  simp only [compileWithCtrl, ctrlElim_accepts, Option.bind_some, compileUnit,
    gadgets_are_the_compilation, program_is_the_compilation]

/-- ★★ No gadget body of `Shor.qppm`, twin or not, reuses a resource. -/
theorem gadgets_no_reuse (t : PPMGadget) (ht : t ∈ artifact.gadgets)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup :=
  compileWithCtrl_gadgets_no_reuse artifact_is_the_compilation t ht ρ aenv env

/-- ★★ Nor does its program body. -/
theorem program_no_reuse (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv artifact.prog env).Nodup :=
  compileWithCtrl_program_no_reuse artifact_is_the_compilation ρ aenv env

/-- Anti-vacuity: 46 gadgets, of which 21 are twins. -/
theorem artifact_gadget_count :
    artifact.gadgets.length = 46 ∧
      (artifact.gadgets.filter (fun g => isCtl g.name)).length = 21 := by
  constructor <;> qppm_kernel_rfl

/-- Anti-vacuity: P2b is needed — the chain alone refuses the source program. -/
theorem chain_alone_refuses : compileK sourceProgram = none := by
  qppm_kernel_rfl

/-- Anti-vacuity: P2b changed the unit. -/
theorem ctrlElim_added_twins :
    sourceGadgets.length = 25 ∧ elaborated.1.length = 46 ∧ hasCtrl sourceProgram = true ∧
      ctrlCallees sourceProgram = ["modMulMCP"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-! ## The slot table at the unit's witness point

`witness m=4, bits=3, N=3, a=2, ainv=2, rec=19` (the header of `Shor.prog`).  The program is
`[q: rec + m]`, 23 wires. -/

def witness : VarEnv := [("m", 4), ("bits", 3), ("N", 3), ("a", 2), ("ainv", 2), ("rec", 19)]


/-- The control sites of the source program at the witness, as (control, scratch, copied-from). -/
theorem sites_at_witness :
    (sitesTop shSlots shAnc sourceGadgets [] 100 witness sourceProgram).map
        (fun ss => ss.map (fun s => (s.cw, s.anc, s.outer))) =
      some [(0, 23, none), (21, 22, some 0), (19, 20, some 21),
            (1, 23, none), (21, 22, some 1), (19, 20, some 21),
            (2, 23, none), (21, 22, some 2), (19, 20, some 21),
            (3, 23, none), (21, 22, some 3), (19, 20, some 21)] := by
  qppm_kernel_rfl

/-- ★★ **`shSlots`/`shAnc` meet the three conditions on every control site of `Shor.prog` at the
witness**: control ≠ scratch, the controlled body touches neither, no copy is onto its own
control. -/
theorem slots_ok_at_witness :
    slotsOKAt shSlots shAnc sourceGadgets [] 100 witness sourceProgram = true := by
  qppm_kernel_rfl

/-- ★ The source program touches none of the wires P2b adds. -/
theorem slots_fresh_at_witness :
    slotsFreshAt shSlots shAnc sourceGadgets [] 100 witness sourceProgram = true := by
  qppm_kernel_rfl

/-- ★ Every window slot lies inside the declared 23 wires. -/
theorem window_slots_within_at_witness :
    slotsWithinAt shSlots shAnc sourceGadgets [] 100 witness sourceProgram 23 true = true := by
  qppm_kernel_rfl

/-- ⚠ **The program-level scratch `shAnc = m + 4·bits + 7` does not**: at the witness it is wire
23, one past the declared width `rec + m = 23` (and the first record slot).  No rule uses it on
this program — every program-level control is directly over a window — so the artifact never
names it. -/
theorem outer_scratch_outside_at_witness :
    slotsWithinAt shSlots shAnc sourceGadgets [] 100 witness sourceProgram 23 false = false ∧
      slotsWithinAt shSlots shAnc sourceGadgets [] 100 witness sourceProgram 24 false = true := by
  constructor <;> qppm_kernel_rfl

/-- The table `CtrlDescend`'s header warns about: the outer slot at `4·bits + 3`.  The inner copy
address is then the outer control itself. -/
def badSlots : SlotTable
  | "modMulInPlace" =>
      ⟨.add (.mul (.lit 3) (.var "bits")) (.lit 3), .add (.mul (.lit 3) (.var "bits")) (.lit 4)⟩
  | _ =>
      ⟨.add (.mul (.lit 4) (.var "bits")) (.lit 3), .add (.mul (.lit 4) (.var "bits")) (.lit 6)⟩

/-- A table that puts the callee's slot on a wire its body uses. -/
def clashSlots : SlotTable := fun _ => ⟨.lit 0, .lit 1⟩

/-- Anti-vacuity: the check refuses both. -/
theorem bad_slots_refused :
    slotsOKAt badSlots shAnc sourceGadgets [] 100 witness sourceProgram = false ∧
      slotsOKAt clashSlots shAnc sourceGadgets [] 100 witness sourceProgram = false := by
  constructor <;> qppm_kernel_rfl

#verify_clean ctrlElim_accepts
#verify_clean gadgets_are_the_compilation
#verify_clean program_is_the_compilation
#verify_clean artifact_is_the_compilation
#verify_clean gadgets_no_reuse
#verify_clean program_no_reuse
#verify_clean artifact_gadget_count
#verify_clean chain_alone_refuses
#verify_clean ctrlElim_added_twins
#verify_clean sites_at_witness
#verify_clean slots_ok_at_witness
#verify_clean slots_fresh_at_witness
#verify_clean window_slots_within_at_witness
#verify_clean outer_scratch_outside_at_witness
#verify_clean bad_slots_refused

end FormalRV.Examples.Shor.Compilation

namespace FormalRV.Examples.ShorLegacy.Compilation

prog_env sourceGadgets from "FormalRV/Examples/Shor/ShorLegacy.prog"
prog_def sourceProgram from "FormalRV/Examples/Shor/ShorLegacy.prog"
qppm_file_def artifact from "FormalRV/Examples/Shor/ShorLegacy.qppm"

def elaborated : SrcUnit := (ctrlElim shSlots shAnc (sourceGadgets, sourceProgram)).getD ([], .skip)

theorem ctrlElim_accepts :
    ctrlElim shSlots shAnc (sourceGadgets, sourceProgram) = some elaborated := by
  qppm_kernel_rfl

/-- ★★★ Every gadget of `ShorLegacy.qppm`, in order, with its formals. -/
theorem gadgets_are_the_compilation :
    compileGadgets elaborated.1 = some artifact.gadgets := by
  qppm_kernel_rfl

/-- ★★★ The program body of `ShorLegacy.qppm`. -/
theorem program_is_the_compilation :
    (compileK elaborated.2).map printed = some artifact.prog := by
  qppm_kernel_rfl

/-- ★★★ **`ShorLegacy.qppm` is `(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` of `ShorLegacy.prog`.** -/
theorem artifact_is_the_compilation :
    compileWithCtrl shSlots shAnc (sourceGadgets, sourceProgram) =
      some (artifact.gadgets, artifact.prog) := by
  simp only [compileWithCtrl, ctrlElim_accepts, Option.bind_some, compileUnit,
    gadgets_are_the_compilation, program_is_the_compilation]

theorem gadgets_no_reuse (t : PPMGadget) (ht : t ∈ artifact.gadgets)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup :=
  compileWithCtrl_gadgets_no_reuse artifact_is_the_compilation t ht ρ aenv env

theorem program_no_reuse (ρ : Res) (aenv : ArrEnv) (env : VarEnv) :
    (claims ρ aenv artifact.prog env).Nodup :=
  compileWithCtrl_program_no_reuse artifact_is_the_compilation ρ aenv env

theorem artifact_gadget_count :
    artifact.gadgets.length = 46 ∧
      (artifact.gadgets.filter (fun g => isCtl g.name)).length = 21 := by
  constructor <;> qppm_kernel_rfl

theorem chain_alone_refuses : compileK sourceProgram = none := by
  qppm_kernel_rfl

/-- The same witness point (the legacy file declares none; its parameters are the same six). -/
def witness : VarEnv := [("m", 4), ("bits", 3), ("N", 3), ("a", 2), ("ainv", 2), ("rec", 19)]

theorem slots_ok_at_witness :
    slotsOKAt shSlots shAnc sourceGadgets [] 100 witness sourceProgram = true := by
  qppm_kernel_rfl

theorem slots_fresh_at_witness :
    slotsFreshAt shSlots shAnc sourceGadgets [] 100 witness sourceProgram = true := by
  qppm_kernel_rfl

#verify_clean ctrlElim_accepts
#verify_clean gadgets_are_the_compilation
#verify_clean program_is_the_compilation
#verify_clean artifact_is_the_compilation
#verify_clean gadgets_no_reuse
#verify_clean program_no_reuse
#verify_clean artifact_gadget_count
#verify_clean chain_alone_refuses
#verify_clean slots_ok_at_witness
#verify_clean slots_fresh_at_witness

end FormalRV.Examples.ShorLegacy.Compilation
