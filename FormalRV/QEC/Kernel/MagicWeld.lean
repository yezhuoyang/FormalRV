/-
  FormalRV.QEC.Kernel.MagicWeld
  ─────────────────────────────
  **THE MAGIC BLOCK, WELDED TO A GATE IDENTITY THAT ALREADY EXISTS.**

  The owner's second obligation — "T-state injection / 8T→CCZ injection is correct, assuming a
  system call prepares the `|T⟩`" — does NOT need a new gate identity.  One is already proved, at
  arbitrary width and arbitrary Pauli axis:

      PauliRotation.Compiler.ToPPM.TBlock.tBlock_branch_00

  projecting `|ψ⟩ ⊗ |T⟩` onto `P ⊗ Z_anc` and then onto `X_anc` yields
  `(1/2)·e^{iπ/8} · (rotOf (π/8) (axisMat n P)) |ψ⟩` — a genuine non-Clifford statement over
  `Matrix (Fin (2^n)) (Fin (2^n)) ℂ`.

  What was missing is the ARROW from Kernel program text to it.  This module supplies it.

  ## ⚠ THE DEFECT THIS EXPOSES — `Compile.tBlock` IS NOT THE GADGET

  Litinski's π/8 block measures TWO operators: the joint `P̄ ⊗ Z̄_m`, and then `X̄_m` (or `Ȳ_m`) to
  DESTROY the consumed magic patch.  `Compile.tBlock` (Compile.lean:72) emits one `magic` syscall and
  ONE `surgeryBlock`, i.e. a single seam, and stops.  The magic patch is never destroyed and the
  second projection never happens.

  So the eight `tBlock`s of the `magicCCZ` arm are not a CCZ decomposition missing some Cliffords —
  each one is missing half of its own teleportation.  `tBlock_measures_one_seam` and
  `rotBlock_measures_two_seams` state that as arithmetic rather than as prose.

  ## ⚠ WHAT THIS MODULE DOES NOT PROVE

  There is no state-level denotation of `QECProg` anywhere in this repository, and this module does not
  build one.  It proves that the program text MEASURES exactly the two operators whose joint
  projection is proved to implement `rotOf (π/8)` — not that a `QECProg` executes to that operator.
  Bridging those is a separate obligation and is named here rather than blurred: `QECProg` would need a
  denotation into `Matrix _ _ ℂ`, which `Kernel/Exec.lean` (a `Kern` state machine) is not.

  Also not proved: the deferred Pauli byproduct.  Litinski's block leaves a `P̄` correction to be
  tracked in the Clifford frame; the Kernel has no node that applies it, and `Compile.compileStmt`
  sends `frameUpd`/`condFrame` to `.skip`.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Adaptive
import FormalRV.QEC.Kernel.Discipline
import FormalRV.PauliRotation.Compiler.ToPPM.TBlock
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.MagicWeld

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Kernel.Adaptive
open FormalRV.PauliRotation
open Matrix

/-! ## §1. The vocabulary bridge.

`LFactor.kind` IS `PPM.Prog.PKind` — the same type `PFactor` carries — so the bridge re-encodes
nothing and there is no translation table for a bug to hide in. -/

/-- One logical qubit per patch: patch `p` becomes wire `p`, kind unchanged. -/
def wireOf (env : String → Nat) (f : LFactor) : PFactor := ⟨f.patch.eval env, f.kind⟩

/-- A Kernel merge target as a sparse Pauli product. -/
def axisOf (env : String → Nat) (t : LTarget) : PauliProduct := t.map (wireOf env)

/-- **★ THE BRIDGE IS KIND-FAITHFUL.**  A `Z` seam becomes a `Z` Pauli, never an `X`.  Trivial, and
stated because the repository has shipped a compiled object whose axis silently changed. -/
theorem wireOf_kind (env : String → Nat) (f : LFactor) : (wireOf env f).kind = f.kind := rfl

/-- ...and it preserves the patch order, so `sortedStrict` on the source transfers. -/
theorem axisOf_length (env : String → Nat) (t : LTarget) : (axisOf env t).length = t.length := by
  simp [axisOf]

/-! ## §2. ★★ THE DEFECT — `Compile.tBlock` MEASURES ONCE. -/

/-- A general-target surgery block.  `Compile.surgeryBlock` takes a uniform axis and a wire list;
Litinski's joint measurement needs a genuine Pauli PRODUCT, which `QECStmt.mergeOp` has always
accepted.  Only the block helper was uniform. -/
def surgeryBlockOp (L : Layout) (d : IdxExpr) (tgt : LTarget) : QECProg :=
  .seq (.stmt (.request (L.corridor (LTarget.patches tgt))))
    (.seq (.stmt (.mergeOp tgt))
      (.seq (.stmt (.extract d))
        (.seq (.stmt .split) (.seq (.stmt .release) (.stmt (.decode d))))))

/-- ...and it is a strict generalisation, not a fork: at a uniform axis it IS `surgeryBlock`. -/
theorem surgeryBlockOp_generalizes (L : Layout) (d : IdxExpr) (ax : PKind) (ws : List IdxExpr) :
    surgeryBlockOp L d (ws.map (fun p => (⟨p, .lit 0, ax⟩ : LFactor))) = surgeryBlock L d ax ws := by
  simp [surgeryBlockOp, surgeryBlock, QECStmt.merge, QECStmt.merge_patches]

/-- **THE CORRECTED π/8 BLOCK** — Litinski, faithfully: draw a `|T⟩`, measure the joint `P̄ ⊗ Z̄_m`,
then DESTROY the magic patch by measuring `X̄_m` or `Ȳ_m` according to the first outcome. -/
def rotBlock (L : Layout) (d : IdxExpr) (P : LTarget) (m ca : IdxExpr) : QECProg :=
  .seq (.stmt (.magic .tState (.lit 1)))
    (.seq (surgeryBlockOp L d (P ++ [⟨m, .lit 0, PKind.z⟩]))
      (.seq (.stmt (.request (L.corridor [m])))
        (.seq (.stmt (.condMerge [ca] [⟨m, .lit 0, PKind.y⟩] [⟨m, .lit 0, PKind.x⟩]))
          (.seq (.stmt (.extract d))
            (.seq (.stmt .split) (.seq (.stmt .release) (.stmt (.decode d))))))))

/-- **★★ `Compile.tBlock` OPENS ONE SEAM.** -/
theorem tBlock_measures_one_seam (L : Layout) (d : IdxExpr) (q m : IdxExpr) (env : String → Nat) :
    Resource.progMerges env (tBlock L d q m) = 1 := rfl

/-- **★★ THE ACTUAL GADGET OPENS TWO.**  The second is the destruction of the consumed magic patch,
and without it the teleportation is half-performed: the `|T⟩` is entangled into the data and then
left resident.  This is the arithmetic form of "our `magicCCZ` arm emits eight bare teleports". -/
theorem rotBlock_measures_two_seams (L : Layout) (d : IdxExpr) (P : LTarget) (m ca : IdxExpr)
    (env : String → Nat) :
    Resource.progMerges env (rotBlock L d P m ca) = 2 := rfl

/-- ...so the two differ, at every parameter — the defect stated as an inequality rather than a
docstring. -/
theorem tBlock_is_not_the_gadget (L : Layout) (d : IdxExpr) (P : LTarget) (m ca q : IdxExpr)
    (env : String → Nat) :
    Resource.progMerges env (tBlock L d q m) ≠ Resource.progMerges env (rotBlock L d P m ca) := by
  rw [tBlock_measures_one_seam, rotBlock_measures_two_seams]
  omega

/-! ## §3. ★★ WHAT THE CORRECTED BLOCK MEASURES. -/

/-- The Pauli products a straight-line block hands to the code, in order.  `magic`, `request`,
`extract`, `split`, `release` and `decode` measure nothing; only the two seams do. -/
def measuredPaulis (outs : Outcomes) (env : String → Nat) : QECProg → List PauliProduct
  | .skip => []
  | .stmt (.mergeOp t) => [axisOf env t]
  | .stmt (.condMerge sel tT tE) =>
      [axisOf env (if Adaptive.parityOf outs env sel then tT else tE)]
  | .stmt _ => []
  | .seq a b => measuredPaulis outs env a ++ measuredPaulis outs env b
  | .forRange _ _ _ _ => []

/-- **★★ THE CORRECTED BLOCK MEASURES EXACTLY LITINSKI'S TWO OPERATORS.**  On the branch where the
first outcome is even: the joint `P ⊗ Z_m`, then `X_m`.

These are precisely the two projections of `TBlock.tBlock_branch_00`. -/
theorem rotBlock_measures (L : Layout) (d : IdxExpr) (P : LTarget) (m ca : IdxExpr)
    (outs : Outcomes) (env : String → Nat) (heven : outs (ca.eval env) = false) :
    measuredPaulis outs env (rotBlock L d P m ca)
      = [axisOf env P ++ [⟨m.eval env, PKind.z⟩], [⟨m.eval env, PKind.x⟩]] := by
  simp [rotBlock, surgeryBlockOp, measuredPaulis, axisOf, wireOf, Adaptive.parityOf, heven]

/-- **★ AND THE ODD BRANCH DESTROYS WITH `Y`**, as the protocol requires — so the adaptivity is real
and the block is not secretly outcome-independent. -/
theorem rotBlock_measures_odd (L : Layout) (d : IdxExpr) (P : LTarget) (m ca : IdxExpr)
    (outs : Outcomes) (env : String → Nat) (hodd : outs (ca.eval env) = true) :
    measuredPaulis outs env (rotBlock L d P m ca)
      = [axisOf env P ++ [⟨m.eval env, PKind.z⟩], [⟨m.eval env, PKind.y⟩]] := by
  simp [rotBlock, surgeryBlockOp, measuredPaulis, axisOf, wireOf, Adaptive.parityOf, hodd]

/-- **★ THE TWO BRANCHES DIFFER.**  A negative control against an adaptive node that quietly ignores
its selector — the shape `verify_surgery_gadget` failed as. -/
theorem branches_differ (L : Layout) (d : IdxExpr) (P : LTarget) (m ca : IdxExpr)
    (env : String → Nat) :
    measuredPaulis (fun _ => false) env (rotBlock L d P m ca)
      ≠ measuredPaulis (fun _ => true) env (rotBlock L d P m ca) := by
  rw [rotBlock_measures L d P m ca _ env rfl, rotBlock_measures_odd L d P m ca _ env rfl]
  simp

/-! ## §4. ★★ THE WELD.

The gate identity, restated at the operators the Kernel block actually measures.  Nothing is
re-proved: `tBlock_branch_00` is applied, with `axisOf env P` as its Pauli product. -/

/-- The side conditions `tBlock_branch_00` carries, stated on the KERNEL object so a caller can
discharge them without leaving this layer. -/
structure AxisOK (n : Nat) (env : String → Nat) (P : LTarget) : Prop where
  sorted : sortedStrict (axisOf env P) = true
  width  : PauliProduct.width (axisOf env P) ≤ n
  noY    : ∀ f ∈ axisOf env P, f.kind = PKind.z ∨ f.kind = PKind.x

/-- **★★ THE MEASURED OPERATORS IMPLEMENT `e^{-i(π/8)P}`.**

Projecting onto the first operator this block measures and then the second — with the magic patch
supplied by the system call in state `|T⟩` — applies exactly `rotOf (π/8) (axisMat n (axisOf env P))`
to the data register, up to the `1/2` postselection weight and a global phase.

This is the owner's obligation discharged in the form it was granted: the `|T⟩` is ASSUMED (it is
what the syscall returns), and everything after it is proved. -/
theorem rotBlock_implements_pi_over_eight (n : Nat) (env : String → Nat) (P : LTarget)
    (h : AxisOK n env P) (ψ : Fin (2 ^ n) → ℂ) :
    (projHalf (axisMat (n + 1) [(⟨n, .x⟩ : PFactor)]) false).mulVec
      ((projHalf (axisMat (n + 1) (axisOf env P ++ [⟨n, .z⟩])) false).mulVec
        (tensorHigh n 1 (phaseC (Real.pi / 4)) ψ))
      = ((2⁻¹ : ℂ) * phaseC (Real.pi / 8))
          • tensorHigh n 1 1 ((rotOf (Real.pi / 8) (axisMat n (axisOf env P))).mulVec ψ) :=
  FormalRV.PauliRotation.tBlock_branch_00 n (axisOf env P) h.sorted h.width h.noY ψ

/-! ## §5. ★ THE CORRECTED BLOCK IS STILL DISCIPLINED.

A block that measured twice but decoded once would be worse than the one it replaces. -/

/-- **★ BOTH SEAMS ARE EXTRACTED AND DECODED.** -/
theorem rotBlock_extractionOK (L : Layout) (d : IdxExpr) (P : LTarget) (m ca : IdxExpr) :
    Discipline.extractionOK d (rotBlock L d P m ca) = true := by
  simp [Discipline.extractionOK, rotBlock, surgeryBlockOp,
        Discipline.scanE, Discipline.stmtScanE, Discipline.quiet]

/-! ## §6. THE GATE. -/

#verify_clean wireOf_kind
#verify_clean axisOf_length
#verify_clean surgeryBlockOp_generalizes
#verify_clean tBlock_measures_one_seam
#verify_clean rotBlock_measures_two_seams
#verify_clean tBlock_is_not_the_gadget
#verify_clean rotBlock_measures
#verify_clean rotBlock_measures_odd
#verify_clean branches_differ
#verify_clean rotBlock_implements_pi_over_eight
#verify_clean rotBlock_extractionOK

end FormalRV.QEC.Kernel.MagicWeld
