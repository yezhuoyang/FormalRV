/-
  FormalRV.QEC.Surface.Examples
  ─────────────────────────────
  **THE WORKED EXAMPLES, RUNNABLE — read this file top to bottom.**

  These are the explorations behind `QEC_SURFACE_DESIGN.md`.  They were run in scratch files and
  their FINDINGS were written into the design doc, but the examples themselves were never
  committed — so nobody could re-run them or see how a number was reached.  That is fixed here.

  Everything below is `#eval`: fast compiled evaluation, deliberately NOT kernel `rfl`.  The
  kernel-checked versions of the small cases live in `ResourceModelPins.lean`; the large ones
  cannot be `rfl`-ed at all (a `rfl` over `bb18`'s 248×248 matrices crashed the kernel after
  647 s), which is exactly why the laws are proved parametrically and Python supplies the data.

      lake env lean FormalRV/QEC/Surface/Examples.lean

  ⚠ An `#eval` is EVIDENCE, NOT A PROOF.  Nothing here is a theorem.  Read
  `ResourceModelPins.lean` for what is actually proved.

  ## What each example was for

  | § | example | what it established |
  |---|---|---|
  | 1 | surface memory at d = 3, 5, 7 | the closed forms `cx = 4d(d−1)`, `phys = 2d²−1` |
  | 2 | six codes side by side | ★ cost tracks STABILIZER STRUCTURE, not `(n,k,d)` |
  | 3 | logical operator weights | surgery ancillas `w−1` scale with the operator |
  | 4 | `lp39`, per logical qubit | ★★ the cost depends on WHICH logical qubit, 3× spread |
  | 5 | the convention gap | one-basis vs two-basis ancillas, ~25% of a qubit count |
-/
import FormalRV.QEC.Surface.ResourceModel
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Codes.Surface.RotatedLogical
import FormalRV.QEC.Instances
import FormalRV.QEC.Logical
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryCostModel

namespace FormalRV.QEC.Surface.Examples

open FormalRV.QEC FormalRV.QEC.Surface FormalRV.QEC.Codes.Surface
open FormalRV.QEC.Instances FormalRV.QEC.LogicalFinder

/-! ## §1. A CODE MEMORY — no surgery, only syndrome extraction.

The whole cost of holding a logical qubit and doing nothing.  Read as
`(data, checks, cx/round, phys)`. -/

/-- `(n, checks, cx, phys)` for a code — what one idle patch costs per round. -/
def row (c : CSSCode) : Nat × Nat × Nat × Nat :=
  (c.n, checkCount c, stabCx c, patchPhys c)

#eval ("surface d=3", row (rotatedSurface 3))     -- (9, 8, 24, 17)
#eval ("surface d=5", row (rotatedSurface 5))     -- (25, 24, 80, 49)
#eval ("surface d=7", row (rotatedSurface 7))     -- (49, 48, 168, 97)

/-! The closed forms, checked at each distance: `cx = 4d(d−1)` and `phys = 2d²−1`. -/
#eval (List.range 5).map (fun i =>
  let d := 3 + 2 * i
  (d, stabCx (rotatedSurface d) == 4 * d * (d - 1), patchPhys (rotatedSurface d) == 2 * d * d - 1))

/-! ## §2. ★ SIX CODES SIDE BY SIDE — the cost tracks the STABILIZER STRUCTURE.

This is the table behind the owner's BB-code point.  One `extract` instruction; wildly different
gate counts, and the difference is not predictable from `(n, k, d)`. -/

#eval ("steane     ", row steaneCSS)      -- (7,   6,   24,   13)
#eval ("surface d=5", row (rotatedSurface 5))
#eval ("bb18       ", row bb18)           -- (248, 248, 1488, 496)  — uniform weight-6 checks
#eval ("lp16       ", row lp16)           -- (2610, 1890, 18900, 4500)

/-! ★ **The stabilizer weights themselves** — where the CNOT count comes from.
Surface checks are mixed 2 and 4; BB checks are uniformly 6. -/
#eval ("surface d=3 X-weights", (rotatedSurface 3).hx.map rowWt)   -- [2, 4, 4, 2]
#eval ("bb18 X-weights (first 8)", (bb18.hx.map rowWt).take 8)     -- [6, 6, 6, 6, 6, 6, 6, 6]

/-! CNOTs per DATA QUBIT: `bb18` spends 6, surface-5 spends 3.2.  A model reading only the code
parameters would have to give these the same answer. -/
#eval ("cx per data qubit — bb18 vs surface5",
  (stabCx bb18 * 100 / bb18.n, stabCx (rotatedSurface 5) * 100 / (rotatedSurface 5).n))

/-! ## §3. LOGICAL OPERATOR WEIGHTS — what a surgery's ancilla count scales with.

On the surface code every logical has weight `d`, so `(patches, d)` sees the weight for free.
§4 is where that stops being true. -/

#eval ("surface logical weights at d=3,5,7",
  (rowWt (logicalX 3), rowWt (logicalX 5), rowWt (logicalX 7)))    -- (3, 5, 7)

/-! Chain-construction ancillas for a two-patch merge at `d = 3`: the operator is `Z̄⊗Z̄` of
weight `3+3 = 6`, so `w−1 = 5` ancilla data qubits and `w = 6` ancilla check qubits. -/
#eval ("d=3 two-patch merge: (weight, ancData, ancCheck)",
  (6, chainAncData 6, chainAncCheck 6))

/-! ## §4. ★★ THE ONE THAT CHANGED THE DESIGN — `lp39`, per logical qubit.

ONE code block.  ONE distance.  Seven logical qubits whose X-operators have weights 4…10.

⇒ A gadget cannot carry a constant `resource` block, and the surface MUST write the logical index.
⚠ `LPSurgeryCostModel.T5e_lp39_identical_footprints` proves the shipped `surgeryPhysQubits`
reports **78 for all of them** — so this refutes a live model, it does not merely illustrate. -/

open FormalRV.QEC.Codes.LP.CostModel in
#eval ("lp39 (n, checks)", (lp39.n, checkCount lp39))

open FormalRV.QEC.Codes.LP.CostModel in
#eval ("lp39 X-logical weight, per logical qubit 0..6", xLogicalWts lp39)   -- [6,4,4,4,6,4,10]

open FormalRV.QEC.Codes.LP.CostModel in
/-! The same, as surgery ancilla demand: a 3× spread with the code and distance held fixed. -/
open FormalRV.QEC.Codes.LP.CostModel in
#eval ("lp39 chain ancillas per logical qubit", (xLogicalWts lp39).map chainAncData)
                                                                            -- [5,3,3,3,5,3,9]

/-! ## §5. THE CONVENTION GAP — one basis of extraction ancillas, or two?

The tree counts BOTH (`n + |hx| + |hz|`), reproducing the proved `patchPhysQubits surface27 = 1457`.
Cain–Xu count ONE, *"assuming that the X- and Z-stabilizers are measured sequentially"*.
⚠ Still unruled; this is the size of the choice. -/

#eval ("d=27: both-basis phys vs one-basis phys",
  (patchPhys (rotatedSurface 27),
   (rotatedSurface 27).n + extractionAncOneBasis (rotatedSurface 27)))       -- (1457, 1093)

/-! At 10 000 patches — the GE2021 scale — the convention is worth millions of qubits. -/
#eval ("10 000 patches at d=27, both vs one basis",
  (10000 * patchPhys (rotatedSurface 27),
   10000 * ((rotatedSurface 27).n + extractionAncOneBasis (rotatedSurface 27))))

/-! ## §6. IDLE EXTRACTION DOMINATES — why duration is a QEC-layer quantity.

10 000 blocks holding state, 2 of them in surgery.  The idle syndrome extraction outweighs the
active work by ~5000×, so a resource line that counted only `extract` statements would
under-report syndrome load by three orders of magnitude. -/

#eval ("idle cx/round at 10 000 patches, d=27", 10000 * stabCx (rotatedSurface 27))
#eval ("idle:active block ratio, 2 in surgery", (10000 - 2) / 2)

end FormalRV.QEC.Surface.Examples
