/-
  FormalRV.QParamQEC.LayoutPins
  ───────────────────────────────
  **PINS FOR `Layout` — the addressing controls, and the idle-resource laws.**

  Sibling of `Layout.lean` (house rule: spec ⟂ proof).  No `native_decide`.

  ⚠ **Nothing large is instantiated.**  Per the standing rule — and the 647 s kernel crash that
  taught it — the scale laws in §3 are proved PARAMETRICALLY, and the concrete pins use
  `rotatedSurface 3` and Steane.  The GE2021-scale number (10 000 patches at `d = 27`) is computed
  by `scripts/validation/check_qec_resource_model.py`, not by the kernel.

  ## The control that matters most

  §2's `xWtAt_out_of_range_is_none`.  `ResourceModel.xLogicalWt` returns `0` past the end of a
  logical basis, so an out-of-range address would price a surgery at **zero ancillas** — a silent
  free lunch, and exactly the `.getD`-shaped vacuity this repository keeps finding.  `xWtAt` is
  `Option`-valued precisely to make that unrepresentable, and this theorem is the proof it works.
-/
import FormalRV.QParamQEC.Layout
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Logical

namespace FormalRV.QParamQEC

open FormalRV.QEC FormalRV.QEC.Codes.Surface QecDecl

/-- A small declaration: four distance-3 surface patches and two Steane blocks. -/
def demoDecl : QecDecl :=
  ⟨[⟨"P", 4, rotatedSurface 3, 1⟩, ⟨"S", 2, steaneCSS, 1⟩]⟩

/-! ## §1. The declaration's idle footprint, concretely.

`P`: 4 × (9 data + 8 ancilla) = 68.  `S`: 2 × (7 + 6) = 26.  Total 94. -/

theorem demo_totalPhys : totalPhys demoDecl = 94 := rfl
theorem demo_totalLogical : totalLogical demoDecl = 6 := rfl

/-- Idle CNOTs per round: `4×24 + 2×24 = 144`, spent whether or not anything is computing. -/
theorem demo_idle_per_round : idleCxOver demoDecl 1 = 144 := rfl
theorem demo_idle_over_ten_rounds : idleCxOver demoDecl 10 = 1440 := rfl

/-! ## §2. ★★ THE ADDRESSING CONTROLS.

A checker that accepted everything would satisfy `demo_addr_ok` alone.  The three refusals are
what give it teeth, and the fourth theorem is the one that matters. -/

theorem demo_addr_ok : addrOK demoDecl ⟨"P", 3, 0⟩ = true := rfl

/-- Block index past the declared count is REFUSED. -/
theorem demo_addr_block_out_of_range : addrOK demoDecl ⟨"P", 4, 0⟩ = false := rfl

/-- Logical index past `k` is REFUSED — `k = 1` for a surface patch, so `[1]` does not exist. -/
theorem demo_addr_logical_out_of_range : addrOK demoDecl ⟨"P", 0, 1⟩ = false := rfl

/-- An undeclared family is REFUSED. -/
theorem demo_addr_unknown_family : addrOK demoDecl ⟨"Q", 0, 0⟩ = false := rfl

/-- **★★ THE SILENT-ZERO CONTROL.**  An out-of-range logical index yields `none`, NOT a weight of
`0`.  `xLogicalWt` would return `0` here (`List.getD` past the end), which would price the surgery
at zero ancillas — free, and wrong.  `Option` makes that unrepresentable. -/
theorem xWtAt_out_of_range_is_none : xWtAt demoDecl ⟨"P", 0, 1⟩ = none := rfl

/-- And the same for an undeclared family, where a flat model would also read `0`. -/
theorem xWtAt_unknown_family_is_none : xWtAt demoDecl ⟨"Q", 0, 0⟩ = none := rfl

/-- ⚠ The gap the control closes, made explicit: the RAW function does return `0` out of range. -/
theorem raw_xLogicalWt_is_zero_out_of_range : xLogicalWt (rotatedSurface 3) 1 = 0 := rfl

/-! ## §3. ★ THE SCALE LAWS — parametric, so no large code is ever instantiated.

These are what let a 10 000-patch declaration be priced without the kernel touching a `d = 27`
check matrix.  The concrete GE2021-scale numbers come from the Python cross-check. -/

/-- **A one-family declaration costs `count × patchPhys`.** -/
theorem totalPhys_single (f : BlockFamily) :
    totalPhys ⟨[f]⟩ = f.count * patchPhys f.code := by
  simp [totalPhys, familyPhys]

/-- **Idle cost is linear in duration** — the statement that makes duration a QEC-layer quantity. -/
theorem idleCxOver_linear (D : QecDecl) (T : Nat) :
    idleCxOver D T = T * idleCxOver D 1 := by
  simp [idleCxOver, Nat.mul_assoc]

/-- **Idle cost is linear in block count**, so 10 000 patches cost 10 000× one patch — the fact
that makes the idle term dominate at scale. -/
theorem familyCxPerRound_scales (nm : String) (c : CSSCode) (k n : Nat) :
    familyCxPerRound ⟨nm, n, c, k⟩ = n * familyCxPerRound ⟨nm, 1, c, k⟩ := by
  simp [familyCxPerRound]

end FormalRV.QParamQEC
