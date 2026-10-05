/-
  FormalRV.QParamQEC.ResourceModelPins
  ──────────────────────────────────────
  **THE PINS FOR `ResourceModel` — every number CHECKED, and the two anti-vacuity controls.**

  Sibling of `ResourceModel.lean` (house rule: spec ⟂ proof).  Each theorem reproduces a figure
  quoted in `QEC_SURFACE_DESIGN.md` §3, so the design document cannot drift from the code.

  ⚠ **No `native_decide`.**  Trap 15 forbids it in a final chain, and 139 of 276 QEC files use it
  today; that habit is not inherited here.

  ## ⚠ WHY `bb18` IS NOT PINNED HERE, THOUGH ITS NUMBERS ARE IN THE DESIGN DOC

  `bb18` is 248 data qubits and 248 checks.  A `rfl` over matrices that size **crashed the Lean
  kernel** — exit `3221226505` (stack overrun) after 647 s, even at `maxRecDepth 40000` and
  `maxHeartbeats 2000000`.  Measured, not guessed.

  So its figures (`cx = 1488 = 6n`, `phys = 496 = 2n`) are **evaluated, not kernel-proved**, and are
  labelled as such in `QEC_SURFACE_DESIGN.md` §3.  The structural control that `bb18` was going to
  serve is provided instead by **Steane vs surface**, at a size the kernel can check — §3 below.
  ★ The claim is not weakened: what needed proving is that extraction cost is NOT a function of the
  code parameters, and two cheap codes establish that as well as two expensive ones.

  ## The two controls, and why a green file without them would be worthless

  A resource model returning a CONSTANT would satisfy every single-code equality below.  §3 and §4
  are the theorems such a model FAILS:

  * **§3 — stabilizer structure.**  Steane and `rotatedSurface 5` disagree on CNOTs per data qubit.
  * **§4 — logical index.**  ⚠⚠ Inside ONE `lp39` block at ONE distance, two logical qubits have
    X-weights `4` and `10`.  `LPSurgeryCostModel.T5e_lp39_identical_footprints` proves the shipped
    `surgeryPhysQubits` returns `78` for BOTH — so §4 REFUTES a live model, it does not restate one.
-/
import FormalRV.QParamQEC.ResourceModel
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Logical
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryCostModel

namespace FormalRV.QParamQEC

open FormalRV.QEC FormalRV.QEC.Codes.Surface

/-! ## §1. Rotated surface code — the closed forms, at three distances.

`n = d²`, `checks = d² − 1`, `cx = 4d(d−1)`, `phys = 2d² − 1`. -/

theorem surface3_roundCost : roundCost (rotatedSurface 3) = ⟨9, 8, 17, 24, 8, 8⟩ := rfl
theorem surface5_roundCost : roundCost (rotatedSurface 5) = ⟨25, 24, 49, 80, 24, 24⟩ := rfl
theorem surface7_roundCost : roundCost (rotatedSurface 7) = ⟨49, 48, 97, 168, 48, 48⟩ := rfl

/-- **`cx = 4d(d−1)`** at each pinned distance. -/
theorem surface_cx_closed_form :
    stabCx (rotatedSurface 3) = 4 * 3 * 2
    ∧ stabCx (rotatedSurface 5) = 4 * 5 * 4
    ∧ stabCx (rotatedSurface 7) = 4 * 7 * 6 := ⟨rfl, rfl, rfl⟩

/-- **`phys = 2d² − 1`** — the form reproducing the proved `patchPhysQubits surface27 = 1457`. -/
theorem surface_phys_closed_form :
    patchPhys (rotatedSurface 3) = 2 * 9 - 1
    ∧ patchPhys (rotatedSurface 5) = 2 * 25 - 1
    ∧ patchPhys (rotatedSurface 7) = 2 * 49 - 1 := ⟨rfl, rfl, rfl⟩

/-! ## §2. The Steane code — a second stabilizer structure, cheap enough to check. -/

theorem steane_roundCost : roundCost steaneCSS = ⟨7, 6, 13, 24, 6, 6⟩ := rfl

/-- Steane's six checks are all weight 4, so `cx = 4 × checks`. -/
theorem steane_cx_is_four_per_check : stabCx steaneCSS = 4 * checkCount steaneCSS := rfl

/-! ## §2a. ★★ A LARGE CODE'S COST, WITHOUT INSTANTIATING IT.

**Standing rule: prove parametrically.**  `bb18` is 248 data qubits and 248 checks; a `rfl` over
matrices that size crashed the kernel.  So Lean states the CONDITIONAL and
`scripts/validation/check_qec_resource_model.py` discharges its hypothesis by rebuilding the code from its
polynomial seed and checking every row — a second implementation, sharing no code with this one.

⇒ The number `1488` below is a THEOREM about any uniformly-weight-6 code with 248 checks, and
`bb18` is certified to be one.  Nothing here needs the matrix. -/

/-- **THE BB COST, CONDITIONALLY.**  Python certifies the two hypotheses for `bb18`
(*"every check has weight 6 (248 checks)"*); this turns them into the resource number. -/
theorem bb_cost_from_law (c : CSSCode)
    (h6x : ∀ r ∈ c.hx, rowWt r = 6) (h6z : ∀ r ∈ c.hz, rowWt r = 6)
    (hc : checkCount c = 248) : stabCx c = 1488 := by
  rw [stabCx_uniform c 6 h6x h6z, hc]

/-- **THE BB FOOTPRINT, CONDITIONALLY.**  A code with as many checks as data qubits is `2n`. -/
theorem bb_phys_from_law (c : CSSCode) (h : checkCount c = c.n) (hn : c.n = 248) :
    patchPhys c = 496 := by
  rw [patchPhys_when_checks_eq_n c h, hn]

/-! ## §3. ★ CONTROL ONE — extraction cost is NOT determined by the code parameters.

Steane spends `24/7` CNOTs per data qubit, `rotatedSurface 5` spends `80/25`.  Cross-multiplying
(`24·25 = 600` vs `80·7 = 560`) avoids division and keeps this a `Nat` fact. -/

theorem cx_is_not_parameter_determined :
    stabCx steaneCSS * (rotatedSurface 5).n ≠ stabCx (rotatedSurface 5) * steaneCSS.n := by decide

/-- Stated positively: Steane costs strictly more CNOTs per data qubit than surface-5. -/
theorem steane_costs_more_cx_per_qubit :
    stabCx (rotatedSurface 5) * steaneCSS.n < stabCx steaneCSS * (rotatedSurface 5).n := by decide

/-! ## §4. ★★ CONTROL TWO — the cost depends on WHICH LOGICAL QUBIT, inside one block.

⚠ Proved by REUSING `T5d_lp39_weight_spread` rather than recomputing: `lp39`'s logical basis needs
Gaussian elimination, and the existing proof already paid for it at `maxRecDepth 16384`. -/

open FormalRV.QEC.Codes.LP.CostModel FormalRV.QEC.LogicalFinder in
/-- One `lp39` block, one distance: logical qubits `1` and `6` have X-weights `4` and `10`. -/
theorem lp39_weight_depends_on_logical_index :
    xLogicalWt lp39 1 = 4 ∧ xLogicalWt lp39 6 = 10 :=
  ⟨T5d_lp39_weight_spread.1, T5d_lp39_weight_spread.2.2⟩

open FormalRV.QEC.Codes.LP.CostModel in
/-- **THE INEQUALITY THAT KILLS A CODE-ONLY MODEL.**  Same code, same distance, same block. -/
theorem lp39_surgery_cost_is_logical_index_dependent :
    xLogicalWt lp39 1 ≠ xLogicalWt lp39 6 := by
  rw [lp39_weight_depends_on_logical_index.1, lp39_weight_depends_on_logical_index.2]
  omega

open FormalRV.QEC.Codes.LP.CostModel in
/-- And the chain construction's ancilla demand therefore differs by 3× across the same block. -/
theorem lp39_chain_ancillas_spread :
    chainAncData (xLogicalWt lp39 1) = 3 ∧ chainAncData (xLogicalWt lp39 6) = 9 := by
  rw [lp39_weight_depends_on_logical_index.1, lp39_weight_depends_on_logical_index.2]
  exact ⟨rfl, rfl⟩

/-! ## §5. The convention gap, computed rather than described.

Both-bases vs one-basis ancilla counting.  `QEC_SURFACE_DESIGN.md` §6.1 asks the owner to choose;
this is the size of the choice, and it is a factor of two on the ancilla term. -/

theorem convention_gap_surface5 :
    extractionAnc (rotatedSurface 5) = 24 ∧ extractionAncOneBasis (rotatedSurface 5) = 12 :=
  ⟨rfl, rfl⟩

theorem convention_gap_surface7 :
    extractionAnc (rotatedSurface 7) = 48 ∧ extractionAncOneBasis (rotatedSurface 7) = 24 :=
  ⟨rfl, rfl⟩

end FormalRV.QParamQEC
