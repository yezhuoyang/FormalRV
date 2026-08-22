/-
  FormalRV.QEC.Surface.StatementsPins
  ───────────────────────────────────
  **SMALL EXAMPLES, SMALLEST FIRST — each with its resource CHECKED.**

  Sibling of `Statements.lean` (house rule: spec ⟂ proof).  No `native_decide`, nothing large
  instantiated: every code here is `rotatedSurface 3` or Steane.

  The progression the owner asked for:

  | § | example | what it is meant to break |
  |---|---|---|
  | 1 | one patch, addressing only          | that an address resolves at all |
  | 2 | memory — extraction, no surgery     | idle cost, the term easiest to forget |
  | 3 | a two-patch merge                   | surgery weight = Σ of ADDRESSED weights |
  | 4 | a multi-logical block               | the logical index actually selecting |
  | 5 | ★ the refusals                      | that an illegal address costs NOTHING, not zero |

  ⚠ §5 is the one that matters.  Every builder is `Option`-valued so an unresolvable address is an
  ERROR rather than wire `0` with weight `0` — a merge that looks free.
-/
import FormalRV.QEC.Surface.Statements
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Logical

namespace FormalRV.QEC.Surface

open FormalRV.QEC FormalRV.QEC.Codes.Surface FormalRV.QEC.Parametric
open FormalRV.PPM.Prog QecDecl

/-! ## §1. The smallest declaration: two surface patches and one Steane block. -/

/-- `P : 2 x rotatedSurface(3)` (k=1 each), `S : 1 x steane` (k=1). -/
def d1 : QecDecl := ⟨[⟨"P", 2, rotatedSurface 3, 1⟩, ⟨"S", 1, steaneCSS, 1⟩]⟩

/-- Flat indices lay families out consecutively: `P[0][0]=0`, `P[1][0]=1`, then `S[0][0]=2`. -/
theorem d1_flat_P0 : flatIdx d1 ⟨"P", 0, 0⟩ = some 0 := rfl
theorem d1_flat_P1 : flatIdx d1 ⟨"P", 1, 0⟩ = some 1 := rfl
theorem d1_flat_S0 : flatIdx d1 ⟨"S", 0, 0⟩ = some 2 := rfl

/-! ## §2. MEMORY — no surgery at all, only idle syndrome extraction.

The whole cost is what the declaration commits to: `2 × 17 + 1 × 13 = 47` physical qubits, and
`2 × 24 + 1 × 24 = 72` CNOTs every round, forever, with nothing computing. -/

theorem d1_totalPhys : totalPhys d1 = 47 := rfl
theorem d1_idle_per_round : idleCxOver d1 1 = 72 := rfl

/-- ⚠ Over 100 rounds of pure memory: 7 200 CNOTs, and not one of them does any logic. -/
theorem d1_idle_over_100 : idleCxOver d1 100 = 7200 := rfl

/-! ## §3. A TWO-PATCH MERGE — `merge Z[P[0][0]] Z[P[1][0]] -> c[0]`.

The built statement is an ordinary `QecStmtS.meas` over resolved wires `0` and `1`. -/

/-- **The builder emits exactly the expected `QecStmtS`** — positive identification, by `rfl`,
in the shape `Cnot.lean`'s `cnotQEC_shape` uses. -/
theorem d1_merge_shape :
    mergeAt d1 PKind.z [⟨"P", 0, 0⟩, ⟨"P", 1, 0⟩] 0
      = some (QecStmtS.meas (.lit 0) ⟨PKind.z, [.lit 0, .lit 1]⟩) := rfl

/-- Its operator weight is the SUM of the two addressed logical weights — `3 + 3 = 6` at `d = 3`. -/
theorem d1_merge_weight : mergeWt d1 [⟨"P", 0, 0⟩, ⟨"P", 1, 0⟩] = some 6 := rfl

/-- So the chain construction wants `w−1 = 5` ancilla data and `w = 6` ancilla check qubits. -/
theorem d1_merge_ancillas :
    mergeAncData d1 [⟨"P", 0, 0⟩, ⟨"P", 1, 0⟩] = some 5
    ∧ mergeAncCheck d1 [⟨"P", 0, 0⟩, ⟨"P", 1, 0⟩] = some 6 := ⟨rfl, rfl⟩

/-! ## §4. ⚠ A CROSS-CODE MERGE COSTS DIFFERENTLY — surface(3) ⊗ Steane.

`P[0][0]` has X-weight 3, `S[0][0]` has X-weight 3 as well here, but the two live in DIFFERENT
codes, and §5 of `QEC_SURFACE_DESIGN.md` records that a cross-code joint measurement needs two
ancilla systems plus a BRIDGE.  ⚠ `mergeWt` below prices only the operator weight; the bridge is
NOT yet modelled, and this theorem is therefore an UNDER-count, stated so it is visible. -/

theorem d1_cross_code_merge_weight :
    mergeWt d1 [⟨"P", 0, 0⟩, ⟨"S", 0, 0⟩] = some 6 := rfl

/-! ## §5. ★★ THE REFUSALS — an illegal address has NO cost, not a zero one. -/

/-- Logical index past `k = 1` is refused by the builder, not silently resolved. -/
theorem merge_refuses_bad_logical :
    mergeAt d1 PKind.z [⟨"P", 0, 1⟩, ⟨"P", 1, 0⟩] 0 = none := rfl

/-- Block index past the declared count is refused. -/
theorem merge_refuses_bad_block :
    mergeAt d1 PKind.z [⟨"P", 2, 0⟩] 0 = none := rfl

/-- An undeclared family is refused. -/
theorem merge_refuses_unknown_family :
    mergeAt d1 PKind.z [⟨"Q", 0, 0⟩] 0 = none := rfl

/-- **★★ AND THE COST IS `none`, NOT `some 0`.**  This is the theorem that stops an illegal merge
looking free: `xLogicalWt` returns `0` out of range, so a non-`Option` model would price this
surgery at zero ancillas and pass every inequality-shaped check. -/
theorem bad_address_has_no_cost_not_zero_cost :
    mergeWt d1 [⟨"P", 0, 1⟩] = none
    ∧ mergeAncData d1 [⟨"P", 0, 1⟩] = none := ⟨rfl, rfl⟩

/-- The refusal is ATTRIBUTABLE: the sibling address IS accepted, so §5 is discriminating rather
than a builder that refuses everything. -/
theorem the_sibling_address_is_accepted :
    mergeAt d1 PKind.z [⟨"P", 0, 0⟩] 0
      = some (QecStmtS.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩) := rfl

/-! ## §6. Frame updates are classical — they build, and they cost no merge. -/

theorem d1_frameUpd_shape :
    frameUpdAt d1 PKind.x [⟨"P", 1, 0⟩] = some (QecStmtS.frameUpd ⟨PKind.x, [.lit 1]⟩) := rfl

theorem d1_condFrame_shape :
    condFrameAt d1 [0] PKind.z [⟨"P", 0, 0⟩]
      = some (QecStmtS.condFrame [.lit 0] ⟨PKind.z, [.lit 0]⟩) := rfl

end FormalRV.QEC.Surface
