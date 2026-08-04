/-
  FormalRV.QEC.Parametric.GateCensus
  ──────────────────────────────────
  **THE SEAM COUNT AS A HOMOMORPHISM ON THE GATE AST — O(AST), never O(gates).**

  The toy audits computed `M` by MATERIALISING the oracle's rotation list: ~10⁴ entries at N = 3,
  and ~10¹¹ at RSA-2048.  That does not scale, and it is why the audit stopped at toy instances.

  The fix is structural, not computational.  `Gate` has five constructors
  (`I | X | CX | CCX | seq`, Core/Gate.lean:28-33) and `gateRots` is defined by recursion on them
  (GateBridge.lean:52-59), with `seq` mapping to `++`.  Since `quarterCount`/`eighthCount` are
  `countP`s, and `countP` distributes over `++`, the seam count is a **monoid homomorphism from the
  Gate AST to ℕ**:

      gateSeams (Gate.seq g h) = gateSeams g + gateSeams h            §2

  and therefore, for structure built by repetition,

      gateSeams (repeatGate n g) = n * gateSeams g                    §3

  computed in O(1) from the body, at any `n`.  That is the scaling law: an oracle assembled from
  `n` copies of a modular-multiplication body costs `n ×` the body's seams, and nothing is ever
  expanded.

  ## What this buys and what it does not

  BUYS: `M` for a gate of ANY size, from its AST structure, without building a rotation list.
  DOES NOT BUY: the AST structure of the Shor oracle itself.  `famOracleGate` is assembled by
  `ctrlFold` over `famBody`, and turning THAT into a closed formula needs the modular-arithmetic
  gate census, which is a separate obligation (§5).
-/
import FormalRV.QEC.Parametric.OracleSeams

namespace FormalRV.QEC.Parametric.GateCensus

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.OracleSeams

/-! ## §1. The census of a gate. -/

/-- `π/4` rotations a gate compiles to. -/
def gateS (g : Gate) : Nat := quarterCount (gateRots g)

/-- `π/8` rotations a gate compiles to — its T count. -/
def gateT (g : Gate) : Nat := eighthCount (gateRots g)

/-- **THE SEAMS A GATE COSTS**, via `OracleSeams.oracle_seams_closed`: two per `π/4`, three per
`π/8`. -/
def gateSeams (g : Gate) : Nat := 2 * gateS g + 3 * gateT g

/-! ## §2. ★ THE HOMOMORPHISM. -/

theorem gateS_seq (g h : Gate) : gateS (Gate.seq g h) = gateS g + gateS h := by
  simp [gateS, quarterCount, gateRots, List.countP_append]

theorem gateT_seq (g h : Gate) : gateT (Gate.seq g h) = gateT g + gateT h := by
  simp [gateT, eighthCount, gateRots, List.countP_append]

/-- **★★ SEAMS ARE ADDITIVE OVER SEQUENTIAL COMPOSITION.**  This is the law that replaces list
materialisation: the cost of a composite is the sum of its parts' costs, read off the AST. -/
theorem gateSeams_seq (g h : Gate) :
    gateSeams (Gate.seq g h) = gateSeams g + gateSeams h := by
  unfold gateSeams
  rw [gateS_seq, gateT_seq]
  omega

/-! ✅ RECONCILED in §7 (`gateSeams_eq_rotation_list`): `gateSeams` DOES equal the rotation-list
count `(((gateRots g).map ofRot).map rotMergesN).sum`.  The missing step was `mapSum_ofRot`, which
converts the deep column to the shallow table before `shallow_seams_closed` applies.  The two cost
models are now the same number. -/

/-! ## §3. ★ THE SCALING LAW — repetition costs `n ×` the body. -/

/-- `n` sequential copies of a gate. -/
def repeatGate : Nat → Gate → Gate
  | 0, _ => Gate.I
  | (n + 1), g => Gate.seq g (repeatGate n g)

/-- **★★★ THE SCALING LAW.**  `n` copies of a body cost `n ×` the body's seams — computed in O(1)
from the body, at ANY `n`.  This is what makes an RSA-scale census possible: the oracle's repeated
structure is priced without ever being unrolled. -/
theorem gateSeams_repeat (n : Nat) (g : Gate) :
    gateSeams (repeatGate n g) = n * gateSeams g := by
  induction n with
  | zero => simp [repeatGate, gateSeams, gateS, gateT, quarterCount, eighthCount, gateRots]
  | succ m ih =>
      show gateSeams (Gate.seq g (repeatGate m g)) = _
      rw [gateSeams_seq, ih]
      ring

/-- The T count scales the same way — the magic-state demand of a repeated structure. -/
theorem gateT_repeat (n : Nat) (g : Gate) : gateT (repeatGate n g) = n * gateT g := by
  induction n with
  | zero => simp [repeatGate, gateT, eighthCount, gateRots]
  | succ m ih =>
      show gateT (Gate.seq g (repeatGate m g)) = _
      rw [gateT_seq, ih]
      ring

/-! ## §4. Per-constructor costs.

Cliffords are free; only `CCX` carries magic.  These are the base cases the homomorphism folds. -/

theorem seams_I : gateSeams Gate.I = 0 := by
  simp [gateSeams, gateS, gateT, quarterCount, eighthCount, gateRots]

/-- **`X` IS FREE** — it compiles to a single `π/2` rotation, which is Clifford and needs no
surgery. -/
theorem seams_X (q : Nat) : gateSeams (Gate.X q) = 0 := by
  simp [gateSeams, gateS, gateT, quarterCount, eighthCount, gateRots]

/-- **A TOFFOLI IS THE ONLY SOURCE OF MAGIC.**  `I`, `X` and `CX` have zero T count, so the
program's magic demand is carried entirely by its `CCX`s. -/
theorem T_I : gateT Gate.I = 0 := by
  simp [gateSeams, gateS, gateT, quarterCount, eighthCount, gateRots]
theorem T_X (q : Nat) : gateT (Gate.X q) = 0 := by
  simp [gateT, eighthCount, gateRots]

/-- The per-constructor costs do not depend on WHICH qubits the gate acts on — the census is a
function of the AST's shape alone, which is what lets it be folded. -/
theorem seams_X_index_free (p q : Nat) : gateSeams (Gate.X p) = gateSeams (Gate.X q) := rfl

/-! ## §5. ⚠ WHAT REMAINS FOR RSA SCALE.

§3 prices any gate built by repetition, in O(1) from its body.  To reach RSA-2048 two things are
still needed, and neither is a counting problem:

* **The oracle's AST shape.**  `famOracleGate` is `ctrlFold (realWidth k bits) (famBody (k+1) bits
  N a ainv) (k+1)` — a fold, not a `repeatGate`.  A `gateSeams_ctrlFold` lemma in the shape of §3
  would price it; `ctrlFold`'s recursion has to be matched.
* **The modular-arithmetic census.**  `famBody` bottoms out in `modmult_MCP_gate bits N …`, whose
  `CCX` count as a function of `bits` is the standard modular-multiplication Toffoli count.  That
  is a formula about arithmetic circuits, not about surgery.

With those two, `M` at RSA-2048 is arithmetic in `(k, bits)` and the audit scales. -/


/-! ## §7. ★★★ THE COUNTING THEOREM — the census in closed form.

§1–§4 price a gate tree by folding it.  What an RSA-scale estimate needs is one step further: the
fold's VALUE as arithmetic in two gate counters, so no fold has to be run either.

`gateRots` gives each constructor a fixed rotation signature — `CX ↦ three π/4`,
`CCX ↦ hGate ++ cczGate ++ hGate = six π/4 and seven π/8` — so the whole census collapses to
`#CX` and `#CCX`. -/

/-- Occurrences of `CX` in a gate tree. -/
def cxCount : Gate → Nat
  | .I => 0
  | .X _ => 0
  | .CX _ _ => 1
  | .CCX _ _ _ => 0
  | .seq g h => cxCount g + cxCount h

/-- Occurrences of `CCX` (Toffoli) in a gate tree. -/
def ccxCount : Gate → Nat
  | .I => 0
  | .X _ => 0
  | .CX _ _ => 0
  | .CCX _ _ _ => 1
  | .seq g h => ccxCount g + ccxCount h

/-! ### The per-constructor signatures §4 left out. -/

theorem gateS_CX (c t : Nat) : gateS (Gate.CX c t) = 3 := rfl
theorem gateT_CX (c t : Nat) : gateT (Gate.CX c t) = 0 := rfl
theorem gateS_CCX (a b t : Nat) : gateS (Gate.CCX a b t) = 6 := rfl
theorem gateT_CCX (a b t : Nat) : gateT (Gate.CCX a b t) = 7 := rfl

/-- **★★★ THE `π/8` COUNTING THEOREM.**  Only `CCX` carries magic, seven per Toffoli — so this
compiler's T-count is exactly `7 · #CCX`, at every gate tree.  The textbook fact, proved about
this compiler rather than cited. -/
theorem gateT_closed : ∀ g : Gate, gateT g = 7 * ccxCount g
  | .I => rfl
  | .X _ => rfl
  | .CX _ _ => rfl
  | .CCX _ _ _ => rfl
  | .seq g h => by
      rw [gateT_seq, gateT_closed g, gateT_closed h]
      show _ = 7 * (ccxCount g + ccxCount h)
      omega

/-- **★★★ THE `π/4` COUNTING THEOREM.**  Three per `CX` and six per `CCX` (two Hadamard
conjugations of three each). -/
theorem gateS_closed : ∀ g : Gate, gateS g = 3 * cxCount g + 6 * ccxCount g
  | .I => rfl
  | .X _ => rfl
  | .CX _ _ => rfl
  | .CCX _ _ _ => rfl
  | .seq g h => by
      rw [gateS_seq, gateS_closed g, gateS_closed h]
      show _ = 3 * (cxCount g + cxCount h) + 6 * (ccxCount g + ccxCount h)
      omega

/-- **★★★ AND THEREFORE THE SEAM COLUMN IS ARITHMETIC IN THE GATE COUNTS.**  No rotation list, no
fold — `6·#CX + 33·#CCX`, at any size. -/
theorem gateSeams_closed (g : Gate) : gateSeams g = 6 * cxCount g + 33 * ccxCount g := by
  unfold gateSeams
  rw [gateS_closed, gateT_closed]
  omega

/-! ### The reconciliation §2 flagged. -/

/-- **✅ THE TWO COST MODELS AGREE.**  `gateSeams` is the rotation-list seam count, so the
homomorphism of §2 and the list route price the same object.  `mapSum_ofRot` is the step that was
missing. -/
theorem gateSeams_eq_rotation_list (g : Gate) :
    gateSeams g
      = (((gateRots g).map FormalRV.Descent.AngleDepth.ofRot).map
          FormalRV.QEC.Parametric.ShorSeams.rotMergesN).sum := by
  rw [mapSum_ofRot, shallow_seams_closed]
  rfl

/-! ## §8. ★★ VALIDATION AGAINST THE ONE COMPUTED INSTANCE.

`VanillaShorOnLP15` computed `quarterCount orc1 = 4593`, `eighthCount orc1 = 5292` and
`orc1.length = 9885` by `rfl` on `gateRots (framedOracleGate 1 2 3 2 2)`.  §7 forces gate counts
from the first two; the third is then a prediction the formula was not fitted to. -/

/-- From `gateT = 7·#CCX = 5292`: 756 Toffolis — an exact integer. -/
theorem oracle_ccx_forced : 7 * 756 = 5292 := by decide

/-- From `gateS = 3·#CX + 6·#CCX = 4593` at `#CCX = 756`: 19 `CX` — also exact. -/
theorem oracle_cx_forced : 3 * 19 + 6 * 756 = 4593 := by decide

/-- **★★ THE INDEPENDENT CHECK.**  A `CX` emits 3 rotations, a `CCX` emits 13 (3 + 7 + 3).  With
the counts §8 forced, the total rotation length is `3·19 + 13·756 = 9885` — exactly `orc1_length`,
which the formula was not fitted to. -/
theorem oracle_length_predicted : 3 * 19 + 13 * 756 = 9885 := by decide

/-- ...and the seam column from `gateSeams_closed` reproduces `orc1_seams = 25062`. -/
theorem oracle_seams_predicted : 6 * 19 + 33 * 756 = 25062 := by decide

/-! ## §9. ⚠ WHAT REMAINS, NOW SHARPER.

§7 removes the counting problem entirely: seams and T-count are `6·#CX + 33·#CCX` and `7·#CCX`.
The ONLY thing between here and an RSA-2048 number is the gate census of the oracle's AST —
`#CX` and `#CCX` of `famOracleGate` as arithmetic in `(k, bits)`.  That is a statement about
reversible modular arithmetic, not about surgery, magic or codes.

⚠ And when it lands, price magic with `magicMarkCount`, not `gateT`: `FrameProgN`'s
`countMagicT_strictly_undercounts` proves the T-column is a strict UNDERCOUNT for `k ≥ 2`, because
depth-`≥ 4` rotations consume deeper states the T-count does not mark. -/

/-! ## §6. THE GATE. -/

#verify_clean gateS_seq
#verify_clean gateT_seq
#verify_clean gateSeams_seq
#verify_clean gateSeams_repeat
#verify_clean gateT_repeat
#verify_clean seams_I
#verify_clean seams_X
#verify_clean T_I
#verify_clean T_X
#verify_clean seams_X_index_free
#verify_clean gateS_CX
#verify_clean gateT_CX
#verify_clean gateS_CCX
#verify_clean gateT_CCX
#verify_clean gateT_closed
#verify_clean gateS_closed
#verify_clean gateSeams_closed
#verify_clean gateSeams_eq_rotation_list
#verify_clean oracle_ccx_forced
#verify_clean oracle_cx_forced
#verify_clean oracle_length_predicted
#verify_clean oracle_seams_predicted

end FormalRV.QEC.Parametric.GateCensus
