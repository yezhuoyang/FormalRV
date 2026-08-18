/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **M6 + M7 — GE2021'S COHERENT EXPONENT READ, LOWERED AND IDENTIFIED.**

  ## What is CLOSED here

  For ONE exponent group whose ladder starts on an `nA` block boundary (`(m·wExp/nA)·nA = m·wExp`):

      §4 (M6)  the shipped gadget `gIdealIQFTRead` LOWERS: `toBaseCom ⨟ comUnitary` binds to the
               explicit `BaseUCom` fold `readStageU dim gb wExp`, at ANY dim / offset / bindings.
      §2–3(M7) `uc_eval (readStageU dim gb W) = uc_eval (map_qubits (q ↦ gb + (W-1-q))
               (SQIRPort.real_QFTinv_layer.countdown W W))` — the shipped ladder IS the repo's own
               inverse-QFT countdown, with its wires REVERSED.
      §5       the two chained: the CHANNEL of the lowering is that unitary's channel
               (`IQFTStageSpec.IdealReadRealisesRef`'s shape, against a corrected reference), plus
               the corollary that what the ladder is missing relative to `SQIRPort.IQFT W` is
               EXACTLY the bit reversal (`Circ` has no SWAP constructor).

  Both index conventions the audit flagged are reconciled by theorem, not by remark: the mirrored
  control side (`t < g`, angle `g−t`, versus `jc > kk`, angle `jc−kk`) and the OPPOSITE fold
  direction (the shipped `forRange` folds controls INCREASING, `crzFoldUComAt` folds them
  DECREASING) — the latter by `crz_foldl_comm_reverse`, off `ControlledRzCommute.crz_fold_comm_head`.

  ## What is NOT closed — stated as objects, not as prose (§7)

  * **R1** `MirrorIsBitReversalConjugation` — that relabelling by the mirror equals conjugating the
    TRANSLATED circuit by the bit reversal.  §7 proves R1 is exactly sufficient: with it, §3 becomes
    the measured `BR · countdown · BR` (checks C8a/C8b) and the measured `ladder = BR ∘ IQFT`
    (check C1).  Tool: `SwapRelocation.swap_conj_map_qubits`, iterated over the `⌊W/2⌋`
    transpositions of `bit_reversal_swaps W`.  NOT attempted here.
  * **R2** the WHOLE stage `gIdealIQFT` is `forRange "m" 0 numMults (call "gIdealIQFTRead" …)` and
    `Circ.toBaseCom` returns `none` on every `.call` (`call_does_not_lower`, `rfl`).  So composing
    groups into a whole `nA` block — and hence the two-block reference
    `IQFTStageSpec.idealReadRef = (BR_a ⊗ BR_b) ∘ twoRegQFT a b` — needs `Circ.instantiate` first.
    At the shipped schedule this bites: `nA = 4`, `wExp = 2`, so a block is TWO groups, and the
    second one (`m = 1`) is exactly the group the block-alignment hypothesis rejects.

  ⇒ **T1 and T2 of the milestone are NOT claimed.**  What is delivered is T3 generalised: the
  single-group identification, at arbitrary `dim`, `gb`, `W`, instantiated at BOTH shipped
  Ekerå–Håstad blocks (group `0` in block A, group `2` in block B).

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.SignedLoop
import FormalRV.Shor.ProgramAdapters.SignedGadgetContract
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap
import FormalRV.QFT.ControlledRzCommute
import FormalRV.QFT.IQFTCircuitCorrectness.CountdownDecomposition
import FormalRV.QFT.IQFTDef
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.SQIRPort (controlled_Rz map_qubits IQFT bit_reversal_swaps real_QFTinv_layer
  inverse_qft_phase_ladder ladder_loop_step ladder_loop_base countdown_zero countdown_succ
  real_QFTinv_layer_decomp)

set_option autoImplicit false

/-! ## §0. Matrix / list plumbing -/

/-- Accumulator law for a left-multiplying fold. -/
theorem foldl_leftmul_acc {dim : Nat} (g : Nat → Square dim) (l : List Nat) (a : Square dim) :
    l.foldl (fun M k => g k * M) a = (l.foldl (fun M k => g k * M) 1) * a := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, Matrix.one_mul]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (g x * a), ih (g x * 1), Matrix.mul_one, Matrix.mul_assoc]

/-- A LEFT-multiplying fold over `l` is a RIGHT-multiplying fold over `l.reverse`. -/
theorem foldl_leftmul_eq_reverse_rightmul {dim : Nat} (g : Nat → Square dim) :
    ∀ (l : List Nat) (a : Square dim),
      l.foldl (fun M k => g k * M) a = (l.reverse.foldl (fun M k => M * g k) 1) * a := by
  intro l
  induction l with
  | nil => intro a; simp only [List.foldl_nil, List.reverse_nil, Matrix.one_mul]
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih (g x * a), ← Matrix.mul_assoc]

/-- `(List.range W).map (W-1-·)` IS `(List.range W).reverse`. -/
theorem map_sub_range_eq_reverse (W : Nat) :
    (List.range W).map (fun i => W - 1 - i) = (List.range W).reverse := by
  simp [List.range_eq_range', List.reverse_range']

/-- `uc_eval` of a `foldl` of `UCom.seq` is the LEFT-multiplying matrix fold (`seq` applies its
second component last, hence leftmost). -/
theorem uc_eval_foldl_seq {dim : Nat} (U : Nat → BaseUCom dim) :
    ∀ (l : List Nat) (U₀ : BaseUCom dim),
      (uc_eval (l.foldl (fun a k => UCom.seq a (U k)) U₀) : Square dim)
        = l.foldl (fun M k => uc_eval (U k) * M) (uc_eval U₀) := by
  intro l
  induction l with
  | nil => intro U₀; rfl
  | cons x xs ih =>
    intro U₀
    simp only [List.foldl_cons]
    rw [ih (UCom.seq U₀ (U x))]
    rfl

/-- `BaseUCom.SKIP` evaluates to the identity matrix at any positive dimension. -/
theorem uc_eval_skip {dim : Nat} (hdim : 0 < dim) :
    (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := by
  show pad_u dim 0 (rotation 0 0 0) = 1
  rw [rotation_I, pad_u_id hdim]

/-- **A left-multiplying `controlled_Rz` fold equals the right-multiplying one.**  All
`controlled_Rz` gates are diagonal, hence commute (`ControlledRzCommute.controlled_Rz_comm`), so the
product does not depend on the order.  This is what reconciles the shipped ladder's fold direction
(controls INCREASING) with the repo's (controls DECREASING). -/
theorem crz_foldl_comm_reverse {dim : Nat} (G : Nat → Nat × Nat × ℝ) :
    ∀ q : Nat, (∀ j, j < q → (G j).1 < dim ∧ (G j).2.1 < dim ∧ (G j).1 ≠ (G j).2.1) →
      (List.range q).foldl
          (fun M j => uc_eval (controlled_Rz (G j).1 (G j).2.1 (G j).2.2 : BaseUCom dim) * M) 1
        = (List.range q).foldl
          (fun M j => M * uc_eval (controlled_Rz (G j).1 (G j).2.1 (G j).2.2 : BaseUCom dim)) 1 := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro hG
    have ih' := ih (fun j hj => hG j (by omega))
    have hmap : (List.range q).foldl
        (fun M j => uc_eval (controlled_Rz (G j).1 (G j).2.1 (G j).2.2 : BaseUCom dim) * M) 1
      = ((List.range q).map G).foldl
        (fun M s => uc_eval (controlled_Rz s.1 s.2.1 s.2.2 : BaseUCom dim) * M) 1 := by
      rw [List.foldl_map]
    have hcomm := FormalRV.QFT.ControlledRzCommute.crz_fold_comm_head (dim := dim) (G q)
      ((List.range q).map G) (hG q (by omega))
      (fun s hs => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
        exact hG j (by have := List.mem_range.mp hj; omega))
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, List.foldl_nil, ih', ← ih', hmap, hcomm, ← hmap, ih']

/-! ## §1. THE TWO OBJECTS -/

/-- **The wire reversal of ONE `W`-wire window based at machine wire `gb`.**  Local index `q` lands
on `gb + (W-1-q)`.

⚠ This is the reversal of the GROUP's own window.  It coincides with `IQFTStageSpec`'s per-BLOCK
reversal exactly when a group IS a block (`nA = wExp`); at the shipped schedule `nA = 4` and
`wExp = 2`, so a block holds two groups — see §7's R2. -/
def mirrorWire (gb W : Nat) : Nat → Nat := fun q => gb + (W - 1 - q)

/-- **★ `mirrorWire` IS M8's `readIndexMap`, relocated.**  On the window `[0, W)` the wire map used
by the unitary identification is the map `ReadIndexMap` already characterised — here at the
single-block split `a = W`, `b = 0`.  So the reference is not a fresh prover-chosen relabelling.

⚠ **WHICH of M8's properties transfer, precisely** (an earlier version of this docstring overclaimed
and is corrected here).  At `b = 0` `readIndexMap` inherits:
* `readIndexMap_involutive`, `readIndexMap_injOn`, `readIndexMap_surjOn`, `readIndexFin_bijective`
  — these hold for all `a b`, so they transfer; and
* `ReadIndexIsNotIdentity`, via `readIndexIsNotIdentity_iff : … ↔ (2 ≤ a ∨ 2 ≤ b)`, hence exactly
  when `2 ≤ W` — so it does NOT transfer at `W ≤ 1`.

It does **NOT** inherit "≠ the joint reversal": `ReadIndexMap.readIndexIsNotTheJointReversal_iff`
gives `… ↔ BothBlocksNonEmpty a b`, and the same module PROVES
`readIndexIsNotTheJointReversal_fails_when_second_block_empty` — at `b = 0` the per-block and joint
reversals COINCIDE (`jointReversal_isBitReversed_when_second_block_empty`).  That is correct and
expected: with one block there is nothing for a joint reversal to cross.  The per-block/joint
distinction only bites at the two-block split, which is §7's R2, not this single-block window. -/
theorem mirrorWire_is_readIndexMap (gb W q : Nat) (hq : q < W) :
    mirrorWire gb W q = gb + ReadIndexMap.readIndexMap W 0 q := by
  show gb + (W - 1 - q) = gb + (if q < W then W - 1 - q else W + (0 - 1 - (q - W)))
  rw [if_pos hq]

/-- **ONE CELL of the shipped ideal read, as a `BaseUCom`.**  The controlled-phase fold from the
group's EARLIER wires `gb + j` (`j < k`) onto `gb + k`, then the closing Hadamard.  Written in
`toBaseCom`'s own fold shape: a `List.range` `foldl` seeded at `SKIP`. -/
noncomputable def readLadderU (dim gb k : Nat) : BaseUCom dim :=
  UCom.seq
    ((List.range k).foldl
      (fun a j => UCom.seq a
        (controlled_Rz (gb + j) (gb + k) (-(Real.pi / (2 : ℝ) ^ (k - j))))) BaseUCom.SKIP)
    (BaseUCom.H (gb + k))

/-- **The whole one-group read, as a `BaseUCom`** — the outer `forRange "i"` fold of §1's cells. -/
noncomputable def readStageU (dim gb W : Nat) : BaseUCom dim :=
  (List.range W).foldl (fun a k => UCom.seq a (readLadderU dim gb k)) BaseUCom.SKIP

/-- The cell's matrix: the closing Hadamard LAST (leftmost factor), the phase fold first. -/
theorem uc_eval_readLadderU {dim : Nat} (gb k : Nat) (hdim : 0 < dim) :
    (uc_eval (readLadderU dim gb k) : Square dim)
      = uc_eval (BaseUCom.H (gb + k) : BaseUCom dim)
        * ((List.range k).foldl
            (fun M j => uc_eval
              (controlled_Rz (gb + j) (gb + k) (-(Real.pi / (2 : ℝ) ^ (k - j))) : BaseUCom dim) * M)
            1) := by
  show (uc_eval (BaseUCom.H (gb + k) : BaseUCom dim)) * uc_eval _ = _
  rw [uc_eval_foldl_seq
        (fun j => (controlled_Rz (gb + j) (gb + k) (-(Real.pi / (2 : ℝ) ^ (k - j))) : BaseUCom dim))
        (List.range k) BaseUCom.SKIP, uc_eval_skip hdim]

/-! ## §2. ★★★★★★ THE MIRRORED LADDER — the shipped cell IS the repo's inverse-QFT ladder

⚠ THE INDEX CONVENTIONS ARE MIRRORED.  `SQIRPort.inverse_qft_phase_ladder W kk` puts its controls
ABOVE the target (`jc > kk`, angle index `jc - kk`); the shipped Circ cell puts them BELOW
(`j < k`, angle index `k - j`).  Under `q ↦ W-1-q` they correspond, cell `k` ↔ ladder `W-1-k`. -/

/-- The loop-level form: `uc_eval` of the `+mirror`-relabelled ladder loop is `H (gb+k)` times the
RIGHT-multiplying fold of the mirrored controls `j' ∈ [0, W-j)`. -/
theorem uc_eval_map_qubits_ladder_loop_mirror {dim : Nat} (gb W k : Nat) (hk : k < W) :
    ∀ (n j : Nat), W - j = n → W - 1 - k < j →
      (uc_eval (map_qubits (mirrorWire gb W)
          (inverse_qft_phase_ladder.loop W (W - 1 - k) j : BaseUCom W) : BaseUCom dim) : Square dim)
        = uc_eval (BaseUCom.H (gb + k) : BaseUCom dim)
          * ((List.range (W - j)).foldl
              (fun M j' => M * uc_eval
                (controlled_Rz (gb + j') (gb + k)
                  (-(Real.pi / (2 : ℝ) ^ (k - j'))) : BaseUCom dim)) 1) := by
  intro n
  induction n with
  | zero =>
    intro j hj _
    have hjw : ¬ j < W := by omega
    rw [ladder_loop_base W (W - 1 - k) j hjw, hj]
    have hmk : W - 1 - (W - 1 - k) = k := by omega
    show (uc_eval (BaseUCom.H (mirrorWire gb W (W - 1 - k)) : BaseUCom dim) : Square dim) = _
    show (uc_eval (BaseUCom.H (gb + (W - 1 - (W - 1 - k))) : BaseUCom dim) : Square dim) = _
    rw [hmk]
    simp only [List.range_zero, List.foldl_nil, Matrix.mul_one]
  | succ n ih =>
    intro j hj hkj
    have hjw : j < W := by omega
    have hmk : W - 1 - (W - 1 - k) = k := by omega
    have hang : j - (W - 1 - k) = k - (W - 1 - j) := by omega
    rw [ladder_loop_step W (W - 1 - k) j hjw]
    show (uc_eval (UCom.seq
        (map_qubits (mirrorWire gb W)
          (controlled_Rz j (W - 1 - k) (-(Real.pi / (2 : ℝ) ^ (j - (W - 1 - k)))) : BaseUCom W))
        (map_qubits (mirrorWire gb W)
          (inverse_qft_phase_ladder.loop W (W - 1 - k) (j + 1) : BaseUCom W))
          : BaseUCom dim) : Square dim) = _
    show (uc_eval (map_qubits (mirrorWire gb W)
          (inverse_qft_phase_ladder.loop W (W - 1 - k) (j + 1) : BaseUCom W) : BaseUCom dim)
        * uc_eval (map_qubits (mirrorWire gb W)
          (controlled_Rz j (W - 1 - k) (-(Real.pi / (2 : ℝ) ^ (j - (W - 1 - k)))) : BaseUCom W)
            : BaseUCom dim) : Square dim) = _
    rw [ih (j + 1) (by omega) (by omega)]
    show _ * (uc_eval (controlled_Rz (mirrorWire gb W j) (mirrorWire gb W (W - 1 - k))
        (-(Real.pi / (2 : ℝ) ^ (j - (W - 1 - k)))) : BaseUCom dim) : Square dim) = _
    show _ * (uc_eval (controlled_Rz (gb + (W - 1 - j)) (gb + (W - 1 - (W - 1 - k)))
        (-(Real.pi / (2 : ℝ) ^ (j - (W - 1 - k)))) : BaseUCom dim) : Square dim) = _
    rw [hmk, hang, show W - j = (W - (j + 1)) + 1 from by omega, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.mul_assoc,
      show W - 1 - j = W - (j + 1) from by omega]

/-- **★★★★★★ THE SHIPPED CELL *IS* THE REPO'S INVERSE-QFT LADDER, MIRRORED.**

`readLadderU dim gb k` — the lowering of one `(forRange "t" … cphase) ⨾ H` cell — has the same
`uc_eval` as `SQIRPort.inverse_qft_phase_ladder W (W-1-k)` with every wire relabelled by the
per-block reversal `q ↦ gb + (W-1-q)`.  Two conventions are reconciled here: the mirrored control
side (`t < g` versus `jc > kk`) and the OPPOSITE fold direction, the latter via
`crz_foldl_comm_reverse`. -/
theorem readLadderU_is_mirrored_ladder {dim : Nat} (gb W k : Nat) (hk : k < W)
    (hfit : gb + W ≤ dim) :
    (uc_eval (readLadderU dim gb k) : Square dim)
      = uc_eval (map_qubits (mirrorWire gb W)
          (inverse_qft_phase_ladder W (W - 1 - k) : BaseUCom W) : BaseUCom dim) := by
  have hdim : 0 < dim := by omega
  have hloop : (inverse_qft_phase_ladder W (W - 1 - k) : BaseUCom W)
      = inverse_qft_phase_ladder.loop W (W - 1 - k) ((W - 1 - k) + 1) := rfl
  rw [hloop, uc_eval_map_qubits_ladder_loop_mirror gb W k hk k ((W - 1 - k) + 1) (by omega)
        (by omega),
      uc_eval_readLadderU gb k hdim, show W - ((W - 1 - k) + 1) = k from by omega]
  congr 1
  exact crz_foldl_comm_reverse (fun j => (gb + j, gb + k, -(Real.pi / (2 : ℝ) ^ (k - j)))) k
    (fun j hj => ⟨by show gb + j < dim; omega, by show gb + k < dim; omega,
      by show gb + j ≠ gb + k; omega⟩)

/-! ## §3. ★★★★★★ THE STAGE — the shipped one-group read IS the mirrored inverse-QFT countdown -/

/-- The countdown side, as an explicit right-multiplying fold of mirrored cells. -/
theorem uc_eval_map_qubits_countdown_mirror {dim : Nat} (gb W : Nat) (hW : 0 < W)
    (hfit : gb + W ≤ dim) :
    ∀ c, c ≤ W →
      (uc_eval (map_qubits (mirrorWire gb W)
          (real_QFTinv_layer.countdown W c : BaseUCom W) : BaseUCom dim) : Square dim)
        = (List.range c).foldl
            (fun M kk => M * uc_eval (readLadderU dim gb (W - 1 - kk))) 1 := by
  intro c
  induction c with
  | zero =>
    intro _
    rw [countdown_zero]
    show (pad_u dim (mirrorWire gb W 0) (rotation 0 0 0) : Square dim) = _
    show (pad_u dim (gb + (W - 1 - 0)) (rotation 0 0 0) : Square dim) = _
    rw [rotation_I, pad_u_id (show gb + (W - 1 - 0) < dim from by omega)]
    rfl
  | succ c ih =>
    intro hc
    rw [countdown_succ]
    show (uc_eval (UCom.seq
        (map_qubits (mirrorWire gb W) (inverse_qft_phase_ladder W c : BaseUCom W))
        (map_qubits (mirrorWire gb W) (real_QFTinv_layer.countdown W c : BaseUCom W))
          : BaseUCom dim) : Square dim) = _
    show (uc_eval (map_qubits (mirrorWire gb W)
          (real_QFTinv_layer.countdown W c : BaseUCom W) : BaseUCom dim)
        * uc_eval (map_qubits (mirrorWire gb W)
          (inverse_qft_phase_ladder W c : BaseUCom W) : BaseUCom dim) : Square dim) = _
    rw [ih (by omega),
      show (inverse_qft_phase_ladder W c : BaseUCom W)
        = inverse_qft_phase_ladder W (W - 1 - (W - 1 - c)) from by
          rw [show W - 1 - (W - 1 - c) = c from by omega],
      ← readLadderU_is_mirrored_ladder gb W (W - 1 - c) (by omega) hfit,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **★★★★★★ M7 (single group) — THE SHIPPED IDEAL READ *IS* THE INVERSE-QFT COUNTDOWN, MIRRORED.**

`readStageU dim gb W` (the `BaseUCom` the shipped gadget lowers to, §4) has the same `uc_eval` as
the repo's own `SQIRPort.real_QFTinv_layer.countdown W W` with every wire relabelled by the
per-block bit reversal `q ↦ gb + (W-1-q)`.  Neither side is prover-chosen: the left is the program's
lowering, the right is the repo's named inverse-QFT object. -/
theorem readStageU_is_mirrored_countdown {dim : Nat} (gb W : Nat) (hW : 0 < W)
    (hfit : gb + W ≤ dim) :
    (uc_eval (readStageU dim gb W) : Square dim)
      = uc_eval (map_qubits (mirrorWire gb W)
          (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim) := by
  have hdim : 0 < dim := by omega
  rw [uc_eval_map_qubits_countdown_mirror gb W hW hfit W (le_refl W)]
  show (uc_eval ((List.range W).foldl
      (fun a k => UCom.seq a (readLadderU dim gb k)) BaseUCom.SKIP) : Square dim) = _
  rw [uc_eval_foldl_seq (fun k => readLadderU dim gb k) (List.range W) BaseUCom.SKIP,
    uc_eval_skip hdim]
  rw [show (List.range W).foldl
        (fun M kk => M * uc_eval (readLadderU dim gb (W - 1 - kk))) 1
      = ((List.range W).map (fun kk => W - 1 - kk)).foldl
        (fun M k => M * uc_eval (readLadderU dim gb k)) 1 from by rw [List.foldl_map],
    map_sub_range_eq_reverse W,
    foldl_leftmul_eq_reverse_rightmul (fun k => uc_eval (readLadderU dim gb k)) (List.range W) 1,
    Matrix.mul_one]

/-! ## §4. ★★★★★★ M6 — THE LOWERING OF THE SHIPPED GADGET ONTO `readStageU`

⚠ The two loop rules below are RE-DERIVED, not re-invented: they are `SignedLoopGen`'s
`lowersToUnitary_seq` / `lowersToUnitary_forRange_of_cells`, which this module could not import
(that file was mid-edit and its `.olean` stale at the time of writing).  Same statements, same
proofs; when `SignedLoopGen` is importable again these four should be deleted in favour of it. -/

open FormalRV.Shor.ProgramAdapters.SignedBasis (LowersToUnitary comUnitary lowersToUnitary_split
  lowersToUnitary_forRange)

/-- `Circ.seq` composes (re-derivation of `SignedLoopGen.lowersToUnitary_seq`). -/
theorem lowersToUnitary_seq' {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {a b : Circ} {ua ub : BaseUCom dim}
    (ha : LowersToUnitary aenv dim a env off ua)
    (hb : LowersToUnitary aenv dim b env off ub) :
    LowersToUnitary aenv dim (Circ.seq a b) env off (UCom.seq ua ub) := by
  obtain ⟨Ca, hCa, hua⟩ := lowersToUnitary_split ha
  obtain ⟨Cb, hCb, hub⟩ := lowersToUnitary_split hb
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off a b Ca Cb
        hCa hCb]
  simp only [Option.bind_some, comUnitary, hua, hub]

/-- The extractor commutes with a `foldl` of `useq` over arbitrary measurement-free cells. -/
theorem comUnitary_foldl_useq_of_cells' {dim : Nat} (cell : Nat → BaseCom dim)
    (cellU : Nat → BaseUCom dim) (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    ∀ (l : List Nat) (c₀ : BaseCom dim) (u₀ : BaseUCom dim), comUnitary c₀ = some u₀ →
      comUnitary (l.foldl (fun a k => Com.useq a (cell k)) c₀)
        = some (l.foldl (fun a k => UCom.seq a (cellU k)) u₀) := by
  intro l
  induction l with
  | nil => intro c₀ u₀ h; exact h
  | cons k ks ih =>
      intro c₀ u₀ h
      refine ih (Com.useq c₀ (cell k)) (UCom.seq u₀ (cellU k)) ?_
      simp only [comUnitary, h, hcell k]

/-- `forRange` with a cell that need not be a single gate (re-derivation). -/
theorem lowersToUnitary_forRange_of_body' {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (cell : Nat → BaseCom dim) (cellU : Nat → BaseUCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k))
    (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    LowersToUnitary aenv dim (Circ.forRange v lo hi b) env off
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => UCom.seq a (cellU k)) BaseUCom.SKIP) := by
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
        dim aenv env off v lo hi b cell hbody]
  exact comUnitary_foldl_useq_of_cells' cell cellU hcell _ Com.cskip BaseUCom.SKIP rfl

/-- …with the per-cell hypothesis itself a `LowersToUnitary` (re-derivation). -/
theorem lowersToUnitary_forRange_of_cells' {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cellU : Nat → BaseUCom dim)
    (hcell : ∀ k, LowersToUnitary aenv dim b ((v, lo.eval env aenv + k) :: env) off (cellU k)) :
    LowersToUnitary aenv dim (Circ.forRange v lo hi b) env off
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => UCom.seq a (cellU k)) BaseUCom.SKIP) := by
  have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true := by
    intro k
    have h := hcell k
    unfold LowersToUnitary at h
    cases hb : b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
    | none => rw [hb] at h; simp at h
    | some C => rfl
  refine lowersToUnitary_forRange_of_body' aenv env off v lo hi b
    (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k)) cellU
    (fun k => (Option.some_get (hs k)).symm) (fun k => ?_)
  have h := hcell k
  unfold LowersToUnitary at h
  rw [← Option.some_get (hs k), Option.bind_some] at h
  exact h

/-! ### §4a. The shipped gadget's own ASTs, and the ANCHOR -/

/-- `t`'s lower bound — the cross-block clamp, verbatim from the library body. -/
def tLoE : GExpr :=
  GExpr.mul (GExpr.div (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "nA"))
    (GExpr.var "nA")

/-- `t`'s upper bound. -/
def tHiE : GExpr := GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i")

/-- The ladder's control wire. -/
def tCtlE : GExpr := GExpr.add (GExpr.var "expWire") (GExpr.var "t")

/-- The ladder's target wire — and, verbatim, the closing Hadamard's wire. -/
def tTgtE : GExpr :=
  GExpr.add (GExpr.var "expWire")
    (GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i"))

/-- The angle index: the GAP, with no `+1`. -/
def tAngE : GExpr :=
  GExpr.sub (GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i"))
    (GExpr.var "t")

/-- ⚠ **THE ANCHOR (V5).**  The subject term is read out of the shipped gadget library by
`GadgetEnv.find`, not transcribed: `ge2021IdealQFTGadgets`'s `gIdealIQFTRead` body IS the `forRange`
built from the five `GExpr`s above.  If any of them drifts, this `rfl` fails. -/
theorem idealReadBody_is_the_forRange :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find "gIdealIQFTRead").map
        (·.body))
      = some (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "wExp")
          (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE))
            (Circ.H tTgtE))) := rfl

/-- …and that `forRange` IS `Bodies.idealReadBody`, the term the sibling modules name. -/
theorem forRange_is_idealReadBody :
    (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "wExp")
        (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)) (Circ.H tTgtE)))
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody := rfl

/-- The gadget's four scalar parameters, as an environment.  `expWire` is the exponent register's
base wire, `wExp` the group width, `m` the group index, `nA` the Ekerå–Håstad block width. -/
def readEnv (ew W m nAv : Nat) : VarEnv :=
  [("expWire", ew), ("wExp", W), ("m", m), ("nA", nAv)]

/-! ### §4b. The lowering -/

/-- One cell of the shipped read lowers to `readLadderU`. -/
theorem readCell_lowers {dim : Nat} (off ew W m nAv k gb : Nat)
    (hAlign : m * W / nAv * nAv = m * W) (hgb : gb = off + (ew + m * W)) :
    LowersToUnitary [] dim
      (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)) (Circ.H tTgtE))
      (("i", (GExpr.lit 0).eval (readEnv ew W m nAv) [] + k) :: readEnv ew W m nAv) off
      (readLadderU dim gb k) := by
  have hb : ∀ j, (Circ.cphase tCtlE tTgtE tAngE).toBaseCom [] dim
        (("t", tLoE.eval (("i", 0 + k) :: readEnv ew W m nAv) [] + j)
          :: ("i", 0 + k) :: readEnv ew W m nAv) off
      = some (Com.embedU
          (controlled_Rz (gb + j) (gb + k) (-(Real.pi / (2 : ℝ) ^ (k - j))) : BaseUCom dim)) := by
    intro j
    rw [ReadCellLowering.cphase_toBaseCom]
    have h1 : off + tCtlE.eval (("t", tLoE.eval (("i", 0 + k) :: readEnv ew W m nAv) [] + j)
          :: ("i", 0 + k) :: readEnv ew W m nAv) [] = gb + j := by
      show off + (ew + (m * W / nAv * nAv + j)) = gb + j
      omega
    have h2 : off + tTgtE.eval (("t", tLoE.eval (("i", 0 + k) :: readEnv ew W m nAv) [] + j)
          :: ("i", 0 + k) :: readEnv ew W m nAv) [] = gb + k := by
      show off + (ew + (m * W + (0 + k))) = gb + k
      omega
    have h3 : tAngE.eval (("t", tLoE.eval (("i", 0 + k) :: readEnv ew W m nAv) [] + j)
          :: ("i", 0 + k) :: readEnv ew W m nAv) [] = k - j := by
      show m * W + (0 + k) - (m * W / nAv * nAv + j) = k - j
      omega
    rw [h1, h2, h3]
  have hlen : tHiE.eval (("i", 0 + k) :: readEnv ew W m nAv) []
      - tLoE.eval (("i", 0 + k) :: readEnv ew W m nAv) [] = k := by
    show m * W + (0 + k) - m * W / nAv * nAv = k
    omega
  have hinner := lowersToUnitary_forRange (dim := dim) [] (("i", 0 + k) :: readEnv ew W m nAv) off
    "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)
    (fun j => controlled_Rz (gb + j) (gb + k) (-(Real.pi / (2 : ℝ) ^ (k - j)))) hb
  rw [hlen] at hinner
  have hH : LowersToUnitary [] dim (Circ.H tTgtE) (("i", 0 + k) :: readEnv ew W m nAv) off
      (BaseUCom.H (gb + k)) := by
    unfold LowersToUnitary
    rw [ReadCellLowering.H_toBaseCom]
    have h2 : off + tTgtE.eval (("i", 0 + k) :: readEnv ew W m nAv) [] = gb + k := by
      show off + (ew + (m * W + (0 + k))) = gb + k
      omega
    rw [h2]
    rfl
  exact lowersToUnitary_seq' hinner hH

/-- **★★★★★★ M6 — GE2021'S IDEAL EXPONENT READ LOWERS TO `readStageU`.**

The subject term is the SHIPPED gadget (`idealReadBody_is_the_forRange`, `rfl` against
`GadgetEnv.find`).  Side condition: the group starts on an `nA` block boundary, i.e. the ladder's
clamp `(m·wExp / nA)·nA` is `m·wExp` — which is what makes the group's ladder a COMPLETE ladder over
its own `wExp` wires rather than a continuation of an earlier group's. -/
theorem idealReadBody_lowersTo_readStageU {dim : Nat} (off ew W m nAv gb : Nat)
    (hAlign : m * W / nAv * nAv = m * W) (hgb : gb = off + (ew + m * W)) :
    LowersToUnitary [] dim
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
      (readEnv ew W m nAv) off (readStageU dim gb W) := by
  rw [← forRange_is_idealReadBody]
  have h := lowersToUnitary_forRange_of_cells' (dim := dim) [] (readEnv ew W m nAv) off "i"
    (GExpr.lit 0) (GExpr.var "wExp")
    (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)) (Circ.H tTgtE))
    (fun k => readLadderU dim gb k)
    (fun k => readCell_lowers off ew W m nAv k gb hAlign hgb)
  exact h

/-! ## §5. ★★★★★★ M6 ⨟ M7 — THE SHIPPED READ'S CHANNEL, IDENTIFIED -/

/-- **★★★★★★ THE HEADLINE.**  At every block-aligned group, GE2021's coherent exponent read lowers,
and the channel of its lowering IS the channel of the repo's inverse-QFT countdown
`SQIRPort.real_QFTinv_layer.countdown W W` with every wire relabelled by the per-block bit reversal
`q ↦ gb + (W-1-q)`.

Same shape as `IQFTStageSpec.IdealReadRealisesRef`: the lowering witness is existential, both sides
are determined objects, and the two degeneracy conditions the numerics exposed (`0 < W`, and the
register fitting inside `dim`) are hypotheses rather than remarks. -/
theorem idealRead_realises_mirrored_countdown {dim : Nat} (off ew W m nAv gb : Nat)
    (hAlign : m * W / nAv * nAv = m * W) (hgb : gb = off + (ew + m * W))
    (hW : 0 < W) (hfit : gb + W ≤ dim) :
    ∃ C : BaseCom dim,
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody.toBaseCom [] dim
          (readEnv ew W m nAv) off = some C
      ∧ BaseCom.c_eval C
        = BaseCom.c_eval (Com.embedU (map_qubits (mirrorWire gb W)
            (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim)) := by
  have hdim : 0 < dim := by omega
  obtain ⟨C, hC, hu⟩ := lowersToUnitary_split
    (idealReadBody_lowersTo_readStageU (dim := dim) off ew W m nAv gb hAlign hgb)
  refine ⟨C, hC, ?_⟩
  funext ρ
  rw [FormalRV.Shor.ProgramAdapters.SignedBasis.c_eval_of_comUnitary hdim C _ hu,
    FormalRV.Shor.ProgramAdapters.SignedBasis.c_eval_of_comUnitary hdim
      (Com.embedU (map_qubits (mirrorWire gb W)
        (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim)) _ rfl,
    readStageU_is_mirrored_countdown gb W hW hfit]

/-- **★★★★★ …AND WHAT IS MISSING RELATIVE TO A FULL INVERSE QFT IS EXACTLY THE BIT REVERSAL.**

`Circ` HAS NO SWAP CONSTRUCTOR, so the shipped ladder cannot emit `SQIRPort.bit_reversal_swaps`.
This states the consequence as an equation against the repo's named `SQIRPort.IQFT`: the shipped
stage, PRECEDED by the (mirrored) bit reversal, is the mirrored inverse QFT.  Matches the measured
check C6c ("even on a single block the stage differs from `IQFT n` by exactly the bit reversal"). -/
theorem mirrored_IQFT_is_readStage_after_bitReversal {dim : Nat} (gb W : Nat) (hW : 0 < W)
    (hfit : gb + W ≤ dim) :
    (uc_eval (map_qubits (mirrorWire gb W) (IQFT W : BaseUCom W) : BaseUCom dim) : Square dim)
      = uc_eval (readStageU dim gb W)
        * uc_eval (map_qubits (mirrorWire gb W)
            (bit_reversal_swaps W : BaseUCom W) : BaseUCom dim) := by
  rw [readStageU_is_mirrored_countdown gb W hW hfit]
  show (uc_eval (map_qubits (mirrorWire gb W)
      (real_QFTinv_layer W : BaseUCom W) : BaseUCom dim) : Square dim) = _
  rw [real_QFTinv_layer_decomp W]
  rfl

/-! ## §6. ⚠ ANTI-VACUITY — every hypothesis exhibited as load-bearing

Per this repo's rule none of these is a shape test (`≠ SKIP`, `useq` head): each is either a NAMED
GATE at a concrete wire, or a degeneracy exhibited by an equation. -/

/-- `UHas g u` — the gate term `g` occurs as a SUBTERM of `u`.  (Local copy of
`SignedLoopGen.UHas`; see §4's note on why that module could not be imported.) -/
def UHas {dim : Nat} (g : BaseUCom dim) : BaseUCom dim → Prop
  | UCom.seq a b      => g = UCom.seq a b ∨ UHas g a ∨ UHas g b
  | UCom.app1 u q     => g = UCom.app1 u q
  | UCom.app2 u m n   => g = UCom.app2 u m n
  | UCom.app3 u m n p => g = UCom.app3 u m n p

theorem uHas_foldl_of_acc {dim : Nat} (g : BaseUCom dim) (U : Nat → BaseUCom dim) :
    ∀ (l : List Nat) (u₀ : BaseUCom dim), UHas g u₀ →
      UHas g (l.foldl (fun a k => UCom.seq a (U k)) u₀) := by
  intro l
  induction l with
  | nil => intro u₀ h; exact h
  | cons k ks ih => intro u₀ h; exact ih (UCom.seq u₀ (U k)) (Or.inr (Or.inl h))

/-- A gate present in ANY visited cell survives the whole fold. -/
theorem uHas_foldl_of_mem {dim : Nat} (g : BaseUCom dim) (U : Nat → BaseUCom dim) (k : Nat)
    (hg : UHas g (U k)) :
    ∀ (l : List Nat), k ∈ l → ∀ (u₀ : BaseUCom dim),
      UHas g (l.foldl (fun a j => UCom.seq a (U j)) u₀) := by
  intro l
  induction l with
  | nil => intro hk; exact absurd hk (List.not_mem_nil)
  | cons j js ih =>
      intro hk u₀
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact uHas_foldl_of_acc g U js (UCom.seq u₀ (U k)) (Or.inr (Or.inr hg))
      · exact ih hk' _

/-- **★ THE CLOSING HADAMARD IS THERE, AT A NAMED WIRE.** -/
theorem readStageU_contains_H {dim : Nat} (gb W k : Nat) (hk : k < W) :
    UHas (BaseUCom.H (gb + k) : BaseUCom dim) (readStageU dim gb W) := by
  show UHas (BaseUCom.H (gb + k) : BaseUCom dim)
    ((List.range W).foldl (fun a k => UCom.seq a (readLadderU dim gb k)) BaseUCom.SKIP)
  refine uHas_foldl_of_mem (BaseUCom.H (gb + k) : BaseUCom dim) (fun k => readLadderU dim gb k) k
    ?_ (List.range W) (List.mem_range.mpr hk) _
  exact Or.inr (Or.inr rfl)

/-- **★ …AND SO IS THE LADDER — a `CNOT` that only a controlled phase can supply.**

The closing Hadamards alone would still be present if every inner `forRange "t"` ran ZERO times.
This names the `t = j` controlled phase's `CNOT`, control `gb + j`, target `gb + k`, so neither loop
is degenerate. -/
theorem readStageU_contains_CNOT {dim : Nat} (gb W j k : Nat) (hjk : j < k) (hk : k < W) :
    UHas (BaseUCom.CNOT (gb + j) (gb + k) : BaseUCom dim) (readStageU dim gb W) := by
  show UHas (BaseUCom.CNOT (gb + j) (gb + k) : BaseUCom dim)
    ((List.range W).foldl (fun a k => UCom.seq a (readLadderU dim gb k)) BaseUCom.SKIP)
  refine uHas_foldl_of_mem (BaseUCom.CNOT (gb + j) (gb + k) : BaseUCom dim)
    (fun k => readLadderU dim gb k) k ?_ (List.range W) (List.mem_range.mpr hk) _
  refine Or.inr (Or.inl ?_)
  refine uHas_foldl_of_mem (BaseUCom.CNOT (gb + j) (gb + k) : BaseUCom dim)
    (fun j => controlled_Rz (gb + j) (gb + k) (-(Real.pi / (2 : ℝ) ^ (k - j)))) j
    ?_ (List.range k) (List.mem_range.mpr hjk) _
  exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- **⚠ CONTROL 1 (V2) — at `W = 0` the whole stage lowers to `SKIP`.**

`toBaseCom`'s `forRange` arm folds from `some Com.cskip`, so a zero-width group visits no body at
all and `readStageU` degenerates to the identity.  That is why `0 < W` is a hypothesis of
`readStageU_is_mirrored_countdown`: a `W = 0` instance is a statement about the identity, not about
the ladder.  ⚠ Claimed here only for the LEFT side; that the reference also degenerates is not
proved (nor needed — the control below is what fires). -/
theorem readStageU_at_zero_width (dim gb : Nat) :
    readStageU dim gb 0 = (BaseUCom.SKIP : BaseUCom dim) := rfl

/-- …and the control FIRES: the degenerate stage carries neither named gate. -/
theorem readStageU_at_zero_width_has_no_named_gate (dim gb : Nat) (hgb : 0 < gb) :
    ¬ UHas (BaseUCom.H gb : BaseUCom dim) (readStageU dim gb 0)
    ∧ ¬ UHas (BaseUCom.CNOT gb (gb + 1) : BaseUCom dim) (readStageU dim gb 0) := by
  constructor
  · intro h
    have h' : (BaseUCom.H gb : BaseUCom dim) = UCom.app1 BaseUCom.U_I 0 := h
    injection h' with _ hq
    omega
  · intro h
    have h' : (BaseUCom.CNOT gb (gb + 1) : BaseUCom dim) = UCom.app1 BaseUCom.U_I 0 := h
    simp [BaseUCom.CNOT] at h'

/-- **⚠ CONTROL 2 (the FIT condition) — at an undersized `dim` BOTH sides are the ZERO matrix.**

`Circ.toBaseCom` emits gates with no `< dim` check and `uc_eval` is `0` on an ill-typed leaf
(`pad_u_ill_typed`), so `readStageU_is_mirrored_countdown` without `gb + W ≤ dim` would be the
theorem `0 = 0`.  Exhibited at `dim = 1`, `gb = 1`, `W = 1`, where `gb + W = 2 > 1`. -/
theorem readStage_identity_is_vacuous_when_it_does_not_fit :
    (uc_eval (readStageU 1 1 1) : Square 1) = 0
    ∧ (uc_eval (map_qubits (mirrorWire 1 1)
        (real_QFTinv_layer.countdown 1 1 : BaseUCom 1) : BaseUCom 1) : Square 1) = 0 := by
  have hH : (uc_eval (BaseUCom.H 1 : BaseUCom 1) : Square 1) = 0 := by
    show (pad_u 1 1 (rotation (Real.pi / 2) 0 Real.pi) : Square 1) = 0
    exact pad_u_ill_typed _ (by omega)
  have hI : (uc_eval (map_qubits (mirrorWire 1 1) (BaseUCom.SKIP : BaseUCom 1) : BaseUCom 1)
      : Square 1) = 0 := by
    show (pad_u 1 (mirrorWire 1 1 0) (rotation 0 0 0) : Square 1) = 0
    exact pad_u_ill_typed _ (le_of_eq (rfl : (1 : Nat) = mirrorWire 1 1 0))
  constructor
  · show ((uc_eval (BaseUCom.H (1 + 0) : BaseUCom 1) : Square 1) * _) * _ = 0
    rw [show (1 : Nat) + 0 = 1 from rfl, hH, Matrix.zero_mul, Matrix.zero_mul]
  · rw [show (real_QFTinv_layer.countdown 1 1 : BaseUCom 1)
        = UCom.seq (inverse_qft_phase_ladder 1 0) (real_QFTinv_layer.countdown 1 0) from
          countdown_succ 1 0,
      countdown_zero 1]
    show (uc_eval (map_qubits (mirrorWire 1 1) (BaseUCom.SKIP : BaseUCom 1) : BaseUCom 1)
        * uc_eval (map_qubits (mirrorWire 1 1)
            (inverse_qft_phase_ladder 1 0 : BaseUCom 1) : BaseUCom 1) : Square 1) = 0
    rw [hI, Matrix.zero_mul]

/-! ### §6a. ⚠ THE BLOCK-ALIGNMENT HYPOTHESIS IS NOT VACUOUS, AND IT DOES REJECT

At the shipped schedule (`wExp = 2`, `nA = 4`, `numMults = 3`, `expWire = 400`) groups `m = 0` and
`m = 2` begin on an `nA` block boundary and group `m = 1` does not.  So `hAlign` is inhabited at the
shipped bindings AND it is a real restriction: group `1` continues block A's ladder using wires
`400, 401` as controls, and is NOT a complete ladder over its own two wires. -/

theorem shipped_group0_is_block_aligned : 0 * 2 / 4 * 4 = 0 * 2 := rfl
theorem shipped_group2_is_block_aligned : 2 * 2 / 4 * 4 = 2 * 2 := rfl

/-- ⚠ …and group `1` is REJECTED — the clamp is `0`, not `2`. -/
theorem shipped_group1_is_not_block_aligned : 1 * 2 / 4 * 4 ≠ 1 * 2 := by omega

/-- **★ THE HEADLINE AT THE SHIPPED BINDINGS, BLOCK A** — group `0`, wires `400, 401`. -/
theorem idealRead_realises_mirrored_countdown_at_shipped_group0 (dim : Nat) (hdim : 402 ≤ dim) :
    ∃ C : BaseCom dim,
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody.toBaseCom [] dim
          (readEnv 400 2 0 4) 0 = some C
      ∧ BaseCom.c_eval C
        = BaseCom.c_eval (Com.embedU (map_qubits (mirrorWire 400 2)
            (real_QFTinv_layer.countdown 2 2 : BaseUCom 2) : BaseUCom dim)) :=
  idealRead_realises_mirrored_countdown 0 400 2 0 4 400 rfl rfl (by omega) (by omega)

/-- **★ THE HEADLINE AT THE SHIPPED BINDINGS, BLOCK B** — group `2`, wires `404, 405`.  Both
Ekerå–Håstad blocks are therefore reached, at `a = 4 > 0` and `b = 2 > 0`. -/
theorem idealRead_realises_mirrored_countdown_at_shipped_group2 (dim : Nat) (hdim : 406 ≤ dim) :
    ∃ C : BaseCom dim,
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody.toBaseCom [] dim
          (readEnv 400 2 2 4) 0 = some C
      ∧ BaseCom.c_eval C
        = BaseCom.c_eval (Com.embedU (map_qubits (mirrorWire 404 2)
            (real_QFTinv_layer.countdown 2 2 : BaseUCom 2) : BaseUCom dim)) :=
  idealRead_realises_mirrored_countdown 0 400 2 2 4 404 rfl rfl (by omega) (by omega)

/-! ## §7. ⚠⚠ THE RESIDUE, NAMED — what separates §5 from `IQFTStageSpec.IdealReadRealisesRef`

§5 identifies the stage against `map_qubits (mirrorWire gb W) (countdown W W)`.  The spec's reference
is `idealReadRef` = `(BR_a ⊗ BR_b) ∘ twoRegQFT a b`.  TWO things stand between them, and neither is
hidden inside a proof: they are a `Prop` and a `rfl` refutation. -/

/-- ⚠ **RESIDUE R1 — THE BIT-REVERSAL CONJUGATION.**

`map_qubits` by the MIRROR versus `map_qubits` by the TRANSLATION, related by conjugation with the
per-block bit reversal.  This is the one unproved link; it is stated as an obligation rather than
assumed, and §7's two theorems show it is exactly sufficient.

⚠ NOT proved here.  The tool for it is `RecycledQFT.Support.SwapRelocation.swap_conj_map_qubits`
(conjugation by ONE `SWAP` is relabelling by that transposition), which must be iterated over the
`⌊W/2⌋` transpositions of `SQIRPort.bit_reversal_swaps W`, carrying a `UCom.WellTyped dim` side
condition and a `map_qubits` functoriality step.  The audit's note that these pieces have never been
composed with a `toBaseCom` image is accurate: §5 is that composition, minus R1.

⚠⚠ **THIS OBLIGATION WAS FIRST WRITTEN `∀ U : BaseUCom W, …` AND THAT FORM IS UNSATISFIABLE.**
Caught by adversarial audit, recorded here so it is not re-introduced.  Wire indices in
`BaseUCom W` are unconstrained `Nat`s — the index `W` bounds nothing — and `pad_u dim n M = 0` for
`dim ≤ n` (`Core/UnitarySem/GateMatricesAndPadding.lean:265`).  So at
`U := UCom.app1 BaseUCom.U_I (dim + W)` the MIRROR `q ↦ gb + (W−1−q)` sends that wire back INTO
range while the TRANSLATION `q ↦ gb + q` sends it out of range, where `uc_eval` is the ZERO matrix.
The two sides then differ, and no `dim`/`gb`/`W` escapes it ⇒ the `∀` form is false at every
parameter triple, so the two theorems below would have been proofs from `False`.

⇒ The obligation is now stated at the **single unitary it is actually used at**, the repo's
`countdown W W`, whose wires are genuinely `< W`.  That is also the honest scope: what §5 needs is
one matrix identity, not a general relabelling law.  A general form would have to carry
`UCom.WellTyped W U` as a hypothesis. -/
def MirrorIsBitReversalConjugation (dim gb W : Nat) : Prop :=
  (uc_eval (map_qubits (mirrorWire gb W)
      (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim) : Square dim)
    = uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim)
      * uc_eval (map_qubits (fun q => gb + q)
          (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim)
      * uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim)

/-- **★ R1 IS EXACTLY SUFFICIENT (i) — the measured `BR · countdown · BR`.**

With R1, §5 becomes the two-sided form the numerics report (checks C8a/C8b), on the shipped stage. -/
theorem readStage_is_conjugated_countdown_of_R1 {dim : Nat} (gb W : Nat) (hW : 0 < W)
    (hfit : gb + W ≤ dim) (hR1 : MirrorIsBitReversalConjugation dim gb W) :
    (uc_eval (readStageU dim gb W) : Square dim)
      = uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q)
            (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim) := by
  rw [readStageU_is_mirrored_countdown gb W hW hfit]
  exact hR1

/-- **★ R1 IS EXACTLY SUFFICIENT (ii) — the measured `ladder = BR ∘ IQFT`.**

The single-block ground truth (numeric check C1) in the repo's own named objects: the shipped
ladder is the relocated `SQIRPort.IQFT W` pre-composed with the relocated bit reversal. -/
theorem readStage_is_bitReversal_after_IQFT_of_R1 {dim : Nat} (gb W : Nat) (hW : 0 < W)
    (hfit : gb + W ≤ dim) (hR1 : MirrorIsBitReversalConjugation dim gb W) :
    (uc_eval (readStageU dim gb W) : Square dim)
      = uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q) (IQFT W : BaseUCom W) : BaseUCom dim) := by
  rw [readStage_is_conjugated_countdown_of_R1 gb W hW hfit hR1]
  have hdec : (uc_eval (map_qubits (fun q => gb + q) (IQFT W : BaseUCom W) : BaseUCom dim)
      : Square dim)
      = uc_eval (map_qubits (fun q => gb + q)
          (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q)
            (bit_reversal_swaps W : BaseUCom W) : BaseUCom dim) := by
    show (uc_eval (map_qubits (fun q => gb + q)
        (real_QFTinv_layer W : BaseUCom W) : BaseUCom dim) : Square dim) = _
    rw [real_QFTinv_layer_decomp W]
    rfl
  rw [hdec, ← Matrix.mul_assoc]

/-- ⚠ **RESIDUE R2 — THE WHOLE STAGE NEEDS `Circ.instantiate` FIRST.**

`gIdealIQFT` is `forRange "m" 0 numMults (call "gIdealIQFTRead" …)`, and `Circ.toBaseCom` returns
`none` on EVERY `.call`.  So the composition of the per-group reads into a whole `nA`-block
countdown — which is what the two-block reference `IQFTStageSpec.idealReadRef` (`= (BR_a ⊗ BR_b) ∘
twoRegQFT a b`) is about — is NOT reachable from `toBaseCom` on the gadget body: the calls have to be
inlined first.  Stated as a `rfl` fact so the boundary is checkable rather than asserted. -/
theorem call_does_not_lower {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (nm : String) (args : List GExpr) :
    (Circ.call nm args MapExpr.idM).toBaseCom aenv dim env off = (none : Option (BaseCom dim)) := rfl

/-- ⚠ …and at the SHIPPED schedule R2 really bites: `nA = 4` but `wExp = 2`, so a block is TWO
groups.  Group `0`'s read (§6a) is a complete ladder over wires `400, 401` only; block A's width-4
countdown needs group `1` welded on, and group `1` is precisely the group `hAlign` rejects. -/
theorem shipped_block_is_two_groups : 4 / 2 = 2 ∧ 1 * 2 / 4 * 4 ≠ 1 * 2 := ⟨rfl, by omega⟩

/-! ## §8. THE LEDGER -/

/-- **★ WHAT IS CLOSED, IN ONE STATEMENT.**  Subject term anchored to the shipped gadget library;
the lowering exists; its channel is the mirrored inverse-QFT countdown's; and the unitary carries
two named gates that a degenerate loop could not supply. -/
theorem readIsCountdown_ledger (dim : Nat) (hdim : 402 ≤ dim) :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find "gIdealIQFTRead").map
        (·.body))
      = some FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
    ∧ (∃ C : BaseCom dim,
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody.toBaseCom [] dim
            (readEnv 400 2 0 4) 0 = some C
        ∧ BaseCom.c_eval C
          = BaseCom.c_eval (Com.embedU (map_qubits (mirrorWire 400 2)
              (real_QFTinv_layer.countdown 2 2 : BaseUCom 2) : BaseUCom dim)))
    ∧ UHas (BaseUCom.H 401 : BaseUCom dim) (readStageU dim 400 2)
    ∧ UHas (BaseUCom.CNOT 400 401 : BaseUCom dim) (readStageU dim 400 2) :=
  ⟨FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library,
    idealRead_realises_mirrored_countdown_at_shipped_group0 dim hdim,
    readStageU_contains_H 400 2 1 (by omega),
    readStageU_contains_CNOT 400 2 0 1 (by omega) (by omega)⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.foldl_leftmul_acc
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.foldl_leftmul_eq_reverse_rightmul
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.map_sub_range_eq_reverse
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.uc_eval_foldl_seq
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.uc_eval_skip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.crz_foldl_comm_reverse
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.mirrorWire_is_readIndexMap
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.uc_eval_readLadderU
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.uc_eval_map_qubits_ladder_loop_mirror
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readLadderU_is_mirrored_ladder
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.uc_eval_map_qubits_countdown_mirror
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStageU_is_mirrored_countdown
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.lowersToUnitary_seq'
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.comUnitary_foldl_useq_of_cells'
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.lowersToUnitary_forRange_of_body'
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.lowersToUnitary_forRange_of_cells'
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.idealReadBody_is_the_forRange
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.forRange_is_idealReadBody
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readCell_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.idealReadBody_lowersTo_readStageU
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.idealRead_realises_mirrored_countdown
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.mirrored_IQFT_is_readStage_after_bitReversal
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.uHas_foldl_of_acc
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.uHas_foldl_of_mem
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStageU_contains_H
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStageU_contains_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStageU_at_zero_width
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStageU_at_zero_width_has_no_named_gate
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStage_identity_is_vacuous_when_it_does_not_fit
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.shipped_group0_is_block_aligned
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.shipped_group2_is_block_aligned
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.shipped_group1_is_not_block_aligned
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.idealRead_realises_mirrored_countdown_at_shipped_group0
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.idealRead_realises_mirrored_countdown_at_shipped_group2
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStage_is_conjugated_countdown_of_R1
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readStage_is_bitReversal_after_IQFT_of_R1
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.call_does_not_lower
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.shipped_block_is_two_groups
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT.readIsCountdown_ledger

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
