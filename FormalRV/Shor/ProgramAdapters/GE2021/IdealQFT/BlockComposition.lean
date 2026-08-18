/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE PER-BLOCK COMPOSITION LAW — PARAMETRIC — AND `IdealReadCertified` 4/5.**

  `ReadIsTwoRegQFT` closes ONE exponent group, under `hAlign : m·wExp / nA · nA = m·wExp` — the
  group STARTS a block.  `shipped_group1_is_not_block_aligned` (`ReadIsTwoRegQFT.lean:697`) shows
  that hypothesis REJECTS the shipped group `1`, so the per-GROUP theorem covers groups `0` and `2`
  and nothing else.  `StageComposition` closes the shipped stage's block split — but by `rfl` at the
  CONSTANTS `nA = 4`, `wExp = 2`, `numMults = 3`, on the fully unrolled instantiated term.

  This module supplies the LAW those two are instances of — **the per-GROUP reference is the wrong
  unit; the BLOCK is** — and then consumes it: four of `FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_ReadCertified`'s five
  fields, UNCONDITIONALLY, on the SHIPPED instantiated stage `PhysFactorScope.idealQFTStageInst`.

  ## What is CLOSED

  §1  `readCell_lowers_inBlock` — group `m`'s cell `k` lowers to the ladder cell of ITS BLOCK, at
      block base `off + expWire + (m·wExp/nA)·nA` and block-local index
      `blockIdx = m·wExp + k − (m·wExp/nA)·nA`.  **NO alignment hypothesis.**
      ⚠ It generalises `ReadIsTwoRegQFT.readCell_lowers`'s ALIGNMENT hypothesis but is NOT a literal
      instantiation of it: the environment list is `("m",m) :: stageEnv …` (the order the OUTER loop
      produces) where `readCell_lowers` uses `readEnv ew W m nAv` (`m` third).  Same bindings,
      different list — so the two are siblings, not instance-of.

  §2  `idealReadBody_lowersTo_groupBlockU` — the whole shipped group body lowers to the
      block-indexed fold, for EVERY `m`, aligned or not.

  §3  `readStageU_is_the_group_composition` — the block's OWN width-`g·W` read is the sequential
      composition of its `g` group folds.  Parametric in `g`, `W`, `gb`.

  §4  `blockLoop_lowersTo_blockRead` (one block) and `stageLoop_is_two_block_read` (two blocks) —
      the `m`-loop over a block's groups lowers, and its unitary is the block's own read.  Side
      condition: the groups share a clamp (`hsame`) — exactly "they are in the same block".

  §5  At the shipped decomposition the law reproduces `StageComposition.stageU` SYNTACTICALLY
      (`inlinedStageLoop_lowersTo_stageU`, `rfl` on the fold), so every anti-vacuity theorem
      `StageComposition` §6 proves about `stageU` transfers unchanged.

  §7  `fits`, `nonEmpty`, `blockRespecting` at the shipped parameters (the last REUSED from
      `PinnedSeam.iqftStage_blockRespecting_of_dvd`).

  §8  ★★★ `disjointWindowCommute` — block A's bit reversal commutes past block B's inverse QFT, for
      **ALL** `dim`, `E`, `b`, needing only `0 < a`.  Proved by generalising the A-side base of the
      repo's own `RecycledTwoRegFaithful.mapShift_comm_mapId` (`mapShift_comm_mapShift`); the two
      leaf commutations `mapShift_comm_pad` / `mapShift_comm_padctrl` are REUSED unchanged, since
      they are already generic in the ambient dim and in register B's circuit.

  §8a `idealReadRef_uc_eval_factors` — the first theorem in this repo about
      `IQFTStageSpec.idealReadRef` (`perBlockBitReversal` / `idealReadRefCore` had ZERO theorem
      consumers; only doc-strings and ledger citations).

  §8b `stageU_is_idealReadRef` — UNCONDITIONAL (hypotheses `0 < dim`, `off + 406 ≤ dim` only).

  §9  ★★★★★★ `shipped_stage_realisesRef` — `FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RealisesRef` holds of
      **`PhysFactorScope.idealQFTStageInst` at `arrs` / `idealEnvG`**: the shipped stage (5) of
      `ge2021IdealQFTFullShorInst`, NOT a transcription and NOT a hand-built environment.
      `idealRead_four_fields` bundles it with §7.  `IdealReadCertified` had ZERO instances before.

  ## ⚠ WHAT IS **NOT** PROVED — read before quoting

  * `IdealReadCertified.refIsNotIdentity` is **OPEN**.  ⚠ `PinnedSeam.reference_moves_iff_not_identity`
    does NOT reduce it: that theorem is about `IQFTReferenceIsNotIdentity` / `IQFTReferenceMovesAState`,
    which are stated about `shiftedIQFT` — the REFUTED reference — not about `idealReadRef`.  There is
    no `IdealReadRefMovesAState` in the repo.  The pointwise reduction has to be restated for
    `idealReadRef` first, and the witness still needs `IQFT_matrix` entries through `map_qubits`.
  * ⇒ `IdealReadCertified` is NOT inhabited here.  Four fields hold; the structure needs five.
  * "⊗" is still not proved as a tensor factorisation.  §4/§8 are COMPOSITION equations; no
    support/disjointness lemma for `BaseUCom` is stated (`AvoidsWire` exists only for `EGate`).
    ⚠ §8's `disjointWindowCommute` IS a wire-support fact, but it is a commutation, not a
    factorisation: nothing here writes the stage as `U_a ⊗ U_b`.
  * §4/§5's subject term is the `m`-loop with the `.call` INLINED — the literal gadget body cannot
    lower (`StageComposition.idealIQFTBody_does_not_lower`, `rfl`).  §9 does NOT depend on that
    inlining: it goes through `StageComposition.stage_lowersToUnitary`, whose subject IS
    `idealQFTStageInst`.
  * The multi-block law is stated for TWO blocks; an n-block version is routine and not done.
  * Nothing here says the ladder computes the correct inverse Fourier transform of the exponent
    register, nor anything about outcome probabilities.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each
  deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
import FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap
import FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnvG)
open FormalRV.Shor.ProgramAdapters.SignedBasis (LowersToUnitary comUnitary
  lowersToUnitary_split lowersToUnitary_forRange)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies (idealReadBody)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition (stageU groupU
  stageU_is_the_two_block_read stage_lowersToUnitary)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope (idealQFTStageInst)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful (mapShift_comm_pad
  mapShift_comm_padctrl)
open FormalRV.SQIRPort (controlled_Rz map_qubits real_QFTinv_layer bit_reversal_swaps IQFT)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §0. THE BLOCK, AS ARITHMETIC -/

/-- The STAGE-level environment: the three scalars the outer `m` loop does NOT bind.  ⚠ `readEnv`
carries a FIXED `m`; here `m` is supplied by the loop, which is the whole point. -/
def stageEnv (ew W nAv : Nat) : VarEnv := [("expWire", ew), ("wExp", W), ("nA", nAv)]

/-- The base of group `m`'s enclosing `nA`-block, as an exponent-register offset — verbatim the
shipped ladder's own clamp `(m·wExp / nA)·nA` (`ReadIsTwoRegQFT.tLoE`). -/
def blockLo (W m nAv : Nat) : Nat := m * W / nAv * nAv

/-- The index, WITHIN its block, of group `m`'s cell `k`.  For a block-STARTING group this is `k`
(`ReadIsTwoRegQFT.readCell_lowers`'s case); for the shipped group `1` it is `2 + k`. -/
def blockIdx (W m nAv k : Nat) : Nat := m * W + k - blockLo W m nAv

/-! ## §1. ★★★★★ THE CELL, RELATIVE TO ITS BLOCK — no alignment hypothesis -/

/-- **★★★★★ GROUP `m`'s CELL `k` LOWERS TO ITS BLOCK'S LADDER CELL.**

The subject term is the shipped read cell (`ReadIsTwoRegQFT.idealReadBody_is_the_forRange` anchors
it to `GadgetEnv.find`).  Compare `ReadIsTwoRegQFT.readCell_lowers`, which carries
`hAlign : m·W/nAv·nAv = m·W` and concludes `readLadderU dim gb k`: that is this theorem's
`blockLo = m·W` special case.  Dropping `hAlign` costs exactly one thing — the cell index is
`blockIdx` rather than `k` — and buys the groups the aligned form rejects. -/
theorem readCell_lowers_inBlock {dim : Nat} (off ew W m nAv k blkBase : Nat)
    (hbb : blkBase = off + (ew + blockLo W m nAv)) :
    LowersToUnitary [] dim
      (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)) (Circ.H tTgtE))
      (("i", (GExpr.lit 0).eval (("m", m) :: stageEnv ew W nAv) [] + k)
        :: ("m", m) :: stageEnv ew W nAv) off
      (readLadderU dim blkBase (blockIdx W m nAv k)) := by
  have hle : m * W / nAv * nAv ≤ m * W := Nat.div_mul_le_self _ _
  rw [blockLo] at hbb
  rw [blockIdx, blockLo]
  have hb : ∀ j, (Circ.cphase tCtlE tTgtE tAngE).toBaseCom [] dim
        (("t", tLoE.eval (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) [] + j)
          :: ("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) off
      = some (Com.embedU
          (controlled_Rz (blkBase + j) (blkBase + (m * W + k - m * W / nAv * nAv))
            (-(Real.pi / (2 : ℝ) ^ ((m * W + k - m * W / nAv * nAv) - j))) : BaseUCom dim)) := by
    intro j
    rw [ReadCellLowering.cphase_toBaseCom]
    have h1 : off + tCtlE.eval
          (("t", tLoE.eval (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) [] + j)
            :: ("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) [] = blkBase + j := by
      show off + (ew + (m * W / nAv * nAv + j)) = blkBase + j
      omega
    have h2 : off + tTgtE.eval
          (("t", tLoE.eval (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) [] + j)
            :: ("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) []
        = blkBase + (m * W + k - m * W / nAv * nAv) := by
      show off + (ew + (m * W + (0 + k))) = blkBase + (m * W + k - m * W / nAv * nAv)
      omega
    have h3 : tAngE.eval
          (("t", tLoE.eval (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) [] + j)
            :: ("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) []
        = (m * W + k - m * W / nAv * nAv) - j := by
      show m * W + (0 + k) - (m * W / nAv * nAv + j) = (m * W + k - m * W / nAv * nAv) - j
      omega
    rw [h1, h2, h3]
  have hlen : tHiE.eval (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) []
      - tLoE.eval (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) []
      = m * W + k - m * W / nAv * nAv := by
    show m * W + (0 + k) - m * W / nAv * nAv = m * W + k - m * W / nAv * nAv
    omega
  have hinner := lowersToUnitary_forRange (dim := dim) []
    (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) off
    "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)
    (fun j => controlled_Rz (blkBase + j) (blkBase + (m * W + k - m * W / nAv * nAv))
      (-(Real.pi / (2 : ℝ) ^ ((m * W + k - m * W / nAv * nAv) - j)))) hb
  rw [hlen] at hinner
  have hH : LowersToUnitary [] dim (Circ.H tTgtE)
      (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) off
      (BaseUCom.H (blkBase + (m * W + k - m * W / nAv * nAv))) := by
    unfold LowersToUnitary
    rw [ReadCellLowering.H_toBaseCom]
    have h2 : off + tTgtE.eval (("i", 0 + k) :: ("m", m) :: stageEnv ew W nAv) []
        = blkBase + (m * W + k - m * W / nAv * nAv) := by
      show off + (ew + (m * W + (0 + k))) = blkBase + (m * W + k - m * W / nAv * nAv)
      omega
    rw [h2]
    rfl
  exact lowersToUnitary_seq' hinner hH

/-! ## §2. THE GROUP -/

/-- **The unitary group `m` contributes to ITS BLOCK** — the same fold shape `readStageU` has, with
`blockIdx` in place of the raw cell index. -/
noncomputable def groupBlockU (dim blkBase W m nAv : Nat) : BaseUCom dim :=
  (List.range W).foldl (fun a k => UCom.seq a (readLadderU dim blkBase (blockIdx W m nAv k)))
    BaseUCom.SKIP

/-- **★★★★★ THE SHIPPED GROUP BODY LOWERS, FOR EVERY `m`.**  Compare
`ReadIsTwoRegQFT.idealReadBody_lowersTo_readStageU`, which needs `hAlign`. -/
theorem idealReadBody_lowersTo_groupBlockU {dim : Nat} (off ew W m nAv blkBase : Nat)
    (hbb : blkBase = off + (ew + blockLo W m nAv)) :
    LowersToUnitary [] dim idealReadBody (("m", m) :: stageEnv ew W nAv) off
      (groupBlockU dim blkBase W m nAv) := by
  rw [← forRange_is_idealReadBody]
  exact lowersToUnitary_forRange_of_cells' (dim := dim) [] (("m", m) :: stageEnv ew W nAv) off "i"
    (GExpr.lit 0) (GExpr.var "wExp")
    (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)) (Circ.H tTgtE))
    (fun k => readLadderU dim blkBase (blockIdx W m nAv k))
    (fun k => readCell_lowers_inBlock off ew W m nAv k blkBase hbb)

/-- **★ GROUP `1` IS NOW REACHED** — and it is `StageComposition`'s `groupU … 2 3`, the object that
module's `group1_is_not_a_standalone_read` refutes as a standalone width-2 read.  So §2 covers
exactly what `hAlign` refuses, and it agrees with the `rfl`-at-constants reading. -/
theorem groupBlockU_at_shipped_group1 (dim gb : Nat) :
    groupBlockU dim gb 2 1 4 = groupU dim gb 2 3 := rfl

/-! ## §3. THE COMPOSER -/

/-- A fold of `UCom.seq` cells only sees the list's members. -/
theorem foldl_seq_congr {dim : Nat} (F G : Nat → BaseUCom dim) :
    ∀ (l : List Nat), (∀ j ∈ l, F j = G j) → ∀ (u : BaseUCom dim),
      l.foldl (fun a j => UCom.seq a (F j)) u = l.foldl (fun a j => UCom.seq a (G j)) u := by
  intro l
  induction l with
  | nil => intro _ u; rfl
  | cons x xs ih =>
      intro h u
      simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

/-- The accumulator law for `uc_eval` of a `UCom.seq` fold.  ⚠ `0 < dim` is load-bearing: at
`dim = 0` the seed `SKIP` is not the identity matrix (`uc_eval_skip`). -/
theorem uc_eval_foldl_seq_acc {dim : Nat} (hdim : 0 < dim) (F : Nat → BaseUCom dim) :
    ∀ (l : List Nat) (u : BaseUCom dim),
      (uc_eval (l.foldl (fun a k => UCom.seq a (F k)) u) : Square dim)
        = uc_eval (l.foldl (fun a k => UCom.seq a (F k)) BaseUCom.SKIP) * uc_eval u := by
  intro l
  induction l with
  | nil => intro u; simp only [List.foldl_nil, uc_eval_skip hdim, Matrix.one_mul]
  | cons x xs ih =>
      intro u
      simp only [List.foldl_cons]
      rw [ih (UCom.seq u (F x)), ih (UCom.seq BaseUCom.SKIP (F x)), uc_eval_seq, uc_eval_seq,
        uc_eval_skip hdim, Matrix.mul_one, Matrix.mul_assoc]

/-- **★★★★★ THE COMPOSER — A BLOCK'S OWN READ IS THE COMPOSITION OF ITS GROUPS' FOLDS.**

`readStageU dim gb (g·W)` — the width-`g·W` read on the block based at `gb` — equals, as a matrix,
the sequential composition of `g` consecutive width-`W` group folds at the SAME base `gb`, the
`j`-th at cell indices `[j·W, (j+1)·W)`.  Parametric in `g`, `W`, `gb`. -/
theorem readStageU_is_the_group_composition {dim : Nat} (hdim : 0 < dim) (gb W : Nat) :
    ∀ g : Nat,
      (uc_eval (readStageU dim gb (g * W)) : Square dim)
        = uc_eval ((List.range g).foldl
            (fun a j => UCom.seq a
              ((List.range W).foldl
                (fun c k => UCom.seq c (readLadderU dim gb (j * W + k))) BaseUCom.SKIP))
            BaseUCom.SKIP) := by
  intro g
  induction g with
  | zero => rw [Nat.zero_mul]; rfl
  | succ g ih =>
      have hsplit : (g + 1) * W = g * W + W := by ring
      have hL : readStageU dim gb ((g + 1) * W)
          = (List.range W).foldl (fun a k => UCom.seq a (readLadderU dim gb (g * W + k)))
              (readStageU dim gb (g * W)) := by
        rw [hsplit]
        show (List.range (g * W + W)).foldl _ BaseUCom.SKIP = _
        rw [List.range_add, List.foldl_append, List.foldl_map]
        rfl
      rw [hL, uc_eval_foldl_seq_acc hdim
        (fun k => readLadderU dim gb (g * W + k)) (List.range W) (readStageU dim gb (g * W)), ih]
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, uc_eval_seq]

/-! ## §4. ★★★★★★ THE DELIVERABLE — THE `m`-LOOP OVER A BLOCK IS THAT BLOCK'S READ -/

/-- The `g`-group fold at a block base, rewritten to the block's own read. -/
theorem groupFold_is_blockRead {dim : Nat} (hdim : 0 < dim)
    (off ew W nAv m0 g bb : Nat) (hbb : bb = off + (ew + m0 * W))
    (hsame : ∀ j, j < g → blockLo W (m0 + j) nAv = m0 * W) :
    (uc_eval ((List.range g).foldl
        (fun a j => UCom.seq a
          (groupBlockU dim (off + (ew + blockLo W (m0 + j) nAv)) W (m0 + j) nAv))
        BaseUCom.SKIP) : Square dim)
      = uc_eval (readStageU dim bb (g * W)) := by
  have hcong : (List.range g).foldl
      (fun a j => UCom.seq a
        (groupBlockU dim (off + (ew + blockLo W (m0 + j) nAv)) W (m0 + j) nAv)) BaseUCom.SKIP
    = (List.range g).foldl
      (fun a j => UCom.seq a
        ((List.range W).foldl
          (fun c k => UCom.seq c (readLadderU dim bb (j * W + k))) BaseUCom.SKIP))
        BaseUCom.SKIP := by
    refine foldl_seq_congr _ _ (List.range g) (fun j hj => ?_) _
    have hj' : j < g := List.mem_range.mp hj
    have h1 : blockLo W (m0 + j) nAv = m0 * W := hsame j hj'
    have hidx : ∀ k, blockIdx W (m0 + j) nAv k = j * W + k := by
      intro k
      have h2 : (m0 + j) * W = m0 * W + j * W := by ring
      rw [blockIdx, h1]
      omega
    rw [h1, ← hbb]
    simp only [groupBlockU, hidx]
  rw [hcong, ← readStageU_is_the_group_composition hdim bb W g]

/-- **★★★★★★ ONE BLOCK.**  The `m`-loop over the `g` groups `[m0, m0+g)` LOWERS, and its unitary is
the block's own width-`g·W` read at base `off + expWire + m0·wExp`.

⚠ `hsame` IS the block condition: "every group in the range clamps to the same block base".  It is
not a convenience — §6 shows it FAILS for the shipped three-group range, which is why the split is
two blocks and not one. -/
theorem blockLoop_lowersTo_blockRead {dim : Nat} (hdim : 0 < dim)
    (off ew W nAv m0 g blkBase : Nat)
    (hbb : blkBase = off + (ew + m0 * W))
    (hsame : ∀ j, j < g → blockLo W (m0 + j) nAv = m0 * W) :
    ∃ U : BaseUCom dim,
      LowersToUnitary [] dim
        (Circ.forRange "m" (GExpr.lit m0) (GExpr.lit (m0 + g)) idealReadBody)
        (stageEnv ew W nAv) off U
      ∧ (uc_eval U : Square dim) = uc_eval (readStageU dim blkBase (g * W)) := by
  have h := lowersToUnitary_forRange_of_cells' (dim := dim) [] (stageEnv ew W nAv) off "m"
    (GExpr.lit m0) (GExpr.lit (m0 + g)) idealReadBody
    (fun j => groupBlockU dim (off + (ew + blockLo W (m0 + j) nAv)) W (m0 + j) nAv)
    (fun j => idealReadBody_lowersTo_groupBlockU off ew W (m0 + j) nAv _ rfl)
  have hrange : (GExpr.lit (m0 + g)).eval (stageEnv ew W nAv) []
      - (GExpr.lit m0).eval (stageEnv ew W nAv) [] = g := by
    show m0 + g - m0 = g
    omega
  rw [hrange] at h
  exact ⟨_, h, groupFold_is_blockRead hdim off ew W nAv m0 g blkBase hbb hsame⟩

/-- **★★★★★★ TWO BLOCKS — the Ekerå–Håstad split, PARAMETRIC.**  The `m`-loop over
`[m0, m0+g1+g2)` lowers, and its unitary is block A's width-`g1·W` read followed by block B's
width-`g2·W` read.

⚠ A COMPOSITION equation, not a tensor factorisation — the same scope `StageComposition` §4
declares.  The two factors sit on disjoint wire windows (`off+ew+m0·W` … and `off+ew+(m0+g1)·W` …),
which is visible in the statement, but no support lemma is proved. -/
theorem stageLoop_is_two_block_read {dim : Nat} (hdim : 0 < dim)
    (off ew W nAv m0 g1 g2 : Nat)
    (hsameA : ∀ j, j < g1 → blockLo W (m0 + j) nAv = m0 * W)
    (hsameB : ∀ j, j < g2 → blockLo W (m0 + (g1 + j)) nAv = (m0 + g1) * W) :
    ∃ U : BaseUCom dim,
      LowersToUnitary [] dim
        (Circ.forRange "m" (GExpr.lit m0) (GExpr.lit (m0 + (g1 + g2))) idealReadBody)
        (stageEnv ew W nAv) off U
      ∧ (uc_eval U : Square dim)
        = uc_eval (UCom.seq (readStageU dim (off + (ew + m0 * W)) (g1 * W))
            (readStageU dim (off + (ew + (m0 + g1) * W)) (g2 * W))) := by
  have h := lowersToUnitary_forRange_of_cells' (dim := dim) [] (stageEnv ew W nAv) off "m"
    (GExpr.lit m0) (GExpr.lit (m0 + (g1 + g2))) idealReadBody
    (fun j => groupBlockU dim (off + (ew + blockLo W (m0 + j) nAv)) W (m0 + j) nAv)
    (fun j => idealReadBody_lowersTo_groupBlockU off ew W (m0 + j) nAv _ rfl)
  have hrange : (GExpr.lit (m0 + (g1 + g2))).eval (stageEnv ew W nAv) []
      - (GExpr.lit m0).eval (stageEnv ew W nAv) [] = g1 + g2 := by
    show m0 + (g1 + g2) - m0 = g1 + g2
    omega
  rw [hrange] at h
  refine ⟨_, h, ?_⟩
  rw [List.range_add, List.foldl_append, List.foldl_map,
    uc_eval_foldl_seq_acc hdim
      (fun j => groupBlockU dim (off + (ew + blockLo W (m0 + (g1 + j)) nAv)) W (m0 + (g1 + j)) nAv)
      (List.range g2) _,
    uc_eval_seq]
  congr 1
  · have hB := groupFold_is_blockRead (dim := dim) hdim off ew W nAv (m0 + g1) g2
      (off + (ew + (m0 + g1) * W)) rfl (fun j hj => by
        have := hsameB j hj
        rw [← Nat.add_assoc] at this
        exact this)
    rw [← hB]
    refine congrArg uc_eval (foldl_seq_congr _ _ (List.range g2) (fun j _ => ?_) _)
    rw [Nat.add_assoc]
  · exact groupFold_is_blockRead (dim := dim) hdim off ew W nAv m0 g1
      (off + (ew + m0 * W)) rfl hsameA

/-! ## §5. ★★★★★★ THE SHIPPED DECOMPOSITION — and the anchor to `StageComposition` -/

/-- Groups `0` and `1` share block A's base.  `rfl` per branch after an `omega` split; no `decide`. -/
theorem shipped_blockA_groups_share_a_block : ∀ j, j < 2 → blockLo 2 (0 + j) 4 = 0 * 2 := by
  intro j hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl
  · rfl
  · rfl

/-- Group `2` starts block B. -/
theorem shipped_blockB_group_starts_a_block :
    ∀ j, j < 1 → blockLo 2 (0 + (2 + j)) 4 = (0 + 2) * 2 := by
  intro j hj
  have : j = 0 := by omega
  subst this
  rfl

/-- **★★★★★★ THE SHIPPED BLOCK SPLIT, DERIVED FROM THE PARAMETRIC LAW.**

`expWire = 400`, `wExp = 2`, `nA = 4`, `numMults = 3` ⇒ block A = wires `off+400 … off+403`
(groups `0,1`), block B = wires `off+404, off+405` (group `2`).  Nothing is transcribed: the block
bases and widths are computed by §4 from `blockLo`. -/
theorem shipped_stageLoop_is_two_block_read {dim : Nat} (hdim : 0 < dim) (off : Nat) :
    ∃ U : BaseUCom dim,
      LowersToUnitary [] dim
        (Circ.forRange "m" (GExpr.lit 0) (GExpr.lit 3) idealReadBody)
        (stageEnv 400 2 4) off U
      ∧ (uc_eval U : Square dim)
        = uc_eval (UCom.seq (readStageU dim (off + 400) 4) (readStageU dim (off + 404) 2)) :=
  stageLoop_is_two_block_read hdim off 400 2 4 0 2 1
    shipped_blockA_groups_share_a_block shipped_blockB_group_starts_a_block

/-- **★★★★★★ THE ANCHOR — the parametric route lands on `StageComposition.stageU` SYNTACTICALLY.**

`stageU` is the unitary of the INSTANTIATED shipped stage (5)
(`StageComposition.stage_lowering_is_stageU`, `rfl` against `PhysFactorScope.idealQFTStageInst`).
This says the call-inlined `m`-loop lowers to the very same `BaseUCom` — so the inlining is
faithful, not assumed, and every anti-vacuity theorem `StageComposition` §6 proves about `stageU`
(`stageU_contains_cross_group_long_CNOT`, `stageU_contains_H_405`, …) applies verbatim here. -/
theorem inlinedStageLoop_lowersTo_stageU {dim : Nat} (off : Nat) :
    LowersToUnitary [] dim
      (Circ.forRange "m" (GExpr.lit 0) (GExpr.lit 3) idealReadBody) (stageEnv 400 2 4) off
      (stageU dim off) :=
  lowersToUnitary_forRange_of_cells' (dim := dim) [] (stageEnv 400 2 4) off "m"
    (GExpr.lit 0) (GExpr.lit 3) idealReadBody
    (fun j => groupBlockU dim (off + (400 + blockLo 2 (0 + j) 4)) 2 (0 + j) 4)
    (fun j => idealReadBody_lowersTo_groupBlockU off 400 2 (0 + j) 4 _ rfl)

/-! ## §6. ⚠ ANTI-VACUITY — the block condition BITES, and the degenerate instance is exhibited -/

/-- **⚠★★★★★ CONTROL — THE THREE GROUPS ARE NOT ONE BLOCK.**  Read the shipped stage as a SINGLE
block of three groups and §4's hypothesis FAILS, at `j = 2`: group `2`'s clamp is `4`, not `0`.
⇒ `hsame` is a genuine restriction and the two-block split is forced, not chosen. -/
theorem shipped_three_groups_are_not_one_block :
    ¬ (∀ j, j < 3 → blockLo 2 (0 + j) 4 = 0 * 2) := by
  intro h
  have hbad := h 2 (by omega)
  rw [blockLo] at hbad
  omega

/-- **⚠ CONTROL (V2, zero trips) — at `g = 0` BOTH sides of §4 are `SKIP`.**  So a `g = 0` instance
of `blockLoop_lowersTo_blockRead` is a statement about the identity, not about the ladder. -/
theorem blockLoop_at_zero_groups (dim gb : Nat) :
    readStageU dim gb (0 * 2) = (BaseUCom.SKIP : BaseUCom dim) := rfl

/-- …and the control FIRES: the degenerate composite carries neither named gate, whereas the shipped
composite carries both (`StageComposition.stageU_contains_cross_group_long_CNOT`,
`stageU_contains_H_405`). -/
theorem blockLoop_at_zero_groups_has_no_named_gate (dim off : Nat) :
    ¬ UHas (BaseUCom.H (off + 405) : BaseUCom dim) (readStageU dim (off + 400) (0 * 2))
    ∧ ¬ UHas (BaseUCom.CNOT (off + 400) (off + 403) : BaseUCom dim)
        (readStageU dim (off + 400) (0 * 2)) := by
  constructor
  · intro h
    have h' : (BaseUCom.H (off + 405) : BaseUCom dim) = UCom.app1 BaseUCom.U_I 0 := h
    injection h' with _ hq
    omega
  · intro h
    have h' : (BaseUCom.CNOT (off + 400) (off + 403) : BaseUCom dim)
        = UCom.app1 BaseUCom.U_I 0 := h
    simp [BaseUCom.CNOT] at h'

/-- **★ THE GATE ONLY THE BLOCK READING SUPPLIES.**  `CNOT (off+400) (off+403)` — control in group
`0`'s window, target in group `1`'s — lives in the width-4 block-A read.  No fold of per-GROUP
width-2 reads contains it, which is the positive counterpart of
`ReadIsTwoRegQFT.shipped_group1_is_not_block_aligned`. -/
theorem blockA_read_contains_the_cross_group_CNOT (dim off : Nat) :
    UHas (BaseUCom.CNOT (off + 400) (off + 403) : BaseUCom dim) (readStageU dim (off + 400) 4) :=
  readStageU_contains_CNOT (off + 400) 4 0 3 (by omega) (by omega)

/-- **★ …AND BLOCK B IS NOT EMPTY EITHER.** -/
theorem blockB_read_contains_a_CNOT (dim off : Nat) :
    UHas (BaseUCom.CNOT (off + 404) (off + 405) : BaseUCom dim) (readStageU dim (off + 404) 2) :=
  readStageU_contains_CNOT (off + 404) 2 0 1 (by omega) (by omega)

/-! ## §7. `FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_ReadCertified` — THREE OF FIVE FIELDS, at the shipped parameters -/

/-- FIELD `fits` ✅ — `expWire + (a+b) ≤ dim` at `400 + (4+2)`.  ⚠ Load-bearing: without it both
sides of every `uc_eval` equation are the ZERO matrix
(`ReadIsTwoRegQFT.readStage_identity_is_vacuous_when_it_does_not_fit`). -/
theorem shipped_fits {dim : Nat} (hdim : 406 ≤ dim) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_Fits dim 400 4 2 := by
  show 400 + (4 + 2) ≤ dim
  omega

/-- FIELD `nonEmpty` ✅ — `a = nA = 4`, `b = nExp − nA = 2`, both positive. -/
theorem shipped_nonEmpty : FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BothBlocksNonEmpty 4 2 := ⟨by omega, by omega⟩

/-- FIELD `blockRespecting` ✅ — REUSED unchanged from `PinnedSeam` §14 (`wExp ∣ nA`). -/
theorem shipped_blockRespecting : FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BlockRespecting 2 3 4 :=
  PinnedSeam.iqftStage_blockRespecting_of_dvd 2 3 4 (by omega) ⟨2, rfl⟩

/-- ⚠ **ANTI-VACUITY FOR `nonEmpty`, REUSED** — at `(4,2)` the per-block reversal is genuinely NOT
the joint one (`ReadIndexMap.readIndexIsNotTheJointReversal_iff`).  So the field buys something:
at `a = 0` or `b = 0` the two coincide and the reference degenerates. -/
theorem shipped_nonEmpty_is_not_free : IQFTStageSpec.ReadIndexIsNotTheJointReversal 4 2 :=
  (ReadIndexMap.readIndexIsNotTheJointReversal_iff 4 2).mpr shipped_nonEmpty

/-! ## §8. ★★★★★★ THE COMMUTATION LAW — DISCHARGED, NOT ASSUMED

§5 identifies the stage against `readStageU` per block; `MirrorConjugation.mirror_is_bitReversal_conjugation`
(`MirrorConjugation.lean:399`, R1, PROVED at arbitrary `dim`, `gb`, `W`) identifies each `readStageU`
as `BR ∘ IQFT` at that block's base.  Expanding BOTH sides gives

    stage = BR_b · IQFT_b · BR_a · IQFT_a        (block-grouped, from §5 + R1)
    ref   = BR_b · BR_a · IQFT_b · IQFT_a        (register-grouped, from §8a)

so the two differ by ONE transposition: block A's bit reversal past block B's inverse QFT.  That
transposition is proved below — it is NOT carried as a hypothesis.

⚠ REUSE NOTE.  `SemiClassicalTwoRegIQFT.UB_comm_regA0` hardwires register A to base `0`, register B
to `IQFT b`, and the frame to `(a+b)+t`, so it does not reach the shipped `E = expWire = 400` in an
arbitrary `dim`.  But `RecycledTwoRegFaithful.mapShift_comm_pad` / `mapShift_comm_padctrl` — the two
leaf commutations that law is built from — are ALREADY generic in the ambient dim and in register
B's circuit.  Only the A-side base shift was missing, and `mapShift_comm_mapShift` supplies it by
the same induction as `mapShift_comm_mapId` (which is its `E = 0` case). -/

/-- **★★★★★ REGISTER A AT AN ARBITRARY BASE COMMUTES PAST REGISTER B.**  Strict generalisation of
`RecycledTwoRegFaithful.mapShift_comm_mapId` (the case `E = 0`, where `map_qubits (fun q => q)`
replaces `map_qubits (fun q => E + q)`).

`hle : E + dimA ≤ base` is the disjointness: every A-wire is `E + n < E + dimA ≤ base`, and every
B-wire is `base + r ≥ base`.  `hwt` is what bounds `n < dimA`; without it `BaseUCom dimA`'s wire
indices are unconstrained `Nat`s and the two windows can overlap. -/
theorem mapShift_comm_mapShift {dim' dimB dimA : Nat} (base E : Nat) (c_b : BaseUCom dimB)
    (c_a : BaseUCom dimA) (hwt : UCom.WellTyped dimA c_a) (hle : E + dimA ≤ base) :
    uc_eval (map_qubits (fun r => base + r) c_b : BaseUCom dim')
        * uc_eval (map_qubits (fun q => E + q) c_a : BaseUCom dim')
      = uc_eval (map_qubits (fun q => E + q) c_a : BaseUCom dim')
        * uc_eval (map_qubits (fun r => base + r) c_b : BaseUCom dim') := by
  induction c_a with
  | seq c₁ c₂ ih₁ ih₂ =>
      cases hwt with
      | seq h₁ h₂ =>
        show uc_eval (map_qubits (fun r => base + r) c_b : BaseUCom dim')
              * (uc_eval (map_qubits (fun q => E + q) c₂ : BaseUCom dim')
                * uc_eval (map_qubits (fun q => E + q) c₁ : BaseUCom dim'))
            = (uc_eval (map_qubits (fun q => E + q) c₂ : BaseUCom dim')
                * uc_eval (map_qubits (fun q => E + q) c₁ : BaseUCom dim'))
              * uc_eval (map_qubits (fun r => base + r) c_b : BaseUCom dim')
        rw [← Matrix.mul_assoc, ih₂ h₂, Matrix.mul_assoc, ih₁ h₁, ← Matrix.mul_assoc]
  | app1 u n =>
      cases hwt with
      | app1 hn =>
        cases u with
        | R θ φ lam =>
          show uc_eval (map_qubits (fun r => base + r) c_b : BaseUCom dim')
                * pad_u dim' (E + n) (rotation θ φ lam) = _
          exact mapShift_comm_pad base c_b (E + n) (by omega) (rotation θ φ lam)
  | app2 u m n =>
      cases hwt with
      | app2 hm hn hmn =>
        cases u
        show uc_eval (map_qubits (fun r => base + r) c_b : BaseUCom dim')
              * pad_ctrl dim' (E + m) (E + n) σx = _
        exact mapShift_comm_padctrl base c_b (E + m) (E + n) (by omega) (by omega)
  | app3 u m n p => cases hwt with | app3 _ _ _ _ _ _ => cases u

/-- Block A's bit reversal (wires `[E, E+a)`) against block B's inverse QFT (wires `[E+a, E+a+b)`).
Kept as a NAMED `Prop` because it is the exact seam between the two groupings above; it is
DISCHARGED immediately below, so it never appears as a hypothesis of any deliverable. -/
def DisjointWindowCommute (dim E a b : Nat) : Prop :=
  (uc_eval (map_qubits (fun q => E + (a + q)) (IQFT b : BaseUCom b) : BaseUCom dim) : Square dim)
      * uc_eval (map_qubits (fun q => E + q) (bit_reversal_swaps a : BaseUCom a) : BaseUCom dim)
    = uc_eval (map_qubits (fun q => E + q) (bit_reversal_swaps a : BaseUCom a) : BaseUCom dim)
      * uc_eval (map_qubits (fun q => E + (a + q)) (IQFT b : BaseUCom b) : BaseUCom dim)

/-- **★★★★★★ THE SEAM, CLOSED — ∀ `dim`, ∀ `E`, ∀ `b`; only `0 < a`.**

⚠ `0 < a` is load-bearing, not decoration: it is what `bit_reversal_swaps_well_typed` needs, and
without well-typedness `bit_reversal_swaps a`'s wires are unconstrained `Nat`s that `map_qubits
(E+·)` can push INTO block B's window `[E+a, E+a+b)`, where the two factors need not commute. -/
theorem disjointWindowCommute (dim E a b : Nat) (ha : 0 < a) :
    DisjointWindowCommute dim E a b := by
  have hf : (fun q => E + (a + q)) = (fun r => (E + a) + r) := by funext q; omega
  have hwt : UCom.WellTyped a (bit_reversal_swaps a : BaseUCom a) :=
    FormalRV.SQIRPort.bit_reversal_swaps_well_typed a ha
  show (uc_eval (map_qubits (fun q => E + (a + q)) (IQFT b : BaseUCom b) : BaseUCom dim)
        : Square dim) * _ = _
  rw [hf]
  exact mapShift_comm_mapShift (dim' := dim) (E + a) E (IQFT b : BaseUCom b)
    (bit_reversal_swaps a : BaseUCom a) hwt (by omega)

/-! ### §8a. THE REFERENCE OBJECT, EXPANDED — first theorem ever proved about `idealReadRef` -/

/-- **★★★★★ `idealReadRef` AS A FOUR-FACTOR MATRIX PRODUCT.**  `perBlockBitReversal` and
`idealReadRefCore` had ZERO theorem consumers before this — they were definitions the column cited
but never computed with.  Pure `map_qubits`-over-`seq` plus `map_qubits_comp_local`; no hypotheses,
because no wire bound is needed to REARRANGE a product. -/
theorem idealReadRef_uc_eval_factors (dim E a b : Nat) :
    (uc_eval (IQFTStageSpec.idealReadRef dim E a b) : Square dim)
      = (uc_eval (map_qubits (fun q => E + (a + q))
            (bit_reversal_swaps b : BaseUCom b) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => E + q) (bit_reversal_swaps a : BaseUCom a) : BaseUCom dim))
        * (uc_eval (map_qubits (fun q => E + (a + q)) (IQFT b : BaseUCom b) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => E + q) (IQFT a : BaseUCom a) : BaseUCom dim)) := by
  show (uc_eval (map_qubits (fun q => E + q)
      (UCom.seq (FormalRV.QFT.TwoRegisterQFT.twoRegQFT a b)
        (IQFTStageSpec.perBlockBitReversal a b)) : BaseUCom dim) : Square dim) = _
  show (uc_eval (UCom.seq
      (map_qubits (fun q => E + q) (FormalRV.QFT.TwoRegisterQFT.twoRegQFT a b) : BaseUCom dim)
      (map_qubits (fun q => E + q) (IQFTStageSpec.perBlockBitReversal a b) : BaseUCom dim))
        : Square dim) = _
  rw [uc_eval_seq]
  congr 1
  · show (uc_eval (UCom.seq
        (map_qubits (fun q => E + q)
          (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom (a + b)) : BaseUCom dim)
        (map_qubits (fun q => E + q)
          (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom (a + b)) : BaseUCom dim))
          : Square dim) = _
    rw [uc_eval_seq,
      FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_comp_local
        (fun q => E + q) (fun q => q) (bit_reversal_swaps a),
      FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_comp_local
        (fun q => E + q) (fun q => a + q) (bit_reversal_swaps b)]
  · show (uc_eval (UCom.seq
        (map_qubits (fun q => E + q)
          (map_qubits (fun q => q) (IQFT a) : BaseUCom (a + b)) : BaseUCom dim)
        (map_qubits (fun q => E + q)
          (map_qubits (fun q => a + q) (IQFT b) : BaseUCom (a + b)) : BaseUCom dim))
          : Square dim) = _
    rw [uc_eval_seq,
      FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_comp_local
        (fun q => E + q) (fun q => q) (IQFT a),
      FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_comp_local
        (fun q => E + q) (fun q => a + q) (IQFT b)]

/-! ### §8b. THE IDENTIFICATION -/

/-- **★★★★★★ THE SHIPPED STAGE'S UNITARY **IS** `idealReadRef` — UNCONDITIONALLY.**

Chains: §5 (the two-block split) ⨾ `MirrorConjugation.readStage_is_bitReversal_after_IQFT`
(`MirrorConjugation.lean:437`, R1) at each block ⨾ §8a (the reference expanded) ⨾ §8's transposition.

Both hypotheses are load-bearing: `0 < dim` for the `SKIP` fold seed (`uc_eval_skip`), and
`off + 406 ≤ dim` because `uc_eval` is the ZERO MATRIX on an ill-typed leaf — at an undersized `dim`
BOTH sides collapse to `0` and the equation says nothing
(`ReadIsTwoRegQFT.readStage_identity_is_vacuous_when_it_does_not_fit`). -/
theorem stageU_is_idealReadRef {dim : Nat} (hdim : 0 < dim) (off : Nat)
    (hfit : off + 406 ≤ dim) :
    (uc_eval (stageU dim off) : Square dim)
      = uc_eval (IQFTStageSpec.idealReadRef dim (off + 400) 4 2) := by
  have hc : DisjointWindowCommute dim (off + 400) 4 2 :=
    disjointWindowCommute dim (off + 400) 4 2 (by omega)
  have hbase : (fun q => off + 404 + q) = (fun q => off + 400 + (4 + q)) := by funext q; omega
  rw [stageU_is_the_two_block_read dim off hdim]
  show (uc_eval (readStageU dim (off + 404) 2) : Square dim)
      * uc_eval (readStageU dim (off + 400) 4) = _
  rw [MirrorConjugation.readStage_is_bitReversal_after_IQFT (off + 400) 4 (by omega) (by omega),
    MirrorConjugation.readStage_is_bitReversal_after_IQFT (off + 404) 2 (by omega) (by omega),
    idealReadRef_uc_eval_factors dim (off + 400) 4 2, hbase]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
      (uc_eval (map_qubits (fun q => off + 400 + (4 + q)) (IQFT 2 : BaseUCom 2) : BaseUCom dim))
      (uc_eval (map_qubits (fun q => off + 400 + q)
        (bit_reversal_swaps 4 : BaseUCom 4) : BaseUCom dim)),
    hc, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-! ## §9. ★★★★★★ THE SPEC FIELD, ON THE SHIPPED INSTANTIATED STAGE

⚠ SUBJECT TERM.  The `stage` argument below is `PhysFactorScope.idealQFTStageInst` — the shipped
stage (5) of `ge2021IdealQFTFullShorInst` at its shipped fuel, with the shipped `arrs` and the
shipped `idealEnvG` — reached through `StageComposition.stage_lowersToUnitary`.  It is NOT the
call-inlined transcription of §5, and NOT a hand-built environment.
`StageComposition.shipped_program_reaches_a_stage_that_lowers_to_stageU` locates that same term as
the sixth `.seq` factor of the whole instantiated program. -/

/-- **★★★★★★ FIELD `realisesRef`, AT THE SHIPPED PARAMETERS, UNCONDITIONALLY.**

The spec pins the offset at `0`, so this is `stageU dim 0` against `idealReadRef dim 400 4 2`. -/
theorem shipped_stage_realisesRef {dim : Nat} (hdim : 0 < dim) (hfit : 406 ≤ dim) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RealisesRef idealQFTStageInst arrs dim idealEnvG 400 4 2 := by
  obtain ⟨C, hC, hu⟩ := lowersToUnitary_split (stage_lowersToUnitary dim 0)
  refine ⟨C, hC, ?_⟩
  funext rho
  rw [FormalRV.Shor.ProgramAdapters.SignedBasis.c_eval_of_comUnitary hdim C _ hu rho,
    FormalRV.Shor.ProgramAdapters.SignedBasis.c_eval_of_comUnitary hdim
      (Com.embedU (IQFTStageSpec.idealReadRef dim 400 4 2)) _ rfl rho,
    stageU_is_idealReadRef hdim 0 (by omega)]

/-- ⚠★★★★★ **ANTI-VACUITY FOR `realisesRef`, LEFT SIDE.**  `IdealReadRealisesRef` is an existential
over the lowering witness `c`, and `Circ.skip` lowers to `Com.cskip` — so a spec instance proves
nothing unless the witness is a real circuit.  Here the witness is the shipped stage's own lowering,
which carries THIRTEEN `embedU`/`meas` leaves
(`PhysFactorScope.idealQFTStage_lowering_has_thirteen_ops`), so the `c` produced above is not
`Com.cskip` and not any fold of `Com.cskip`s.

⚠ This closes the LEFT side only.  The RIGHT side's anti-vacuity is `refIsNotIdentity`, which is
OPEN — see the header. -/
theorem shipped_stage_witness_is_not_skip (dim off : Nat) :
    ((idealQFTStageInst.toBaseCom arrs dim idealEnvG off).map
        FormalRV.Shor.ProgramAdapters.SignedTopLevel.comOps) = some 13 :=
  PhysFactorScope.idealQFTStage_lowering_has_thirteen_ops dim off

/-- **★★★★★★ FOUR OF THE FIVE `IdealReadCertified` FIELDS**, unconditionally, at the shipped
parameters, on the shipped instantiated stage.  `refIsNotIdentity` is the ONE field not supplied —
see the header for why `PinnedSeam` §16 does NOT reduce it. -/
theorem idealRead_four_fields {dim : Nat} (hdim : 0 < dim) (hfit : 406 ≤ dim) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RealisesRef idealQFTStageInst arrs dim idealEnvG 400 4 2
    ∧ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_Fits dim 400 4 2
    ∧ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BothBlocksNonEmpty 4 2
    ∧ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BlockRespecting 2 3 4 :=
  ⟨shipped_stage_realisesRef hdim hfit, shipped_fits hfit, shipped_nonEmpty,
    shipped_blockRespecting⟩

/-- ⚠ **AND THE FIFTH FIELD IS EXACTLY WHAT SEPARATES THIS FROM `IdealReadCertified`.**  Given it,
the structure is inhabited at the shipped stage.  Stated as an implication so the remaining gap is a
single named `Prop`, and so no reader can mistake §9 for the full certificate. -/
theorem idealRead_certified_of_refNotIdentity {dim : Nat} (hdim : 0 < dim) (hfit : 406 ≤ dim)
    (hne : FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RefIsNotIdentity dim 400 4 2) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_ReadCertified idealQFTStageInst arrs dim idealEnvG 400 4 2 2 3 4 :=
  { realisesRef := shipped_stage_realisesRef hdim hfit
    refIsNotIdentity := hne
    fits := shipped_fits hfit
    nonEmpty := shipped_nonEmpty
    blockRespecting := shipped_blockRespecting }

/-- **★ THE LEDGER.**  The parametric loop lowers to `stageU`; that unitary is the two-block read;
the block condition rejects the one-block reading; block A's read carries the cross-group `CNOT`;
the stage's unitary IS `idealReadRef`; and four spec fields hold on the SHIPPED stage. -/
theorem blockComposition_ledger {dim : Nat} (hdim : 0 < dim) (hfit : 406 ≤ dim) (off : Nat) :
    LowersToUnitary [] dim
        (Circ.forRange "m" (GExpr.lit 0) (GExpr.lit 3) idealReadBody) (stageEnv 400 2 4) off
        (stageU dim off)
    ∧ (uc_eval (stageU dim off) : Square dim)
        = uc_eval (UCom.seq (readStageU dim (off + 400) 4) (readStageU dim (off + 404) 2))
    ∧ ¬ (∀ j, j < 3 → blockLo 2 (0 + j) 4 = 0 * 2)
    ∧ UHas (BaseUCom.CNOT (off + 400) (off + 403) : BaseUCom dim) (readStageU dim (off + 400) 4)
    ∧ (uc_eval (stageU dim 0) : Square dim) = uc_eval (IQFTStageSpec.idealReadRef dim 400 4 2)
    ∧ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RealisesRef idealQFTStageInst arrs dim idealEnvG 400 4 2
    ∧ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_Fits dim 400 4 2
    ∧ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BothBlocksNonEmpty 4 2
    ∧ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BlockRespecting 2 3 4 :=
  ⟨inlinedStageLoop_lowersTo_stageU off, stageU_is_the_two_block_read dim off hdim,
    shipped_three_groups_are_not_one_block, blockA_read_contains_the_cross_group_CNOT dim off,
    stageU_is_idealReadRef hdim 0 (by omega), shipped_stage_realisesRef hdim hfit,
    shipped_fits hfit, shipped_nonEmpty, shipped_blockRespecting⟩

/-! ###################  BLOCK B — goes in `BlockComposition.lean` §10  ################# -/

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnvG)
open FormalRV.Shor.ProgramAdapters.SignedBasis (LowersToUnitary comUnitary
  lowersToUnitary_split lowersToUnitary_forRange)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies (idealReadBody)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition (stageU groupU
  stageU_is_the_two_block_read stage_lowersToUnitary)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope (idealQFTStageInst)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful (mapShift_comm_pad
  mapShift_comm_padctrl)
open FormalRV.SQIRPort (controlled_Rz map_qubits real_QFTinv_layer bit_reversal_swaps IQFT)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §10. ★★★★★★ THE FIFTH FIELD — `IdealReadRefIsNotIdentity` — AND `IdealReadCertified`

§9 left `IdealReadCertified` one field short.  This section closes that field ON THE CORRECTED
REFERENCE `IQFTStageSpec.idealReadRef` and then inhabits the structure at the shipped stage.

**The content is ONE amplitude.**  `idealReadRef` sends `|0…0⟩` to a state whose `0` component is
`2^(-(a+b)/2)`, not a unit-modulus number; conjugation therefore cannot fix `|0…0⟩⟨0…0|`.

⚠ WHY THE BIT REVERSAL DOES NOT OBSTRUCT — this is the step the header said was missing.
`idealReadRef = BR_perblock ∘ twoRegQFT` (§8a), and the QFT factor sends `|0…0⟩` to the UNIFORM
vector, which is **not** a basis state — so `SQIRPort.bit_reversal_swaps_acts_on_f_to_vec`, the
repo's only fact about how `bit_reversal_swaps` ACTS, does not apply to it.  §10a goes the other way
round: `BR_perblock` FIXES `|0…0⟩`, and a unitary that fixes `|0…0⟩` has row `0` equal to the
identity's row `0` (`row_zero_apply`) — which is exactly and only what the `(0,0)` amplitude needs.
No `map_qubits` matrix-level padding lemma is needed.

⚠ An ALTERNATIVE route exists and was not taken: `Descent/RealDictionary.bit_reversal_swaps_eq_revPerm`
(:245) gives `uc_eval (bit_reversal_swaps n) = revPerm n` outright, and `DictionaryLeg.revPerm_mul_basis`
(:416) would then fix `|0…0⟩` directly.  So the repo DOES carry permutation-matrix theory for this
object; `row_zero_apply` is preferred only because it needs no import from `FormalRV/Descent/` and
generalises to any unitary factor with one known fixed point.

⚠ SCOPE.  Nothing here says the ladder computes the correct inverse Fourier transform, and nothing
here is about outcome probabilities.  The claim is the anti-vacuity one: the reference channel is not
the identity channel, so `IdealReadRealisesRef` is not satisfied by `Circ.skip`. -/

/-! ### §10a. THE BIT REVERSAL — it fixes `|0…0⟩`, and that pins its row `0` -/

/-- `bit_reversal_swaps n` fixes `|0…0⟩`: a permutation of wires cannot move the all-zero basis
state.  REUSES `bit_reversal_swaps_acts_on_f_to_vec` + `applySwapsFrom_apply`; nothing new is proved
about swaps. -/
theorem bit_reversal_swaps_fixes_zero (n : Nat) (hn : 0 < n) :
    (uc_eval (bit_reversal_swaps n : BaseUCom n)) * basis_vector (2 ^ n) 0
      = basis_vector (2 ^ n) 0 := by
  have hz : funbool_to_nat n (fun _ => false) = 0 := by simp
  have h0 : basis_vector (2 ^ n) 0 = f_to_vec n (fun _ => false) := by
    unfold f_to_vec; rw [hz]
  rw [h0, FormalRV.SQIRPort.bit_reversal_swaps_acts_on_f_to_vec n hn]
  unfold f_to_vec
  congr 1
  exact funbool_to_nat_congr n _ _
    (fun i hi => by rw [FormalRV.SQIRPort.applySwapsFrom_apply n _ i hi])

/-- `perBlockBitReversal` is well-typed at its own width `a + b`.

⚠ Load-bearing, not bookkeeping: `uc_eval` is the ZERO MATRIX on an ill-typed leaf, and the
unitarity fact `row_zero_apply` consumes is `uc_eval_unitary_of_wellTyped`. -/
theorem perBlockBitReversal_wellTyped (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    UCom.WellTyped (a + b) (IQFTStageSpec.perBlockBitReversal a b) :=
  UCom.WellTyped.seq
    (FormalRV.QFT.TwoRegisterQFT.wellTyped_map_qubits_id_embed (Nat.le_add_right a b)
      (bit_reversal_swaps a) (FormalRV.SQIRPort.bit_reversal_swaps_well_typed a ha))
    (FormalRV.SQIRPort.wellTyped_map_qubits_shift (bit_reversal_swaps b)
      (FormalRV.SQIRPort.bit_reversal_swaps_well_typed b hb))

/-- …and therefore so is the whole corrected reference core `twoRegQFT ⨾ BR_perblock`. -/
theorem idealReadRefCore_wellTyped (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    UCom.WellTyped (a + b) (IQFTStageSpec.idealReadRefCore a b) :=
  UCom.WellTyped.seq (FormalRV.QFT.TwoRegisterQFT.twoRegQFT_wellTyped a b ha hb)
    (perBlockBitReversal_wellTyped a b ha hb)

/-- `|0…0⟩` on `a + b` wires is the kron of the two block `|0…0⟩`s.  (`kron_vec_combine 0 0` has
value `0 * 2^b + 0 = 0`.) -/
theorem basis_zero_kron (a b : Nat) :
    kron_vec (basis_vector (2 ^ a) 0) (basis_vector (2 ^ b) 0)
      = basis_vector (2 ^ (a + b)) 0 := by
  have hc : ((kron_vec_combine (⟨0, Nat.two_pow_pos a⟩ : Fin (2 ^ a))
      (⟨0, Nat.two_pow_pos b⟩ : Fin (2 ^ b))) : Nat) = 0 := by simp [kron_vec_combine]
  have h := FormalRV.SQIRPort.kron_vec_basis_eq_basis_combine a b
    ⟨0, Nat.two_pow_pos a⟩ ⟨0, Nat.two_pow_pos b⟩
  rw [hc] at h
  exact h

/-- **★★★★ THE PER-BLOCK BIT REVERSAL FIXES `|0…0⟩`.**  Block `a` through the identity embed, block
`b` through the shift — the same two kron-factorisation lemmas §8a's algebra uses, now applied to a
vector instead of rearranged as a product. -/
theorem perBlockBitReversal_fixes_zero (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (uc_eval (IQFTStageSpec.perBlockBitReversal a b)) * basis_vector (2 ^ (a + b)) 0
      = basis_vector (2 ^ (a + b)) 0 := by
  rw [← basis_zero_kron a b,
    show (IQFTStageSpec.perBlockBitReversal a b)
        = UCom.seq (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom (a + b))
            (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom (a + b)) from rfl,
    uc_eval_seq_mul,
    FormalRV.SQIRPort.uc_eval_control_register_circuit_kron_vec (bit_reversal_swaps a)
      (FormalRV.SQIRPort.bit_reversal_swaps_well_typed a ha)
      (basis_vector (2 ^ a) 0) (basis_vector (2 ^ b) 0),
    bit_reversal_swaps_fixes_zero a ha,
    FormalRV.QFT.TwoRegisterQFT.uc_eval_map_qubits_shift_kron_vec (bit_reversal_swaps b)
      (FormalRV.SQIRPort.bit_reversal_swaps_well_typed b hb)
      (basis_vector (2 ^ a) 0) (basis_vector (2 ^ b) 0),
    bit_reversal_swaps_fixes_zero b hb]

/-- **★★★★★ ROW `0` OF A UNITARY THAT FIXES `|0…0⟩` IS ROW `0` OF THE IDENTITY.**

`Mᴴ M = 1` turns `M |0⟩ = |0⟩` into `Mᴴ |0⟩ = |0⟩`, and column `0` of `Mᴴ` **is** row `0` of `M`
conjugated.  So the `0` component of `M v` is the `0` component of `v`, for EVERY `v`.

★ This is the reusable shape: it discharges "an unknown permutation-like factor does not disturb the
amplitude I am reading" without any theory of that factor beyond unitarity + one fixed point. -/
theorem row_zero_apply {N : Nat} (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ)
    (hU : M.conjTranspose * M = 1) (h0 : M * basis_vector N 0 = basis_vector N 0)
    (v : Matrix (Fin N) (Fin 1) ℂ) :
    (M * v) ⟨0, hN⟩ 0 = v ⟨0, hN⟩ 0 := by
  have hadj : M.conjTranspose * basis_vector N 0 = basis_vector N 0 := by
    conv_lhs => rw [← h0]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hrow : ∀ x : Fin N, M ⟨0, hN⟩ x = if x.val = 0 then 1 else 0 := by
    intro x
    have hx := congrFun (congrFun hadj x) 0
    rw [mul_basis_vector_apply M.conjTranspose 0 hN x] at hx
    have hs : (star (M ⟨0, hN⟩ x) : ℂ) = if x.val = 0 then 1 else 0 := by
      simpa [Matrix.conjTranspose_apply] using hx
    have h2 := congrArg (starRingEnd ℂ) hs
    simpa using h2
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · rw [hrow ⟨0, hN⟩]; simp
  · intro c _ hc
    rw [hrow c, if_neg (by simpa [Fin.ext_iff] using hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### §10b. THE AMPLITUDE — the only real content -/

/-- Entry `0` of a `kron_vec` is the product of the two entries `0`. -/
theorem kron_zero_entry {m n : Nat} (x : Matrix (Fin (2 ^ m)) (Fin 1) ℂ)
    (y : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    kron_vec x y ⟨0, Nat.two_pow_pos (m + n)⟩ 0
      = x ⟨0, Nat.two_pow_pos m⟩ 0 * y ⟨0, Nat.two_pow_pos n⟩ 0 := by
  have h1 : (@kron_vec_high m n ⟨0, Nat.two_pow_pos (m + n)⟩) = ⟨0, Nat.two_pow_pos m⟩ := by
    apply Fin.ext; simp [kron_vec_high]
  have h2 : (@kron_vec_low m n ⟨0, Nat.two_pow_pos (m + n)⟩) = ⟨0, Nat.two_pow_pos n⟩ := by
    apply Fin.ext; simp [kron_vec_low]
  rw [kron_vec_apply, h1, h2]

/-- The `(0,0)` entry of the ideal inverse-QFT matrix is the uniform amplitude `2^(-m/2)`
(`IQFT_matrix m y x = 2^(-m/2)·exp(-2πi·xy/2^m)` at `x = 0`). -/
theorem IQFT_matrix_zero_zero (m : Nat) :
    FormalRV.SQIRPort.IQFT_matrix m ⟨0, Nat.two_pow_pos m⟩ ⟨0, Nat.two_pow_pos m⟩
      = (1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) := by
  unfold FormalRV.SQIRPort.IQFT_matrix
  simp

/-- **★★★★★ THE CORE REFERENCE'S `0 → 0` AMPLITUDE IS `2^(-a/2)·2^(-b/2)`.**

`idealReadRefCore = twoRegQFT ⨾ BR_perblock`.  The bit reversal contributes NOTHING to this entry
(§10a `row_zero_apply`), and the QFT factor contributes the two uniform amplitudes — both REUSED
(`uc_eval_twoRegQFT_kron`, which is `iqft_correct` per register).

⚠ `0 < a` and `0 < b` are the hypotheses of `uc_eval_twoRegQFT_kron` and of
`bit_reversal_swaps_well_typed`; neither is decoration. -/
theorem idealReadRefCore_zero_amp (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (uc_eval (IQFTStageSpec.idealReadRefCore a b) * basis_vector (2 ^ (a + b)) 0)
        ⟨0, Nat.two_pow_pos (a + b)⟩ 0
      = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ a) : ℂ))
        * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ b) : ℂ)) := by
  rw [show (IQFTStageSpec.idealReadRefCore a b)
        = UCom.seq (FormalRV.QFT.TwoRegisterQFT.twoRegQFT a b)
            (IQFTStageSpec.perBlockBitReversal a b) from rfl,
    uc_eval_seq_mul,
    row_zero_apply (Nat.two_pow_pos (a + b)) _
      (uc_eval_unitary_of_wellTyped _ (perBlockBitReversal_wellTyped a b ha hb))
      (perBlockBitReversal_fixes_zero a b ha hb),
    ← basis_zero_kron a b,
    FormalRV.QFT.TwoRegisterQFT.uc_eval_twoRegQFT_kron a b ha hb
      (basis_vector (2 ^ a) 0) (basis_vector (2 ^ b) 0),
    kron_zero_entry,
    mul_basis_vector_apply (FormalRV.SQIRPort.IQFT_matrix a) 0 (Nat.two_pow_pos a),
    mul_basis_vector_apply (FormalRV.SQIRPort.IQFT_matrix b) 0 (Nat.two_pow_pos b),
    IQFT_matrix_zero_zero a, IQFT_matrix_zero_zero b]

/-- **★★★★★ THE SAME AMPLITUDE ON THE RELOCATED REFERENCE, AT EVERY `dim` THAT FITS.**

`idealReadRef dim expWire a b` is the core pushed onto `[expWire, expWire + a + b)`; the machine
wires below and above are untouched, so the `0 → 0` amplitude is unchanged.  Transport only:
`map_qubits_comp_local`, then the shift and the identity-embed kron factorisations.

⚠ `hfit` is the spec's own `ReadFitsTheRegister`, and it is doubly load-bearing.  It is what lets
`dim` split as `expWire + ((a+b) + rest)`; and without it `uc_eval` is the ZERO matrix on the
ill-typed leaves, so this amplitude would be `0` rather than `2^(-(a+b)/2)` — a different, and
degenerate, reason for the reference to move a state. -/
theorem idealReadRef_zero_amp (dim expWire a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hfit : FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_Fits dim expWire a b) :
    (uc_eval (IQFTStageSpec.idealReadRef dim expWire a b) * basis_vector (2 ^ dim) 0)
        ⟨0, Nat.two_pow_pos dim⟩ 0
      = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ a) : ℂ))
        * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ b) : ℂ)) := by
  have hfit' : expWire + (a + b) ≤ dim := hfit
  obtain ⟨r, rfl⟩ : ∃ r, dim = expWire + ((a + b) + r) :=
    ⟨dim - expWire - (a + b), by omega⟩
  have hcore : UCom.WellTyped (a + b) (IQFTStageSpec.idealReadRefCore a b) :=
    idealReadRefCore_wellTyped a b ha hb
  have hmid : UCom.WellTyped ((a + b) + r)
      (map_qubits (fun q => q) (IQFTStageSpec.idealReadRefCore a b) : BaseUCom ((a + b) + r)) :=
    FormalRV.QFT.TwoRegisterQFT.wellTyped_map_qubits_id_embed
      (Nat.le_add_right (a + b) r) _ hcore
  rw [show (IQFTStageSpec.idealReadRef (expWire + ((a + b) + r)) expWire a b)
        = map_qubits (fun q => expWire + q)
            (map_qubits (fun q => q) (IQFTStageSpec.idealReadRefCore a b)
              : BaseUCom ((a + b) + r))
      from (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_comp_local
              (fun q => expWire + q) (fun q => q) (IQFTStageSpec.idealReadRefCore a b)).symm,
    ← basis_zero_kron expWire ((a + b) + r),
    FormalRV.QFT.TwoRegisterQFT.uc_eval_map_qubits_shift_kron_vec
      (map_qubits (fun q => q) (IQFTStageSpec.idealReadRefCore a b) : BaseUCom ((a + b) + r))
      hmid (basis_vector (2 ^ expWire) 0) (basis_vector (2 ^ ((a + b) + r)) 0),
    ← basis_zero_kron (a + b) r,
    FormalRV.SQIRPort.uc_eval_control_register_circuit_kron_vec
      (IQFTStageSpec.idealReadRefCore a b) hcore
      (basis_vector (2 ^ (a + b)) 0) (basis_vector (2 ^ r) 0),
    kron_zero_entry, kron_zero_entry, idealReadRefCore_zero_amp a b ha hb]
  simp

/-! ### §10c. ⚠ ANTI-VACUITY CONTROLS, STATED BEFORE THE DISCHARGE -/

/-- ⚠ **THE AMPLITUDE IS `1` AT ZERO WIDTH.**  So `BothBlocksNonEmpty` is not decoration: at
`a = b = 0` the `(0,0)` argument computes `1 = 1` and refutes nothing.

⚠ On its own this is only arithmetic on the RHS formula — it is NOT attributable to the circuit.
The attributable form is §10e's `zero_width_ref_is_the_identity_channel`, which shows the reference
at `a = b = 0` IS the identity channel and hence that `IdealReadRefIsNotIdentity` is FALSE there. -/
theorem zero_width_amplitude_is_one :
    ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ 0) : ℂ)) * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ 0) : ℂ)) = 1 := by
  norm_num

/-- ⚠ **AND IT IS `1/8` AT THE SHIPPED BLOCK SPLIT `(a,b) = (4,2)`.**  The concrete number the whole
field turns on, stated separately so "the reference moves a state" is backed by a computed amplitude
rather than only by an existential. -/
theorem shipped_amplitude_is_one_eighth :
    ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ 4) : ℂ)) * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ 2) : ℂ))
      = 1 / 8 := by
  have h4 : Real.sqrt ((2 : ℝ) ^ 4) = 4 := by
    rw [show ((2 : ℝ) ^ 4) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt ((2 : ℝ) ^ 2) = 2 := by
    rw [show ((2 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, h2]
  norm_num

/-- ⚠ **THE WITNESS STATE IS NOT THE ZERO MATRIX.**  `IdealReadRefMovesAState` is an existential over
`DensityMat`, which is an unconstrained `Square dim`; `0` satisfies `c_eval _ 0 = 0`, so an
existential witnessed by `0` would prove nothing.  This rules that out for the witness used below. -/
theorem zero_state_is_nonzero (dim : Nat) :
    (basis_vector (2 ^ dim) 0 * (basis_vector (2 ^ dim) 0).conjTranspose
      : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h ⟨0, Nat.two_pow_pos dim⟩) ⟨0, Nat.two_pow_pos dim⟩
  rw [Matrix.mul_apply] at h00
  simp [Matrix.conjTranspose_apply, basis_vector] at h00

/-! ### §10d. ★★★★★★ THE FIELD, AND THE CERTIFICATE -/

/-- ★★★★★ **THE TWO FORMS OF THE CORRECTED ANTI-VACUITY FIELD ARE THE SAME OBLIGATION.**

The `idealReadRef` analogue of `PinnedSeam.reference_moves_iff_not_identity`, which is about
`shiftedIQFT` and therefore does not apply here (see the module header). -/
theorem idealReadRef_moves_iff_not_identity (dim expWire a b : Nat) :
    IQFTStageSpec.IdealReadRefMovesAState dim expWire a b
      ↔ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RefIsNotIdentity dim expWire a b := by
  constructor
  · rintro ⟨rho, h⟩ heq
    exact h (by rw [heq]; simp)
  · intro h
    obtain ⟨rho, hrho⟩ := Function.ne_iff.mp h
    exact ⟨rho, by simpa using hrho⟩

/-- **★★★★★★ THE WITNESS, EXHIBITED: THE REFERENCE MOVES `|0…0⟩⟨0…0|`.**

Conjugation by `idealReadRef` sends `|0…0⟩⟨0…0|` to a matrix whose `(0,0)` entry is
`|2^(-(a+b)/2)|² = 2^(-(a+b))`, against `1` for the input.

⚠ Every hypothesis is a named spec field (`BothBlocksNonEmpty` split into its two halves,
`ReadFitsTheRegister`), and each is DISCHARGED at the shipped constants below rather than assumed. -/
theorem idealReadRef_moves_the_zero_state (dim expWire a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hfit : FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_Fits dim expWire a b) :
    IQFTStageSpec.IdealReadRefMovesAState dim expWire a b := by
  refine ⟨basis_vector (2 ^ dim) 0 * (basis_vector (2 ^ dim) 0).conjTranspose, ?_⟩
  intro hEq
  set U := uc_eval (IQFTStageSpec.idealReadRef dim expWire a b) with hUdef
  set w := basis_vector (2 ^ dim) 0 with hwdef
  have hchan : U * (w * w.conjTranspose) * U.conjTranspose = w * w.conjTranspose := hEq
  have hsplit : U * (w * w.conjTranspose) * U.conjTranspose
      = (U * w) * (U * w).conjTranspose := by
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]
  have hlhs : ((U * w) * (U * w).conjTranspose)
        ⟨0, Nat.two_pow_pos dim⟩ ⟨0, Nat.two_pow_pos dim⟩
      = (U * w) ⟨0, Nat.two_pow_pos dim⟩ 0
        * (starRingEnd ℂ) ((U * w) ⟨0, Nat.two_pow_pos dim⟩ 0) := by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  have hrhs : (w * w.conjTranspose) ⟨0, Nat.two_pow_pos dim⟩ ⟨0, Nat.two_pow_pos dim⟩
      = 1 := by
    rw [hwdef, Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, basis_vector]
  have hkey := congrFun (congrFun hchan ⟨0, Nat.two_pow_pos dim⟩) ⟨0, Nat.two_pow_pos dim⟩
  rw [hsplit, hlhs, hrhs, hUdef, hwdef,
    idealReadRef_zero_amp dim expWire a b ha hb hfit] at hkey
  -- `hkey : z · conj z = 1` with `z = 2^(-a/2)·2^(-b/2)` — impossible once `0 < a`.
  have hsa : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ a) := Real.sqrt_pos.mpr (by positivity)
  have hsb : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ b) := Real.sqrt_pos.mpr (by positivity)
  have hsa2 : (Real.sqrt ((2 : ℝ) ^ a)) ^ 2 = (2 : ℝ) ^ a := Real.sq_sqrt (by positivity)
  have hsb2 : (Real.sqrt ((2 : ℝ) ^ b)) ^ 2 = (2 : ℝ) ^ b := Real.sq_sqrt (by positivity)
  have hz : (((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ a) : ℂ))
        * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ b) : ℂ)))
      = ((1 / (Real.sqrt ((2 : ℝ) ^ a) * Real.sqrt ((2 : ℝ) ^ b)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hz, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    Complex.ofReal_inj] at hkey
  field_simp at hkey
  have h2 : (2 : ℝ) ^ a * (2 : ℝ) ^ b = 1 := by
    nlinarith [hsa2, hsb2, hkey, hsa, hsb]
  have hA : (2 : ℝ) ≤ (2 : ℝ) ^ a := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ a := by apply pow_le_pow_right₀ (by norm_num) ha
  have hB : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  nlinarith [h2, hA, hB]

/-- **★★★★★★ THE FIFTH FIELD, PARAMETRIC IN `dim`, `expWire`, `a`, `b`.** -/
theorem idealReadRef_isNotIdentity (dim expWire a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hfit : FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_Fits dim expWire a b) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RefIsNotIdentity dim expWire a b :=
  (idealReadRef_moves_iff_not_identity dim expWire a b).mp
    (idealReadRef_moves_the_zero_state dim expWire a b ha hb hfit)

/-- **★★★★★★ …AT THE SHIPPED CONSTANTS**, with `nonEmpty` and `fits` DISCHARGED, not assumed:
`0 < 4`, `0 < 2`, and `400 + (4 + 2) = 406 ≤ dim`. -/
theorem shipped_refIsNotIdentity {dim : Nat} (hfit : 406 ≤ dim) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RefIsNotIdentity dim 400 4 2 :=
  idealReadRef_isNotIdentity dim 400 4 2 (by norm_num) (by norm_num)
    (show 400 + (4 + 2) ≤ dim by omega)

/-- **★★★★★★★ `IdealReadCertified` IS INHABITED — the first instance of that structure.**

All five fields, on `PhysFactorScope.idealQFTStageInst` at `arrs` / `idealEnvG` — the shipped stage
(5) of `ge2021IdealQFTFullShorInst`, reached through `StageComposition.stage_lowersToUnitary`, NOT a
transcription and NOT a hand-built environment.  §9's `idealRead_certified_of_refNotIdentity` is
consumed here with the one field it was waiting for. -/
theorem shipped_idealRead_certified {dim : Nat} (hdim : 0 < dim) (hfit : 406 ≤ dim) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_ReadCertified idealQFTStageInst arrs dim idealEnvG 400 4 2 2 3 4 :=
  idealRead_certified_of_refNotIdentity hdim hfit (shipped_refIsNotIdentity hfit)

/-- **★ THE LEDGER, AFTER §10.**  The certificate; the state the reference provably moves; the
amplitude that backs it (`1/8`, computed, not bounded); and the zero-width control that shows the
`BothBlocksNonEmpty` field is load-bearing. -/
theorem blockComposition_ledger_v2 {dim : Nat} (hdim : 0 < dim) (hfit : 406 ≤ dim) :
    FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_ReadCertified idealQFTStageInst arrs dim idealEnvG 400 4 2 2 3 4
    ∧ IQFTStageSpec.IdealReadRefMovesAState dim 400 4 2
    ∧ (uc_eval (IQFTStageSpec.idealReadRef dim 400 4 2) * basis_vector (2 ^ dim) 0)
        ⟨0, Nat.two_pow_pos dim⟩ 0 = 1 / 8
    ∧ ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ 0) : ℂ)) * ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ 0) : ℂ)) = 1 :=
  ⟨shipped_idealRead_certified hdim hfit,
   idealReadRef_moves_the_zero_state dim 400 4 2 (by norm_num) (by norm_num)
     (show 400 + (4 + 2) ≤ dim by omega),
   by rw [idealReadRef_zero_amp dim 400 4 2 (by norm_num) (by norm_num)
        (show 400 + (4 + 2) ≤ dim by omega)]
      exact shipped_amplitude_is_one_eighth,
   zero_width_amplitude_is_one⟩

/-! ### §10e. ★ THE TWO CONTROLS THE `(0,0)` ROUTE NEEDS, ON THE CIRCUIT ITSELF -/

/-- **★★★★★ THE WITNESS, RUN.**  Not just `≠`: BOTH entries are COMPUTED.  Conjugation sends
`|0…0⟩⟨0…0|` to a matrix whose `(0,0)` entry is `|1/8|² = 1/64`, against `1` for the input.

⚠ This is what stops `idealReadRef_moves_the_zero_state` from being an existential nobody has
evaluated: the two sides are named numbers, and they differ. -/
theorem shipped_moved_entry_is_one_sixtyfourth (dim : Nat) (hfit : 406 ≤ dim) :
    (BaseCom.c_eval (Com.embedU (IQFTStageSpec.idealReadRef dim 400 4 2))
        (basis_vector (2 ^ dim) 0 * (basis_vector (2 ^ dim) 0).conjTranspose))
        ⟨0, Nat.two_pow_pos dim⟩ ⟨0, Nat.two_pow_pos dim⟩ = 1 / 64
    ∧ ((basis_vector (2 ^ dim) 0 * (basis_vector (2 ^ dim) 0).conjTranspose
          : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ))
        ⟨0, Nat.two_pow_pos dim⟩ ⟨0, Nat.two_pow_pos dim⟩ = 1 := by
  have hamp := idealReadRef_zero_amp dim 400 4 2 (by norm_num) (by norm_num)
      (show 400 + (4 + 2) ≤ dim by omega)
  rw [shipped_amplitude_is_one_eighth] at hamp
  have hconj : (starRingEnd ℂ) ((1 : ℂ) / 8) = (1 : ℂ) / 8 := by
    simp only [map_div₀, map_one]
    norm_num [Complex.ext_iff]
  have hlhs : ∀ M : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
      (M * M.conjTranspose) ⟨0, Nat.two_pow_pos dim⟩ ⟨0, Nat.two_pow_pos dim⟩
        = M ⟨0, Nat.two_pow_pos dim⟩ 0 * (starRingEnd ℂ) (M ⟨0, Nat.two_pow_pos dim⟩ 0) := by
    intro M; rw [Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
  constructor
  · have hchan : (BaseCom.c_eval (Com.embedU (IQFTStageSpec.idealReadRef dim 400 4 2))
          (basis_vector (2 ^ dim) 0 * (basis_vector (2 ^ dim) 0).conjTranspose))
        = (uc_eval (IQFTStageSpec.idealReadRef dim 400 4 2) * basis_vector (2 ^ dim) 0)
          * (uc_eval (IQFTStageSpec.idealReadRef dim 400 4 2)
              * basis_vector (2 ^ dim) 0).conjTranspose := by
      show uc_eval (IQFTStageSpec.idealReadRef dim 400 4 2)
            * (basis_vector (2 ^ dim) 0 * (basis_vector (2 ^ dim) 0).conjTranspose)
            * (uc_eval (IQFTStageSpec.idealReadRef dim 400 4 2)).conjTranspose = _
      rw [Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]
    rw [hchan, hlhs, hamp, hconj]
    norm_num
  · rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply, basis_vector]

/-- Every leaf of the ZERO-WIDTH reference is `ID expWire`, whose `uc_eval` is `1` once
`expWire < dim`. -/
theorem zero_width_leaf_is_identity (dim expWire : Nat) (h : expWire < dim) :
    uc_eval ((map_qubits (fun q => expWire + q)
        (map_qubits (fun q => q) (BaseUCom.SKIP : BaseUCom 0) : BaseUCom 0)) : BaseUCom dim)
      = (1 : Square dim) := by
  have hid : ((map_qubits (fun q => expWire + q)
      (map_qubits (fun q => q) (BaseUCom.SKIP : BaseUCom 0) : BaseUCom 0)) : BaseUCom dim)
      = (BaseUCom.ID expWire : BaseUCom dim) := rfl
  rw [hid]
  exact uc_eval_ID_eq_one h

/-- **⚠★★★★★ THE ATTRIBUTABLE ZERO-WIDTH CONTROL — `BothBlocksNonEmpty` IS LOAD-BEARING.**

At `a = b = 0` the corrected reference is six `ID expWire` gates (`bit_reversal_swaps 0 = SKIP`,
`IQFT 0 = SKIP ⨾ SKIP`), so its channel IS the identity and `IdealReadRefIsNotIdentity` is **FALSE**
there.  `idealReadRef_isNotIdentity` therefore CANNOT be proved without `0 < a` / `0 < b`: the
hypotheses are not decoration, and this is the attributable form of
`zero_width_amplitude_is_one`, which is only arithmetic on the RHS formula.

⚠ Read the exact scope: this refutes `a = b = 0` ONLY.  At `a = 0 < b` the reference is a relocated
`IQFT_b ⨾ BR_b`, which is NOT the identity — so `FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BothBlocksNonEmpty`'s doc-string
("at `a = 0` or `b = 0` the claim is FALSE") is stronger than what is proved, here or anywhere. -/
theorem zero_width_ref_is_the_identity_channel (dim expWire : Nat) (h : expWire < dim) :
    ¬ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RefIsNotIdentity dim expWire 0 0 := by
  have hU : uc_eval (IQFTStageSpec.idealReadRef dim expWire 0 0) = (1 : Square dim) := by
    simp [IQFTStageSpec.idealReadRef, IQFTStageSpec.idealReadRefCore,
      IQFTStageSpec.perBlockBitReversal, FormalRV.QFT.TwoRegisterQFT.twoRegQFT,
      FormalRV.SQIRPort.IQFT, FormalRV.SQIRPort.real_QFTinv_layer,
      FormalRV.SQIRPort.real_QFTinv_layer.countdown,
      FormalRV.SQIRPort.bit_reversal_swaps, FormalRV.SQIRPort.bit_reversal_swaps.loop,
      FormalRV.SQIRPort.map_qubits, zero_width_leaf_is_identity dim expWire h]
  intro hne
  apply hne
  funext rho
  have hc : BaseCom.c_eval (Com.embedU (IQFTStageSpec.idealReadRef dim expWire 0 0)) rho
      = uc_eval (IQFTStageSpec.idealReadRef dim expWire 0 0) * rho
        * (uc_eval (IQFTStageSpec.idealReadRef dim expWire 0 0)).conjTranspose := rfl
  rw [hc, hU]
  simp

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.readCell_lowers_inBlock
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadBody_lowersTo_groupBlockU
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.groupBlockU_at_shipped_group1
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.foldl_seq_congr
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.uc_eval_foldl_seq_acc
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.readStageU_is_the_group_composition
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.groupFold_is_blockRead
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.blockLoop_lowersTo_blockRead
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.stageLoop_is_two_block_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_blockA_groups_share_a_block
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_blockB_group_starts_a_block
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_stageLoop_is_two_block_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.inlinedStageLoop_lowersTo_stageU
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_three_groups_are_not_one_block
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.blockLoop_at_zero_groups
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.blockLoop_at_zero_groups_has_no_named_gate
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.blockA_read_contains_the_cross_group_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.blockB_read_contains_a_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_fits
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_nonEmpty
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_blockRespecting
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_nonEmpty_is_not_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.mapShift_comm_mapShift
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.disjointWindowCommute
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadRef_uc_eval_factors
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.stageU_is_idealReadRef
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_stage_realisesRef
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_stage_witness_is_not_skip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealRead_four_fields
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealRead_certified_of_refNotIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.blockComposition_ledger
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.bit_reversal_swaps_fixes_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.perBlockBitReversal_wellTyped
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadRefCore_wellTyped
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.basis_zero_kron
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.perBlockBitReversal_fixes_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.row_zero_apply
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.kron_zero_entry
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.IQFT_matrix_zero_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadRefCore_zero_amp
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadRef_zero_amp
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.zero_width_amplitude_is_one
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_amplitude_is_one_eighth
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.zero_state_is_nonzero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadRef_moves_iff_not_identity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadRef_moves_the_zero_state
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.idealReadRef_isNotIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_refIsNotIdentity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_idealRead_certified
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.blockComposition_ledger_v2
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_moved_entry_is_one_sixtyfourth
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.zero_width_leaf_is_identity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition.zero_width_ref_is_the_identity_channel
