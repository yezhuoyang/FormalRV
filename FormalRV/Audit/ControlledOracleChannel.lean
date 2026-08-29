/-
  FormalRV.Audit.ControlledOracleChannel —
  ★★★★★★ **CONTROLLING A LOWERED `Gate` GIVES THE CONTROLLED UNITARY — AND THE `.prog`'s
  MODULAR MULTIPLIER IS THE FIRST INSTANCE.**

  ## §0 WHY THIS FILE EXISTS

  `Corpus/Shor/ControlMatrixLift.lean` proves the load-bearing fact that two comments in this tree
  still deny (see §0b):

      Com.control? q C = some C'  →  ∀ ρ, c_eval C' ρ = M ρ Mᴴ,
        M = pad_u dim q proj0 + pad_u dim q proj1 * comMat C

  — i.e. the control COMPILER is ADEQUATE.  ⚠ **It has no consumer.**  Nothing outside that file
  and the aggregator cites it, so the fact sits one import away from every place it is needed.
  Every one of the three papers runs its oracle under `ctrl j`.

  This file gives it one, at the shape the papers actually present: the controlled cell's body is
  not a hand-built `BaseCom`, it is a **lowered `Gate`** — what `Circ.toGate?` produces from a
  `.prog` call.  Two steps:

    §1  `comMat_gateCom`   — the corpus's `Gate → BaseCom` lowering and the repo's `Gate → BaseUCom`
                             map agree as MATRICES: `comMat (gateCom dim g) = uc_eval (Gate.toUCom dim g)`.
                             ⚠ needs `0 < dim`, and only for `Gate.I` (`gateCom .I = cskip ↦ 1`,
                             `toUCom .I = ID 0`, and `uc_eval (ID 0) = 1` is false at `dim = 0`).
    §2  `control_of_lowered_gate_channel` — ⇒ controlling a lowered gate has channel
                             `M ρ Mᴴ` with `M = |0⟩⟨0|_q ⊗ I + |1⟩⟨1|_q ⊗ uc_eval (Gate.toUCom dim g)`.
                             **This is the textbook controlled-`g`.**

  §3 instantiates at `modmult_MCP_gate` — the gate `50_Shor.prog`'s `modMulMCP` call elaborates to
  (`QParamSpecFactoring.prog_call_toGate`) — so the `.prog`'s controlled-oracle cell provably has
  the channel QPE requires of it.

  ## §0b ⚠⚠ TWO IN-TREE COMMENTS SAY THIS ADEQUACY IS OPEN.  BOTH ARE STALE.

  `Core/ControlCompile.lean` read *"no theorem anywhere says the term `Com.control? c C` MEANS the
  controlled channel of `C`.  Do not cite this compile as adequate"* (checked 2026-08-14 — honest
  when written), and `QParamSpec/ShorSlots.lean:94` repeats it.  `ControlMatrixLift` landed after
  both and nobody went back.  The `ControlCompile` docstring is amended in this same change; the
  `ShorSlots` one is prose inside a header and is left for whoever next edits that file.

  ## §V ⚠ WHAT THIS DOES **NOT** DO

  It does not close `ShorRailBridge` (`ShorSlots.lean:431`), the one arrow behind `shor_S_holds`
  and hence behind `50_Shor.prog`'s top-level `outcomes` row.  That still needs the WHOLE program's
  two rails reconciled — `nparH ; loop ; qftInv ; measurePhase` against `denoteU`'s pre-measurement
  unitary, plus the record read-off.  §3 supplies the loop cell of that reconciliation and nothing
  more.  Do not read §3 as "Shor's outcomes row is closed".

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Shor.ControlMatrixLift
import FormalRV.Audit.QParamSpecFactoring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.ControlledOracleChannel

open FormalRV.Framework
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval` and the gate constructors live under
-- `BaseUCom` — `open FormalRV.Framework` alone reaches neither (it gives `DensityMat`, which is
-- why the signatures elaborated and only the bodies failed).  Same three opens as ControlMatrixLift.
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.BQAlgo
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open Matrix

/-! ## §1 THE TWO `Gate` LOWERINGS AGREE AS MATRICES

`gateCom` (corpus, `Gate → BaseCom`) and `Gate.toUCom` (core, `Gate → BaseUCom`) were written for
different rails.  Arm by arm they match — `I ↦ cskip`/`ID 0`, `X`/`CX`/`CCX` to the same
`BaseUCom` constructor, `seq` to the same order (`comMat (useq a b) = comMat b * comMat a` and
`uc_eval (UCom.seq a b) = uc_eval b * uc_eval a`, both right-to-left). -/

/-- ★★★★★ **THE `Gate` LOWERINGS AGREE.**  Induction over `Gate`; every arm but `I` is `rfl`.

⚠ `0 < dim` IS LOAD-BEARING AND ONLY THE `I` ARM USES IT: `gateCom dim Gate.I = Com.cskip`, whose
`comMat` is `1` by fiat, while `Gate.toUCom dim Gate.I = BaseUCom.ID 0` — a gate AT WIRE 0, whose
`uc_eval` is `1` only once wire `0` exists.  This is the same `cskip`-versus-`ID 0` seam
`ControlMatrixLift`'s header flags as the reason it uses `comMat` rather than `comUnitary`. -/
theorem comMat_gateCom {dim : Nat} (hd : 0 < dim) :
    ∀ g : Gate, comMat (gateCom dim g) = uc_eval (Gate.toUCom dim g) := by
  intro g
  induction g with
  | I => exact (uc_eval_ID_eq_one hd).symm
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl
  | seq g h ihg ihh =>
      show comMat (gateCom dim h) * comMat (gateCom dim g) = _
      rw [ihg, ihh]
      rfl

/-! ## §2 CONTROLLING A LOWERED GATE -/

/-- ★★★★★★ **THE CONTROLLED LOWERED GATE IS THE CONTROLLED UNITARY.**

If the control compiler accepts the lowering of `g` at wire `q`, the compiled command's channel is
conjugation by

    M = |0⟩⟨0|_q ⊗ I  +  |1⟩⟨1|_q ⊗ uc_eval (Gate.toUCom dim g)

— the textbook controlled-`g`, with no residue and no phase.

Hypotheses are minimal and none is about the compiled term: `0 < dim`, `q < dim`, `g` well typed,
and the compile itself.  Freshness (`q ∉ support` at every leaf) and measurement-freeness are
CONCLUSIONS of `Com.control? q _ = some C'`, discharged inside `c_eval_control?_eq`. -/
theorem control_of_lowered_gate_channel {dim q : Nat} (hd : 0 < dim) (hq : q < dim)
    (g : Gate) (hwt : Gate.WellTyped dim g)
    (C' : BaseCom dim) (h : Com.control? q (gateCom dim g) = some C')
    (ρ : DensityMat dim) :
    c_eval C' ρ
      = (pad_u dim q proj0 + pad_u dim q proj1 * uc_eval (Gate.toUCom dim g)) * ρ
        * (pad_u dim q proj0 + pad_u dim q proj1 * uc_eval (Gate.toUCom dim g))ᴴ := by
  rw [c_eval_control?_eq hq (gateCom dim g) C' h (leafWT_gateCom g hwt) ρ, comMat_gateCom hd g]

/-! ## §3 THE `.prog`'s MODULAR MULTIPLIER, UNDER CONTROL

`QParamSpecFactoring.prog_call_toGate` says `50_Shor.prog`'s `modMulMCP` call elaborates to
`modmult_MCP_gate bits N a ainv`.  §2 at that gate is therefore a statement about the artifact's
own loop cell, not about a circuit chosen to be convenient. -/

/-- ★★★★★★ **THE `.prog`'s CONTROLLED MODULAR MULTIPLIER HAS THE QPE ORACLE'S CHANNEL.**

`c_eval` of the compiled `ctrl q` cell is conjugation by `|0⟩⟨0|_q ⊗ I + |1⟩⟨1|_q ⊗ U`, where `U`
is the unitary of the gate `50_Shor.prog`'s `modMulMCP` gadget elaborates to — the same `U` whose
`MultiplyCircuitProperty` drives `QParamSpecFactoring.prog_modMulMCP_factors_N`.

⚠ SCOPE: this is the loop CELL.  See §V — it does not by itself close the program's `outcomes`. -/
theorem prog_controlled_modmul_channel {dim q : Nat} (hd : 0 < dim) (hq : q < dim)
    (bits N a ainv : Nat) (hwt : Gate.WellTyped dim (modmult_MCP_gate bits N a ainv))
    (C' : BaseCom dim)
    (h : Com.control? q (gateCom dim (modmult_MCP_gate bits N a ainv)) = some C')
    (ρ : DensityMat dim) :
    c_eval C' ρ
      = (pad_u dim q proj0
          + pad_u dim q proj1 * uc_eval (Gate.toUCom dim (modmult_MCP_gate bits N a ainv))) * ρ
        * (pad_u dim q proj0
          + pad_u dim q proj1 * uc_eval (Gate.toUCom dim (modmult_MCP_gate bits N a ainv)))ᴴ :=
  control_of_lowered_gate_channel hd hq _ hwt C' h ρ

/-! ### The body §3 controls is the QPE oracle itself: `QParamSpecFactoring.prog_gate_is_the_oracle`
already says `modexpFamilyMCP bits N a ainv i = Gate.toUCom _ (modmult_MCP_gate bits N (a^(2^i)%N)
(ainv^(2^i)%N))` by `rfl`, so the unitary §3 puts under control and the unitary the factoring
bound consumes are ONE object.  Not restated here — cited, so there is only one such theorem. -/

/-! ## §4 ANTI-VACUITY CONTROLS -/

/-- **CONTROL (1) — §2 REPRODUCES THE TREE'S OWN WITNESS.**  `ControlMatrixLift`'s
`witness_gateCom_cCNOT_channel` was proved by hand from `comMat_gateCom_CX` (a `rfl` at one gate).
Deriving the same equation from the GENERAL §2 checks that §1's induction, the projector order and
the `Gate.toUCom` arm all line up — any of the three being wrong would break this. -/
theorem general_theorem_reproduces_the_CX_witness :
    ∀ ρ : DensityMat 3,
      c_eval (Com.embedU (BaseUCom.CCX 2 0 1)) ρ
        = (pad_u 3 2 proj0 + pad_u 3 2 proj1 * uc_eval (BaseUCom.CNOT 0 1 : BaseUCom 3)) * ρ
          * (pad_u 3 2 proj0 + pad_u 3 2 proj1 * uc_eval (BaseUCom.CNOT 0 1 : BaseUCom 3))ᴴ :=
  fun ρ => control_of_lowered_gate_channel (by norm_num) (by norm_num)
    (Gate.CX 0 1) cx_wt _ cx_control? ρ

/-- **CONTROL (2) — THE COMPILER'S GUARD BITES ON LOWERED GATES TOO.**  §2's hypothesis
`Com.control? q (gateCom dim g) = some C'` is not automatic: controlling `Gate.X 0` AT wire `0`
is REFUSED, so no instance of §2 can quietly be about a self-controlled body — the configuration
`ControlMatrixLift`'s `control_formula_fails_on_support_wire` shows the formula is FALSE on. -/
theorem the_guard_refuses_a_self_control :
    Com.control? 0 (gateCom 1 (Gate.X 0)) = none := by
  refine Com.control?_embedU_of_mem 0 (BaseUCom.X 0) ?_
  simp [BaseUCom.X]

end FormalRV.Audit.ControlledOracleChannel
