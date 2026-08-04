/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering
  ═══════════════════════════════════════════════════════════════
  ★★★★★ **THE CELL-LEVEL LOWERING OF THE COHERENT READ — `Circ.cphase` IS the repo's
  `controlled_Rz`.**

  `Circ.toBaseCom`'s dedicated `.ctrl q (.Rz t k)` arm (`GateLangLower.lean:101-110`) writes out a
  five-gate `Rz ; CNOT ; Rz ; CNOT ; Rz` term.  Its own docstring says that term is *definitionally*
  `SQIRPort.controlled_Rz` (`QPE/ControlledGates.lean:129`) at the same arguments, and that it is
  written out only because `GateLangLower` sits in the FROZEN program layer with a four-module
  import closure (`check_layering` R8) and cannot import `QPE`.

  This module sits ABOVE that layer and can see both, so it turns that remark into `rfl` theorems.
  Everything here is general — nothing is specific to GE2021 — which is the point: it is the bridge
  from the program language's controlled phase to the repo's already-proved controlled-phase theory
  (`crzFoldUComAt`, `coherentLadderAt`, `uc_eval_map_qubits_inverse_qft_phase_ladder`, …).

  ## Why this is the shape the ideal read needs

  The shipped read cell (`GE2021IdealQFT.lean:147-153`) is

      forRange "t" ((m·wExp/nA)·nA) (m·wExp+i) (cphase (expWire+t) (expWire+g) (g−t))
        ⨾ H (expWire + g)                                    where g = m·wExp+i

  `toBaseCom`'s `.forRange` arm is a LEFT fold seeded at `some Com.cskip` (`GateLangLower.lean
  :126-132`), and the repo's `crzFoldUComAt` (`SemiClassicalTwoRegIQFT.lean:226-229`) is a LEFT fold
  over `List.range'` seeded at `BaseUCom.SKIP` with the same `UCom.seq U (controlled_Rz …)` step.
  `coherentLadderAt` (:263) is then exactly `crzFold ; H`.  So the cell and the repo's offset ladder
  are the SAME SHAPE, and §1 is what makes that identification available.

  ⚠ THE INDEX CONVENTIONS ARE MIRRORED, AND THAT IS NOT FIXED HERE.  The Circ ladder has its
  controls BELOW the target (`t < g`, angle index `g − t`); the repo's `ladderAngleAt`/`crzFoldUComAt`
  have controls ABOVE (`jc > base+k`, angle index `jc − (base+k)`).  Measured consequence
  (`.recycle_design/validate_idealqft_reference_unitary.py`, checks C8a/C8b/NC-E/NC-F): the shipped
  stage is the per-block bit-reversal CONJUGATION

      stage = (BR · countdown · BR)_a ⊗ (BR · countdown · BR)_b

  and there is provably NO one-sided correction.  Closing that is a separate obligation; this module
  only supplies the cell identification it rests on.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.QPE.ControlledGates
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.SQIRPort (controlled_Rz)

set_option autoImplicit false

/-! ## §1. ★★★★★ THE CONTROLLED PHASE — `rfl`, at ANY parameters

The angle convention is the language's own: `Circ.Rz q k` carries `-(π / 2^k)`
(`GateLang.lean:1060`, restated at `GateLangLower.lean:62`). -/

/-- **★★★★★ `Circ.cphase` LOWERS TO THE REPO'S `controlled_Rz`.**

This is the theorem that lets every proved fact about `controlled_Rz` apply to the program
language's controlled phase.  Before the dedicated `toBaseCom` arm existed, every controlled phase
lowered to `none` (the general `.ctrl` arm routes through `toGate?`, which is `none` on `.Rz`
because `Gate` has no Z) — and since `toBaseCom!` is `.getD Com.cskip`, any weld through it over a
program containing a `CZ` was a true theorem about the IDENTITY. -/
theorem cphase_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (cE tE kE : GExpr) :
    (Circ.cphase cE tE kE).toBaseCom aenv dim env off
      = some (Com.embedU
          (controlled_Rz (off + cE.eval env aenv) (off + tE.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (kE.eval env aenv))) : BaseUCom dim)) := rfl

/-- **`Circ.CZ` is the `k = 0` instance** — `Circ.CZ a b = .ctrl a (.Rz b 0)` (`GateLang.lean:202`),
so its angle is `-(π / 2^0) = -π`. -/
theorem CZ_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (aE bE : GExpr) :
    (Circ.CZ aE bE).toBaseCom aenv dim env off
      = some (Com.embedU
          (controlled_Rz (off + aE.eval env aenv) (off + bE.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom dim)) := rfl

/-- **The Hadamard rung.**  The closing `H` of every ladder cell. -/
theorem H_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (qE : GExpr) :
    (Circ.H qE).toBaseCom aenv dim env off
      = some (Com.embedU (BaseUCom.H (off + qE.eval env aenv) : BaseUCom dim)) := rfl

/-! ## §2. ⚠ ANTI-VACUITY — the lowering is not `Com.cskip`, by a NAMED GATE

Per this repo's own rule, a `≠ cskip` test or a `useq` head proves nothing.  These pin the emitted
term to a NAMED gate at a CONCRETE wire, which is the discriminant that has teeth. -/

/-- **The controlled phase emits a real five-gate term, not the identity.**  Its head is
`BaseUCom.Rz` at the CONTROL wire — the first of `controlled_Rz`'s five gates. -/
theorem cphase_lowering_head_is_Rz_on_the_control
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (cE tE kE : GExpr) :
    ∃ rest : BaseUCom dim,
      (Circ.cphase cE tE kE).toBaseCom aenv dim env off
        = some (Com.embedU (UCom.seq
            (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (kE.eval env aenv)) / 2)
              (off + cE.eval env aenv)) rest)) :=
  ⟨_, rfl⟩

/-- **…and it is NOT `Com.cskip`.**  Follows from §1 by constructor disjointness on `Com`, so it is
a consequence of the named-gate identification rather than an independent shape test. -/
theorem cphase_lowering_ne_cskip (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (cE tE kE : GExpr) :
    (Circ.cphase cE tE kE).toBaseCom aenv dim env off ≠ some (Com.cskip : BaseCom dim) := by
  rw [cphase_toBaseCom]
  intro h
  injection h with h'
  cases h'

/-- **The Hadamard rung likewise.** -/
theorem H_lowering_ne_cskip (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (qE : GExpr) :
    (Circ.H qE).toBaseCom aenv dim env off ≠ some (Com.cskip : BaseCom dim) := by
  rw [H_toBaseCom]
  intro h
  injection h with h'
  cases h'

/-! ## §3. ⚠ THE ATTRIBUTABLE CONTROL — the dedicated arm is load-bearing

Without `toBaseCom`'s `.ctrl _ (.Rz _ _)` arm, a controlled phase would fall through to the general
`.ctrl` arm, which routes the body through `toGate?` — and `toGate?` is `none` on `.Rz`
(`GateLang.lean:994`) because `Gate` is `{I, X, CX, CCX, seq}` with no Z.  This exhibits that
failure on a control whose body is NOT an `Rz`, so §1 cannot be mistaken for a general fact about
`.ctrl`. -/

/-- **A quantum control over a Hadamard does NOT lower** — `Gate` cannot express it, so the general
`.ctrl` arm returns `none`.  This is the negative control for §1: the dedicated arm is what makes
the phase ladder lowerable at all, and it does not extend to arbitrary bodies. -/
theorem ctrl_H_does_not_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (cE qE : GExpr) :
    (Circ.ctrl cE (Circ.H qE)).toBaseCom aenv dim env off = none := rfl

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.cphase_toBaseCom
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.CZ_toBaseCom
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.H_toBaseCom
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.cphase_lowering_head_is_Rz_on_the_control
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.cphase_lowering_ne_cskip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.H_lowering_ne_cskip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadCellLowering.ctrl_H_does_not_lower
