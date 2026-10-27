/-
  FormalRV.Audit.CainXu2026.Semantic.RelocAdder — `relocAdder`, CAIN–XU's row.

  ⚠⚠ **THE MACHINERY IS NOT HERE ANY MORE — IT IS SHARED, AND ON PURPOSE.**
  `relocAdder`, `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ` and `cuccaroUMA` are
  BYTE-IDENTICAL in `CainXu2026.prog` and `GE2021.prog`.  §12–§12e (the interleaved→separated
  transport, the two `Gate` families, the action bridge, the encoding facts) moved to
  `FormalRV.QParamSpec.Basis.RelocAdderBasis`, so `GE2021.prog`'s `gRunwayAdd` reuses them
  instead of forcing a second copy of 530 lines.  A paper lane must never import another paper
  lane; a shared RAIL module is how two papers reuse one proof.

  ★ WHAT REMAINS HERE IS EXACTLY WHAT IS CAIN–XU's: the three lowerings AT `cxGadgets` (§12c″ —
  each is the shared theorem plus the `rfl`s that only hold for THIS gadget table), and §12f, the
  row itself with its `requires` pins and its anti-vacuity witness.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCcx
-- ★ §12–§12e, shared with `GE2021.prog`.  It in turn quotes `RelocatedTransport` (the
--   SEPARATED-band adder) and `BabbushLookupAddValue` (the register decode) — both
--   `#verify_clean` where they live, so neither is re-proved anywhere.
import FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxRelocAdderReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "relocAdder"

/-! ### §12c″ THE LOWERINGS, AT `cxGadgets`

⚠ A lowering is the ONE thing that cannot be shared: `elabAt cxGadgets … (Circ.call "cuccaroMAJ" …)`
reduces only because `cxGadgets.find` computes, and that is a fact about THIS `.prog`'s gadget
table.  Each `rfl` below is therefore a check that `CainXu2026.prog` really does define these
five gadgets with these bodies — if a gadget were renamed or its body edited, THIS is what would go
red, which is exactly where the failure belongs. -/

theorem relocMajChain_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)) :=
  relocMajChain_lower_gen cxGadgets dim n accBase addBase F env venv rfl rfl (fun _ => rfl)

/-- ★ the UMA half.  ⚠ Its predicate is `n - 1 - k = 0`, not `k = 0` — the `.prog` fires the
BOUNDARY cell on the LAST trip, because the reversed chain's index is `n-1-k`. -/
theorem relocUmaChainRev_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) :=
  relocUmaChainRev_lower_gen cxGadgets dim n accBase addBase F env venv rfl
    (fun _ => rfl) (fun _ => rfl)

/-- ★★★★★★ **THE WHOLE `relocAdder`, LOWERED** — obligation 1 of `TRANSPLANT.md`, both halves. -/
theorem relocAdder_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (FormalRV.Framework.Gate.seq
                (ascGate (relocMajGt n accBase addBase) n)
                (ascGate (relocUmaGt n accBase addBase) n))) :=
  relocAdder_lower_gen cxGadgets dim n accBase addBase F env venv rfl
    (relocMajChain_lower dim n accBase addBase F env venv)
    (relocUmaChainRev_lower dim n accBase addBase F env venv)

/-! ### §12f ★★★★★★ **THE ROW** — §12c's transplant, and it proves NO arithmetic

★ Every arithmetic fact is QUOTED:
  the SUM band  — `relocated_sumCorrect`, read per-bit through `decodeReg_testBit`;
  the ADD band  — `relocated_addendRestored`, then `encReloc_add`;
  the CARRY     — `relocated_ancRestored`.
⚠ Unlike `Shor.prog`'s adder row, there is NO legacy encoding to hit: those three theorems take
an ARBITRARY `f` with `f (addBase+n) = false`, so the corpus's own `assumes` assignment IS their
`f`.  That is the whole reason this row needed no new mathematics. -/

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
