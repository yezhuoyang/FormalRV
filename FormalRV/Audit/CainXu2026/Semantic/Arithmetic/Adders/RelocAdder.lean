import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCcx
-- §12–§12e, shared with `GE2021.prog`.  It in turn quotes `RelocatedTransport` (the
--   Separated-band adder) and `BabbushLookupAddValue` (the register decode) — both
--   `#verify_clean` where they live, so neither is re-proved anywhere.
import FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis

/-!
# Cain–Xu `relocAdder` lowerings at `cxGadgets`

This module holds the Cain–Xu part of the relocated Cuccaro adder. The blocks `relocAdder`,
`relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ` and `cuccaroUMA` are textually identical in
`CainXu2026.prog` and `GE2021.prog`, so the interleaved-to-separated transport, the `Gate` families,
the action bridge and the encoding facts live in the shared module `RelocAdderBasis`; a paper audit
never imports another paper audit. What stays here is the binding `cxRelocAdderReq` and the three
lowerings at `cxGadgets`, `relocMajChain_lower`, `relocUmaChainRev_lower` and `relocAdder_lower`,
each the shared theorem plus the `rfl`s that hold only for this gadget table. The row itself is not
proved in this module.
-/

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

/-! ### §12c″ The lowerings, at `cxGadgets`

A lowering is the one thing that cannot be shared: `elabAt cxGadgets … (Circ.call "cuccaroMAJ" …)`
reduces only because `cxGadgets.find` computes, and that is a fact about this `.prog`'s gadget
table.  Each `rfl` below is therefore a check that `CainXu2026.prog` really does define these
five gadgets with these bodies — if a gadget were renamed or its body edited, this is what would go
red, which is exactly where the failure belongs. -/

theorem relocMajChain_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)) :=
  relocMajChain_lower_gen cxGadgets dim n accBase addBase F env venv rfl rfl (fun _ => rfl)

/-- the UMA half.  Its predicate is `n - 1 - k = 0`, not `k = 0` — the `.prog` fires the
boundary cell on the last trip, because the reversed chain's index is `n-1-k`. -/
theorem relocUmaChainRev_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) :=
  relocUmaChainRev_lower_gen cxGadgets dim n accBase addBase F env venv rfl
    (fun _ => rfl) (fun _ => rfl)

/-- **The whole `relocAdder`, lowered** — obligation 1 of `TRANSPLANT.md`, both halves. -/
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

end FormalRV.Audit.CainXu2026.SemanticProof
