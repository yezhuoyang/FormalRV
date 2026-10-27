/-
  FormalRV.Audit.GidneyEkera2021.Semantic.RelocAdder — the SEPARATED-band adder, at `geGadgets`.

  ⚠⚠ **THE MACHINERY IS SHARED.**  `relocAdder`, `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ`
  and `cuccaroUMA` are BYTE-IDENTICAL in `GE2021.prog` and `CainXu2026.prog`, and everything
  about them that does not mention a gadget table lives in
  `FormalRV.QParamSpec.Basis.RelocAdderBasis`.  A lowering is the ONE thing that cannot be shared —
  `elabAt geGadgets … (Circ.call "cuccaroMAJ" …)` reduces only because `geGadgets.find` computes —
  so this file is exactly the seven `rfl`s that check `GE2021.prog` really defines these five
  gadgets with these bodies, and nothing else.

  ★ WHY IT IS ITS OWN FILE: `gRunwayAdd` and `mulInPlaceConst` / `mulFromLowConst` both reach
  `relocAdder`, and the first of them had these instantiations inline.  A second consumer makes
  that a duplication, so they moved here — the same shape `CainXu2026.prog`'s lane already has.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

theorem relocMajChain_lower {aenv : ArrEnv}
    (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)) :=
  relocMajChain_lower_gen geGadgets dim n accBase addBase F env venv rfl rfl (fun _ => rfl)

/-- ★ the UMA half.  ⚠ Its predicate is `n - 1 - k = 0`, not `k = 0` — the `.prog` fires the
BOUNDARY cell on the LAST trip, because the reversed chain's index is `n-1-k`. -/
theorem relocUmaChainRev_lower {aenv : ArrEnv}
    (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) :=
  relocUmaChainRev_lower_gen geGadgets dim n accBase addBase F env venv rfl
    (fun _ => rfl) (fun _ => rfl)

/-- ★★★★★★ **THE WHOLE `relocAdder`, LOWERED**, both halves. -/
theorem relocAdder_lower {aenv : ArrEnv}
    (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (FormalRV.Framework.Gate.seq
                (ascGate (relocMajGt n accBase addBase) n)
                (ascGate (relocUmaGt n accBase addBase) n))) :=
  relocAdder_lower_gen geGadgets dim n accBase addBase F env venv rfl
    (relocMajChain_lower dim n accBase addBase F env venv)
    (relocUmaChainRev_lower dim n accBase addBase F env venv)

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29

