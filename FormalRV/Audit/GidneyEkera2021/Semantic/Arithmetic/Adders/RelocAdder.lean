import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis

/-!
# Lowering of the separated-band adder at `geGadgets`

This module lowers GE2021's separated-band adder at `geGadgets`: `relocMajChain_lower` and
`relocUmaChainRev_lower` lower the two halves and `relocAdder_lower` the whole `relocAdder`. The gadgets
`relocAdder`, `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ` and `cuccaroUMA` are the same text in
`GE2021.prog` and `CainXu2026.prog`, and everything about them that does not mention a gadget table lives in
`FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis`. A lowering is the one thing that cannot be shared,
since `elabAt geGadgets … (Circ.call "cuccaroMAJ" …)` reduces only because `geGadgets.find` computes, so
each lemma here instantiates the shared lowering at `geGadgets` by `rfl`. `gRunwayAdd`, `mulInPlaceConst`
and `mulFromLowConst` all reach `relocAdder`.
-/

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

/-- the UMA half.  Its predicate is `n - 1 - k = 0`, not `k = 0` — the `.prog` fires the
BOUNDARY cell on the LAST trip, because the reversed chain's index is `n-1-k`. -/
theorem relocUmaChainRev_lower {aenv : ArrEnv}
    (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) :=
  relocUmaChainRev_lower_gen geGadgets dim n accBase addBase F env venv rfl
    (fun _ => rfl) (fun _ => rfl)

/-- **THE WHOLE `relocAdder`, LOWERED**, both halves. -/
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

