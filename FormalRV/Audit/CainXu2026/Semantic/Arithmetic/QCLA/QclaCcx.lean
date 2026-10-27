import FormalRV.Audit.CainXu2026.Semantic.Preparation.Prep

/-!
# Cain–Xu CCX band row: parsed `qclaInitG`

This module binds the parsed `qclaInitG` block of `CainXu2026.prog` as `cxInitGReq`, the first row whose
`ensures` nests one `define` inside another. The row on the band fold is not proved in this module; its
section note (§8) describes it.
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
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxInitGReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInitG"
/-! ## §8 `qclaInitG` — THE FIRST ROW WHOSE `ensures` NESTS ONE `define` INSIDE ANOTHER

    gadget qclaInitG[…](n, qa, qb, st, qz):
      for 0 ≤ k < n:
        CCX(qa + st*k, qb + st*k, qz + k + 1)

    spec qclaInitG:
      ∀ u < 2^n . ∀ v < 2^n . ∀ z < 2^n .
        assumes {{ |u⟩_q[qa, qa+st*n : st) ⊗ |v⟩_q[qb, qb+st*n : st) ⊗ |z⟩_q[qz+1, qz+n+1) }}
        ensures {{ |u⟩ ⊗ |v⟩ ⊗ |xorN(n, z, andN(n, u, v))⟩_q[qz+1, qz+n+1) }}

**`xorN(n, z, andN(n, u, v))` IS WHY `xorN_value_at` HAD TO EXIST.**  The `∀ f` form demanded
its argument at EVERY fuel, which a nested `define` can never satisfy — `.app` is the one
fuel-consuming arm, so `andN(n,u,v)` evaluates to `0` at small fuel.  Rail §8a′ now ships the
single-fuel form and this is its first consumer.

THE FUEL ARITHMETIC IS THE WHOLE PLUMBING: the OUTER `xorN` at `k = n` needs its argument at
`F' + n`, and the INNER `andN` chain delivers at `F + (n+1)`.  Setting `F' = F + 1` makes those the
same number — which is why this block is stated at `(F+1) + (n+1)` and not at `F + (n+1)`.

NO BINDER BOUND IS NEEDED HERE, unlike `qclaInitP`: the mask is `(u &&& v) % 2^n` and the band
reads only bits `< n`, so `% 2^n` is invisible.  `qclaInitP` needed `u < 2^n` because its mask was
`u` itself. -/

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
