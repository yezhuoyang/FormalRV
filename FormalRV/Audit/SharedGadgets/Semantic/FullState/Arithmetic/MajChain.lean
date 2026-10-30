import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract

/-!
# Full-state row of `relocMajChain` from the `cuccaroMAJ` contract: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MajChain` that read no
program: `ChainCtx`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MajChain` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `relocMajChain` from the `cuccaroMAJ` contract only

The parent's proof obtains each trip's command from `maj_parsedCall` (an opaque `C` with the
parsed MAJ row), and nothing else about MAJ. The arithmetic below is about the spec functions
`majN`/`majSpec`; it would hold unchanged for any MAJ implementation meeting the same row. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Framework.Boolean (majority)
open GEWordContract
open Matrix

/-! ### Values of the new source defines -/

structure ChainCtx (c : Ctx) (dim n accBase addBase : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  acc : c.lookupVar "accBase" = (accBase : ℂ)
  add : c.lookupVar "addBase" = (addBase : ℂ)

theorem ChainCtx.word {c : Ctx} {dim n accBase addBase : Nat}
    (h : ChainCtx c dim n accBase addBase) (g : Nat → ℂ) (z : Nat) :
    ChainCtx ((ampCtx c g).withVar "z" (z : ℂ)) dim n accBase addBase := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]
  exacts [h.dim, h.n, h.acc, h.add]

end GEFullStatePilot
