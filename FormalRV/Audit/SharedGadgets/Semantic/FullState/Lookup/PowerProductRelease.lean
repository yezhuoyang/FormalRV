import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProduct

/-!
# Measuring full-state row of the `powerProductRelease` leaf: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.PowerProductRelease`
that read no program: `pprM`, `pprPreN`, `pprQ`, `pprBinds`, `PPRGeom`. Beverland2022, CainXu2026
and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.PowerProductRelease` keeps the rows that
read `GE2021.prog`.
-/

set_option autoImplicit false

/-! ## The `powerProductRelease` leaf under its measuring full-state row

Each release cell measures a power-product wire in the `X` basis and corrects the phase with a
`CZ`; the tail undoes the seed `CX`s and the `X`. Forgetting the records, the band is clear and
every other wire keeps its value. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.SemanticProof (ppUpto)
open FormalRV.Audit.SharedGadgets.LookupPP (relAct FixesOn_relAct)
open FormalRV.Audit.SharedGadgets.PPRelease (wsum relW ppReleaseCom lamCZ)
open FormalRV.Audit.SharedGadgets.HoarePPReleaseCoh (release_pair)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Audit.Shared.WordContract
open Matrix

/-- the record count -/
abbrev pprM (k : Nat) : Nat := 2 ^ k - k - 1

/-- the input: the band holds the power products of the address, the records are clear -/
def pprPreN (ab pp k cb z : Nat) : Nat :=
  setRegN (setRegN z pp (2 ^ k) (ppWordN k (getRegN z ab k))) cb (pprM k) 0

/-- the band cleared -/
def pprQ (pp k z : Nat) : Nat := setRegN z pp (2 ^ k) 0

/-! ### The row -/

abbrev pprBinds (dim k ab pp cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("k", k), ("addrBase", ab), ("ppBase", pp), ("cb", cb)]

structure PPRGeom (dim k ab pp cb : Nat) : Prop where
  hsep : ab + k ≤ pp
  hdim : pp + 2 ^ k ≤ dim
  hcb : pp + 2 ^ k ≤ cb
  hcbd : cb + pprM k ≤ dim

end FormalRV.Audit.SharedGadgets.FullState
