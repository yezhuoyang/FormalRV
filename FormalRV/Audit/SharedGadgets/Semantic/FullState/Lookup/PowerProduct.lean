import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.MaskedPhase

/-!
# Full-state row of the `powerProduct` leaf: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.PowerProduct` that read no
program: `ppWordN`, `testBit_ppWordN`, `ppPreN`, `ppPostN`, `ppBinds`, `PPGeom`. CainXu2026 and
GidneyEkera2021 use them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.PowerProduct` keeps the
rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The `powerProduct` leaf under its full-state row

The leaf writes, into its clear power-product band, the word whose bit `S` is `ppSpec(k, a, S)`
for the address `a`; every other wire keeps its value. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppProd ppUpto ppProd_eq ppSpecBody ppInnerAct
  ppOuterAct ppFold ppPrefixAct)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open GEWordContract
open Matrix

/-! ### The band word -/

/-- the power-product word of address `a` -/
def ppWordN (k a : Nat) : Nat := maskN (2 ^ k) 0 1 (fun S ↦ ppProd a S k)

theorem ppProd_lt (a S k : Nat) : ppProd a S k < 2 := by
  rw [ppProd_eq]; split <;> decide

theorem testBit_ppWordN (k a S : Nat) (hS : S < 2 ^ k) :
    (ppWordN k a).testBit S = ppUpto a S k := by
  unfold ppWordN
  have h := testBit_maskN_at (2 ^ k) 0 1 (fun S ↦ ppProd a S k) (by decide)
    (fun S ↦ ppProd_lt a S k) S hS
  rw [Nat.zero_add, Nat.one_mul] at h
  rw [h]
  show decide (ppProd a S k = 1) = _
  rw [ppProd_eq]
  cases ppUpto a S k <;> decide

/-- the input: the band cleared -/
def ppPreN (pp k z : Nat) : Nat := setRegN z pp (2 ^ k) 0

/-- the output: the band holding the power products of the address -/
def ppPostN (ab pp k z : Nat) : Nat := setRegN z pp (2 ^ k) (ppWordN k (getRegN z ab k))

/-! ### The row -/

abbrev ppBinds (dim k ab pp : Nat) : List (String × Nat) :=
  [("dim", dim), ("k", k), ("addrBase", ab), ("ppBase", pp)]

structure PPGeom (dim k ab pp : Nat) : Prop where
  hk : 0 < k
  hsep : ab + k ≤ pp
  hdim : pp + 2 ^ k ≤ dim

end GEFullStatePilot
