import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.CopyWindow

/-!
# Full-state row of `gRunwayAdd` from its `relocAdder` rows: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.RunwayAdd` that
read no program: `rwClearN`, `rwClear_lt`, `RwLk`, `bind`, `RwaGeom`. GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.RunwayAdd` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `gRunwayAdd` from its `relocAdder` rows only

Piece `k` adds the addend slot `[outBase + k*(pieceLen+1), +pieceLen)` of the shared lookup-output
area into its accumulator band through one `relocAdder` call. The row clears every slot's carry
(`setRegS` at stride `pieceLen + 1`) and ends with the whole runway prefix holding every piece's
sum. The size defines are the canonical table's text. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.SharedGadgets.SemanticProof (geSlotWidthBody gePieceCountBody geCeilDivBody)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

/-! ### Runway words -/

/-- every addend slot's carry cleared -/
def rwClearN (P L ob z : Nat) : Nat := setRegSN z (ob + L) (L + 1) P 0

theorem rwClear_lt {dim P L ob z : Nat} (hz : z < 2 ^ dim) (hfit : ob + P * (L + 1) ≤ dim) :
    rwClearN P L ob z < 2 ^ dim :=
  xorRegSN_lt (Nat.succ_pos L) hz (fun i hi ↦ by
    have e1 : (L + 1) * i + (L + 1) ≤ (L + 1) * P := by
      have := Nat.mul_le_mul_left (L + 1) (show i + 1 ≤ P by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have e2 : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
    omega)

/-! ### The row -/

structure RwLk (c : Ctx) (bits gSep L rb ob : Nat) : Prop where
  bits : c.lookupVar "bits" = (bits : ℂ)
  gSep : c.lookupVar "gSep" = (gSep : ℂ)
  len : c.lookupVar "pieceLen" = (L : ℂ)
  run : c.lookupVar "runBase" = (rb : ℂ)
  out : c.lookupVar "outBase" = (ob : ℂ)

theorem RwLk.bind {c : Ctx} {bits gSep L rb ob : Nat} (h : RwLk c bits gSep L rb ob)
    (v : String) (hv : v ∉ ["bits", "gSep", "pieceLen", "runBase", "outBase"]) (x : ℂ) :
    RwLk (c.withVar v x) bits gSep L rb ob := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact ⟨lk_ne _ hv.1 h.bits, lk_ne _ hv.2.1 h.gSep, lk_ne _ hv.2.2.1 h.len,
    lk_ne _ hv.2.2.2.1 h.run, lk_ne _ hv.2.2.2.2 h.out⟩

structure RwaGeom (dim bits gSep L rb ob : Nat) : Prop where
  hg : 0 < gSep
  hb : 0 < bits
  hL : 0 < L
  hob : rb + (bits + gSep - 1) / gSep * L ≤ ob
  hfit : ob + (bits + gSep - 1) / gSep * (L + 1) ≤ dim

end FormalRV.Audit.SharedGadgets.FullState
