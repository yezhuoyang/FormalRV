import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.Audit.CainXu2026.Semantic.ChainInPlace

/-!
# The parsed `qclaNotB` loop as a universal Hoare contract

After `k` iterations the band holds `v xor (2^k - 1)`. The step below proves this invariant
for arbitrary supported density matrices, using the existing X pair-channel semantics.
`Hoare.Triple.range` composes exactly the bounded loop returned by `qclaNotB_lower`.
The parsed writer decoders and the lowering theorem are reused from the existing backbone.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.HoareProof

open FormalRV.Audit.CainXu2026.SemanticProof
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo

/-- One executed X gate flips precisely the next invariant bit. -/
theorem notB_step (dim n qb st v k : Nat) (hst : 0 < st)
    (hbound : qb + st * n ≤ dim) (hk : k < n) :
    Triple (satCells dim (nbCells n qb st (Nat.xor v (2 ^ k - 1))))
      (gateCom dim (Gate.X (qb + st * k)))
      (satCells dim (nbCells n qb st (Nat.xor v (2 ^ (k + 1) - 1)))) := by
  refine CellStep.ofMeet _ (Gate.applyNat (Gate.X (qb + st * k)))
    (IsPairChannel.gateCom dim _ (stride_lt_dim qb st n k dim hst hk hbound))
    _ _ (nbCells_dim n qb st _ dim hst hbound)
    (nbCells_dim n qb st _ dim hst hbound) ?_
  intro f hf
  rw [cellsInd_eq_one_iff] at hf ⊢
  intro p hp
  rw [mem_nbCells] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hfi : f (qb + st * i) = Nat.testBit (Nat.xor v (2 ^ k - 1)) i :=
    hf _ ((mem_nbCells n qb st _ _).mpr ⟨i, hi, rfl⟩)
  change Gate.applyNat (Gate.X (qb + st * k)) f (qb + st * i) = _
  rw [Gate.applyNat_X]
  by_cases hik : i = k
  · subst i
    rw [update_eq, hfi]
    simp [nat_xor_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  · have hwire : qb + st * i ≠ qb + st * k := by
      intro he
      exact hik (Nat.eq_of_mul_eq_mul_left hst (by omega))
    rw [update_neq _ _ _ _ hwire, hfi]
    have hmask : Nat.testBit (2 ^ k - 1) i = Nat.testBit (2 ^ (k + 1) - 1) i := by
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_decide]
      omega
    rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hmask]

/-- The symbolic source loop follows from its per-trip invariant without unrolling `n`. -/
theorem notB_loop (dim n qb st v : Nat) (hst : 0 < st)
    (hbound : qb + st * n ≤ dim) :
    Triple (satCells dim (nbCells n qb st v))
      ((List.range n).foldl
        (fun acc k ↦ Com.useq acc (Com.embedU (BaseUCom.X (qb + st * k)))) Com.cskip)
      (satCells dim (nbCells n qb st (Nat.xor v (2 ^ n - 1)))) := by
  simpa only [pow_zero, Nat.sub_self, nat_xor_eq, Nat.xor_zero] using
    Triple.range (fun k ↦ gateCom dim (Gate.X (qb + st * k)))
      (fun k ↦ satCells dim (nbCells n qb st (Nat.xor v (2 ^ k - 1)))) n
      (fun k hk ↦ notB_step dim n qb st v k hst hbound hk)

/-- The source's bounded `xorN` and the invariant's `Nat.xor` agree on the named band. -/
theorem notB_final_cells (n qb st v : Nat) :
    nbCells n qb st (Nat.xor v (2 ^ n - 1)) =
      nbCells n qb st (xorNN n v (2 ^ n - 1)) := by
  unfold nbCells
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  congr 1
  rw [testBit_xorNN v (2 ^ n - 1) n i hi', nat_xor_eq, Nat.testBit_xor]

/-- The loop's arbitrary-state contract has the actual parsed assumes and ensures. -/
theorem notB_blockAt (F dim n qb st v : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hs : c.lookupVar "st" = (st : ℂ)) (hv : c.lookupVar "v" = (v : ℂ))
    (hst : 0 < st) (hbound : qb + st * n ≤ dim) :
    BlockAt cxNotBReq cxDefs (F + (n + 1)) c dim
      ((List.range n).foldl
        (fun acc k ↦ Com.useq acc (Com.embedU (BaseUCom.X (qb + st * k)))) Com.cskip) := by
  apply blockAt_of_cellStep nb_assumes nb_ensures rfl rfl rfl rfl
  rw [nbAssumes_cells (F + (n + 1)) c n qb st v hst hn hqb hs hv,
    nbEnsures_cells F c n qb st v hst hn hqb hs hv, ← notB_final_cells]
  exact notB_loop dim n qb st v hst hbound

/-- Decode the source precondition once; these are precisely the numeric loop obligations. -/
theorem notB_requires_iff (fuel dim n qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hs : c.lookupVar "st" = (st : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ)) :
    SProp'.holds cxDefs fuel c cxNotBReq.requires ↔
      0 < n ∧ 0 < st ∧ qb + st * n ≤ dim := by
  simp only [cxNotBReq, SProp'.holds, CmpOp.rel, SExpr.evalF, hn, hqb, hs, hd,
    ← Nat.cast_mul, ← Nat.cast_add, toI_natCast]
  norm_cast

/-- The source binder is symbolic, and its actual `requires` discharges the loop conditions. -/
theorem notB_block (F dim n qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hs : c.lookupVar "st" = (st : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ)) :
    Block cxNotBReq cxDefs (F + (n + 1)) c dim
      ((List.range n).foldl
        (fun acc k ↦ Com.useq acc (Com.embedU (BaseUCom.X (qb + st * k)))) Com.cskip) := by
  unfold Block
  rw [nb_binders]
  intro v _ hreq
  have hnv : (c.withVar "v" (v : ℂ)).lookupVar "n" = (n : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hqbv : (c.withVar "v" (v : ℂ)).lookupVar "qb" = (qb : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hsv : (c.withVar "v" (v : ℂ)).lookupVar "st" = (st : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hdv : (c.withVar "v" (v : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hd
  obtain ⟨_, hst, hbound⟩ :=
    (notB_requires_iff (F + (n + 1)) dim n qb st _ hnv hqbv hsv hdv).mp hreq
  exact notB_blockAt F dim n qb st v (c.withVar "v" (v : ℂ))
    hnv hqbv hsv (by rfl) hst hbound

/-- The actual lowered source call satisfies the universal parsed loop contract. -/
theorem notB_parsedCall (F G dim n qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hs : c.lookupVar "st" = (st : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ))
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (FormalRV.QParam.elabAt cxGadgets [] (G + 3) env
        (.call "qclaNotB" [.lit n, .lit qb, .lit st] MapExpr.idM)).toBaseCom
          [] dim venv 0 = some C ∧
      Block cxNotBReq cxDefs (F + (n + 1)) c dim C :=
  ⟨_, qclaNotB_lower dim n qb st G env venv,
    notB_block F dim n qb st c hn hqb hs hd⟩

#verify_clean FormalRV.Audit.CainXu2026.HoareProof.notB_loop
#verify_clean FormalRV.Audit.CainXu2026.HoareProof.notB_parsedCall

end FormalRV.Audit.CainXu2026.HoareProof
