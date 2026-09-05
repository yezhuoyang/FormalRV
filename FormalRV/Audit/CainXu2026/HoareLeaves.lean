import FormalRV.Audit.CainXu2026.HoareQcla

/-!
# Universal contracts for existing Cain–Xu leaf proofs

These contracts retain the parsed source assertions and discharge the safe lifting conditions
from the existing pair-channel, locality, and writer-cell proofs. Numeric layout facts come
from each source row's `requires`; they are not additional semantic assumptions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.HoareProof

open FormalRV.Audit.CainXu2026.SemanticProof
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo

private theorem initP_requires (fuel dim n qa qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (ha : c.lookupVar "qa" = (qa : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hreq : SProp'.holds cxDefs fuel c cxInitPReq.requires) :
    0 < n ∧ 0 < st ∧ (∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j) ∧
      qa + st * n ≤ dim ∧ qb + st * n ≤ dim := by
  simp only [Ctx.lookupVar] at hn ha hb hs hd
  simp only [cxInitPReq, SProp'.holds, CmpOp.rel, SExpr.evalF] at hreq
  simp [Ctx.withVar, Ctx.lookupVar, hn, ha, hb, hs, hd] at hreq
  simp only [← Nat.cast_mul, ← Nat.cast_add, toI_natCast, toN_natCast] at hreq
  norm_num [toI, toN] at hreq
  norm_cast at hreq

/-- The source `qclaInitP` contract holds for every matrix satisfying its two operand bands. -/
theorem initP_block (F dim n qa qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (ha : c.lookupVar "qa" = (qa : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    Block cxInitPReq cxDefs (F + (n + 1)) c dim
      (gateCom dim (cxLevel qa st qb st n)) := by
  unfold Block
  rw [initP_binders]
  intro u hu v hv hreq
  let cc := (c.withVar "u" (u : ℂ)).withVar "v" (v : ℂ)
  have hn' : cc.lookupVar "n" = (n : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hn
  have ha' : cc.lookupVar "qa" = (qa : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using ha
  have hb' : cc.lookupVar "qb" = (qb : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hb
  have hs' : cc.lookupVar "st" = (st : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hs
  have hd' : cc.lookupVar "dim" = (dim : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hd
  have hu' : cc.lookupVar "u" = (u : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hv' : cc.lookupVar "v" = (v : ℂ) := rfl
  obtain ⟨hn0, hst, hab, had, hbd⟩ := initP_requires _ dim n qa qb st cc hn' ha' hb' hs' hd' hreq
  have h0d : 0 < dim := by
    have : 0 < st * n := Nat.mul_pos hst hn0
    omega
  have hwt : Gate.WellTyped dim (cxLevel qa st qb st n) := by
    apply cxLevel_wellTyped dim qa st qb st h0d n
    intro k hk
    exact ⟨stride_lt_dim qa st n k dim hst hk had,
      stride_lt_dim qb st n k dim hst hk hbd, hab k hk k hk⟩
  have hpair := IsPairChannel.gateCom dim _ hwt
  have hrow := qclaInitP_correct F dim n qa qb st c hn ha hb hs hst hab had hbd
  rw [← gateCom_cxLevel_eq_foldl dim qa st qb st n] at hrow
  have hm := specTriple_meets initP_assumes rfl rfl initP_ensures rfl rfl hpair hrow
  rw [initP_binders] at hm
  have hA := initPAssumes_cells (F + (n + 1)) cc n qa qb st u v hst hn' ha' hb' hs' hu' hv'
  have hE := initPEnsures_cells F cc n qa qb st u v hst hn' ha' hb' hs' hu' hv'
  have hLdim : ∀ p ∈ writerCells cxDefs (F + (n + 1)) cc initPAssumesW, p.1 < dim := by
    rw [hA]
    exact initPCells_dim n qa qb st u v dim hst had hbd
  have hMdim : ∀ p ∈ writerCells cxDefs (F + (n + 1)) cc initPEnsuresW, p.1 < dim := by
    rw [hE]
    exact initPCells_dim n qa qb st u _ dim hst had hbd
  have hcons : Consistent (writerCells cxDefs (F + (n + 1)) cc initPAssumesW) := by
    rw [hA]
    exact initPCells_consistent n qa qb st u v hst hab
  have hlocal : WindowLocal
      (fun q ↦ ∃ p ∈ writerCells cxDefs (F + (n + 1)) cc initPAssumesW, p.1 = q)
      (Gate.applyNat (cxLevel qa st qb st n)) := by
    simp only [hA, initPCells_wire]
    exact WindowLocal.ofGIn _ _ (gIn_cxLevel _ qa st qb st n
      (fun k hk ↦ ⟨Or.inl ⟨k, hk, rfl⟩, Or.inr ⟨k, hk, rfl⟩⟩))
  have hpost : ∀ p ∈ writerCells cxDefs (F + (n + 1)) cc initPEnsuresW,
      ∃ q ∈ writerCells cxDefs (F + (n + 1)) cc initPAssumesW, q.1 = p.1 := by
    simp only [hA, hE, initPCells_wire]
    intro p hp
    exact (initPCells_wire n qa qb st u _ p.1).mp ⟨p, hp, rfl⟩
  exact blockAt_of_basis_meets initP_assumes initP_ensures rfl rfl rfl rfl hpair
    hLdim hMdim hcons hlocal hpost (hm u hu v hv hMdim)

/-- The universal contract is attached to the actual parsed `qclaInitP` command. -/
theorem initP_parsedCall (F G dim n qa qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (ha : c.lookupVar "qa" = (qa : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (FormalRV.QParam.elabAt cxGadgets [] (G + 3) env
        (.call "qclaInitP" [.lit n, .lit qa, .lit qb, .lit st] MapExpr.idM)).toBaseCom []
          dim venv 0 = some C ∧ Block cxInitPReq cxDefs (F + (n + 1)) c dim C := by
  refine ⟨gateCom dim (cxLevel qa st qb st n), ?_, initP_block F dim n qa qb st c hn ha hb hs hd⟩
  rw [gateCom_cxLevel_eq_foldl]
  exact qclaInitP_lower dim n qa qb st G env venv

/-- The carry row's numerical layout; the parsed bit side condition is retained by `Block`. -/
private structure CarryLayout (dim n lg qb st qz qx : Nat) : Prop where
  positive : 0 < n
  stride : 0 < st
  logLower : 2 ^ lg ≤ n
  logUpper : n < 2 * 2 ^ lg
  bz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j
  bx : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j
  xz : ∀ i, i < n → ∀ j, j ≤ n → qx + i ≠ qz + j
  bBound : qb + st * n ≤ dim
  zBound : qz + n + 1 ≤ dim
  xBound : qx + n ≤ dim

private theorem carry_requires (fuel dim n lg qb st qz qx : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hl : c.lookupVar "lg" = (lg : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hz : c.lookupVar "qz" = (qz : ℂ)) (hx : c.lookupVar "qx" = (qx : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hreq : SProp'.holds cxDefs fuel c cxCarryReq.requires) :
    CarryLayout dim n lg qb st qz qx := by
  simp only [cxCarryReq, SProp'.holds, CmpOp.rel] at hreq
  have hgeom := And.intro hreq.1 (And.intro hreq.2.1
    (And.intro hreq.2.2.1 (And.intro hreq.2.2.2.1 hreq.2.2.2.2.2)))
  clear hreq
  simp only [Ctx.lookupVar] at hn hl hb hs hz hx hd
  simp only [SExpr.evalF] at hgeom
  simp [Ctx.withVar, Ctx.lookupVar, hn, hl, hb, hs, hz, hx, hd] at hgeom
  have hp : (2 : ℂ) ^ lg = ((2 ^ lg : Nat) : ℂ) := by norm_cast
  have hp2 : (2 : ℂ) * 2 ^ lg = ((2 * 2 ^ lg : Nat) : ℂ) := by norm_cast
  rw [hp2] at hgeom
  simp only [hp, ← Nat.cast_mul, ← Nat.cast_add, toI_natCast, toN_natCast] at hgeom
  norm_num [toI, toN] at hgeom
  norm_cast at hgeom
  obtain ⟨hn0, hst, hlo, hhi, hbz, hbx, hzx, hbd, hzd, hxd⟩ := hgeom
  exact ⟨hn0, hst, hlo, hhi, (fun i hi j hj ↦ hbz i hi j (by omega)), hbx,
    (fun i hi j hj ↦ Ne.symm (hzx j (by omega) i hi)), hbd, hzd, hxd⟩

/-- One safe lifting argument covers the source carry contract and its source inverse. -/
private theorem carry_block_direction (inverse : Bool) (F dim n lg qb st qz qx : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hl : c.lookupVar "lg" = (lg : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hz : c.lookupVar "qz" = (qz : ℂ)) (hx : c.lookupVar "qx" = (qx : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    Block (if inverse then cxCarryInvReq else cxCarryReq) cxDefs (F + (n + 2)) c dim
      (gateCom dim (if inverse then carryInvGate n lg qb st qz qx
        else carryGate n lg qb st qz qx)) := by
  let b := if inverse then cxCarryInvReq else cxCarryReq
  let gate := if inverse then carryInvGate n lg qb st qz qx else carryGate n lg qb st qz qx
  let pre := if inverse then qcPost else qcPre
  let post := if inverse then qcPre else qcPost
  have hA : b.assumes = some { ket := .w pre } := by cases inverse <;> rfl
  have hE : b.ensures = some { ket := .w post } := by cases inverse <;> rfl
  have hpre : isBasisWriter pre = true := by cases inverse <;> rfl
  have hpost : isBasisWriter post = true := by cases inverse <;> rfl
  have hbind : b.binders = cxCarryReq.binders := by cases inverse <;> rfl
  have hrequires : b.requires = cxCarryReq.requires := by cases inverse <;> rfl
  change Block b cxDefs (F + (n + 2)) c dim (gateCom dim gate)
  unfold Block
  rw [hbind, qc_binders]
  intro p hp g hg hreq
  rw [hrequires] at hreq
  let cc := (c.withVar "p" (p : ℂ)).withVar "g" (g : ℂ)
  have hn' : cc.lookupVar "n" = (n : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hn
  have hl' : cc.lookupVar "lg" = (lg : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hl
  have hb' : cc.lookupVar "qb" = (qb : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hb
  have hs' : cc.lookupVar "st" = (st : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hs
  have hz' : cc.lookupVar "qz" = (qz : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hz
  have hx' : cc.lookupVar "qx" = (qx : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hx
  have hd' : cc.lookupVar "dim" = (dim : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hd
  have hp' : cc.lookupVar "p" = (p : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hg' : cc.lookupVar "g" = (g : ℂ) := rfl
  have layout := carry_requires _ dim n lg qb st qz qx cc hn' hl' hb' hs' hz' hx' hd' hreq
  have hwt : Gate.WellTyped dim gate := by
    cases inverse
    · exact carryGate_wellTyped dim n lg qb st qz qx layout.stride layout.positive
        layout.bBound layout.zBound layout.xBound layout.bz layout.bx layout.xz
    · exact carryInvGate_wellTyped dim n lg qb st qz qx layout.stride layout.positive
        layout.bBound layout.zBound layout.xBound layout.bz layout.bx layout.xz
  have hpair := IsPairChannel.gateCom dim gate hwt
  have hrow : specTriple b cxDefs (F + (n + 2)) c dim (gateCom dim gate) := by
    cases inverse
    · exact qclaCarry_correct F c dim n lg qb st qz qx layout.stride layout.positive
        layout.logLower layout.logUpper layout.bBound layout.zBound layout.xBound
        layout.bz layout.bx layout.xz hn hb hs hz hx
    · exact qclaCarryInv_correct F c dim n lg qb st qz qx layout.stride layout.positive
        layout.logLower layout.logUpper layout.bBound layout.zBound layout.xBound
        layout.bz layout.bx layout.xz hn hb hs hz hx
  have hm := specTriple_meets hA rfl hpre hE rfl hpost hpair hrow
  rw [hbind, qc_binders] at hm
  let before : Nat → Bool := if inverse then
    (fun j ↦ Nat.testBit (bitWord (cPG p g) (n + 1)) j) else (fun j ↦ Nat.testBit (2 * g) j)
  let after : Nat → Bool := if inverse then (fun j ↦ Nat.testBit (2 * g) j) else
    (fun j ↦ Nat.testBit (bitWord (cPG p g) (n + 1)) j)
  have hbefore : writerCells cxDefs (F + (n + 2)) cc pre =
      qcCells n qb st qz qx p before := by
    cases inverse
    · exact qcPre_cells _ cc n qb st qz qx p g layout.stride hn' hb' hs' hz' hx' hp' hg'
    · exact qcPost_cells F cc n qb st qz qx p g layout.stride hn' hb' hs' hz' hx' hp' hg'
  have hafter : writerCells cxDefs (F + (n + 2)) cc post =
      qcCells n qb st qz qx p after := by
    cases inverse
    · exact qcPost_cells F cc n qb st qz qx p g layout.stride hn' hb' hs' hz' hx' hp' hg'
    · exact qcPre_cells _ cc n qb st qz qx p g layout.stride hn' hb' hs' hz' hx' hp' hg'
  have hLdim : ∀ q ∈ writerCells cxDefs (F + (n + 2)) cc pre, q.1 < dim := by
    rw [hbefore]
    exact qcCells_dim n qb st qz qx p before dim layout.stride
      layout.bBound layout.zBound layout.xBound
  have hMdim : ∀ q ∈ writerCells cxDefs (F + (n + 2)) cc post, q.1 < dim := by
    rw [hafter]
    exact qcCells_dim n qb st qz qx p after dim layout.stride
      layout.bBound layout.zBound layout.xBound
  have hcons : Consistent (writerCells cxDefs (F + (n + 2)) cc pre) := by
    rw [hbefore]
    exact qcCells_consistent n qb st qz qx p before layout.stride layout.bz layout.bx layout.xz
  have hlocal : WindowLocal
      (fun q ↦ ∃ r ∈ writerCells cxDefs (F + (n + 2)) cc pre, r.1 = q)
      (Gate.applyNat gate) := by
    simp only [hbefore, qcCells_wire]
    cases inverse
    · exact carryGate_local n lg qb st qz qx
    · exact carryInvGate_local n lg qb st qz qx
  have hcovered : ∀ q ∈ writerCells cxDefs (F + (n + 2)) cc post,
      ∃ r ∈ writerCells cxDefs (F + (n + 2)) cc pre, r.1 = q.1 := by
    simp only [hbefore, hafter, qcCells_wire]
    intro q hq
    exact (qcCells_wire n qb st qz qx p after q.1).mp ⟨q, hq, rfl⟩
  exact blockAt_of_basis_meets hA hE rfl rfl hpre hpost hpair hLdim hMdim hcons
    hlocal hcovered (hm p hp g hg hMdim)

/-- The actual forward carry call satisfies its universally quantified parsed state contract. -/
theorem carry_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hl : c.lookupVar "lg" = (lg : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hz : c.lookupVar "qz" = (qz : ℂ)) (hx : c.lookupVar "qx" = (qx : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (FormalRV.QParam.elabAt cxGadgets [] (G + 11) env
        (.call "qclaCarry" [.lit n, .lit lg, .lit qb, .lit st, .lit qz, .lit qx]
          (MapExpr.gen (.var "#i")))).toBaseCom [] dim venv 0 = some C ∧
      Block cxCarryReq cxDefs (F + (n + 2)) c dim C :=
  ⟨_, qclaCarry_lower dim n lg qb st qz qx G env venv,
    carry_block_direction false F dim n lg qb st qz qx c hn hl hb hs hz hx hd⟩

/-- The actual inverse carry call satisfies its universally quantified parsed state contract. -/
theorem carryInv_parsedCall (F G dim n lg qb st qz qx : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hl : c.lookupVar "lg" = (lg : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hz : c.lookupVar "qz" = (qz : ℂ)) (hx : c.lookupVar "qx" = (qx : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (FormalRV.QParam.elabAt cxGadgets [] (G + 11) env
        (.call "qclaCarryInv" [.lit n, .lit lg, .lit qb, .lit st, .lit qz, .lit qx]
          (MapExpr.gen (.var "#i")))).toBaseCom [] dim venv 0 = some C ∧
      Block cxCarryInvReq cxDefs (F + (n + 2)) c dim C :=
  ⟨_, qclaCarryInv_lower dim n lg qb st qz qx G env venv,
    carry_block_direction true F dim n lg qb st qz qx c hn hl hb hs hz hx hd⟩

private theorem initG_requires (fuel dim n qa qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (ha : c.lookupVar "qa" = (qa : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hz : c.lookupVar "qz" = (qz : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hreq : SProp'.holds cxDefs fuel c cxInitGReq.requires) :
    0 < n ∧ 0 < st ∧ (∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j) ∧
      (∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1) ∧
      (∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1) ∧
      qa + st * n ≤ dim ∧ qb + st * n ≤ dim ∧ qz + n + 1 ≤ dim := by
  simp only [Ctx.lookupVar] at hn ha hb hs hz hd
  simp only [cxInitGReq, SProp'.holds, CmpOp.rel, SExpr.evalF] at hreq
  simp [Ctx.withVar, Ctx.lookupVar, hn, ha, hb, hs, hz, hd] at hreq
  simp only [← Nat.cast_mul, ← Nat.cast_add, toI_natCast, toN_natCast] at hreq
  norm_num [toI, toN] at hreq
  norm_cast at hreq

/-- The generate loop meets its parsed contract on arbitrary matrices, including exterior
correlations. Separation covers precisely its written band `q[qz+1, qz+n+1)`. -/
theorem initG_block (F dim n qa qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (ha : c.lookupVar "qa" = (qa : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hz : c.lookupVar "qz" = (qz : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ)) :
    Block cxInitGReq cxDefs ((F + 1) + (n + 1)) c dim
      (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n)) := by
  unfold Block
  rw [ig_binders]
  intro u hu v hv z hzval hreq
  let cc := ((c.withVar "u" (u : ℂ)).withVar "v" (v : ℂ)).withVar "z" (z : ℂ)
  have hn' : cc.lookupVar "n" = (n : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hn
  have ha' : cc.lookupVar "qa" = (qa : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using ha
  have hb' : cc.lookupVar "qb" = (qb : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hb
  have hs' : cc.lookupVar "st" = (st : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hs
  have hz' : cc.lookupVar "qz" = (qz : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hz
  have hd' : cc.lookupVar "dim" = (dim : ℂ) := by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hd
  have hu' : cc.lookupVar "u" = (u : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hv' : cc.lookupVar "v" = (v : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hzval' : cc.lookupVar "z" = (z : ℂ) := rfl
  obtain ⟨hn0, hst, hab, haz, hbz, had, hbd, hzd⟩ :=
    initG_requires _ dim n qa qb st qz cc hn' ha' hb' hs' hz' hd' hreq
  have hwt : Gate.WellTyped dim (ccxLevel qa st qb st (qz + 1) 1 n) := by
    apply ccxLevel_wellTyped dim qa st qb st (qz + 1) 1 (by omega) n
    intro k hk
    have haDim := stride_lt_dim qa st n k dim hst hk had
    have hbDim := stride_lt_dim qb st n k dim hst hk hbd
    exact ⟨haDim, hbDim, by omega, hab k hk k hk,
      by have := haz k hk k hk; omega, by have := hbz k hk k hk; omega⟩
  have hpair := IsPairChannel.gateCom dim _ hwt
  have hrow := qclaInitG_correct F dim n qa qb st qz c hn ha hb hs hz hst hab haz hbz had hbd hzd
  have hfold : (List.range n).foldl (fun acc k ↦ Com.useq acc
      (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1)))) Com.cskip =
      gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n) := by
    rw [gateCom_ccxLevel_eq_foldl]
    simp only [show ∀ k : Nat, qz + 1 + 1 * k = qz + k + 1 from fun k ↦ by omega]
  rw [hfold] at hrow
  have hm := specTriple_meets ig_assumes rfl rfl ig_ensures rfl rfl hpair hrow
  rw [ig_binders] at hm
  have hA := igAssumes_cells ((F + 1) + (n + 1)) cc n qa qb st qz u v z hst
    hn' ha' hb' hs' hz' hu' hv' hzval'
  have hE := igEnsures_cells F cc n qa qb st qz u v z hst hn' ha' hb' hs' hz' hu' hv' hzval'
  have hLdim : ∀ p ∈ writerCells cxDefs ((F + 1) + (n + 1)) cc igAssumesW, p.1 < dim := by
    rw [hA]
    exact igCells_dim n qa qb st qz u v z dim hst had hbd hzd
  have hMdim : ∀ p ∈ writerCells cxDefs ((F + 1) + (n + 1)) cc igEnsuresW, p.1 < dim := by
    rw [hE]
    exact igCells_dim n qa qb st qz u v _ dim hst had hbd hzd
  have hcons : Consistent (writerCells cxDefs ((F + 1) + (n + 1)) cc igAssumesW) := by
    rw [hA]
    exact igCells_consistent n qa qb st qz u v z hst hab haz hbz
  have hlocal : WindowLocal
      (fun q ↦ ∃ p ∈ writerCells cxDefs ((F + 1) + (n + 1)) cc igAssumesW, p.1 = q)
      (Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 n)) := by
    simp only [hA, igCells_wire]
    exact WindowLocal.ofGIn _ _ (gIn_ccxLevel _ qa st qb st (qz + 1) 1 n
      (fun k hk ↦ ⟨Or.inl ⟨k, hk, rfl⟩, Or.inr (Or.inl ⟨k, hk, rfl⟩),
        Or.inr (Or.inr ⟨k, hk, by omega⟩)⟩))
  have hcovered : ∀ p ∈ writerCells cxDefs ((F + 1) + (n + 1)) cc igEnsuresW,
      ∃ q ∈ writerCells cxDefs ((F + 1) + (n + 1)) cc igAssumesW, q.1 = p.1 := by
    simp only [hA, hE, igCells_wire]
    intro p hp
    exact (igCells_wire n qa qb st qz u v _ p.1).mp ⟨p, hp, rfl⟩
  exact blockAt_of_basis_meets ig_assumes ig_ensures rfl rfl rfl rfl hpair hLdim hMdim
    hcons hlocal hcovered (hm u hu v hv z hzval hMdim)

/-- The universal generate contract uses the command lowered from the actual source call. -/
theorem initG_parsedCall (F G dim n qa qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (ha : c.lookupVar "qa" = (qa : ℂ))
    (hb : c.lookupVar "qb" = (qb : ℂ)) (hs : c.lookupVar "st" = (st : ℂ))
    (hz : c.lookupVar "qz" = (qz : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ))
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (FormalRV.QParam.elabAt cxGadgets [] (G + 3) env
        (.call "qclaInitG" [.lit n, .lit qa, .lit qb, .lit st, .lit qz]
          (MapExpr.gen (.var "#i")))).toBaseCom [] dim venv 0 = some C ∧
      Block cxInitGReq cxDefs ((F + 1) + (n + 1)) c dim C :=
  ⟨_, qclaInitG_lower_gate dim n qa qb st qz G env venv,
    initG_block F dim n qa qb st qz c hn ha hb hs hz hd⟩

#verify_clean FormalRV.Audit.CainXu2026.HoareProof.initP_parsedCall
#verify_clean FormalRV.Audit.CainXu2026.HoareProof.carry_parsedCall
#verify_clean FormalRV.Audit.CainXu2026.HoareProof.carryInv_parsedCall
#verify_clean FormalRV.Audit.CainXu2026.HoareProof.initG_parsedCall

end FormalRV.Audit.CainXu2026.HoareProof
