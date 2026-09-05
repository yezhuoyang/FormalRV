/-
  FormalRV.Audit.CainXu2026.Semantic.ChainPiece —
  ★★★★★★★ **CX-3: `qclaPieceAddC` FROM THE `qclaInPlace` ROW.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  `qclaPieceAddC_correct` (`QclaPiece` §…) proves the block by `specTriple_of_basis_relabel` over
  the whole `inPlaceGate` — it re-derives what Draper's adder does to one encoded state.  It cites
  NOTHING about `qclaInPlace`'s spec: rewrite that block's `ensures` in the artifact and the
  theorem still goes through.

  This file proves the SAME `(block, circuit)` obligation from the `qclaInPlace` ROW.  The body is
  one statement —

      qclaPieceAddC(n, lg, accBase, addBase, qanc):
        qclaInPlace(n, lg, addBase, accBase, 1, qanc, qanc + n + 1) @ id()

  — so the link is a single `CellStep.ofRow`, and it is the SIMPLEST possible instance of the rule:
  the callee's four bands EXACTLY cover the caller's three, so nothing rides and `hpostF` is
  discharged by a contradiction rather than by a frame.

  ── THE THREE THINGS THAT ARE NOT TRIVIAL ────────────────────────────────────
  1. ⚠ **THE ROLE SWAP.**  `accBase` is the adder's `qb` (it RECEIVES the sum) and `addBase` is its
     `qa`.  So the caller's binders map to the callee's as `u := y`, `v := x`, and the callee's
     `ensures` says `(u + v) % 2^n = (y + x) % 2^n` where the caller's says `(x + y) % 2^n`.
     `Nat.add_comm` is load-bearing.
  2. ⚠ **THE ANCILLA BAND SPLITS.**  The caller names ONE zero band `q[qanc, qanc + 2n + 1)`; the
     callee names TWO, `q[qz, qz+n+1)` and `q[qx, qx+n)` at `qz = qanc`, `qx = qanc+n+1`.  They
     cover the same wires and `CellStep.ofRow` only ever asks about MEMBERSHIP, so no list is ever
     equated with another — but the index bookkeeping (`j ≤ n` versus `n+1 ≤ j < 2n+1`) is real.
  3. `hloc` is `inPlaceGate_local` (`QclaLocality` §3c).  Even with no frame the rule needs it.

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainPiece`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.ChainQcla
-- CX-2: `qclaInPlace` PROVED FROM its six callees' parsed rows.  CX-3 takes its callee row
-- from HERE, not from the legacy `qclaInPlace_correct` — that one swap is what makes the
-- CainXu ladder chained four levels deep instead of two.
import FormalRV.Audit.CainXu2026.Semantic.ChainInPlace
import FormalRV.Audit.CainXu2026.Semantic.QclaPiece

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame
open FormalRV.Framework.BaseCom

/-! ## §1  THE CALLER'S CELLS — three contiguous bands -/

/-- `qclaPieceAddC`'s layout: accumulator, addend, and ONE `2n+1`-wide ancilla band. -/
def pcCells (n accBase addBase qanc : Nat) (av yv : Nat) : List (Nat × Bool) :=
  ((List.range n).map (fun i => (accBase + 1 * i, Nat.testBit av i))
      ++ (List.range n).map (fun i => (addBase + 1 * i, Nat.testBit yv i)))
      ++ (List.range (2 * n + 1)).map (fun j => (qanc + 1 * j, false))

theorem mem_pcCells (n accBase addBase qanc av yv : Nat) (p : Nat × Bool) :
    p ∈ pcCells n accBase addBase qanc av yv ↔
      (∃ i, i < n ∧ (accBase + 1 * i, Nat.testBit av i) = p)
      ∨ (∃ i, i < n ∧ (addBase + 1 * i, Nat.testBit yv i) = p)
      ∨ (∃ j, j < 2 * n + 1 ∧ (qanc + 1 * j, false) = p) := by
  simp only [pcCells, List.mem_append, List.mem_map, List.mem_range, or_assoc]

theorem pcCells_dim (n accBase addBase qanc av yv dim : Nat)
    (h1 : accBase + n ≤ addBase) (h2 : addBase + n + 1 ≤ qanc) (h3 : qanc + 2 * n + 1 ≤ dim) :
    ∀ p ∈ pcCells n accBase addBase qanc av yv, p.1 < dim := by
  intro p hp
  rw [mem_pcCells] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · change accBase + 1 * i < dim; omega
  · change addBase + 1 * i < dim; omega
  · change qanc + 1 * j < dim; omega

theorem pcCells_consistent (n accBase addBase qanc av yv : Nat)
    (h1 : accBase + n ≤ addBase) (h2 : addBase + n + 1 ≤ qanc) :
    Consistent (pcCells n accBase addBase qanc av yv) := by
  intro p hp q hq hpq
  rw [mem_pcCells] at hp hq
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;>
  rcases hq with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ <;>
    change _ = _ at hpq <;> change _ = _
  · exact congrArg (Nat.testBit av) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact congrArg (Nat.testBit yv) (by omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rfl

/-! ## §2  THE DECODERS — `pcCPre` / `pcCPost`, as `pcCells` -/

theorem pc_wires_acc (Fc : Nat) (cc : Ctx) (accBase n : Nat)
    (hacc : cc.lookupVar "accBase" = ((accBase : ℕ) : ℂ))
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc pcCAccBand = strideWires accBase 1 n := by
  show Band.wires cxDefs Fc cc
    (.range .q (.var "accBase") ((SExpr.var "accBase").add (.var "n"))) = _
  rw [wires_range_q cxDefs Fc cc _ _ accBase (accBase + n) (valN_var _ _ _ _ _ hacc)
        (valN_add _ _ _ _ _ accBase n (valN_var _ _ _ _ _ hacc) (valN_var _ _ _ _ _ hn)),
    show accBase + n - accBase = n from by omega]

theorem pc_wires_add (Fc : Nat) (cc : Ctx) (addBase n : Nat)
    (hadd : cc.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc pcCAddBand = strideWires addBase 1 n := by
  show Band.wires cxDefs Fc cc
    (.range .q (.var "addBase") ((SExpr.var "addBase").add (.var "n"))) = _
  rw [wires_range_q cxDefs Fc cc _ _ addBase (addBase + n) (valN_var _ _ _ _ _ hadd)
        (valN_add _ _ _ _ _ addBase n (valN_var _ _ _ _ _ hadd) (valN_var _ _ _ _ _ hn)),
    show addBase + n - addBase = n from by omega]

theorem pc_wires_anc (Fc : Nat) (cc : Ctx) (qanc n : Nat)
    (hq : cc.lookupVar "qanc" = ((qanc : ℕ) : ℂ))
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc pcCAncBand = strideWires qanc 1 (2 * n + 1) := by
  show Band.wires cxDefs Fc cc
    (.range .q (.var "qanc")
      (((SExpr.var "qanc").add ((SExpr.lit 2).mul (.var "n"))).add (.lit 1))) = _
  rw [wires_range_q cxDefs Fc cc _ _ qanc (qanc + 2 * n + 1) (valN_var _ _ _ _ _ hq)
        (valN_add _ _ _ _ _ (qanc + 2 * n) 1
          (valN_add _ _ _ _ _ qanc (2 * n) (valN_var _ _ _ _ _ hq)
            (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn)))
          (valN_lit _ _ _ _)),
    show qanc + 2 * n + 1 - qanc = 2 * n + 1 from by omega]

theorem pcCPre_cells (Fc : Nat) (cc : Ctx) (n accBase addBase qanc jx jy : Nat)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ))
    (hacc : cc.lookupVar "accBase" = ((accBase : ℕ) : ℂ))
    (hadd : cc.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hq : cc.lookupVar "qanc" = ((qanc : ℕ) : ℂ))
    (hx : cc.lookupVar "x" = ((jx : ℕ) : ℂ)) (hy : cc.lookupVar "y" = ((jy : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc pcCPre = pcCells n accBase addBase qanc jx jy := by
  show writerCells cxDefs Fc cc
    (.tensor (.tensor (.ketE (.var "x") pcCAccBand) (.ketE (.var "y") pcCAddBand))
      (.ketConst false pcCAncBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ accBase 1 n jx (pc_wires_acc _ cc accBase n hacc hn)
        (valN_toN (valN_var _ _ _ _ _ hx)),
    cellsEq_ketE_stride cxDefs _ cc _ _ addBase 1 n jy (pc_wires_add _ cc addBase n hadd hn)
        (valN_toN (valN_var _ _ _ _ _ hy)),
    cellsEq_ketConst_stride cxDefs _ cc false _ qanc 1 (2 * n + 1)
        (pc_wires_anc _ cc qanc n hq hn)]
  rfl

theorem pcCPost_cells (Fc : Nat) (cc : Ctx) (n accBase addBase qanc jx jy : Nat)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ))
    (hacc : cc.lookupVar "accBase" = ((accBase : ℕ) : ℂ))
    (hadd : cc.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hq : cc.lookupVar "qanc" = ((qanc : ℕ) : ℂ))
    (hx : cc.lookupVar "x" = ((jx : ℕ) : ℂ)) (hy : cc.lookupVar "y" = ((jy : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc pcCPost
      = pcCells n accBase addBase qanc ((jx + jy) % 2 ^ n) jy := by
  have hsum : toN (SExpr.evalF cxDefs Fc cc
      (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "n"))))
      = (jx + jy) % 2 ^ n :=
    valN_toN (valN_mod _ _ _ _ _ (jx + jy) (2 ^ n)
      (valN_add _ _ _ _ _ jx jy (valN_var _ _ _ _ _ hx) (valN_var _ _ _ _ _ hy))
      (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
      (Nat.two_pow_pos n))
  show writerCells cxDefs Fc cc
    (.tensor (.tensor
        (.ketE (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "n")))
          pcCAccBand)
        (.ketE (.var "y") pcCAddBand))
      (.ketConst false pcCAncBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ accBase 1 n _ (pc_wires_acc _ cc accBase n hacc hn)
        hsum,
    cellsEq_ketE_stride cxDefs _ cc _ _ addBase 1 n jy (pc_wires_add _ cc addBase n hadd hn)
        (valN_toN (valN_var _ _ _ _ _ hy)),
    cellsEq_ketConst_stride cxDefs _ cc false _ qanc 1 (2 * n + 1)
        (pc_wires_anc _ cc qanc n hq hn)]
  rfl

/-! ## §3  THE CALLEE'S CELLS ARE THE CALLER'S, RE-SPLIT

`ciCells n addBase accBase 1 qanc (qanc+n+1) u pv zb` at `zb = fun _ => false` names exactly the
same wires as `pcCells n accBase addBase qanc pv u` — the `qz`/`qx` split of the ancilla band is
the only difference, and it is invisible to membership. -/

theorem pc_wire (n accBase addBase qanc av yv : Nat) (q : Nat) :
    (∃ p ∈ pcCells n accBase addBase qanc av yv, p.1 = q) ↔
      cmpWin n addBase accBase 1 qanc (qanc + n + 1) q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_pcCells] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact cmpWin_qb n addBase accBase 1 qanc (qanc + n + 1) i hi
    · exact cmpWin_qa n addBase accBase 1 qanc (qanc + n + 1) i hi
    · rcases Nat.lt_or_ge j (n + 1) with hlt | hge
      · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, by show qanc + 1 * j = qanc + j; omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j - (n + 1), by omega, by
          show qanc + 1 * j = qanc + n + 1 + (j - (n + 1)); omega⟩))
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨_, (mem_pcCells n accBase addBase qanc av yv _).2
        (Or.inr (Or.inl ⟨i, hi, rfl⟩)), rfl⟩
    · exact ⟨_, (mem_pcCells n accBase addBase qanc av yv _).2 (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨_, (mem_pcCells n accBase addBase qanc av yv _).2
        (Or.inr (Or.inr ⟨j, by omega, rfl⟩)), by change qanc + 1 * j = qanc + j; omega⟩
    · exact ⟨_, (mem_pcCells n accBase addBase qanc av yv _).2
        (Or.inr (Or.inr ⟨n + 1 + w, by omega, rfl⟩)), by
          change qanc + 1 * (n + 1 + w) = qanc + n + 1 + w; omega⟩

/-- the callee's cells sit inside the caller's, and conversely. -/
theorem pc_ci_sub (n accBase addBase qanc av yv : Nat)
    (h1 : accBase + n ≤ addBase) (h2 : addBase + n + 1 ≤ qanc) :
    (∀ p ∈ ciCells n addBase accBase 1 qanc (qanc + n + 1) yv av (fun _ => false),
      p ∈ pcCells n accBase addBase qanc av yv)
    ∧ (∀ p ∈ pcCells n accBase addBase qanc av yv,
      p ∈ ciCells n addBase accBase 1 qanc (qanc + n + 1) yv av (fun _ => false)) := by
  constructor
  · intro p hp
    rw [mem_ciCells] at hp
    rw [mem_pcCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inr ⟨j, by omega, by
        change (qanc + 1 * j, false) = (qanc + 1 * j, false); rfl⟩)
    · exact Or.inr (Or.inr ⟨n + 1 + w, by omega, by
        show (qanc + 1 * (n + 1 + w), false) = (qanc + n + 1 + 1 * w, false)
        congr 1; omega⟩)
  · intro p hp
    rw [mem_pcCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · rcases Nat.lt_or_ge j (n + 1) with hlt | hge
      · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j - (n + 1), by omega, by
          show (qanc + n + 1 + 1 * (j - (n + 1)), false) = (qanc + 1 * j, false)
          congr 1; omega⟩))

/-! ## §4  ★★★★★★★ THE ROW — `qclaPieceAddC` FROM THE `qclaInPlace` ROW -/

theorem qclaPieceAddC_from_chain (F : Nat) (c : Ctx) (dim n lg accBase addBase qanc : Nat)
    (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (h1 : accBase + n ≤ addBase) (h2 : addBase + n + 1 ≤ qanc) (h3 : qanc + 2 * n + 1 ≤ dim)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hacc : c.lookupVar "accBase" = ((accBase : Nat) : ℂ))
    (hadd : c.lookupVar "addBase" = ((addBase : Nat) : ℂ))
    (hqanc : c.lookupVar "qanc" = ((qanc : Nat) : ℂ)) :
    specTriple cxPieceAddCReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))) := by
  -- the separations, as the callee states them
  have hab : ∀ i, i < n → ∀ j, j < n → addBase + 1 * i ≠ accBase + 1 * j := by
    intro i _ j _; omega
  have haz : ∀ i, i < n → ∀ j, j ≤ n → addBase + 1 * i ≠ qanc + j := by intro i _ j _; omega
  have hbz : ∀ i, i < n → ∀ j, j ≤ n → accBase + 1 * i ≠ qanc + j := by intro i _ j _; omega
  have hax : ∀ i, i < n → ∀ w, w < n → addBase + 1 * i ≠ qanc + n + 1 + w := by
    intro i _ w _; omega
  have hbx : ∀ i, i < n → ∀ w, w < n → accBase + 1 * i ≠ qanc + n + 1 + w := by
    intro i _ w _; omega
  have hzx : ∀ w, w < n → ∀ j, j ≤ n → qanc + n + 1 + w ≠ qanc + j := by intro w _ j _; omega
  have hpair : IsPairChannel dim (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc+n+1)))
      (Gate.applyNat (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))) :=
    IsPairChannel.gateCom dim _
      (inPlaceGate_wellTyped dim n lg addBase accBase 1 qanc (qanc + n + 1) (by omega) h2n hlo hhi
        (by omega) (by omega) (by omega) (by omega) hab haz hbz hbx hzx)
  refine specTriple_of_cellStep (wpre := pcCPre) (wpost := pcCPost)
    pcC_assumes rfl rfl pcC_ensures rfl rfl ?_
  rw [pcC_binders, pc_binders]
  intro jx hjx jy hjy
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))] at hjx
  have hnX : (c.withVar "x" ((jx : Nat) : ℂ)).lookupVar "n" = ((n : Nat) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnX))] at hjy
  set cc : Ctx := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hcc
  have hnc : cc.lookupVar "n" = ((n : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have haccc : cc.lookupVar "accBase" = ((accBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hacc
  have haddc : cc.lookupVar "addBase" = ((addBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hadd
  have hqc : cc.lookupVar "qanc" = ((qanc : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hqanc
  have hxc : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hyc : cc.lookupVar "y" = ((jy : Nat) : ℂ) := by rw [hcc]; rfl
  show (∀ p ∈ writerCells cxDefs (F + 2) cc pcCPre, p.1 < dim) ∧
    Consistent (writerCells cxDefs (F + 2) cc pcCPre) ∧
    CellStep dim (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1)))
      (writerCells cxDefs (F + 2) cc pcCPre) (writerCells cxDefs (F + 2) cc pcCPost)
  rw [pcCPre_cells (F + 2) cc n accBase addBase qanc jx jy hnc haccc haddc hqc hxc hyc,
    pcCPost_cells (F + 2) cc n accBase addBase qanc jx jy hnc haccc haddc hqc hxc hyc]
  refine ⟨pcCells_dim n accBase addBase qanc jx jy dim h1 h2 h3,
    pcCells_consistent n accBase addBase qanc jx jy h1 h2, ?_⟩
  -- ── the callee's row, at `u := jy` (the ADDEND band) and `v := jx` (the ACCUMULATOR) ──
  set cd : Ctx := (((((cc.withVar "qa" ((addBase : Nat) : ℂ)).withVar "qb"
    ((accBase : Nat) : ℂ)).withVar "st" ((1 : Nat) : ℂ)).withVar "qz"
    ((qanc : Nat) : ℂ)).withVar "qx" (((qanc + n + 1 : Nat)) : ℂ)) with hcd
  have hnd : cd.lookupVar "n" = ((n : Nat) : ℂ) := by
    rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hqad : cd.lookupVar "qa" = ((addBase : Nat) : ℂ) := by
    rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqbd : cd.lookupVar "qb" = ((accBase : Nat) : ℂ) := by
    rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar]
  have hstd : cd.lookupVar "st" = ((1 : Nat) : ℂ) := by
    rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqzd : cd.lookupVar "qz" = ((qanc : Nat) : ℂ) := by
    rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqxd : cd.lookupVar "qx" = (((qanc + n + 1 : Nat)) : ℂ) := by rw [hcd]; rfl
  have hrow := qclaInPlace_correct_via_chain F cd dim n lg addBase accBase 1 qanc (qanc + n + 1)
    (by omega) h2n hlo hhi (by omega) (by omega) (by omega) (by omega)
    hab haz hbz hax hbx hzx hnd hqad hqbd hstd hqzd hqxd
  have hm := specTriple_meets (wpre := cmpPre) (wpost := ipPost)
    ip_assumes rfl rfl ip_ensures rfl rfl hpair hrow
  rw [ip_binders, cmp_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = ((n : Nat) : ℂ) → ∀ z : Nat, z < 2 ^ n →
      z < toN (SExpr.evalF cxDefs (F + 2) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' z hz
    rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hz
  have hnU : (cd.withVar "u" ((jy : Nat) : ℂ)).lookupVar "n" = ((n : Nat) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hnd
  have hm2 := hm jy (hbnd cd hnd jy hjy) jx (hbnd _ hnU jx hjx)
  set ce : Ctx := (cd.withVar "u" ((jy : Nat) : ℂ)).withVar "v" ((jx : Nat) : ℂ) with hce
  have hne : ce.lookupVar "n" = ((n : Nat) : ℂ) := by
    rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hnd
  have hqae : ce.lookupVar "qa" = ((addBase : Nat) : ℂ) := by
    rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hqad
  have hqbe : ce.lookupVar "qb" = ((accBase : Nat) : ℂ) := by
    rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hqbd
  have hste : ce.lookupVar "st" = ((1 : Nat) : ℂ) := by
    rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hstd
  have hqze : ce.lookupVar "qz" = ((qanc : Nat) : ℂ) := by
    rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hqzd
  have hqxe : ce.lookupVar "qx" = (((qanc + n + 1 : Nat)) : ℂ) := by
    rw [hce]; simpa [Ctx.withVar, Ctx.lookupVar] using hqxd
  have hue : ce.lookupVar "u" = ((jy : Nat) : ℂ) := by
    rw [hce]; simp [Ctx.withVar, Ctx.lookupVar]
  have hve : ce.lookupVar "v" = ((jx : Nat) : ℂ) := by rw [hce]; rfl
  have hA := cmpPre_cells (F + 2) ce n addBase accBase 1 qanc (qanc + n + 1) jy jx
    (by omega) hne hqae hqbe hste hqze hqxe hue hve
  have hE : writerCells cxDefs (F + 2) ce ipPost
      = ciCells n addBase accBase 1 qanc (qanc + n + 1) jy ((jx + jy) % 2 ^ n)
          (fun _ => false) := by
    have hsum : toN (SExpr.evalF cxDefs (F + 2) ce
        (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n"))))
        = (jx + jy) % 2 ^ n := by
      rw [valN_toN (valN_mod _ _ _ _ _ (jy + jx) (2 ^ n)
        (valN_add _ _ _ _ _ jy jx (valN_var _ _ _ _ _ hue) (valN_var _ _ _ _ _ hve))
        (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hne))
        (Nat.two_pow_pos n))]
      rw [Nat.add_comm jy jx]
    show writerCells cxDefs (F + 2) ce
      (.tensor (.tensor (.tensor (.ketE (.var "u") qcABand)
          (.ketE (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n")))
            qcPBand))
        (.ketConst false qcZBand)) (.ketConst false qcXBand)) = _
    simp only [writerCells_tensor]
    rw [cellsEq_ketE_stride cxDefs _ ce _ _ addBase 1 n jy
          (ci_wires_A _ ce addBase 1 n (by omega) hqae hste hne)
          (valN_toN (valN_var _ _ _ _ _ hue)),
      cellsEq_ketE_stride cxDefs _ ce _ _ accBase 1 n _
          (ci_wires_P _ ce accBase 1 n (by omega) hqbe hste hne) hsum,
      cellsEq_ketConst_stride cxDefs _ ce false _ qanc 1 (n + 1)
          (ci_wires_Z _ ce qanc n hqze hne),
      cellsEq_ketConst_stride cxDefs _ ce false _ (qanc + n + 1) 1 n
          (ci_wires_X _ ce (qanc + n + 1) n hqxe hne)]
    rfl
  have hm3 : (∀ p ∈ writerCells cxDefs (F + 2) ce ipPost, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + 2) ce ipPost,
        Gate.applyNat (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))
          (basisOf cxDefs (F + 2) ce cmpPre (fun _ => false)) p.1 = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (ciCells_dim n addBase accBase 1 qanc (qanc + n + 1) jy _ _ dim (by omega)
    (by omega) (by omega) (by omega) (by omega))
  have hg0 : ∀ p ∈ ciCells n addBase accBase 1 qanc (qanc + n + 1) jy jx (fun _ => false),
      basisOf cxDefs (F + 2) ce cmpPre (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + 2) ce cmpPre rfl
      (by rw [hA]
          exact ciCells_consistent n addBase accBase 1 qanc (qanc + n + 1) jy jx _ (by omega)
            hab haz hbz hax hbx hzx) _
  obtain ⟨hsub1, hsub2⟩ := pc_ci_sub n accBase addBase qanc jx jy h1 h2
  obtain ⟨hsub1', hsub2'⟩ := pc_ci_sub n accBase addBase qanc ((jx + jy) % 2 ^ n) jy h1 h2
  refine CellStep.ofRow (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))) _
    hpair _ _
    (ciCells n addBase accBase 1 qanc (qanc + n + 1) jy jx (fun _ => false))
    (ciCells n addBase accBase 1 qanc (qanc + n + 1) jy ((jx + jy) % 2 ^ n) (fun _ => false))
    (basisOf cxDefs (F + 2) ce cmpPre (fun _ => false))
    (WindowLocal.mono (inPlaceGate_local n lg addBase accBase 1 qanc (qanc + n + 1))
      (fun q hq => by
        obtain ⟨p, hp, hpq⟩ := (pc_wire n accBase addBase qanc jx jy q).mpr hq
        exact ⟨p, hsub2 p hp, hpq⟩))
    (pcCells_dim n accBase addBase qanc jx jy dim h1 h2 h3)
    (pcCells_dim n accBase addBase qanc ((jx + jy) % 2 ^ n) jy dim h1 h2 h3)
    hsub1 hg0 hMc ?_ ?_
  · intro p hp _
    exact hsub2' p hp
  · intro p hp hnw
    -- every wire the caller's POST names is a wire the callee's PRE names: the four callee bands
    -- cover the caller's three exactly, so this branch is unreachable.
    have hw : cmpWin n addBase accBase 1 qanc (qanc + n + 1) p.1 :=
      (pc_wire n accBase addBase qanc ((jx + jy) % 2 ^ n) jy p.1).mp ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := (pc_wire n accBase addBase qanc jx jy p.1).mpr hw
    exact absurd ⟨q, hsub2 q hq, hqp⟩ hnw

/-- ★★★★★★ **THE TWIN.**  Statement-identical to `qclaPieceAddC_correct`, proved from the
`qclaInPlace` row. -/
theorem qclaPieceAddC_correct_via_chain (F : Nat) (c : Ctx)
    (dim n lg accBase addBase qanc : Nat)
    (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (h1 : accBase + n ≤ addBase) (h2 : addBase + n + 1 ≤ qanc) (h3 : qanc + 2 * n + 1 ≤ dim)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hacc : c.lookupVar "accBase" = ((accBase : Nat) : ℂ))
    (hadd : c.lookupVar "addBase" = ((addBase : Nat) : ℂ))
    (hqanc : c.lookupVar "qanc" = ((qanc : Nat) : ℂ)) :
    specTriple cxPieceAddCReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))) :=
  qclaPieceAddC_from_chain F c dim n lg accBase addBase qanc h2n hlo hhi h1 h2 h3
    hn hacc hadd hqanc

#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.pcCPre_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.pcCPost_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.pc_wire
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.pc_ci_sub
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_from_chain
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct_via_chain

end FormalRV.Audit.CainXu2026.SemanticProof
