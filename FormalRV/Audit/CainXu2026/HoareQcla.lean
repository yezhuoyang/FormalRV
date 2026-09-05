import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.Audit.CainXu2026.Semantic.ChainQcla

/-!
# Universal contracts for the parsed Cain–Xu QCLA inverse

The three existing row/locality proofs supply the individual steps. The only composition
rule used here is the common `Hoare.Triple.seq`. These contracts hold for every input matrix
supported on the stated cells, including states correlated with wires outside those cells.

`QclaLayout` contains numeric layout conditions only. `QclaParameters` pins the scalar
context used to interpret the parsed assertions. Neither record contains a semantic claim.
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

/-- Arithmetic and separation conditions stated by the source `qclaComputeInv` row. -/
structure QclaLayout (dim n lg qa qb st qz qx : Nat) : Prop where
  stride_pos : 0 < st
  width_gt_one : 1 < n
  log_lower : 2 ^ lg ≤ n
  log_upper : n < 2 * 2 ^ lg
  a_bound : qa + st * n ≤ dim
  b_bound : qb + st * n ≤ dim
  z_bound : qz + n + 1 ≤ dim
  x_bound : qx + n ≤ dim
  ab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j
  az : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j
  bz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j
  ax : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qx + j
  bx : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j
  xz : ∀ i, i < n → ∀ j, j ≤ n → qx + i ≠ qz + j

/-- The parsed row's parameter names denote the gate's numeric parameters. -/
structure QclaParameters (c : Ctx) (n qa qb st qz qx : Nat) : Prop where
  width : c.lookupVar "n" = (n : ℂ)
  a : c.lookupVar "qa" = (qa : ℂ)
  b : c.lookupVar "qb" = (qb : ℂ)
  stride : c.lookupVar "st" = (st : ℂ)
  z : c.lookupVar "qz" = (qz : ℂ)
  x : c.lookupVar "qx" = (qx : ℂ)

theorem QclaParameters.bindUV {c : Ctx} {n qa qb st qz qx : Nat}
    (h : QclaParameters c n qa qb st qz qx) (u v : Nat) :
    QclaParameters ((c.withVar "u" (u : ℂ)).withVar "v" (v : ℂ)) n qa qb st qz qx := by
  rcases h with ⟨hn, ha, hb, hs, hz, hx⟩
  constructor
  · simpa [Ctx.withVar, Ctx.lookupVar] using hn
  · simpa [Ctx.withVar, Ctx.lookupVar] using ha
  · simpa [Ctx.withVar, Ctx.lookupVar] using hb
  · simpa [Ctx.withVar, Ctx.lookupVar] using hs
  · simpa [Ctx.withVar, Ctx.lookupVar] using hz
  · simpa [Ctx.withVar, Ctx.lookupVar] using hx

/-- The actual three source calls compose on arbitrary supported input matrices. -/
theorem computeInv_cells (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx u v : Nat)
    (layout : QclaLayout dim n lg qa qb st qz qx)
    (params : QclaParameters c n qa qb st qz qx) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    Triple
      (satCells dim (ciCells n qa qb st qz qx u (cmpP n u v)
        (fun j ↦ Nat.testBit (bitWord (carryAtB u v) (n + 1)) j)))
      (gateCom dim (computeInvGate n lg qa qb st qz qx))
      (satCells dim (ciCells n qa qb st qz qx u v (fun _ ↦ false))) := by
  have hn : 0 < n := by have := layout.width_gt_one; omega
  have carry := carryInv_link F c dim n lg qa qb st qz qx u v
    layout.stride_pos hn layout.log_lower layout.log_upper
    layout.a_bound layout.b_bound layout.z_bound layout.x_bound
    layout.ab layout.az layout.bz layout.ax layout.bx layout.xz hu hv
    params.width params.b params.stride params.z params.x
  have parity := initP_link F c dim n qa qb st qz qx u v
    (fun j ↦ Nat.testBit (2 * cmpG u v) j) layout.stride_pos layout.width_gt_one
    layout.a_bound layout.b_bound layout.z_bound layout.x_bound
    layout.ab layout.az layout.bz layout.ax layout.bx hu hv params.stride
  have generate := initG_link F c dim n qa qb st qz qx u v layout.stride_pos hn
    layout.a_bound layout.b_bound layout.z_bound layout.x_bound
    layout.ab layout.az layout.bz layout.ax layout.bx layout.xz hu hv
    params.width params.a params.b params.stride params.z
  exact Triple.seq carry (Triple.seq parity generate)

/-- The universal contract uses the actual parsed `assumes` and `ensures` at this context. -/
theorem computeInv_blockAt (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx u v : Nat)
    (layout : QclaLayout dim n lg qa qb st qz qx)
    (params : QclaParameters c n qa qb st qz qx) (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (huc : c.lookupVar "u" = (u : ℂ)) (hvc : c.lookupVar "v" = (v : ℂ)) :
    BlockAt cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim
      (gateCom dim (computeInvGate n lg qa qb st qz qx)) := by
  apply blockAt_of_cellStep cmpInv_assumes cmpInv_ensures rfl rfl rfl rfl
  rw [cmpPost_cells F c n qa qb st qz qx u v layout.stride_pos
    params.width params.a params.b params.stride params.z params.x huc hvc,
    cmpPre_cells (F + (2 * n + 2)) c n qa qb st qz qx u v
      layout.stride_pos params.width params.a params.b params.stride params.z params.x huc hvc]
  exact computeInv_cells F c dim n lg qa qb st qz qx u v layout params hu hv

/-- Decode the source layout conditions through the existing expression semantics. -/
theorem computeInv_requires_layout (fuel : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (params : QclaParameters c n qa qb st qz qx)
    (hlg : c.lookupVar "lg" = (lg : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ))
    (hreq : SProp'.holds cxDefs fuel c cxComputeInvReq.requires) :
    QclaLayout dim n lg qa qb st qz qx := by
  rcases params with ⟨hn, ha, hb, hs, hz, hx⟩
  simp only [Ctx.lookupVar] at hn ha hb hs hz hx hlg hdim
  simp only [cxComputeInvReq, SProp'.holds, CmpOp.rel, SExpr.evalF] at hreq
  simp [Ctx.withVar, Ctx.lookupVar, hn, ha, hb, hs, hz, hx, hlg, hdim] at hreq
  have hp : (2 : ℂ) ^ lg = ((2 ^ lg : Nat) : ℂ) := by norm_cast
  have hp2 : (2 : ℂ) * 2 ^ lg = ((2 * 2 ^ lg : Nat) : ℂ) := by norm_cast
  rw [hp2] at hreq
  simp only [hp, ← Nat.cast_mul, ← Nat.cast_add,
    toI_natCast, toN_natCast] at hreq
  norm_num [toI, toN] at hreq
  norm_cast at hreq
  rcases hreq with ⟨h1n, hst, hlo, hhi, hab, haz, hbz, hax, hbx, hzx, had, hbd, hzd, hxd⟩
  exact ⟨hst, h1n, hlo, hhi, had, hbd, hzd, hxd, hab,
    (fun i hi j hj ↦ haz i hi j (by omega)),
    (fun i hi j hj ↦ hbz i hi j (by omega)), hax, hbx,
    (fun i hi j hj ↦ Ne.symm (hzx j (by omega) i hi))⟩

/-- Both source binders are instantiated, and the actual source `requires` supplies the layout. -/
theorem computeInv_block (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (params : QclaParameters c n qa qb st qz qx)
    (hlg : c.lookupVar "lg" = (lg : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ)) :
    Block cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim
      (gateCom dim (computeInvGate n lg qa qb st qz qx)) := by
  unfold Block
  rw [cmpInv_binders, cmp_binders]
  intro u hu v hv
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ params.width))] at hu
  have hnu : (c.withVar "u" (u : ℂ)).lookupVar "n" = (n : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using params.width
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ hnu))] at hv
  intro hreq
  have hlgc : ((c.withVar "u" (u : ℂ)).withVar "v" (v : ℂ)).lookupVar "lg" = (lg : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hlg
  have hdimc : ((c.withVar "u" (u : ℂ)).withVar "v" (v : ℂ)).lookupVar "dim" =
      (dim : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hdim
  have layout := computeInv_requires_layout (F + (2 * n + 2)) _ dim n lg qa qb st qz qx
    (params.bindUV u v) hlgc hdimc hreq
  exact computeInv_blockAt F _ dim n lg qa qb st qz qx u v layout
    (params.bindUV u v) hu hv (by simp [Ctx.withVar, Ctx.lookupVar]) (by rfl)

/-- The source call lowers to the command covered by the universal parsed contract. -/
theorem computeInv_parsedCall (F G : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (params : QclaParameters c n qa qb st qz qx)
    (hlg : c.lookupVar "lg" = (lg : ℂ)) (hdim : c.lookupVar "dim" = (dim : ℂ))
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (FormalRV.QParam.elabAt cxGadgets [] (G + 14) env
        (.call "qclaComputeInv" [.lit n, .lit lg, .lit qa, .lit qb, .lit st, .lit qz, .lit qx]
          (MapExpr.gen (.var "#i")))).toBaseCom [] dim venv 0 = some C ∧
      Block cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim C :=
  ⟨_, qclaComputeInv_lower dim n lg qa qb st qz qx G env venv,
    computeInv_block F c dim n lg qa qb st qz qx params hlg hdim⟩

/-- A nonempty admissible layout; the universal theorem is not restricted to disjointness
conditions that no register allocation can satisfy. -/
theorem qclaLayout_example : QclaLayout 110 4 2 0 1 2 100 20 := by
  constructor <;> norm_num <;> omega

#verify_clean FormalRV.Audit.CainXu2026.HoareProof.computeInv_cells
#verify_clean FormalRV.Audit.CainXu2026.HoareProof.computeInv_parsedCall

end FormalRV.Audit.CainXu2026.HoareProof
