import FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
import FormalRV.Audit.GidneyEkera2021.Semantic.SmallRows
import FormalRV.Audit.GidneyEkera2021.Semantic.CopyWindow
import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.QParamSpec.GateLocality

/-!
# Additional GE2021 gadget contracts through the shared Hoare interface

Every endpoint below binds the requested draft's own spec and its actual gadget call.
`holdCtrl` and `copyWindowTo` are local assertion contracts on arbitrary density matrices.
The Hadamard certificate keeps its prepared-input restriction explicit; its loop invariant
retains the whole vector, with the existing band-matrix theorem supplying the endpoint.
No resource or global Fourier-outcome conclusion is inferred from these quantum contracts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.HoareLeaves

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.Hoare
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open Matrix

qparmspec_def draftHold from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "holdCtrl"
qparmspec_def draftCopy from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "copyWindowTo"
qparmspec_def draftHad from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"
  for "hadamards"

theorem draft_leaf_specs :
    draftHold = geHoldCtrlReq ∧ draftCopy = geCopyWindowReq ∧ draftHad = geHadReq :=
  ⟨rfl, rfl, rfl⟩

/-- One X establishes the control bit while allowing arbitrary state on all other wires. -/
theorem holdCtrl_blockAt (F dim cw : Nat) (c : Ctx)
    (hc : c.lookupVar "ctrl" = (cw : ℂ)) (hfit : cw < dim) :
    BlockAt draftHold draftDefs F c dim (Com.embedU (BaseUCom.X cw)) := by
  have hw := wires_one_q draftDefs F c (SExpr.var "ctrl") cw
    (valN_var _ _ _ _ _ hc)
  apply blockAt_of_cellStep (pre := { ket := .w (.ketConst false (.one .q (.var "ctrl"))) })
    (post := { ket := .w (.ketConst true (.one .q (.var "ctrl"))) })
    rfl rfl rfl rfl rfl rfl
  rw [cellsEq_ketConst_one _ _ _ _ _ cw hw, cellsEq_ketConst_one _ _ _ _ _ cw hw]
  change CellStep dim (gateCom dim (Gate.X cw)) [(cw, false)] [(cw, true)]
  refine CellStep.ofMeet _ _ (IsPairChannel.gateCom dim (Gate.X cw) hfit)
    _ _ (by simpa) (by simpa) ?_
  intro f hf
  rw [cellsInd_eq_one_iff] at hf ⊢
  have hc0 := hf (cw, false) (by simp)
  intro p hp
  simp only [List.mem_singleton] at hp
  subst p
  simpa only [Gate.applyNat_X, update_eq, hc0] using Bool.not_false

/-- The exact requested draft call carries the universal parsed assumes/ensures contract. -/
theorem holdCtrl_call_contract (F dim cw gf : Nat) (c : Ctx) (env venv : VarEnv)
    (hc : c.lookupVar "ctrl" = (cw : ℂ)) (hfit : cw < dim) :
    ∃ C : BaseCom dim,
      (elabAt draftGadgets [] (gf + 2) env
        (Circ.call "holdCtrl" [.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0 = some C ∧
      Block draftHold draftDefs F c dim C := by
  refine ⟨_, ?_, fun _ ↦ holdCtrl_blockAt F dim cw c hc hfit⟩
  rw [draft_gadgets]
  exact holdCtrl_lower dim cw gf env venv

/-- Each H extends the full-vector invariant by the existing band matrix, via `Triple.range`. -/
theorem hadamards_vector_loop (dim base n : Nat)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    Triple (fun ρ ↦ ρ = density v) (FormalRV.QParam.Ex1.hBandCom dim base n)
      (fun ρ ↦ ρ = density (FormalRV.QParam.Ex1.bandMat dim base n * v)) := by
  have hloop := Triple.range (fun i ↦ Com.embedU (BaseUCom.H (base + i)))
    (fun i ρ ↦ ρ = density (FormalRV.QParam.Ex1.bandMat dim base i * v)) n (by
      intro i _
      apply Triple.exactState
      change _ * density _ * _ = _
      simp only [FormalRV.QParam.Ex1.bandMat_succ, FormalRV.QParam.Ex1.uc_eval_H_eq_pad,
        density, Matrix.conjTranspose_mul, Matrix.mul_assoc])
  simpa only [FormalRV.QParam.Ex1.hBandCom_eq_hBandComW, hBandComW_eq_foldl,
    FormalRV.QParam.Ex1.bandMat_zero, Matrix.one_mul] using hloop

/-- The full-band copying row is valid on arbitrary supported density matrices, not only its
prepared basis input. Pair action and locality discharge exactly the missing premises. -/
theorem copyWindowTo_block (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hwpos : 0 < w)
    (hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j*w + i ≠ addrBase + i2)
    (hsrc : yBase + j*w + w ≤ dim) (htgt : addrBase + w ≤ dim) :
    Block draftCopy draftDefs (F + 2*w + 2) c dim
      ((List.range w).foldl (fun acc i ↦ Com.useq acc
        (Com.embedU (BaseUCom.CNOT (yBase + j*w + i) (addrBase + i)))) Com.cskip) := by
  let g := cxLevel (yBase + j*w) 1 addrBase 1 w
  have hgate : gateCom dim g =
      (List.range w).foldl (fun acc i ↦ Com.useq acc
        (Com.embedU (BaseUCom.CNOT (yBase + j*w + i) (addrBase + i)))) Com.cskip := by
    simpa only [g, Nat.one_mul] using
      gateCom_cxLevel_eq_foldl dim (yBase + j*w) 1 addrBase 1 w
  rw [← hgate]
  have hwt : Gate.WellTyped dim g := by
    apply cxLevel_wellTyped dim (yBase + j*w) 1 addrBase 1 (by omega) w
    intro i hi
    simpa only [Nat.one_mul] using
      And.intro (show yBase + j*w + i < dim by omega)
        ⟨show addrBase + i < dim by omega, hdisj i hi i hi⟩
  have hrow : specTriple draftCopy draftDefs (F + 2*w + 2) c dim (gateCom dim g) := by
    rw [hgate]
    exact copyWindowTo_correct F dim w yBase j addrBase c hw hy hj ha hd hdisj hsrc htgt
  apply block_of_basis_specTriple
    (pre := { ket := .w (.ketE (.var "f") (.range .q (.lit 0) (.var "dim"))) })
    (post := { ket := .w (.ketE
      (.app "copyWindow" [.var "w", .var "f", .var "w", .var "yBase", .var "j", .var "addrBase"])
      (.range .q (.lit 0) (.var "dim"))) })
    rfl rfl rfl rfl rfl rfl (IsPairChannel.gateCom dim g hwt) hrow
  intro jf _ _
  let cc := c.withVar "f" (jf : ℂ)
  have hdim : cc.lookupVar "dim" = (dim : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using hd
  have hb : Band.wires draftDefs (F + 2*w + 2) cc (.range .q (.lit 0) (.var "dim")) =
      strideWires 0 1 dim := by
    simpa only [Nat.sub_zero] using wires_range_q draftDefs (F + 2*w + 2) cc
      (.lit 0) (.var "dim") 0 dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hdim)
  let pv := toN (SExpr.evalF draftDefs (F + 2*w + 2) cc (.var "f"))
  let qv := toN (SExpr.evalF draftDefs (F + 2*w + 2) cc
    (.app "copyWindow" [.var "w", .var "f", .var "w", .var "yBase", .var "j", .var "addrBase"]))
  have hp := cellsEq_ketE_stride draftDefs (F + 2*w + 2) cc (.var "f")
    (.range .q (.lit 0) (.var "dim")) 0 1 dim pv hb rfl
  have hq := cellsEq_ketE_stride draftDefs (F + 2*w + 2) cc
    (.app "copyWindow" [.var "w", .var "f", .var "w", .var "yBase", .var "j", .var "addrBase"])
    (.range .q (.lit 0) (.var "dim")) 0 1 dim qv hb rfl
  simp only [Nat.one_mul, Nat.zero_add] at hp hq
  change (∀ p ∈ writerCells draftDefs (F + 2*w + 2) cc _, p.1 < dim) ∧ _
  rw [hp, hq]
  have hbound : ∀ v : Nat, ∀ p ∈ (List.range dim).map (fun i ↦ (i, Nat.testBit v i)),
      p.1 < dim := by
    intro v p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mp hi
  have hcovered : ∀ q, q < dim →
      ∃ p ∈ (List.range dim).map (fun i ↦ (i, Nat.testBit pv i)), p.1 = q := by
    intro q hq
    exact ⟨(q, Nat.testBit pv q), List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩, rfl⟩
  refine ⟨hbound pv, hbound qv, ?_, ?_, fun p hp ↦ hcovered p.1 (hbound qv p hp)⟩
  · intro p hp q hq heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    simp only [show i = j from heq]
  · apply WindowLocal.ofGIn
    apply gIn_cxLevel
    intro i hi
    exact ⟨hcovered _ (by simpa only [Nat.one_mul] using show yBase + j*w + i < dim by omega),
      hcovered _ (by simpa only [Nat.one_mul] using show addrBase + i < dim by omega)⟩

/-- The checked draft call and its universal, binder-aware parsed contract share one circuit. -/
theorem copyWindowTo_call_contract (F dim w yBase j addrBase gf : Nat) (c : Ctx)
    (env venv : VarEnv)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hwpos : 0 < w)
    (hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j*w + i ≠ addrBase + i2)
    (hsrc : yBase + j*w + w ≤ dim) (htgt : addrBase + w ≤ dim) :
    ∃ C : BaseCom dim,
      (elabAt draftGadgets [] (gf + 3) env
        (Circ.call "copyWindowTo" [.lit w, .lit yBase, .lit j, .lit addrBase]
          MapExpr.idM)).toBaseCom
        [] dim venv 0 = some C ∧ Block draftCopy draftDefs (F + 2*w + 2) c dim C := by
  refine ⟨_, ?_, copyWindowTo_block F dim w yBase j addrBase c hw hy hj ha hd hwpos
    hdisj hsrc htgt⟩
  rw [draft_gadgets]
  exact copyWindowTo_lower dim w yBase j addrBase gf env venv

private theorem hadamards_prepared_vector (F dim : Nat) (c : Ctx) :
    Ket.toVec draftDefs F c dim
      (.w (.ketConst false (.range .q (.var "base") ((SExpr.var "base").add (.var "n"))))) =
      FormalRV.QParam.Ex1.zeroKet dim := by
  rw [toVec_of_isBasis _ _ _ _ _ rfl]
  congr 1
  simp only [basisOf]
  exact foldl_setAt_false_eq _ _ (fun _ ↦ rfl)

/-- The source's normalized sum is the existing uniform-band vector. -/
theorem hadamards_post_vector (F dim base n : Nat) (c : Ctx)
    (hbase : c.lookupVar "base" = (base : ℂ)) (hn : c.lookupVar "n" = (n : ℂ)) :
    Ket.toVec draftDefs F c dim
      (.sum "e" ((SExpr.lit 2).pow (.var "n"))
        (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "n")).sqrt)
          (.w (.ketE (.var "e")
            (.range .q (.var "base") ((SExpr.var "base").add (.var "n"))))))) =
      FormalRV.QParam.Ex1.uniformBand dim base n := by
  have hb : ∀ z : ℂ, (c.withVar "e" z).lookupVar "base" = (base : ℂ) :=
    fun _ ↦ by simpa [Ctx.withVar, Ctx.lookupVar] using hbase
  have hn' : ∀ z : ℂ, (c.withVar "e" z).lookupVar "n" = (n : ℂ) :=
    fun _ ↦ by simpa [Ctx.withVar, Ctx.lookupVar] using hn
  apply toVec_uniform_band draftDefs F c dim "e" _ _ _ _ base n
  · exact valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · intro z; exact valN_var _ _ _ _ _ (hb z)
  · intro z
    exact valN_add _ _ _ _ _ base n (valN_var _ _ _ _ _ (hb z))
      (valN_var _ _ _ _ _ (hn' z))
  · intro i
    apply valN_toN
    exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  · intro z
    simp only [SExpr.evalF, hn', toI_natCast, zpow_natCast]
    norm_cast

/-- The actual H loop transforms the parsed prepared input into the parsed normalized sum. -/
theorem hadamards_prepared_contract (F dim base n : Nat) (c : Ctx)
    (hbase : c.lookupVar "base" = (base : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hfit : base + n ≤ dim) :
    PreparedAt draftHad draftDefs F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) := by
  rintro ρ ⟨pre, hpre, rfl⟩
  have hpre' : pre = { ket := .w (.ketConst false
      (.range .q (.var "base") ((SExpr.var "base").add (.var "n")))) } :=
    Option.some.inj hpre.symm
  subst pre
  have hrun := hadamards_vector_loop dim base n (FormalRV.QParam.Ex1.zeroKet dim)
    (density (FormalRV.QParam.Ex1.zeroKet dim)) rfl
  rw [FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim base n hfit] at hrun
  change satisfiesKetStab draftDefs F c dim _ _
  apply satisfiesKetStab_of_eq
  simpa only [PreparedState, Assertion.toVec, hadamards_prepared_vector F dim c,
    hadamards_post_vector F dim base n c hbase hn, density] using hrun

/-- This endpoint lowers the gadget call itself, including its parameters and unfolding fuel. -/
theorem hadamards_call_contract (F dim base n gf : Nat) (c : Ctx) (env venv : VarEnv)
    (hbase : c.lookupVar "base" = (base : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hfit : base + n ≤ dim) :
    ∃ C : BaseCom dim,
      (elabAt draftGadgets [] (gf + 3) env
        (Circ.call "hadamards" [.lit base, .lit n] MapExpr.idM)).toBaseCom [] dim venv 0 = some C ∧
      PreparedAt draftHad draftDefs F c dim C := by
  refine ⟨_, ?_, hadamards_prepared_contract F dim base n c hbase hn hfit⟩
  rw [draft_gadgets]
  exact hadamards_lower dim base n gf env venv

#verify_clean FormalRV.Audit.GidneyEkera2021.HoareLeaves.holdCtrl_call_contract
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareLeaves.copyWindowTo_call_contract
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareLeaves.hadamards_call_contract

end FormalRV.Audit.GidneyEkera2021.HoareLeaves
