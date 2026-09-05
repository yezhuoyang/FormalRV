/-
  FormalRV.Examples.Grover.Diffusion — **`grover_S` L1: `hDmid` INHABITED AT ∀ `n`… ON A CORRECTED SPEC.**
  ══════════════════════════════════════════════════════════════════════════════════════════
  ★ LANDED 2026-08-15.  `lake build FormalRV.Examples.Grover.Diffusion`, EXIT=0.

  ## ⚠⚠⚠ THE HEADLINE IS A SPEC DEFECT, NOT A PROOF

  `GroverIterate.lean`'s `diffusion_half_of_bandSpan` and `grover_iterate_on_superOf` take

      hDmid : ∀ g, Dmid * f_to_vec dim g
                = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g

  and L1 could only inhabit it at band width ≤ 2.  Trying to inhabit it at ∀ `n` found out why:

  ★★★ **`hDmid` AS STATED IS UNSATISFIABLE BY ANY ANCILLA-USING GADGET, AND THAT IS NOW PROVED.**
  `mcz_masked_body_is_not_a_MidSpec` exhibits a DIRTY-ancilla label (`gDirty`) at `n = 3` on which
  the masked `mcz` body carries the wrong sign.  `MidSpec`'s `∀ g` ranges over labels whose ancilla
  wires are dirty, and a gadget that borrows ancillas cannot control what it does there.  The
  width ≤ 2 inhabitants existed precisely because at `n ≤ 2` `mcz` uses NO ancillas
  (`control_n2_recovers_full_midSpec`).

  ⇒ the `n ≤ 2` cap was not a proof gap.  It was the spec being false above it.

  ## THE REPAIR — `MidSpecOffBandZero`, AND WHY IT IS NOT A WEAKENING-TO-GET-GREEN

  Restrict the `∀ g` to labels that VANISH OFF THE BAND — which `bandAssign_off_band_zero` proves is
  EXACTLY the set `diffusion_half_of_bandSpan` ever feeds `Dmid`.  Nothing is lost at the point of
  use.  Three controls keep that honest:
  * `midSpecOffBandZero_of_midSpec` — the restricted form is genuinely WEAKER (type-level check, and
    the `±1` is copied verbatim so it stays at **ℤ**/zsmul — see the trap note in `GroverIterate`);
  * `control_restriction_is_strict` — the masked `mcz` body at `n = 3` satisfies the restricted spec
    and **provably not** the full one, so the restriction is load-bearing, not decoration;
  * `control_n2_recovers_full_midSpec` — at `n = 2` the FULL spec comes back.

  ⚠ **NO SHIPPED THEOREM WAS EDITED.**  `diffusion_half_of_bandSpan_clean`,
  `grover_iterate_on_superOf_clean` and `mid_on_bandSpan_clean` sit BESIDE the originals in
  `GroverIterate.lean`, which are untouched.  That is `SPEC_NORM.md` rule 8's permitted shape: an
  additional theorem beside an unweakened obligation.

  ## WHAT IS ACTUALLY DELIVERED

  * `midSpecOffBandZero_forall_n` — ∀ `n ≥ 2` (with `n ≤ anc`, `base + anc + n < dim`), a `Dmid`
    satisfying the corrected spec EXISTS, and it is `mcz`'s.
  * ★★★★★ `grover_iterate_mcz_forall_n` — ONE Grover iterate at ∀ `n ≥ 2`, with the oracle the
    X-masked `mcz` at the marked string `s` and the diffusion `H-band ⨾ masked mcz ⨾ H-band`,
    mapping `superOf … α (bandAssign base n)` to `superOf` with the L1 amplitude law.
  * `mcz_gadget_basisAct` — `mcz`'s `BasisAct`, covering BOTH branches of its compile-time `ite`
    (the bare `CZ` at `n = 2` and the chain at `n ≥ 3`), with `mark` proved to be the band
    conjunction on clean-ancilla labels.

  ## ⚠⚠ NO DUPLICATE SEMANTICS — CHECK THIS FIRST IF YOU CHECK ONE THING

  `andChainU`, `andHeadU`, `andStepU`, `kickU`, `mczBodyU`, `mczBodyCom` are `BaseUCom`/`BaseCom`
  terms, and they are NOT an alternative denotation of `mcz`.  Every theorem that uses them is
  anchored to the real lowering: `mcz_gadget_basisAct` and `grover_iterate_mcz_forall_n` both carry

      (elabAt groverGenv aenv (fu + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom
        aenv dim envL base = some M   ∧   comUnitary M = some U

  so the unitary is EXTRACTED from `Circ.toBaseCom`'s own output by the shipped `comUnitary`, never
  built as a rival.  The `*U` terms are intermediate shapes proved equal to it.  `mczMark`,
  `andChainRev`, `gDirty` are `(Nat → Bool)`-level label functions — right-hand sides, the same
  species as `GroverMcz`'s `andChainRun`.  ★ Test: delete the `elabAt`/`toBaseCom`/`comUnitary`
  anchor and nothing here means anything.

  ## ⚠ STILL OPEN

  Everything remains conditional on **`BandSpan`** — L1's residual #1, that `H^⊗n` maps a band basis
  state into the band's span.  It is TRUE (`Ex1.bandMat_on_zeros_norm` is its `x = 0` instance) and
  it is not proved here.  And L2 (state → amplitudes) is still not landed, so **`grover_S` is NOT
  discharged.**

  ⚠ NAMESPACE: this module declares into `FormalRV.Examples.Grover.Mcz`, continuing the namespace
  `FormalRV/QParamSpec/FormalRV.Examples.Grover.Mcz.lean` opens rather than forking a second one — it IS the `mcz` semantic
  column, split across two files only because a module cannot import itself.

  Verified by the orchestrator: built with a deliberately failing sentinel (it errored); no `sorry`,
  `decide`, `native_decide` or `axiom` anywhere in the block.
-/
import FormalRV.Examples.Grover.Mcz
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisTransport

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf c_eval_embedU_pureOf)
open FormalRV.BQAlgo
open FormalRV.QParam (elabAt comUnitary_useq)
open FormalRV.Examples.Grover.Spec (groverGenv andChain_defines mcz_defines lower_unrollAsc_eq)
open FormalRV.Examples.Grover.Spec.L1
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParam.Ex1 (bandMat bandAssign uniformBand zeroKet)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary comUnitary_embedU comUnitary_cskip)
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Mcz

/-! ############ LANE MATERIAL (kick lane) — reproduced so this compiles standalone ############ -/

theorem basisAct_SKIP {dim : Nat} (hd : 0 < dim) :
    BasisAct dim (uc_eval (BaseUCom.SKIP : BaseUCom dim)) (fun _ => 1) id := by
  intro g
  show uc_eval (BaseUCom.SKIP : BaseUCom dim) * f_to_vec dim g = (1 : ℂ) • f_to_vec dim g
  rw [f_to_vec_SKIP_uc_eval hd g, one_smul]

theorem basisAct_useq {dim : Nat} {u₁ u₂ : BaseUCom dim} {φ₁ φ₂ : (Nat → Bool) → ℂ}
    {π₁ π₂ : (Nat → Bool) → (Nat → Bool)}
    (h₁ : BasisAct dim (uc_eval u₁) φ₁ π₁) (h₂ : BasisAct dim (uc_eval u₂) φ₂ π₂) :
    BasisAct dim (uc_eval (UCom.seq u₁ u₂)) (fun g => φ₁ g * φ₂ (π₁ g)) (fun g => π₂ (π₁ g)) := by
  rw [uc_eval_seq]
  exact h₁.comp h₂

theorem basisAct_useq_perm {dim : Nat} {u₁ u₂ : BaseUCom dim}
    {π₁ π₂ : (Nat → Bool) → (Nat → Bool)}
    (h₁ : BasisAct dim (uc_eval u₁) (fun _ => 1) π₁)
    (h₂ : BasisAct dim (uc_eval u₂) (fun _ => 1) π₂) :
    BasisAct dim (uc_eval (UCom.seq u₁ u₂)) (fun _ => 1) (fun g => π₂ (π₁ g)) :=
  (basisAct_useq h₁ h₂).congr (fun _ => one_mul 1) (fun _ => rfl)

theorem basisAct_ccx (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    BasisAct dim (uc_eval (Gate.toUCom dim (Gate.CCX a b c))) (fun _ => 1) (ccxBit a b c) := by
  intro f
  show uc_eval (Gate.toUCom dim (Gate.CCX a b c)) * f_to_vec dim f
      = (1 : ℂ) • f_to_vec dim (ccxBit a b c f)
  rw [one_smul]
  exact gate_ccx_acts_on_basis dim a b c ha hb hc hab hac hbc f

theorem comUnitary_foldl_useq {dim : Nat} (cell : Nat → BaseCom dim) (cellU : Nat → BaseUCom dim)
    (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    ∀ (l : List Nat) (c₀ : BaseCom dim) (u₀ : BaseUCom dim), comUnitary c₀ = some u₀ →
      comUnitary (l.foldl (fun a k => Com.useq a (cell k)) c₀)
        = some (l.foldl (fun a k => UCom.seq a (cellU k)) u₀) := by
  intro l
  induction l with
  | nil => intro _ _ h; exact h
  | cons k ks ih => intro c₀ u₀ h; exact ih _ _ (comUnitary_useq h (hcell k))

noncomputable def revChainU {dim : Nat} (cellU : Nat → BaseUCom dim) : Nat → BaseUCom dim
  | 0     => BaseUCom.SKIP
  | m + 1 => UCom.seq (cellU m) (revChainU cellU m)

theorem comUnitary_revChain {dim : Nat} (cell : Nat → BaseCom dim) (cellU : Nat → BaseUCom dim)
    (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    ∀ m, comUnitary (revChain cell m) = some (revChainU cellU m) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => exact comUnitary_useq (hcell m) ih

theorem basisAct_foldl_range {dim : Nat} (cellU : Nat → BaseUCom dim)
    (step : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ (m : Nat), (∀ k, k < m → BasisAct dim (uc_eval (cellU k)) (fun _ => 1) (step k)) →
      ∀ (u₀ : BaseUCom dim) (π₀ : (Nat → Bool) → (Nat → Bool)),
        BasisAct dim (uc_eval u₀) (fun _ => 1) π₀ →
        BasisAct dim (uc_eval ((List.range m).foldl (fun a k => UCom.seq a (cellU k)) u₀))
          (fun _ => 1) (fun f => (List.range m).foldl (fun g k => step k g) (π₀ f)) := by
  intro m
  induction m with
  | zero => intro _ u₀ π₀ h; exact h
  | succ m ih =>
      intro hcell u₀ π₀ h
      have hstep := basisAct_useq_perm (ih (fun k hk => hcell k (Nat.lt_succ_of_lt hk)) u₀ π₀ h)
        (hcell m (Nat.lt_succ_self m))
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep

theorem basisAct_revChainU {dim : Nat} (hd : 0 < dim) (cellU : Nat → BaseUCom dim)
    (step : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ (m : Nat), (∀ k, k < m → BasisAct dim (uc_eval (cellU k)) (fun _ => 1) (step k)) →
      BasisAct dim (uc_eval (revChainU cellU m)) (fun _ => 1) (revRun step m) := by
  intro m
  induction m with
  | zero => intro _; exact basisAct_SKIP hd
  | succ m ih =>
      intro hcell
      have hstep := basisAct_useq_perm (hcell m (Nat.lt_succ_self m))
        (ih (fun k hk => hcell k (Nat.lt_succ_of_lt hk)))
      exact hstep

noncomputable def andHeadU (dim off anc : Nat) : BaseUCom dim :=
  Gate.toUCom dim (Gate.CCX (off + 0) (off + 1) (off + anc))

noncomputable def andStepU (dim off anc k : Nat) : BaseUCom dim :=
  Gate.toUCom dim (Gate.CCX (off + (1 + k + 1)) (off + (anc + (1 + k) - 1))
    (off + (anc + (1 + k))))

noncomputable def andChainU (dim off anc m : Nat) : BaseUCom dim :=
  UCom.seq (andHeadU dim off anc)
    ((List.range m).foldl (fun a k => UCom.seq a (andStepU dim off anc k)) BaseUCom.SKIP)

noncomputable def andChainRevU (dim off anc m : Nat) : BaseUCom dim :=
  UCom.seq (revChainU (andStepU dim off anc) m) (andHeadU dim off anc)

def andChainRev (off anc m : Nat) (f : Nat → Bool) : Nat → Bool :=
  andHead off anc (revRun (fun k => andStep off anc k) m f)

theorem basisAct_andHeadU (dim off anc : Nat) (hanc : 2 ≤ anc) (hdim : off + anc < dim) :
    BasisAct dim (uc_eval (andHeadU dim off anc)) (fun _ => 1) (andHead off anc) :=
  basisAct_ccx dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem basisAct_andStepU (dim off anc k : Nat) (hsep : k + 2 < anc)
    (hdim : off + anc + k + 1 < dim) :
    BasisAct dim (uc_eval (andStepU dim off anc k)) (fun _ => 1) (andStep off anc k) := by
  have h1 : off + (1 + k + 1) = off + k + 2 := by omega
  have h2 : off + (anc + (1 + k) - 1) = off + anc + k := by omega
  have h3 : off + (anc + (1 + k)) = off + anc + k + 1 := by omega
  show BasisAct dim (uc_eval (Gate.toUCom dim (Gate.CCX _ _ _))) _ _
  rw [h1, h2, h3]
  exact basisAct_ccx dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem basisAct_andChainU (dim off anc m : Nat) (hsep : m + 2 < anc)
    (hdim : off + anc + m < dim) :
    BasisAct dim (uc_eval (andChainU dim off anc m)) (fun _ => 1) (andChainRun off anc m) := by
  have hfold := basisAct_foldl_range (andStepU dim off anc) (fun k => andStep off anc k) m
    (fun k hk => basisAct_andStepU dim off anc k (by omega) (by omega))
    BaseUCom.SKIP id (basisAct_SKIP (by omega))
  have hall := basisAct_useq_perm (basisAct_andHeadU dim off anc (by omega) (by omega)) hfold
  exact hall

theorem basisAct_andChainRevU (dim off anc m : Nat) (hsep : m + 2 < anc)
    (hdim : off + anc + m < dim) :
    BasisAct dim (uc_eval (andChainRevU dim off anc m)) (fun _ => 1) (andChainRev off anc m) := by
  have hrev := basisAct_revChainU (dim := dim) (by omega) (andStepU dim off anc)
    (fun k => andStep off anc k) m
    (fun k hk => basisAct_andStepU dim off anc k (by omega) (by omega))
  have hall := basisAct_useq_perm hrev (basisAct_andHeadU dim off anc (by omega) (by omega))
  exact hall

theorem andChainRev_andChainRun (off anc m : Nat) (hanc : 1 < anc) (f : Nat → Bool) :
    andChainRev off anc m (andChainRun off anc m f) = f := by
  show andHead off anc (revRun (fun k => andStep off anc k) m
    ((List.range m).foldl (fun g k => andStep off anc k g) (andHead off anc f))) = f
  rw [revRun_foldl_cancel _ (fun k g => andStep_involutive off anc k hanc g) m
        (andHead off anc f),
      andHead_involutive off anc (by omega) f]

theorem comUnitary_andChain {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr) (C : BaseCom dim)
    (hC : (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some C) :
    comUnitary C
      = some (andChainU dim off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1)) := by
  rw [andChain_lowered_eq aenv env envL fu off nE ancE] at hC
  cases Option.some.inj hC
  exact comUnitary_useq (comUnitary_embedU _)
    (comUnitary_foldl_useq _ (andStepU dim off (ancE.eval env aenv))
      (fun _k => comUnitary_embedU _) _ _ _ comUnitary_cskip)

theorem comUnitary_andChain_reverse {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr) (D : BaseCom dim)
    (hD : (Circ.reverse (elabAt groverGenv aenv (fu + 4) env
            (Circ.call "andChain" [nE, ancE] MapExpr.idM))).toBaseCom aenv dim envL off
              = some D) :
    comUnitary D
      = some (andChainRevU dim off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1)) := by
  rw [andChain_reverse_lowered_eq aenv env envL fu off nE ancE] at hD
  cases Option.some.inj hD
  exact comUnitary_useq
    (comUnitary_revChain _ (andStepU dim off (ancE.eval env aenv))
      (fun _k => comUnitary_embedU _) _)
    (comUnitary_embedU _)

noncomputable def kickU (dim cq ct : Nat) (lam : ℝ) : BaseUCom dim :=
  UCom.seq (BaseUCom.Rz (lam / 2) cq)
    (UCom.seq (BaseUCom.CNOT cq ct)
      (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
        (UCom.seq (BaseUCom.CNOT cq ct) (BaseUCom.Rz (lam / 2) ct))))

theorem kick_lowered_eq {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (qE tE : GExpr) :
    ((elabAt groverGenv aenv (fu + 2) env (Circ.ctrl qE (Circ.Z tE))).toBaseCom aenv dim envL off)
      = some (Com.embedU (kickU dim (off + qE.eval env aenv) (off + tE.eval env aenv)
          (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))) := by
  show ((elabAt groverGenv aenv (fu + 1 + 1) env
    (Circ.ctrl qE (Circ.Rz tE (.lit 0)))).toBaseCom aenv dim envL off) = _
  rw [FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
  rfl

theorem basisAct_kickU (dim cq ct : Nat) (hcq : cq < dim) (hct : ct < dim) (hne : cq ≠ ct) :
    BasisAct dim (uc_eval (kickU dim cq ct (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (signFlip (fun g => g cq && g ct)) id := by
  have hang : (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) = -Real.pi := by norm_num
  rw [hang]
  intro g
  exact kick_scalar_neg_pi dim cq ct hcq hct hne g

def mczMark (off anc m : Nat) (g : Nat → Bool) : Bool :=
  andChainRun off anc m g (off + anc + m) && andChainRun off anc m g (off + m + 2)

noncomputable def mczBodyU (dim off anc m : Nat) : BaseUCom dim :=
  UCom.seq (andChainU dim off anc m)
    (UCom.seq (kickU dim (off + anc + m) (off + m + 2) (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))
      (andChainRevU dim off anc m))

theorem mcz_body_basisAct (dim off anc m : Nat) (hsep : m + 2 < anc) (hdim : off + anc + m < dim) :
    BasisAct dim (uc_eval (mczBodyU dim off anc m)) (signFlip (mczMark off anc m)) id := by
  have hchain := basisAct_andChainU dim off anc m hsep hdim
  have hkick := basisAct_kickU dim (off + anc + m) (off + m + 2)
    (by omega) (by omega) (by omega)
  have hrev := basisAct_andChainRevU dim off anc m hsep hdim
  have hall := basisAct_useq hchain (basisAct_useq hkick hrev)
  refine hall.congr (fun g => ?_) (fun g => ?_)
  · simp only [one_mul, mul_one]
    rfl
  · exact andChainRev_andChainRun off anc m (by omega) g

theorem mczMark_eq_conjUpto (off anc m : Nat) (hsep : m + 2 < anc) (g : Nat → Bool)
    (hzero : ∀ j, j ≤ m → g (off + anc + j) = false) :
    mczMark off anc m g = conjUpto off g (m + 1) := by
  show (andChainRun off anc m g (off + anc + m) && andChainRun off anc m g (off + m + 2))
      = conjUpto off g (m + 1)
  rw [andChainRun_band off anc m hsep g hzero m (Nat.le_refl m),
    andChainRun_off_band off anc m g (off + m + 2) (by omega)]
  rfl

theorem mcz_body_on_clean_ancilla (dim off anc m : Nat) (hsep : m + 2 < anc)
    (hdim : off + anc + m < dim) (g : Nat → Bool)
    (hzero : ∀ j, j ≤ m → g (off + anc + j) = false) :
    uc_eval (mczBodyU dim off anc m) * f_to_vec dim g
      = (if conjUpto off g (m + 1) = true then (-1 : ℂ) else 1) • f_to_vec dim g := by
  have h := mcz_body_basisAct dim off anc m hsep hdim g
  rw [h]
  show (if mczMark off anc m g = true then (-1 : ℂ) else 1) • f_to_vec dim g = _
  rw [mczMark_eq_conjUpto off anc m hsep g hzero]

noncomputable def mczBodyCom (dim off anc m : Nat) : BaseCom dim :=
  Com.useq
    (Com.useq (Com.embedU (andHeadU dim off anc))
      ((List.range m).foldl
        (fun acc k => Com.useq acc (Com.embedU (andStepU dim off anc k))) Com.cskip))
    (Com.useq
      (Com.embedU (kickU dim (off + anc + m) (off + m + 2) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (Com.useq (revChain (fun k => Com.embedU (andStepU dim off anc k)) m)
        (Com.embedU (andHeadU dim off anc))))

theorem comUnitary_mczBodyCom (dim off anc m : Nat) :
    comUnitary (mczBodyCom dim off anc m) = some (mczBodyU dim off anc m) :=
  comUnitary_useq
    (comUnitary_useq (comUnitary_embedU _)
      (comUnitary_foldl_useq _ (andStepU dim off anc) (fun _k => comUnitary_embedU _) _ _ _
        comUnitary_cskip))
    (comUnitary_useq (comUnitary_embedU _)
      (comUnitary_useq
        (comUnitary_revChain _ (andStepU dim off anc) (fun _k => comUnitary_embedU _) _)
        (comUnitary_embedU _)))

theorem mcz_chain_arm {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr) (hn : 3 ≤ nE.eval env aenv) :
    ∃ M : BaseCom dim,
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some M
      ∧ comUnitary M
          = some (mczBodyU dim off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  have hbr : GPred.eval env aenv
      (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (GExpr.lit 2))) = true := by
    show ((nE.eval env aenv - 2) != 0) = true
    simp only [bne_iff_ne, ne_eq]
    omega
  have hkicklow : (elabAt groverGenv aenv (fu + 5) env
      (Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
            (GExpr.lit (nE.eval env aenv))).sub (GExpr.lit 3))
          (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (GExpr.lit 1))))).toBaseCom
        aenv dim envL off
      = some (Com.embedU (kickU dim
          (off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1))
          (off + (nE.eval env aenv - 2 - 1) + 2)
          (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))) := by
    have h := kick_lowered_eq (dim := dim) aenv env envL (fu + 3) off
      (((GExpr.lit (ancE.eval env aenv)).add (GExpr.lit (nE.eval env aenv))).sub (GExpr.lit 3))
      ((GExpr.lit (nE.eval env aenv)).sub (GExpr.lit 1))
    have e1 : off + (((GExpr.lit (ancE.eval env aenv)).add
          (GExpr.lit (nE.eval env aenv))).sub (GExpr.lit 3)).eval env aenv
        = off + ancE.eval env aenv + (nE.eval env aenv - 2 - 1) := by
      show off + (ancE.eval env aenv + nE.eval env aenv - 3) = _
      omega
    have e2 : off + (((GExpr.lit (nE.eval env aenv)).sub (GExpr.lit 1))).eval env aenv
        = off + (nE.eval env aenv - 2 - 1) + 2 := by
      show off + (nE.eval env aenv - 1) = _
      omega
    rw [e1, e2] at h
    exact h
  refine ⟨mczBodyCom dim off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1), ?_,
    comUnitary_mczBodyCom _ _ _ _⟩
  · show ((elabAt groverGenv aenv (fu + 8 + 1) env
      (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off) = _
    rw [FormalRV.QParam.elab_call_idM groverGenv aenv (fu + 8) env hfind [nE, ancE]
          (m := MapExpr.idM) rfl, hparams, hbody]
    show ((elabAt groverGenv aenv (fu + 7 + 1) env
      (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
        (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
          ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
                (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
              (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
          ⨾ Circ.callRev "andChain"
              [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
        (Circ.CZ (.lit 0) (.lit 1)))).toBaseCom aenv dim envL off) = _
    rw [FormalRV.QParam.elab_ite, if_pos hbr]
    show ((elabAt groverGenv aenv (fu + 5 + 1 + 1) env
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)).toBaseCom
              aenv dim envL off) = _
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    refine FormalRV.QParamSpec.lower_seq_eq aenv
      (andChain_lowered_eq aenv env envL (fu + 2) off _ _) ?_
    refine FormalRV.QParamSpec.lower_seq_eq aenv hkicklow ?_
    -- ⚠ FUEL SHIFTED BY ONE — see `GroverDepth.mcz_supports_chain`.
    rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl]
    exact andChain_reverse_lowered_eq aenv env envL (fu + 1) off _ _

theorem mcz_cz_arm {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr) (hn : nE.eval env aenv - 2 = 0) :
    ∃ M : BaseCom dim,
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some M
      ∧ comUnitary M
          = some (kickU dim (off + 0) (off + 1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  have hbr : ¬ (GPred.eval env aenv
      (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (GExpr.lit 2))) = true) := by
    show ¬ (((nE.eval env aenv - 2) != 0) = true)
    simp only [bne_iff_ne, ne_eq, not_not]
    exact hn
  refine ⟨Com.embedU (kickU dim (off + 0) (off + 1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))), ?_,
    comUnitary_embedU _⟩
  · show ((elabAt groverGenv aenv (fu + 8 + 1) env
      (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off) = _
    rw [FormalRV.QParam.elab_call_idM groverGenv aenv (fu + 8) env hfind [nE, ancE]
          (m := MapExpr.idM) rfl, hparams, hbody]
    show ((elabAt groverGenv aenv (fu + 7 + 1) env
      (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
        (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
          ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
                (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
              (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
          ⨾ Circ.callRev "andChain"
              [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
        (Circ.CZ (.lit 0) (.lit 1)))).toBaseCom aenv dim envL off) = _
    rw [FormalRV.QParam.elab_ite, if_neg hbr]
    exact kick_lowered_eq (dim := dim) aenv env envL (fu + 5) off (GExpr.lit 0) (GExpr.lit 1)

def gDirty : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | 4 => true
  | _ => false

theorem control_mczMark_ne_conjUpto :
    mczMark 0 4 0 gDirty = false ∧ conjUpto 0 gDirty (0 + 1) = true := by
  refine ⟨?_, ?_⟩
  · show (Function.update gDirty 4 (xor (gDirty 4) (gDirty (0 + 0) && gDirty (0 + 1))) (0 + 4 + 0)
      && Function.update gDirty 4 (xor (gDirty 4) (gDirty (0 + 0) && gDirty (0 + 1)))
            (0 + 0 + 2)) = false
    norm_num [Function.update, gDirty]
  · rfl

theorem mcz_body_identity_on_a_marked_label (dim : Nat) (hdim : 4 < dim) :
    uc_eval (mczBodyU dim 0 4 0) * f_to_vec dim gDirty = f_to_vec dim gDirty
      ∧ conjUpto 0 gDirty (0 + 1) = true := by
  refine ⟨?_, control_mczMark_ne_conjUpto.2⟩
  have h := mcz_body_basisAct dim 0 4 0 (by omega) (by omega) gDirty
  rw [h]
  show (if mczMark 0 4 0 gDirty = true then (-1 : ℂ) else 1) • f_to_vec dim gDirty = _
  rw [control_mczMark_ne_conjUpto.1]
  simp

theorem mcz_masked_body_is_not_a_MidSpec (dim : Nat) (hdim : 4 < dim) :
    ¬ FormalRV.Examples.Grover.Spec.L1.MidSpec dim 0 3
        (FormalRV.Examples.Grover.Spec.L1.maskMat dim 0 (fun _ => false) 3
          * uc_eval (mczBodyU dim 0 4 0)
          * FormalRV.Examples.Grover.Spec.L1.maskMat dim 0 (fun _ => false) 3) := by
  intro hMid
  have hMask := FormalRV.Examples.Grover.Spec.L1.BasisAct.maskedOracle dim 0 (fun _ => false) 3 (by omega)
    (mcz_body_basisAct dim 0 4 0 (by omega) (by omega))
  have hact := hMask (FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3 gDirty)
  simp only [id_eq] at hact
  have hscalar : FormalRV.Examples.Grover.Spec.L1.signFlip
      (fun g => mczMark 0 4 0 (FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3 g))
      (FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3 gDirty) = (1 : ℂ) := by
    show (if mczMark 0 4 0 (FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3
        (FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3 gDirty)) = true
      then (-1 : ℂ) else 1) = 1
    rw [FormalRV.Examples.Grover.Spec.L1.maskPerm_involutive, control_mczMark_ne_conjUpto.1]
    rfl
  rw [hscalar, one_smul] at hact
  have hband : ∀ i, i < 3 →
      FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3 gDirty (0 + i) = false := by
    intro i hi
    interval_cases i <;> rfl
  have hmid := hMid (FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3 gDirty)
  rw [if_pos hband, hact, neg_one_zsmul] at hmid
  have h2 : (2 : ℂ) • f_to_vec dim
      (FormalRV.Examples.Grover.Spec.L1.maskPerm 0 (fun _ => false) 3 gDirty) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hmid]
    exact add_neg_cancel _
  rcases smul_eq_zero.mp h2 with h | h
  · exact absurd h (by norm_num)
  · exact f_to_vec_ne_zero dim _ h

/-! ############ NEW MATERIAL — LANE 3 ############ -/

/-! ## §M1. `conjUpto` IS THE BAND CONJUNCTION -/

/-- `conjUpto off h j` is exactly `⋀_{i ≤ j+1} h (off+i)`.  ∀ `j`, by induction. -/
theorem conjUpto_eq_true_iff (off : Nat) (h : Nat → Bool) :
    ∀ j, conjUpto off h j = true ↔ ∀ i, i ≤ j + 1 → h (off + i) = true := by
  intro j
  induction j with
  | zero =>
      constructor
      · intro hc i hi
        have hc' : (h (off + 0) && h (off + 1)) = true := hc
        rw [Bool.and_eq_true] at hc'
        interval_cases i
        · exact hc'.1
        · exact hc'.2
      · intro hc
        show (h (off + 0) && h (off + 1)) = true
        rw [Bool.and_eq_true]
        exact ⟨hc 0 (by omega), hc 1 (by omega)⟩
  | succ j ih =>
      constructor
      · intro hc i hi
        have hc' : (conjUpto off h j && h (off + j + 2)) = true := hc
        rw [Bool.and_eq_true] at hc'
        by_cases hij : i ≤ j + 1
        · exact (ih.mp hc'.1) i hij
        · have he : i = j + 2 := by omega
          subst he
          rw [show off + (j + 2) = off + j + 2 by omega]
          exact hc'.2
      · intro hc
        show (conjUpto off h j && h (off + j + 2)) = true
        rw [Bool.and_eq_true]
        refine ⟨ih.mpr (fun i hi => hc i (by omega)), ?_⟩
        have hj := hc (j + 2) (by omega)
        rw [show off + (j + 2) = off + j + 2 by omega] at hj
        exact hj

/-- At `j = n − 2` it is exactly "every wire of the band `[base, base+n)` is SET". -/
theorem conjUpto_band_iff (base n : Nat) (h2 : 2 ≤ n) (h : Nat → Bool) :
    conjUpto base h (n - 2) = true ↔ ∀ i, i < n → h (base + i) = true := by
  rw [conjUpto_eq_true_iff base h (n - 2)]
  constructor
  · intro hc i hi; exact hc i (by omega)
  · intro hc i hi; exact hc i (by omega)

/-- ★★ **THE BRIDGE `hDmid` NEEDS.**  Conjugating by the ALL-FLIP X mask turns `mcz`'s
    "the band is ALL ONE" into `hDmid`'s "the band is ALL ZERO".  ∀ `n ≥ 2`, ∀ `g`. -/
theorem conjUpto_maskPerm_all_zero (base n : Nat) (h2 : 2 ≤ n) (g : Nat → Bool) :
    conjUpto base (maskPerm base (fun _ => false) n g) (n - 2) = true
      ↔ ∀ i, i < n → g (base + i) = false := by
  rw [conjUpto_band_iff base n h2]
  constructor
  · intro hc i hi
    have hb := hc i hi
    simp only [maskPerm] at hb
    rw [if_pos ⟨by omega, by omega, trivial⟩] at hb
    simpa using hb
  · intro hc i hi
    simp only [maskPerm]
    rw [if_pos ⟨by omega, by omega, trivial⟩, hc i hi]
    rfl

/-! ## §M2. `MidSpec`, RESTRICTED TO THE LABELS THE DIFFUSION ACTUALLY FEEDS IT -/

/-- ⚠⚠ `MidSpec`'s `∀ g` ranges over labels whose ANCILLA wires are DIRTY, and
    `mcz_masked_body_is_not_a_MidSpec` proves NO ancilla-using gadget can meet it.  THIS is the
    same statement restricted to labels that vanish OUTSIDE the band — which is exactly the set
    `diffusion_half_of_bandSpan` ever applies `Dmid` to.  The `±1` is copied verbatim from
    `MidSpec`, so it is at ℤ; `midSpecOffBandZero_of_midSpec` is the type-level check of that. -/
def MidSpecOffBandZero (dim base n : Nat) (Dmid : Square dim) : Prop :=
  ∀ g : Nat → Bool, (∀ w, ¬ (base ≤ w ∧ w < base + n) → g w = false) →
    Dmid * f_to_vec dim g
      = (if (∀ i, i < n → g (base + i) = false) then -1 else 1) • f_to_vec dim g

/-- The restriction really is a WEAKENING of `MidSpec` — same `±1`, same `•`, same everything. -/
theorem midSpecOffBandZero_of_midSpec {dim base n : Nat} {D : Square dim}
    (h : MidSpec dim base n D) : MidSpecOffBandZero dim base n D :=
  fun g _ => h g

/-- Every label the diffusion feeds `Dmid` vanishes off the band. -/
theorem bandAssign_off_band_zero (base n y : Nat) :
    ∀ w, ¬ (base ≤ w ∧ w < base + n) → bandAssign base n y w = false := by
  intro w hw
  simp only [bandAssign]
  rw [if_neg hw]

/-- The restricted analogue of `midSpec_of_basisAct`. -/
theorem midSpecOffBandZero_of_basisAct {dim base n : Nat} {M : Square dim}
    {mark : (Nat → Bool) → Bool} (h : BasisAct dim M (signFlip mark) id)
    (hm : ∀ g, (∀ w, ¬ (base ≤ w ∧ w < base + n) → g w = false) →
            (mark g = true ↔ (∀ i, i < n → g (base + i) = false))) :
    MidSpecOffBandZero dim base n M := by
  intro g hg
  have hgv : M * f_to_vec dim g = signFlip mark g • f_to_vec dim g := h g
  rw [hgv]
  by_cases hmk : mark g = true
  · rw [show signFlip mark g = (-1 : ℂ) from by simp [signFlip, hmk], if_pos ((hm g hg).mp hmk)]
    simp
  · rw [show signFlip mark g = (1 : ℂ) from by simp [signFlip, hmk],
      if_neg (fun hc => hmk ((hm g hg).mpr hc))]
    simp

/-! ## §M3. THE DIFFUSION HALF, REPLAYED AGAINST THE RESTRICTED SPEC

⚠ NOTHING in `GroverIterate.lean` is edited or weakened.  These are NEW theorems standing beside
the originals; each proof is the original's, with `hDmid` applied at a `bandAssign` label together
with the off-band-zero certificate `bandAssign_off_band_zero`. -/

theorem mid_on_bandSpan_clean (dim base n : Nat) (Dmid : Square dim)
    (hDmid : MidSpecOffBandZero dim base n Dmid) (c : Nat → ℂ) :
    Dmid * (∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y))
      = (∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y))
        - ((2 : ℂ) * c 0) • f_to_vec dim (bandAssign base n 0) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hone : ∑ y ∈ Finset.range (2 ^ n),
      ((if y = 0 then (2 : ℂ) * c 0 else 0) • f_to_vec dim (bandAssign base n y))
      = ((2 : ℂ) * c 0) • f_to_vec dim (bandAssign base n 0) := by
    rw [Finset.sum_eq_single 0]
    · rw [if_pos rfl]
    · intro b _ hne; rw [if_neg hne, zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr hpos) h
  rw [Matrix.mul_sum, ← hone, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.mul_smul, hDmid _ (bandAssign_off_band_zero base n y)]
  by_cases hy0 : y = 0
  · subst hy0
    rw [if_pos ((bandZero_iff base n 0 hpos).mpr rfl), if_pos rfl]
    module
  · rw [if_neg (fun hcon => hy0 ((bandZero_iff base n y (Finset.mem_range.mp hy)).mp hcon)),
      if_neg hy0]
    module

theorem diffusion_from_bandSpan_clean (dim base n : Nat) (hfit : base + n ≤ dim)
    (Dmid : Square dim) (hDmid : MidSpecOffBandZero dim base n Dmid)
    (x : Nat) (hx : x < 2 ^ n) (c : Nat → ℂ)
    (hc : bandMat dim base n * f_to_vec dim (bandAssign base n x)
        = ∑ y ∈ Finset.range (2 ^ n), c y • f_to_vec dim (bandAssign base n y)) :
    (bandMat dim base n * Dmid * bandMat dim base n) * f_to_vec dim (bandAssign base n x)
      = f_to_vec dim (bandAssign base n x)
        - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
            ∑ y ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n y) := by
  have hc0 := c_zero_eq dim base n x hfit hx c hc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hc, mid_on_bandSpan_clean dim base n Dmid hDmid c, ← hc,
    Matrix.mul_sub, ← Matrix.mul_assoc, bandMat_involutive dim base n hfit, Matrix.one_mul,
    Matrix.mul_smul, bandAssign_zero_idx,
    show f_to_vec dim (fun _ => false) = zeroKet dim from rfl,
    FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim base n hfit, hc0,
    FormalRV.QParam.Ex1.uniformBand, ← scalar_fact n]
  congr 1
  module

/-- ★★★★★ **THE DIFFUSION HALF, ON `BandSpan` ALONE PLUS THE RESTRICTED MIDDLE.**
    Conclusion IDENTICAL to `diffusion_half_of_bandSpan`'s, character for character. -/
theorem diffusion_half_of_bandSpan_clean (hBS : BandSpan)
    (dim base n : Nat) (hfit : base + n ≤ dim) (Dmid : Square dim)
    (hDmid : MidSpecOffBandZero dim base n Dmid) (α : Nat → ℂ) :
    (bandMat dim base n * Dmid * bandMat dim base n)
        * superOf dim (Finset.range (2 ^ n)) α (bandAssign base n)
        * (bandMat dim base n * Dmid * bandMat dim base n)ᴴ
      = superOf dim (Finset.range (2 ^ n))
          (fun x => α x - 2 * ((∑ y ∈ Finset.range (2 ^ n), α y) / ((2 : ℂ) ^ n)))
          (bandAssign base n) := by
  refine diffusion_on_superOf dim base n _ α (fun x hx => ?_)
  obtain ⟨c, hc⟩ := hBS dim base n x hfit (Finset.mem_range.mp hx)
  exact diffusion_from_bandSpan_clean dim base n hfit Dmid hDmid x (Finset.mem_range.mp hx) c hc

/-- The full iterate, with the restricted middle. -/
theorem grover_iterate_on_superOf_clean (hBS : BandSpan)
    (dim base n : Nat) (hfit : base + n ≤ dim) (p : Nat → Bool)
    {D : Square dim} {mark : (Nat → Bool) → Bool} (hD : BasisAct dim D (signFlip mark) id)
    (Dmid : Square dim) (hDmid : MidSpecOffBandZero dim base n Dmid) (α : Nat → ℂ) :
    (bandMat dim base n * Dmid * bandMat dim base n)
        * ((maskMat dim base p n * D * maskMat dim base p n)
            * superOf dim (Finset.range (2 ^ n)) α (bandAssign base n)
            * (maskMat dim base p n * D * maskMat dim base p n)ᴴ)
        * (bandMat dim base n * Dmid * bandMat dim base n)ᴴ
      = superOf dim (Finset.range (2 ^ n))
          (fun x =>
            (fun z => if mark (maskPerm base p n (bandAssign base n z)) then -(α z) else α z) x
            - 2 * ((∑ y ∈ Finset.range (2 ^ n),
                (fun z => if mark (maskPerm base p n (bandAssign base n z)) then -(α z) else α z) y)
                / ((2 : ℂ) ^ n)))
          (bandAssign base n) := by
  rw [oracle_half_masked dim base p n hfit hD (Finset.range (2 ^ n)) α (bandAssign base n)]
  exact diffusion_half_of_bandSpan_clean hBS dim base n hfit Dmid hDmid _

/-! ## §M4. THE `mcz` GADGET AS AN UNCONDITIONAL `BasisAct`, BOTH ARMS -/

/-- ★★★★ **THE GADGET'S OWN LOWERING IS A DIAGONAL SIGN FLIP, ∀ LABEL, ∀ WIDTH `n ≥ 2`.**
    `mark` is the HONEST mark (no ancilla assumption inside the `BasisAct`), and the last conjunct
    identifies it with the band conjunction exactly on the CLEAN-ancilla labels.  Both arms of
    `mcz`'s compile-time `ite` are covered: `n = 2` is the bare `CZ` (no ancilla, so the clean
    hypothesis is vacuous there), `n ≥ 3` is the AND chain. -/
theorem mcz_gadget_basisAct {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr)
    (h2 : 2 ≤ nE.eval env aenv) (hna : nE.eval env aenv ≤ ancE.eval env aenv)
    (hdim : off + ancE.eval env aenv + nE.eval env aenv < dim) :
    ∃ (M : BaseCom dim) (U : BaseUCom dim) (mark : (Nat → Bool) → Bool),
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some M
      ∧ comUnitary M = some U
      ∧ BasisAct dim (uc_eval U) (signFlip mark) id
      ∧ ∀ g : Nat → Bool,
          (∀ j, j + 3 ≤ nE.eval env aenv → g (off + ancE.eval env aenv + j) = false) →
          mark g = conjUpto off g (nE.eval env aenv - 2) := by
  rcases Nat.lt_or_ge (nE.eval env aenv) 3 with hlt | hge
  · obtain ⟨M, hM, hU⟩ := mcz_cz_arm (dim := dim) aenv env envL fu off nE ancE (by omega)
    refine ⟨M, _, fun g => g (off + 0) && g (off + 1), hM, hU, ?_, ?_⟩
    · exact basisAct_kickU dim (off + 0) (off + 1) (by omega) (by omega) (by omega)
    · intro g _
      rw [show nE.eval env aenv - 2 = 0 by omega]
      rfl
  · obtain ⟨M, hM, hU⟩ := mcz_chain_arm (dim := dim) aenv env envL fu off nE ancE hge
    refine ⟨M, _, mczMark off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1), hM, hU, ?_, ?_⟩
    · exact mcz_body_basisAct dim off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1)
        (by omega) (by omega)
    · intro g hzero
      rw [mczMark_eq_conjUpto off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1) (by omega) g
            (fun j hj => hzero j (by omega)),
        show nE.eval env aenv - 2 - 1 + 1 = nE.eval env aenv - 2 by omega]

/-! ## §M5. ★★★★★★ `hDmid` INHABITED AT ABSTRACT `n`, ON THE RESTRICTED SPEC -/

/-- ★★★★★ **THE MASK CONJUGATION, ∀ `n ≥ 2`.**  Given ONLY that some matrix is a sign flip at a
    mark that agrees with the band conjunction on the clean-ancilla labels, the X-masked
    conjugate satisfies `hDmid`'s equation on every off-band-zero label.  `mcz` is the intended
    input but nothing here is `mcz`-specific. -/
theorem midSpecOffBandZero_of_masked_gadget {dim base anc n : Nat}
    {U : Square dim} {mark : (Nat → Bool) → Bool}
    (h2 : 2 ≤ n) (hna : n ≤ anc) (hfit : base + n ≤ dim)
    (hact : BasisAct dim U (signFlip mark) id)
    (hmark : ∀ g : Nat → Bool, (∀ j, j + 3 ≤ n → g (base + anc + j) = false) →
              mark g = conjUpto base g (n - 2)) :
    MidSpecOffBandZero dim base n
      (maskMat dim base (fun _ => false) n * U * maskMat dim base (fun _ => false) n) := by
  refine midSpecOffBandZero_of_basisAct
    (BasisAct.maskedOracle dim base (fun _ => false) n hfit hact) (fun g hg => ?_)
  have hclean : ∀ j, j + 3 ≤ n →
      maskPerm base (fun _ => false) n g (base + anc + j) = false := by
    intro j hj
    simp only [maskPerm]
    rw [if_neg (fun hcon => absurd hcon.2.1 (by omega))]
    exact hg _ (fun hcon => absurd hcon.2 (by omega))
  show mark (maskPerm base (fun _ => false) n g) = true ↔ _
  rw [hmark _ hclean, conjUpto_maskPerm_all_zero base n h2 g]

/-- ★★★★★★ **THE DELIVERABLE.**  For EVERY band width `n ≥ 2`, the `mcz` gadget's OWN lowering,
    X-masked by the all-flip band, satisfies `hDmid`'s equation at every label the diffusion feeds
    it.  This is the ∀-`n` generalisation of `midSpec_zero` / `midSpec_one` / `midSpec_two`. -/
theorem midSpecOffBandZero_mcz {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu base : Nat)
    (nE ancE : GExpr)
    (h2 : 2 ≤ nE.eval env aenv) (hna : nE.eval env aenv ≤ ancE.eval env aenv)
    (hdim : base + ancE.eval env aenv + nE.eval env aenv < dim) :
    ∃ (M : BaseCom dim) (U : BaseUCom dim),
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL base = some M
      ∧ comUnitary M = some U
      ∧ MidSpecOffBandZero dim base (nE.eval env aenv)
          (maskMat dim base (fun _ => false) (nE.eval env aenv) * uc_eval U
            * maskMat dim base (fun _ => false) (nE.eval env aenv)) := by
  obtain ⟨M, U, mark, hM, hU, hact, hmark⟩ :=
    mcz_gadget_basisAct (dim := dim) aenv env envL fu base nE ancE h2 hna hdim
  exact ⟨M, U, hM, hU,
    midSpecOffBandZero_of_masked_gadget (anc := ancE.eval env aenv) h2 hna (by omega) hact hmark⟩

/-- The pure-existence form: `∃ D, MidSpecOffBandZero …` at abstract `n` — the honest analogue of
    `midSpec_one` / `midSpec_two`, which only ever reached `n ≤ 2`. -/
theorem midSpecOffBandZero_forall_n {dim : Nat} (base anc n : Nat)
    (h2 : 2 ≤ n) (hna : n ≤ anc) (hdim : base + anc + n < dim) :
    ∃ D : Square dim, MidSpecOffBandZero dim base n D := by
  obtain ⟨M, U, _, _, hspec⟩ := midSpecOffBandZero_mcz (dim := dim) [] [] [] 0 base
    (GExpr.lit n) (GExpr.lit anc) h2 hna hdim
  exact ⟨_, hspec⟩

/-! ## §M6. ★★★★★★ THE ∀-`n` GROVER ITERATE -/

theorem superOf_congr {dim : Nat} {ι : Type} (S : Finset ι) (α β : ι → ℂ) (F : ι → (Nat → Bool))
    (h : ∀ x ∈ S, α x = β x) :
    superOf dim S α F = superOf dim S β F := by
  show (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y))
      = ∑ x ∈ S, ∑ y ∈ S, (β x * star (β y)) • outerOf dim (F x) (F y)
  refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => ?_))
  rw [h x hx, h y hy]

/-- ★★★ **THE ORACLE MARKS EXACTLY THE LABEL `s`.**  The gadget's honest mark, X-masked by
    `Nat.testBit s`, holds at `bandAssign base n x` iff `x = s`. -/
theorem mcz_masked_marks_exactly_one {base anc n : Nat} {mark : (Nat → Bool) → Bool}
    (h2 : 2 ≤ n) (hna : n ≤ anc)
    (hmark : ∀ g : Nat → Bool, (∀ j, j + 3 ≤ n → g (base + anc + j) = false) →
              mark g = conjUpto base g (n - 2))
    (s x : Nat) (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    mark (maskPerm base (Nat.testBit s) n (bandAssign base n x)) = true ↔ x = s := by
  have hclean : ∀ j, j + 3 ≤ n →
      maskPerm base (Nat.testBit s) n (bandAssign base n x) (base + anc + j) = false := by
    intro j hj
    simp only [maskPerm]
    rw [if_neg (fun hcon => absurd hcon.2.1 (by omega))]
    exact bandAssign_off_band_zero base n x _ (fun hcon => absurd hcon.2 (by omega))
  rw [hmark _ hclean, conjUpto_band_iff base n h2]
  exact masked_marks_exactly_one base n s x hs hx

/-- ★★★★★★ **ONE GROVER ITERATE AT ABSTRACT BAND WIDTH `n`, BOTH HALVES FROM THE `mcz`
    GADGET'S OWN LOWERING, CONDITIONAL ON `BandSpan` AND NOTHING ELSE.**

    ONE unitary `U` — extracted by the shipped `comUnitary` from the program's own
    `elabAt … "mcz" … |>.toBaseCom` — serves BOTH halves: X-masked by `Nat.testBit s` it is the
    oracle, X-masked by the all-flip band and conjugated by `bandMat` it is the diffusion.  The
    amplitude law is Grover's: negate the marked label, then invert about the mean.

    This is the ∀-`n` counterpart of `grover_iterate_language_n2`, which only reached `n = 2`. -/
theorem grover_iterate_mcz_forall_n (hBS : BandSpan) {dim : Nat} (aenv : ArrEnv)
    (env envL : VarEnv) (fu base : Nat) (nE ancE : GExpr) (s : Nat)
    (h2 : 2 ≤ nE.eval env aenv) (hna : nE.eval env aenv ≤ ancE.eval env aenv)
    (hdim : base + ancE.eval env aenv + nE.eval env aenv < dim)
    (hs : s < 2 ^ nE.eval env aenv) (α : Nat → ℂ) :
    ∃ (M : BaseCom dim) (U : BaseUCom dim),
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL base = some M
      ∧ comUnitary M = some U
      ∧ (bandMat dim base (nE.eval env aenv)
            * (maskMat dim base (fun _ => false) (nE.eval env aenv) * uc_eval U
                * maskMat dim base (fun _ => false) (nE.eval env aenv))
            * bandMat dim base (nE.eval env aenv))
          * ((maskMat dim base (Nat.testBit s) (nE.eval env aenv) * uc_eval U
                * maskMat dim base (Nat.testBit s) (nE.eval env aenv))
              * superOf dim (Finset.range (2 ^ nE.eval env aenv)) α
                  (bandAssign base (nE.eval env aenv))
              * (maskMat dim base (Nat.testBit s) (nE.eval env aenv) * uc_eval U
                  * maskMat dim base (Nat.testBit s) (nE.eval env aenv))ᴴ)
          * (bandMat dim base (nE.eval env aenv)
              * (maskMat dim base (fun _ => false) (nE.eval env aenv) * uc_eval U
                  * maskMat dim base (fun _ => false) (nE.eval env aenv))
              * bandMat dim base (nE.eval env aenv))ᴴ
        = superOf dim (Finset.range (2 ^ nE.eval env aenv))
            (fun x => (if x = s then -(α x) else α x)
              - 2 * ((∑ y ∈ Finset.range (2 ^ nE.eval env aenv),
                  (if y = s then -(α y) else α y)) / ((2 : ℂ) ^ nE.eval env aenv)))
            (bandAssign base (nE.eval env aenv)) := by
  obtain ⟨M, U, mark, hM, hU, hact, hmark⟩ :=
    mcz_gadget_basisAct (dim := dim) aenv env envL fu base nE ancE h2 hna hdim
  have hspec := midSpecOffBandZero_of_masked_gadget (anc := ancE.eval env aenv)
    h2 hna (dim := dim) (by omega) hact hmark
  refine ⟨M, U, hM, hU, ?_⟩
  have hkey := grover_iterate_on_superOf_clean hBS dim base (nE.eval env aenv) (by omega)
    (Nat.testBit s) hact _ hspec α
  rw [hkey]
  have hsum : ∀ y ∈ Finset.range (2 ^ nE.eval env aenv),
      (if mark (maskPerm base (Nat.testBit s) (nE.eval env aenv)
          (bandAssign base (nE.eval env aenv) y)) then -(α y) else α y)
        = (if y = s then -(α y) else α y) := by
    intro y hy
    have hone := mcz_masked_marks_exactly_one (base := base) (anc := ancE.eval env aenv)
      h2 hna hmark s y hs (Finset.mem_range.mp hy)
    by_cases hyy : y = s
    · rw [if_pos (hone.mpr hyy), if_pos hyy]
    · rw [if_neg (fun hc => hyy (hone.mp hc)), if_neg hyy]
  refine superOf_congr _ _ _ _ (fun x hx => ?_)
  simp only [Finset.sum_congr rfl hsum, hsum x hx]

/-! ## §M7. NON-VACUITY CONTROLS -/

/-- CONTROL A: §M5 is inhabited at a REAL chain setting — `n = 6`, `anc = 7`, `m = 3` genuine loop
    trips.  No hypotheses beyond `dim`. -/
theorem control_midSpec_chain_nonempty {dim : Nat} (base : Nat) (hdim : base + 7 + 6 < dim) :
    ∃ D : Square dim, MidSpecOffBandZero dim base 6 D :=
  midSpecOffBandZero_forall_n base 7 6 (by omega) (by omega) (by omega)

/-- CONTROL B: the restricted spec is NOT vacuous — its `∀ g` quantifier is INHABITED, and both
    branches of the `if` are REACHED.  `bandAssign base n 0` is all-zero on the band (the `−1`
    branch) and `bandAssign base n 1` is not (the `+1` branch), at every `n ≥ 1`. -/
theorem control_midSpecOffBandZero_both_branches (base n : Nat) (hn : 1 ≤ n) :
    ((∀ w, ¬ (base ≤ w ∧ w < base + n) → bandAssign base n 0 w = false)
      ∧ (∀ i, i < n → bandAssign base n 0 (base + i) = false))
    ∧ ((∀ w, ¬ (base ≤ w ∧ w < base + n) → bandAssign base n 1 w = false)
      ∧ ¬ (∀ i, i < n → bandAssign base n 1 (base + i) = false)) := by
  refine ⟨⟨bandAssign_off_band_zero base n 0, ?_⟩, ⟨bandAssign_off_band_zero base n 1, ?_⟩⟩
  · intro i hi
    rw [bandAssign_band_bit base n 0 i hi, Nat.zero_testBit]
  · intro hcon
    have h0 := hcon 0 (by omega)
    rw [bandAssign_band_bit base n 1 0 (by omega)] at h0
    exact Bool.noConfusion h0

/-- CONTROL C: `MidSpecOffBandZero` really is STRICTLY weaker than `MidSpec` — the `mcz` body at
    `n = 3` satisfies the restricted one and PROVABLY NOT the full one.  So the restriction is
    load-bearing, not decoration. -/
theorem control_restriction_is_strict (dim : Nat) (hdim : 4 < dim) :
    MidSpecOffBandZero dim 0 3
        (maskMat dim 0 (fun _ => false) 3 * uc_eval (mczBodyU dim 0 4 0)
          * maskMat dim 0 (fun _ => false) 3)
      ∧ ¬ MidSpec dim 0 3
        (maskMat dim 0 (fun _ => false) 3 * uc_eval (mczBodyU dim 0 4 0)
          * maskMat dim 0 (fun _ => false) 3) := by
  refine ⟨midSpecOffBandZero_of_basisAct
    (BasisAct.maskedOracle dim 0 (fun _ => false) 3 (by omega)
      (mcz_body_basisAct dim 0 4 0 (by omega) (by omega))) (fun g hg => ?_),
    mcz_masked_body_is_not_a_MidSpec dim hdim⟩
  have hclean : ∀ j, j ≤ 0 → maskPerm 0 (fun _ => false) 3 g (0 + 4 + j) = false := by
    intro j hj
    simp only [maskPerm]
    rw [if_neg (fun hcon => absurd hcon.2.1 (by omega))]
    exact hg _ (fun hcon => absurd hcon.2 (by omega))
  show mczMark 0 4 0 (maskPerm 0 (fun _ => false) 3 g) = true ↔ _
  rw [mczMark_eq_conjUpto 0 4 0 (by omega) _ hclean]
  exact conjUpto_maskPerm_all_zero 0 3 (by omega) g

/-- CONTROL D: at `n = 2` the gadget takes the `CZ` arm, which uses NO ancilla — so there the FULL
    `MidSpec` is recovered, and `midSpec_two` is a special case of this lane's construction rather
    than a competing one. -/
theorem control_n2_recovers_full_midSpec (dim base : Nat) (hfit : base + 2 ≤ dim) :
    ∃ D : Square dim, MidSpec dim base 2 D :=
  midSpec_two dim base hfit

/-- ⚠ CONTROL E — **THE RESTRICTED SPEC IS NOT DISCHARGED BY DOING NOTHING.**  The identity does
    NOT satisfy `MidSpecOffBandZero` at any `base`, `n`: the all-zero band label must pick up a
    genuine `−1`.  So §M3/§M5 are not certifying a trivial obligation. -/
theorem control_midSpecOffBandZero_not_identity (dim base n : Nat) :
    ¬ MidSpecOffBandZero dim base n 1 := by
  intro h
  have hband : ∀ i, i < n → bandAssign base n 0 (base + i) = false := by
    intro i hi
    rw [bandAssign_band_bit base n 0 i hi, Nat.zero_testBit]
  have hz := h (bandAssign base n 0) (bandAssign_off_band_zero base n 0)
  rw [Matrix.one_mul, if_pos hband, neg_one_zsmul] at hz
  have h2 : (2 : ℂ) • f_to_vec dim (bandAssign base n 0) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hz]
    exact add_neg_cancel _
  rcases smul_eq_zero.mp h2 with hc | hc
  · exact absurd hc (by norm_num)
  · exact f_to_vec_ne_zero dim _ hc

/-- ★ CONTROL F: **THE CAPSTONE APPLIES AT A SETTING WHERE THE AND CHAIN REALLY RUNS.**
    `dim = 20`, `base = 0`, `n = 6`, `anc = 7`, `s = 5` ⇒ the chain arm with `m = 3` genuine loop
    trips and a six-wire conjunction.  Every hypothesis of §M6 is discharged here, so it is not
    being read only at the degenerate `n = 2` point. -/
theorem control_capstone_chain_setting (hBS : BandSpan) (α : Nat → ℂ) :
    ∃ (M : BaseCom 20) (U : BaseUCom 20),
      (elabAt groverGenv [] (0 + 9) []
          (Circ.call "mcz" [GExpr.lit 6, GExpr.lit 7] MapExpr.idM)).toBaseCom [] 20 [] 0 = some M
      ∧ comUnitary M = some U := by
  obtain ⟨M, U, hM, hU, _⟩ := grover_iterate_mcz_forall_n hBS (dim := 20) [] [] [] 0 0
    (GExpr.lit 6) (GExpr.lit 7) 5
    (by show (2 : Nat) ≤ 6; omega) (by show (6 : Nat) ≤ 7; omega)
    (by show (0 : Nat) + 7 + 6 < 20; omega) (by show (5 : Nat) < 2 ^ 6; norm_num) α
  exact ⟨M, U, hM, hU⟩

/-! ## §M8. THE GATE -/

#print axioms conjUpto_eq_true_iff
#print axioms conjUpto_band_iff
#print axioms conjUpto_maskPerm_all_zero
#print axioms midSpecOffBandZero_of_midSpec
#print axioms bandAssign_off_band_zero
#print axioms midSpecOffBandZero_of_basisAct
#print axioms mid_on_bandSpan_clean
#print axioms diffusion_from_bandSpan_clean
#print axioms diffusion_half_of_bandSpan_clean
#print axioms grover_iterate_on_superOf_clean
#print axioms mcz_gadget_basisAct
#print axioms midSpecOffBandZero_mcz
#print axioms midSpecOffBandZero_forall_n
#print axioms superOf_congr
#print axioms mcz_masked_marks_exactly_one
#print axioms grover_iterate_mcz_forall_n
#print axioms control_midSpec_chain_nonempty
#print axioms control_midSpecOffBandZero_both_branches
#print axioms midSpecOffBandZero_of_masked_gadget
#print axioms control_restriction_is_strict
#print axioms control_n2_recovers_full_midSpec
#print axioms control_midSpecOffBandZero_not_identity
#print axioms control_capstone_chain_setting

end FormalRV.Examples.Grover.Mcz

#verify_clean FormalRV.Examples.Grover.Mcz.conjUpto_eq_true_iff
#verify_clean FormalRV.Examples.Grover.Mcz.conjUpto_band_iff
#verify_clean FormalRV.Examples.Grover.Mcz.conjUpto_maskPerm_all_zero
#verify_clean FormalRV.Examples.Grover.Mcz.midSpecOffBandZero_of_midSpec
#verify_clean FormalRV.Examples.Grover.Mcz.bandAssign_off_band_zero
#verify_clean FormalRV.Examples.Grover.Mcz.midSpecOffBandZero_of_basisAct
#verify_clean FormalRV.Examples.Grover.Mcz.mid_on_bandSpan_clean
#verify_clean FormalRV.Examples.Grover.Mcz.diffusion_from_bandSpan_clean
#verify_clean FormalRV.Examples.Grover.Mcz.diffusion_half_of_bandSpan_clean
#verify_clean FormalRV.Examples.Grover.Mcz.grover_iterate_on_superOf_clean
#verify_clean FormalRV.Examples.Grover.Mcz.mcz_gadget_basisAct
#verify_clean FormalRV.Examples.Grover.Mcz.midSpecOffBandZero_of_masked_gadget
#verify_clean FormalRV.Examples.Grover.Mcz.midSpecOffBandZero_mcz
#verify_clean FormalRV.Examples.Grover.Mcz.midSpecOffBandZero_forall_n
#verify_clean FormalRV.Examples.Grover.Mcz.superOf_congr
#verify_clean FormalRV.Examples.Grover.Mcz.mcz_masked_marks_exactly_one
#verify_clean FormalRV.Examples.Grover.Mcz.grover_iterate_mcz_forall_n
#verify_clean FormalRV.Examples.Grover.Mcz.control_midSpec_chain_nonempty
#verify_clean FormalRV.Examples.Grover.Mcz.control_midSpecOffBandZero_both_branches
#verify_clean FormalRV.Examples.Grover.Mcz.control_restriction_is_strict
#verify_clean FormalRV.Examples.Grover.Mcz.control_n2_recovers_full_midSpec
#verify_clean FormalRV.Examples.Grover.Mcz.control_midSpecOffBandZero_not_identity
#verify_clean FormalRV.Examples.Grover.Mcz.control_capstone_chain_setting

/-! ## §M8.  THE VERIFIER GATE -/

#verify_clean FormalRV.Examples.Grover.Mcz.mcz_gadget_basisAct
#verify_clean FormalRV.Examples.Grover.Mcz.midSpecOffBandZero_forall_n
#verify_clean FormalRV.Examples.Grover.Mcz.grover_iterate_mcz_forall_n
#verify_clean FormalRV.Examples.Grover.Mcz.mcz_masked_body_is_not_a_MidSpec
#verify_clean FormalRV.Examples.Grover.Mcz.control_restriction_is_strict
#verify_clean FormalRV.Examples.Grover.Mcz.control_n2_recovers_full_midSpec
#verify_clean FormalRV.Examples.Grover.Mcz.diffusion_half_of_bandSpan_clean
#verify_clean FormalRV.Examples.Grover.Mcz.grover_iterate_on_superOf_clean
