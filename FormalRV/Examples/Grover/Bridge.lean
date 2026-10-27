import FormalRV.Examples.Grover.Diffusion
import FormalRV.Verifier.ProofGate

/-!
# Circuit-to-matrix bridge for one Grover iterate

This module connects the lowering of the Grover program's loop body `groverOracle ⨾ groverDiffusion` to the
matrices L1 reasons about. `LowersTo` states that a circuit lowers measurement-free through `Circ.toBaseCom`
and that `comUnitary` extracts from it a unitary with a given `uc_eval`; it is proved for cells, bands
(`UBand`, `bandMat_eq_UBand`, `maskMat_eq_UBand`), the oracle and the diffusion. The main result
`grover_iterate_lowering_is_the_L1_matrix_product` shows, with no hypothesis on the matrices, that the
iterate's extracted unitary is L1's product of the Hadamard band, the X masks and the `mcz` gadget's own sign
flips; `grover_iterate_lowering_is_the_L1_product` derives L1's amplitude law for the program's own channel
from `BandSpan`, and the controls pin the iterate to `FormalRV.QParamSpec.Programs.grover` by `rfl`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisTransport

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc comUnitary_useq)
open FormalRV.Shor.ProgramAdapters.SignedBasis
  (comUnitary c_eval_of_comUnitary comUnitary_embedU comUnitary_cskip)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1 (bandMat bandAssign)
open FormalRV.Examples.Grover.Spec (groverGenv groverOracle_defines)
open FormalRV.Examples.Grover.Spec.L1
open FormalRV.Examples.Grover.Mcz
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Grover.Bridge


/-! ## §1. `LowersTo` — the packaged bridge fact -/

/-- The composite matrix of a LEFT-NESTED band of `n` cells (cell `k` runs `k`-th). -/
noncomputable def UBand {dim : Nat} (M : Nat → Square dim) : Nat → Square dim
  | 0 => 1
  | k + 1 => M k * UBand M k

/-- "`c` lowers, measurement-free, and the SHIPPED `comUnitary` extracts a unitary whose
    `uc_eval` is the matrix `A`."  Nothing new: `toBaseCom` and `comUnitary` are both shipped. -/
def LowersTo {dim : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (c : Circ)
    (A : Square dim) : Prop :=
  ∃ (C : BaseCom dim) (u : BaseUCom dim),
    c.toBaseCom aenv dim envL off = some C ∧ comUnitary C = some u ∧ uc_eval u = A

theorem lowersTo_skip {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (envL : VarEnv) (off : Nat) :
    LowersTo aenv envL off Circ.skip (1 : Square dim) :=
  ⟨Com.cskip, BaseUCom.SKIP, rfl, rfl, uc_eval_SKIP_eq_one hd⟩

theorem lowersTo_seq {dim : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {a b : Circ}
    {A B : Square dim} (ha : LowersTo aenv envL off a A) (hb : LowersTo aenv envL off b B) :
    LowersTo aenv envL off (a ⨾ b) (B * A) := by
  obtain ⟨Ca, ua, hCa, hua, hA⟩ := ha
  obtain ⟨Cb, ub, hCb, hub, hB⟩ := hb
  exact ⟨Com.useq Ca Cb, UCom.seq ua ub, FormalRV.QParamSpec.lower_seq_eq aenv hCa hCb,
    comUnitary_useq hua hub, by rw [uc_eval_seq, hA, hB]⟩

theorem lowersTo_congr {dim : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {c : Circ}
    {A B : Square dim} (h : LowersTo aenv envL off c A) (hAB : A = B) :
    LowersTo aenv envL off c B := by rw [← hAB]; exact h

theorem lowersTo_band {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (envL : VarEnv) (off : Nat)
    (g : Nat → Circ) (M : Nat → Square dim) (hcell : ∀ k, LowersTo aenv envL off (g k) (M k)) :
    ∀ n, LowersTo aenv envL off (unrollAsc g n) (UBand M n) := by
  intro n
  induction n with
  | zero => exact lowersTo_skip hd aenv envL off
  | succ k ih =>
      rw [FormalRV.QParam.unrollAsc_succ]
      exact lowersTo_seq ih (hcell k)

/-! ## §2. `bandMat` and `maskMat` ARE `UBand`s of gate matrices -/

theorem bandMat_eq_UBand (dim base : Nat) :
    ∀ n, bandMat dim base n
      = UBand (fun k => uc_eval (BaseUCom.H (base + k) : BaseUCom dim)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      show pad_u dim (base + k) hMatrix * bandMat dim base k
        = uc_eval (BaseUCom.H (base + k) : BaseUCom dim) * UBand _ k
      rw [ih, FormalRV.QParam.Ex1.uc_eval_H_eq_pad]

theorem maskMat_eq_UBand (dim base : Nat) (p : Nat → Bool) :
    ∀ n, maskMat dim base p n
      = UBand (fun k => if p k then (1 : Square dim)
                        else uc_eval (BaseUCom.X (base + k) : BaseUCom dim)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      show (if p k then (1 : Square dim)
            else uc_eval (BaseUCom.X (base + k) : BaseUCom dim)) * maskMat dim base p k
        = (if p k then (1 : Square dim)
            else uc_eval (BaseUCom.X (base + k) : BaseUCom dim)) * UBand _ k
      rw [ih]

/-! ## §3. THE CELLS -/

theorem lowersTo_Hcell {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off k : Nat) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (f + 1) (("i", 0 + k) :: env) (Circ.H (GExpr.var "i")))
      (uc_eval (BaseUCom.H (off + k) : BaseUCom dim)) := by
  rw [FormalRV.QParam.elab_H, FormalRV.QParam.Ex1.eval_var_cons_self]
  refine ⟨_, _, rfl, comUnitary_embedU _, ?_⟩
  show uc_eval (BaseUCom.H (off + (0 + k)) : BaseUCom dim) = _
  rw [Nat.zero_add]

theorem lowersTo_Xcell {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off k : Nat) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (f + 1) (("i", 0 + k) :: env) (Circ.X (GExpr.var "i")))
      (uc_eval (BaseUCom.X (off + k) : BaseUCom dim)) := by
  rw [FormalRV.QParam.elab_X, FormalRV.QParam.Ex1.eval_var_cons_self]
  refine ⟨_, _, rfl, comUnitary_embedU _, ?_⟩
  show uc_eval (BaseUCom.X (off + (0 + k)) : BaseUCom dim) = _
  rw [Nat.zero_add]

theorem lowersTo_maskCell {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (f off k : Nat) (sE : GExpr) (s : Nat) (hsE : sE.eval (("i", 0 + k) :: env) aenv = s) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (f + 2) (("i", 0 + k) :: env)
        (Circ.ite (GPred.testBit sE (GExpr.var "i")) Circ.skip (Circ.X (GExpr.var "i"))))
      (if Nat.testBit s k then (1 : Square dim)
       else uc_eval (BaseUCom.X (off + k) : BaseUCom dim)) := by
  have hp : (GPred.testBit sE (GExpr.var "i")).eval (("i", 0 + k) :: env) aenv
      = Nat.testBit s k := by
    show Nat.testBit (sE.eval (("i", 0 + k) :: env) aenv)
        ((GExpr.var "i").eval (("i", 0 + k) :: env) aenv) = _
    rw [hsE, FormalRV.QParam.Ex1.eval_var_cons_self, Nat.zero_add]
  rw [FormalRV.QParam.elab_ite, hp]
  by_cases hb : Nat.testBit s k
  · rw [if_pos hb, if_pos hb, FormalRV.QParam.elab_skip]
    exact lowersTo_skip hd aenv envL off
  · rw [if_neg hb, if_neg hb]
    exact lowersTo_Xcell aenv env envL f off k

/-! ## §4. THE THREE BANDS OF THE PROGRAM -/

theorem lowersTo_hBand {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (f off : Nat) (nE : GExpr) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (GExpr.var "i"))))
      (bandMat dim off (nE.eval env aenv)) := by
  rw [FormalRV.QParam.elab_forRange]
  show LowersTo aenv envL off
    (unrollAsc (fun k => elabAt groverGenv aenv (f + 1) (("i", 0 + k) :: env)
      (Circ.H (GExpr.var "i"))) (nE.eval env aenv - 0)) _
  rw [Nat.sub_zero, bandMat_eq_UBand]
  exact lowersTo_band hd aenv envL off _ _ (fun k => lowersTo_Hcell aenv env envL f off k) _

theorem lowersTo_xBand {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (f off : Nat) (nE : GExpr) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (f + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (GExpr.var "i"))))
      (maskMat dim off (fun _ => false) (nE.eval env aenv)) := by
  rw [FormalRV.QParam.elab_forRange]
  show LowersTo aenv envL off
    (unrollAsc (fun k => elabAt groverGenv aenv (f + 1) (("i", 0 + k) :: env)
      (Circ.X (GExpr.var "i"))) (nE.eval env aenv - 0)) _
  rw [Nat.sub_zero, maskMat_eq_UBand]
  refine lowersTo_band hd aenv envL off _ _ (fun k => ?_) _
  show LowersTo aenv envL off _ (uc_eval (BaseUCom.X (off + k) : BaseUCom dim))
  exact lowersTo_Xcell aenv env envL f off k

theorem lowersTo_xMaskBand {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (f off : Nat) (nE sE : GExpr) (s : Nat)
    (hsE : ∀ m : Nat, sE.eval (("i", m) :: env) aenv = s) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (f + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (GExpr.var "i")) Circ.skip (Circ.X (GExpr.var "i")))))
      (maskMat dim off (Nat.testBit s) (nE.eval env aenv)) := by
  rw [FormalRV.QParam.elab_forRange]
  show LowersTo aenv envL off
    (unrollAsc (fun k => elabAt groverGenv aenv (f + 2) (("i", 0 + k) :: env)
      (Circ.ite (GPred.testBit sE (GExpr.var "i")) Circ.skip (Circ.X (GExpr.var "i"))))
      (nE.eval env aenv - 0)) _
  rw [Nat.sub_zero, maskMat_eq_UBand]
  exact lowersTo_band hd aenv envL off _ _
    (fun k => lowersTo_maskCell hd aenv env envL f off k sE s (hsE (0 + k))) _

/-! ## §5. THE ORACLE AND THE DIFFUSION, ASSEMBLED FROM THE PROGRAM'S OWN LOWERING -/

theorem lowersTo_groverOracle {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (fu off : Nat) (nE sE ancE : GExpr) (V : Square dim)
    (hmcz : LowersTo aenv envL off
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)) V) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (fu + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM))
      (maskMat dim off (Nat.testBit (sE.eval env aenv)) (nE.eval env aenv) * V
        * maskMat dim off (Nat.testBit (sE.eval env aenv)) (nE.eval env aenv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show LowersTo aenv envL off (elabAt groverGenv aenv (fu + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) _
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (fu + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show LowersTo aenv envL off (elabAt groverGenv aenv (fu + 9 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i"))))) _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  have hm1 := lowersTo_xMaskBand (dim := dim) hd aenv env envL (fu + 7) off
    (.lit (nE.eval env aenv)) (.lit (sE.eval env aenv)) (sE.eval env aenv) (fun _ => rfl)
  have hm2 := lowersTo_xMaskBand (dim := dim) hd aenv env envL (fu + 6) off
    (.lit (nE.eval env aenv)) (.lit (sE.eval env aenv)) (sE.eval env aenv) (fun _ => rfl)
  exact lowersTo_seq hm1 (lowersTo_seq hmcz hm2)

theorem lowersTo_groverDiffusion {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (fu off : Nat) (V : Square dim)
    (hmcz : LowersTo aenv envL off
      (elabAt groverGenv aenv (fu + 10) env
        (Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM)) V) :
    LowersTo (dim := dim) aenv envL off
      (elabAt groverGenv aenv (fu + 13) env FormalRV.QParamSpec.Programs.groverDiffusion)
      (bandMat dim off ((GExpr.var "n").eval env aenv)
        * (maskMat dim off (fun _ => false) ((GExpr.var "n").eval env aenv) * V
            * maskMat dim off (fun _ => false) ((GExpr.var "n").eval env aenv))
        * bandMat dim off ((GExpr.var "n").eval env aenv)) := by
  show LowersTo aenv envL off (elabAt groverGenv aenv (fu + 9 + 1 + 1 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))) _
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  have hH1 := lowersTo_hBand (dim := dim) hd aenv env envL (fu + 10) off (.var "n")
  have hX1 := lowersTo_xBand (dim := dim) hd aenv env envL (fu + 9) off (.var "n")
  have hX2 := lowersTo_xBand (dim := dim) hd aenv env envL (fu + 7) off (.var "n")
  have hH2 := lowersTo_hBand (dim := dim) hd aenv env envL (fu + 7) off (.var "n")
  refine lowersTo_congr
    (lowersTo_seq hH1 (lowersTo_seq hX1 (lowersTo_seq hmcz (lowersTo_seq hX2 hH2)))) ?_
  simp only [Matrix.mul_assoc]

/-! ## §6. ONE GROVER ITERATE: THE PROGRAM'S LOWERING **IS** THE L1 MATRIX PRODUCT

§6.1 is the BRIDGE and it is UNCONDITIONAL — no `BandSpan`, no `hD`, no `hDmid` hypothesis:
every matrix in the product is extracted from `Circ.toBaseCom`'s own output by the shipped
`comUnitary`.  §6.2 is the L1 CONSEQUENCE and inherits L1's one residual, `BandSpan`. -/

/-- **§6.1 — THE THIRD, UNCLAIMED GAP OF `GroverIterate.lean`, CLOSED.**
    `GroverIterate.lean` §6 residual 3: "nothing here says the PROGRAM's lowering IS these
    matrices."  This says exactly that, with NO hypothesis about the matrices:

    * the program's OWN loop body `groverOracle ⨾ groverDiffusion` lowers to a measurement-free
      `BaseCom C`, and the shipped `comUnitary` extracts `U` from it;
    * `uc_eval U` **is** L1's product `(bandMat · (X-mask · Dmcz · X-mask) · bandMat) ·
      (X-mask_s · Dorc · X-mask_s)`, where `Dorc` and `Dmcz` are the `mcz` gadget's own
      extracted unitaries;
    * `Dorc` is L1's `hD` (a diagonal sign flip whose mark is the SINGLETON `s`) and the masked
      `Dmcz` is L1's `hDmid` (`MidSpecOffBandZero`).

    ∀ `dim`, ∀ `aenv`/`env`/`envL`, ∀ fuel offset, ∀ `base`, ∀ `n ≥ 2`, ∀ `s < 2^n`, ∀ `anc ≥ n`. -/
theorem grover_iterate_lowering_is_the_L1_matrix_product
    {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (fu base n s anc : Nat)
    (hn : (GExpr.var "n").eval env aenv = n)
    (hs : (GExpr.var "s").eval env aenv = s)
    (hanc : (GExpr.var "anc").eval env aenv = anc)
    (h2 : 2 ≤ n) (hna : n ≤ anc) (hdim : base + anc + n < dim) (hsn : s < 2 ^ n) :
    ∃ (C : BaseCom dim) (U : BaseUCom dim) (Dorc Dmcz : Square dim),
      -- (1) the ITERATE — the program's own loop body — lowers, measurement-free
      (elabAt groverGenv aenv (fu + 14) env
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom aenv dim envL base = some C
      ∧ comUnitary C = some U
      -- (2) `Dorc` / `Dmcz` are the `mcz` GADGET's own extracted unitaries: L1's `hD` / `hDmid`
      ∧ (∃ mark : (Nat → Bool) → Bool, BasisAct dim Dorc (signFlip mark) id
          ∧ ∀ x : Nat, x < 2 ^ n →
              (mark (maskPerm base (Nat.testBit s) n (bandAssign base n x)) = true ↔ x = s))
      ∧ MidSpecOffBandZero dim base n
          (maskMat dim base (fun _ => false) n * Dmcz * maskMat dim base (fun _ => false) n)
      -- (3) THE BRIDGE: the lowering's composite unitary IS L1's matrix product
      ∧ uc_eval U
          = (bandMat dim base n
              * (maskMat dim base (fun _ => false) n * Dmcz
                  * maskMat dim base (fun _ => false) n)
              * bandMat dim base n)
            * (maskMat dim base (Nat.testBit s) n * Dorc
                * maskMat dim base (Nat.testBit s) n) := by
  obtain ⟨Mo, Uo, marko, hMo, hUo, hacto, hmarko⟩ :=
    mcz_gadget_basisAct (dim := dim) aenv env envL (fu + 1) base
      (GExpr.lit n) (GExpr.lit anc) h2 hna (by exact hdim)
  obtain ⟨Mm, Um, markm, hMm, hUm, hactm, hmarkm⟩ :=
    mcz_gadget_basisAct (dim := dim) aenv env envL (fu + 1) base
      (GExpr.var "n") (GExpr.var "anc") (by rw [hn]; exact h2) (by rw [hn, hanc]; exact hna)
      (by rw [hn, hanc]; exact hdim)
  rw [hn, hanc] at hmarkm
  have hspec : MidSpecOffBandZero dim base n
      (maskMat dim base (fun _ => false) n * uc_eval Um
        * maskMat dim base (fun _ => false) n) :=
    midSpecOffBandZero_of_masked_gadget (dim := dim) (base := base) (anc := anc) (n := n)
      h2 hna (by omega) hactm hmarkm
  have hOrc := lowersTo_groverOracle (dim := dim) hd aenv env envL (fu + 1) base
    (GExpr.var "n") (GExpr.var "s") (GExpr.var "anc") (uc_eval Uo)
    (by rw [hn, hanc]; exact ⟨Mo, Uo, hMo, hUo, rfl⟩)
  have hDif := lowersTo_groverDiffusion (dim := dim) hd aenv env envL fu base (uc_eval Um)
    ⟨Mm, Um, hMm, hUm, rfl⟩
  rw [hn, hs] at hOrc
  rw [hn] at hDif
  have hIter : LowersTo (dim := dim) aenv envL base
      (elabAt groverGenv aenv (fu + 13 + 1) env
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))
      ((bandMat dim base n
          * (maskMat dim base (fun _ => false) n * uc_eval Um
              * maskMat dim base (fun _ => false) n)
          * bandMat dim base n)
        * (maskMat dim base (Nat.testBit s) n * uc_eval Uo
            * maskMat dim base (Nat.testBit s) n)) := by
    rw [FormalRV.QParam.elab_seq]
    exact lowersTo_seq hOrc hDif
  obtain ⟨C, U, hC, hU, hUval⟩ := hIter
  exact ⟨C, U, uc_eval Uo, uc_eval Um, hC, hU, ⟨marko, hacto, fun x hx =>
    mcz_masked_marks_exactly_one (base := base) (anc := anc) (n := n) h2 hna
      (fun g hg => hmarko g hg) s x hsn hx⟩, hspec, hUval⟩

/-- **§6.2 — AND THEREFORE THE PROGRAM'S OWN CHANNEL OBEYS L1's AMPLITUDE LAW.**
    Conditional on `BandSpan` — L1's residual #1, unchanged and not touched here. -/
theorem grover_iterate_lowering_is_the_L1_product
    (hBS : BandSpan) {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (fu base n s anc : Nat)
    (hn : (GExpr.var "n").eval env aenv = n)
    (hs : (GExpr.var "s").eval env aenv = s)
    (hanc : (GExpr.var "anc").eval env aenv = anc)
    (h2 : 2 ≤ n) (hna : n ≤ anc) (hdim : base + anc + n < dim) (hsn : s < 2 ^ n)
    (α : Nat → ℂ) :
    ∃ (C : BaseCom dim) (U : BaseUCom dim) (Dorc Dmcz : Square dim),
      -- (1) the ITERATE — the program's own loop body — lowers, measurement-free
      (elabAt groverGenv aenv (fu + 14) env
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom aenv dim envL base = some C
      ∧ comUnitary C = some U
      -- (2) `Dorc` / `Dmcz` are the `mcz` GADGET's own extracted unitaries, and each is a
      --     diagonal sign flip — L1's `hD` / `hDmid` inputs
      ∧ (∃ mark : (Nat → Bool) → Bool, BasisAct dim Dorc (signFlip mark) id
          ∧ ∀ x : Nat, x < 2 ^ n →
              (mark (maskPerm base (Nat.testBit s) n (bandAssign base n x)) = true ↔ x = s))
      ∧ MidSpecOffBandZero dim base n
          (maskMat dim base (fun _ => false) n * Dmcz * maskMat dim base (fun _ => false) n)
      -- (3) THE BRIDGE: the lowering's composite unitary IS L1's matrix product
      ∧ uc_eval U
          = (bandMat dim base n
              * (maskMat dim base (fun _ => false) n * Dmcz
                  * maskMat dim base (fun _ => false) n)
              * bandMat dim base n)
            * (maskMat dim base (Nat.testBit s) n * Dorc
                * maskMat dim base (Nat.testBit s) n)
      -- (4) …and therefore the PROGRAM's `c_eval` obeys L1's amplitude law on `superOf`
      ∧ c_eval C (superOf dim (Finset.range (2 ^ n)) α (bandAssign base n))
          = superOf dim (Finset.range (2 ^ n))
              (fun x => (if x = s then -(α x) else α x)
                - 2 * ((∑ y ∈ Finset.range (2 ^ n), (if y = s then -(α y) else α y))
                    / ((2 : ℂ) ^ n)))
              (bandAssign base n) := by
  obtain ⟨C, U, Dorc, Dmcz, hC, hU, ⟨mark, hact, hone⟩, hspec, hUval⟩ :=
    grover_iterate_lowering_is_the_L1_matrix_product (dim := dim) hd aenv env envL
      fu base n s anc hn hs hanc h2 hna hdim hsn
  refine ⟨C, U, Dorc, Dmcz, hC, hU, ⟨mark, hact, hone⟩, hspec, hUval, ?_⟩
  have hkey := grover_iterate_on_superOf_clean hBS dim base n (by omega) (Nat.testBit s)
    hact _ hspec α
  rw [c_eval_of_comUnitary hd C U hU, hUval]
  have hconj : ∀ (A B : Square dim) (ρ : Square dim),
      (A * B) * ρ * (A * B)ᴴ = A * (B * ρ * Bᴴ) * Aᴴ := by
    intro A B ρ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hconj, hkey]
  have hsum : ∀ y ∈ Finset.range (2 ^ n),
      (if mark (maskPerm base (Nat.testBit s) n (bandAssign base n y)) then -(α y) else α y)
        = (if y = s then -(α y) else α y) := by
    intro y hy
    by_cases hyy : y = s
    · rw [if_pos ((hone y (Finset.mem_range.mp hy)).mpr hyy), if_pos hyy]
    · rw [if_neg (fun hc => hyy ((hone y (Finset.mem_range.mp hy)).mp hc)), if_neg hyy]
  refine superOf_congr _ _ _ _ (fun x hx => ?_)
  simp only [Finset.sum_congr rfl hsum, hsum x hx]

/-! ## §7. CONTROLS -/

/-- CONTROL 1 — **THE OBJECT IS THE PROGRAM'S OWN LOOP BODY.**  `rfl` against the PARSED
    `FormalRV.QParamSpec.Programs.grover`, so the term §6 is about is not a lookalike written here.

    **THE READOUT CELL IS `Circ.mzInto`, NOT `Circ.mzRecord`, AND ITS SLOT IS `(rec+n)+i`.**
    The tail band is `Circ.mzInto i ((rec+n)+i)` = `measure i ((rec+n)+i) ⨾ cif ((rec+n)+i) (X i)`
    — the measurement writes the RECORD slot directly, so the `CX` copy `Circ.mzRecord` needed is
    gone; and the slot is `(rec+n)+i` because under the 0-based private-record convention a
    program's surface slot `c[j]` is record wire `qubits + j`, with `grover` declaring `q: rec+n`.
    This control is `rfl`, so it is exactly what changed on the `.prog` side; §6 is untouched by
    either change because §6 is about the ITERATE (`groverOracle ⨾ groverDiffusion`), which
    contains no measurement and is therefore the same term before and after. -/
theorem control_iterate_is_the_program_loop_body :
    FormalRV.QParamSpec.Programs.grover
      = (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "t" (.lit 0) (.var "k")
              (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
                ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i")
                (((GExpr.var "rec").add (.var "n")).add (.var "i")))) := rfl

/-- CONTROL 2 — **NOT REFUSAL-SATISFIABLE, AND NOT ONLY AT `n = 2`.**  `dim = 20`, `base = 0`,
    `n = 6`, `anc = 7`, `s = 5`: the `mcz` takes its AND-CHAIN arm with `m = 3` genuine trips, the
    iterate really lowers, and the amplitude law is the conclusion. -/
theorem control_iterate_at_a_chain_setting (hBS : BandSpan) (α : Nat → ℂ) :
    ∃ C : BaseCom 20,
      (elabAt groverGenv [] 14 [("n", 6), ("s", 5), ("anc", 7)]
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom [] 20 [] 0 = some C
      ∧ c_eval C (superOf 20 (Finset.range (2 ^ 6)) α (bandAssign 0 6))
          = superOf 20 (Finset.range (2 ^ 6))
              (fun x => (if x = 5 then -(α x) else α x)
                - 2 * ((∑ y ∈ Finset.range (2 ^ 6), (if y = 5 then -(α y) else α y))
                    / ((2 : ℂ) ^ 6)))
              (bandAssign 0 6) := by
  obtain ⟨C, U, Dorc, Dmcz, hC, _, _, _, _, hval⟩ :=
    grover_iterate_lowering_is_the_L1_product hBS (dim := 20) (by omega) []
      [("n", 6), ("s", 5), ("anc", 7)] [] 0 0 6 5 7 rfl rfl rfl
      (by omega) (by omega) (by omega) (by norm_num) α
  exact ⟨C, hC, hval⟩

/-! ## §8. THE GATE -/

#print axioms UBand
#print axioms lowersTo_band
#print axioms bandMat_eq_UBand
#print axioms maskMat_eq_UBand
#print axioms lowersTo_hBand
#print axioms lowersTo_xBand
#print axioms lowersTo_xMaskBand
#print axioms lowersTo_groverOracle
#print axioms lowersTo_groverDiffusion
#print axioms grover_iterate_lowering_is_the_L1_matrix_product
#print axioms grover_iterate_lowering_is_the_L1_product
#print axioms control_iterate_is_the_program_loop_body
#print axioms control_iterate_at_a_chain_setting

end FormalRV.Examples.Grover.Bridge