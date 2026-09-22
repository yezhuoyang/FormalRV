/-
  FormalRV.Audit.Gidney2025.Semantic.LookupTableCircuit —
  ★★★★★★ **STEP 6 OF `lookupPP`: THE ANF TABLE LOOP AS A CIRCUIT, LOWERED FROM THE PARSE.**

  `LookupTableLoop.lean` proves what the middle stage of `lookupPP` DOES to a basis function.
  This file supplies the two arrows that make that a statement about the artifact:

      the parse  --elabAt-->  ground `Circ`  --toBaseCom-->  `tblAllCom`     (§4)
      `tblAllCom` on a basis state  =  `tblAll`'s basis function             (§3)

  The body is
      for 0 <= S < 2^a:
        for 0 <= jOut < W:
          if (Tanf[tOff + S] >> jOut) % 2 = 1:
            CX(ppBase+S, posBase + posStride*jOut)

  and the guard reads an ARRAY parameter, so `elab_ite` decides it during elaboration: the cell is
  either one `CX` or `skip`, never a runtime branch.  ⚠ That is why `aenv` cannot be `[]` here, as
  it was for `powerProduct` and `powerProductRelease` — `Tanf` is the table.
-/
import FormalRV.Audit.Gidney2025.Semantic.PPReleaseLowering

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.TableLoop

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisRail (pureOf c_eval_cx_pure toBaseCom_unrollAsc)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_CX)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.Gidney2025.PPRelease (actFold pure_loop)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §2b.  `actFold` IS THE ACTION FOLD `LookupTableLoop` IS STATED OVER. -/

theorem actFold_eq_foldl (act : Nat → BasisFn → BasisFn) :
    ∀ (m : Nat) (f : BasisFn), actFold act m f = (List.range m).foldl (fun g i => act i g) f := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro f
      show act m (actFold act m f) = _
      rw [ih f, List.range_succ, List.foldl_append]
      rfl

/-! ## §3.  THE CIRCUIT, AND WHAT IT DOES TO A BASIS STATE. -/

/-- one inner trip `(S, j)`, as a command: the compile-time guard has already fired. -/
noncomputable def tblInnerCom (dim : Nat) (tanf : Nat → Nat)
    (tOff ppBase posBase posStride S j : Nat) : BaseCom dim :=
  if tblBit tanf tOff S j
  then Com.embedU (BaseUCom.CNOT (ppBase + S) (posBase + posStride * j))
  else Com.cskip

noncomputable def tblOuterCom (dim : Nat) (tanf : Nat → Nat)
    (tOff ppBase posBase posStride W S : Nat) : BaseCom dim :=
  (List.range W).foldl
    (fun acc j => Com.useq acc (tblInnerCom dim tanf tOff ppBase posBase posStride S j)) Com.cskip

noncomputable def tblAllCom (dim : Nat) (tanf : Nat → Nat)
    (tOff ppBase posBase posStride W A : Nat) : BaseCom dim :=
  (List.range A).foldl
    (fun acc S => Com.useq acc (tblOuterCom dim tanf tOff ppBase posBase posStride W S)) Com.cskip

/-- ★ one cell acts as `tblInner`.  ⚠ the `CX` needs its two wires DISTINCT and in range, and both
come from the block's own `requires` (`posBase + posStride*W <= addrBase <= ppBase`). -/
theorem tblInnerCom_pure (dim : Nat) (tanf : Nat → Nat) (tOff ppBase posBase posStride S j : Nat)
    (hc : ppBase + S < dim) (ht : posBase + posStride * j < dim)
    (hne : ppBase + S ≠ posBase + posStride * j) (g : BasisFn) :
    c_eval (tblInnerCom dim tanf tOff ppBase posBase posStride S j) (pureOf dim g)
      = pureOf dim (tblInner tanf tOff ppBase posBase posStride S j g) := by
  unfold tblInnerCom tblInner
  by_cases h : tblBit tanf tOff S j
  · rw [if_pos h, if_pos h]
    exact c_eval_cx_pure dim (ppBase + S) (posBase + posStride * j) hc ht hne g
  · rw [if_neg h, if_neg h]; rfl

/-- ★★ one outer trip acts as `tblOuter`. -/
theorem tblOuterCom_pure (dim : Nat) (tanf : Nat → Nat) (tOff ppBase posBase posStride W S : Nat)
    (hstride : 0 < posStride) (hsep : posBase + posStride * W ≤ ppBase) (hpp : ppBase + S < dim)
    (g : BasisFn) :
    c_eval (tblOuterCom dim tanf tOff ppBase posBase posStride W S) (pureOf dim g)
      = pureOf dim (tblOuter tanf tOff ppBase posBase posStride W S g) := by
  have hcell : ∀ j, j < W → ∀ f : BasisFn,
      c_eval (tblInnerCom dim tanf tOff ppBase posBase posStride S j) (pureOf dim f)
        = pureOf dim (tblInner tanf tOff ppBase posBase posStride S j f) := by
    intro j hj f
    have hlt : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
    exact tblInnerCom_pure dim tanf tOff ppBase posBase posStride S j hpp (by omega) (by omega) f
  have h := pure_loop (dim := dim) _ _ W hcell g
  rw [tblOuterCom, h, actFold_eq_foldl]
  rfl

/-- ★★★ …and the whole loop acts as `tblAll` — the map `LookupTableLoop` computes. -/
theorem tblAllCom_pure (dim : Nat) (tanf : Nat → Nat) (tOff ppBase posBase posStride W A : Nat)
    (hstride : 0 < posStride) (hsep : posBase + posStride * W ≤ ppBase) (hpp : ppBase + A ≤ dim)
    (g : BasisFn) :
    c_eval (tblAllCom dim tanf tOff ppBase posBase posStride W A) (pureOf dim g)
      = pureOf dim (tblAll tanf tOff ppBase posBase posStride W A g) := by
  have hcell : ∀ S, S < A → ∀ f : BasisFn,
      c_eval (tblOuterCom dim tanf tOff ppBase posBase posStride W S) (pureOf dim f)
        = pureOf dim (tblOuter tanf tOff ppBase posBase posStride W S f) := by
    intro S hS f
    exact tblOuterCom_pure dim tanf tOff ppBase posBase posStride W S hstride hsep (by omega) f
  have h := pure_loop (dim := dim) _ _ A hcell g
  rw [tblAllCom, h, actFold_eq_foldl]
  rfl


/-! ## §4.  THE LOWERING — the table loop as `70_Gidney2025.prog` writes it. -/

/-- the parsed inner cell, verbatim.  ⚠ `Tanf` is an ARRAY NAME, not a variable: `substE` never
touches it, so it stays literal even after the call is inlined. -/
def tblCellCirc (pbE poE psE toE : GExpr) : Circ :=
  Circ.ite
    (GPred.testBit (GExpr.idx "Tanf" (toE.add (GExpr.var "S"))) (GExpr.var "jOut"))
    (Circ.CX (pbE.add (GExpr.var "S")) (poE.add (psE.mul (GExpr.var "jOut"))))
    Circ.skip

def tblInnerCirc (WE pbE poE psE toE : GExpr) : Circ :=
  Circ.forRange "jOut" (GExpr.lit 0) WE (tblCellCirc pbE poE psE toE)

def tblLoopCirc (aE WE pbE poE psE toE : GExpr) : Circ :=
  Circ.forRange "S" (GExpr.lit 0) ((GExpr.lit 2).pow aE) (tblInnerCirc WE pbE poE psE toE)

/-- ★★★★★ **THE CELL LOWERS** — and the compile-time branch is DECIDED here, by `elab_ite`, from
the array environment.  `tblBit` is exactly that decision. -/
theorem tbl_cell_lower (dim tOff ppBase posBase posStride S j gf : Nat) (pbE poE psE toE : GExpr) (aenv : ArrEnv)
    (eenv venv : VarEnv)
    (hto : toE.eval eenv aenv = tOff)
    (hpb : pbE.eval eenv aenv = ppBase)
    (hpo : poE.eval eenv aenv = posBase)
    (hps : psE.eval eenv aenv = posStride)
    (hS : (GExpr.var "S").eval eenv aenv = S)
    (hj : (GExpr.var "jOut").eval eenv aenv = j) :
    (elabAt gGadgets aenv (gf + 2) eenv (tblCellCirc pbE poE psE toE)).toBaseCom aenv dim venv 0
      = some (tblInnerCom dim (arrAt aenv "Tanf") tOff ppBase posBase posStride S j) := by
  have hguard : (GPred.testBit
        (GExpr.idx "Tanf" (toE.add (GExpr.var "S"))) (GExpr.var "jOut")).eval
        eenv aenv = Nat.testBit (arrAt aenv "Tanf" (tOff + S)) j := by
    show Nat.testBit (arrAt aenv "Tanf"
        (toE.eval eenv aenv + (GExpr.var "S").eval eenv aenv))
        ((GExpr.var "jOut").eval eenv aenv) = _
    rw [hto, hS, hj]
  rw [tblCellCirc, FormalRV.QParam.elab_ite, hguard, tblInnerCom, tblBit_eq_testBit]
  by_cases h : Nat.testBit (arrAt aenv "Tanf" (tOff + S)) j
  · rw [if_pos h, if_pos h, FormalRV.QParam.elab_CX]
    have h1 : (pbE.add (GExpr.var "S")).eval eenv aenv = ppBase + S := by
      show pbE.eval eenv aenv + (GExpr.var "S").eval eenv aenv = _
      rw [hpb, hS]
    have h2 : (poE.add (psE.mul (GExpr.var "jOut"))).eval
        eenv aenv = posBase + posStride * j := by
      show poE.eval eenv aenv
          + psE.eval eenv aenv * (GExpr.var "jOut").eval eenv aenv = _
      rw [hpo, hps, hj]
    rw [h1, h2]
    exact toBaseCom_CX aenv dim venv _ _
  · rw [if_neg h, if_neg h]; rfl

/-- ★★★★★ **THE INNER LOOP LOWERS TO `tblOuterCom`.** -/
theorem tbl_inner_lower (dim tOff ppBase posBase posStride W S gf : Nat) (WE pbE poE psE toE : GExpr) (aenv : ArrEnv)
    (eenv venv : VarEnv)
    (hW : WE.eval eenv aenv = W)
    (hto : ∀ x : Nat, toE.eval (("jOut", x) :: eenv) aenv = tOff)
    (hpb : ∀ x : Nat, pbE.eval (("jOut", x) :: eenv) aenv = ppBase)
    (hpo : ∀ x : Nat, poE.eval (("jOut", x) :: eenv) aenv = posBase)
    (hps : ∀ x : Nat, psE.eval (("jOut", x) :: eenv) aenv = posStride)
    (hSv : ∀ x : Nat, (GExpr.var "S").eval (("jOut", x) :: eenv) aenv = S) :
    (elabAt gGadgets aenv (gf + 3) eenv (tblInnerCirc WE pbE poE psE toE)).toBaseCom aenv dim venv 0
      = some (tblOuterCom dim (arrAt aenv "Tanf") tOff ppBase posBase posStride W S) := by
  rw [tblInnerCirc, FormalRV.QParam.elab_forRange]
  have hcnt : WE.eval eenv aenv - (GExpr.lit 0).eval eenv aenv = W := by
    show WE.eval eenv aenv - 0 = _
    rw [hW]; omega
  have hlo : (GExpr.lit 0).eval eenv aenv = 0 := rfl
  rw [hcnt, hlo]
  show _ = some ((List.range W).foldl
    (fun acc j => Com.useq acc
      (tblInnerCom dim (arrAt aenv "Tanf") tOff ppBase posBase posStride S j)) Com.cskip)
  refine toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun j => ?_) W
  exact tbl_cell_lower dim tOff ppBase posBase posStride S j gf pbE poE psE toE aenv (("jOut", 0 + j) :: eenv) venv
    (hto (0 + j)) (hpb (0 + j)) (hpo (0 + j)) (hps (0 + j)) (hSv (0 + j))
    (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])

/-- ★★★★★★ **THE WHOLE TABLE LOOP LOWERS TO `tblAllCom`** — the command §3 evaluates. -/
theorem tbl_loop_lower (dim a tOff ppBase posBase posStride W gf : Nat) (aE WE pbE poE psE toE : GExpr) (aenv : ArrEnv)
    (env venv : VarEnv)
    (ha : aE.eval env aenv = a)
    (hW : ∀ x : Nat, WE.eval (("S", x) :: env) aenv = W)
    (hto : ∀ x y : Nat, toE.eval (("jOut", y) :: ("S", x) :: env) aenv = tOff)
    (hpb : ∀ x y : Nat, pbE.eval (("jOut", y) :: ("S", x) :: env) aenv = ppBase)
    (hpo : ∀ x y : Nat, poE.eval (("jOut", y) :: ("S", x) :: env) aenv = posBase)
    (hps : ∀ x y : Nat,
      psE.eval (("jOut", y) :: ("S", x) :: env) aenv = posStride) :
    (elabAt gGadgets aenv (gf + 4) env (tblLoopCirc aE WE pbE poE psE toE)).toBaseCom aenv dim venv 0
      = some (tblAllCom dim (arrAt aenv "Tanf") tOff ppBase posBase posStride W (2 ^ a)) := by
  rw [tblLoopCirc, FormalRV.QParam.elab_forRange]
  have hcnt : ((GExpr.lit 2).pow aE).eval env aenv - (GExpr.lit 0).eval env aenv
      = 2 ^ a := by
    show 2 ^ (aE.eval env aenv) - 0 = _
    rw [ha, Nat.sub_zero]
  have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hcnt, hlo]
  show _ = some ((List.range (2 ^ a)).foldl
    (fun acc S => Com.useq acc
      (tblOuterCom dim (arrAt aenv "Tanf") tOff ppBase posBase posStride W S)) Com.cskip)
  refine toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun S => ?_) (2 ^ a)
  exact tbl_inner_lower dim tOff ppBase posBase posStride W S gf WE pbE poE psE toE aenv (("S", 0 + S) :: env) venv
    (hW (0 + S)) (fun x => hto (0 + S) x) (fun x => hpb (0 + S) x) (fun x => hpo (0 + S) x)
    (fun x => hps (0 + S) x) (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])

#verify_clean FormalRV.Audit.Gidney2025.TableLoop.actFold_eq_foldl
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tblInnerCom_pure
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tblOuterCom_pure
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tblAllCom_pure
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tbl_cell_lower
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tbl_inner_lower
#verify_clean FormalRV.Audit.Gidney2025.TableLoop.tbl_loop_lower

end FormalRV.Audit.Gidney2025.TableLoop
