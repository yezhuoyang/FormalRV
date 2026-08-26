import FormalRV.Audit.Gidney2025.ResourceProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding

noncomputable def tCtx : Ctx :=
  { gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
      (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) with
    vars := (gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
              (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).vars ++
            [ ("gradBase", ((0:Nat):ℂ)), ("expBase", ((12:Nat):ℂ)), ("dlogBase", ((16:Nat):ℂ))
            , ("accBase", ((85:Nat):ℂ)), ("resBase", ((163:Nat):ℂ)), ("helpBase", ((217:Nat):ℂ))
            , ("addrBase", ((271:Nat):ℂ)), ("ppBase", ((279:Nat):ℂ)), ("top", ((295:Nat):ℂ))
            , ("cb", ((34939:Nat):ℂ)), ("recBase", ((34949:Nat):ℂ))
            , ("recTop", ((35007:Nat):ℂ)), ("ehLogD", ((3:Nat):ℂ)) ] }

@[simp] theorem v_cl : tCtx.lookupVar "cl" = ((17:Nat):ℂ) := rfl
@[simp] theorem v_D  : tCtx.lookupVar "D"  = ((21:Nat):ℂ) := rfl
@[simp] theorem v_m  : tCtx.lookupVar "m"  = ((4:Nat):ℂ)  := rfl

example : SProp'.holds gDefs 64 tCtx (SProp'.cmp CmpOp.le (SExpr.lit 2) (SExpr.var "cl")) := by
  norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, toI]

example : SProp'.holds gDefs 64 tCtx
    (SProp'.cmp CmpOp.lt (SExpr.var "m")
      (SExpr.pow (SExpr.lit 2) (SExpr.sub (SExpr.var "D") (SExpr.var "cl")))) := by
  norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, toI]

theorem mtruncDefn :
    gDefs.find? (fun p => p.1 == "Mtrunc")
      = some ("Mtrunc", { params := ["nMod", "tSh"], second := [],
                          body := SExpr.fdiv (SExpr.var "nMod")
                                    (SExpr.pow (SExpr.lit 2) (SExpr.var "tSh")) }) := rfl

example : SExpr.evalF gDefs 64 tCtx
    (SExpr.app "Mtrunc" [SExpr.lit 765770679491, SExpr.lit 20]) = ((730295:Nat):ℂ) := by
  norm_num [SExpr.evalF, mtruncDefn, Ctx.lookupVar, toI, toN]

end FormalRV.Audit.Gidney2025.ResourceProof
