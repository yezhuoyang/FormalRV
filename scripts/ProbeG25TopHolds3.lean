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

@[simp] theorem tv_dim : tCtx.lookupVar "dim" = ((35007:Nat):ℂ) := rfl
@[simp] theorem tv_m : tCtx.lookupVar "m" = ((4:Nat):ℂ) := rfl
@[simp] theorem tv_maskBits : tCtx.lookupVar "maskBits" = ((1:Nat):ℂ) := rfl
@[simp] theorem tv_P : tCtx.lookupVar "P" = ((2:Nat):ℂ) := rfl
@[simp] theorem tv_W1 : tCtx.lookupVar "W1" = ((2:Nat):ℂ) := rfl
@[simp] theorem tv_w1 : tCtx.lookupVar "w1" = ((2:Nat):ℂ) := rfl
@[simp] theorem tv_D : tCtx.lookupVar "D" = ((21:Nat):ℂ) := rfl
@[simp] theorem tv_cl : tCtx.lookupVar "cl" = ((17:Nat):ℂ) := rfl
@[simp] theorem tv_w3 : tCtx.lookupVar "w3" = ((2:Nat):ℂ) := rfl
@[simp] theorem tv_W3a : tCtx.lookupVar "W3a" = ((9:Nat):ℂ) := rfl
@[simp] theorem tv_W3b : tCtx.lookupVar "W3b" = ((8:Nat):ℂ) := rfl
@[simp] theorem tv_ell : tCtx.lookupVar "ell" = ((16:Nat):ℂ) := rfl
@[simp] theorem tv_w4 : tCtx.lookupVar "w4" = ((2:Nat):ℂ) := rfl
@[simp] theorem tv_W4 : tCtx.lookupVar "W4" = ((9:Nat):ℂ) := rfl
@[simp] theorem tv_f : tCtx.lookupVar "f" = ((24:Nat):ℂ) := rfl
@[simp] theorem tv_trunc : tCtx.lookupVar "trunc" = ((14000000:Nat):ℂ) := rfl
@[simp] theorem tv_primeStride : tCtx.lookupVar "primeStride" = ((8192:Nat):ℂ) := rfl
@[simp] theorem tv_offL1 : tCtx.lookupVar "offL1" = ((0:Nat):ℂ) := rfl
@[simp] theorem tv_offL3a : tCtx.lookupVar "offL3a" = ((1024:Nat):ℂ) := rfl
@[simp] theorem tv_offL3b : tCtx.lookupVar "offL3b" = ((2048:Nat):ℂ) := rfl
@[simp] theorem tv_offL3c : tCtx.lookupVar "offL3c" = ((3072:Nat):ℂ) := rfl
@[simp] theorem tv_offL4 : tCtx.lookupVar "offL4" = ((4096:Nat):ℂ) := rfl
@[simp] theorem tv_mx : tCtx.lookupVar "mx" = ((3:Nat):ℂ) := rfl
@[simp] theorem tv_my : tCtx.lookupVar "my" = ((1:Nat):ℂ) := rfl
@[simp] theorem tv_gradBits : tCtx.lookupVar "gradBits" = ((4:Nat):ℂ) := rfl
@[simp] theorem tv_gradBase : tCtx.lookupVar "gradBase" = ((0:Nat):ℂ) := rfl
@[simp] theorem tv_expBase : tCtx.lookupVar "expBase" = ((12:Nat):ℂ) := rfl
@[simp] theorem tv_dlogBase : tCtx.lookupVar "dlogBase" = ((16:Nat):ℂ) := rfl
@[simp] theorem tv_accBase : tCtx.lookupVar "accBase" = ((85:Nat):ℂ) := rfl
@[simp] theorem tv_resBase : tCtx.lookupVar "resBase" = ((163:Nat):ℂ) := rfl
@[simp] theorem tv_helpBase : tCtx.lookupVar "helpBase" = ((217:Nat):ℂ) := rfl
@[simp] theorem tv_addrBase : tCtx.lookupVar "addrBase" = ((271:Nat):ℂ) := rfl
@[simp] theorem tv_ppBase : tCtx.lookupVar "ppBase" = ((279:Nat):ℂ) := rfl
@[simp] theorem tv_top : tCtx.lookupVar "top" = ((295:Nat):ℂ) := rfl
@[simp] theorem tv_cb : tCtx.lookupVar "cb" = ((34939:Nat):ℂ) := rfl
@[simp] theorem tv_recBase : tCtx.lookupVar "recBase" = ((34949:Nat):ℂ) := rfl
@[simp] theorem tv_recTop : tCtx.lookupVar "recTop" = ((35007:Nat):ℂ) := rfl
@[simp] theorem tv_ehLogD : tCtx.lookupVar "ehLogD" = ((3:Nat):ℂ) := rfl
-- does the anonymous constructor see through gTopReq.requires?
example : SProp'.holds gDefs 64 tCtx gTopReq.requires := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [SProp'.holds, CmpOp.rel, SExpr.evalF, toI]

end FormalRV.Audit.Gidney2025.ResourceProof
