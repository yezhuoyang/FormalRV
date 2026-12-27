import FormalRV.Compile.Target.TargetComposition

/-!
# Zero resource offsets

Zero resource offsets preserve evaluated operands and canonical protocol validity. This module proves this for
bands, factors, targets, surgery parents and logical-index bounds (`band`, `factor`, `target`, `parent`,
`logical`) and for protocol validity (`valid`). Syntax may still contain explicit additions by zero. Merged
blocks must have names distinct from the logical resource family so that extraction addresses are not treated
as its ports.
-/

namespace FormalRV.Compile.ZeroFrame

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal

theorem band (env : Environment) (b : Band) :
    (offsetBand 0 b).at env = b.at env := by
  simp only [offsetBand_at, Nat.zero_add]

theorem factor (env : Environment) (family : String) (f : LFactor) :
    groundFactor env (({} : CallFrame).factor family f) = groundFactor env f := by
  unfold CallFrame.factor
  split <;> simp [groundFactor, Environment.eval, nexpr_eval]

theorem target (env : Environment) (family : String) (fs : LTarget) :
    groundTarget env (({} : CallFrame).target family fs) = groundTarget env fs := by
  simp only [groundTarget, CallFrame.target, List.map_map, Function.comp_def, factor]

theorem parent (env : Environment) (family : String) (fs : LTarget) :
    parents env (({} : CallFrame).target family fs) = parents env fs := by
  unfold parents
  apply congrArg List.eraseDups
  simp only [CallFrame.target, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro f _
  have eq := factor env family f
  exact congrArg (fun x : GroundFactor ↦ (x.1, x.2.1)) eq

theorem logical (env : Environment) (family : String) (fs : LTarget) (k : Nat) :
    (∀ f ∈ ({} : CallFrame).target family fs, env.eval f.logical < k) ↔
      ∀ f ∈ fs, env.eval f.logical < k := by
  have same (f : LFactor) : (({} : CallFrame).factor family f).logical = f.logical := by
    unfold CallFrame.factor
    split <;> rfl
  simp only [CallFrame.target, List.forall_mem_map, same]

theorem valid (env : Environment) (family : String) (p : Protocol) (code : CodeBlock)
    (decls : List (String × String × Nat)) (name : p.merged.mname ≠ family)
    (checked : p.Valid code decls env) :
    (({} : CallFrame).protocol family p).Valid code decls env := by
  rcases checked with ⟨hk, hd, hn, ht, ha, hm, hc, hr, he, hp, hb, hpr, hpb, hprd,
    hor, hob, hord, hs, hy, hcomm, hlog, hdata, hcheck, hout, hsyn, hanc, hrec, hsy⟩
  simp only [Protocol.Valid, CallFrame.protocol]
  refine ⟨hk, hd, ?_, ?_, congrArg (offsetBand 0) ha, congrArg (offsetBand 0) hm,
    congrArg (offsetBand 0) hc, hr, ?_, ?_, ?_, hpr, ?_, hprd, hor, ?_, hord,
    hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [CallFrame.target] using! hn
  · simpa [CallFrame.target] using! ht
  · simp [he, CallFrame.address, name]
  · simp [hp]
  · simpa [CallFrame.target] using! hb
  · simpa [hpr, CallFrame.classical] using! congrArg (offsetBand 0) hpb
  · simpa [hor, CallFrame.classical] using! congrArg (offsetBand 0) hob
  · exact congrArg (({} : CallFrame).target family) hy
  · simpa only [target] using! hcomm
  · exact (logical env family p.target code.k).mpr hlog
  · simpa [offsetBand, Environment.eval, nexpr_eval] using! hdata
  · simpa [offsetBand, Environment.eval, nexpr_eval] using! hcheck
  · simpa [offsetBand, Environment.eval, nexpr_eval] using! hout
  · simpa [parent, offsetBand, Environment.eval, nexpr_eval] using! hsyn
  · obtain ⟨pa, member, width, disj₁, disj₂, disj₃, fresh⟩ := hanc
    refine ⟨offsetBand 0 pa, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Option.mem_def] using! congrArg (Option.map (offsetBand 0)) member
    · simpa [parent, offsetBand, Environment.eval, nexpr_eval] using! width
    · simpa only [band] using! disj₁
    · simpa only [band] using! disj₂
    · simpa only [band] using! disj₃
    · simpa only [band] using! fresh
  · simpa only [band] using! hrec
  · simpa only [band] using! hsy

#verify_clean band
#verify_clean factor
#verify_clean target
#verify_clean parent
#verify_clean logical
#verify_clean valid

end FormalRV.Compile.ZeroFrame
