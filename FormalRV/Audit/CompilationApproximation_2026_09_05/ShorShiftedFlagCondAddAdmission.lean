import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMaskedAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedFlagMasked.certificate ShorShiftedAdder.called

theorem physical_admission (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hv : "b" ∉ value.freeVars [])
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars []) (hsk : "k" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 248 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 744 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (called value dim D R M cmap off site record hv hsb hsk).packet.conditions env := by
  let s := (ShorShiftedFlagMasked.exitScope site).next
  let r := (ShorShiftedFlagMasked.exitRecords cmap record).base
  let t := (ShorShiftedAdder.finalScope s).next
  let u := (ShorShiftedAdder.finalRecords dim D R M cmap off r).base
  have sb : "b" ∉ s.freeVars [] := ShorShiftedFlagMasked.scope_free "b" site (by decide) hsb
  have sk : "k" ∉ s.freeVars [] := ShorShiftedFlagMasked.scope_free "k" site (by decide) hsk
  have rb : "b" ∉ r.freeVars [] :=
    ShorShiftedFlagMasked.record_free "b" cmap record (by decide) hrb
  have rk : "k" ∉ r.freeVars [] :=
    ShorShiftedFlagMasked.record_free "k" cmap record (by decide) hrk
  have tb : "b" ∉ t.freeVars [] := ShorShiftedAdder.final_scope_free "b" s (by decide) sb
  have ub : "b" ∉ u.freeVars [] :=
    ShorShiftedAdder.final_record_free "b" dim D R M cmap off r (by decide) rb
  have es : s.eval env [] = site.eval env [] + 21 * (GExpr.var "bits").eval env [] :=
    ShorShiftedFlagMasked.scope_eval site env
  have er : r.eval env [] = record.eval env [] + 63 * (GExpr.var "bits").eval env [] :=
    ShorShiftedFlagMasked.record_eval cmap record env
  have et : t.eval env [] = s.eval env [] + 206 * (GExpr.var "bits").eval env [] :=
    ShorShiftedAdder.final_scope_eval s env
  have eu : u.eval env [] = r.eval env [] + 618 * (GExpr.var "bits").eval env [] :=
    ShorShiftedAdder.final_record_eval dim D R M cmap off r env
  have hf := ShorShiftedFlagMasked.physical_admission value dim D R M cmap off site record env
    hv hob hsb hrb hdata (by omega) (by omega) hfit
  have hm := ShorShiftedAdder.physical_admission dim D R M cmap off s r env
    hok sk rk hdata (by omega) (by omega) hfit
  have hl := ShorShiftedFlagMasked.physical_admission value dim D R M cmap off t u env
    hv hob tb ub hdata (by omega) (by omega) hfit
  have fi := ShorShiftedFlagMasked.intervals value dim D R M cmap off site record hv hsb env
  have mi := ShorShiftedAdder.intervals dim D R M cmap off s r sk env
  have li := ShorShiftedFlagMasked.intervals value dim D R M cmap off t u hv tb env
  have binders : gadget.body.loopBinders = [] := by qppm_kernel_rfl
  have capture : SourceScopedSubstitution.avoidsCheck
      (gadget.params.zip (args value)) gadget.body = true := by
    simp [SourceScopedSubstitution.avoidsCheck, binders]
  unfold called
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    capture, by qppm_kernel_rfl, by decide, ?_⟩
  change (first value dim D R M cmap off site record hv hsb).packet.conditions env ∧
    ((second dim D R M cmap off site record hsk).packet.conditions env ∧
      (third value dim D R M cmap off site record hv hsb).packet.conditions env ∧
      (second dim D R M cmap off site record hsk).packet.hi env =
        (third value dim D R M cmap off site record hv hsb).packet.lo env) ∧
    (first value dim D R M cmap off site record hv hsb).packet.hi env =
      (second dim D R M cmap off site record hsk).packet.lo env
  refine ⟨hf, ⟨hm, hl, ?_⟩, ?_⟩
  · change (ShorShiftedAdder.called dim D R M cmap off s r sk).packet.hi env =
      (ShorShiftedFlagMasked.certificate value dim D R M cmap off t u hv tb).packet.lo env
    rw [mi.2, li.1]
    omega
  · change (ShorShiftedFlagMasked.certificate value dim D R M cmap
      off site record hv hsb).packet.hi env =
        (ShorShiftedAdder.called dim D R M cmap off s r sk).packet.lo env
    rw [fi.2, mi.1]
    omega

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
