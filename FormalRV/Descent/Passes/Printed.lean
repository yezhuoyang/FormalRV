import FormalRV.Descent.Passes.Kernel
import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm
import FormalRV.QParamPPM.CanonExprs

/-!
# From the compiled term to the printed artifact

A `.qppm` file is not the compiler's term: the printer spells every index through the verified
normaliser (`GExpr.canonOrSelf`) and the reader returns one flat `App` chain (`railNorm`).  `printed`
is that view of a term, and this module proves it claims exactly the resources the term claims — so
the allocation theorem transfers from `compile`'s output to the parsed artifact itself
(`printed_no_reuse`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (railNorm measNorm normApp leavesOf)

/-- What the artifact holds for a compiled term: canonical indices, a flat `App` chain. -/
def printed (p : QParamPPMAST) : QParamPPMAST := railNorm (p.mapExprs GExpr.canonOrSelf)

/-! ## Value-preserving index rewriting preserves claims -/

theorem gpred_mapExprs_eval {f : GExpr → GExpr}
    (hf : ∀ (e : GExpr) (env : VarEnv) (aenv : ArrEnv), (f e).eval env aenv = e.eval env aenv)
    (p : GPred) (env : VarEnv) (aenv : ArrEnv) :
    (FormalRV.QParamPPM.GPred.mapExprs f p).eval env aenv = p.eval env aenv := by
  cases p <;> simp [FormalRV.QParamPPM.GPred.mapExprs, GPred.eval, hf]

theorem claims_mapExprs {f : GExpr → GExpr}
    (hf : ∀ (e : GExpr) (env : VarEnv) (aenv : ArrEnv), (f e).eval env aenv = e.eval env aenv)
    (ρ : Res) (aenv : ArrEnv) :
    ∀ (p : QParamPPMAST) (env : VarEnv), claims ρ aenv (p.mapExprs f) env = claims ρ aenv p env := by
  intro p
  induction p with
  | app a b iha ihb => intro env; simp [QParamPPMAST.mapExprs, claims, iha, ihb]
  | cond c b ih => intro env; simp [QParamPPMAST.mapExprs, claims, ih]
  | condNot c b ih => intro env; simp [QParamPPMAST.mapExprs, claims, ih]
  | embed o b ih => intro env; simp [QParamPPMAST.mapExprs, claims, ih]
  | ite p x y ihx ihy =>
      intro env
      simp [QParamPPMAST.mapExprs, claims, ihx, ihy, gpred_mapExprs_eval hf]
  | forRange v lo hi b ih => intro env; simp [QParamPPMAST.mapExprs, claims, ih, hf]
  | forRangeH v lo hi b ih => intro env; simp [QParamPPMAST.mapExprs, claims, ih, hf]
  | forRangeDown v hi b ih => intro env; simp [QParamPPMAST.mapExprs, claims, ih, hf]
  | prepMagic sp d => intro env; simp [QParamPPMAST.mapExprs, claims, hf]
  | measP P d => intro env; simp [QParamPPMAST.mapExprs, claims, CSite.mapExprs, hf]
  | parityC v n s q d => intro env; simp [QParamPPMAST.mapExprs, claims, CSite.mapExprs, hf]
  | prepAutoCcz d => intro env; simp [QParamPPMAST.mapExprs, claims, hf]
  | gate g => intro env; cases g <;> simp [QParamPPMAST.mapExprs, claims]
  | _ => intro env; simp [QParamPPMAST.mapExprs, claims]

/-! ## Re-association and the reader's measurement spelling preserve claims -/

theorem claims_measNorm (ρ : Res) (aenv : ArrEnv) :
    ∀ (p : QParamPPMAST) (env : VarEnv), claims ρ aenv (measNorm p) env = claims ρ aenv p env := by
  intro p
  induction p with
  | meas q c => intro env; simp [measNorm, claims]
  | app a b iha ihb => intro env; simp [measNorm, claims, iha, ihb]
  | cond c b ih => intro env; simp [measNorm, claims, ih]
  | condNot c b ih => intro env; simp [measNorm, claims, ih]
  | embed o b ih => intro env; simp [measNorm, claims, ih]
  | ite p x y ihx ihy => intro env; simp [measNorm, claims, ihx, ihy]
  | forRange v lo hi b ih => intro env; simp [measNorm, claims, ih]
  | forRangeH v lo hi b ih => intro env; simp [measNorm, claims, ih]
  | forRangeDown v hi b ih => intro env; simp [measNorm, claims, ih]
  | _ => intro env; rfl

theorem claims_leavesOf (ρ : Res) (aenv : ArrEnv) :
    ∀ (p : QParamPPMAST) (env : VarEnv),
      (leavesOf p).flatMap (fun x => claims ρ aenv x env) = claims ρ aenv p env := by
  intro p
  induction p with
  | app a b iha ihb => intro env; simp [leavesOf, claims, List.flatMap_append, iha, ihb]
  | nop => intro env; simp [leavesOf, claims]
  | cond c b ih => intro env; simp [leavesOf, claims, claims_seqAll, ih]
  | condNot c b ih => intro env; simp [leavesOf, claims, claims_seqAll, ih]
  | embed o b ih => intro env; simp [leavesOf, claims, claims_seqAll, ih]
  | ite p x y ihx ihy => intro env; simp [leavesOf, claims, claims_seqAll, ihx, ihy]
  | forRange v lo hi b ih => intro env; simp [leavesOf, claims, claims_seqAll, ih]
  | forRangeH v lo hi b ih => intro env; simp [leavesOf, claims, claims_seqAll, ih]
  | forRangeDown v hi b ih => intro env; simp [leavesOf, claims, claims_seqAll, ih]
  | _ => intro env; simp [leavesOf]

theorem claims_railNorm (ρ : Res) (aenv : ArrEnv) (p : QParamPPMAST) (env : VarEnv) :
    claims ρ aenv (railNorm p) env = claims ρ aenv p env := by
  simp only [railNorm, normApp, claims_seqAll, claims_leavesOf, claims_measNorm]

/-- ★ **The printed artifact claims what the compiled term claims.** -/
theorem claims_printed (ρ : Res) (aenv : ArrEnv) (p : QParamPPMAST) (env : VarEnv) :
    claims ρ aenv (printed p) env = claims ρ aenv p env := by
  rw [printed, claims_railNorm,
    claims_mapExprs (fun e env aenv => GExpr.canonOrSelf_eval env aenv e)]

/-- ★★ **An artifact body that is the printed compilation of a source body reuses no resource**:
in every execution no ancilla site is prepared twice and no outcome record is written twice. -/
theorem printed_no_reuse {c : Circ} {T : QParamPPMAST} (h : (compileK c).map printed = some T)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv T env).Nodup := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨T₀, h₀, rfl⟩ := h
  rw [claims_printed]
  exact compile_no_reuse ((compileK_eq c) ▸ h₀) ρ aenv env

/-! ## A whole gadget environment -/

/-- The pass chain over every gadget of a source file, as the artifact prints them. -/
def compileGadgets : GadgetEnv → Option (List PPMGadget)
  | [] => some []
  | g :: gs =>
      match compileK g.body, compileGadgets gs with
      | some T, some ts => some (⟨g.name, g.params, printed T⟩ :: ts)
      | _, _ => none

/-- Every compiled gadget is the printed compilation of a source gadget of the same name. -/
theorem compileGadgets_mem : ∀ {gs : GadgetEnv} {ts : List PPMGadget},
    compileGadgets gs = some ts → ∀ t ∈ ts,
      ∃ g ∈ gs, g.name = t.name ∧ g.params = t.params ∧ (compileK g.body).map printed = some t.body
  | [], ts, h, t, ht => by
      simp only [compileGadgets, Option.some.injEq] at h
      subst h
      simp at ht
  | g :: gs, ts, h, t, ht => by
      simp only [compileGadgets] at h
      cases hT : compileK g.body with
      | none => simp [hT] at h
      | some T =>
        cases hts : compileGadgets gs with
        | none => simp [hT, hts] at h
        | some ts' =>
          simp only [hT, hts, Option.some.injEq] at h
          subst h
          rcases List.mem_cons.1 ht with rfl | ht'
          · exact ⟨g, List.mem_cons_self .., rfl, rfl, by simp [hT]⟩
          · obtain ⟨g', hg', h1, h2, h3⟩ := compileGadgets_mem hts t ht'
            exact ⟨g', List.mem_cons_of_mem _ hg', h1, h2, h3⟩

/-- ★ **No gadget of an artifact that is the compilation of its source reuses a resource.** -/
theorem compileGadgets_no_reuse {gs : GadgetEnv} {ts : List PPMGadget}
    (h : compileGadgets gs = some ts) (t : PPMGadget) (ht : t ∈ ts)
    (ρ : Res) (aenv : ArrEnv) (env : VarEnv) : (claims ρ aenv t.body env).Nodup := by
  obtain ⟨g, -, -, -, hg⟩ := compileGadgets_mem h t ht
  exact printed_no_reuse hg ρ aenv env

end FormalRV.Descent.Passes
