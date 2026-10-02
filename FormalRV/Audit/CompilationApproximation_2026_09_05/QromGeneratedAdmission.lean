import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAccess
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthPublicLayout
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAncillas
import FormalRV.QParamSpecPPM.ClosedProductionAccessAdmission

/-! Instantiate the compiler's existing resource interface from all-depth local proofs.
Only explicit capacity arithmetic remains at this boundary. Quantum drafts and their
semantic conditions are still required; resource admission never substitutes for them. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromGeneratedAdmission

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ClosedProductionFrontend ClosedQromData QromTargetParameters QromAllDepthAllocation
open ProductionDraft ContextualAllocation RegionComposition Junk

variable {ctx : ProductionDraft.Context} {d sf : Nat} {p : Parameters} {src : Circ}

theorem records (g : Generated ctx sf src [lookup_target]
    (.call lookup_target.name p.args MapExpr.idM))
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf)
    (hm : closedE ctx.mb = true) (env : VarEnv)
    (hpub : p.cb.1.eval env ctx.ae + (2^d-1) ≤ ctx.mb.eval env ctx.ae)
    (hpriv : ctx.mb.eval env ctx.ae + slots d (p.width.1.eval [] []) ≤ ctx.M) :
    RecordInputs g env (p.cb.1.eval env ctx.ae) := by
  obtain ⟨cert⟩ := QromAllDepthRecords.constructed ctx d p hn hf
  have he : cert.target = g.target :=
    Option.some.inj (cert.target.realized.symm.trans g.target.realized)
  have hp := QromAllDepthPublicLayout.for_stage ctx d p hn hf g.target env ctx.ae
  constructor
  · have hl := cert.layout (.add ctx.mb (.lit 0)) (by simp [closedE, hm])
    simpa only [he] using hl
  · exact hp.2
  · simpa only [hp.1] using hpub
  · have hw := FreshRecordConsumption.from_zero _ _ _ _ _ _ _ cert.allocation env ctx.ae
    rw [cert.private_width, he] at hw
    simpa only [← hw] using hpriv

theorem access (g : Generated ctx sf src [lookup_target]
    (.call lookup_target.name p.args MapExpr.idM))
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf) (env : VarEnv) :
    AccessSummary.Verified g.target.out env ctx.ae :=
  QromTargetInduction.stage_property ctx d p hn hf _
    (fun out next h ↦ QromAllDepthAccess.certificate [lookup_target] (by simp) d ctx.tf p hn
      (.lit 0) [] rfl hf out next h env ctx.ae) g.target

theorem handles (cert : QromAllDepthRecords.Certificate ctx d p)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf)
    (env : VarEnv) (ae : ArrEnv) (choose : List Nat → Bool) :
    ∀ event ∈ AccessSummary.trace choose env ae cert.target.out,
      let h := AccessCapacity.handleOf event
      (h.1 = .anc → h.2 < QromAllDepthScoping.sites d (p.width.1.eval [] [])) ∧
      (h.1 = .c → p.cb.1.eval env ae ≤ h.2 ∧ h.2 < p.cb.1.eval env ae + (2^d-1)) := by
  refine AccessHandleSupport.verified_support (QromAllDepthAccess.for_stage cert hn hf env ae)
    (fun h ↦ (h.1 = .anc → h.2 < QromAllDepthScoping.sites d (p.width.1.eval [] [])) ∧
      (h.1 = .c → p.cb.1.eval env ae ≤ h.2 ∧ h.2 < p.cb.1.eval env ae + (2^d-1))) ?_ choose
  intro r x hx
  cases r with
  | anc =>
      have h := (QromAllDepthAncillas.for_stage cert hn hf env ae).2 x hx
      simpa using h.2
  | m => simp
  | c => simpa using (cert.public_records env ae).2 x hx

theorem source_spec (g : Generated ctx sf src [lookup_target]
    (.call lookup_target.name p.args MapExpr.idM))
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf)
    (hm : closedE ctx.mb = true) (env : VarEnv)
    (hpub : p.cb.1.eval env ctx.ae + (2^d-1) ≤ ctx.mb.eval env ctx.ae)
    (hpriv : ctx.mb.eval env ctx.ae + slots d (p.width.1.eval [] []) ≤ ctx.M)
    (hquantum : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp) :
    ∃ S actual : BaseCom ctx.dim, ∃ c : Circ,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy [lookup_target] ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env (.call lookup_target.name p.args MapExpr.idM) = some actual ∧
      toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some c ∧
      c.toBaseCom ctx.ae ctx.dim env 0 = some actual ∧
      (CircuitRecordSSA.writes env ctx.ae c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes env ctx.ae c, r < ctx.M) ∧
      (∀ choose, AccessSummary.Safe [] (AccessSummary.trace choose env ctx.ae g.target.out)) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual :=
  g.approximate_source_with_access env hquantum (p.cb.1.eval env ctx.ae)
    (records g hn hf hm env hpub hpriv) (access g hn hf env)
    de F sc source compiler continuity hs hi

#verify_clean records
#verify_clean access
#verify_clean handles
#verify_clean source_spec

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromGeneratedAdmission
