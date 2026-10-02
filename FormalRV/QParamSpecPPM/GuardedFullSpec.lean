import FormalRV.QParamSpecPPM.ResolvedFullSpec
import FormalRV.QParamSpecPPM.GuardedProductionReviewed

/-! Full quantum/classical source assertions transported by the actual guarded producer.
Classical equations may name the guards themselves: computational-basis projectors commute
even on overlapping wires. Only their support below the retained-data boundary is required. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedFullSpec

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.Junk

theorem band_commutes_guard (dim r : Nat) (hr : r < dim) (ws : List Nat)
    (bits : Nat → Bool) (b : Bool) :
    bandProj dim ws bits * BaseUCom.proj r dim b =
      BaseUCom.proj r dim b * bandProj dim ws bits := by
  rw [bandProj_eq_padBand, padBand_eq_prod]
  apply Commute.list_prod_left
  intro P hP
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hP
  exact ClassicalRead.projectors_commute dim r p.1 b (bits p.2) hr

theorem band_idempotent (dim : Nat) (ws : List Nat) (bits : Nat → Bool)
    (hw : ∀ w ∈ ws, w < dim) :
    IsIdempotentElem (bandProj dim ws bits) := by
  rw [bandProj_eq_padBand, padBand_eq_prod]
  apply prod_idem
  · intro P hP
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hP
    exact BaseUCom.proj_mul_proj p.1 dim (bits p.2)
  · apply List.pairwise_of_forall_mem_list
    intro P hP Q hQ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hQ
    exact (ClassicalRead.projectors_commute dim p.1 q.1 (bits p.2) (bits q.2)
      (hw p.1 (List.fst_mem_of_mem_zipIdx hp))).symm

noncomputable def Support (de : DefEnv) (fuel : Nat) (c : Ctx) (D : Nat)
    (post : Assertion) : Prop := ∀ p ∈ post.creg, ∀ w ∈ p.1.wires de fuel c, w < D

theorem classical_preserved {dim D M lo hi : Nat} {guards : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hs : Support de fuel c D post) (σ : DensityMat dim)
    (hc : ResolvedFullSpec.CregSupport de fuel c dim post σ) :
    ResolvedFullSpec.CregSupport de fuel c dim post (J σ) := by
  have sandwich (p : Band × SExpr) (hp : p ∈ post.creg) :
      let P := bandProj dim (p.1.wires de fuel c)
        (fun j ↦ Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j)
      P * J σ * P.conjTranspose = J σ := by
    have hlocal := region.resource_local (bandProj dim (p.1.wires de fuel c)
      (fun j ↦ Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j)) ?_ ?_ σ
    · simpa only [hc.1 p hp, hc.2 p hp] using hlocal
    · intro r hr
      rw [bandProj_eq_padBand]
      apply PostconditionLocality.padBand_commutesAt
      intro hm
      have := hs p hp r hm
      omega
    · intro r hr b
      exact band_commutes_guard dim r ((region.guards_lt r hr).trans region.dimension) _ _ b
  have idem (p : Band × SExpr) (hp : p ∈ post.creg) :=
    band_idempotent dim (p.1.wires de fuel c)
      (fun j ↦ Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j)
      (fun w hw ↦ (hs p hp w hw).trans region.dimension)
  constructor
  · intro p hp
    let P := bandProj dim (p.1.wires de fuel c)
      (fun j ↦ Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j)
    have hP : P * P = P := idem p hp
    change P * J σ = J σ
    calc
      P * J σ = P * (P * J σ * P.conjTranspose) := congrArg (P * ·) (sandwich p hp).symm
      _ = (P * P) * J σ * P.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = J σ := by rw [hP]; exact sandwich p hp
  · intro p hp
    let P := bandProj dim (p.1.wires de fuel c)
      (fun j ↦ Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j)
    have hP : P.conjTranspose * P.conjTranspose = P.conjTranspose := by
      simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (idem p hp)
    change J σ * P.conjTranspose = J σ
    calc
      J σ * P.conjTranspose = (P * J σ * P.conjTranspose) * P.conjTranspose :=
        congrArg (· * P.conjTranspose) (sandwich p hp).symm
      _ = P * J σ * (P.conjTranspose * P.conjTranspose) := by simp only [Matrix.mul_assoc]
      _ = J σ := by rw [hP]; exact sandwich p hp

noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (D : Nat) : Prop :=
  underBinders de fuel source.binders c fun c' ↦ match source.assumes, source.ensures with
    | some _, some post => Support de fuel c' D post
    | _, _ => False

theorem conditions {dim D M lo hi : Nat} {guards : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (h : Inputs de fuel c source D) :
    ResolvedFullSpec.ClassicalConditions de fuel c dim source (fun _ ↦ J) := by
  unfold Inputs at h
  unfold ResolvedFullSpec.ClassicalConditions
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ h
  intro c' hc
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at hc ⊢
  exact classical_preserved region de fuel c' _ hc

theorem compiled_source {ctx : Context} {sf : Nat} {src : Circ}
    {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (g : GuardedProductionFrontend.Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      ResolvedFullSpec.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp)
    (hc : Inputs de F sc source ctx.D) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      ResolvedFullSpec.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have lower : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    ResolvedFullSpec.spec_of_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J) (hs S pk.source.source)
      (GuardedSpecTransport.conditions_of_lowering hi pk.region lower)
      (conditions pk.region de F sc source hc)⟩

theorem reviewed_prog_source {ctx : Context} {sf : Nat} {src : Circ}
    {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (g : GuardedProductionFrontend.Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    {prog source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (same : ApproximateSpec.SameClauses prog source) (post : prog.ensures = source.ensures)
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
    (de : DefEnv) (F : Nat) (sc : Ctx)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      ResolvedFullSpec.approxSpecTriple prog de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source
      (SpecErrorEmission.compilerOption compiler) continuity ctx.D (g.draft.guards env)
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error
      (g.draft.bounds env).junkAmp)
    (hc : Inputs de F sc source ctx.D) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧ ResolvedFullSpec.approxSpecTriple target de F sc ctx.dim actual := by
  have hsource : ∀ S : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
        ResolvedFullSpec.approxSpecTriple source de F sc ctx.dim S := by
    intro S hS
    simpa only [ResolvedFullSpec.approxSpecTriple, ← same.binders, ← same.assumes, ← post]
      using hs S hS
  obtain ⟨S, actual, hS, ha, ht⟩ := compiled_source g env h de F sc source
    (SpecErrorEmission.compilerOption compiler) continuity hsource hi hc
  exact ⟨S, actual, hS, ha, by simpa only [reviewed.transformation] using ht⟩

#verify_clean band_commutes_guard
#verify_clean band_idempotent
#verify_clean classical_preserved
#verify_clean conditions
#verify_clean compiled_source
#verify_clean reviewed_prog_source

end FormalRV.QParamSpecPPM.GuardedFullSpec
