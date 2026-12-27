import FormalRV.Compile.Passes.Link.Emit
import FormalRV.Compile.Passes.Link.Observe
import FormalRV.Descent.Passes.Ground.GroundSpec

/-!
# The two meanings of a `.qppm` program agree

The first compiler proves its printed `.qppm` program correct against `groundDenote`, a channel on
data, records and resources.  The second compiler proves its `.qec` program correct against
`Instrument.eval`, a list of branches.  `groundDenote_branches` says these are one meaning: for a
program the walk `link` accepts, on an input whose wires outside the data are `|0⟩`, the instrument
runs without error and no observable on the data and the records tells the channel's output from the
sum of the instrument's branches.  `contract_branches` carries a contract of the first compiler
across: what the source specification promises of the channel's output, it promises of the branches.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.CczTeleport (rv)
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Descent.Passes
open FormalRV.Compile
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView

/-- A program the walk accepts asks for no synthesised rotation. -/
theorem link_reqFree (L : Layout) : ∀ (p : QParamPPMAST) (st : LinkSt) (off : Nat) (st' : LinkSt),
    link L st off p = some st' → ReqFree p = true := by
  intro p
  induction p with
  | app a b iha ihb =>
    intro st off st' h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    simp only [ReqFree, iha _ _ _ h1, ihb _ _ _ h2, Bool.and_self]
  | embed o b ih =>
    intro st off st' h
    obtain ⟨n, rfl⟩ : ∃ n, o = .lit n := by
      cases o <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    exact ih _ _ _ h
  | cond c b ih =>
    intro st off st' h
    obtain ⟨g, r⟩ := c
    obtain ⟨n, rfl⟩ : ∃ n, g = .lit n := by
      cases g <;> first | exact ⟨_, rfl⟩ | (simp [link] at h)
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s1, h1, _⟩ := Option.map_eq_some_iff.mp h
    exact ih _ _ _ h1
  | nop | meas _ _ | measP _ _ | frameP _ | prepMagic _ _ => intros; rfl
  | _ => intro st off st' h; simp [link] at h

/-! ## The input -/

variable (L : Layout)

/-- The logical register's data wires, read off the channel's. -/
def dataIn : Wiring L.lw L.dim :=
  ⟨fun e ↦ if h : e.val < L.dc ∧ e.val < L.lw then some ⟨e.val, h.2⟩ else none, fun e f w h1 h2 ↦ by
    simp only at h1 h2
    split at h1 <;> split at h2 <;> simp_all [Fin.ext_iff]⟩

/-- **The instrument's input**: the channel's data in the logical register, every other logical wire
`|0⟩`, every record `0`. -/
noncomputable def input (ρ : DensityMat L.dim) : State (Density L.lw) :=
  ⟨(dataIn L).view (rv L.dim ρ), fun _ _ ↦ false⟩

/-- The wires outside the data are `|0⟩`. -/
def CleanStart (ρ : DensityMat L.dim) : Prop := ∀ w, L.dc ≤ w → w < L.dim → SuppAt L.dim w false ρ

/-- The instrument's branches, together, on the channel's register. -/
noncomputable def placed (S : List (State (Density L.lw))) : DensityMat L.dim :=
  (S.map (place L)).sum

variable {L}

theorem start_rel (hL : L.OK) {ρ : DensityMat L.dim} (h : CleanStart L ρ) :
    RelB L {} (input L ρ) ρ := by
  have o0 := hL.data; have o1 := hL.records; have o2 := hL.sites; have o3 := hL.slots
  have o4 := hL.parity; have o5 := hL.fits
  refine ⟨⟨dataIn L, fun e w ↦ ?_, (dataIn L).clean_view _⟩, h _ (by omega) (by omega),
    fun k _ hk ↦ h _ (by omega) (by omega), fun k _ hk ↦ h _ (by omega) (by omega),
    fun i h1 h2 ↦ h _ h1 (by omega), fun _ _ _ _ ↦ rfl, fun k w hk ↦ by simp at hk⟩
  simp only [dataIn]
  constructor
  · intro he
    split at he
    · rename_i hlt
      cases Option.some.inj he
      exact .inl ⟨rfl, hlt.1⟩
    · simp at he
  · rintro (⟨he, hlt⟩ | ⟨j, k, hj, _⟩)
    · rw [dite_eq_left ⟨by omega, by omega⟩]
      exact congrArg some (Fin.ext he)
    · simp at hj

theorem trace_placed (hL : L.OK) {st : LinkSt} {O : Square L.dim} (hO : DObs L.D O) :
    ∀ {S : List (State (Density L.lw))} {ps : List (DensityMat L.dim)},
      List.Forall₂ (RelB L st) S ps → Matrix.trace (O * ps.sum) = Matrix.trace (O * placed L S)
  | [], [], .nil => rfl
  | s :: S, p :: ps, .cons h1 h2 => by
      have ih := trace_placed hL hO h2
      simp only [placed, List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.trace_add] at ih ⊢
      rw [branch_trace hL h1 hO.2, ih]

/-! ## The program -/

/-- **The channel meaning and the branch meaning of a `.qppm` program agree** on every observable on
the data and the records. -/
theorem groundDenote_branches (hL : L.OK) {policy : Synthesis.Policy} {genv : PPMGadgetEnv}
    (hgenv : ∀ g ∈ genv, shiftClean g.body = true) {f F : Nat} {ae : ArrEnv} {env : VarEnv}
    {p : QParamPPMAST} (hp : shiftClean p = true) {G : List QParamPPMAST}
    (hG : inst genv ae f env p = some G) {st' : LinkSt}
    (hlink : link L {} 0 (QParamPPMAST.seqAll G) = some st') {C : BaseCom L.dim}
    (hC : groundDenote policy genv f F ae L.dim L.ab L.mb L.ma env p = some C)
    {ρ : DensityMat L.dim} (hρ : CleanStart L ρ) {fuel : Nat} (hf : f ≤ fuel) :
    ∃ S, eval (CanonicalPreparation.sourceLeaf L.dc L.lw) genv fuel { env := env, aenv := ae } p
        (input L ρ) = .ok S ∧
      ∀ O : Square L.dim, DObs L.D O →
        Matrix.trace (O * c_eval C ρ) = Matrix.trace (O * placed L S) := by
  have hfree : ∀ x ∈ G, ReqFree x = true := by
    have := link_reqFree L _ _ _ _ hlink
    rw [reqFree_seqAll, List.all_eq_true] at this
    exact this
  simp only [groundDenote, Option.bind_eq_bind, hG, Option.bind_some, rsv_free policy G hfree] at hC
  obtain ⟨⟨outs, b', am'⟩, hs, hC⟩ := Option.bind_eq_some_iff.mp hC
  obtain ⟨c, hc, hC⟩ := Option.bind_eq_some_iff.mp hC
  simp only [toCircFresh] at hc
  obtain ⟨⟨c', n1, cm1⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
  let ca : CallAlgebra (Density L.lw) := fun _ name _ _ _ ↦ .error (.callFuel name)
  obtain ⟨hsim, -⟩ := emit_sim ca hL genv (QParamPPMAST.seqAll G) _ _ _ _ _ _ (.lit 0) _ _ _ _ _ C
    {} 0 st' hlink (wf_start L) (inv_start L ae) rfl (inlineAt_seqAll genv F G outs _ b' _ am' hs)
    ha hC
  obtain ⟨S, ps, h1, h2, h3⟩ := hsim (input L ρ) ρ (start_rel hL hρ)
  have hplace : placedAt 0 = (some : Nat → Option Nat) :=
    funext fun i ↦ congrArg some (Nat.zero_add i)
  refine ⟨S, ?_, fun O hO ↦ by rw [h3]; exact trace_placed hL hO h2⟩
  refine (inst_run (sourceLeaf_ground L.dc L.lw genv) hgenv ca ae f env p G hp hG fuel hf some _ _).mpr ?_
  rw [← hplace]
  exact h1

/-! ## Contracts -/

/-- **A contract of the first compiler holds of the branches.**  If the emitted channel meets a
specification up to `ε`, then on every clean input meeting `assumes` the instrument's branches,
placed on the channel's register, are within `ε` of a state meeting `ensures` and `outcomes`. -/
theorem contract_branches (hL : L.OK) {policy : Synthesis.Policy} {genv : PPMGadgetEnv}
    (hgenv : ∀ g ∈ genv, shiftClean g.body = true) {f F : Nat} {ae : ArrEnv} {env : VarEnv}
    {p : QParamPPMAST} (hp : shiftClean p = true) {G : List QParamPPMAST}
    (hG : inst genv ae f env p = some G) {st' : LinkSt}
    (hlink : link L {} 0 (QParamPPMAST.seqAll G) = some st') {C : BaseCom L.dim}
    (hC : groundDenote policy genv f F ae L.dim L.ab L.mb L.ma env p = some C)
    {b : SpecBlock} {de : DefEnv} {fl : Nat} {ctx : Ctx} {r : Nat} {ε : ℝ}
    (hr : L.mb + r ≤ L.dim)
    (hspec : ApproxSemanticAt b de fl ctx L.dim L.D
      (FormalRV.QParamSpecPPM.RegionComposition.pool L.ma L.mb (L.mb + r)) ε C)
    {ρ : DensityMat L.dim} (hv : ValidState ρ) (ha : StateAssertionHolds de fl ctx L.dim b.assumes ρ)
    (hρ : CleanStart L ρ) {fuel : Nat} (hf : f ≤ fuel) :
    ∃ S σ, eval (CanonicalPreparation.sourceLeaf L.dc L.lw) genv fuel { env := env, aenv := ae } p
        (input L ρ) = .ok S ∧
      ValidState σ ∧ SemanticPost b de fl ctx L.dim σ ∧ DClose L.D ε (placed L S) σ := by
  have o1 := hL.records; have o2 := hL.sites; have o3 := hL.slots; have o4 := hL.parity
  have o5 := hL.fits
  obtain ⟨S, h1, h2⟩ := groundDenote_branches hL hgenv hp hG hlink hC hρ hf
  obtain ⟨σ, h3, h4, h5⟩ := hspec.2.2 ρ hv ha fun w hw ↦ by
    rcases (FormalRV.QParamSpecPPM.RegionComposition.mem_pool _ _ _ _).mp hw with rfl | ⟨h6, h7⟩
    · exact hρ _ (by omega) (by omega)
    · exact hρ _ (by omega) (by omega)
  refine ⟨S, σ, h1, h3, h4, fun O hO ↦ ?_⟩
  have := h5 O hO
  rwa [Matrix.mul_sub, Matrix.trace_sub, h2 O hO, ← Matrix.trace_sub, ← Matrix.mul_sub] at this

#verify_clean groundDenote_branches
#verify_clean contract_branches

end FormalRV.Compile.Passes.Link
