import FormalRV.Compile.Passes.Layout.LayoutSim.PortDerivations

/-!
# L5 simulation: the branch relation and simulation of branch lists

The encoded QEC state of a logical density matrix (`encoded`), the branch relation `Rel`,
simulation of branch lists up to mixture (`SimR`) and of a step through a kernel (`SimKR`), and
composition with one step (`simR_follow`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords rvDatabase)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {fam : String}
variable {width : Nat}
variable {lw : Nat}
variable {π : Protocol} {nchecks : Nat} {sums : String → Option GSum} {C : IdxExpr} {F : List Fact}

/-! ## §5. The branch relation and simulation of branch lists -/

variable {M : Model (Fin (2 ^ width))} {dc lw k : Nat}

/-- The encoded QEC state of a logical density matrix. -/
noncomputable def encoded (E : Encoding M fam dc lw k) (ρ : Density lw) : Q (Fin (2 ^ width)) :=
  encodeDensity E.V ρ ⊗ₖ zeroState

abbrev SState (lw : Nat) := FormalRV.QParamPPM.Instrument.State (Density lw)
abbrev TState (width : Nat) := State (Fin (2 ^ width))

/-- **The branch relation.**  The target state encodes a logical state whose view through the
branch's wiring is the source state, once every source wire the wiring does not carry (a dead
port) is reset: `ω.clean`.  No validated program reads a dead wire again. -/
structure Rel (E : Encoding M fam dc lw k) (env : Env) (Γ : LState) (s : SState lw)
    (t : TState width) : Prop where
  quantum : ∃ (ω : Wiring lw lw) (R : Density lw), PortsOK dc k env Γ ω ∧
    t.quantum = encoded E R ∧ ω.clean s.quantum = ω.view R
  seam : t.seam = .idle
  holds : Holds env s.records t.records (fun _ _ ↦ False) Γ.recs
  fresh : Fresh env (env.recAt Γ.cur.records) Γ.recs
  /-- A register the program keeps in the source record register reads as the source's records. -/
  mirror : ∀ r ∈ Γ.mirror, t.source r = s.records r

/-- A target list simulates a source list under `R`: every target branch has an idle seam, and
the target has the mixture of a list pointwise related to the source. -/
def SimR (R : SState lw → TState width → Prop) (S : List (SState lw)) (T : List (TState width)) :
    Prop :=
  (∀ t ∈ T, t.seam = .idle) ∧ ∃ T', mix T = mix T' ∧ List.Forall₂ R S T'

/-- The target step is the kernel on idle branches, and its outputs are idle. -/
def Steps (g : Step (Fin (2 ^ width))) (K : Kernel (Fin (2 ^ width))) : Prop :=
  K.Additive ∧ ImplementsOn (fun c ↦ c.seam = .idle) g K ∧
    ∀ c : Config, c.seam = .idle → ∀ p ∈ K c, p.1.seam = .idle

/-- One step simulates another from `R` to `R'` through the kernel `K`. -/
def SimKR (R R' : SState lw → TState width → Prop)
    (f : FormalRV.QParamPPM.Instrument.Step (Density lw)) (g : Step (Fin (2 ^ width)))
    (K : Kernel (Fin (2 ^ width))) : Prop :=
  Steps g K ∧ ∀ s t, R s t → ∃ S', f s = .ok S' ∧ SimR R' S' (K.apply t)

abbrev Sim (E : Encoding M fam dc lw k) (env : Env) (Γ : LState) := SimR (Rel E env Γ)

abbrev SimK (E : Encoding M fam dc lw k) (env : Env) (Γ Γ' : LState) :=
  SimKR (Rel E env Γ) (Rel E env Γ')

theorem forall₂_append {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List α} {l₄ : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₃ l₄ → List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hab h₁, h₂ => .cons hab (forall₂_append h₁ h₂)

theorem mix_flatMap_forall₂ {K : Kernel (Fin (2 ^ width))} {R' : SState lw → TState width → Prop}
    (f : FormalRV.QParamPPM.Instrument.Step (Density lw)) :
    ∀ (S : List (SState lw)) (T' : List (TState width)),
      List.Forall₂ (fun s t ↦ ∃ S', f s = .ok S' ∧ SimR R' S' (K.apply t)) S T' →
        ∃ S' T'', FormalRV.QParamPPM.Instrument.collect f S = .ok S' ∧
          mix (T'.flatMap K.apply) = mix T'' ∧ List.Forall₂ R' S' T''
  | [], [], .nil => ⟨[], [], rfl, rfl, .nil⟩
  | s :: S, t :: T', .cons ⟨Ss, hfs, _, T₁, hm₁, hr₁⟩ hrest => by
      obtain ⟨S₂, T₂, hc₂, hm₂, hr₂⟩ := mix_flatMap_forall₂ f S T' hrest
      refine ⟨Ss ++ S₂, T₁ ++ T₂, ?_, ?_, forall₂_append hr₁ hr₂⟩
      · simp only [FormalRV.QParamPPM.Instrument.collect, hfs, hc₂]
      · funext c
        rw [List.flatMap_cons, mix_append, mix_append, congrFun hm₁ c, congrFun hm₂ c]

/-- **Composition with one step.** -/
theorem simR_follow {R R' : SState lw → TState width → Prop}
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (hsim : SimKR R R' f g K)
    {S : List (SState lw)} {T : List (TState width)} (hST : SimR R S T) :
    ∃ S', FormalRV.QParamPPM.Instrument.collect f S = .ok S' ∧
      collect g T = .ok (T.flatMap K.apply) ∧ SimR R' S' (T.flatMap K.apply) := by
  obtain ⟨⟨hK, hg, hidle⟩, hpt⟩ := hsim
  obtain ⟨hTidle, T', hmix, hrel⟩ := hST
  have hpairs : List.Forall₂ (fun s t ↦ ∃ S', f s = .ok S' ∧ SimR R' S' (K.apply t)) S T' :=
    List.Forall₂.imp (fun a b hr ↦ hpt a b hr) hrel
  obtain ⟨S', T'', hcS, hm, hr⟩ := mix_flatMap_forall₂ f S T' hpairs
  refine ⟨S', hcS, collect_implementsOn hg T (fun t ht ↦ hTidle t ht), ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    simp only [Kernel.apply, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    exact hidle u.config (hTidle u hu) p hp
  · exact ⟨T'', (mix_flatMap_congr hK hmix).trans hm, hr⟩

theorem simR_mono {R R' : SState lw → TState width → Prop} (hR : ∀ s t, R s t → R' s t)
    {S : List (SState lw)} {T : List (TState width)} (h : SimR R S T) : SimR R' S T := by
  obtain ⟨hidle, T', hm, hr⟩ := h
  exact ⟨hidle, T', hm, List.Forall₂.imp (fun a b hab ↦ hR a b hab) hr⟩

theorem simKR_mono {R R' R₀ R₀' : SState lw → TState width → Prop}
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (h : SimKR R R' f g K) (hpre : ∀ s t, R₀ s t → R s t)
    (hpost : ∀ s t, R' s t → R₀' s t) : SimKR R₀ R₀' f g K := by
  refine ⟨h.1, fun s t hr ↦ ?_⟩
  obtain ⟨S', hS', hsim⟩ := h.2 s t (hpre s t hr)
  exact ⟨S', hS', simR_mono hpost hsim⟩

/-- Equal steps simulate alike. -/
theorem simKR_congr {R R' : SState lw → TState width → Prop}
    {f f' : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g g' : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (h : SimKR R R' f g K) (hf : f' = f) (hg : g' = g) :
    SimKR R R' f' g' K := by
  subst hf hg; exact h

end FormalRV.Compile.Passes.Layout
