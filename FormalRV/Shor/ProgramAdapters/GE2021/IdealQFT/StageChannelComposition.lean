/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **P6.1 — THE CHANNEL COMPOSITION THEOREM.**

  `PinnedSeam.seqAll_lowers` (§17, `PinnedSeam.lean:978`) composes the *lowering* guard: if every
  stage of the nest lowers, the nest lowers.  That is the `AllStagesLower` half of
  `GE2021SpecBackbone.IdealProgramCertified`.  The other half — `stagesRealise`, "each stage's
  CHANNEL is its reference channel" — had **no** composition arrow: a full set of per-stage channel
  facts said nothing about the program's channel.  This module supplies it.

  ## WHY IT IS SHORT

  `BaseCom.c_eval` is literal function composition on `useq` (`Core/DensitySem.lean:39`):

      | Com.useq c₁ c₂ => fun ρ => c_eval c₂ (c_eval c₁ ρ)

  so channel equality is already a congruence for `useq` — `BaseCom.c_useq_congr`
  (`DensitySem.lean:73`) proves it in three lines and **is reused here rather than restated**.
  Likewise `Circ.toBaseCom` is compositional at `.seq`, and that arrow already exists as
  `PinnedSeam.toBaseCom_seq` (`PinnedSeam.lean:248`) — also reused, not re-derived.  The content of
  this module is therefore not the algebra; it is §3.

  ## ⚠⚠ §3 IS THE POINT — `List.zip` TRUNCATES, AND THE OBVIOUS STATEMENT IS FALSE

  The shape this was asked for was

      AllStagesLower stages … → (∀ p ∈ stages.zip refs, StageChannelIs p.1 … p.2)
                              → StageChannelIs (seqAll stages) … (composite refs)

  with **no length side-condition**.  `stages.zip refs` truncates to the SHORTER list, so:

  * `refs` too SHORT  ⇒ the hypothesis is silent about the trailing stages while the conclusion
    still speaks about the whole nest.  `truncated_refs_conclusion_is_false` refutes it with a
    kernel-checked witness (`[skip, H]` against `[cskip]`).
  * `refs` too LONG   ⇒ the hypothesis is full-strength but the conclusion names reference channels
    that nothing realises.  `overlong_refs_conclusion_is_false` refutes that direction too.

  Both refutations are **attributable**: `probe_with_matched_refs_composes` shows the SAME two
  stages, with the correctly-sized `refs`, DO satisfy the composition, and
  `probe_composite_is_not_the_identity_channel` shows the composite they produce is not the identity
  channel.  So neither refutation comes from a degenerate stage or a collapsed circuit.

  The same probe closes the bundle-vacuity question: `probe_ledger_is_inhabited` inhabits
  `IdealProgramCertified` at a non-degenerate instance, and
  `probe_ledger_gives_a_nonidentity_program_channel` runs the whole chain — ledger →
  `certified_program_channel` → a named `BaseCom` whose channel is provably not `Com.cskip`'s.  An
  inhabited-only-at-`Circ.skip` bundle would have made every consumer vacuous.

  ⇒ The theorem carries `stages.length = refs.length` as a hypothesis, and that hypothesis is
  *load-bearing in both directions*, not hygiene.

  ## §4 AND THE `AllStagesLower` HYPOTHESIS IS REDUNDANT

  Once the length equation is present, `stagesRealise` *implies* `stagesLower`
  (`stageChannels_give_AllStagesLower`): a stage that realises a reference channel has, by
  definition, a `some` lowering.  Recorded because `IdealProgramCertified` carries both fields and a
  reader could believe the lowering field is doing work in the channel argument.  It is not — it is
  doing work in `certified_program_lowers`, where there is no channel hypothesis.

  ## §5 THE EMPTY CONTROL

  `empty_composition_is_only_about_skip`: at `stages = []` the theorem degenerates to "`Circ.skip`
  has the identity channel", exactly as `PinnedSeam.empty_ledger_says_only_that_skip_lowers` records
  for the lowering half.  `IdealProgramCertified.isTheNest` is what stops that from being mistaken
  for a statement about the shipped program.

  ⚠ **NOT PROVED HERE.**  No `StageChannelIs` for any shipped stage.  This module is the GLUE; the
  leaves are still open (six of the eight, per `GE2021SpecBackbone`'s index table).  Composition is
  worthless applied to an empty set of leaves — see §5.
-/
import FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PairChannelColumn
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)

/-! ## §1. THE COMPOSITE REFERENCE CHANNEL

`seqAll` is right-nested with a load-bearing singleton arm (see its docstring: without `[s] => s`
the shipped program is not a nest of its own stages).  `composeRefs` mirrors that association
EXACTLY so the induction below closes definitionally. -/

/-- **Right-nested composite of the per-stage reference channels**, matching
`GE2021SpecBackbone.seqAll`'s association arm for arm. -/
def composeRefs {dim : Nat} : List (BaseCom dim) → BaseCom dim
  | []      => Com.cskip
  | [r]     => r
  | r :: t  => Com.useq r (composeRefs t)

@[simp] theorem composeRefs_nil (dim : Nat) :
    composeRefs ([] : List (BaseCom dim)) = Com.cskip := rfl

@[simp] theorem composeRefs_singleton {dim : Nat} (r : BaseCom dim) :
    composeRefs [r] = r := rfl

@[simp] theorem composeRefs_cons_cons {dim : Nat} (r r' : BaseCom dim)
    (t : List (BaseCom dim)) :
    composeRefs (r :: r' :: t) = Com.useq r (composeRefs (r' :: t)) := rfl

/-- ⚠ **HONESTY NOTE — the singleton arm of `composeRefs` is NOT load-bearing.**

For `seqAll` it is (a `Circ` nest with a trailing `Circ.skip` is a DIFFERENT circuit, so
`ProgramIsTheNest` would be unsatisfiable at the shipped program).  Here it is a convenience:
`Com.useq r Com.cskip` and `r` have the *same channel*, definitionally.

⇒ Recorded so nobody transplants "the singleton arm is load-bearing" from `seqAll`'s docstring to
this definition and states a false necessity.  Right-nesting is likewise not semantically forced —
`BaseCom.c_useq_assoc` makes either association give the same channel — it is chosen so the
composition proof needs no associativity rewriting. -/
theorem composeRefs_singleton_arm_is_convenience {dim : Nat} (r : BaseCom dim) :
    c_eval (Com.useq r Com.cskip) = c_eval r := rfl

/-! ## §2. THE BASE FACT AND THE TWO REUSED ARROWS -/

/-- `Circ.skip` realises the identity channel.  Unconditional — this is the whole content of the
composition at `stages = []`, and §5 says so out loud. -/
theorem stageChannelIs_skip (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    StageChannelIs Circ.skip aenv dim env (Com.cskip : BaseCom dim) :=
  ⟨Com.cskip, rfl, rfl⟩

/-- ★★★★★★ **THE CHANNEL COMPOSITION, CORE FORM.**

Per-stage channel facts compose to a whole-nest channel fact — for any stage list, any reference
list of the SAME LENGTH, at any environment.  Nothing here is specific to the shipped program, so it
applies to the frozen arm and to the ideal arm unchanged.

The two arrows it consumes both already existed: `PinnedSeam.toBaseCom_seq` for the syntax side and
`BaseCom.c_useq_congr` for the channel side. -/
theorem seqAll_channel_core (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    ∀ (stages : List Circ) (refs : List (BaseCom dim)),
      stages.length = refs.length →
      (∀ p ∈ stages.zip refs, StageChannelIs p.1 aenv dim env p.2) →
      StageChannelIs (seqAll stages) aenv dim env (composeRefs refs) := by
  intro stages
  induction stages with
  | nil =>
      intro refs hlen _
      cases refs with
      | nil => exact stageChannelIs_skip aenv dim env
      | cons _ _ => simp at hlen
  | cons s t ih =>
      intro refs hlen hreal
      cases refs with
      | nil => simp at hlen
      | cons r rs =>
          have hsr : StageChannelIs s aenv dim env r :=
            hreal (s, r) (by rw [List.zip_cons_cons]; simp)
          -- ⚠ THREE cases, not two — `seqAll` has a `[s] => s` arm, so a singleton stage list is
          -- the stage itself and there is no `Circ.seq` to decompose.  Same shape as
          -- `PinnedSeam.seqAll_lowers`.
          cases t with
          | nil =>
              cases rs with
              | nil => exact hsr
              | cons _ _ => simp at hlen
          | cons b t' =>
              cases rs with
              | nil => simp at hlen
              | cons r' rs' =>
                  obtain ⟨x, hx, hxe⟩ := hsr
                  obtain ⟨y, hy, hye⟩ :=
                    ih (r' :: rs') (by simpa using hlen)
                      (fun p hp => hreal p (by
                        rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
                  refine ⟨Com.useq x y, ?_, ?_⟩
                  · exact PinnedSeam.toBaseCom_seq s (seqAll (b :: t')) aenv dim env 0 x y hx hy
                  · exact c_useq_congr x r y (composeRefs (r' :: rs')) hxe hye

/-- ★★★★★★ **THE COMPOSITION IN THE LEDGER'S OWN SHAPE.**

Exactly `IdealProgramCertified`'s two stage-level fields (plus the length equation §3 shows is
mandatory), giving the whole nest's channel.  The `AllStagesLower` argument is accepted for
signature compatibility with the ledger and is **not used** — see `stageChannels_give_AllStagesLower`
in §4, which proves it is implied. -/
theorem seqAll_channel (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (stages : List Circ) (refs : List (BaseCom dim))
    (hlen : stages.length = refs.length)
    (_hlow : AllStagesLower stages aenv dim env)
    (hreal : ∀ p ∈ stages.zip refs, StageChannelIs p.1 aenv dim env p.2) :
    StageChannelIs (seqAll stages) aenv dim env (composeRefs refs) :=
  seqAll_channel_core aenv dim env stages refs hlen hreal

/-- ★★★★★ **AND IT CONSUMES THE LEDGER DIRECTLY.**

`IdealProgramCertified` says the program IS the nest, so the composed channel is the SHIPPED
program's channel, not a convenient circuit's.  The length equation is the one thing the ledger does
not already carry — §3 is why it has to be supplied. -/
theorem certified_program_channel
    (prog : Circ) (stages : List Circ) (aenv : ArrEnv) (dim : Nat)
    (refs : List (BaseCom dim)) (env : VarEnv)
    (hlen : stages.length = refs.length)
    (hcert : IdealProgramCertified prog stages aenv dim refs env) :
    StageChannelIs prog aenv dim env (composeRefs refs) := by
  rw [hcert.isTheNest]
  exact seqAll_channel_core aenv dim env stages refs hlen hcert.stagesRealise

/-! ## §3. ⚠⚠ THE LENGTH EQUATION IS LOAD-BEARING — BOTH DIRECTIONS REFUTED

`List.zip` truncates.  This section proves, with concrete kernel-checked witnesses, that dropping
`stages.length = refs.length` from `seqAll_channel` makes it FALSE — in both directions — and that
the refutations are attributable to the truncation rather than to a degenerate stage. -/

/-- The negative/positive control's stage list: a no-op followed by one Hadamard on wire `0`.

★ Chosen because `PairChannelColumn.embedU_H_moves_every_basis_state` is already proved: a Hadamard
moves EVERY computational basis state, so its channel is provably not the identity.  Without such a
witness every "the conclusion fails" claim here would itself be an unproved existential. -/
def probeStages : List Circ := [Circ.skip, Circ.H (GExpr.lit 0)]

/-- The Hadamard leaf's reference channel.  (`noncomputable` because `BaseUCom.H` is: it is not a
constructor but `UCom.app1 U_H n` with `U_H = R (π/2) 0 π` over `ℝ` — `Core/QuantumGate.lean:81,123`.
`composeRefs` itself compiles, so the noncomputability is the Hadamard's, not the language's.) -/
noncomputable def probeH (dim : Nat) : BaseCom dim := Com.embedU (BaseUCom.H 0)

/-- **The truncated hypothesis HOLDS.**  `probeStages.zip [cskip]` is the single pair
`(Circ.skip, cskip)` — the Hadamard stage is dropped by `zip`, and nothing constrains it. -/
theorem truncated_refs_hypothesis_holds (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    ∀ p ∈ probeStages.zip [(Com.cskip : BaseCom dim)],
      StageChannelIs p.1 aenv dim env p.2 := by
  intro p hp
  have hp' : p = (Circ.skip, (Com.cskip : BaseCom dim)) := by
    simpa [probeStages] using hp
  rw [hp']
  exact stageChannelIs_skip aenv dim env

/-- ⚠★★★★★★ **AND THE CONCLUSION IS FALSE.**

So `seqAll_channel` WITHOUT `stages.length = refs.length` is not a theorem: here the hypothesis
holds and the conclusion fails, for every `dim ≥ 1`, at every `aenv`/`env`.

The witness is the dropped Hadamard: the composite would have to be the identity channel, and a
Hadamard moves `|0…0⟩⟨0…0|`. -/
theorem truncated_refs_conclusion_is_false (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (hd : 0 < dim) :
    ¬ StageChannelIs (seqAll probeStages) aenv dim env
        (composeRefs [(Com.cskip : BaseCom dim)]) := by
  rintro ⟨c, hc, hce⟩
  have hlow : (seqAll probeStages).toBaseCom aenv dim env 0
      = some (Com.useq Com.cskip (Com.embedU (BaseUCom.H (0 : Nat)) : BaseCom dim)) :=
    PinnedSeam.toBaseCom_seq Circ.skip (Circ.H (GExpr.lit 0)) aenv dim env 0
      Com.cskip (Com.embedU (BaseUCom.H 0)) rfl rfl
  rw [hlow] at hc
  have hc' : c = Com.useq Com.cskip (Com.embedU (BaseUCom.H (0 : Nat)) : BaseCom dim) :=
    (Option.some_inj.mp hc).symm
  rw [hc'] at hce
  exact PairChannelColumn.embedU_H_moves_every_basis_state dim 0 hd (fun _ => false)
    (congrFun hce (pureOf dim (fun _ => false)))

/-- ⚠★★★★★ **THE OTHER DIRECTION FAILS TOO — `refs` LONGER THAN `stages`.**

Here `zip` truncates on the `refs` side: the hypothesis is full-strength about the one stage, but
the conclusion names a composite containing a reference channel nothing realises.  Refuted by the
same Hadamard witness.

⇒ `stages.length = refs.length` is an equation, not an inequality: neither slack direction is safe. -/
theorem overlong_refs_conclusion_is_false (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (hd : 0 < dim) :
    (∀ p ∈ ([Circ.skip]).zip [(Com.cskip : BaseCom dim), probeH dim],
        StageChannelIs p.1 aenv dim env p.2)
    ∧ ¬ StageChannelIs (seqAll [Circ.skip]) aenv dim env
        (composeRefs [(Com.cskip : BaseCom dim), probeH dim]) := by
  constructor
  · intro p hp
    have hp' : p = (Circ.skip, (Com.cskip : BaseCom dim)) := by simpa using hp
    rw [hp']
    exact stageChannelIs_skip aenv dim env
  · rintro ⟨c, hc, hce⟩
    have hc' : c = (Com.cskip : BaseCom dim) := (Option.some_inj.mp hc).symm
    rw [hc'] at hce
    exact PairChannelColumn.embedU_H_moves_every_basis_state dim 0 hd (fun _ => false)
      (congrFun hce.symm (pureOf dim (fun _ => false)))

/-- ★★★★★ **THE REFUTATIONS ARE ATTRIBUTABLE — the same stages compose fine when `refs` matches.**

⚠ Without this, `truncated_refs_conclusion_is_false` would prove nothing about truncation: a
refutation is worthless if the stage list is degenerate, unresolved, or fails to lower.  Here the
identical two stages, with a correctly-sized `refs`, satisfy the composition through
`seqAll_channel_core` — so the only difference between the two statements is the dropped reference. -/
theorem probe_stagesRealise (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    ∀ p ∈ probeStages.zip [(Com.cskip : BaseCom dim), probeH dim],
      StageChannelIs p.1 aenv dim env p.2 := by
  intro p hp
  have hp' : p = (Circ.skip, (Com.cskip : BaseCom dim))
      ∨ p = (Circ.H (GExpr.lit 0), probeH dim) := by
    simpa [probeStages] using hp
  rcases hp' with h | h
  · rw [h]; exact stageChannelIs_skip aenv dim env
  · rw [h]; exact ⟨Com.embedU (BaseUCom.H 0), rfl, rfl⟩

theorem probe_with_matched_refs_composes (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    StageChannelIs (seqAll probeStages) aenv dim env
      (composeRefs [(Com.cskip : BaseCom dim), probeH dim]) :=
  seqAll_channel_core aenv dim env probeStages
    [(Com.cskip : BaseCom dim), probeH dim] rfl (probe_stagesRealise aenv dim env)

/-- ★★★★★ **AND THE COMPOSITE IT PRODUCES IS NOT THE IDENTITY CHANNEL.**

The second half of attributability: the positive control is not itself a statement about
`Com.cskip`.  A composition theorem whose only satisfiable instances had identity composites would
be a dressed-up tautology. -/
theorem probe_composite_is_not_the_identity_channel (dim : Nat) (hd : 0 < dim) :
    c_eval (composeRefs [(Com.cskip : BaseCom dim), probeH dim])
      ≠ c_eval (Com.cskip : BaseCom dim) := by
  intro h
  exact PairChannelColumn.embedU_H_moves_every_basis_state dim 0 hd (fun _ => false)
    (congrFun h (pureOf dim (fun _ => false)))

/-- ⚠★★★★★ **AND `certified_program_channel`'s PREMISE IS INHABITED AT A NON-TRIVIAL INSTANCE.**

`IdealProgramCertified` is a bundle, and a bundle can be inhabited only at degenerate points (the
`Circ.skip`/`[]` instance §5 records) — in which case every theorem consuming it is about `Circ.skip`.
Here all three fields hold at a **two-stage program that is not the identity channel**, so the
consuming theorem is not vacuous by construction.

⚠ Still tiny, and still not the shipped program: what makes this an instance rather than THE result
is that `probeStages` is two lines long.  The shipped program's eight leaves remain open. -/
theorem probe_stagesLower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    AllStagesLower probeStages aenv dim env := by
  intro c hc
  have hc' : c = Circ.skip ∨ c = Circ.H (GExpr.lit 0) := by simpa [probeStages] using hc
  rcases hc' with h | h <;> rw [h] <;> rfl

theorem probe_ledger_is_inhabited (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    IdealProgramCertified (seqAll probeStages) probeStages aenv dim
      [(Com.cskip : BaseCom dim), probeH dim] env :=
  ⟨rfl, probe_stagesLower aenv dim env, probe_stagesRealise aenv dim env⟩

/-- ★★★★★ **THE WHOLE CHAIN RUNS: LEDGER → COMPOSED CHANNEL → A NON-IDENTITY PROGRAM CHANNEL.**

`certified_program_channel` applied to an inhabited ledger yields a *named* `BaseCom` for the program
whose channel is provably not the identity.  This is the "if I deleted the composition theorem, would
this still compile?" test: it would not — the witness is produced by `seqAll_channel_core` through
`certified_program_channel`, not transcribed. -/
theorem probe_ledger_gives_a_nonidentity_program_channel
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (hd : 0 < dim) :
    ∃ c : BaseCom dim, (seqAll probeStages).toBaseCom aenv dim env 0 = some c
      ∧ c_eval c ≠ c_eval (Com.cskip : BaseCom dim) := by
  obtain ⟨c, hc, hce⟩ :=
    certified_program_channel (seqAll probeStages) probeStages aenv dim
      [(Com.cskip : BaseCom dim), probeH dim] env rfl (probe_ledger_is_inhabited aenv dim env)
  refine ⟨c, hc, ?_⟩
  rw [hce]
  exact probe_composite_is_not_the_identity_channel dim hd

/-- ★★★★ **THE CONCLUSION IS A REAL CONSTRAINT — it pins the channel, it does not merely permit one.**

Two reference lists both satisfying the composition for the same program have the SAME composite
channel.  So `StageChannelIs prog … (composeRefs refs)` cannot be satisfied by an arbitrary `refs`
of the prover's choosing once one is fixed — the free-parameter disease `PinnedSeam` §1 diagnoses
for `ProgramSeam.realizes` does not reappear here. -/
theorem composition_determines_the_composite_channel
    (prog : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (r₁ r₂ : BaseCom dim)
    (h₁ : StageChannelIs prog aenv dim env r₁)
    (h₂ : StageChannelIs prog aenv dim env r₂) :
    c_eval r₁ = c_eval r₂ := by
  obtain ⟨c₁, hc₁, he₁⟩ := h₁
  obtain ⟨c₂, hc₂, he₂⟩ := h₂
  have : c₁ = c₂ := Option.some_inj.mp (hc₁ ▸ hc₂)
  rw [← he₁, ← he₂, this]

/-! ## §4. THE `AllStagesLower` HYPOTHESIS IS REDUNDANT IN THE CHANNEL ARGUMENT -/

/-- ★★★★ **PER-STAGE CHANNEL FACTS ALREADY GIVE PER-STAGE LOWERING** (given the length equation).

`StageChannelIs` opens with `stage.toBaseCom … = some c`, so a realised stage lowers by definition;
the length equation is what makes `zip` reach every stage.

⇒ In `seqAll_channel` the `AllStagesLower` argument is doing no work.  It still earns its place in
`IdealProgramCertified`, where `certified_program_lowers` consumes it with no channel hypothesis
available. -/
theorem stageChannels_give_AllStagesLower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    ∀ (stages : List Circ) (refs : List (BaseCom dim)),
      stages.length = refs.length →
      (∀ p ∈ stages.zip refs, StageChannelIs p.1 aenv dim env p.2) →
      AllStagesLower stages aenv dim env := by
  intro stages
  induction stages with
  | nil => intro _ _ _ c hc; exact absurd hc (by simp)
  | cons s t ih =>
      intro refs hlen hreal c hc
      cases refs with
      | nil => simp at hlen
      | cons r rs =>
          rcases List.mem_cons.mp hc with h | hc'
          · obtain ⟨x, hx, _⟩ := hreal (s, r) (by rw [List.zip_cons_cons]; simp)
            rw [h, hx]
            rfl
          · exact ih rs (by simpa using hlen)
              (fun p hp => hreal p (by
                rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)) c hc'

/-- ⚠ **AND THAT REDUNDANCY IS EXACTLY WHAT THE LENGTH EQUATION BUYS.**

Dropped, the implication fails: `probeStages` with the truncated `[cskip]` satisfies the channel
hypothesis (`truncated_refs_hypothesis_holds`) while `AllStagesLower` still has to be checked at the
Hadamard stage — which `zip` never reached.  Here that stage happens to lower, so this is a
statement about REACH, not about failure; recorded so the redundancy above is not over-read as
"lowering never needs checking". -/
theorem truncated_zip_does_not_reach_every_stage :
    ∀ p ∈ probeStages.zip [(Com.cskip : BaseCom 1)], p.1 ≠ Circ.H (GExpr.lit 0) := by
  intro p hp
  have hp' : p = (Circ.skip, (Com.cskip : BaseCom 1)) := by
    simpa [probeStages] using hp
  rw [hp']
  exact fun h => Circ.noConfusion h

/-! ## §5. THE EMPTY CONTROL — what the theorem says when there is nothing to compose -/

/-- ⚠★★★★★ **AT `stages = []` THE COMPOSITION SAYS ONLY THAT `Circ.skip` HAS THE IDENTITY CHANNEL.**

Mirror of `PinnedSeam.empty_ledger_says_only_that_skip_lowers` for the channel half.  The
composition is not a statement about the shipped program until `IdealProgramCertified.isTheNest`
forces the stage list to BE that program — which is why `certified_program_channel` goes through the
ledger rather than through a hand-supplied stage list. -/
theorem empty_composition_is_only_about_skip (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    seqAll ([] : List Circ) = Circ.skip
    ∧ composeRefs ([] : List (BaseCom dim)) = Com.cskip
    ∧ StageChannelIs (seqAll ([] : List Circ)) aenv dim env
        (composeRefs ([] : List (BaseCom dim))) :=
  ⟨rfl, rfl, stageChannelIs_skip aenv dim env⟩

/-! ### ⚠ WHAT THIS MODULE DOES **NOT** PROVE

* No `StageChannelIs` for any stage of `ge2021IdealQFTFullShorInst`.  Six of the eight leaves have no
  named reference channel at all (`GE2021SpecBackbone` index table); stage 5's is discharged
  elsewhere (`BlockComposition.shipped_idealRead_certified`).
* Nothing about the OUTCOME DISTRIBUTION.  `PinnedSeam.progOutcomeDist_seq` factors the observable
  over `.seq`; composing channels is a prerequisite for that argument, not a substitute.
* Nothing about `dim`.  `Circ.toBaseCom` emits gates with no `< dim` check and `uc_eval` is the ZERO
  matrix on an out-of-range leaf, so at an undersized `dim` both sides of a `StageChannelIs` can
  degenerate together (`GE2021SpecBackbone.Stage5_Fits` carries this as a field for stage 5).  The
  composition inherits that hazard from its leaves and does not repair it.
-/

-- ⚠ gate: EVERY new declaration, definitions included — not only the theorems.
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.composeRefs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probeStages
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probeH
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.composeRefs_nil
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.composeRefs_singleton
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.composeRefs_cons_cons
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.composeRefs_singleton_arm_is_convenience
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.stageChannelIs_skip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.seqAll_channel_core
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.seqAll_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.certified_program_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.truncated_refs_hypothesis_holds
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.truncated_refs_conclusion_is_false
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.overlong_refs_conclusion_is_false
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probe_stagesRealise
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probe_stagesLower
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probe_with_matched_refs_composes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probe_ledger_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probe_ledger_gives_a_nonidentity_program_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.probe_composite_is_not_the_identity_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.composition_determines_the_composite_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.stageChannels_give_AllStagesLower
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.truncated_zip_does_not_reach_every_stage
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition.empty_composition_is_only_about_skip

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageChannelComposition
