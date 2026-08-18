/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **PART D, REPAIRED: THE STAGE LEDGER MOVED ONTO THE OBJECT THAT ACTUALLY LOWERS.**

  ## The defect this module repairs

  `GE2021SpecBackbone` Part D bundles three fields (`IdealProgramCertified`): `isTheNest`,
  `stagesLower`, `stagesRealise`.  `StageNest.ideal_program_is_the_nest` discharged `isTheNest` at
  the RAW program — and that is where Part D stopped, because `stagesLower` **cannot** be discharged
  there:

  * `Circ.toBaseCom` sends `.call`, `.inv` and `.prim` to `none` (`Program/GateLangLower.lean`, the
    last three arms), and its `.seq` arm propagates `none` from either side;
  * six of `StageNest.idealStages`' eight entries ARE `Circ.call` leaves (§0 counts them, and shows
    the six failures are exactly the six calls);
  * hence `ge2021IdealQFTFullShor.toBaseCom aenv dim env off = none` **at every argument** (§0), so
  * `IdealProgramCertified ge2021IdealQFTFullShor stages arrs dim refs env` is **UNINHABITED for
    every stage list, every reference list and every environment** (`no_stage_list_certifies_the_raw_program`,
    §0) — and `PinnedSeam.certified_program_lowers` / `certified_program_has_a_channel` could never
    fire at this program.

  ⚠ That is not a repair by deletion: the raw stage list is not wrong, it is simply UN-LOWERED.
  Part A of the backbone already states everything on `Circ.instantiate`; Part D was the only half
  still speaking about the un-inlined AST, so the two halves were about different objects.

  ## The repair

  §2 defines `idealStagesInst` — the same eight stages, each under `Circ.instantiate idealEnv arrs
  _ idealEnvG` at the fuel it actually sits at inside the nest.  Those fuels are **derived, not
  assumed**: `Circ.instantiate` at `fuel+1` recurses at `fuel` (`GateLang.lean:1217-1218`), so in a
  right-nested 8-leaf chain the leaves sit at 59999, 59998, 59997, 59996, 59995, 59994, 59993, 59993
  — the last two share, because the innermost `.seq` splits ONE fuel level across TWO leaves.
  `idealStagesInst_fuels_are_derived` (§2) is the kernel check of exactly that: the explicit fuel
  list equals what the generic `stagesInstAt` recursion produces.  ⚠ That check is only up to
  DEFINITIONAL equality, and at concrete stages an over-fuelled list can expand to the same
  circuit — so §2 also proves `eight_leaf_nest_instantiates_at_descending_fuels`, the same fuel
  list at EIGHT ABSTRACT STAGES, where nothing can be evaluated away and every literal must be
  exactly right.

  §1 is the generic toolbox that makes §3 a spine argument rather than one monolithic `rfl`:
  `inst_seq` (one `.seq` level, one fuel level) and `inst_seqAll` (the whole nest, by induction on
  the stage list, with the fuel budget `stages.length ≤ fuel + 1` as an explicit hypothesis).

  ## What is proved here, and what is not

  PROVED: the instantiated program IS the nest of the instantiated stages (§3); every instantiated
  stage lowers (§4); therefore the program lowers THROUGH the ledger's own glue lemma (§5), and
  Part D fires.  NOT PROVED: `stagesRealise` — no stage's channel is identified with any reference
  here.  §5's `IdealProgramCertified` witness is taken at `refs := []`, where that third field is
  VACUOUS, and it is labelled as such; it is included only to make the inhabited/uninhabited
  contrast with §0 exact.

  ## ⚠⚠★★★★★ 2026-08-13 — THE `numWinMul` CAPACITY WALL, AND HOW §4 GOT OFF IT

  The `numWinMul` parameter split (`GE2021Paper.lean`) repaired a real coverage defect in the runway
  multiply-add — the chain covered 2 of the factor register's 8 weight-carrying qubits — by driving
  it with `numWinMul = ceil(pieceCount*pieceLen / wMul) = 8` instead of `numWin = 2`.  It cost ~4×
  program growth: the instantiated program is 30674 `Circ` nodes, 27661 of them the modexp stage.

  §4's `inst_stages_all_lowerReady` was ONE `rfl` over the whole instantiated stage list, and that
  died at `(deterministic) timeout at whnf` (200000 heartbeats, this module's default).  ⚠ RAISING
  THE BUDGET IS THE WRONG REPAIR: `Semantics` §2.0 MEASURED the same reduction dying in the KERNEL
  with `excessive memory consumption` at `-M 8000` once the elaborator was cleared, so the wall is
  CAPACITY, not budget, and the kernel wall is per-PROCESS and SHARED across declarations.

  §4 is now the same per-stage spine `Semantics` §2.0 uses: `idealStagesInst_is_the_eight_named_stages`
  (§2) reduces the `List.zip`/`List.map` spine WITHOUT forcing any instantiation, and the eight
  conjuncts are discharged from `Semantics.idealStageₖ_sane` — already-checked `.olean` facts.
  ⚠ NO STATEMENT CHANGED.  §4 and §5 carry exactly the theorems they carried before.

  §5's wire census `#guard` DID change, because the object changed: stage 5's distinct-wire count
  moved 67 → 139 and its wire mentions 4198 → 16800, the other seven stages untouched.  The guard is
  RESTATED with the true numbers (both columns, old and new recorded at the guard) — not relaxed,
  not deleted.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each
  declaration.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT
  (idealEnv idealEnvG ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst)
open FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
  (seqAll AllStagesLower ProgramIsTheNest IdealProgramCertified)
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge (lowerReady lowerReady_sound)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest (idealStages)

set_option autoImplicit false

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §0. ⚠ THE DEFECT, AS THEOREMS — Part D is inert at the RAW program

    Every statement here is about `StageNest.idealStages` / `ge2021IdealQFTFullShor`, i.e. the
    objects Part D was previously attached to. -/

/-- **⚠★★★★★ THE RAW PROGRAM DOES NOT LOWER — at EVERY dimension, environment and offset.**

`rfl`: the head of the right-nested chain is `Circ.call "cosetPrepFromZero" …`, `toBaseCom`'s
`.call` arm is `none`, and its `.seq` arm propagates `none`.  No parameter setting escapes this,
which is why it is stated with `dim`, `env` and `off` universally quantified. -/
theorem raw_program_never_lowers (dim : Nat) (env : VarEnv) (off : Nat) :
    ge2021IdealQFTFullShor.toBaseCom arrs dim env off = none := rfl

/-- The witness stage, named — stage 1 of `StageNest.idealStages`. -/
def rawCosetStage : Circ :=
  Circ.call "cosetPrepFromZero"
    [GExpr.var "bits", GExpr.var "cm", GExpr.var "N", GExpr.var "Ninv", GExpr.lit 1,
     GExpr.var "pBase", GExpr.var "accBase", GExpr.var "addBase"] MapExpr.idM

/-- …and it really is the ledger's first stage, so §0 is about the shipped stage list. -/
theorem rawCosetStage_is_stage_one : idealStages.head? = some rawCosetStage := rfl

/-- **THE ATTRIBUTION.**  The witness fails *because it is a `.call`* — exhibited as one. -/
theorem rawCosetStage_is_a_call : ∃ nm args, rawCosetStage = Circ.call nm args MapExpr.idM := ⟨_, _, rfl⟩

/-- …and a `.call` lowers to `none`, at every dimension, environment and offset. -/
theorem rawCosetStage_does_not_lower (dim : Nat) (env : VarEnv) (off : Nat) :
    rawCosetStage.toBaseCom arrs dim env off = none := rfl

/-- **★★★★★ THE ATTRIBUTABLE NEGATIVE CONTROL — the RAW stage list does NOT satisfy
`AllStagesLower`.**

Stated so the witness is named: the failing stage is `rawCosetStage`, it is a `.call`
(`rawCosetStage_is_a_call`), and `.call` is precisely the constructor `toBaseCom` refuses.  Contrast
`inst_stages_lower` (§4), which is the SAME eight stages after instantiation — so this negative
control fails for the `.call` reason and not because the stage list is somehow ineligible. -/
theorem raw_stages_do_not_lower (dim : Nat) :
    ¬ AllStagesLower idealStages arrs dim idealEnvG := by
  intro h
  have hs := h rawCosetStage (List.Mem.head _)
  rw [rawCosetStage_does_not_lower dim idealEnvG 0] at hs
  exact Bool.noConfusion hs

/-- ⚠ The negative control is NOT a blanket failure of the raw list: stage 4, the one leaf that is
not a `.call`, lowers raw.  Without this, "the raw stages do not lower" would be consistent with a
`toBaseCom` that refuses everything. -/
theorem raw_holdCtrl_stage_does_lower (dim : Nat) (env : VarEnv) (off : Nat) :
    ((Circ.X (GExpr.var "ctrl")).toBaseCom arrs dim env off).isSome = true := rfl

/-- **★★★★ THE FAILING RAW STAGES ARE EXACTLY THE `.call` STAGES.**

Two `List.filter`s over the shipped stage list: the stages that fail the sound totality guard, and
the stages that contain a call.  They are the same list.  This is the census form of the
attribution — it names no stage and so cannot be satisfied by a lucky choice of witness. -/
theorem failing_raw_stages_are_exactly_the_call_stages :
    idealStages.filter (fun s => !(lowerReady s))
      = idealStages.filter (fun s => s.hasCall) := rfl

/-- …and there are six of them, out of eight. -/
theorem six_of_the_eight_raw_stages_fail :
    (idealStages.filter (fun s => !(lowerReady s))).length = 6 := rfl

/-- **⚠★★★★★★ PART D IS INERT AT THE RAW PROGRAM — for EVERY stage list, reference list and
environment.**

The strongest form of the defect: not "we have not discharged the ledger at the shipped program",
but "the ledger's TYPE is uninhabited there".  Consequently `PinnedSeam.certified_program_lowers`
and `certified_program_has_a_channel` can never fire at `ge2021IdealQFTFullShor`, whatever stage
list one supplies — including the stage list that provably IS its nest.

⇒ Note the hypothesis-free generality: `refs` is arbitrary, so this is not evaded by choosing a
degenerate reference list. -/
theorem no_stage_list_certifies_the_raw_program
    (stages : List Circ) (dim : Nat)
    (refs : List (FormalRV.Framework.BaseCom dim)) (env : VarEnv) :
    ¬ IdealProgramCertified ge2021IdealQFTFullShor stages arrs dim refs env := by
  intro hc
  have h := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.certified_program_lowers
    ge2021IdealQFTFullShor stages arrs dim refs env hc
  rw [raw_program_never_lowers dim env 0] at h
  exact Bool.noConfusion h

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.raw_program_never_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.rawCosetStage
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.rawCosetStage_is_stage_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.rawCosetStage_is_a_call
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.rawCosetStage_does_not_lower
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.raw_stages_do_not_lower
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.raw_holdCtrl_stage_does_lower
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.failing_raw_stages_are_exactly_the_call_stages
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.six_of_the_eight_raw_stages_fail
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.no_stage_list_certifies_the_raw_program

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §1. THE SPINE TOOLBOX — generic, so §3 is not one monolithic `rfl`

    Nothing in this section mentions GE2021: it is about `seqAll` and `Circ.instantiate`. -/

/-- `seqAll` on a cons with a NON-EMPTY tail.  (The `[s] => s` arm is why this needs the
hypothesis: `seqAll [s] = s`, not `Circ.seq s Circ.skip`.) -/
theorem seqAll_cons_ne (a : Circ) (l : List Circ) (h : l ≠ []) :
    seqAll (a :: l) = Circ.seq a (seqAll l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons b t => rfl

/-- **ONE `.seq` LEVEL COSTS ONE FUEL LEVEL** (`GateLang.lean:1217-1218`) — the fact the descending
fuels in §2 are derived from. -/
theorem inst_seq (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat) (a b : Circ) :
    Circ.instantiate genv aenv (f + 1) env (Circ.seq a b)
      = Circ.seq (Circ.instantiate genv aenv f env a) (Circ.instantiate genv aenv f env b) := rfl

/-- The stage list of a nest instantiated at fuel `f`, each stage at the fuel it actually sits at.

⚠ The `[s]` arm keeps fuel `f` while the `s :: t` arm drops to `f - 1`: a singleton nest is the
stage ITSELF (no `.seq` to pay for), which is exactly why the last TWO stages of an 8-leaf chain
share fuel 59993. -/
def stagesInstAt (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) : Nat → List Circ → List Circ
  | _, []     => []
  | f, [s]    => [Circ.instantiate genv aenv f env s]
  | f, s :: t => Circ.instantiate genv aenv (f - 1) env s :: stagesInstAt genv aenv env (f - 1) t

theorem stagesInstAt_ne_nil (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (l : List Circ) (h : l ≠ []) : stagesInstAt genv aenv env f l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => cases t with
    | nil => exact List.cons_ne_nil _ _
    | cons b t' => exact List.cons_ne_nil _ _

/-- **★★★★★ INSTANTIATING A NEST IS THE NEST OF THE INSTANTIATED STAGES.**

Induction on the stage list, one `.seq`/fuel level at a time — never a whole-program reduction.
`stages.length ≤ fuel + 1` is the honest fuel budget: it is what makes the `f - 1` steps
non-saturating, and it is checked (not assumed) at the shipped program in §3. -/
theorem inst_seqAll (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) :
    ∀ (l : List Circ) (f : Nat), l ≠ [] → l.length ≤ f + 1 →
      Circ.instantiate genv aenv f env (seqAll l) = seqAll (stagesInstAt genv aenv env f l) := by
  intro l
  induction l with
  | nil => intro _ h _; exact absurd rfl h
  | cons s t ih =>
      intro f _ hlen
      cases t with
      | nil => rfl
      | cons b t' =>
          have hf : 1 ≤ f := by simp only [List.length_cons] at hlen; omega
          obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          have htne : (b :: t') ≠ [] := List.cons_ne_nil _ _
          have hlen' : (b :: t').length ≤ f' + 1 := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hrec := ih f' htne hlen'
          rw [seqAll_cons_ne s (b :: t') htne, inst_seq, hrec]
          show Circ.seq _ (seqAll (stagesInstAt genv aenv env f' (b :: t')))
            = seqAll (Circ.instantiate genv aenv (f' + 1 - 1) env s
                :: stagesInstAt genv aenv env (f' + 1 - 1) (b :: t'))
          rw [Nat.add_sub_cancel,
            seqAll_cons_ne _ _ (stagesInstAt_ne_nil genv aenv env f' (b :: t') htne)]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.seqAll_cons_ne
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.stagesInstAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.stagesInstAt_ne_nil
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_seqAll

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §2. THE OBJECT — the eight stages, instantiated at their own fuels -/

/-- The fuel each stage sits at inside `Circ.instantiate … 60000 … ge2021IdealQFTFullShor`.

DERIVED from the nesting, not copied: the chain is right-nested with 8 leaves, `instantiate` at
`fuel+1` recurses at `fuel`, so leaf `k` (1-based) sits at `60000 - k` — except the last, which
shares fuel with leaf 7 because the innermost `.seq` splits one level across both of its children.
`idealStagesInst_fuels_are_derived` is the kernel's check of that reading. -/
def idealFuels : List Nat := [59999, 59998, 59997, 59996, 59995, 59994, 59993, 59993]

/-- **★★★★★ THE INSTANTIATED STAGE LIST.**

Built by zipping `StageNest.idealStages` — the ledger's own stage list, not a copy — against the
fuels.  A shortened stage list would shorten this one (`List.zip` truncates) and §3 would fail. -/
def idealStagesInst : List Circ :=
  (idealStages.zip idealFuels).map
    (fun p => Circ.instantiate idealEnv arrs p.2 idealEnvG p.1)

theorem idealStagesInst_length : idealStagesInst.length = 8 := rfl

/-- **★★★★ THE FUELS ARE DERIVED, NOT ASSERTED.**

The explicit list of §2 equals what the generic `stagesInstAt` recursion computes from the nest at
fuel 60000.  Change any one fuel and this `rfl` fails. -/
theorem idealStagesInst_fuels_are_derived :
    idealStagesInst = stagesInstAt idealEnv arrs idealEnvG 60000 idealStages := rfl

/-- **★★★★★ THE SPINE STEP §4 IS PROVED THROUGH — the zip/map list, as eight NAMED stages.**

`idealStagesInst` is built by `List.zip`/`List.map`; this `rfl` reduces THAT spine and nothing else.
Both sides are `Circ.instantiate` applications with the same head, so the kernel discharges them by
congruence on the arguments (`idealStages[k] ≡ Semantics.idealStageₖ`, `(_, f).2 ≡ f`) — the
instantiations themselves are never forced.  It is what lets §4 consume `Semantics`' eight
per-stage facts instead of reducing the 30674-node instantiated program in one `rfl`.

⚠ It is `Semantics.idealStageₖ` on the right, not a fresh copy: `Semantics.ideal_program_is_its_eight_leaves`
pins those to the shipped program by `rfl`, so §4 cannot drift onto a different stage list. -/
theorem idealStagesInst_is_the_eight_named_stages :
    idealStagesInst =
      [ Circ.instantiate idealEnv arrs 59999 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage1
      , Circ.instantiate idealEnv arrs 59998 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage2
      , Circ.instantiate idealEnv arrs 59997 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage3
      , Circ.instantiate idealEnv arrs 59996 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage4
      , Circ.instantiate idealEnv arrs 59995 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage5
      , Circ.instantiate idealEnv arrs 59994 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage6
      , Circ.instantiate idealEnv arrs 59993 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage7
      , Circ.instantiate idealEnv arrs 59993 idealEnvG
          FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage8 ] := rfl

/-- **★★★★★★ THE FUELS, DERIVED SHARPLY — at EIGHT ABSTRACT STAGES.**

⚠ Why this and not `idealStagesInst_fuels_are_derived` alone: at the CONCRETE stages that equation
is checked up to definitional equality, and two different fuels can instantiate a concrete stage to
the SAME expanded circuit — so an over-fuelled list would still pass.  Here the stages are opaque
variables, nothing can be evaluated away, and the `rfl` succeeds only if every fuel literal is
exactly the one `Circ.instantiate` assigns to that leaf.

Read it as the derivation itself: `⨾` is `infixr`, so an 8-leaf chain is right-nested; each `.seq`
costs one fuel level (`inst_seq`); the INNERMOST `.seq` splits one level across BOTH of its
children, which is why leaves 7 and 8 share 59993. -/
theorem eight_leaf_nest_instantiates_at_descending_fuels
    (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (s1 s2 s3 s4 s5 s6 s7 s8 : Circ) :
    Circ.instantiate genv aenv 60000 env (s1 ⨾ s2 ⨾ s3 ⨾ s4 ⨾ s5 ⨾ s6 ⨾ s7 ⨾ s8)
      = (Circ.instantiate genv aenv 59999 env s1
         ⨾ Circ.instantiate genv aenv 59998 env s2
         ⨾ Circ.instantiate genv aenv 59997 env s3
         ⨾ Circ.instantiate genv aenv 59996 env s4
         ⨾ Circ.instantiate genv aenv 59995 env s5
         ⨾ Circ.instantiate genv aenv 59994 env s6
         ⨾ Circ.instantiate genv aenv 59993 env s7
         ⨾ Circ.instantiate genv aenv 59993 env s8) := rfl

/-- …and the same list, through `stagesInstAt`, again at abstract stages. -/
theorem stagesInstAt_eight_abstract_stages
    (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (s1 s2 s3 s4 s5 s6 s7 s8 : Circ) :
    stagesInstAt genv aenv env 60000 [s1, s2, s3, s4, s5, s6, s7, s8]
      = [ Circ.instantiate genv aenv 59999 env s1, Circ.instantiate genv aenv 59998 env s2
        , Circ.instantiate genv aenv 59997 env s3, Circ.instantiate genv aenv 59996 env s4
        , Circ.instantiate genv aenv 59995 env s5, Circ.instantiate genv aenv 59994 env s6
        , Circ.instantiate genv aenv 59993 env s7, Circ.instantiate genv aenv 59993 env s8 ] := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.idealFuels
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.idealStagesInst
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.idealStagesInst_length
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.idealStagesInst_fuels_are_derived
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.idealStagesInst_is_the_eight_named_stages
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.eight_leaf_nest_instantiates_at_descending_fuels
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.stagesInstAt_eight_abstract_stages

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §3. ★★★★★★ THE SHIPPED INSTANTIATED PROGRAM IS THE NEST OF THE INSTANTIATED STAGES -/

/-- **★★★★★★ `isTheNest`, AT THE OBJECT PART A TALKS ABOUT.**

`StageNest.ideal_program_is_the_nest` says the RAW program is the nest of the RAW stages; this says
the INSTANTIATED program is the nest of the INSTANTIATED stages, and it is proved from that theorem
through §1's spine lemma rather than by a fresh whole-program reduction.

⇒ The ledger and the semantics now name one object. -/
theorem inst_program_is_the_nest_of_instantiated_stages :
    ge2021IdealQFTFullShorInst = seqAll idealStagesInst := by
  have hnest : ge2021IdealQFTFullShor = seqAll idealStages :=
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.ideal_program_is_the_nest
  have hlen : idealStages.length ≤ 60000 + 1 := by
    rw [FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.idealStages_length]; omega
  show Circ.instantiate idealEnv arrs 60000 idealEnvG ge2021IdealQFTFullShor
      = seqAll idealStagesInst
  rw [hnest,
      inst_seqAll idealEnv arrs idealEnvG idealStages 60000
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.idealStages_ne_nil hlen,
      idealStagesInst_fuels_are_derived]

/-- The same fact in the ledger's own vocabulary, so it can be handed to `IdealProgramCertified`. -/
theorem inst_ProgramIsTheNest :
    ProgramIsTheNest ge2021IdealQFTFullShorInst idealStagesInst :=
  inst_program_is_the_nest_of_instantiated_stages

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_program_is_the_nest_of_instantiated_stages
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_ProgramIsTheNest

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §4. ★★★★★★ EVERY INSTANTIATED STAGE LOWERS -/

/-- Each of the eight instantiated stages passes `lowerReady`, the SOUND totality guard
(`CircBaseComBridge.lowerReady_sound`).

⚠⚠★★★★★ PROOF ROUTE CHANGED 2026-08-13 — STATEMENT UNCHANGED, NOTHING WEAKENED.  This used to be
ONE `rfl` over the whole instantiated stage list.  After the `numWinMul` parameter split
(`GE2021Paper.lean`) the instantiated program grew ~4× — 30674 `Circ` nodes, 27661 of them the
modexp stage — and that single `rfl` died with `(deterministic) timeout at whnf` at the module's
(unbumped) 200000 heartbeats.  ⚠ A heartbeat bump is NOT the repair: `Semantics` §2.0 measured the
same reduction dying in the KERNEL with `excessive memory consumption` at `-M 8000`, so it is a
CAPACITY wall.

The repair is structural and is exactly the one `Semantics` §2.0 uses: reduce the zip/map spine
(`idealStagesInst_is_the_eight_named_stages`, which never forces an instantiation), then discharge
the eight conjuncts from `Semantics`' eight PER-STAGE kernel reductions.  The kernel therefore never
holds more than one stage at a time, and it holds none of them twice — `Semantics.idealStageₖ_sane`
is already an `.olean` fact by the time this module is elaborated. -/
theorem inst_stages_all_lowerReady : idealStagesInst.all lowerReady = true := by
  have h1 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage1_sane).1
  have h2 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage2_sane).1
  have h3 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage3_sane).1
  have h4 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage4_sane).1
  have h5 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage5_sane).1
  have h6 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage6_sane).1
  have h7 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage7_sane).1
  have h8 := ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage8_sane).1
  rw [idealStagesInst_is_the_eight_named_stages]
  simp only [List.all_cons, List.all_nil, h1, h2, h3, h4, h5, h6, h7, h8, Bool.and_self]

/-- **★★★★★★ `stagesLower`, DISCHARGED — the field that was UNSATISFIABLE at the raw program.**

Compare `raw_stages_do_not_lower` (§0): same eight stages, same environment, opposite verdict.  The
difference is exactly the six `.call` leaves being inlined. -/
theorem inst_stages_lower (dim : Nat) : AllStagesLower idealStagesInst arrs dim idealEnvG := by
  intro s hs
  exact lowerReady_sound dim arrs s
    (List.all_eq_true.mp inst_stages_all_lowerReady s hs) idealEnvG 0

/-- ⚠ ANTI-VACUITY (gate 4): the `isSome` above is not an under-fuelled `none`.  Each stage has a
NAMED channel. -/
theorem inst_stages_have_channels (dim : Nat) :
    ∀ s ∈ idealStagesInst, ∃ c : FormalRV.Framework.BaseCom dim,
      s.toBaseCom arrs dim idealEnvG 0 = some c :=
  fun s hs => Option.isSome_iff_exists.mp (inst_stages_lower dim s hs)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_stages_all_lowerReady
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_stages_lower
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_stages_have_channels

-- ⚠ UNTRUSTED EVALUATOR COLUMN (`#eval` runs Lean's compiled evaluator, creates no declaration and
-- is invisible to `#verify_clean`).  THE ARITY PROBE: `GadgetDef.params.zip args` TRUNCATES, so an
-- 18-argument call against a 17-parameter gadget MIS-BINDS SILENTLY (that is how a call bound
-- `numWinMul` to `tSize = 32` with no complaint).  Every one of these must print `true`, and it is
-- re-run after every edit to this module.  ⚠ It is `StageNest.idealStages` that is probed here —
-- the list §2 zips — not `Semantics`' copies, so a divergence between the two would show up.
#eval ge2021IdealQFTFullShor.callsWellFormed idealEnv
#eval idealStages.all (fun s => s.callsWellFormed idealEnv)
#eval idealStages.map (fun s => s.callsWellFormed idealEnv)

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §5. ★★★★★★ PART D FIRES — and the anti-vacuity guards -/

/-- **★★★★★★ THE PROGRAM'S LOWERING, OBTAINED FROM THE STAGES.**

This is `PinnedSeam.seqAll_lowers` consuming §3 and §4 — the glue lemma that Part D was written for
and that had never been applicable to this program.  Delete §2/§3/§4 and this does not compile;
that is the test the capstone column failed before.

⚠ `Semantics.idealQFT_program_lowers` proves the same conclusion DIRECTLY (one whole-program
`lowerReady` reduction).  The content here is not the conclusion but the ROUTE: the conclusion now
factors through the per-stage ledger, which is what lets per-stage `stagesRealise` obligations
compose later. -/
theorem inst_program_lowers_through_the_stage_ledger (dim : Nat) :
    (ge2021IdealQFTFullShorInst.toBaseCom arrs dim idealEnvG 0).isSome = true := by
  rw [inst_program_is_the_nest_of_instantiated_stages]
  exact FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.seqAll_lowers
    arrs dim idealEnvG idealStagesInst (inst_stages_lower dim)

/-- **⚠★★★★ THE LEDGER IS INHABITED AT THE INSTANTIATED PROGRAM — at `refs := []`.**

Read together with `no_stage_list_certifies_the_raw_program` (§0), which rules the record out at the
RAW program for EVERY `refs` including this one: the contrast is caused by the `.call` fragment, not
by the choice of reference list.

⚠⚠ AT `refs = []` THE THIRD FIELD IS VACUOUS — `stages.zip [] = []`, so `stagesRealise` quantifies
over nothing.  This witness therefore certifies exactly two of the three fields and must never be
quoted as "the ideal-QFT program is certified".  `stagesRealise` at a real reference list is OPEN. -/
theorem inst_program_certified_at_empty_refs (dim : Nat) :
    IdealProgramCertified ge2021IdealQFTFullShorInst idealStagesInst arrs dim [] idealEnvG :=
  { isTheNest := inst_ProgramIsTheNest
    stagesLower := inst_stages_lower dim
    stagesRealise := by intro p hp; simp at hp }

/-- **⚠ ANTI-VACUITY — the stage list is not empty and its nest is not `Circ.skip`.**

`AllStagesLower []` holds trivially and `seqAll [] = Circ.skip`
(`PinnedSeam.empty_ledger_says_only_that_skip_lowers`), so §4 would be content-free about the empty
list.  It is not about the empty list. -/
theorem inst_stages_are_not_the_empty_ledger :
    idealStagesInst ≠ [] ∧ seqAll idealStagesInst ≠ Circ.skip :=
  ⟨List.cons_ne_nil _ _, fun h => Circ.noConfusion h⟩

/-- …and the nest is not `Circ.skip` for the RIGHT reason: it is the shipped instantiated program,
which is a `.seq` chain of eight instantiated stages (§3, `idealStagesInst_length`). -/
theorem inst_nest_is_the_shipped_program :
    seqAll idealStagesInst = ge2021IdealQFTFullShorInst :=
  inst_program_is_the_nest_of_instantiated_stages.symm

/-- A skip detector.  GateLang ships `Circ.hasCall` but no such predicate, and `Circ`'s derived
`DecidableEq` must not be reached for through `decide` inside a theorem. -/
def isSkip : Circ → Bool
  | .skip => true
  | _     => false

/-- **⚠★★★★★★ NO INSTANTIATED STAGE IS `Circ.skip` — the ZERO-TRIP-LOOP vacuity, excluded.**

This is the guard §4 most needs.  `Circ.instantiate` unrolls `forRange` by folding from `.skip`, so
a gadget whose loop has an empty range instantiates to `Circ.skip` — and `lowerReady Circ.skip` is
`true`.  A stage list that had silently collapsed would therefore satisfy `inst_stages_lower`
COMPLETELY VACUOUSLY, and the ledger would certify the empty program while looking discharged.

All eight are non-`skip`, by kernel reduction.

⚠ UNTRUSTED EVALUATOR COLUMN, kept strictly separate from the theorem above (`#guard` runs Lean's
compiled evaluator and proves nothing): distinct wires per stage
`[19, 19, 6, 1, 139, 6, 12, 18]`, wire MENTIONS `[1236, 1234, 6, 1, 16800, 20, 36, 72]`.  Stage 5 is
the modexp, stage 6 the coherent inverse-QFT ladder, stage 8 the accumulator readout.

⚠⚠ THE CENSUS MOVED, AND ONLY AT STAGE 5 — the `numWinMul` PARAMETER SPLIT
(`GE2021Paper.lean`, 2026-08-13).  The runway multiply-add chain used to be driven by `numWin` = 2
windows and now runs over `numWinMul` = `ceil(pieceCount*pieceLen / wMul)` = 8, so the modexp stage
covers all 8 weight-carrying qubits of the factor register instead of 2.  MEASURED, both columns:

| stage-5 statistic | before the split | after |
|---|---|---|
| distinct wires    | 67   | **139**   |
| wire mentions     | 4198 | **16800** |

The other seven stages are UNCHANGED (`19, 19, 6, 1, _, 6, 12, 18` / `1236, 1234, 6, 1, _, 20, 36,
72`), which is the attribution: the growth is the runway chain's, not a global re-layout.  The guard
is RESTATED with the true numbers, never relaxed. -/
theorem no_instantiated_stage_is_skip :
    idealStagesInst.all (fun c => !(isSkip c)) = true := rfl

-- ⚠ REGRESSION TEST, NOT A PROOF (Lean's untrusted evaluator; creates no declaration and is
-- invisible to `#verify_clean`).  It exists to catch a stage that silently stops emitting.
-- ⚠ Literals updated 2026-08-13 for the `numWinMul` split — stage 5 only, 67 → 139 (see above).
#guard (idealStagesInst.map (fun c => (Circ.wires idealEnvG arrs c).eraseDups.length))
  == [19, 19, 6, 1, 139, 6, 12, 18]

-- …and the MENTIONS census, the second column quoted in the docstring above, so both numbers are
-- pinned rather than only one.  Stage 5: 4198 → 16800.
#guard (idealStagesInst.map (fun c => (Circ.wires idealEnvG arrs c).length))
  == [1236, 1234, 6, 1, 16800, 20, 36, 72]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_program_lowers_through_the_stage_ledger
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_program_certified_at_empty_refs
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_stages_are_not_the_empty_ledger
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.inst_nest_is_the_shipped_program
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.isSkip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst.no_instantiated_stage_is_skip

/-! ══════════════════════════════════════════════════════════════════════════════
    ## §6. ⚠ WHAT IS STILL OPEN

1. **`stagesRealise`.**  No stage's channel is identified with any reference channel here.  §5's
   witness takes `refs := []`, where that field is vacuous, and says so.
2. **The fuels are pinned to 60000.**  §1's `inst_seqAll` is fuel-generic, but §2's list is not;
   a different top-level fuel gives a different (shifted) fuel list.  What is fuel-INDEPENDENT is
   `Semantics.idealQFT_program_lowers_at`, which this module does not subsume.
3. **The environment is `idealEnvG`**, the toy setting.  §0's negative control and §1's toolbox are
   env-generic; §2–§5 are not.
4. **Nothing here is a semantic claim.**  "Lowers" means `toBaseCom` returns a `BaseCom`, not that
   the `BaseCom` computes anything. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNestInst
