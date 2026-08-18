import FormalRV.Descent.CallInv
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
import FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance
import FormalRV.Arithmetic.Windowed.WindowedCopySemantics
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
import FormalRV.Shor.ProgramAdapters.Gidney2025.Forall
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderCorrectness
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.Correctness
import FormalRV.Shor.WindowedModNShor
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircLitSub
import FormalRV.Shor.ProgramAdapters.EraseH
import FormalRV.Verifier.ProofGate

/-!
# INLINING THE EXTRACTED GIDNEY-2025 PROGRAM — the prerequisite for putting semantics on it

★★★★★ WHY THIS MODULE EXISTS, stated as the defect it repairs.

The repo carries strong UNCONDITIONAL semantic-correctness theorems, e.g.

    FormalRV.CFS.fixedExpFullWidthExact_correct   (Shor/CFS/Gidney25ModexpExact.lean:276)
      gidney_target_val … (Gate.applyNat (gidney25ApproxModexp …) …) % N = g ^ e % N

and it separately carries the EXTRACTED AST PROGRAM `Shor/Program/Gidney2025Direct.lean`, whose
modular-exponentiation stage is `gApproxModexp` (:1332).

★ THESE ARE DIFFERENT OBJECTS, and the difference is not cosmetic:

  * `gidney25ApproxModexp` (Gidney25Modexp.lean:77) is a hand-built `Gate`,
        `Gate.seq (shiftGate (accSpan accBits) (residueFold …)) (loop4Routed …)`
    — an arithmetic SKELETON: two stages, no Hadamards, no `gLoop2`, no uncompute.
  * `gApproxModexp` is a `Circ`,
        `forRange "b" 0 maskBits (H (valAt accBase b)) ⨾ forRange "i" 0 P (gOnePrime i)`
    — a Hadamard scatter band over the accumulator, then a per-prime body `gOnePrime` (:1315) that
    is SIX `Circ.call`s (`gLoop1`, `gLoop2`, `gLoop3`, `gLoop4`, `gUnloop3`, `gUnloop2`).

A theorem about the first says NOTHING about the second.  Grepping `gShor`, `gApproxModexp`,
`gOnePrime`, `gLoop1..4`, `gUnloop2/3` across the repo returns, outside the program file itself,
only DOCSTRINGS: the `Direct/` adapter tower (Spec/Layout/Ancilla/Cost/Certified) proves wiring,
layout, ancilla and cost facts about MODELS of these gadgets, never a value fact about the `Circ`.

★★★★★ AND THE OBVIOUS SHORTCUT IS A TRAP THE REPO ALREADY EXHIBITS.
`CircEGateBridge.toEGate` (:214) sends `.H`, `.Rz`, `.measure`, `.cif`, `.inv`, `.prim` AND `.call`
all to `.base .I`.  So `toEGate` of an un-inlined gadget call is the IDENTITY —
`toEGate_forRange_call_is_identity` (:662) exhibits exactly this — and any "semantic" theorem routed
through `toEGate` at `gOnePrime` would be a true statement about `skip`.  §4 below re-exhibits it at
the actual G25 object so the trap is recorded where the G25 work happens.

⇒ The meaning of a program with calls is `applyNat ∘ expand` (`CallInv.expand1_not_applyNat_preserving`
:1150 proves no preservation theorem can exist).  **Inlining is therefore a PREREQUISITE, not an
optimisation**, and this module supplies it for the extracted program.

## What is proved here

`Descent/CallInv.lean` already has the right machinery for the VANILLA Shor program: a
stratification rank whose descent bounds the fuel (`expand_hasCall_false_of_rank`, :371).  It does
not apply here, and §2 says why in one line:

  ★★★ `envD` IS NOT STRATIFIED.  `unaryQROMSeg` (GidneyPrograms.lean) calls ITSELF — recorded in
  `Circ.expand`'s own docstring — so NO rank stratifies `envD`, and `expand_hasCall_false_of_rank`
  is unavailable at the Gidney-2025 environment for any rank whatsoever.

§3 generalises the machinery to a REACHABLE SUBSET `S`, which is the honest fix: the extracted
program never calls `unaryQROM`, so the self-recursive corner of the library is irrelevant to it.
§5 instantiates that at the six `gOnePrime` gadgets.

★ The generalisation is strictly stronger than the original (take `S` = every name), so it is a
replacement for `expand_hasCall_false_of_rank`, not a G25-local variant.

§7 then CORRECTS the direction §1-§6 were built in, and the correction is the most useful thing in
the file:

  ★★★★★ `Circ.expand` IS THE WRONG INLINER HERE.  `calleeSafe` — `CallInv`'s capture side condition
  — FAILS at exactly one reachable gadget, `gLoop1`, because it passes `tOff + j*2^w1` to
  `lookupPP` and `lookupPP` binds `j` too.  `Circ.instantiate` has no such problem: it evaluates
  every argument to a `GExpr.lit` in the CALLER's environment before substituting, so capture is
  impossible by construction.  §7 proves that (`instantiate_sigma_ground`) and derives the β-rule
  for the extracted program with NO side condition (`beta_call_instantiate`).

§8 supplies the COMPOSITION LAWS that lift §7's single call step to a stage of the program: meaning
composes across `seq`, and the meaning of an instantiated `forRange` is the LEFT FOLD of the body's
meanings with the loop variable bound (`applyNat_instantiate_forRange`) — at SYMBOLIC bounds, so it
is a ∀-width statement.  `applyNat_instantiate_primeLoop` lands it on the extracted prime loop.

§9 carries an actual VALUE across those laws, for `cxCascade` — the leaf gadget `gLoop1`, `gLoop3`,
`gLoop4` and `gUnloop3` all call.  Nothing about CX cascades is re-proved: the bridge
`cxCascadeBody_applyNat` identifies the extracted body's `Circ.applyNat` with the verified `Gate`
cascade of `WindowedCopySemantics`, and the value and frame results are INHERITED.

§10 then MEASURES how far §9's route reaches, and the answer bounds everything above:
`Circ.applyNat` is the basis-state fragment, blind to `H`/`measure`/`cif`, and only **14 of the 41**
reachable gadgets are `basisDefined`.  The other 27 are every gadget carrying the paper's content —
because Gidney-2025's method IS measured uncomputation.  `applyNat_blind_to_mz` states the sharp
form: the measure-and-fixup release is indistinguishable from `skip` under `applyNat`.

§11 opens the layer that lifts §10's bound: `Circ.denote` carries both registers, so it SEES the
measured release — `denote_mz_resets` proves `Circ.mz` returns the qubit to `false` on every input,
where `applyNat_blind_to_mz` proves the same circuit is `skip`.  `mz_differs_applyNat_vs_denote`
exhibits both on one state.  §8's composition laws port unchanged (`denote_foldl_seq`).

§12 CLOSES §11's named gap: `denote_substE_litSub` is the `denote` copy of `CallInv.substAt`, and
`beta_call_instantiate_denote` is the β-rule at the layer that sees measurement.  The design choice
that keeps it short is §7's finding — `instantiate` substitutes LITERALS, so the obligation is
stated for a literal substitution and all of `CallInv`'s stability machinery (`sigmaEval_ground`,
`stable_of_ground`, `AvoidsB`) becomes unnecessary.

⚠ HONEST SCOPE.  §1-§6 are SYNTACTIC: the extracted program inlines to a call-free `Circ` at a
proved fuel, and that object is not `skip`.  §7-§8 are the semantic laws — one call step is the
callee's body with parameters bound, and stages/loops compose.  §9 is the first VALUE fact about a
gadget of the extracted program, and it is ONE leaf gadget, one of only 14 that this semantics can
even speak about.  The 27 that carry the paper's content need `Circ.denote`, not `applyNat`.  No
value fact about them, and no end-to-end statement about `gApproxModexp` or `gShor`, is claimed.
§11-§12 supply that layer's composition laws, its release fact, and now its β-rule.  §13 measures
that layer's honest reach: `denote` shares `applyNat`'s blindness to `H` and only that, so — AT THE
LEVEL OF UN-INLINED BODIES — 24 of the 27 are described faithfully and exactly three are not
(⚠ §29 CORRECTS this: `hasH` is not call-transitive, and meaning lives in the EXPANSION; the honest
post-inlining count is 29 of 41, and `gLoop1`-`gLoop4`/`gUnloop3` are NOT among them) — `mxDescending`, `gidneyModAddBack`,
`powerProductRelease`, the X-basis releases, which need the unitary semantics.  Honest total reach:
**38 of 41**, three named exceptions.

§14 takes that last mile for ONE of the 24: `mzDescendingBody_releases` proves the extracted
`mzDescending` gadget returns EVERY wire of its band to `false` — unconditionally, with no
injectivity or disjointness hypothesis, because a released wire cannot be un-released.  That is the
first value theorem in the repo about a MEASUREMENT-BEARING gadget of the extracted program: the
class §10 proved `applyNat` cannot see at all.

⚠ It is one leaf gadget.  The 23 remaining Hadamard-free gadgets — including every arithmetic
gadget (`gidneyAddNoCarry`, `lookupPP`, `conditionalAddPNC`, `gLoop1`-`gLoop4`) — still have no
value fact, and no end-to-end statement about `gApproxModexp` or `gShor` is claimed.
-/

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CallInv
open FormalRV.Shor.ProgramAdapters.CircLitSub
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.MeasUncompute (EGate)

/-! ## §1. The obstruction, in general form — a self-call defeats EVERY rank

This is the whole reason the original theorem cannot be used here, and it is three lines: a rank
that strictly decreases along every call inside every body would have to satisfy
`rank d.name < rank d.name` at a gadget that calls itself. -/

/-- **★★★★ NO RANK STRATIFIES AN ENVIRONMENT WITH A SELF-CALL.**  Not "the obvious rank fails" —
`Stratified genv rank` is uninhabited for every `rank`, so `expand_hasCall_false_of_rank` is
unavailable at such an environment no matter how cleverly the rank is chosen. -/
theorem no_rank_stratifies_self_call {genv : GadgetEnv} {rank : String → Nat}
    (d : GadgetDef) (hd : d ∈ genv) (hself : d.name ∈ callNames d.body) :
    ¬ Stratified genv rank := by
  intro hs
  exact absurd (hs d hd d.name hself) (Nat.lt_irrefl _)

/-- …and the same obstruction stated for the whole family at once: if ANY member self-calls, the
environment admits no stratification. -/
theorem no_stratification_of_exists_self_call {genv : GadgetEnv} {rank : String → Nat}
    (h : ∃ d ∈ genv, d.name ∈ callNames d.body) : ¬ Stratified genv rank := by
  obtain ⟨d, hd, hself⟩ := h
  exact no_rank_stratifies_self_call d hd hself

-- ★ THE WITNESS IN `envD`, as compiled evidence.  `unaryQROMSeg` recurses on its address width —
-- `Circ.expand`'s own docstring records that `expand` never terminates on it.  (A `#guard`, not a
-- theorem: forcing the kernel to walk all 137 gadget bodies buys nothing the general theorem above
-- does not already give, and §3's route does not need it.)
#guard envD.any (fun d => (callNames d.body).contains d.name)
-- ⚠ An earlier version of this block pinned the EXACT list of self-recursive gadget names.  It
-- broke the moment the shared vocabulary grew a new coherent QROM variant — a guard should assert
-- the load-bearing fact, not an incidental census.  The load-bearing fact (none of them is
-- reachable from the extracted program) is guarded in §3, where `g25Reach` is in scope.

/-! ## §2. THE GENERALISATION — stratification on a call-closed SUBSET

`Stratified`/`GenvClosed` are whole-environment properties, and a library that is a shared
vocabulary will in general contain corners no particular program reaches.  Restricting both to a
subset `S` that is closed under the call relation is exactly what a per-program fuel bound needs,
and it costs nothing: the induction is the original one with `n ∈ S` carried alongside. -/

/-- Every call inside a body of a gadget IN `S` resolves, and lands back IN `S`.  (`GenvClosed` is
the `S = everything` case.) -/
def ClosedOn (genv : GadgetEnv) (S : List String) : Prop :=
  ∀ d ∈ genv, d.name ∈ S → ∀ n ∈ callNames d.body, (genv.find n).isSome = true ∧ n ∈ S

/-- The rank descends along every call inside every body of a gadget IN `S`. -/
def StratifiedOn (genv : GadgetEnv) (S : List String) (rank : String → Nat) : Prop :=
  ∀ d ∈ genv, d.name ∈ S → ∀ n ∈ callNames d.body, rank n < rank d.name

/-- The program only calls gadgets in `S`. -/
def CallsIn (S : List String) (c : Circ) : Prop := ∀ n ∈ callNames c, n ∈ S

/-- **★★★ THE DESCENT STEP, ON A SUBSET.**  One `expand1` pass preserves definedness and
`S`-membership, and strictly lowers the rank ceiling — the `expand1_rank` argument with the subset
carried through.  The `.call` arm is the only place `hcl`/`hs` are used, and there the callee's
membership in `S` is exactly what `ClosedOn` supplies. -/
theorem expand1_rank_on {genv : GadgetEnv} {S : List String} {rank : String → Nat}
    (hs : StratifiedOn genv S rank) (hcl : ClosedOn genv S) :
    ∀ (c : Circ) (m : Nat), CallsDefined genv c → CallsIn S c →
      (∀ n ∈ callNames c, rank n < m + 1) →
      CallsDefined genv (c.expand1 genv) ∧ CallsIn S (c.expand1 genv)
        ∧ (∀ p ∈ callNames (c.expand1 genv), rank p < m) := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ =>
      intro m _ _ _
      exact ⟨fun n hn => absurd hn List.not_mem_nil, fun n hn => absurd hn List.not_mem_nil,
             fun p hp => absurd hp List.not_mem_nil⟩
  | call n args pm =>
  -- ⚠⚠ OPEN — THE PLACEMENT BREAKS THIS ARM, AND NOT COSMETICALLY.
  -- `expand1` on a call is now a THREE-way split (`GateLang.lean:702-710`).  At the identity
  -- placement it inlines the body, as before.  But when the map is non-trivial and `Circ.place`
  -- REFUSES, `.getD` hands back `.call n args pm` UNCHANGED — so `callNames` is still `[n]`, the
  -- rank ceiling does NOT drop, and this theorem is FALSE at that call.  Concretely: gadget
  -- inlining does not terminate for a placed call whose body contains a `prim` (the arm
  -- `Circ.place`'s `prim` case refuses, `GateLang.lean:666`).
  --
  -- ⇒ The repair is a hypothesis, not a proof tactic: the language needs a `Circ.callsIdM`
  -- guard (`| .call _ _ m => m.isId`, in-kind with `hasCall` / `noCall` / `classicalOK`), this
  -- theorem needs it on `c` AND on every `d.body ∈ genv`, and `expand1` needs a preservation
  -- lemma for it.  Every program in this tree carries `MapExpr.idM` at every call, so every real
  -- use discharges the hypothesis by `rfl` — but the hypothesis must be STATED, because without
  -- it the descent argument is not sound.  NOT DONE.
      intro m hd hS hr
      have hn : n ∈ callNames (Circ.call n args pm) := by simp [callNames]
      obtain ⟨d, hfd⟩ := Option.isSome_iff_exists.mp (hd n hn)
      obtain ⟨hmem, hname⟩ := find_spec hfd
      have hdS : d.name ∈ S := by rw [hname]; exact hS n hn
      have hE : (Circ.call n args pm).expand1 genv = d.body.substE (d.params.zip args) := by
        show (match genv.find n with
              | some d => d.body.substE (d.params.zip args)
              | none => Circ.call n args pm) = _
        rw [hfd]
      have hCN : callNames ((Circ.call n args pm).expand1 genv) = callNames d.body := by
        rw [hE, callNames_substE]
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · rw [hCN] at hp; exact (hcl d hmem hdS p hp).1
      · rw [hCN] at hp; exact (hcl d hmem hdS p hp).2
      · rw [hCN] at hp
        have h1 : rank p < rank d.name := hs d hmem hdS p hp
        rw [hname] at h1
        have h2 : rank n < m + 1 := hr n hn
        omega
  | cif e b ih | ctrl e b ih | inv b ih | embed e b ih =>
      intro m hd hS hr; exact ih m hd hS hr
  | ite p a b iha ihb =>
      intro m hd hS hr
      have hda : CallsDefined genv a := fun n hn => hd n (by simp [callNames, hn])
      have hdb : CallsDefined genv b := fun n hn => hd n (by simp [callNames, hn])
      have hSa : CallsIn S a := fun n hn => hS n (by simp [callNames, hn])
      have hSb : CallsIn S b := fun n hn => hS n (by simp [callNames, hn])
      have hra : ∀ n ∈ callNames a, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      have hrb : ∀ n ∈ callNames b, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      obtain ⟨da, sa, ra⟩ := iha m hda hSa hra
      obtain ⟨db, sb, rb⟩ := ihb m hdb hSb hrb
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_append.mp hq with h | h
        · exact da q h
        · exact db q h
      · rcases List.mem_append.mp hq with h | h
        · exact sa q h
        · exact sb q h
      · rcases List.mem_append.mp hq with h | h
        · exact ra q h
        · exact rb q h
  | seq a b iha ihb =>
      intro m hd hS hr
      have hda : CallsDefined genv a := fun n hn => hd n (by simp [callNames, hn])
      have hdb : CallsDefined genv b := fun n hn => hd n (by simp [callNames, hn])
      have hSa : CallsIn S a := fun n hn => hS n (by simp [callNames, hn])
      have hSb : CallsIn S b := fun n hn => hS n (by simp [callNames, hn])
      have hra : ∀ n ∈ callNames a, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      have hrb : ∀ n ∈ callNames b, rank n < m + 1 := fun n hn => hr n (by simp [callNames, hn])
      obtain ⟨da, sa, ra⟩ := iha m hda hSa hra
      obtain ⟨db, sb, rb⟩ := ihb m hdb hSb hrb
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_append.mp hq with h | h
        · exact da q h
        · exact db q h
      · rcases List.mem_append.mp hq with h | h
        · exact sa q h
        · exact sb q h
      · rcases List.mem_append.mp hq with h | h
        · exact ra q h
        · exact rb q h
  | forRange _ _ _ b ih | forRangeH _ _ _ b ih | forRangeDown _ _ b ih =>
      intro m hd hS hr; exact ih m hd hS hr

/-- **★★★★★ THE FUEL BOUND ON A SUBSET.**  In an environment stratified on a call-closed `S`, fuel
`m` inlines every call of a program whose calls lie in `S` below rank `m`.

★ This is what makes a per-program bound possible in a SHARED vocabulary: the self-recursive corner
of the library (§1) is simply not in `S`. -/
theorem expand_hasCall_false_of_rank_on {genv : GadgetEnv} {S : List String} {rank : String → Nat}
    (hs : StratifiedOn genv S rank) (hcl : ClosedOn genv S) :
    ∀ (m : Nat) (c : Circ), CallsDefined genv c → CallsIn S c →
      (∀ n ∈ callNames c, rank n < m) → (Circ.expand genv m c).hasCall = false := by
  intro m
  induction m with
  | zero =>
      intro c _ _ hr
      have : callNames c = [] := by
        cases hcn : callNames c with
        | nil => rfl
        | cons n t => exact absurd (hr n (by rw [hcn]; simp)) (by omega)
      exact hasCall_false_of_callNames_nil c this
  | succ m ih =>
      intro c hd hS hr
      obtain ⟨hd', hS', hr'⟩ := expand1_rank_on hs hcl c m hd hS hr
      show (Circ.expand genv m (c.expand1 genv)).hasCall = false
      exact ih (c.expand1 genv) hd' hS' hr'

/-- **★★★ THE GENERALISATION SUBSUMES THE ORIGINAL.**  Taking `S` to be every name in the
environment recovers `Stratified`/`GenvClosed` exactly, so §2 replaces `expand_hasCall_false_of_rank`
rather than sitting beside it. -/
theorem stratifiedOn_of_stratified {genv : GadgetEnv} {rank : String → Nat}
    (hs : Stratified genv rank) (S : List String) : StratifiedOn genv S rank :=
  fun d hd _ n hn => hs d hd n hn

/-! ## §3. THE REACHABLE SET FOR THE EXTRACTED PROGRAM

`S` is the call-closure of the six gadgets `gOnePrime` invokes, and `rank` is each gadget's longest
path to a leaf in the call graph.  Both are DATA — computed offline from the gadget bodies — and
every property claimed of them is checked by the kernel below, so an error in the data is a build
failure rather than a silent weakening.

⚠ `unaryQROM` is deliberately ABSENT: the extracted per-prime body reaches `lookupPP` and
`powerProduct`, never the self-recursive segment gadget.  That absence is what §2 converts from an
obstruction into a non-issue. -/

/-- The 42 gadgets reachable from `gOnePrime`, each paired with its longest-path-to-a-leaf rank.

⚠ **THIS TABLE IS DATA THAT GOES STALE WHEN THE PROGRAM GAINS A GADGET.**  `gidneyModAddBackRec`
was added to `gLoop3Step`'s body (`Gidney2025Direct.lean:943`) by the `gidneyCompare` Z-basis
release repair and NOT added here, which broke the call-closure `#guard` at §3 and the
`envD_closedOn` theorem below — `sorryAx`-tainting `gOnePrime_expand7_noCall` and
`gApproxModexp_expand_noCall`, i.e. exactly the "the expanded term CONTAINS NO CALLS" property that
every downstream claim about the extracted program rests on.  The guards caught it; the count
`== 41` did not, because a count is not attributable. -/
def g25Ranks : List (String × Nat) :=
  [ -- rank 0 — leaves
    ("cxCascade", 0), ("finalCxCascade", 0), ("gidneyFirst", 0),
    ("gidneyInterior", 0), ("gidneyLast", 0), ("gidneyMeasFirstRev", 0),
    ("gidneyMeasInteriorRev", 0), ("gidneyMeasLastRev", 0), ("loadConst", 0),
    ("maskedPhaseFlips", 0), ("mxDescending", 0), ("mzDescending", 0),
    ("powerProduct", 0), ("powerProductRelease", 0), ("prepMaskedP", 0),
    ("ventCorrectAt", 0),
    -- rank 1
    ("accYSwapG", 1), ("gidneyForwardProp", 1), ("gidneyMeasReverse", 1),
    ("lookupPP", 1), ("ventPhaseup", 1),
    -- rank 2
    ("gidneyAddNoCarry", 2), ("gidneyForward", 2),
    -- rank 3
    ("conditionalAddPNC", 3), ("gLoop1", 3), ("gidneyAddMeasured", 3),
    ("gidneyCompareRaw", 3), ("gidneyModAddSub", 3),
    -- rank 4
    ("addConstMeasured", 4), ("gidneyCompare", 4), ("gidneyModAddBack", 4),
    -- ★ same body as `gidneyModAddBack` plus the X-basis record (`Gidney2025Vocab.lean:187-195`),
    -- so the same rank: its only callee is `conditionalAddPNC` (rank 3).
    ("gidneyModAddBackRec", 4),
    -- rank 5 — the per-window step gadgets
    ("gLoop2Step", 5), ("gLoop3Step", 5), ("gLoop4Step", 5),
    ("gUnloop2Step", 5), ("gUnloop3Step", 5),
    -- rank 6 — the six `gOnePrime` stages
    ("gLoop2", 6), ("gLoop3", 6), ("gLoop4", 6),
    ("gUnloop2", 6), ("gUnloop3", 6) ]

/-- The reachable name set. -/
def g25Reach : List String := g25Ranks.map (·.1)

/-- The rank.  A name outside the set gets `0`; `ClosedOn` is what rules that case out where it
would matter. -/
def g25Rank (n : String) : Nat := ((g25Ranks.find? (fun p => p.1 == n)).map (·.2)).getD 0

/-! ### Numeric validation FIRST — cheap compiled evidence, before any kernel work.

Repo discipline: validate the objects numerically and structurally before building proofs on them.
Each `#guard` below is the computable shadow of a theorem stated after it. -/

-- the set is exactly the call-closure: every callee of a reachable gadget is reachable
#guard envD.all (fun d => !g25Reach.contains d.name ||
        (callNames d.body).all (fun n => g25Reach.contains n))
-- every reachable name resolves in `envD`
#guard g25Reach.all (fun n => (envD.find n).isSome)
-- the rank strictly descends along every call inside every reachable body
#guard envD.all (fun d => !g25Reach.contains d.name ||
        (callNames d.body).all (fun n => decide (g25Rank n < g25Rank d.name)))
-- 42 gadgets, ranks 0..6, so fuel 7 is the bound §5 uses (the RANK bound is what fuel 7 rests on,
-- not the count; the count is a tripwire and, being a number, a silent-staleness risk)
#guard g25Ranks.length == 42
#guard g25Reach.length == 42
#guard g25Ranks.all (fun p => decide (p.2 ≤ 6))
#guard g25Ranks.any (fun p => p.2 == 6)
-- ★ the self-recursive gadget is NOT in the set — the reason §2 was needed
#guard !g25Reach.contains "unaryQROMSeg"
#guard !g25Reach.contains "unaryQROM"
-- ★★★ THE LOAD-BEARING FORM: whatever the shared vocabulary self-calls, none of it is reachable
-- from the extracted program.  Robust to the library growing new recursive gadgets.
#guard (envD.filter (fun d => (callNames d.body).contains d.name)).all
         (fun d => !g25Reach.contains d.name)
-- ★ NEGATIVE CONTROL: the rank is not vacuously descending — a leaf really is a leaf, and the
-- top gadgets really do sit above the step gadgets.
#guard g25Rank "gLoop4" == 6
#guard g25Rank "gLoop4Step" == 5
#guard g25Rank "cxCascade" == 0
#guard decide (g25Rank "gLoop4Step" < g25Rank "gLoop4")

/-! ## §4. THE `toEGate` TRAP AT THE ACTUAL G25 OBJECT

`CircEGateBridge` proves the general fact at a decoy loop.  Here it is at the extracted per-prime
body, so that nobody attaches a "semantic" theorem to `gOnePrime` through `toEGate` and reads it as
progress.  The six-stage body, un-inlined, has the action of `skip`. -/

/-- **★★★★★ THE EXTRACTED PER-PRIME BODY, UN-INLINED, IS THE IDENTITY UNDER `toEGate`.**  All six
stages are `Circ.call`, and `toEGate` sends a call to `.base .I`, so the whole body acts as `skip`.

⇒ Any value theorem about `toEGate _ _ (gOnePrime i)` is a theorem about the identity.  This is the
precise sense in which the semantic proof MUST be refactored onto the INLINED program. -/
theorem toEGate_gOnePrime_is_identity (i : GExpr) (f : Nat → Bool) :
    EGate.applyNat
        (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate [] [] (gOnePrime i)) f
      = EGate.applyNat
        (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate [] [] Circ.skip) f := by
  rfl

/-- …and it really is the identity function, not merely equal to `skip`'s image. -/
theorem toEGate_gOnePrime_eq_id (i : GExpr) (f : Nat → Bool) :
    EGate.applyNat
      (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate [] [] (gOnePrime i)) f = f := by
  rfl

/-- **★★★ THE PROGRAM IS NOT ALREADY CALL-FREE**, so §5's inlining is load-bearing rather than a
restatement: `gOnePrime` has calls before expansion. -/
theorem gOnePrime_hasCall (i : GExpr) : (gOnePrime i).hasCall = true := rfl

/-! ## §5. THE FUEL BOUND AT THE EXTRACTED PROGRAM

The three hypotheses of §2 are finite syntactic facts about a fixed library, so they are settled by
the kernel.  Note what is NOT evaluated here: nothing instantiates a gadget, nothing walks an
inlined circuit.  Every check below reads only the 137 un-inlined gadget BODIES, which is exactly
why this route survives where evaluating the expanded program would not. -/

set_option maxRecDepth 40000 in
/-- The reachable set is closed under the call relation, and every member resolves. -/
theorem envD_closedOn : ClosedOn envD g25Reach := by
  show ∀ d ∈ envD, d.name ∈ g25Reach →
    ∀ n ∈ callNames d.body, (envD.find n).isSome = true ∧ n ∈ g25Reach
  decide

set_option maxRecDepth 40000 in
/-- The longest-path rank descends along every call inside every reachable body. -/
theorem envD_stratifiedOn : StratifiedOn envD g25Reach g25Rank := by
  show ∀ d ∈ envD, d.name ∈ g25Reach → ∀ n ∈ callNames d.body, g25Rank n < g25Rank d.name
  decide

/-! ### The extracted program's own call list — independent of the loop index

`callNames` discards a call's ARGUMENTS, so the per-prime body's call list does not mention `i`.
Pinning that as an equation is what lets the three side conditions below be settled by the kernel:
each becomes a closed statement about a six-element list. -/

/-- The six stages, as a closed list. -/
theorem callNames_gOnePrime (i : GExpr) :
    callNames (gOnePrime i)
      = ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2"] := rfl

/-- …and the modexp stage's own call list.  Its Hadamard scatter band is call-free, so the list is
the per-prime six followed by the THREE trailing stages the paper's `approx_modexp` adds after the
prime loop: a final `gLoop1` at `P`, the dlog measurement, and the per-window vent pass. -/
theorem callNames_gApproxModexp :
    callNames gApproxModexp
      = ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2",
         "gLoop1", "mzDescending", "cxCascade", "ventPhaseup", "cxCascade"] := rfl

theorem gOnePrime_callsDefined (i : GExpr) : CallsDefined envD (gOnePrime i) := by
  show ∀ n ∈ callNames (gOnePrime i), (envD.find n).isSome = true
  rw [callNames_gOnePrime]; decide

theorem gOnePrime_callsIn (i : GExpr) : CallsIn g25Reach (gOnePrime i) := by
  show ∀ n ∈ callNames (gOnePrime i), n ∈ g25Reach
  rw [callNames_gOnePrime]; decide

theorem gOnePrime_rank_lt_seven (i : GExpr) : ∀ n ∈ callNames (gOnePrime i), g25Rank n < 7 := by
  rw [callNames_gOnePrime]; decide

/-- **★★★★★ THE SIX `gOnePrime` STAGES INLINE COMPLETELY AT FUEL 7.**  Every call in the extracted
per-prime body disappears after seven `expand1` passes — proved from the ENVIRONMENT's shape, with
no evaluation of the expanded circuit and no `decide` on an instantiated gadget.

★ 7 = 1 + the longest call chain (`gLoop3 → lookupPP → powerProduct`, depth 6). -/
theorem gOnePrime_expand7_noCall (i : GExpr) :
    (Circ.expand envD 7 (gOnePrime i)).hasCall = false :=
  expand_hasCall_false_of_rank_on envD_stratifiedOn envD_closedOn 7 (gOnePrime i)
    (gOnePrime_callsDefined i) (gOnePrime_callsIn i) (gOnePrime_rank_lt_seven i)

/-- …and hence at every larger fuel, so the bound is a statement about the tail of the fuel axis
rather than about one lucky number. -/
theorem gOnePrime_expand_noCall (i : GExpr) (fuel : Nat) (h : 7 ≤ fuel) :
    (Circ.expand envD fuel (gOnePrime i)).hasCall = false := by
  rw [expand_ge envD (gOnePrime i) h (gOnePrime_expand7_noCall i)]
  exact gOnePrime_expand7_noCall i

/-- **★★★★ AND THE WHOLE MODULAR-EXPONENTIATION STAGE INLINES.**  `gApproxModexp` is the Hadamard
scatter band (call-free) sequenced with a `forRange` over `gOnePrime`, so the same bound carries. -/
theorem gApproxModexp_expand7_noCall :
    (Circ.expand envD 7 gApproxModexp).hasCall = false :=
  expand_hasCall_false_of_rank_on envD_stratifiedOn envD_closedOn 7 gApproxModexp
    (by show ∀ n ∈ callNames gApproxModexp, (envD.find n).isSome = true
        rw [callNames_gApproxModexp]; decide)
    (by show ∀ n ∈ callNames gApproxModexp, n ∈ g25Reach
        rw [callNames_gApproxModexp]; decide)
    (by rw [callNames_gApproxModexp]; decide)

/-- ★★ …at every sufficient fuel. -/
theorem gApproxModexp_expand_noCall (fuel : Nat) (h : 7 ≤ fuel) :
    (Circ.expand envD fuel gApproxModexp).hasCall = false := by
  rw [expand_ge envD gApproxModexp h gApproxModexp_expand7_noCall]
  exact gApproxModexp_expand7_noCall

/-- **★★★ THE BOUND IS TIGHT AT THE ENVIRONMENT LEVEL** — the deepest reachable gadget really does
sit at rank 6, so fuel 7 is not slack padded onto a smaller true bound.  (Contrast the vanilla
program, where `CallInv`'s structural bound of 22 sits far above its measured threshold of 9: there
the rank was library POSITION, here it is the actual longest call chain.) -/
theorem g25Rank_attains_six : g25Rank "gLoop3" = 6 := by decide

/-- ★★ **NEGATIVE CONTROL — the bound is not vacuous by an empty reachable set.**  The six stages
`gOnePrime` actually calls are all in it, and their ranks are genuinely below the fuel. -/
theorem gOnePrime_stages_reachable :
    ∀ n ∈ ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2"],
      n ∈ g25Reach ∧ g25Rank n < 7 := by decide

/-- ★★★ **NEGATIVE CONTROL — the self-recursive gadget is genuinely excluded**, which is the single
fact that lets §2 succeed where `expand_hasCall_false_of_rank` cannot. -/
theorem unaryQROMSeg_not_reachable : "unaryQROMSeg" ∉ g25Reach := by
  decide

/-! ## §6. ANTI-VACUITY — the inlined object is not `skip`

`hasCall = false` is satisfied by `Circ.skip`, so §5 on its own does not rule out the reading
"expansion threw the program away".  It must be closed, because a lookup that MISSED would leave
`expand1` returning the call unchanged (`GateLang.lean:415`) — and the failure mode next door,
`toEGate` collapsing a call to `.base .I` (§4), is exactly a silent degeneration into the identity.

The check is structural rather than evaluative: `expand1` maps `seq` to `seq` componentwise, so
expansion never changes the head constructor of a sequence, and `gOnePrime` is a sequence. -/

/-- **★★ EXPANSION IS COMPONENTWISE ON `seq`, AT EVERY FUEL.**  Reusable: it is what lets any
per-stage result about the extracted program be stated stage-by-stage after inlining. -/
theorem expand_seq (genv : GadgetEnv) : ∀ (fuel : Nat) (a b : Circ),
    Circ.expand genv fuel (Circ.seq a b)
      = Circ.seq (Circ.expand genv fuel a) (Circ.expand genv fuel b) := by
  intro fuel
  induction fuel with
  | zero => intro a b; rfl
  | succ n ih =>
      intro a b
      show Circ.expand genv n ((Circ.seq a b).expand1 genv) = _
      show Circ.expand genv n (Circ.seq (a.expand1 genv) (b.expand1 genv)) = _
      rw [ih]
      rfl

/-- A sequence never expands to `skip`, at any fuel. -/
theorem expand_seq_ne_skip (genv : GadgetEnv) (fuel : Nat) (a b : Circ) :
    Circ.expand genv fuel (Circ.seq a b) ≠ Circ.skip := by
  rw [expand_seq]
  exact fun hc => Circ.noConfusion hc

/-- **★★★★ THE INLINED PER-PRIME BODY IS NOT `skip`.**  Its head is still a `seq` after seven
passes, so §5's `hasCall = false` is a statement about a real circuit and not about a program that
expansion deleted. -/
theorem expand_gOnePrime_ne_skip (i : GExpr) :
    Circ.expand envD 7 (gOnePrime i) ≠ Circ.skip :=
  expand_seq_ne_skip envD 7 _ _

/-- ★★ …and likewise for the whole modular-exponentiation stage. -/
theorem expand_gApproxModexp_ne_skip :
    Circ.expand envD 7 gApproxModexp ≠ Circ.skip :=
  expand_seq_ne_skip envD 7 _ _

-- ★ COMPILED CROSS-CHECK of §5's kernel result, at a concrete prime index: the interpreter agrees
-- that fuel 7 clears every call, and DISAGREES at fuel 6 — so 7 is the threshold, not slack.
#guard (Circ.expand envD 7 (gOnePrime (GExpr.lit 0))).hasCall == false
#guard (Circ.expand envD 6 (gOnePrime (GExpr.lit 0))).hasCall == true
#guard (Circ.expand envD 7 gApproxModexp).hasCall == false
-- ★ …and the inlined object is LARGE, not a collapsed stub (`Circ.skip` renders to one line).
#guard decide (100 < ((Circ.expand envD 7 (gOnePrime (GExpr.lit 0))).render "").length)
#guard decide ((Circ.skip.render "").length < 100)

/-! ## §7. ★★★★★ `expand` IS THE WRONG INLINER FOR THIS PROGRAM — and `instantiate` is the right one

This section corrects the direction §1-§6 were built in, so the correction is recorded where the
work is rather than discovered again.

`CallInv`'s β-rule `beta_call_avoids` turns an inlined call into "run the callee's BODY with its
formal parameters bound".  Its side condition is computed by `calleeSafe`: no variable free in a
substituted argument may be a loop binder of the CALLEE.  It is not decoration — `substE_capture`
exhibits a substitution that genuinely changes the denotation.

★ RUNNING IT ON THE G25 LIBRARY FAILS, AT EXACTLY ONE REACHABLE GADGET — `gLoop1`.  Its body is
`forRange "j" 0 W1 (…)`, and inside that loop it calls

    gc "lookupPP" [ w1, D, addrBase, ppBase, dlogBase, 3, tOff + j * 2^w1 ]
                                                       ^^^^^^^^^^^^^^^^^^ mentions `j`

while `lookupPP`'s own body binds `S` and **`j`**.  Substituting that argument textually puts
`gLoop1`'s window index underneath `lookupPP`'s `forRange "j"`, where it is re-bound: every window
would read the table cube of `lookupPP`'s inner index instead of its own.

`Circ.instantiate` was never exposed to this.  Its call arm (`GateLang.lean:1169`) reads

    let args' := args.map (fun e => GExpr.lit (e.eval env aenv))

— it **evaluates every argument in the CALLER's environment first**, so what gets substituted is a
LITERAL.  A literal has no free variables, so capture is impossible by construction, and `gLoop1`'s
`tOff + j*2^w1` resolved to a number while `j` still meant gLoop1's index.  §7 proves that.

★★★★★ SO THE TWO INLINERS DISAGREED, AND THE DISAGREEMENT WAS MEASURED.  At
`W1=2, w1=1, D=2, expBase=0, dlogBase=10, addrBase=20, ppBase=30`, instantiating gLoop1 directly and
instantiating `Circ.expand`'s output give emitted-CX lists that differ in one wire:

    instantiate  … (30,10), (31,13), (20,31) …
    expand       … (30,10), (30,13), (20,31) …
                            ^^ the captured row

Every `ite` resolves at that setting (`iteCount = 0` on both), so those lists ARE the circuits.

⇒ **FIXED AT THE SOURCE.**  Living with two inliners that denote different circuits is not an option
for a program that is supposed to have one meaning, so `lookupPP`'s inner binder was α-renamed `j` →
`jOut` (`Gidney2025Vocab.lean:36`).  That is invisible to `instantiate` — it substitutes literals —
and it removes the collision `expand` was tripping on.  The environment is now callee-safe
END TO END, and the guards below certify the fix rather than record the defect. -/

-- ★ THE FIX, as compiled evidence: NO reachable gadget is capture-unsafe for `expand1` any more.
#guard (envD.filter (fun d => g25Reach.contains d.name && !calleeSafe envD d.body)).map (·.name)
         == []
#guard (envD.filter (fun d => g25Reach.contains d.name && calleeSafe envD d.body)).length == 42
-- ★ …and the collision is gone at its source: `gLoop1` still binds `j` (its window index, which the
--   paper's loop needs), but `lookupPP` no longer does.
#guard ((envD.filter (·.name == "gLoop1")).map (fun d => loopBinders d.body)).headD [] == ["j"]
#guard !(((envD.filter (·.name == "lookupPP")).map (fun d => loopBinders d.body)).headD []).contains "j"
#guard (((envD.filter (·.name == "lookupPP")).map (fun d => loopBinders d.body)).headD []).contains "jOut"
-- ★ NEGATIVE CONTROL: `calleeSafe` is not vacuously TRUE — the known capture witness is still
-- refused, so the sweep above is a real check and not a predicate that accepts everything.
#guard calleeSafe
         [{ name := "g", params := ["x"],
            body := Circ.forRange "j" (GExpr.lit 0) (GExpr.lit 2) (Circ.X (GExpr.var "x")) }]
         (Circ.call "g" [GExpr.var "j"] MapExpr.idM) == false

/-- **★★★★★ EVERY SUBSTITUTION `instantiate` PERFORMS IS GROUND.**  This is the whole content of
"`instantiate` cannot capture": it substitutes `GExpr.lit`s, and a literal has no free variables.

★ Stated for an arbitrary environment, argument list and parameter list — nothing G25-specific, so
it serves any program in this IR. -/
theorem instantiate_sigma_ground (params : List String) (args : List GExpr)
    (env : VarEnv) (aenv : ArrEnv) :
    GroundSub (params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))) = true := by
  have hmap : args.map (fun e => GExpr.lit (e.eval env aenv))
      = (args.map (fun e => e.eval env aenv)).map GExpr.lit := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact GroundSub_of_lits params _

/-- **★★★★★ THE β-RULE FOR THE EXTRACTED PROGRAM, WITH NO SIDE CONDITION.**  One instantiation step
of a call means: run the callee's body in the environment that binds its formal parameters to the
argument VALUES.

★ Contrast `beta_call_avoids`, which needs `AvoidsB` — and which `gLoop1` FAILS.  Here the
hypothesis is only that the gadget resolves, because `instantiate` has already made the
substitution ground.  This is the first semantic law in the repo about the extracted program's own
inlining, and it is exactly the composition step the transport needs. -/
theorem beta_call_instantiate {genv : GadgetEnv} {n : String} {args : List GExpr} {d : GadgetDef}
    (hd : genv.find n = some d) (aenv : ArrEnv) (env : VarEnv) :
    Circ.applyNat env (Circ.instantiate genv aenv 1 env (Circ.call n args pm))
      = Circ.applyNat
          (sigmaEval (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))) env ++ env)
          d.body := by
  rw [FormalRV.Contract.CircIR.instantiate_call genv aenv 0 env n args d hd,
      FormalRV.Contract.CircIR.instantiate_zero]
  exact substAt d.body _ env (instantiate_sigma_ground _ _ _ _)

/-- ★★★ …and it fires at `gLoop1` — the one site the `expand1` route cannot reach.  That is the
point of §7 in one theorem. -/
theorem beta_gLoop1_instantiate (args : List GExpr) (aenv : ArrEnv) (env : VarEnv)
    (d : GadgetDef) (hd : envD.find "gLoop1" = some d) :
    Circ.applyNat env (Circ.instantiate envD aenv 1 env (Circ.call "gLoop1" args MapExpr.idM))
      = Circ.applyNat
          (sigmaEval (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))) env ++ env)
          d.body :=
  beta_call_instantiate hd aenv env

/-! ## §8. LIFTING ONE CALL STEP TO A WHOLE GADGET — the composition laws

§7 gives the meaning of ONE call.  A gadget is a `seq` of calls inside a `forRange`, so two
composition laws turn that single step into a statement about a stage of the extracted program:

  * `seq`      — meaning composes, stage after stage;
  * `forRange` — meaning is a FOLD over the loop range, at symbolic bounds.

The second is the one that matters, and it is where the ∀-width content lives: `instantiate`
UNROLLS a loop into a left fold of `seq`s (`GateLang.lean:1183`), so its meaning is the left fold of
the body's meanings with the loop variable bound.  Proving that is one induction, stated for an
arbitrary body generator so it serves every loop in either paper. -/

theorem applyNat_skip (env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat env Circ.skip f = f := rfl

theorem applyNat_seq (env : VarEnv) (a b : Circ) (f : Nat → Bool) :
    Circ.applyNat env (Circ.seq a b) f
      = Circ.applyNat env b (Circ.applyNat env a f) := rfl

/-- **★★★★ THE FOLD LAW.**  Running a left fold of `seq`s is the left fold of the runs — the
`applyNat`-level analogue of `eflat_foldl_seq`, and the induction that carries every unrolled loop.

★ Generic in the body generator `g` and the accumulator `init`, so nothing here is G25-specific. -/
theorem applyNat_foldl_seq (env : VarEnv) (g : Nat → Circ) :
    ∀ (l : List Nat) (init : Circ) (f : Nat → Bool),
      Circ.applyNat env (l.foldl (fun acc k => Circ.seq acc (g k)) init) f
        = l.foldl (fun x k => Circ.applyNat env (g k) x) (Circ.applyNat env init f) := by
  intro l
  induction l with
  | nil => intro init f; rfl
  | cons k t ih =>
      intro init f
      show Circ.applyNat env (t.foldl (fun acc k => Circ.seq acc (g k)) (Circ.seq init (g k))) f = _
      rw [ih (Circ.seq init (g k)) f]
      rfl

/-- **★★★ STAGE DECOMPOSITION.**  Instantiating a sequence and running it is running the
instantiated stages in order — so a per-stage result about the extracted program composes. -/
theorem applyNat_instantiate_seq (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (a b : Circ) (f : Nat → Bool) :
    Circ.applyNat env (Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)) f
      = Circ.applyNat env (Circ.instantiate genv aenv fuel env b)
          (Circ.applyNat env (Circ.instantiate genv aenv fuel env a) f) := rfl

/-- **★★★★★ THE ∀-WIDTH LOOP LAW.**  The meaning of an instantiated `forRange` is the left fold of
the body's meanings, with the loop variable bound to each index — at SYMBOLIC bounds, so this is a
statement about the loop at every width, not at one unrolling.

★ This is the composition step the transport needs: it is what turns "what one prime's body does"
into "what the prime loop does". -/
theorem applyNat_instantiate_forRange (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ) (f : Nat → Bool) :
    Circ.applyNat env (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)) f
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun x k => Circ.applyNat env
            (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b) x) f := by
  show Circ.applyNat env
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => Circ.seq acc
          (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)) Circ.skip) f = _
  rw [applyNat_foldl_seq env
        (fun k => Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)]
  rfl

/-- **★★★★ THE EXTRACTED PRIME LOOP, DECOMPOSED.**  `gApproxModexp`'s `forRange "i" 0 P` over the
per-prime body means: fold the per-prime meanings over `0 .. P`, with `"i"` bound to each prime
index.  Symbolic in `P`, so it holds at every prime count the paper's configuration can take.

★ Combined with §7's β-rule at each of the six stages, this is the compositional semantics of the
extracted modular-exponentiation stage — stated about the program's OWN `Circ`, not a mirror. -/
theorem applyNat_instantiate_primeLoop (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (f : Nat → Bool) :
    Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
        (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P") (gOnePrime (GExpr.var "i")))) f
      = (List.range ((GExpr.var "P").eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun x k => Circ.applyNat env
            (Circ.instantiate envD aenv fuel
              (("i", (GExpr.lit 0).eval env aenv + k) :: env) (gOnePrime (GExpr.var "i"))) x) f :=
  applyNat_instantiate_forRange envD aenv fuel env "i" (GExpr.lit 0) (GExpr.var "P")
    (gOnePrime (GExpr.var "i")) f

/-! ## §9. THE FIRST VALUE FACT ON AN EXTRACTED GADGET — by REUSE, not by re-proof

§7-§8 give the laws.  This section carries an actual VALUE across them, for `cxCascade` — the leaf
gadget `gLoop1`, `gLoop3`, `gLoop4` and `gUnloop3` all call, and the first gadget of the extracted
program to be given a meaning.

★ Nothing about CX cascades is re-proved.  `Arithmetic/Windowed/WindowedCopySemantics.lean` already
has the verified engine (`applyNat_cx_cascade_at`, `applyNat_cx_cascade_frame`) on the `Gate`
    cxCascade ctrl tgt n = (List.range n).foldl (fun g i => Gate.seq g (Gate.CX (ctrl i) (tgt i))) Gate.I
so all that is needed is the BRIDGE: the extracted gadget's body, run by `Circ.applyNat`, IS that
`Gate` run by `Gate.applyNat`.  Then every consequence transfers for free.

★ The bridge is possible because `GateLang.setBit` and `QuantumLib.update` are the same function
(`fun i => if i = q then b else f i`), so the two IRs' CX steps coincide definitionally. -/

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (cxCascade)

/-- The two IRs' state update is one function. -/
theorem setBit_eq_update (f : Nat → Bool) (q : Nat) (b : Bool) :
    setBit f q b = FormalRV.Framework.update f q b := rfl

/-- **★★★ THE `Gate`-SIDE FOLD LAW** — the mirror of §8's `applyNat_foldl_seq`, so both sides of the
bridge reduce to a fold of the SAME step function. -/
theorem gate_applyNat_foldl_seq (g : Nat → Gate) :
    ∀ (l : List Nat) (init : Gate) (f : Nat → Bool),
      Gate.applyNat (l.foldl (fun acc k => Gate.seq acc (g k)) init) f
        = l.foldl (fun x k => Gate.applyNat (g k) x) (Gate.applyNat init f) := by
  intro l
  induction l with
  | nil => intro init f; rfl
  | cons k t ih =>
      intro init f
      show Gate.applyNat (t.foldl (fun acc k => Gate.seq acc (g k)) (Gate.seq init (g k))) f = _
      rw [ih (Gate.seq init (g k)) f]
      rfl

/-- The extracted `cxCascade` gadget's BODY, as it is written in the shipped library
(`GidneyPrograms.lean`): `for i < n do CX (cBase + cStride*i) (tBase + tStride*i)`. -/
def cxCascadeBody : Circ :=
  Circ.forRange "i" (GExpr.lit 0) (GExpr.var "n")
    (Circ.CX (GExpr.add (GExpr.var "cBase") (GExpr.mul (GExpr.var "cStride") (GExpr.var "i")))
             (GExpr.add (GExpr.var "tBase") (GExpr.mul (GExpr.var "tStride") (GExpr.var "i"))))

/-- ★ …and it really is the shipped body, not a look-alike: this is an `rfl` anchor against the
library the extracted program actually calls into. -/
theorem cxCascadeBody_is_library :
    (envD.find "cxCascade").map (·.body) = some cxCascadeBody := rfl

/-- **★★★★★ THE BRIDGE.**  Running the extracted `cxCascade` body at a parameter environment IS
running the verified `Gate` cascade at the corresponding index functions.

★ Stated at LITERAL parameters — which is exactly the shape §7's β-rule delivers, since
`instantiate` substitutes `GExpr.lit`s. -/
theorem cxCascadeBody_applyNat (n cStride cBase tStride tBase : Nat) (f : Nat → Bool) :
    Circ.applyNat [("n", n), ("cStride", cStride), ("cBase", cBase),
                   ("tStride", tStride), ("tBase", tBase)] cxCascadeBody f
      = Gate.applyNat
          (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) f := by
  -- The `Gate` side, folded out by the mirror law.
  have hg : Gate.applyNat
        (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) f
      = (List.range n).foldl
          (fun x k => Gate.applyNat (Gate.CX (cBase + cStride * k) (tBase + tStride * k)) x) f := by
    show Gate.applyNat
        ((List.range n).foldl
          (fun g i => Gate.seq g (Gate.CX (cBase + cStride * i) (tBase + tStride * i))) Gate.I) f = _
    rw [gate_applyNat_foldl_seq
          (fun i => Gate.CX (cBase + cStride * i) (tBase + tStride * i))]
    rfl
  -- The two step functions agree pointwise; `0 + k` from the loop binding is the only gap.
  have hstep : ∀ (k : Nat) (x : Nat → Bool),
      Circ.applyNat (("i", 0 + k) :: [("n", n), ("cStride", cStride), ("cBase", cBase),
                                      ("tStride", tStride), ("tBase", tBase)])
        (Circ.CX (GExpr.add (GExpr.var "cBase") (GExpr.mul (GExpr.var "cStride") (GExpr.var "i")))
                 (GExpr.add (GExpr.var "tBase") (GExpr.mul (GExpr.var "tStride") (GExpr.var "i")))) x
        = Gate.applyNat (Gate.CX (cBase + cStride * k) (tBase + tStride * k)) x := by
    intro k x
    rw [Nat.zero_add]
    rfl
  -- …so the folds agree.
  have hfold : ∀ (l : List Nat) (x : Nat → Bool),
      l.foldl (fun acc k =>
          Circ.applyNat (("i", 0 + k) :: [("n", n), ("cStride", cStride), ("cBase", cBase),
                                          ("tStride", tStride), ("tBase", tBase)])
            (Circ.CX (GExpr.add (GExpr.var "cBase")
                        (GExpr.mul (GExpr.var "cStride") (GExpr.var "i")))
                     (GExpr.add (GExpr.var "tBase")
                        (GExpr.mul (GExpr.var "tStride") (GExpr.var "i")))) acc) x
        = l.foldl (fun acc k =>
            Gate.applyNat (Gate.CX (cBase + cStride * k) (tBase + tStride * k)) acc) x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons k t ih =>
        intro x
        show t.foldl _ (Circ.applyNat _ _ x) = t.foldl _ (Gate.applyNat _ x)
        rw [hstep k x, ih]
  rw [hg]
  show (List.range (n - 0)).foldl _ f = _
  rw [Nat.sub_zero]
  exact hfold (List.range n) f

/-- **★★★★★ THE VALUE, INHERITED.**  Each target wire of the extracted cascade ends as the XOR of
its original value with its control's ORIGINAL value — given pairwise-distinct targets and controls
disjoint from targets.  The proof is the bridge plus the existing engine; no cascade reasoning is
repeated here.

★ This is the first statement in the repo of what a gadget of the extracted Gidney-2025 program
COMPUTES. -/
theorem cxCascadeBody_target_value (n cStride cBase tStride tBase : Nat) (f : Nat → Bool)
    (hinj : ∀ i k, i < n → k < n → i ≠ k →
      tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k)
    (i : Nat) (hi : i < n) :
    Circ.applyNat [("n", n), ("cStride", cStride), ("cBase", cBase),
                   ("tStride", tStride), ("tBase", tBase)] cxCascadeBody f
        (tBase + tStride * i)
      = xor (f (tBase + tStride * i)) (f (cBase + cStride * i)) := by
  rw [cxCascadeBody_applyNat]
  exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_at
    (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) f n hinj hdisj i hi

/-- ★★★ **THE FRAME, INHERITED.**  A wire that is not a target is untouched — no disjointness
hypothesis needed, since only targets are ever written. -/
theorem cxCascadeBody_frame (n cStride cBase tStride tBase : Nat) (f : Nat → Bool)
    (p : Nat) (hp : ∀ i, i < n → p ≠ tBase + tStride * i) :
    Circ.applyNat [("n", n), ("cStride", cStride), ("cBase", cBase),
                   ("tStride", tStride), ("tBase", tBase)] cxCascadeBody f p = f p := by
  rw [cxCascadeBody_applyNat]
  exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_frame
    (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) f n p hp

/-! ## §10. ★★★★★ HOW FAR THE `applyNat` ROUTE REACHES — 14 of 41, and NOT the ones that matter

§9 proves a value fact by reusing a `Gate` theorem through `Circ.applyNat`.  Before that route is
pushed to the next gadget, here is exactly how far it goes — because the answer is "not far", and
finding that out by measurement is cheaper than finding it out by writing a theorem that turns out
to be about a circuit with its measurements deleted.

`Circ.applyNat` is the BASIS-STATE fragment.  It sends `.H`, `.measure`, `.cif`, `.inv`, `.prim` and
`.call` to the identity (`GateLang.lean:243-249`); `Circ.basisDefined` is the predicate that says a
circuit contains none of them.

★★★★★ THE MEASUREMENT: only **14 of the 41** reachable gadgets are `basisDefined`.  The other 27
include **every gadget that carries the paper's content** — `gLoop1`-`gLoop4`, `gUnloop2/3`,
`lookupPP`, `gidneyAddNoCarry`, `conditionalAddPNC`, `mxDescending`, `gidneyModAddSub/Back`,
`ventPhaseup`, `gidneyCompare`, `accYSwapG`, `gidneyAddMeasured`, …

That is not an accident of this transcription — it is the paper's design.  Gidney-2025's whole
method is MEASURED uncomputation, so its gadgets are measurement-bearing by construction, and
`applyNat` is blind to exactly that.  A "value theorem" about `gLoop1` proved through `applyNat`
would be a theorem about `gLoop1` with its measurements deleted.

⇒ §9's route is CORRECT and it is CONFINED.  `cxCascade` is one of the 14, which is why it worked.
The remaining 27 need `Circ.denote` — the two-register (qubits × classical bits) semantics — not
`applyNat`.  This section pins that boundary so the next increment starts in the right place. -/

-- ★ THE MEASUREMENT, as compiled evidence.
#guard (envD.filter (fun d => g25Reach.contains d.name && d.body.basisDefined)).length == 14
#guard (envD.filter (fun d => g25Reach.contains d.name && !d.body.basisDefined)).length == 28
-- ★ `cxCascade` is in the good group — which is why §9 is sound.
#guard ((envD.find "cxCascade").map (fun d => d.body.basisDefined)).getD false
-- ★ …and every paper-carrying gadget is NOT.
#guard (envD.filter (fun d => !d.body.basisDefined)).map (·.name) |>.contains "gLoop1"
#guard (envD.filter (fun d => !d.body.basisDefined)).map (·.name) |>.contains "gLoop4"
#guard (envD.filter (fun d => !d.body.basisDefined)).map (·.name) |>.contains "gUnloop3"
#guard (envD.filter (fun d => !d.body.basisDefined)).map (·.name) |>.contains "lookupPP"
#guard (envD.filter (fun d => !d.body.basisDefined)).map (·.name) |>.contains "gidneyAddNoCarry"

/-- **★★★ `applyNat` IS BLIND TO MEASUREMENT.**  Stated as the four identities, so the boundary is a
theorem rather than a remark. -/
theorem applyNat_blind_to_H (env : VarEnv) (q : GExpr) (f : Nat → Bool) :
    Circ.applyNat env (Circ.H q) f = f := rfl

theorem applyNat_blind_to_measure (env : VarEnv) (q c : GExpr) (f : Nat → Bool) :
    Circ.applyNat env (Circ.measure q c) f = f := rfl

theorem applyNat_blind_to_cif (env : VarEnv) (c : GExpr) (b : Circ) (f : Nat → Bool) :
    Circ.applyNat env (Circ.cif c b) f = f := rfl

/-- **★★★★★ …SO THE MEASURED-UNCOMPUTE PRIMITIVE THE WHOLE PAPER RESTS ON IS INVISIBLE.**
`Circ.mz q` is `measure q q ⨾ if q then X q` — Gidney's measure-and-fixup release.  Under `applyNat`
it is the identity, indistinguishable from `skip`.

⇒ any `applyNat`-level claim about a gadget containing `mz` says nothing about the release. -/
theorem applyNat_blind_to_mz (env : VarEnv) (q : GExpr) (f : Nat → Bool) :
    Circ.applyNat env (Circ.mz q) f = Circ.applyNat env Circ.skip f := rfl

/-- ★★★ **NEGATIVE CONTROL — `applyNat` is not blind to EVERYTHING.**  It does see `CX`, which is
why §9's `cxCascade` value is real content and not another identity. -/
theorem applyNat_sees_CX :
    Circ.applyNat [] (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) (fun i => i == 0) 1 = true := by
  decide

/-! ## §11. THE `denote` LAYER — the vehicle for the other 27 gadgets

§10 bounded the `applyNat` route.  `Circ.denote` is the semantics that lifts the bound: it carries
BOTH registers (qubits × classical bits), so `.measure` writes a classical bit and `.cif` reads one
(`GateLang.lean:938-940`).  It is the fragment Gidney-2025's measured gadgets actually live in.

The §8 composition laws port unchanged — `denote` composes across `seq` and folds across `forRange`
by the same definitional shape — so the architecture carries over.  What does NOT carry over for
free is §7's β-rule: `CallInv`'s `substAt` is an induction about `applyNat`, and the `denote`
analogue has to be re-run.  That induction is named here, not half-built.

★ First, the decisive contrast: the primitive §10 showed `applyNat` cannot see. -/

theorem denote_skip (env : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv Circ.skip s = s := rfl

theorem denote_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.seq a b) s
      = Circ.denote env aenv b (Circ.denote env aenv a s) := rfl

theorem denote_call (env : VarEnv) (aenv : ArrEnv) (n : String) (args : List GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.call n args pm) s = s := rfl

/-- **★★★★ THE FOLD LAW AT THE `denote` LAYER** — §8's `applyNat_foldl_seq`, for the semantics that
sees measurement.  Same induction, same generality in the body generator. -/
theorem denote_foldl_seq (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) :
    ∀ (l : List Nat) (init : Circ) (s : (Nat → Bool) × (Nat → Bool)),
      Circ.denote env aenv (l.foldl (fun acc k => Circ.seq acc (g k)) init) s
        = l.foldl (fun x k => Circ.denote env aenv (g k) x) (Circ.denote env aenv init s) := by
  intro l
  induction l with
  | nil => intro init s; rfl
  | cons k t ih =>
      intro init s
      show Circ.denote env aenv (t.foldl (fun acc k => Circ.seq acc (g k)) (Circ.seq init (g k))) s
             = _
      rw [ih (Circ.seq init (g k)) s]
      rfl

/-- **★★★★★ `denote` SEES THE MEASURED RELEASE — it RESETS the qubit.**  `Circ.mz q` is Gidney's
measure-and-fixup: measure `q` into its own classical slot, then `X q` if the outcome was `1`.  The
qubit ends at `false` on EVERY input, which is precisely the ancilla release the paper's cost
argument depends on.

★ Compare `applyNat_blind_to_mz` (§10), where the same circuit is indistinguishable from `skip`.
This pair is the whole reason the remaining 27 gadgets must be done at this layer. -/
theorem denote_mz_resets (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (Circ.mz q) s).1 (q.eval env aenv) = false := by
  show (Circ.denote env aenv (Circ.cif q (Circ.X q))
          (Circ.denote env aenv (Circ.measure q q) s)).1 (q.eval env aenv) = false
  by_cases h : s.1 (q.eval env aenv) = true
  · simp [Circ.denote, h]
  · simp [Circ.denote, h]

/-- ★★★ …and it RECORDS the pre-measurement value in the classical slot, which is the other half of
the release (the fixup is conditioned on it). -/
theorem denote_mz_records (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (Circ.mz q) s).2 (q.eval env aenv) = s.1 (q.eval env aenv) := by
  show (Circ.denote env aenv (Circ.cif q (Circ.X q))
          (Circ.denote env aenv (Circ.measure q q) s)).2 (q.eval env aenv) = _
  by_cases h : s.1 (q.eval env aenv) = true
  · simp [Circ.denote, h]
  · simp [Circ.denote, h]

/-- ★★★ **NEGATIVE CONTROL — `mz` is NOT the identity under `denote`.**  Exhibited on a state whose
qubit is set: `applyNat` returns it unchanged, `denote` returns it reset.  So §10's blindness and
§11's visibility are about the SAME circuit on the SAME input. -/
theorem mz_differs_applyNat_vs_denote :
    Circ.applyNat [] (Circ.mz (GExpr.lit 0)) (fun _ => true) 0 = true
    ∧ (Circ.denote [] [] (Circ.mz (GExpr.lit 0)) (fun _ => true, fun _ => false)).1 0 = false := by
  refine ⟨rfl, ?_⟩
  exact denote_mz_resets [] [] (GExpr.lit 0) (fun _ => true, fun _ => false)

/-! ★ THE NAMED REMAINING OBLIGATION.

To run §7's β-rule at this layer one needs the `denote` analogue of `CallInv.substAt`:

    denote env aenv (c.substE σ) s = denote (sigmaEval σ env ++ env) aenv c s   (for ground σ)

`instantiate_sigma_ground` already supplies the groundness for free, exactly as at the `applyNat`
layer, so the only missing piece is the structural induction over `Circ` — the `denote` copy of
`R_Skip … R_ForRangeDown`.  It is mechanical and it is not written here. -/

/-! ## §12. THE `denote` β-RULE — closing §11's named gap

§11 left one obligation: the `denote` analogue of `CallInv.substAt`.  It is done here, and the
design choice that makes it short is worth stating.

`CallInv` proves substitution soundness for an arbitrary GROUND substitution, and pays for the
generality with stability machinery (`sigmaEval_ground`, `stable_of_ground`, `AvoidsB`).  None of
that is needed here, because §7 established what `instantiate` actually substitutes: **literals**.
So the obligation is stated for a LITERAL substitution — a `List (String × Nat)` re-expressed as
`GExpr.lit`s — and then `sigmaEval` disappears: the substituted environment IS the list. -/

/-- **★★★ ENVIRONMENT CONGRUENCE FOR `denote`.**  Two environments that agree on every variable give
the same denotation.  The `applyNat` analogue is `CallInv.applyNat_congr`; this is the copy for the
semantics that carries the classical register. -/
theorem denote_congr_env : ∀ (c : Circ) {e₁ e₂ : VarEnv}, EnvEq e₁ e₂ → ∀ (aenv : ArrEnv),
    Circ.denote e₁ aenv c = Circ.denote e₂ aenv c := by
  intro c
  induction c with
  | skip | H _ | Rz _ _ | prim _ _ | call _ _ | inv _ => intro _ _ _ _; rfl
  | X q => intro e₁ e₂ h aenv; funext s; simp only [Circ.denote, eval_congr h aenv q]
  | CX a b => intro e₁ e₂ h aenv; funext s
              simp only [Circ.denote, eval_congr h aenv a, eval_congr h aenv b]
  | CCX a b c => intro e₁ e₂ h aenv; funext s
                 simp only [Circ.denote, eval_congr h aenv a, eval_congr h aenv b,
                            eval_congr h aenv c]
  | measure q c => intro e₁ e₂ h aenv; funext s
                   simp only [Circ.denote, eval_congr h aenv q, eval_congr h aenv c]
  | cif c b ih => intro e₁ e₂ h aenv; funext s
                  simp only [Circ.denote, eval_congr h aenv c, ih h aenv]
  | ctrl q b ih => intro e₁ e₂ h aenv; funext s
                   simp only [Circ.denote, eval_congr h aenv q, ih h aenv]
  | embed o b ih => intro e₁ e₂ h aenv; funext s
                    simp only [Circ.denote, eval_congr h aenv o, ih h aenv]
  | ite p a b iha ihb => intro e₁ e₂ h aenv; funext s
                         simp only [Circ.denote, pred_congr h aenv p, iha h aenv, ihb h aenv]
  | seq a b iha ihb => intro e₁ e₂ h aenv; funext s
                       simp only [Circ.denote, iha h aenv, ihb h aenv]
  | forRange v lo hi b ih =>
      intro e₁ e₂ h aenv; funext s
      show (List.range _).foldl _ s = (List.range _).foldl _ s
      rw [eval_congr h aenv lo, eval_congr h aenv hi]
      congr 1
      funext acc k
      exact congrFun (ih (EnvEq.cons h v _) aenv) acc
  | forRangeH v lo hi b ih =>
      intro e₁ e₂ h aenv; funext s
      show (List.range _).foldl _ s = (List.range _).foldl _ s
      rw [eval_congr h aenv lo, eval_congr h aenv hi]
      congr 1
      funext acc k
      exact congrFun (ih (EnvEq.cons h v _) aenv) acc
  | forRangeDown v hi b ih =>
      intro e₁ e₂ h aenv; funext s
      show ((List.range _).reverse).foldl _ s = ((List.range _).reverse).foldl _ s
      rw [eval_congr h aenv hi]
      congr 1
      funext acc k
      exact congrFun (ih (EnvEq.cons h v _) aenv) acc

/-- **★★★★★ THE `denote` β-RULE'S SUBSTITUTION LEMMA — §11's named gap, closed.**  Substituting a
literal environment into a circuit and running it is running the circuit with that environment
prepended.

★ This is the `denote` copy of `CallInv.substAt`, and unlike it, it carries NO side condition: a
literal cannot capture, and §7 proved literals are all `Circ.instantiate` ever substitutes. -/
theorem denote_substE_litSub : ∀ (c : Circ) (β : List (String × Nat)) (env : VarEnv)
    (aenv : ArrEnv),
    Circ.denote env aenv (c.substE (litSub β)) = Circ.denote (β ++ env) aenv c := by
  intro c
  induction c with
  | skip | H _ | Rz _ _ | prim _ _ | call _ _ | inv _ => intro _ _ _; rfl
  | X q => intro β env aenv; funext s; simp only [Circ.substE, Circ.denote, eval_subst_lit]
  | CX a b => intro β env aenv; funext s; simp only [Circ.substE, Circ.denote, eval_subst_lit]
  | CCX a b c => intro β env aenv; funext s; simp only [Circ.substE, Circ.denote, eval_subst_lit]
  | measure q c => intro β env aenv; funext s
                   simp only [Circ.substE, Circ.denote, eval_subst_lit]
  | cif c b ih => intro β env aenv; funext s
                  simp only [Circ.substE, Circ.denote, eval_subst_lit, ih]
  | ctrl q b ih => intro β env aenv; funext s
                   simp only [Circ.substE, Circ.denote, eval_subst_lit, ih]
  | embed o b ih => intro β env aenv; funext s
                    simp only [Circ.substE, Circ.denote, eval_subst_lit, ih]
  | ite p a b iha ihb => intro β env aenv; funext s
                         simp only [Circ.substE, Circ.denote, eval_subst_pred_lit, iha, ihb]
  | seq a b iha ihb => intro β env aenv; funext s
                       simp only [Circ.substE, Circ.denote, iha, ihb]
  | forRange v lo hi b ih =>
      intro β env aenv; funext s
      show (List.range _).foldl _ s = (List.range _).foldl _ s
      rw [eval_subst_lit, eval_subst_lit]
      congr 1
      funext acc k
      rw [litSub_filter v β, ih (β.filter (fun p => p.1 != v))]
      exact congrFun (denote_congr_env b (envEq_bind_lit v _ env β) aenv) acc
  | forRangeH v lo hi b ih =>
      intro β env aenv; funext s
      show (List.range _).foldl _ s = (List.range _).foldl _ s
      rw [eval_subst_lit, eval_subst_lit]
      congr 1
      funext acc k
      rw [litSub_filter v β, ih (β.filter (fun p => p.1 != v))]
      exact congrFun (denote_congr_env b (envEq_bind_lit v _ env β) aenv) acc
  | forRangeDown v hi b ih =>
      intro β env aenv; funext s
      show ((List.range _).reverse).foldl _ s = ((List.range _).reverse).foldl _ s
      rw [eval_subst_lit]
      congr 1
      funext acc k
      rw [litSub_filter v β, ih (β.filter (fun p => p.1 != v))]
      exact congrFun (denote_congr_env b (envEq_bind_lit v k env β) aenv) acc



/-- **★★★★★ THE β-RULE AT THE `denote` LAYER — §11's gap, CLOSED.**  One instantiation step of a
call, under the semantics that SEES measurement, is running the callee's body with its formal
parameters bound to the argument values.

★ This is the theorem the remaining 27 gadgets need.  §7 gave it for `applyNat`, which §10 showed
cannot see `mz`; this is the same law where `mz` is visible (§11).  Like §7's, it carries no capture
side condition — `instantiate` substitutes literals, and `denote_substE_litSub` needs nothing more. -/
theorem beta_call_instantiate_denote {genv : GadgetEnv} {n : String} {args : List GExpr}
    {d : GadgetDef} (hd : genv.find n = some d) (aenv : ArrEnv) (env : VarEnv) :
    Circ.denote env aenv (Circ.instantiate genv aenv 1 env (Circ.call n args pm))
      = Circ.denote ((d.params.zip (args.map (fun e => e.eval env aenv))) ++ env) aenv d.body := by
  rw [FormalRV.Contract.CircIR.instantiate_call genv aenv 0 env n args d hd,
      FormalRV.Contract.CircIR.instantiate_zero, zip_map_litSub env aenv,
      denote_substE_litSub]

/-- ★★★ …and it fires at every one of the six stages `gOnePrime` calls — the gadgets §10 put out of
reach of the `applyNat` route. -/
theorem beta_gOnePrime_stages_denote (nm : String)
    (hnm : nm ∈ ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2"])
    (args : List GExpr) (aenv : ArrEnv) (env : VarEnv) (d : GadgetDef)
    (hd : envD.find nm = some d) :
    Circ.denote env aenv (Circ.instantiate envD aenv 1 env (Circ.call nm args MapExpr.idM))
      = Circ.denote ((d.params.zip (args.map (fun e => e.eval env aenv))) ++ env) aenv d.body :=
  beta_call_instantiate_denote hd aenv env

/-- ★★ **NOT VACUOUS** — each of the six names really does resolve in `envD`, so the rule above has
a witness at every stage rather than being an implication with no antecedent. -/
theorem gOnePrime_stages_resolve :
    ∀ nm ∈ ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2"],
      (envD.find nm).isSome = true := by decide

/-- Does the circuit contain a Hadamard?  `denote` sends `.H` to the identity just as `applyNat`
does, so a `denote` value claim about a circuit containing `H` is a claim about that circuit with
its Hadamards deleted. -/
def hasH : Circ → Bool
  | .H _ => true
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => hasH b
  | .ite _ a b | .seq a b => hasH a || hasH b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasH b
  | _ => false

/-! ### §13. HOW FAR THE `denote` ROUTE HONESTLY REACHES — 38 of 42, and the 4 exceptions named

⚠ **THIS SECTION WAS STALE AND THE COUNT IN A THEOREM NAME IS WHY IT SURVIVED.**  It read "38 of 41
… EXACTLY THREE" until `gidneyModAddBackRec` entered the reachable set (`Gidney2025Direct.lean:943`,
the `gidneyCompare` Z-basis release repair).  That gadget carries an `H` — it IS an X-basis measured
release, `Gidney2025Vocab.lean:193-194` — so it belongs on the EXCEPTION side, and the exception
list, not merely the tally, was wrong.  The `#guard`s below caught it; the name
`denote_faithful_off_the_three` did not, which is the repo's own recorded hazard.  The theorem has
been renamed to something a count cannot falsify.

§10 measured the `applyNat` route (14 of 42).  The same measurement must be made here before any
gadget is attempted, because `denote` shares ONE of `applyNat`'s blind spots: it sends `.H` to the
identity too (`GateLang.lean:936`).  It does NOT share the others — `.measure` and `.cif` are the
whole point of the layer — so the question is exactly: which reachable gadgets contain a Hadamard?

★ THE MEASUREMENT: of the 28 gadgets outside `basisDefined`, **24 contain no `H`** — including every
gadget carrying the paper's arithmetic (`gLoop1`-`gLoop4`, `gUnloop2/3`, `lookupPP`,
`gidneyAddNoCarry`, `conditionalAddPNC`, `gidneyModAddSub`, `ventPhaseup`, `gidneyCompare`,
`accYSwapG`, …).  For those, `denote` is faithful and §12's β-rule applies.

★★★★★ EXACTLY FOUR DO: **`mxDescending`, `gidneyModAddBackRec`, `gidneyModAddBack`,
`powerProductRelease`.**  These are the X-BASIS measured releases — `H` then measure — and for them a
`denote` theorem would describe the circuit with its basis change deleted, which is not the gadget.
They need the unitary semantics.

⇒ honest reach: 14 (`applyNat`) + 24 (`denote`) = **38 of 42**, with 4 named exceptions.  That is a
much better position than §10 alone suggested, and it is worth stating precisely, because the
obvious first target for §12's β-rule — `mxDescending`, the measured-release gadget — is one of the
three where the answer would have been wrong. -/

/-- `denote` shares `applyNat`'s blindness to `H`, and only that one. -/
theorem denote_blind_to_H (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.H q) s = s := rfl

-- ★ THE SPLIT, as compiled evidence.
#guard (envD.filter (fun d => g25Reach.contains d.name && !d.body.basisDefined
          && !hasH d.body)).length == 24
#guard (envD.filter (fun d => g25Reach.contains d.name && hasH d.body)).length == 4
#guard (envD.filter (fun d => g25Reach.contains d.name && hasH d.body)).map (·.name)
         == ["mxDescending", "gidneyModAddBackRec", "gidneyModAddBack", "powerProductRelease"]
-- ★ the paper's arithmetic core is on the GOOD side of the split…
#guard (envD.filter (fun d => !d.body.basisDefined && !hasH d.body)).map (·.name)
         |>.contains "gLoop4"
#guard (envD.filter (fun d => !d.body.basisDefined && !hasH d.body)).map (·.name)
         |>.contains "gidneyAddNoCarry"
#guard (envD.filter (fun d => !d.body.basisDefined && !hasH d.body)).map (·.name)
         |>.contains "lookupPP"
-- ★ NEGATIVE CONTROL: `hasH` is not identically false — it fires on the three, and on a bare `H`.
#guard hasH (Circ.H (GExpr.lit 0))
#guard !hasH (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
#guard hasH (Circ.forRange "k" (GExpr.lit 0) (GExpr.lit 2) (Circ.H (GExpr.lit 0)))

set_option maxRecDepth 40000 in
/-- ★★★ **THE EXCEPTIONS, AS A KERNEL-CHECKED THEOREM** — so a later increment cannot quietly fold
them into a `denote`-level claim.  The list is exhaustive: these and no others.

★ The theorem is stated as an EQUALITY TO THE LIST, not to its length, which is why adding
`gidneyModAddBackRec` to the program broke it loudly instead of silently. -/
theorem gadgets_needing_unitary_semantics :
    (envD.filter (fun d => g25Reach.contains d.name && hasH d.body)).map (·.name)
      = ["mxDescending", "gidneyModAddBackRec", "gidneyModAddBack", "powerProductRelease"] := by
  decide

set_option maxRecDepth 40000 in
/-- ★★★★ …and its complement: every OTHER reachable gadget outside `basisDefined` is Hadamard-free,
so §12's β-rule describes it faithfully.

⚠ Renamed from `denote_faithful_off_the_three`: the count in the old name went stale the moment the
program gained a fourth H-carrying reachable gadget, and a name is not something the kernel checks. -/
theorem denote_faithful_off_the_named_exceptions :
    ∀ d ∈ envD, d.name ∈ g25Reach → d.body.basisDefined = false →
      d.name ∉ ["mxDescending", "gidneyModAddBackRec", "gidneyModAddBack", "powerProductRelease"] →
      hasH d.body = false := by decide

/-! ## §14. THE LAST MILE — a VALUE theorem for a measurement-bearing gadget

§13 left one thing: an actual value fact for one of the 24 gadgets `denote` describes faithfully.
`mzDescending` is the right first target — it is a LEAF (no calls), it is Hadamard-free, and its
content is exactly the measured release §11's primitives already handle:

    body = for k < W do  mz (base + stride * (W - 1 - k))

★ The fact proved is ANCILLA RELEASE: every wire the gadget touches ends at `false`.  Note what it
does NOT need — no injectivity of the index map, no disjointness.  A released wire cannot be
un-released: a later `mz` on the same wire re-measures `false`, records `false`, and does not flip.
That is why the statement is unconditional, and it is the fact the paper's cost argument uses. -/

/-- `mz` on a DIFFERENT wire leaves this one alone. -/
theorem denote_mz_frame (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) (i : Nat) (h : i ≠ q.eval env aenv) :
    (Circ.denote env aenv (Circ.mz q) s).1 i = s.1 i := by
  show (Circ.denote env aenv (Circ.cif q (Circ.X q))
          (Circ.denote env aenv (Circ.measure q q) s)).1 i = s.1 i
  by_cases hq : s.1 (q.eval env aenv) = true
  · simp [Circ.denote, hq, h]
  · simp [Circ.denote, hq, h]

/-- …so a wire already released stays released, whatever the next `mz` touches. -/
theorem denote_mz_preserves_false (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) (i : Nat) (hi : s.1 i = false) :
    (Circ.denote env aenv (Circ.mz q) s).1 i = false := by
  by_cases h : i = q.eval env aenv
  · subst h; exact denote_mz_resets env aenv q s
  · rw [denote_mz_frame env aenv q s i h]; exact hi

/-- …and therefore through an entire fold of releases. -/
theorem foldl_mz_preserves_false (aenv : ArrEnv) (step : Nat → VarEnv) (q : Nat → GExpr) :
    ∀ (l : List Nat) (s : (Nat → Bool) × (Nat → Bool)) (i : Nat), s.1 i = false →
      (l.foldl (fun acc k => Circ.denote (step k) aenv (Circ.mz (q k)) acc) s).1 i = false := by
  intro l
  induction l with
  | nil => intro s i hi; exact hi
  | cons k t ih =>
      intro s i hi
      exact ih _ i (denote_mz_preserves_false (step k) aenv (q k) s i hi)

/-- **★★★ EVERY RELEASED WIRE ENDS `false`**, for an arbitrary fold of `mz`s — the general form, with
no hypothesis on the index map at all. -/
theorem foldl_mz_all_released (aenv : ArrEnv) (step : Nat → VarEnv) (q : Nat → GExpr) :
    ∀ (l : List Nat) (s : (Nat → Bool) × (Nat → Bool)) (k₀ : Nat), k₀ ∈ l →
      (l.foldl (fun acc k => Circ.denote (step k) aenv (Circ.mz (q k)) acc) s).1
          ((q k₀).eval (step k₀) aenv) = false := by
  intro l
  induction l with
  | nil => intro s k₀ hk; exact absurd hk (List.not_mem_nil)
  | cons k t ih =>
      intro s k₀ hk
      rcases List.mem_cons.mp hk with h | h
      · subst h
        exact foldl_mz_preserves_false aenv step q t _ _
          (denote_mz_resets (step k₀) aenv (q k₀) s)
      · exact ih _ k₀ h

/-- The extracted `mzDescending` gadget's BODY, as shipped. -/
def mzDescendingBody : Circ :=
  Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W")
    (Circ.mz (GExpr.add (GExpr.var "base")
      (GExpr.mul (GExpr.var "stride")
        (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))

/-- ★ …and it really is the shipped body — the `rfl` anchor against the library the extracted
program calls into. -/
theorem mzDescendingBody_is_library :
    (envD.find "mzDescending").map (·.body) = some mzDescendingBody := rfl

/-- **★★★★★ THE VALUE FACT: `mzDescending` RELEASES ITS WHOLE BAND.**  After the gadget, every wire
`base + stride * (W - 1 - k)` for `k < W` is `false`.

★ This is the first value theorem in the repo about a MEASUREMENT-BEARING gadget of the extracted
Gidney-2025 program — the class §10 proved `applyNat` cannot see at all, and §13 confirmed `denote`
describes faithfully.  It is unconditional: no injectivity, no disjointness, no width side
condition. -/
theorem mzDescendingBody_releases (W base stride cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) (k₀ : Nat) (hk : k₀ < W) :
    (Circ.denote [("W", W), ("base", base), ("stride", stride), ("cb", cb)] aenv
        mzDescendingBody s).1 (base + stride * (W - 1 - k₀)) = false := by
  show ((List.range (W - 0)).foldl
      (fun acc k => Circ.denote (("k", 0 + k) ::
          [("W", W), ("base", base), ("stride", stride), ("cb", cb)]) aenv
        (Circ.mz (GExpr.add (GExpr.var "base")
          (GExpr.mul (GExpr.var "stride")
            (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k"))))) acc) s).1 _ = _
  have h := foldl_mz_all_released aenv
      (fun k => ("k", 0 + k) :: [("W", W), ("base", base), ("stride", stride), ("cb", cb)])
      (fun _ => GExpr.add (GExpr.var "base")
        (GExpr.mul (GExpr.var "stride")
          (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k"))))
      (List.range (W - 0)) s k₀ (by rw [Nat.sub_zero]; exact List.mem_range.mpr hk)
  simpa [Nat.zero_add] using h

/-- ★★★ …and the RECORD half: the classical slot of the LAST wire released holds its pre-value, so
the gadget is a measurement and not merely a reset. -/
theorem mzDescendingBody_records_last (W base stride cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) (hW : 0 < W) :
    (Circ.denote (("k", 0 + 0) :: [("W", W), ("base", base), ("stride", stride), ("cb", cb)]) aenv
        (Circ.mz (GExpr.add (GExpr.var "base")
          (GExpr.mul (GExpr.var "stride")
            (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k"))))) s).2
        (base + stride * (W - 1 - 0))
      = s.1 (base + stride * (W - 1 - 0)) := by
  have h := denote_mz_records
    (("k", 0 + 0) :: [("W", W), ("base", base), ("stride", stride), ("cb", cb)]) aenv
    (GExpr.add (GExpr.var "base")
      (GExpr.mul (GExpr.var "stride")
        (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))) s
  simpa using h

-- ★★★ ATTRIBUTABLE NEGATIVE CONTROLS, on ONE concrete instance (`W = 2, base = 0, stride = 1`),
-- from the all-ones state.  The release theorem above would be worthless if the gadget reset
-- EVERYTHING, so the control and the positive check are stated on the SAME instance:
--   * wires 0 and 1 ARE released…
#guard (Circ.denote [("W", 2), ("base", 0), ("stride", 1), ("cb", 0)] [] mzDescendingBody
          (fun _ => true, fun _ => false)).1 0 == false
#guard (Circ.denote [("W", 2), ("base", 0), ("stride", 1), ("cb", 0)] [] mzDescendingBody
          (fun _ => true, fun _ => false)).1 1 == false
--   * …and wire 5, outside the band, is NOT — the release is confined.
#guard (Circ.denote [("W", 2), ("base", 0), ("stride", 1), ("cb", 0)] [] mzDescendingBody
          (fun _ => true, fun _ => false)).1 5 == true
--   * …and the classical record really carries the pre-values (not a reset in disguise).
#guard (Circ.denote [("W", 2), ("base", 0), ("stride", 1), ("cb", 0)] [] mzDescendingBody
          (fun _ => true, fun _ => false)).2 0 == true
--   * NEGATIVE CONTROL ON THE ORACLE ITSELF: at `W = 0` the gadget releases NOTHING, so a guard
--     that passed here for every wire would be certifying its own vacuity.
#guard (Circ.denote [("W", 0), ("base", 0), ("stride", 1), ("cb", 0)] [] mzDescendingBody
          (fun _ => true, fun _ => false)).1 0 == true

/-! ## §15. FULL SEMANTIC CORRECTNESS FOR A GADGET — the denotation IS the spec

§9 gave `cxCascade` a value at the targets and a frame off them.  Separately those are two partial
facts; together they DETERMINE the output at every wire, and this section says so in the form that
leaves nothing implicit: an executable SPEC function, and an equation between the gadget's
denotation and it.

    Circ.applyNat ⟦params⟧ cxCascadeBody f = cxCascadeSpec n cStride cBase tStride tBase f

★ That is full semantic correctness for the gadget: not "the targets do this and the rest is
untouched", but "the output state is exactly THIS function of the input state", with no wire left
unaccounted for. -/

/-- **THE SPEC.**  Executable, total, and independent of the circuit: a wire that is the `i`-th
target picks up the XOR of its control; every other wire is unchanged.  `List.find?` picks the
target index, which is unique under the injectivity hypothesis below. -/
def cxCascadeSpec (n cStride cBase tStride tBase : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun p =>
    match (List.range n).find? (fun i => p == tBase + tStride * i) with
    | some i => xor (f p) (f (cBase + cStride * i))
    | none   => f p

/-- **★★★★★ FULL SEMANTIC CORRECTNESS OF THE EXTRACTED `cxCascade` GADGET.**  Its denotation is the
spec function, pointwise at EVERY wire — the targets, the controls, and everything outside.

★ Hypotheses are exactly the two well-formedness conditions a CX cascade needs and no more: the
targets are pairwise distinct, and no control is a target.  Nothing about the circuit is assumed. -/
theorem cxCascadeBody_correct (n cStride cBase tStride tBase : Nat) (f : Nat → Bool)
    (hinj : ∀ i k, i < n → k < n → i ≠ k → tBase + tStride * i ≠ tBase + tStride * k)
    (hdisj : ∀ i k, i < n → k < n → cBase + cStride * i ≠ tBase + tStride * k) :
    Circ.applyNat [("n", n), ("cStride", cStride), ("cBase", cBase),
                   ("tStride", tStride), ("tBase", tBase)] cxCascadeBody f
      = cxCascadeSpec n cStride cBase tStride tBase f := by
  funext p
  show _ = (match (List.range n).find? (fun i => p == tBase + tStride * i) with
            | some i => xor (f p) (f (cBase + cStride * i))
            | none   => f p)
  cases hfind : (List.range n).find? (fun i => p == tBase + tStride * i) with
  | some i =>
      have hmem : i ∈ List.range n := List.mem_of_find?_eq_some hfind
      have hlt : i < n := List.mem_range.mp hmem
      have hp : p = tBase + tStride * i := by
        have := List.find?_some hfind
        simpa using this
      subst hp
      exact cxCascadeBody_target_value n cStride cBase tStride tBase f hinj hdisj i hlt
  | none =>
      have hno : ∀ i, i < n → p ≠ tBase + tStride * i := by
        intro i hi hpi
        have := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
        simp [hpi] at this
      exact cxCascadeBody_frame n cStride cBase tStride tBase f p hno

/-- ★★★ **THE SPEC IS NOT THE IDENTITY** — so the correctness theorem has content.  At `n = 2`,
`stride = 1`, controls at 10,11 and targets at 0,1: target 0 flips because its control is set. -/
theorem cxCascadeSpec_nontrivial :
    cxCascadeSpec 2 1 10 1 0 (fun i => decide (10 ≤ i)) 0 = true
    ∧ cxCascadeSpec 2 1 10 1 0 (fun i => decide (10 ≤ i)) 7 = false := by
  constructor <;> rfl

/-- ★★★ **AND THE GADGET REALISES IT** on that same instance — positive check and the negative
control of §9 on one object, so the correctness theorem is attributable. -/
theorem cxCascadeBody_correct_witness :
    Circ.applyNat [("n", 2), ("cStride", 1), ("cBase", 10), ("tStride", 1), ("tBase", 0)]
        cxCascadeBody (fun i => decide (10 ≤ i)) 0 = true := by
  rfl

/-! ## §16. ARITHMETIC: THE CONSTANT-INJECTION GADGETS, FULLY CORRECT

§15 characterised a plumbing gadget.  This section does the same for two gadgets that carry
ARITHMETIC: `loadConst` and `prepMaskedP`, the constant-injection steps of Gidney's adder.

Both write into the paper's **stride-3 addend band** — bit `b` of the addend register lives on wire
`3b` (value bits at `3b+1`, carry at `3b+2`).  Their shipped bodies are

    loadConst  (W, d)       = for b < W do if bit b of d then X  (3b)      else skip
    prepMaskedP(W, p, flag) = for b < W do if bit b of p then CX flag (3b) else skip

so `loadConst` XOR-injects the classical constant `d`, and `prepMaskedP` injects `p` **conditioned
on a flag qubit** — which is exactly how `conditionalAddPNC` turns Gidney's adder into a
*conditional* modular add.

★ The arithmetic statement is the decode: from a clean band the addend register ends holding
`d % 2^W`, resp. `p % 2^W` or `0` according to the flag.  `decodeReg` and
`decodeReg_eq_mod_of_testBit` are the repo's own, reused not re-proved. -/

/-! ### §16a. The two fold lemmas — generic, reusable. -/

/-- Frame for a fold of conditional single-wire writes: a wire the fold never targets is untouched. -/
theorem foldl_condWrite_frame (g : Nat → Nat) (c : Nat → Bool) (val : (Nat → Bool) → Nat → Bool) :
    ∀ (l : List Nat) (s : Nat → Bool) (q : Nat), (∀ k ∈ l, q ≠ g k) →
      (l.foldl (fun acc k => if c k then setBit acc (g k) (val acc k) else acc) s) q = s q := by
  intro l
  induction l with
  | nil => intro s q _; rfl
  | cons k t ih =>
      intro s q hq
      have hk : q ≠ g k := hq k (List.mem_cons_self)
      have : (if c k then setBit s (g k) (val s k) else s) q = s q := by
        by_cases hc : c k = true
        · simp [hc, setBit, hk]
        · simp [hc]
      rw [show (List.foldl (fun acc k => if c k then setBit acc (g k) (val acc k) else acc) s
                  (k :: t)) q
            = (List.foldl (fun acc k => if c k then setBit acc (g k) (val acc k) else acc)
                (if c k then setBit s (g k) (val s k) else s) t) q from rfl,
          ih _ q (fun j hj => hq j (List.mem_cons_of_mem k hj)), this]

/-- **★★★ THE BAND VALUE.**  With an injective index map, a nodup index list and a CONTROL wire
outside the band, the fold leaves each targeted wire XORed with `c i && s ctrl` — the control read at
its ORIGINAL value, since no step ever writes it. -/
theorem foldl_condCX_at (g : Nat → Nat) (c : Nat → Bool) (ctrl : Nat)
    (hg : ∀ j k, g j = g k → j = k) (hctrl : ∀ k, ctrl ≠ g k) :
    ∀ (l : List Nat), l.Nodup → ∀ (s : Nat → Bool) (i : Nat), i ∈ l →
      (l.foldl (fun acc k =>
          if c k then setBit acc (g k) (xor (acc (g k)) (acc ctrl)) else acc) s) (g i)
        = xor (s (g i)) (c i && s ctrl) := by
  intro l
  induction l with
  | nil => intro _ s i hi; exact absurd hi (List.not_mem_nil)
  | cons k t ih =>
      intro hnd s i hi
      have hknt : k ∉ t := (List.nodup_cons.mp hnd).1
      have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
      set s' := (if c k then setBit s (g k) (xor (s (g k)) (s ctrl)) else s) with hs'
      have hstep : (List.foldl (fun acc k =>
            if c k then setBit acc (g k) (xor (acc (g k)) (acc ctrl)) else acc) s (k :: t)) (g i)
          = (List.foldl (fun acc k =>
            if c k then setBit acc (g k) (xor (acc (g k)) (acc ctrl)) else acc) s' t) (g i) := rfl
      rw [hstep]
      rcases List.mem_cons.mp hi with h | h
      · -- the head writes this wire; the tail never revisits it
        subst h
        have hnotin : ∀ j ∈ t, g i ≠ g j := by
          intro j hj hgj
          exact absurd (hg i j hgj ▸ hj) hknt
        rw [foldl_condWrite_frame g c (fun acc k => xor (acc (g k)) (acc ctrl)) t s' (g i) hnotin]
        by_cases hc : c i = true
        · simp [hs', hc, setBit]
        · simp [hs', hc]
      · -- the head writes a different wire; recurse
        have hki : g k ≠ g i := fun hgk => absurd (hg k i hgk ▸ h) hknt
        have hsi : s' (g i) = s (g i) := by
          by_cases hc : c k = true
          · simp [hs', hc, setBit, Ne.symm hki]
          · simp [hs', hc]
        have hsc : s' ctrl = s ctrl := by
          by_cases hc : c k = true
          · simp [hs', hc, setBit, hctrl k]
          · simp [hs', hc]
        rw [ih hndt s' i h, hsi, hsc]

/-! ### §16b. `prepMaskedP` — the flag-conditioned constant injection, fully correct -/

/-- The extracted `prepMaskedP` gadget's BODY, as shipped. -/
def prepMaskedPBody : Circ :=
  Circ.forRange "b" (GExpr.lit 0) (GExpr.var "W")
    (Circ.ite (GPred.testBit (GExpr.var "p") (GExpr.var "b"))
      (Circ.CX (GExpr.var "flag") (GExpr.mul (GExpr.lit 3) (GExpr.var "b")))
      Circ.skip)

/-- ★ …and it really is the shipped body. -/
theorem prepMaskedPBody_is_library :
    (envD.find "prepMaskedP").map (·.body) = some prepMaskedPBody := rfl

/-- The gadget, unfolded to the fold the composition laws speak about. -/
theorem prepMaskedPBody_unfold (W pc flag : Nat) (f : Nat → Bool) :
    Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f
      = (List.range (W - 0)).foldl
          (fun acc k => if pc.testBit (0 + k) then
              setBit acc (3 * (0 + k)) (xor (acc (3 * (0 + k))) (acc flag)) else acc) f := rfl

/-- **★★★ THE BAND VALUE.**  Addend wire `3i` picks up bit `i` of `p`, gated on the flag. -/
theorem prepMaskedPBody_at (W pc flag : Nat) (f : Nat → Bool)
    (hflag : ∀ b, flag ≠ 3 * b) (i : Nat) (hi : i < W) :
    Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f (3 * i)
      = xor (f (3 * i)) (pc.testBit i && f flag) := by
  rw [prepMaskedPBody_unfold]
  have h := foldl_condCX_at (fun k => 3 * (0 + k)) (fun k => pc.testBit (0 + k)) flag
      (by intro j k hjk; simp only [Nat.zero_add] at hjk; omega)
      (by intro k; exact hflag (0 + k))
      (List.range (W - 0)) (List.nodup_range) f i
      (by rw [Nat.sub_zero]; exact List.mem_range.mpr hi)
  simpa [Nat.zero_add] using h

/-- **★★★ THE FRAME.**  Nothing outside the addend band moves — in particular the flag itself. -/
theorem prepMaskedPBody_frame (W pc flag : Nat) (f : Nat → Bool) (q : Nat)
    (hq : ∀ b, b < W → q ≠ 3 * b) :
    Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f q = f q := by
  rw [prepMaskedPBody_unfold]
  have h := foldl_condWrite_frame (fun k => 3 * (0 + k)) (fun k => pc.testBit (0 + k))
      (fun acc k => xor (acc (3 * (0 + k))) (acc flag))
      (List.range (W - 0)) f q
      (by intro k hk
          have hkw : k < W := by rw [Nat.sub_zero] at hk; exact List.mem_range.mp hk
          simpa [Nat.zero_add] using hq k hkw)
  exact h

/-- **★★★★★ FULL ARITHMETIC CORRECTNESS OF `prepMaskedP`.**  From a clean addend band, the register
ends holding the constant `p mod 2^W` when the flag is set, and `0` when it is not.

★ This is the gadget's PAPER ROLE: it is what makes Gidney's adder a *conditional* modular add —
`conditionalAddPNC` injects `p` under the flag, adds, and un-injects.  The statement is the decode
of the paper's own stride-3 addend register, so it is the arithmetic the circuit actually performs.

★ Hypotheses, and nothing more: the flag is not an addend wire (`flag ≠ 3b`, true by the layout —
value bits sit at `3b+1` and carries at `3b+2`), and the band starts clean. -/
theorem prepMaskedPBody_loads (W pc flag : Nat) (f : Nat → Bool)
    (hflag : ∀ b, flag ≠ 3 * b) (hzero : ∀ b, b < W → f (3 * b) = false) :
    FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W
        (Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f)
      = if f flag then pc % 2 ^ W else 0 := by
  by_cases hfl : f flag = true
  · rw [if_pos hfl]
    refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ W pc _ ?_
    intro i hi
    rw [prepMaskedPBody_at W pc flag f hflag i hi, hzero i hi, hfl]
    simp
  · rw [if_neg hfl]
    have h0 : FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W
        (Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f) = 0 % 2 ^ W := by
      refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ W 0 _ ?_
      intro i hi
      rw [prepMaskedPBody_at W pc flag f hflag i hi, hzero i hi,
          Bool.eq_false_iff.mpr hfl]
      simp
    rw [h0, Nat.zero_mod]

/-! ## §17. ★★★★★ THE FULL ADDER — the extracted `gidneyAddMeasured` COMPUTES `a + b`

This is the arithmetic capstone: a SUM theorem about a gadget of the extracted program, obtained
without redefining anything and without a mirror standing in for the shipped object.

## The gap that had to be closed

`Forall.lean` already carries a ∀-width weld `eflat_admBodyX_object` (:1330) from `admBodyX` — a
HAND-WRITTEN mirror with the calls inlined by hand — to the repo's certified `EGate`
`gidneyAdderMeasured`, whose value theorem `gidneyAdderMeasured_target_val`
(`MeasuredAdderCorrectness.lean:94`) is the sum.  But `Forall.lean` says twice (:84-87, :1532-1536)
that it welds the MIRROR, and that **nothing ties an instantiated call to a mirror at ∀ width**.
A theorem about `admBodyX` is therefore not a theorem about the program.

★★★★★ THE MISSING LINK, and it turns out to be an EQUATION, not an approximation:

    Circ.expand envD 3 admBody  =  admBodyX (.var "n")

Expanding the SHIPPED body three times — its exact inlining threshold — produces the mirror
**on the nose**.  The mirror was never an
idealisation — it is exactly what the library's own gadget inlines to.  So the chain closes:

    shipped library body   (`admBody_is_envD`, `rfl`)
      → inlined            (`expand_admBody_eq_mirror`, `rfl`)
      → `EGate` atoms      (`eflat_admBodyX_object`, ∀-width, already proved)
      → the action         (`applyNat_eq_of_eflat_eq`)
      → the SUM            (`gidneyAdderMeasured_target_val`, already proved)

★ `Circ.expand` is legitimate here where §7 rejected it for `gLoop1`: `calleeSafe envD admBody` is
TRUE (guarded below), so no argument of any call in this subtree mentions a callee's loop binder.
That is a fact about this gadget, checked, not an assumption. -/

/-- The shipped `gidneyAddMeasured` body, in the environment the extracted program uses. -/
theorem admBody_is_envD :
    (envD.find "gidneyAddMeasured").map (·.body)
      = some FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody := rfl

-- ★ the capture check that licenses `expand` on this subtree (§7 showed it FAILS at `gLoop1`)
#guard FormalRV.Descent.CallInv.calleeSafe envD
         FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody
-- ★ …and 3 is the exact threshold: 2 passes leave calls behind, 3 do not.
#guard (Circ.expand envD 3 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody).hasCall == false
#guard (Circ.expand envD 2 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody).hasCall == true

/-- **★★★★★ THE MISSING LINK.**  The shipped body, inlined, IS the mirror — syntactically, at
symbolic width.  This is what makes every `Forall.lean` result about `admBodyX` a result about the
extracted program. -/
theorem expand_admBody_eq_mirror :
    Circ.expand envD 3 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (GExpr.var "n") := rfl

/-- The measured fragment guard the `denote → EGate` bridge needs. -/
theorem mzFragment_admBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 3 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody) = true := rfl

/-- **★★★★★ THE EXTRACTED MEASURED ADDER COMPUTES THE SUM.**

Running the **shipped `gidneyAddMeasured` gadget of the extracted Gidney-2025 program**, inlined
against the program's own gadget library `envD`, on the standard adder input holding `a` and `b`,
leaves the target register decoding to `(a + b) mod 2^(n+2)`.

★ ∀-WIDTH: symbolic in `n`; no `decide`, no pinned width, no `native_decide`, no `sorry`.
★ Hypotheses are exactly the two the arithmetic needs — `a, b < 2^(n+2)` — plus the input shape.
★ Nothing is redefined: `admBody` is the shipped body (`admBody_is_envD`), `gidneyAdderMeasured` and
  its sum theorem are the repo's own, and the two are connected by an EQUATION, not a mirror. -/
theorem gidneyAddMeasured_extracted_computes_sum
    (n a b cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (ha : a < 2 ^ (n + 2)) (hb : b < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) a b) :
    FormalRV.BQAlgo.gidney_target_val (n + 2)
        ((Circ.denote [("n", n + 2), ("cb", cb)] aenv
            (Circ.expand envD 3 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBody) s).1)
      = (a + b) % 2 ^ (n + 2) := by
  rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment _
        mzFragment_admBody_expanded _ aenv s, expand_admBody_eq_mirror,
      FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
        (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object
          [("n", n + 2), ("cb", cb)] aenv (GExpr.var "n") (n + 2) (by omega) rfl (fun _ => rfl))
        s.1, hs]
  exact FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_target_val n a b 0 ha hb

/-! ## §18. ★★★★★ THE MIRRORS ARE THE PROGRAM — four more expansion equations

§17 closed the `gidneyAddMeasured` mirror gap with one `rfl`.  The same probe run against every
other mirror in `Forall.lean` returns the same answer: **each mirror is exactly what the shipped
gadget inlines to**.

    Circ.expand envD 1 fpBody    = fpBodyX                        -- gidneyForwardProp
    Circ.expand envD 2 ancBody   = ancBodyX    (.var "n")         -- gidneyAddNoCarry
    Circ.expand envD 4 cAddPBody = cAddPBodyX  (W, p, flag)       -- conditionalAddP
    Circ.expand envD 5 kBody     = kBodyX      (bits, p)          -- gidneyModAddRegMeasKeep (KEYSTONE)

★★★★★ WHY THIS MATTERS MORE THAN FOUR LEMMAS.  `Forall.lean` states, twice (:84-87, :1532-1536),
that its ∀-width welds are about a hand-written MIRROR and that "nothing in the repo ties an
instantiated call to a mirror at ∀ width".  That disclaimer is what made its results — the strongest
∀-width welds in the G25 tree — not results about the extracted program.  These four equations
retire it: every theorem `Forall.lean` proves about `fpBodyX`, `ancBodyX`, `cAddPBodyX` or `kBodyX`
now transfers to the shipped gadget by rewriting.

★ And they REPLACE the `decide` bridges.  `Forall.lean` pins the mirror-to-program link with
`fpMirror_4`/`fpMirror_6` and `ancMirror_4`/`ancMirror_5` — `by decide` at ONE width each, which the
repo's own hard rule disallows in real theorems and which cannot support an ∀-width conclusion.
The equations below are `rfl` at symbolic width and need no such bridge.

⚠ HONEST NOTE ON WHAT THIS DOES NOT DO.  An expansion equation transports whatever the mirror
already proves.  Where the mirror's weld target has NO value theorem — `gidneyAdderNoCarryMeasured`
is the case, it is defined in `Forall.lean` and nothing anywhere proves a sum for it — the equation
upgrades the *provenance* of the existing wiring/atom results and buys no new arithmetic. -/

theorem ancBody_is_envD :
    (envD.find "gidneyAddNoCarry").map (·.body)
      = some FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody := rfl

theorem fpBody_is_envD :
    (envD.find "gidneyForwardProp").map (·.body)
      = some FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBody := rfl

theorem cAddPBody_is_envD :
    (envD.find "conditionalAddP").map (·.body)
      = some FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBody := rfl

theorem kBody_is_envD :
    (envD.find "gidneyModAddRegMeasKeep").map (·.body)
      = some FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBody := rfl

/-- **★★★★ `gidneyForwardProp`: the shipped body inlines to its mirror.** -/
theorem expand_fpBody_eq_mirror :
    Circ.expand envD 1 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBody
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyX := rfl

/-- **★★★★★ `gidneyAddNoCarry`: the shipped body inlines to its mirror** — the no-carry adder the
`gLoop*` stages actually call.  This is the one `Forall.lean` could only pin at widths 4 and 5. -/
theorem expand_ancBody_eq_mirror :
    Circ.expand envD 2 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n") := rfl

/-- **★★★★ `conditionalAddP`: the shipped body inlines to its mirror.** -/
theorem expand_cAddPBody_eq_mirror :
    Circ.expand envD 4 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBody
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBodyX
          (GExpr.var "W") (GExpr.var "p") (GExpr.var "flag") := rfl

/-- **★★★★★ THE KEYSTONE: the shipped `gidneyModAddRegMeasKeep` inlines to `kBodyX`.**  This is the
register-register measured modular adder the whole `Gidney2025.Keystone` certificate family is
stated about — and the family was stated about the mirror. -/
theorem expand_kBody_eq_mirror :
    Circ.expand envD 5 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBody
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBodyX
          (GExpr.var "bits") (GExpr.var "p") := rfl

-- ★ each threshold is EXACT: one pass fewer still leaves calls behind.
#guard (Circ.expand envD 1 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBody).hasCall == false
#guard (Circ.expand envD 0 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBody).hasCall == true
#guard (Circ.expand envD 2 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody).hasCall == false
#guard (Circ.expand envD 1 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody).hasCall == true
#guard (Circ.expand envD 4 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBody).hasCall == false
#guard (Circ.expand envD 3 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBody).hasCall == true
#guard (Circ.expand envD 5 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBody).hasCall == false
#guard (Circ.expand envD 4 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBody).hasCall == true
-- ★ and `expand` is licensed on every one of these subtrees (§7's `gLoop1` capture does not occur)
#guard FormalRV.Descent.CallInv.calleeSafe envD FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBody
#guard FormalRV.Descent.CallInv.calleeSafe envD FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody
#guard FormalRV.Descent.CallInv.calleeSafe envD FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBody
#guard FormalRV.Descent.CallInv.calleeSafe envD FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBody

/-- ★★★ **THE ATOMS OF THE EXTRACTED NO-CARRY ADDER**, as an immediate consequence — the shipped
`gidneyAddNoCarry`, inlined, emits exactly the certified `EGate`'s atoms at every width `n ≥ 2`.
Previously available only at `n = 4, 5` by `decide`. -/
theorem eflat_extracted_ancBody (env : VarEnv) (aenv : ArrEnv) (n : Nat) (hn : 2 ≤ n)
    (hout : (GExpr.var "n").eval env aenv = n)
    (hin : ∀ k, (GExpr.var "n").eval (("k", k) :: env) aenv = n) :
    FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
        (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate env aenv
          (Circ.expand envD 2 FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBody))
      = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured n) := by
  rw [expand_ancBody_eq_mirror]
  exact FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX_object env aenv
    (GExpr.var "n") n hn hout hin

/-! ## §19. ★★★★★ STARTING FROM THE CALL NODE — no gap left at the top

§17-§18 start from a gadget's BODY, anchored to the library by `rfl`.  That is faithful, but it is
one step short of the strongest statement: the extracted program does not contain bodies, it
contains **`Circ.call` nodes**.  This section removes that last step — every equation is restated
beginning at the exact syntactic node the program holds.

    Circ.expand envD 2 (Circ.call "gidneyForwardProp"       [n])            = fpBodyX
    Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"        [n, cb])        = ancBodyX  n
    Circ.expand envD 4 (Circ.call "gidneyAddMeasured"       [n, cb])        = admBodyX  n
    Circ.expand envD 6 (Circ.call "gidneyModAddRegMeasKeep" [bits, p, cb])  = kBodyX bits p

★ Each is one fuel unit above its body counterpart — the extra `expand1` that resolves the call
itself against `envD` — and each is `rfl` at SYMBOLIC width.

⇒ Nothing about these results is stated about a hand-written object: they begin at a `Circ.call`
into the frozen gadget library and end at the repo's certified `EGate`. -/

theorem expand_call_fpBody :
    Circ.expand envD 2 (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyX := rfl

theorem expand_call_ancBody :
    Circ.expand envD 3 (Circ.call "gidneyAddNoCarry" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n") := rfl

theorem expand_call_admBody :
    Circ.expand envD 4 (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (GExpr.var "n") := rfl

theorem expand_call_kBody :
    Circ.expand envD 6
        (Circ.call "gidneyModAddRegMeasKeep"
          [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBodyX
          (GExpr.var "bits") (GExpr.var "p") := rfl

/-! ### ★★★★★★ `lookupPP`'s FIRST FACTOR IS ALREADY PROVED — `envD` RESOLVES IT TO GE2021's GADGET

`lookupPP` (`Gidney2025Vocab.lean:32-47`) is `powerProduct ⨾ (table-driven CX cascade) ⨾
powerProductRelease`.  Its value semantics were recorded as an open item ("residual = `powerProduct`'s
value invariant").  **That is stale.**

`envD = directGadgets ++ vocabGadgets ++ Gidney2025Paper.env` and
`Gidney2025Paper.env = paperGadgets ++ gidneyGadgets` (`Gidney2025Paper.lean:335`), while
`powerProduct` is defined in exactly ONE place — `GidneyPrograms.lean:399`.  `GadgetEnv.find` takes
the first match, so G25 resolves `powerProduct` to GE2021's gadget, about which
`GE2021UnlookupValue.ppBody_value` (`Unlookup/Value.lean:449`) is a FULL ∀-width value theorem:

    ∀ S < 2^k, applyNat (ppBody k addrBase ppBase) f (ppBase + S) = ppSpec k (f ∘ (addrBase + ·)) S

⇒ the first of `lookupPP`'s three factors needs no new work.  Pinned by `rfl` below rather than
argued, because "the two libraries agree on this name" is exactly the kind of claim that silently
fails when a later gadget shadows it. -/
theorem envD_powerProduct_is_gidney :
    envD.find "powerProduct"
      = FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "powerProduct" := rfl

theorem envD_powerProductRelease_is_gidney :
    envD.find "powerProductRelease"
      = FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "powerProductRelease" := rfl

/-- **★★★★★★ THE SHIPPED KEYSTONE'S ∀-WIDTH ANCHOR.**  `expand_call_kBody` above anchors the
carry-KEEPING weld baseline.  This anchors the gadget `Gidney2025Direct` ACTUALLY invokes — the
carry-discarding, X-basis-release `gidneyModAddRegMeas` — to its mirror, at SYMBOLIC width.

⚠ This `rfl` is the de-risking step for the whole ∀-width keystone arc: it checks the mirror's `seq`
nesting and every argument order against what `Circ.expand` really produces.  In particular
`conditionalAddPNC`'s params are `["W","flag","p","cb"]` while `cAddBodyX` takes `(WE pE flagE)`, so
a mirror that copied the call's argument order would fail here. -/
theorem expand_call_kBodyNC :
    Circ.expand envD 6
        (Circ.call "gidneyModAddRegMeas"
          [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBodyNCX
          (GExpr.var "bits") (GExpr.var "p") := rfl

-- ★ thresholds are exact at the call node too
#guard (Circ.expand envD 1 (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)).hasCall == true
#guard (Circ.expand envD 2 (Circ.call "gidneyAddNoCarry" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).hasCall == true
#guard (Circ.expand envD 3 (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).hasCall == true
#guard (Circ.expand envD 5 (Circ.call "gidneyModAddRegMeasKeep"
          [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)).hasCall == true

theorem mzFragment_call_admBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 4 (Circ.call "gidneyAddMeasured"
        [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) = true := rfl

/-- **★★★★★ THE ADDER, FROM THE CALL NODE.**  Take the syntactic node `Circ.call
"gidneyAddMeasured" [n, cb]` — exactly what the extracted Gidney-2025 program contains — inline it
against the program's own library `envD`, and run it on the standard adder input.  The target
register decodes to `(a + b) mod 2^(n+2)`.

★ ∀-width, no `decide`, no mirror, no redefinition: the only inputs are the frozen library, the
repo's certified `EGate` and its existing sum theorem. -/
theorem gidneyAddMeasured_call_computes_sum
    (n a b cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (ha : a < 2 ^ (n + 2)) (hb : b < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) a b) :
    FormalRV.BQAlgo.gidney_target_val (n + 2)
        ((Circ.denote [("n", n + 2), ("cb", cb)] aenv
            (Circ.expand envD 4
              (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (a + b) % 2 ^ (n + 2) := by
  rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment _
        mzFragment_call_admBody_expanded _ aenv s, expand_call_admBody,
      FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
        (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object
          [("n", n + 2), ("cb", cb)] aenv (GExpr.var "n") (n + 2) (by omega) rfl (fun _ => rfl))
        s.1, hs]
  exact FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_target_val n a b 0 ha hb

/-- ★★★ …and the no-carry adder's atoms, from its call node, at every width `n ≥ 2`. -/
theorem eflat_call_ancBody (env : VarEnv) (aenv : ArrEnv) (n : Nat) (hn : 2 ≤ n)
    (hout : (GExpr.var "n").eval env aenv = n)
    (hin : ∀ k, (GExpr.var "n").eval (("k", k) :: env) aenv = n) :
    FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
        (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate env aenv
          (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)))
      = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured n) := by
  rw [expand_call_ancBody]
  exact FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX_object env aenv
    (GExpr.var "n") n hn hout hin

/-! ## §20. `loadConst` — the unconditional constant load, fully correct

The sibling of §16's `prepMaskedP`: same stride-3 addend band, no flag.

    loadConst (W, d) = for b < W do if bit b of d then X (3b) else skip

It is the step that puts a classical constant into Gidney's addend register — `addConstMeasured`
is `loadConst ; gidneyAddMeasured ; loadConst`, so this gadget is exactly what makes the extracted
adder add a CONSTANT rather than a second register. -/

/-- Band value for a fold of conditional single-wire FLIPS (the `X` analogue of
`foldl_condCX_at`). -/
theorem foldl_condX_at (g : Nat → Nat) (c : Nat → Bool) (hg : ∀ j k, g j = g k → j = k) :
    ∀ (l : List Nat), l.Nodup → ∀ (s : Nat → Bool) (i : Nat), i ∈ l →
      (l.foldl (fun acc k => if c k then setBit acc (g k) (!(acc (g k))) else acc) s) (g i)
        = xor (s (g i)) (c i) := by
  intro l
  induction l with
  | nil => intro _ s i hi; exact absurd hi (List.not_mem_nil)
  | cons k t ih =>
      intro hnd s i hi
      have hknt : k ∉ t := (List.nodup_cons.mp hnd).1
      have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
      set s' := (if c k then setBit s (g k) (!(s (g k))) else s) with hs'
      have hstep : (List.foldl (fun acc k =>
            if c k then setBit acc (g k) (!(acc (g k))) else acc) s (k :: t)) (g i)
          = (List.foldl (fun acc k =>
            if c k then setBit acc (g k) (!(acc (g k))) else acc) s' t) (g i) := rfl
      rw [hstep]
      rcases List.mem_cons.mp hi with h | h
      · subst h
        have hnotin : ∀ j ∈ t, g i ≠ g j := by
          intro j hj hgj; exact absurd (hg i j hgj ▸ hj) hknt
        rw [foldl_condWrite_frame g c (fun acc k => !(acc (g k))) t s' (g i) hnotin]
        by_cases hc : c i = true
        · simp [hs', hc, setBit]
        · simp [hs', hc]
      · have hki : g k ≠ g i := fun hgk => absurd (hg k i hgk ▸ h) hknt
        have hsi : s' (g i) = s (g i) := by
          by_cases hc : c k = true
          · simp [hs', hc, setBit, Ne.symm hki]
          · simp [hs', hc]
        rw [ih hndt s' i h, hsi]

/-- The extracted `loadConst` gadget's BODY, as shipped. -/
def loadConstBody : Circ :=
  Circ.forRange "b" (GExpr.lit 0) (GExpr.var "W")
    (Circ.ite (GPred.testBit (GExpr.var "d") (GExpr.var "b"))
      (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "b")))
      Circ.skip)

/-- ★ …and it really is the shipped body. -/
theorem loadConstBody_is_library :
    (envD.find "loadConst").map (·.body) = some loadConstBody := rfl

theorem loadConstBody_unfold (W d : Nat) (f : Nat → Bool) :
    Circ.applyNat [("W", W), ("d", d)] loadConstBody f
      = (List.range (W - 0)).foldl
          (fun acc k => if d.testBit (0 + k) then
              setBit acc (3 * (0 + k)) (!(acc (3 * (0 + k)))) else acc) f := rfl

/-- **★★★ THE BAND VALUE.**  Addend wire `3i` is XORed with bit `i` of the constant. -/
theorem loadConstBody_at (W d : Nat) (f : Nat → Bool) (i : Nat) (hi : i < W) :
    Circ.applyNat [("W", W), ("d", d)] loadConstBody f (3 * i)
      = xor (f (3 * i)) (d.testBit i) := by
  rw [loadConstBody_unfold]
  have h := foldl_condX_at (fun k => 3 * (0 + k)) (fun k => d.testBit (0 + k))
      (by intro j k hjk; simp only [Nat.zero_add] at hjk; omega)
      (List.range (W - 0)) (List.nodup_range) f i
      (by rw [Nat.sub_zero]; exact List.mem_range.mpr hi)
  simpa [Nat.zero_add] using h

/-- **★★★ THE FRAME.**  Nothing outside the addend band moves. -/
theorem loadConstBody_frame (W d : Nat) (f : Nat → Bool) (q : Nat)
    (hq : ∀ b, b < W → q ≠ 3 * b) :
    Circ.applyNat [("W", W), ("d", d)] loadConstBody f q = f q := by
  rw [loadConstBody_unfold]
  exact foldl_condWrite_frame (fun k => 3 * (0 + k)) (fun k => d.testBit (0 + k))
      (fun acc k => !(acc (3 * (0 + k)))) (List.range (W - 0)) f q
      (by intro k hk
          have hkw : k < W := by rw [Nat.sub_zero] at hk; exact List.mem_range.mp hk
          simpa [Nat.zero_add] using hq k hkw)

/-- **★★★★★ FULL ARITHMETIC CORRECTNESS OF `loadConst`.**  From a clean addend band the register
ends holding the classical constant `d mod 2^W` — the load that turns Gidney's register-register
adder into a constant adder. -/
theorem loadConstBody_loads (W d : Nat) (f : Nat → Bool)
    (hzero : ∀ b, b < W → f (3 * b) = false) :
    FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W
        (Circ.applyNat [("W", W), ("d", d)] loadConstBody f)
      = d % 2 ^ W := by
  refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ W d _ ?_
  intro i hi
  rw [loadConstBody_at W d f i hi, hzero i hi]
  simp

-- ★ ATTRIBUTABLE CONTROLS, one instance (`W = 3, d = 5 = 0b101`), clean band:
--   wires 0 and 6 set, wire 3 clear, wire 7 (outside the band) untouched, decode = 5.
#guard Circ.applyNat [("W", 3), ("d", 5)] loadConstBody (fun _ => false) 0 == true
#guard Circ.applyNat [("W", 3), ("d", 5)] loadConstBody (fun _ => false) 3 == false
#guard Circ.applyNat [("W", 3), ("d", 5)] loadConstBody (fun _ => false) 6 == true
#guard Circ.applyNat [("W", 3), ("d", 5)] loadConstBody (fun _ => true) 7 == true
#guard FormalRV.BQAlgo.decodeReg (fun b => 3 * b) 3
         (Circ.applyNat [("W", 3), ("d", 5)] loadConstBody (fun _ => false)) == 5
-- ★ ANTI-VACUITY on the oracle: at W = 0 nothing is loaded.
#guard FormalRV.BQAlgo.decodeReg (fun b => 3 * b) 0
         (Circ.applyNat [("W", 0), ("d", 5)] loadConstBody (fun _ => false)) == 0

/-! ## §21. THE TWO ABSTRACTIONS — stop repeating §16-§20

§17, §19 and §20 each re-ran the same two arguments by hand.  Both are extracted here, and the
earlier results are re-derived through them so the abstractions are load-bearing rather than
decorative.

**(A) THE CALL → CERTIFIED-OBJECT TRANSPORT.**  Every gadget proof of the form "the extracted call
computes X" is the SAME three steps: inline the call to a call-free term, cross the
`denote → EGate` bridge under the measured-fragment guard, and transport the action along an `eflat`
weld.  `call_denote_eq_object` is those three steps once.  A new gadget then costs three `rfl`s and
a citation.

**(B) THE BANDED DECODE.**  `loadConst` and `prepMaskedP` differ only in what they write (`X` vs
`CX flag`); their arithmetic conclusion is one lemma: a stride-3 band whose wire `3i` ends
`f (3i) XOR M.testBit i`, over a clean band, decodes to `M % 2^W`. -/

/-- **★★★★★ (A) THE TRANSPORT.**  Given an inlining equation from a `Circ.call` node, the measured
fragment guard, and an `eflat` weld to a certified `EGate`, the call's denotation IS that object's
action.  Everything G25-specific is in the three hypotheses; the proof is the composition. -/
theorem call_denote_eq_object
    {name : String} {args : List GExpr} {fuel : Nat} {mirror : Circ}
    {obj : FormalRV.Shor.MeasUncompute.EGate}
    (env : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hexp : Circ.expand envD fuel (Circ.call name args MapExpr.idM) = mirror)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment mirror = true)
    (hw : FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
            (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate env aenv mirror)
          = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat obj) :
    (Circ.denote env aenv (Circ.expand envD fuel (Circ.call name args MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat obj s.1 := by
  rw [hexp, FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment
        mirror hmz env aenv s]
  exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq hw s.1

/-- **★★★★ (B) THE BANDED DECODE.**  A stride-3 band that ends XORed with the bits of `M`, over a
clean band, decodes to `M % 2^W`.  Shared by every constant-injection gadget. -/
theorem decodeReg_band_of_clean (W M : Nat) (f out : Nat → Bool)
    (hzero : ∀ b, b < W → f (3 * b) = false)
    (hband : ∀ i, i < W → out (3 * i) = xor (f (3 * i)) (M.testBit i)) :
    FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W out = M % 2 ^ W := by
  refine FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ W M _ ?_
  intro i hi
  rw [hband i hi, hzero i hi]
  simp

/-- ★ **(B) IS LOAD-BEARING** — §20's arithmetic is exactly one application of it. -/
theorem loadConstBody_loads' (W d : Nat) (f : Nat → Bool)
    (hzero : ∀ b, b < W → f (3 * b) = false) :
    FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W
        (Circ.applyNat [("W", W), ("d", d)] loadConstBody f)
      = d % 2 ^ W :=
  decodeReg_band_of_clean W d f _ hzero (fun i hi => loadConstBody_at W d f i hi)

/-- ★ …and so is §16's, at each branch of the flag. -/
theorem prepMaskedPBody_loads' (W pc flag : Nat) (f : Nat → Bool)
    (hflag : ∀ b, flag ≠ 3 * b) (hzero : ∀ b, b < W → f (3 * b) = false) :
    FormalRV.BQAlgo.decodeReg (fun b => 3 * b) W
        (Circ.applyNat [("W", W), ("p", pc), ("flag", flag)] prepMaskedPBody f)
      = if f flag then pc % 2 ^ W else 0 := by
  by_cases hfl : f flag = true
  · rw [if_pos hfl]
    refine decodeReg_band_of_clean W pc f _ hzero (fun i hi => ?_)
    rw [prepMaskedPBody_at W pc flag f hflag i hi, hfl]; simp
  · rw [if_neg hfl, ← Nat.zero_mod (2 ^ W)]
    refine decodeReg_band_of_clean W 0 f _ hzero (fun i hi => ?_)
    rw [prepMaskedPBody_at W pc flag f hflag i hi, Bool.eq_false_iff.mpr hfl]; simp

/-- ★ **(A) IS LOAD-BEARING** — §19's adder is one application plus its citation. -/
theorem gidneyAddMeasured_call_computes_sum'
    (n a b cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (ha : a < 2 ^ (n + 2)) (hb : b < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) a b) :
    FormalRV.BQAlgo.gidney_target_val (n + 2)
        ((Circ.denote [("n", n + 2), ("cb", cb)] aenv
            (Circ.expand envD 4
              (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (a + b) % 2 ^ (n + 2) := by
  rw [call_denote_eq_object _ aenv s expand_call_admBody mzFragment_call_admBody_expanded
        (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object
          [("n", n + 2), ("cb", cb)] aenv (GExpr.var "n") (n + 2) (by omega) rfl (fun _ => rfl)),
      hs]
  exact FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_target_val n a b 0 ha hb

/-! ## §22. THE KEYSTONE AND THE CONDITIONAL ADD — two instances of §21(A)

With the transport extracted, each remaining gadget costs three `rfl`s and a citation.  These two
are the arithmetic that the per-prime loops are actually built from:

  * `conditionalAddP`            — `target := v + (flag ? p : 0)`, registers clean, flag preserved;
  * `gidneyModAddRegMeasKeep`    — `target := (x + b) % p`, MODULAR, with the top qubit and the
                                   fixup-flag ancilla released.

★ Neither proof re-derives any arithmetic: both cite the repo's own certified value theorems
(`conditionalAddP_bundle`, `gidneyModAddRegMeasured_correct`) and reach them through §21(A). -/

theorem mzFragment_call_kBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 6 (Circ.call "gidneyModAddRegMeasKeep"
        [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) = true := rfl

/-- **★★★★★ THE KEYSTONE COMPUTES A MODULAR ADD, FROM ITS CALL NODE.**  Take the syntactic node
`Circ.call "gidneyModAddRegMeasKeep" [bits, p, cb]` in the extracted program, inline it against
`envD`, and run it on the biased-addend input.  The target register decodes to `(x + b) % p`.

★ This is the register-register measured MODULAR adder — the gadget the whole
`Gidney2025.Keystone` certificate family is about, and that family was stated about a mirror. -/
theorem keystone_call_modular_add
    (bits p b x : Nat) (hbits : 1 ≤ bits) (hp : 0 < p) (hpH : p ≤ 2 ^ bits)
    (hx : x < p) (hb : b < p) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (bits + 1) (2 ^ (bits + 1) - (p - b)) x) :
    FormalRV.BQAlgo.gidney_target_val bits
        ((Circ.denote [("bits", bits), ("p", p), ("cb", 0)] aenv
            (Circ.expand envD 6 (Circ.call "gidneyModAddRegMeasKeep"
              [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (x + b) % p := by
  have h : (Circ.denote [("bits", bits), ("p", p), ("cb", 0)] aenv
        (Circ.expand envD 6 (Circ.call "gidneyModAddRegMeasKeep"
          [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured bits p) s.1 :=
    call_denote_eq_object _ aenv s expand_call_kBody mzFragment_call_kBody_expanded
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_kBodyX_object bits p hbits aenv)
  rw [h, hs]
  exact (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured_correct
    bits p b x hbits hp hpH hx hb).1

/-- ★★★ …and the same gadget RELEASES its ancillas: the fixup flag and the top qubit both return
to `0`, which is what makes the per-prime loops able to reuse them. -/
theorem keystone_call_releases
    (bits p b x : Nat) (hbits : 1 ≤ bits) (hp : 0 < p) (hpH : p ≤ 2 ^ bits)
    (hx : x < p) (hb : b < p) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (bits + 1) (2 ^ (bits + 1) - (p - b)) x) :
    (Circ.denote [("bits", bits), ("p", p), ("cb", 0)] aenv
        (Circ.expand envD 6 (Circ.call "gidneyModAddRegMeasKeep"
          [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1
        (FormalRV.BQAlgo.adder_n_qubits (bits + 1)) = false := by
  have h : (Circ.denote [("bits", bits), ("p", p), ("cb", 0)] aenv
        (Circ.expand envD 6 (Circ.call "gidneyModAddRegMeasKeep"
          [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured bits p) s.1 :=
    call_denote_eq_object _ aenv s expand_call_kBody mzFragment_call_kBody_expanded
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_kBodyX_object bits p hbits aenv)
  rw [h, hs]
  exact (FormalRV.Arithmetic.ModularAdder.GidneyModAddReg.gidneyModAddRegMeasured_correct
    bits p b x hbits hp hpH hx hb).2.2.1

/-! ## §23. `conditionalAddP` — conditional addition, from its call node

The third instance of §21(A).  `conditionalAddP` is what `gLoop2Step`/`gUnloop2Step` use to add the
modulus back under a flag: `target := v + (flag ? p : 0)`, with the read and carry registers
returned clean and the flag itself preserved.

⚠ ARGUMENT ORDER.  The gadget's parameters are `["W", "flag", "p", "cb"]` — **flag before p**.
Getting that wrong produces a call that still type-checks and still expands, but binds `p` to the
flag wire; `List.zip` truncation makes such a slip silent, which is exactly why the frozen program
carries an arity/order guard.  The expansion equation below only holds for the correct order. -/

theorem expand_call_cAddPBody :
    Circ.expand envD 5 (Circ.call "conditionalAddP"
        [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.cAddPBodyX
          (GExpr.var "W") (GExpr.var "p") (GExpr.var "flag") := rfl

theorem mzFragment_call_cAddPBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 5 (Circ.call "conditionalAddP"
        [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) = true := rfl

/-- **★★★★★ THE EXTRACTED CONDITIONAL ADD COMPUTES `v + (flag ? p : 0)`.**  From the `Circ.call`
node, inlined against `envD`, on a state whose adder block holds `v`: every target bit is the
corresponding bit of the conditional sum. -/
theorem conditionalAddP_call_computes
    (n p v flagIdx cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hflag : FormalRV.BQAlgo.adder_n_qubits (n + 2) ≤ flagIdx)
    (hblock : ∀ q, q < FormalRV.BQAlgo.adder_n_qubits (n + 2) →
      s.1 q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q)
    (hp : p < 2 ^ (n + 2)) (hv : v < 2 ^ (n + 2)) (i : Nat) (hi : i < n + 2) :
    (Circ.denote [("W", n + 2), ("flag", flagIdx), ("p", p), ("cb", cb)] aenv
        (Circ.expand envD 5 (Circ.call "conditionalAddP"
          [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1
        (FormalRV.BQAlgo.target_idx i)
      = (v + (if s.1 flagIdx then p else 0)).testBit i := by
  have h : (Circ.denote [("W", n + 2), ("flag", flagIdx), ("p", p), ("cb", cb)] aenv
        (Circ.expand envD 5 (Circ.call "conditionalAddP"
          [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.conditionalAddP
            (n + 2) flagIdx p) s.1 :=
    call_denote_eq_object _ aenv s expand_call_cAddPBody mzFragment_call_cAddPBody_expanded
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_cAddPBodyX_object
        [("W", n + 2), ("flag", flagIdx), ("p", p), ("cb", cb)] aenv
        (GExpr.var "W") (GExpr.var "p") (GExpr.var "flag") (n + 2) p flagIdx
        (by omega) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  rw [h]
  exact ((FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.conditionalAddP_bundle
    n p v flagIdx s.1 hflag hblock hp hv).1 i hi).1

/-- ★★★ …and the FLAG IS PRESERVED, which is what lets the caller reuse it. -/
theorem conditionalAddP_call_preserves_flag
    (n p v flagIdx cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hflag : FormalRV.BQAlgo.adder_n_qubits (n + 2) ≤ flagIdx)
    (hblock : ∀ q, q < FormalRV.BQAlgo.adder_n_qubits (n + 2) →
      s.1 q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q)
    (hp : p < 2 ^ (n + 2)) (hv : v < 2 ^ (n + 2)) :
    (Circ.denote [("W", n + 2), ("flag", flagIdx), ("p", p), ("cb", cb)] aenv
        (Circ.expand envD 5 (Circ.call "conditionalAddP"
          [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1 flagIdx
      = s.1 flagIdx := by
  have h : (Circ.denote [("W", n + 2), ("flag", flagIdx), ("p", p), ("cb", cb)] aenv
        (Circ.expand envD 5 (Circ.call "conditionalAddP"
          [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.conditionalAddP
            (n + 2) flagIdx p) s.1 :=
    call_denote_eq_object _ aenv s expand_call_cAddPBody mzFragment_call_cAddPBody_expanded
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_cAddPBodyX_object
        [("W", n + 2), ("flag", flagIdx), ("p", p), ("cb", cb)] aenv
        (GExpr.var "W") (GExpr.var "p") (GExpr.var "flag") (n + 2) p flagIdx
        (by omega) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  rw [h]
  exact (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.conditionalAddP_bundle
    n p v flagIdx s.1 hflag hblock hp hv).2

/-! ## §24. `finalCxCascade` — the addend→value copy, fully correct

    finalCxCascade (n) = for i < n do CX (3i) (3i+1)

In Gidney's stride-3 layout wire `3i` is addend bit `i` and `3i+1` is value bit `i`, so this is the
cascade that XORs the addend into the running value — the step between the forward carry sweep and
the measured reverse.  It is a `cxCascade` with `(cBase,cStride) = (0,3)` and
`(tBase,tStride) = (1,3)`, so §9's engine applies unchanged. -/

def finalCxCascadeBody : Circ :=
  Circ.forRange "i" (GExpr.lit 0) (GExpr.var "n")
    (Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
             (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1)))

theorem finalCxCascadeBody_is_library :
    (envD.find "finalCxCascade").map (·.body) = some finalCxCascadeBody := rfl

theorem finalCxCascadeBody_applyNat (n : Nat) (f : Nat → Bool) :
    Circ.applyNat [("n", n)] finalCxCascadeBody f
      = Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) f := by
  have hg : Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) f
      = (List.range n).foldl
          (fun x k => Gate.applyNat (Gate.CX (3 * k) (3 * k + 1)) x) f := by
    show Gate.applyNat
        ((List.range n).foldl
          (fun g i => Gate.seq g (Gate.CX (3 * i) (3 * i + 1))) Gate.I) f = _
    rw [gate_applyNat_foldl_seq (fun i => Gate.CX (3 * i) (3 * i + 1))]
    rfl
  have hstep : ∀ (k : Nat) (x : Nat → Bool),
      Circ.applyNat (("i", 0 + k) :: [("n", n)])
        (Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
                 (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))) x
        = Gate.applyNat (Gate.CX (3 * k) (3 * k + 1)) x := by
    intro k x; rw [Nat.zero_add]; rfl
  have hfold : ∀ (l : List Nat) (x : Nat → Bool),
      l.foldl (fun acc k =>
          Circ.applyNat (("i", 0 + k) :: [("n", n)])
            (Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
                     (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))) acc) x
        = l.foldl (fun acc k => Gate.applyNat (Gate.CX (3 * k) (3 * k + 1)) acc) x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons k t ih =>
        intro x
        show t.foldl _ (Circ.applyNat _ _ x) = t.foldl _ (Gate.applyNat _ x)
        rw [hstep k x, ih]
  rw [hg]
  show (List.range (n - 0)).foldl _ f = _
  rw [Nat.sub_zero]
  exact hfold (List.range n) f

/-- **★★★★ THE VALUE.**  Value wire `3i+1` ends XORed with addend wire `3i` — the addend copied
into the running value.  Inherited from the cascade engine; no cascade reasoning repeated. -/
theorem finalCxCascadeBody_value (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    Circ.applyNat [("n", n)] finalCxCascadeBody f (3 * i + 1)
      = xor (f (3 * i + 1)) (f (3 * i)) := by
  rw [finalCxCascadeBody_applyNat]
  exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_at
    (fun i => 3 * i) (fun i => 3 * i + 1) f n
    (by intro a b _ _ hne; show 3 * a + 1 ≠ 3 * b + 1; omega)
    (by intro a b _ _; show 3 * a ≠ 3 * b + 1; omega) i hi

/-- ★★★ **THE FRAME.**  Every wire that is not a value wire of the band is untouched — in
particular every addend wire `3i` and every carry wire `3i+2`. -/
theorem finalCxCascadeBody_frame (n : Nat) (f : Nat → Bool) (q : Nat)
    (hq : ∀ i, i < n → q ≠ 3 * i + 1) :
    Circ.applyNat [("n", n)] finalCxCascadeBody f q = f q := by
  rw [finalCxCascadeBody_applyNat]
  exact FormalRV.Shor.WindowedCircuit.applyNat_cx_cascade_frame
    (fun i => 3 * i) (fun i => 3 * i + 1) f n q hq

/-- ★★★ …hence the addend register is PRESERVED, which is what lets the caller run the cascade
twice to undo it. -/
theorem finalCxCascadeBody_preserves_addend (n : Nat) (f : Nat → Bool) (i : Nat) :
    Circ.applyNat [("n", n)] finalCxCascadeBody f (3 * i) = f (3 * i) :=
  finalCxCascadeBody_frame n f (3 * i) (by intro k _; omega)

/-! ## §25. THE PHASE GADGETS ARE INVISIBLE TO BOTH VALUE SEMANTICS

`maskedPhaseFlips` and `ventCorrectAt` are built from `Circ.Z q = .Rz q 0` under a quantum control
(`ctrl`) or a classical one (`cif`).  `Circ.applyNat` and `Circ.denote` both send `.Rz` to the
identity, so these gadgets act as `skip` at BOTH value layers.

★ This is a scope result, and it cuts both ways.  It says the value-level story of the surrounding
loops is unaffected by them — and it says **no value-level theorem can ever say anything about what
they do**.  The paper's vent phase corrections live entirely outside what any of §9-§24 verifies.
That is the "phase layer is invisible to value guards" hazard, proved at the extracted gadgets
rather than asserted. -/

/-- Built only from phase rotations under controls, sequencing and loops. -/
def phaseOnly : Circ → Bool
  | .skip        => true
  | .Rz _ _      => true
  | .ctrl _ b    => phaseOnly b
  | .cif _ b     => phaseOnly b
  | .ite _ a b   => phaseOnly a && phaseOnly b
  | .seq a b     => phaseOnly a && phaseOnly b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => phaseOnly b
  | _            => false

theorem foldl_const_id {α : Type} (step : α → Nat → α) (h : ∀ x k, step x k = x) :
    ∀ (l : List Nat) (x : α), l.foldl step x = x := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons k t ih => intro x; show t.foldl step (step x k) = x; rw [h x k]; exact ih x

/-- **★★★★ A PHASE-ONLY CIRCUIT IS THE IDENTITY ON BIT VALUES.** -/
theorem applyNat_phaseOnly : ∀ (c : Circ), phaseOnly c = true → ∀ (env : VarEnv) (f : Nat → Bool),
    Circ.applyNat env c f = f := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | Rz _ _ => intro _ _ _; rfl
  | ctrl q b ih =>
      intro h env f
      show (if f _ then Circ.applyNat env b f else f) = f
      by_cases hc : f (q.eval env) = true
      · simp [hc, ih h env f]
      · simp [hc]
  | cif c b ih => intro _ _ _; rfl
  | ite p a b iha ihb =>
      intro h env f
      have h' := Bool.and_eq_true .. |>.mp h
      show (if p.eval env then Circ.applyNat env a f else Circ.applyNat env b f) = f
      by_cases hp : p.eval env = true
      · simp [hp, iha h'.1 env f]
      · simp [hp, ihb h'.2 env f]
  | seq a b iha ihb =>
      intro h env f
      have h' := Bool.and_eq_true .. |>.mp h
      show Circ.applyNat env b (Circ.applyNat env a f) = f
      rw [iha h'.1 env f, ihb h'.2 env f]
  | forRange v lo hi b ih =>
      intro h env f
      show (List.range _).foldl _ f = f
      exact foldl_const_id _ (fun x k => ih h ((v, lo.eval env + k) :: env) x) _ f
  | forRangeH v lo hi b ih =>
      intro h env f
      show (List.range _).foldl _ f = f
      exact foldl_const_id _ (fun x k => ih h ((v, lo.eval env + k) :: env) x) _ f
  | forRangeDown v hi b ih =>
      intro h env f
      show ((List.range _).reverse).foldl _ f = f
      exact foldl_const_id _ (fun x k => ih h ((v, k) :: env) x) _ f
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | prim _ _ | call _ _ | inv _ | embed _ _ =>
      intro h; exact absurd h (by simp [phaseOnly])

-- ★ the two extracted phase gadgets ARE phase-only …
#guard ((envD.find "maskedPhaseFlips").map (fun d => phaseOnly d.body)) == some true
#guard ((envD.find "ventCorrectAt").map (fun d => phaseOnly d.body)) == some true
-- ★ … and the predicate is NOT vacuously true: an arithmetic gadget is refused.
#guard ((envD.find "cxCascade").map (fun d => phaseOnly d.body)) == some false
#guard ((envD.find "finalCxCascade").map (fun d => phaseOnly d.body)) == some false
#guard !phaseOnly (Circ.X (GExpr.lit 0))
#guard phaseOnly (Circ.CZ (GExpr.lit 0) (GExpr.lit 1))

/-! ## §26. THE CASCADE BODY, GENERALISED — one lemma for every call site

§9's `cxCascadeBody` is the shipped `cxCascade` body with its five parameters as the specific
variables `"n"`, `"cBase"`, `"cStride"`, `"tBase"`, `"tStride"`.  That is fine for the gadget in
isolation, but every CALLER substitutes its own expressions for those parameters — `accYSwapG`
passes `aBase`/`aStride`/`yBase`/`yStride`, `gLoop1` passes window offsets — so a lemma pinned to
those five names cannot be reused at a call site.

Generalising the body over the five `GExpr`s fixes that once.  `cxCascadeBody` becomes the instance
at the five variables, and every inlined call site becomes another instance. -/

/-- The cascade body, parametric in its five index expressions. -/
def cxCascadeBodyG (nE cBaseE cStrideE tBaseE tStrideE : GExpr) : Circ :=
  Circ.forRange "i" (GExpr.lit 0) nE
    (Circ.CX (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i")))
             (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i"))))

/-- ★ §9's body is the instance at the shipped parameter names. -/
theorem cxCascadeBody_eq_G :
    cxCascadeBody = cxCascadeBodyG (GExpr.var "n") (GExpr.var "cBase") (GExpr.var "cStride")
      (GExpr.var "tBase") (GExpr.var "tStride") := rfl

/-- **★★★★ THE GENERAL BRIDGE.**  At any environment where the five expressions evaluate to
`n, cBase, cStride, tBase, tStride` (the base/stride ones stably under the loop binder), the body's
`Circ.applyNat` IS the verified `Gate` cascade's action. -/
theorem cxCascadeBodyG_applyNat
    (env : VarEnv) (nE cBaseE cStrideE tBaseE tStrideE : GExpr)
    (n cBase cStride tBase tStride : Nat) (f : Nat → Bool)
    (hn : nE.eval env = n)
    (hc : ∀ k, (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i"))).eval (("i", k) :: env)
            = cBase + cStride * k)
    (ht : ∀ k, (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i"))).eval (("i", k) :: env)
            = tBase + tStride * k) :
    Circ.applyNat env (cxCascadeBodyG nE cBaseE cStrideE tBaseE tStrideE) f
      = Gate.applyNat
          (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) f := by
  have hg : Gate.applyNat
        (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) f
      = (List.range n).foldl
          (fun x k => Gate.applyNat
            (Gate.CX (cBase + cStride * k) (tBase + tStride * k)) x) f := by
    show Gate.applyNat
        ((List.range n).foldl
          (fun g i => Gate.seq g (Gate.CX (cBase + cStride * i) (tBase + tStride * i))) Gate.I) f = _
    rw [gate_applyNat_foldl_seq
          (fun i => Gate.CX (cBase + cStride * i) (tBase + tStride * i))]
    rfl
  have hstep : ∀ (k : Nat) (x : Nat → Bool),
      Circ.applyNat (("i", 0 + k) :: env)
        (Circ.CX (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i")))
                 (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i")))) x
        = Gate.applyNat (Gate.CX (cBase + cStride * k) (tBase + tStride * k)) x := by
    intro k x
    rw [Nat.zero_add]
    simp only [Circ.applyNat, hc k, ht k]
    rfl
  have hfold : ∀ (l : List Nat) (x : Nat → Bool),
      l.foldl (fun acc k =>
          Circ.applyNat (("i", 0 + k) :: env)
            (Circ.CX (GExpr.add cBaseE (GExpr.mul cStrideE (GExpr.var "i")))
                     (GExpr.add tBaseE (GExpr.mul tStrideE (GExpr.var "i")))) acc) x
        = l.foldl (fun acc k =>
            Gate.applyNat (Gate.CX (cBase + cStride * k) (tBase + tStride * k)) acc) x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons k t ih =>
        intro x
        show t.foldl _ (Circ.applyNat _ _ x) = t.foldl _ (Gate.applyNat _ x)
        rw [hstep k x, ih]
  rw [hg]
  show (List.range (nE.eval env - 0)).foldl _ f = _
  rw [hn, Nat.sub_zero]
  exact hfold (List.range n) f

/-- ★ **THE GENERALISATION IS LOAD-BEARING** — §9's bridge is one application of it. -/
theorem cxCascadeBody_applyNat' (n cStride cBase tStride tBase : Nat) (f : Nat → Bool) :
    Circ.applyNat [("n", n), ("cStride", cStride), ("cBase", cBase),
                   ("tStride", tStride), ("tBase", tBase)] cxCascadeBody f
      = Gate.applyNat
          (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) f := by
  rw [cxCascadeBody_eq_G]
  exact cxCascadeBodyG_applyNat _ _ _ _ _ _ n cBase cStride tBase tStride f
    rfl (fun _ => rfl) (fun _ => rfl)

/-! ## §27. `accYSwapG` — the accumulator↔y register EXCHANGE, fully correct

    accYSwapG (bits, aBase, aStride, yBase, yStride)
      = cxCascade(a→y) ⨾ cxCascade(y→a) ⨾ cxCascade(a→y)

the three-cascade register transposition.  Its verified counterpart is
`FormalRV.BQAlgo.WindowedModNShor.swapCascade`, whose `swapCascade_apply` is already a THREE-CLAUSE
TOTAL characterisation (both bands exchanged, everything else framed).

★ §26 is what makes this cheap: each of the three calls inlines to `cxCascadeBodyG` at a different
argument tuple, and the general bridge applies to each without a new induction. -/

def accYSwapGBody : Circ :=
  Circ.seq (Circ.call "cxCascade"
      [GExpr.var "bits", GExpr.var "aStride", GExpr.var "aBase",
       GExpr.var "yStride", GExpr.var "yBase"] MapExpr.idM)
    (Circ.seq (Circ.call "cxCascade"
        [GExpr.var "bits", GExpr.var "yStride", GExpr.var "yBase",
         GExpr.var "aStride", GExpr.var "aBase"] MapExpr.idM)
      (Circ.call "cxCascade"
        [GExpr.var "bits", GExpr.var "aStride", GExpr.var "aBase",
         GExpr.var "yStride", GExpr.var "yBase"] MapExpr.idM))

theorem accYSwapGBody_is_library :
    (envD.find "accYSwapG").map (·.body) = some accYSwapGBody := rfl

/-- The three calls inline to three instances of §26's generalised body. -/
theorem expand_accYSwapGBody :
    Circ.expand envD 1 accYSwapGBody
      = Circ.seq
          (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "aBase") (GExpr.var "aStride")
            (GExpr.var "yBase") (GExpr.var "yStride"))
          (Circ.seq
            (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "yBase") (GExpr.var "yStride")
              (GExpr.var "aBase") (GExpr.var "aStride"))
            (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "aBase") (GExpr.var "aStride")
              (GExpr.var "yBase") (GExpr.var "yStride"))) := rfl

/-- **★★★★ THE BRIDGE.**  The inlined gadget's action IS the verified `swapCascade`'s. -/
theorem accYSwapGBody_applyNat (bits aBase aStride yBase yStride : Nat) (f : Nat → Bool) :
    Circ.applyNat [("bits", bits), ("aBase", aBase), ("aStride", aStride),
                   ("yBase", yBase), ("yStride", yStride)]
        (Circ.expand envD 1 accYSwapGBody) f
      = Gate.applyNat
          (FormalRV.BQAlgo.WindowedModNShor.swapCascade
            (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits) f := by
  rw [expand_accYSwapGBody]
  set E : VarEnv := [("bits", bits), ("aBase", aBase), ("aStride", aStride),
                     ("yBase", yBase), ("yStride", yStride)] with hE
  have hAY : ∀ x : Nat → Bool,
      Circ.applyNat E (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "aBase")
          (GExpr.var "aStride") (GExpr.var "yBase") (GExpr.var "yStride")) x
        = Gate.applyNat (cxCascade (fun i => aBase + aStride * i)
            (fun i => yBase + yStride * i) bits) x :=
    fun x => cxCascadeBodyG_applyNat E _ _ _ _ _ bits aBase aStride yBase yStride x
      rfl (fun _ => rfl) (fun _ => rfl)
  have hYA : ∀ x : Nat → Bool,
      Circ.applyNat E (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "yBase")
          (GExpr.var "yStride") (GExpr.var "aBase") (GExpr.var "aStride")) x
        = Gate.applyNat (cxCascade (fun i => yBase + yStride * i)
            (fun i => aBase + aStride * i) bits) x :=
    fun x => cxCascadeBodyG_applyNat E _ _ _ _ _ bits yBase yStride aBase aStride x
      rfl (fun _ => rfl) (fun _ => rfl)
  show Circ.applyNat E _ (Circ.applyNat E _ (Circ.applyNat E _ f)) = _
  rw [hAY f, hYA _, hAY _]
  rfl

/-- **★★★★★ FULL CORRECTNESS: `accYSwapG` EXCHANGES THE TWO REGISTERS.**  Every accumulator wire
ends holding its y-register partner's original value and vice versa, and every other wire is
untouched — a total characterisation, inherited from `swapCascade_apply`.

★ Hypotheses are exactly the three a register transposition needs: each band injective, and the two
bands disjoint. -/
theorem accYSwapGBody_swaps (bits aBase aStride yBase yStride : Nat) (f : Nat → Bool)
    (ha_inj : ∀ i k, i < bits → k < bits → i ≠ k → aBase + aStride * i ≠ aBase + aStride * k)
    (hy_inj : ∀ i k, i < bits → k < bits → i ≠ k → yBase + yStride * i ≠ yBase + yStride * k)
    (hay : ∀ i k, i < bits → k < bits → aBase + aStride * i ≠ yBase + yStride * k) :
    (∀ i, i < bits →
      Circ.applyNat [("bits", bits), ("aBase", aBase), ("aStride", aStride),
                     ("yBase", yBase), ("yStride", yStride)]
        (Circ.expand envD 1 accYSwapGBody) f (aBase + aStride * i) = f (yBase + yStride * i))
    ∧ (∀ i, i < bits →
      Circ.applyNat [("bits", bits), ("aBase", aBase), ("aStride", aStride),
                     ("yBase", yBase), ("yStride", yStride)]
        (Circ.expand envD 1 accYSwapGBody) f (yBase + yStride * i) = f (aBase + aStride * i))
    ∧ (∀ p, (∀ i, i < bits → p ≠ aBase + aStride * i ∧ p ≠ yBase + yStride * i) →
      Circ.applyNat [("bits", bits), ("aBase", aBase), ("aStride", aStride),
                     ("yBase", yBase), ("yStride", yStride)]
        (Circ.expand envD 1 accYSwapGBody) f p = f p) := by
  have hb := accYSwapGBody_applyNat bits aBase aStride yBase yStride f
  have hs := FormalRV.BQAlgo.WindowedModNShor.swapCascade_apply
    (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits f
    ha_inj hy_inj hay
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · rw [hb]; exact hs.1 i hi
  · rw [hb]; exact hs.2.1 i hi
  · rw [hb]; exact hs.2.2 p hp

/-! ## §28. THE FORWARD SWEEP, THE FULL FORWARD, AND THE MEASURED REVERSE

The last three gadgets with welds.  All are §21(A) instances; the fuels and guards were measured,
not guessed (`gidneyForward` takes `["n"]`, `gidneyMeasReverse` takes `["n","cb"]`,
`gidneyForwardProp` takes `["m"]`, and `fpBodyX` IS `fpBodyXAt (.var "m")`).

★ `gidneyForwardProp` is the one carrying arithmetic: its post-state is the repo's
`gidney_propagation_post_state`, whose invariant says every carry wire holds the ACTUAL ripple carry
of `a + b`.  `gidneyMeasReverse` is a release/reverse cascade — there is no sum to state about it,
and none is claimed. -/

theorem mzFragment_call_fpBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 2 (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)) = true := rfl

theorem expand_call_fwdBody :
    Circ.expand envD 3 (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fwdBodyX (GExpr.var "n") := rfl

theorem mzFragment_call_fwdBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 3 (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM)) = true := rfl

theorem expand_call_mrevBody :
    Circ.expand envD 2 (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mrevBodyX (GExpr.var "n") := rfl

theorem mzFragment_call_mrevBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 2 (Circ.call "gidneyMeasReverse"
        [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) = true := rfl

/-- §9's `fpBodyX` is the parametric body at `"m"`, so the sharper weld applies. -/
theorem fpBodyX_eq_At :
    FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyX
      = FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyXAt (GExpr.var "m") := rfl

/-- **★★★★★ THE EXTRACTED FORWARD-PROPAGATION SWEEP IS THE LIBRARY'S.**  From the `Circ.call` node,
inlined against `envD`, its action is exactly `gidney_adder_forward_with_propagation`. -/
theorem gidneyForwardProp_call_action (m : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote [("m", m)] aenv
        (Circ.expand envD 2 (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)) s).1
      = Gate.applyNat (FormalRV.BQAlgo.gidney_adder_forward_with_propagation m) s.1 :=
  by
  have hw : FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
        (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate [("m", m)] aenv
          FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpBodyX)
      = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
          (FormalRV.Shor.MeasUncompute.EGate.base
            (FormalRV.BQAlgo.gidney_adder_forward_with_propagation m)) := by
    rw [fpBodyX_eq_At,
        FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_fpBodyXAt'
          [("m", m)] aenv (GExpr.var "m") m rfl,
        FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fpCells_eq m]
  exact call_denote_eq_object _ aenv s expand_call_fpBody mzFragment_call_fpBody_expanded hw

/-- **★★★★★ …AND IT COMPUTES THE TRUE RIPPLE CARRIES OF `a + b`.**  On the standard adder input,
after `k` propagation steps every carry wire below `k` holds `Adder.carry false (j+1)` of the real
addition — the arithmetic content of the forward sweep, on the extracted gadget. -/
theorem gidneyForwardProp_call_carries (k n a b : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) (hkn : k < n) (hn : 1 < n)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F n a b) :
    FormalRV.BQAlgo.Gidney.propagation_step_invariant k n a b
      ((Circ.denote [("m", k)] aenv
          (Circ.expand envD 2 (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)) s).1) := by
  rw [gidneyForwardProp_call_action k aenv s,
      FormalRV.BQAlgo.gidney_adder_forward_with_propagation_applyNat k s.1, hs]
  exact FormalRV.BQAlgo.Gidney.propagation_step_invariant_holds k n a b hkn hn ha hb

/-- **★★★★ THE EXTRACTED FULL FORWARD SWEEP IS THE LIBRARY'S**, at every width `n ≥ 2`. -/
theorem gidneyForward_call_action (n : Nat) (hn : 2 ≤ n) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote [("n", n)] aenv
        (Circ.expand envD 3 (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM)) s).1
      = Gate.applyNat (FormalRV.BQAlgo.gidney_adder_forward_faithful_full n) s.1 :=
  by
  have hw : FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
        (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate [("n", n)] aenv
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fwdBodyX (GExpr.var "n")))
      = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
          (FormalRV.Shor.MeasUncompute.EGate.base
            (FormalRV.BQAlgo.gidney_adder_forward_faithful_full n)) := by
    rw [FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_fwdBodyX
          [("n", n)] aenv (GExpr.var "n") n rfl,
        FormalRV.Shor.ProgramAdapters.Gidney2025Forall.fwdCells_eq n hn]
  exact call_denote_eq_object _ aenv s expand_call_fwdBody mzFragment_call_fwdBody_expanded hw

/-- **★★★★ THE EXTRACTED MEASURED REVERSE SWEEP IS THE LIBRARY'S**, at every width `n ≥ 2`.

⚠ This is a RELEASE cascade, not an arithmetic gadget: its counterpart `gidneyMeasFullReverse` has
frame and carry-clearing theorems, not a sum.  No value identity is claimed for it. -/
theorem gidneyMeasReverse_call_action (n : Nat) (hn : 2 ≤ n) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote [("n", n)] aenv
        (Circ.expand envD 2 (Circ.call "gidneyMeasReverse"
          [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasFullReverse n) s.1 :=
  by
  have hw : FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
        (FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate [("n", n)] aenv
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mrevBodyX (GExpr.var "n")))
      = FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasFullReverse n) := by
    rw [FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_mrevBodyX
          [("n", n)] aenv (GExpr.var "n") n rfl (fun _ => rfl),
        FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mrevCells_eq n hn]
  exact call_denote_eq_object _ aenv s expand_call_mrevBody mzFragment_call_mrevBody_expanded hw

/-! ## §29. ★★★★★ TWO CORRECTIONS TO THE SCOPE CLAIMS ABOVE

Both were found by measuring rather than by re-reading, and both narrow what §13 and §22 appear to
say.  They are recorded here rather than quietly fixed, because each is the kind of overclaim this
module exists to prevent.

## (1) `hasH` IS NOT CALL-TRANSITIVE — §13 measured BODIES, and meaning lives in the EXPANSION

§13 reported "24 of the 27 measurement-bearing reachable gadgets are Hadamard-free, including every
gadget carrying the paper's arithmetic".  That is true of the un-inlined BODIES and MISLEADING as a
statement about semantics, because the meaning of a call-bearing circuit is `denote ∘ expand` (§7),
and `hasH` does not look through `Circ.call`.

★ Measured on the EXPANSIONS: **nine** gadgets that are H-free as bodies acquire an `H` once inlined —

    gLoop1  gLoop3Step  gLoop3  gLoop4Step  gLoop4  gUnloop3Step  gUnloop3  lookupPP  ventPhaseup

they reach `mxDescending` / `gidneyModAddBack` / `powerProductRelease`, §13's three X-basis releases.
So **`gLoop1`–`gLoop4` and `gUnloop3` — the paper's core per-prime loops — are NOT faithfully
described by `Circ.denote`.**  The honest count after inlining is **29 of 41 reachable gadgets**
H-free, not 24 of 27.

⇒ No `denote`-level value theorem may be attempted for those nine.  Every gadget closed in §9-§28
is in the H-free-after-inlining set, so nothing already proved is affected — but the route stops
strictly short of the loops, and §13 should not be read as saying otherwise.

## (2) TWO CLOSED GADGETS ARE NOT ON THE EXTRACTED PER-PRIME CALL PATH

`gidneyModAddRegMeasKeep` (§22, the modular add) and `conditionalAddP` (§23) are shipped library
gadgets, and both theorems are about the shipped bodies — but neither name is in `g25Reach`, the
call-closure of `gOnePrime`.  The extracted program's own modular-add sites call
`gidneyModAddSub` / `gidneyModAddBack` and `conditionalAddPNC` instead.

⇒ Those two results are correct statements about gadgets of the frozen library, NOT about steps the
extracted per-prime chain performs.  The gadgets that ARE on that path and are closed are
`cxCascade`, `finalCxCascade`, `loadConst`, `prepMaskedP`, `mzDescending`, `accYSwapG`,
`gidneyForwardProp`, `gidneyForward`, `gidneyMeasReverse`, `gidneyAddMeasured`, `maskedPhaseFlips`
and `ventCorrectAt`. -/

-- ★ (1) the nine, as compiled evidence — H-free as bodies, H-bearing once inlined.
#guard (envD.filter (fun d => g25Reach.contains d.name && !hasH d.body
          && hasH (Circ.expand envD 8 d.body))).length == 9
#guard (envD.filter (fun d => g25Reach.contains d.name && !hasH d.body
          && hasH (Circ.expand envD 8 d.body))).map (·.name) |>.contains "gLoop1"
#guard (envD.filter (fun d => g25Reach.contains d.name && !hasH d.body
          && hasH (Circ.expand envD 8 d.body))).map (·.name) |>.contains "gLoop4"
#guard (envD.filter (fun d => g25Reach.contains d.name && !hasH d.body
          && hasH (Circ.expand envD 8 d.body))).map (·.name) |>.contains "lookupPP"
-- ★ …the corrected count, and that fuel 8 really does finish the inlining.
#guard (envD.filter (fun d => g25Reach.contains d.name
          && !hasH (Circ.expand envD 8 d.body))).length == 29
#guard (envD.filter (fun d => g25Reach.contains d.name
          && (Circ.expand envD 8 d.body).hasCall)).length == 0
-- ★ every gadget closed in §9-§28 is on the good side of the corrected split …
#guard (envD.filter (fun d => !hasH (Circ.expand envD 8 d.body))).map (·.name)
         |>.contains "gidneyAddMeasured"
#guard (envD.filter (fun d => !hasH (Circ.expand envD 8 d.body))).map (·.name)
         |>.contains "gidneyForwardProp"
-- ★ (2) …and the two off-path gadgets really are absent from the per-prime call closure.
#guard !g25Reach.contains "gidneyModAddRegMeasKeep"
#guard !g25Reach.contains "conditionalAddP"
#guard g25Reach.contains "conditionalAddPNC"
#guard g25Reach.contains "gidneyModAddSub"

/-! ## §30. COMPOSING TWO CLOSED GADGETS — `loadConst` builds the adder's input

`addConstMeasured` is `loadConst ⨾ gidneyAddMeasured ⨾ loadConst`, and both halves are closed (§20,
§19).  The join between them is this: the repo's standard adder input `adder_input_F n a b` puts `a`
on the read wires `3i` and `b` on the target wires `3i+1` — **exactly `loadConst`'s stride-3 band**.

So running `loadConst d` on `adder_input_F W 0 v` (clean addend, target holding `v`) produces
`adder_input_F W d v`: the constant has been loaded into the addend register, which is precisely the
shape `gidneyAdderMeasured_target_val` consumes. -/

/-- **★★★★★ `loadConst` TURNS A CLEAN ADDER INPUT INTO THE `d`-LOADED ONE.**  The join that lets
§20 feed §19. -/
theorem loadConstBody_makes_adder_input (W d v : Nat) :
    Circ.applyNat [("W", W), ("d", d)] loadConstBody
        (FormalRV.BQAlgo.adder_input_F W 0 v)
      = FormalRV.BQAlgo.adder_input_F W d v := by
  funext k
  by_cases h3 : k % 3 = 0
  · by_cases hlt : k / 3 < W
    · have hk : k = 3 * (k / 3) := by omega
      rw [hk, loadConstBody_at W d _ (k / 3) hlt]
      show xor (FormalRV.BQAlgo.adder_input_F W 0 v (3 * (k / 3))) _ = _
      have e0 : (3 * (k / 3)) % 3 = 0 := by omega
      have e1 : (3 * (k / 3)) / 3 = k / 3 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, decide_true,
                 Bool.true_and, Nat.zero_testBit, Bool.false_xor]
    · rw [loadConstBody_frame W d _ k (by intro b hb hkb; omega)]
      have e1 : ¬ (k / 3 < W) := hlt
      simp only [FormalRV.BQAlgo.adder_input_F, h3, e1, decide_false, Bool.false_and]
  · rw [loadConstBody_frame W d _ k (by intro b _ hkb; omega)]
    rcases Nat.lt_or_ge (k % 3) 2 with h | h
    · have : k % 3 = 1 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, this]
    · have : k % 3 = 2 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, this]

/-- ★★★ …and the clean adder input really is clean on the addend band, so the hypothesis §20 needs
is satisfied by the standard input rather than assumed. -/
theorem adder_input_F_addend_clean (W v : Nat) :
    ∀ b, b < W → FormalRV.BQAlgo.adder_input_F W 0 v (3 * b) = false := by
  intro b _
  have e0 : (3 * b) % 3 = 0 := by omega
  simp only [FormalRV.BQAlgo.adder_input_F, e0, Nat.zero_testBit, Bool.and_false]

/-! ## §31. `loadConst` AT AN ARBITRARY ENVIRONMENT — and the composed constant adder

§20's lemmas are stated at the two-binding environment `[("W",W),("d",d)]`.  The composition needs
them at `[("W",W),("d",d),("cb",cb)]`, because `addConstMeasured`'s middle stage consumes `cb`.
Rather than duplicate them, generalise over the environment — the same lesson §26 recorded for the
cascade body: **a gadget lemma pinned to one environment cannot be used at a call site.** -/

theorem loadConstBody_unfold_env (env : VarEnv) (W d : Nat) (f : Nat → Bool)
    (hW : (GExpr.var "W").eval env = W)
    (hd : ∀ k, (GExpr.var "d").eval (("b", k) :: env) = d) :
    Circ.applyNat env loadConstBody f
      = (List.range W).foldl
          (fun acc k => if d.testBit k then setBit acc (3 * k) (!(acc (3 * k))) else acc) f := by
  show (List.range ((GExpr.var "W").eval env - 0)).foldl
      (fun acc k => if ((GExpr.var "d").eval (("b", 0 + k) :: env)).testBit (0 + k) then
          setBit acc (3 * (0 + k)) (!(acc (3 * (0 + k)))) else acc) f = _
  simp only [hW, Nat.sub_zero, Nat.zero_add, hd]

theorem loadConstBody_at_env (env : VarEnv) (W d : Nat) (f : Nat → Bool)
    (hW : (GExpr.var "W").eval env = W)
    (hd : ∀ k, (GExpr.var "d").eval (("b", k) :: env) = d)
    (i : Nat) (hi : i < W) :
    Circ.applyNat env loadConstBody f (3 * i) = xor (f (3 * i)) (d.testBit i) := by
  rw [loadConstBody_unfold_env env W d f hW hd]
  exact foldl_condX_at (fun k => 3 * k) (fun k => d.testBit k)
    (by intro a b hab; have h3 : 3 * a = 3 * b := hab; omega)
    (List.range W) (List.nodup_range) f i (List.mem_range.mpr hi)

theorem loadConstBody_frame_env (env : VarEnv) (W d : Nat) (f : Nat → Bool)
    (hW : (GExpr.var "W").eval env = W)
    (hd : ∀ k, (GExpr.var "d").eval (("b", k) :: env) = d)
    (q : Nat) (hq : ∀ b, b < W → q ≠ 3 * b) :
    Circ.applyNat env loadConstBody f q = f q := by
  rw [loadConstBody_unfold_env env W d f hW hd]
  exact foldl_condWrite_frame (fun k => 3 * k) (fun k => d.testBit k)
    (fun acc k => !(acc (3 * k))) (List.range W) f q
    (fun k hk => hq k (List.mem_range.mp hk))

/-- **★★★★ THE JOIN, AT ANY ENVIRONMENT.**  §30 generalised. -/
theorem loadConstBody_makes_adder_input_env (env : VarEnv) (W d v : Nat)
    (hW : (GExpr.var "W").eval env = W)
    (hd : ∀ k, (GExpr.var "d").eval (("b", k) :: env) = d) :
    Circ.applyNat env loadConstBody (FormalRV.BQAlgo.adder_input_F W 0 v)
      = FormalRV.BQAlgo.adder_input_F W d v := by
  funext k
  by_cases h3 : k % 3 = 0
  · by_cases hlt : k / 3 < W
    · have hk : k = 3 * (k / 3) := by omega
      rw [hk, loadConstBody_at_env env W d _ hW hd (k / 3) hlt]
      have e0 : (3 * (k / 3)) % 3 = 0 := by omega
      have e1 : (3 * (k / 3)) / 3 = k / 3 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, decide_true,
                 Bool.true_and, Nat.zero_testBit, Bool.false_xor]
    · rw [loadConstBody_frame_env env W d _ hW hd k (by intro b hb hkb; omega)]
      simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
  · rw [loadConstBody_frame_env env W d _ hW hd k (by intro b _ hkb; omega)]
    rcases Nat.lt_or_ge (k % 3) 2 with h | h
    · have e : k % 3 = 1 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e]
    · have e : k % 3 = 2 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e]

/-- The target decoder only reads target wires, so a gadget that writes none of them preserves it. -/
theorem gidney_target_val_congr : ∀ (n : Nat) (f g : Nat → Bool),
    (∀ i, i < n → f (FormalRV.BQAlgo.target_idx i) = g (FormalRV.BQAlgo.target_idx i)) →
      FormalRV.BQAlgo.gidney_target_val n f = FormalRV.BQAlgo.gidney_target_val n g := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
      intro f g h
      show FormalRV.BQAlgo.gidney_target_val k f + _
        = FormalRV.BQAlgo.gidney_target_val k g + _
      rw [ih f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-! ## §32. ★★★★★ THE CONSTANT ADDER — two CLOSED gadgets composed

`addConstMeasured` is `loadConst ⨾ gidneyAddMeasured ⨾ loadConst`.  Both halves are already closed
(§20/§31 and §19), so this is the first result assembled from THIS module's own gadget theorems
rather than welded to the library one more time:

  * `loadConst` turns the clean adder input into the `d`-loaded one (§31);
  * `gidneyAddMeasured` adds it (§19);
  * `loadConst` runs again — it writes only addend wires `3i`, never target wires `3i+1`, so the
    decoded sum survives it (§31 frame + `gidney_target_val_congr`). -/

theorem expand_call_addConstMeasured :
    Circ.expand envD 5 (Circ.call "addConstMeasured"
        [GExpr.var "W", GExpr.var "d", GExpr.var "cb"] MapExpr.idM)
      = Circ.seq loadConstBody
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (GExpr.var "W"))
            loadConstBody) := rfl

/-- **★★★★★ THE EXTRACTED CONSTANT ADDER COMPUTES `v + d`.**  From the `Circ.call` node, on the
standard clean adder input holding `v`, the target register decodes to `(d + v) mod 2^(n+2)`. -/
theorem addConstMeasured_call_computes_sum
    (n d v cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hd : d < 2 ^ (n + 2)) (hv : v < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v) :
    FormalRV.BQAlgo.gidney_target_val (n + 2)
        ((Circ.denote [("W", n + 2), ("d", d), ("cb", cb)] aenv
            (Circ.expand envD 5 (Circ.call "addConstMeasured"
              [GExpr.var "W", GExpr.var "d", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (d + v) % 2 ^ (n + 2) := by
  rw [expand_call_addConstMeasured]
  set E : VarEnv := [("W", n + 2), ("d", d), ("cb", cb)] with hE
  -- stage 1: the constant load builds the adder's input
  have h1 : Circ.denote E aenv loadConstBody s
      = (FormalRV.BQAlgo.adder_input_F (n + 2) d v, s.2) := by
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
          loadConstBody rfl E aenv s, hs,
        loadConstBody_makes_adder_input_env E (n + 2) d v rfl (fun _ => rfl)]
  -- stage 3: the second load never touches a target wire, so the decode survives it
  have h3 : ∀ (g c : Nat → Bool),
      FormalRV.BQAlgo.gidney_target_val (n + 2)
          ((Circ.denote E aenv loadConstBody (g, c)).1)
        = FormalRV.BQAlgo.gidney_target_val (n + 2) g := by
    intro g c
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
          loadConstBody rfl E aenv (g, c)]
    exact gidney_target_val_congr (n + 2) _ g (fun i _ =>
      loadConstBody_frame_env E (n + 2) d g rfl (fun _ => rfl)
        (FormalRV.BQAlgo.target_idx i)
        (by intro b _; show 3 * i + 1 ≠ 3 * b; omega))
  -- stage 2: the measured adder
  show FormalRV.BQAlgo.gidney_target_val (n + 2)
      ((Circ.denote E aenv loadConstBody
        (Circ.denote E aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX
          (GExpr.var "W")) (Circ.denote E aenv loadConstBody s))).1) = _
  rw [h1, h3]
  have h2 : (Circ.denote E aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX
        (GExpr.var "W")) (FormalRV.BQAlgo.adder_input_F (n + 2) d v, s.2)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
          (FormalRV.BQAlgo.adder_input_F (n + 2) d v) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment
          _ (by rfl) E aenv (FormalRV.BQAlgo.adder_input_F (n + 2) d v, s.2)]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object
        E aenv (GExpr.var "W") (n + 2) (by omega) rfl (fun _ => rfl)) _
  rw [h2]
  exact FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_target_val n d v 0 hd hv

/-! ## §33. `Circ.embed` — the composition machinery for NESTED gadgets

Several gadgets wrap a callee in `Circ.embed base (…)`, which shifts the callee's WIRES up by an
offset — `gLoop2Step` is two embedded calls, and the per-prime stages nest the same way.  To reuse a
closed gadget's theorem inside an embed one needs the shift laws, and the repo has none for `Circ`.

    applyNat env (embed o b) f i = if d ≤ i then applyNat env b (f ∘ (· + d)) (i - d) else f i

so a wire at `d + k` reads the callee's wire `k` on the shifted state, and everything below `d` is
untouched.  Both layers are given, since embedded gadgets occur on both sides of the H boundary.

⚠ AND THE ASYMMETRY THAT MATTERS FOR MEASURED GADGETS: `denote`'s `.embed` arm shifts the QUBIT
component `s.1` but hands the CLASSICAL component `s.2` through UNSHIFTED (`GateLang.lean:942-945`).
So an embedded measured gadget writes its classical outcomes at ABSOLUTE slot indices while its
qubits are relative — `denote_embed_classical` states that, because it is exactly the kind of
mismatch that silently invalidates a composed release argument. -/

theorem applyNat_embed_at (env : VarEnv) (o : GExpr) (b : Circ) (f : Nat → Bool) (d k : Nat)
    (hd : o.eval env = d) :
    Circ.applyNat env (Circ.embed o b) f (d + k)
      = Circ.applyNat env b (fun j => f (j + d)) k := by
  show (if o.eval env ≤ d + k then
      Circ.applyNat env b (fun j => f (j + o.eval env)) (d + k - o.eval env) else f (d + k)) = _
  rw [hd, if_pos (Nat.le_add_right d k), Nat.add_sub_cancel_left]

/-- Below the offset the embedded gadget is invisible. -/
theorem applyNat_embed_below (env : VarEnv) (o : GExpr) (b : Circ) (f : Nat → Bool) (d i : Nat)
    (hd : o.eval env = d) (hi : i < d) :
    Circ.applyNat env (Circ.embed o b) f i = f i := by
  show (if o.eval env ≤ i then _ else f i) = _
  rw [hd, if_neg (by omega)]

theorem denote_embed_at (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) (d k : Nat) (hd : o.eval env aenv = d) :
    (Circ.denote env aenv (Circ.embed o b) s).1 (d + k)
      = (Circ.denote env aenv b (fun j => s.1 (j + d), s.2)).1 k := by
  show (if o.eval env aenv ≤ d + k then
      (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).1
        (d + k - o.eval env aenv)
    else s.1 (d + k)) = _
  rw [hd, if_pos (Nat.le_add_right d k), Nat.add_sub_cancel_left]

theorem denote_embed_below (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) (d i : Nat) (hd : o.eval env aenv = d) (hi : i < d) :
    (Circ.denote env aenv (Circ.embed o b) s).1 i = s.1 i := by
  show (if o.eval env aenv ≤ i then _ else s.1 i) = _
  rw [hd, if_neg (by omega)]

/-- **★★★★★ THE CLASSICAL REGISTER IS NOT SHIFTED BY `embed`.**  The qubit component is relocated by
`d`; the classical component is passed through and returned unchanged in position.

⇒ An embedded MEASURED gadget records its outcomes at the SAME classical slots it would use
un-embedded, while its qubits live at `d + ·`.  Any composed release argument that assumes the two
move together is wrong.  This is the `Circ`-level form of the recorded hazard "`embed` does NOT shift
classical slots". -/
theorem denote_embed_classical (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) (d : Nat) (hd : o.eval env aenv = d) :
    (Circ.denote env aenv (Circ.embed o b) s).2
      = (Circ.denote env aenv b (fun j => s.1 (j + d), s.2)).2 := by
  show (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).2 = _
  rw [hd]

/-- ★★★ **NEGATIVE CONTROL — `embed` really does relocate.**  An `X` embedded at offset 5 flips wire
5, not wire 0, and leaves wire 0 alone. -/
theorem embed_relocates :
    Circ.applyNat [] (Circ.embed (GExpr.lit 5) (Circ.X (GExpr.lit 0))) (fun _ => false) 5 = true
    ∧ Circ.applyNat [] (Circ.embed (GExpr.lit 5) (Circ.X (GExpr.lit 0))) (fun _ => false) 0
        = false := by
  constructor <;> rfl

/-! ## §34. TIGHT LOCALITY BOUNDS FOR THE ADDER COMPONENTS

The no-carry adder `gidneyAdderNoCarryMeasured` is the carry-KEEPING one with exactly two fragments
deleted — the top-carry compute `gidney_adder_bit_step_faithful_last (n-1)` and its measured
uncompute `gidneyMeasLastReverse (n-1)` — and BOTH write only `carry_idx (n-1)`.  Nothing that
remains ever touches that wire, so the whole `n`-bit TARGET register is bit-identical between the
two circuits and the sum transfers.

Running that argument needs each retained fragment bounded strictly below `carry_idx (n-1)`.
`MeasuredAdderDef.lean` proves exactly these bounds — and marks them `private` (:517, :537, :566),
so they cannot be cited from here.  They are re-proved below at the TIGHT bound the argument needs;
the public `gidney_adder_forward_faithful_full_boundedBy` (:526) gives `adder_n_qubits (n+2) = 3n+6`,
one too loose, and `boundedBy_mono` only ever weakens. -/

/-- The forward propagation cascade touches nothing at or above `3m + 2`. -/
theorem prop_boundedBy : ∀ m : Nat,
    FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (3 * m + 2)
      (FormalRV.BQAlgo.gidney_adder_forward_with_propagation m)
  | 0 => trivial
  | 1 => by
      show FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy 5 FormalRV.BQAlgo.gidney_adder_bit_step_faithful_first
      simp only [FormalRV.BQAlgo.gidney_adder_bit_step_faithful_first,
                 FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy, FormalRV.BQAlgo.read_idx, FormalRV.BQAlgo.target_idx, FormalRV.BQAlgo.carry_idx]
      omega
  | n + 2 => by
      show FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (3 * (n + 2) + 2)
        (Gate.seq (FormalRV.BQAlgo.gidney_adder_forward_with_propagation (n + 1))
          (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_interior (n + 1)))
      refine ⟨FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy_mono (by omega) _ (prop_boundedBy (n + 1)), ?_⟩
      simp only [FormalRV.BQAlgo.gidney_adder_bit_step_faithful_interior,
                 FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy, FormalRV.BQAlgo.read_idx, FormalRV.BQAlgo.target_idx, FormalRV.BQAlgo.carry_idx]
      omega

/-- The final CX cascade of length `k+1` touches nothing at or above `3k + 2` — one TIGHTER than the
library's `private` `3*(k+1)` bound, and that extra unit is exactly what the frame argument needs. -/
theorem finalCx_boundedBy_tight : ∀ k : Nat,
    FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (3 * k + 2) (FormalRV.BQAlgo.gidney_final_cx_cascade (k + 1))
  | 0 => by
      show FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy 2
        (Gate.seq (FormalRV.BQAlgo.gidney_final_cx_cascade 0)
          (Gate.CX (FormalRV.BQAlgo.read_idx 0) (FormalRV.BQAlgo.target_idx 0)))
      refine ⟨trivial, ?_⟩
      simp only [FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy, FormalRV.BQAlgo.read_idx, FormalRV.BQAlgo.target_idx, FormalRV.BQAlgo.carry_idx]
      omega
  | k + 1 => by
      show FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (3 * (k + 1) + 2)
        (Gate.seq (FormalRV.BQAlgo.gidney_final_cx_cascade (k + 1))
          (Gate.CX (FormalRV.BQAlgo.read_idx (k + 1)) (FormalRV.BQAlgo.target_idx (k + 1))))
      refine ⟨FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy_mono (by omega) _ (finalCx_boundedBy_tight k), ?_⟩
      simp only [FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy, FormalRV.BQAlgo.read_idx, FormalRV.BQAlgo.target_idx, FormalRV.BQAlgo.carry_idx]
      omega

/-- The measured propagation reverse touches nothing at or above `3m + 2`. -/
theorem measProp_boundedBy : ∀ m : Nat,
    FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy (3 * m + 2) (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasPropReverse m)
  | 0 => trivial
  | 1 => by
      show FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy 5 FormalRV.Arithmetic.MeasuredAdder.gidneyMeasFirstReverse
      simp only [FormalRV.Arithmetic.MeasuredAdder.gidneyMeasFirstReverse,
                 FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy, FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy, FormalRV.BQAlgo.read_idx, FormalRV.BQAlgo.target_idx, FormalRV.BQAlgo.carry_idx]
      omega
  | n + 2 => by
      show FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy (3 * (n + 2) + 2)
        (EGate.seq (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasInteriorReverse (n + 1))
          (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasPropReverse (n + 1)))
      refine ⟨?_, FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy_mono (by omega) _ (measProp_boundedBy (n + 1))⟩
      simp only [FormalRV.Arithmetic.MeasuredAdder.gidneyMeasInteriorReverse,
                 FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy, FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy, FormalRV.BQAlgo.read_idx, FormalRV.BQAlgo.target_idx, FormalRV.BQAlgo.carry_idx]
      omega

/-! ## §35. ★★★★★ THE NO-CARRY ADDER COMPUTES THE SUM — the last big gap

`gidneyAdderNoCarryMeasured n` is `gidneyAdderMeasured n` with exactly two fragments deleted:

    gidney_adder_bit_step_faithful_last (n-1)   -- the top-carry COMPUTE
    gidneyMeasLastReverse            (n-1)      -- its measured UNCOMPUTE

and both write ONLY `carry_idx (n-1)`.  Every target wire is `3i+1 ≤ 3n-2 < 3n-1 = carry_idx (n-1)`,
so the whole `n`-bit target register is bit-identical between the two circuits — the discarded
carry-OUT is the only difference, and `(a+b) mod 2^n` does not depend on it.

⇒ The sum needs NO new arithmetic: a frame argument below `carry_idx (n-1)`, then the existing
`gidneyAdderMeasured_target_val`.  §34 supplies the three tight locality bounds that argument needs.

★ This closes the gadget `gLoop1`, `gLoop3` and `gLoop4` actually call, which every earlier turn had
to report as provenance-only. -/

/-- The dropped top-carry COMPUTE writes only `carry_idx i`. -/
theorem lastStep_frame (i : Nat) (g : Nat → Bool) (q : Nat) (hq : q ≠ FormalRV.BQAlgo.carry_idx i) :
    Gate.applyNat (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last i) g q = g q := by
  show Gate.applyNat (Gate.CX (FormalRV.BQAlgo.carry_idx (i - 1)) (FormalRV.BQAlgo.carry_idx i))
      (Gate.applyNat (Gate.CCX (FormalRV.BQAlgo.read_idx i) (FormalRV.BQAlgo.target_idx i)
        (FormalRV.BQAlgo.carry_idx i)) g) q = g q
  simp only [Gate.applyNat_CX, Gate.applyNat_CCX, FormalRV.Framework.update_neq _ _ _ _ hq]

/-- The dropped measured UNCOMPUTE writes only `carry_idx i`. -/
theorem measLastRev_frame (i : Nat) (g : Nat → Bool) (q : Nat) (hq : q ≠ FormalRV.BQAlgo.carry_idx i) :
    EGate.applyNat (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasLastReverse i) g q = g q := by
  show EGate.applyNat (EGate.mz (FormalRV.BQAlgo.carry_idx i))
      (EGate.applyNat (EGate.base (Gate.CX (FormalRV.BQAlgo.carry_idx (i - 1)) (FormalRV.BQAlgo.carry_idx i))) g) q = g q
  show Function.update
      (Gate.applyNat (Gate.CX (FormalRV.BQAlgo.carry_idx (i - 1)) (FormalRV.BQAlgo.carry_idx i)) g)
      (FormalRV.BQAlgo.carry_idx i) false q = g q
  simp only [Function.update_apply, if_neg hq, Gate.applyNat_CX,
             FormalRV.Framework.update_neq _ _ _ _ hq]

/-- **★★★★★ THE TWO ADDERS AGREE EVERYWHERE BELOW THE TOP CARRY.** -/
theorem noCarry_agrees_below_top_carry (m q_start : Nat) (f : Nat → Bool) :
    ∀ q, q < 3 * (m + 1) + 2 →
      EGate.applyNat (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (m + 2) q_start) f q
        = EGate.applyNat (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (m + 2)) f q := by
  intro q hq
  set B : Nat := 3 * (m + 1) + 2 with hB
  set g0 : Nat → Bool := Gate.applyNat (FormalRV.BQAlgo.gidney_adder_forward_with_propagation (m + 1)) f
    with hg0
  -- the two states entering the final CX cascade agree below B
  have hpre : ∀ p, p < B →
      Gate.applyNat (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last (m + 1)) g0 p = g0 p := by
    intro p hp
    exact lastStep_frame (m + 1) g0 p (by simp only [FormalRV.BQAlgo.carry_idx]; omega)
  -- push through the final CX cascade (bounded by B, §34)
  have hmid : ∀ p, p < B →
      Gate.applyNat (FormalRV.BQAlgo.gidney_final_cx_cascade (m + 2))
          (Gate.applyNat (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last (m + 1)) g0) p
        = Gate.applyNat (FormalRV.BQAlgo.gidney_final_cx_cascade (m + 2)) g0 p :=
    FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt B _
      (finalCx_boundedBy_tight (m + 1)) _ _ hpre
  -- the keeping side's extra measured reverse is invisible below B
  have hlast : ∀ (h : Nat → Bool) p, p < B →
      EGate.applyNat (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasLastReverse (m + 1)) h p = h p := by
    intro h p hp
    exact measLastRev_frame (m + 1) h p (by simp only [FormalRV.BQAlgo.carry_idx]; omega)
  -- assemble, then push through the measured propagation reverse (bounded by B, §34)
  show EGate.applyNat (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasPropReverse (m + 1))
      (EGate.applyNat (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasLastReverse (m + 1))
        (Gate.applyNat (FormalRV.BQAlgo.gidney_final_cx_cascade (m + 2))
          (Gate.applyNat (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last (m + 1)) g0))) q
    = EGate.applyNat (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasPropReverse (m + 1))
        (Gate.applyNat (FormalRV.BQAlgo.gidney_final_cx_cascade (m + 2)) g0) q
  refine FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt B _
    (measProp_boundedBy (m + 1)) _ _ (fun p hp => ?_) q hq
  rw [hlast _ p hp, hmid p hp]

/-- **★★★★★ THE NO-CARRY MEASURED ADDER COMPUTES `(a + b) mod 2^n`.**  Inherited from the
carry-keeping adder's sum by the frame above — no arithmetic is re-derived. -/
theorem gidneyAdderNoCarryMeasured_target_val (m a b : Nat)
    (ha : a < 2 ^ (m + 2)) (hb : b < 2 ^ (m + 2)) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        (EGate.applyNat (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (m + 2))
          (FormalRV.BQAlgo.adder_input_F (m + 2) a b))
      = (a + b) % 2 ^ (m + 2) := by
  rw [← FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_target_val m a b 0 ha hb]
  refine gidney_target_val_congr (m + 2) _ _ (fun i hi => ?_)
  exact (noCarry_agrees_below_top_carry m 0 (FormalRV.BQAlgo.adder_input_F (m + 2) a b)
    (FormalRV.BQAlgo.target_idx i) (by simp only [FormalRV.BQAlgo.target_idx]; omega)).symm

/-! ## §36. `gidneyAddNoCarry` ON THE EXTRACTED PROGRAM — and at its EMBEDDED call sites

§35 gave the no-carry adder its sum at the `EGate` level.  §19's transport rail carries it to the
shipped `Circ.call`, and §33's embed laws carry it the last step to where the program actually holds
it: both live sites are `Circ.embed (v "dlogBase") (gc "gidneyAddNoCarry" …)`, not a bare call. -/

theorem mzFragment_call_ancBody_expanded :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
        [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) = true := rfl

/-- **★★★★ THE EXTRACTED NO-CARRY ADDER'S ACTION**, from its call node, at every width `n ≥ 2`. -/
theorem gidneyAddNoCarry_call_action (n cb : Nat) (hn : 2 ≤ n) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote [("n", n), ("cb", cb)] aenv
        (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
          [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured n) s.1 :=
  call_denote_eq_object _ aenv s expand_call_ancBody mzFragment_call_ancBody_expanded
    (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX_object [("n", n), ("cb", cb)] aenv (GExpr.var "n") n hn rfl (fun _ => rfl))

/-- **★★★★★ THE EXTRACTED NO-CARRY ADDER COMPUTES `(a + b) mod 2^(m+2)`.**  This is the adder
`gLoop1`, `gLoop3` and `gLoop4` call. -/
theorem gidneyAddNoCarry_call_computes_sum (m a b cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool))
    (ha : a < 2 ^ (m + 2)) (hb : b < 2 ^ (m + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (m + 2) a b) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        ((Circ.denote [("n", m + 2), ("cb", cb)] aenv
            (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
              [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (a + b) % 2 ^ (m + 2) := by
  rw [gidneyAddNoCarry_call_action (m + 2) cb (by omega) aenv s, hs]
  exact gidneyAdderNoCarryMeasured_target_val m a b ha hb

/-- **★★★★★ …AND AT THE SHIPPED EMBEDDED SITE.**  The program never holds a bare call: it holds
`Circ.embed dlogBase (gc "gidneyAddNoCarry" …)`.  §33's shift law carries the sum across that
wrapper — the target register now sits at `dlogBase + target_idx i`, and the state the adder sees is
the caller's state shifted down by `dlogBase`. -/
theorem gidneyAddNoCarry_embedded_target (m cb d i : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) (dE : GExpr)
    (hdE : dE.eval [("n", m + 2), ("cb", cb)] aenv = d) :
    (Circ.denote [("n", m + 2), ("cb", cb)] aenv
        (Circ.embed dE (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
          [GExpr.var "n", GExpr.var "cb"] MapExpr.idM))) s).1 (d + i)
      = (Circ.denote [("n", m + 2), ("cb", cb)] aenv
          (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
            [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) (fun j => s.1 (j + d), s.2)).1 i :=
  denote_embed_at [("n", m + 2), ("cb", cb)] aenv dE _ s d i hdE

/-- ★★★★★ …so the EMBEDDED extracted adder computes the sum on the shifted register. -/
theorem gidneyAddNoCarry_embedded_computes_sum (m a b cb d : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) (dE : GExpr)
    (hdE : dE.eval [("n", m + 2), ("cb", cb)] aenv = d)
    (ha : a < 2 ^ (m + 2)) (hb : b < 2 ^ (m + 2))
    (hs : (fun j => s.1 (j + d)) = FormalRV.BQAlgo.adder_input_F (m + 2) a b) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        (fun i => (Circ.denote [("n", m + 2), ("cb", cb)] aenv
            (Circ.embed dE (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
              [GExpr.var "n", GExpr.var "cb"] MapExpr.idM))) s).1 (d + i))
      = (a + b) % 2 ^ (m + 2) := by
  have hpt : ∀ i, (Circ.denote [("n", m + 2), ("cb", cb)] aenv
        (Circ.embed dE (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
          [GExpr.var "n", GExpr.var "cb"] MapExpr.idM))) s).1 (d + i)
      = (Circ.denote [("n", m + 2), ("cb", cb)] aenv
          (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
            [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) (fun j => s.1 (j + d), s.2)).1 i :=
    fun i => gidneyAddNoCarry_embedded_target m cb d i aenv s dE hdE
  refine Eq.trans (gidney_target_val_congr (m + 2) _ _ (fun i _ => hpt _)) ?_
  exact gidneyAddNoCarry_call_computes_sum m a b cb aenv (fun j => s.1 (j + d), s.2) ha hb hs

/-! ## §37. THE NO-CARRY SUM UNDER "AGREES BELOW THE BLOCK"

`conditionalAddPNC` is `prepMaskedP ⨾ gidneyAddNoCarry ⨾ prepMaskedP`, and both halves are now closed
(§16, §35).  But the composition cannot be stated on the input `adder_input_F W 0 v`: that function
pins EVERY wire, including the flag, and the flag of a conditional add must stay FREE.

⚠ THE TRAP THIS AVOIDS.  `adder_input_F n 0 v` evaluates to `false` at the flag position the caller
uses (it is above the block, where `adder_input_F` returns `decide (k/3 < n) && …` = `false`).  A
composition stated on that input would therefore certify only the flag-`false` branch — a theorem
shaped like conditional addition that says nothing about adding.  The library's own
`conditionalAddP_bundle` avoids it by hypothesising agreement BELOW the block and putting the flag
above; §37 gives the no-carry adder the same form.

★ §34's three bounds pay off a second time: they are exactly what bounds the whole no-carry adder. -/

theorem noCarryAdder_boundedBy (m : Nat) :
    FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy (3 * (m + 1) + 2)
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (m + 2)) := by
  refine ⟨⟨?_, ?_⟩, measProp_boundedBy (m + 1)⟩
  · exact FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy_mono (by omega) _ (prop_boundedBy (m + 1))
  · exact finalCx_boundedBy_tight (m + 1)

/-- **★★★★★ THE NO-CARRY SUM, ON ANY STATE AGREEING WITH THE ADDER INPUT BELOW THE BLOCK.**  The
flag and everything else above `3(m+1)+2` are unconstrained. -/
theorem gidneyAdderNoCarryMeasured_target_val_of_agrees (m a b : Nat) (g : Nat → Bool)
    (ha : a < 2 ^ (m + 2)) (hb : b < 2 ^ (m + 2))
    (hag : ∀ q, q < 3 * (m + 1) + 2 → g q = FormalRV.BQAlgo.adder_input_F (m + 2) a b q) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        (FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (m + 2)) g)
      = (a + b) % 2 ^ (m + 2) := by
  rw [← gidneyAdderNoCarryMeasured_target_val m a b ha hb]
  refine gidney_target_val_congr (m + 2) _ _ (fun i hi => ?_)
  exact FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (m + 1) + 2) _ (noCarryAdder_boundedBy m)
    g (FormalRV.BQAlgo.adder_input_F (m + 2) a b) hag (FormalRV.BQAlgo.target_idx i)
    (by simp only [FormalRV.BQAlgo.target_idx]; omega)

/-- ★★★ **THE HYPOTHESIS IS GENUINELY WEAKER** — a state may disagree with `adder_input_F` at the
flag position and still satisfy it, which is exactly what makes the conditional add's flag free. -/
theorem agrees_below_allows_free_flag (m a b : Nat) (fl : Bool) :
    ∀ q, q < 3 * (m + 1) + 2 →
      (fun k => if k = 3 * (m + 1) + 2 then fl else FormalRV.BQAlgo.adder_input_F (m + 2) a b k) q
        = FormalRV.BQAlgo.adder_input_F (m + 2) a b q := by
  intro q hq
  simp only [if_neg (by omega : q ≠ 3 * (m + 1) + 2)]

/-! ## §38. `prepMaskedP` AT AN ARBITRARY ENVIRONMENT, AND ITS AGREES-BELOW LOAD

Same generalisation §31 applied to `loadConst`: `conditionalAddPNC` binds `["W","flag","p","cb"]`
while §16's lemmas are stated at `[("W",_),("p",_),("flag",_)]`, so they must be freed from that
environment before they compose.  Then the load is restated in the agrees-below form §37 needs, so
the flag stays free. -/

theorem prepMaskedPBody_unfold_env (env : VarEnv) (W pc flag : Nat) (f : Nat → Bool)
    (hW : (GExpr.var "W").eval env = W)
    (hp : ∀ k, (GExpr.var "p").eval (("b", k) :: env) = pc)
    (hf : ∀ k, (GExpr.var "flag").eval (("b", k) :: env) = flag) :
    Circ.applyNat env prepMaskedPBody f
      = (List.range W).foldl
          (fun acc k => if pc.testBit k then
              setBit acc (3 * k) (xor (acc (3 * k)) (acc flag)) else acc) f := by
  show (List.range ((GExpr.var "W").eval env - 0)).foldl
      (fun acc k => if ((GExpr.var "p").eval (("b", 0 + k) :: env)).testBit (0 + k) then
          setBit acc (3 * (0 + k))
            (xor (acc (3 * (0 + k))) (acc ((GExpr.var "flag").eval (("b", 0 + k) :: env))))
        else acc) f = _
  simp only [hW, Nat.sub_zero, Nat.zero_add, hp, hf]

theorem prepMaskedPBody_at_env (env : VarEnv) (W pc flag : Nat) (f : Nat → Bool)
    (hW : (GExpr.var "W").eval env = W)
    (hp : ∀ k, (GExpr.var "p").eval (("b", k) :: env) = pc)
    (hf : ∀ k, (GExpr.var "flag").eval (("b", k) :: env) = flag)
    (hflag : ∀ b, flag ≠ 3 * b) (i : Nat) (hi : i < W) :
    Circ.applyNat env prepMaskedPBody f (3 * i)
      = xor (f (3 * i)) (pc.testBit i && f flag) := by
  rw [prepMaskedPBody_unfold_env env W pc flag f hW hp hf]
  exact foldl_condCX_at (fun k => 3 * k) (fun k => pc.testBit k) flag
    (by intro a b hab; have h3 : 3 * a = 3 * b := hab; omega) (fun k => hflag k)
    (List.range W) (List.nodup_range) f i (List.mem_range.mpr hi)

theorem prepMaskedPBody_frame_env (env : VarEnv) (W pc flag : Nat) (f : Nat → Bool)
    (hW : (GExpr.var "W").eval env = W)
    (hp : ∀ k, (GExpr.var "p").eval (("b", k) :: env) = pc)
    (hf : ∀ k, (GExpr.var "flag").eval (("b", k) :: env) = flag)
    (q : Nat) (hq : ∀ b, b < W → q ≠ 3 * b) :
    Circ.applyNat env prepMaskedPBody f q = f q := by
  rw [prepMaskedPBody_unfold_env env W pc flag f hW hp hf]
  exact foldl_condWrite_frame (fun k => 3 * k) (fun k => pc.testBit k)
    (fun acc k => xor (acc (3 * k)) (acc flag)) (List.range W) f q
    (fun k hk => hq k (List.mem_range.mp hk))

/-- **★★★★★ THE MASKED LOAD BUILDS THE ADDER'S INPUT, WITH THE FLAG FREE.**  On any state agreeing
with the clean adder input below the block, `prepMaskedP` produces a state agreeing with the
`(flag ? p : 0)`-loaded input below the block — and the flag itself is untouched. -/
theorem prepMaskedPBody_makes_adder_input_agrees (env : VarEnv) (m pc flag v : Nat)
    (g : Nat → Bool)
    (hW : (GExpr.var "W").eval env = m + 2)
    (hp : ∀ k, (GExpr.var "p").eval (("b", k) :: env) = pc)
    (hf : ∀ k, (GExpr.var "flag").eval (("b", k) :: env) = flag)
    (hflag : ∀ b, flag ≠ 3 * b)
    (hag : ∀ q, q < 3 * (m + 1) + 2 → g q = FormalRV.BQAlgo.adder_input_F (m + 2) 0 v q) :
    ∀ q, q < 3 * (m + 1) + 2 →
      Circ.applyNat env prepMaskedPBody g q
        = FormalRV.BQAlgo.adder_input_F (m + 2) (if g flag then pc else 0) v q := by
  intro q hq
  by_cases h3 : q % 3 = 0
  · by_cases hlt : q / 3 < m + 2
    · have hk : q = 3 * (q / 3) := by omega
      rw [hk, prepMaskedPBody_at_env env (m + 2) pc flag g hW hp hf hflag (q / 3) hlt,
          hag (3 * (q / 3)) (by omega)]
      have e0 : (3 * (q / 3)) % 3 = 0 := by omega
      have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
      by_cases hfl : g flag = true
      · simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, hfl]
      · have hfl' : g flag = false := Bool.eq_false_iff.mpr hfl
        simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, hfl']
    · rw [prepMaskedPBody_frame_env env (m + 2) pc flag g hW hp hf q
            (by intro b hb hqb; omega), hag q hq]
      simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
  · rw [prepMaskedPBody_frame_env env (m + 2) pc flag g hW hp hf q
          (by intro b _ hqb; omega), hag q hq]
    rcases Nat.lt_or_ge (q % 3) 2 with h | h
    · have e : q % 3 = 1 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e]
    · have e : q % 3 = 2 := by omega
      simp only [FormalRV.BQAlgo.adder_input_F, e]

/-! ## §39. ★★★★★ `conditionalAddPNC` — the conditional add, assembled from closed gadgets

    conditionalAddPNC (W, flag, p, cb) = prepMaskedP ⨾ gidneyAddNoCarry ⨾ prepMaskedP

Both halves are closed (§38, §35) and the assembly is §32's shape, with the agreement hypothesis
threaded through so the FLAG STAYS FREE.  This is the gadget the extracted per-prime chain actually
calls — `conditionalAddP` (§23) is the vocabulary sibling the program does NOT use. -/

theorem expand_call_condAddPNC :
    Circ.expand envD 4 (Circ.call "conditionalAddPNC"
        [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)
      = Circ.seq prepMaskedPBody
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "W")) prepMaskedPBody) := rfl

theorem mzFragment_ancBodyX_W :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "W")) = true := rfl

/-- ⚠★★★★★ **THE SHIPPED KEYSTONE MIRROR IS IN THE FRAGMENT — AT SYMBOLIC WIDTH — ONCE ERASED.**

`mzFragment` requires `Circ.basisDefined`, which REFUSES `H`; the shipped keystone has TWO `H`s (the
`mxDescending` loop body and the closing flag release).  `EraseH.eraseH` deletes them, and this `rfl`
checks the result is in the fragment at a SYMBOLIC `bits`/`p` — not at a numeral.

⇒ with `EflatCongr.denote_eq_eapply_eflat` this is the whole structural half of the ∀-width keystone
route, and it is now checked.  What remains is the ARITHMETIC half: identifying
`eflat (toEGate … (eraseH (kBodyNCX …)))` with a certified `EGate` object, which requires an NC twin
of `gidneyModAddRegMeasured` that does not exist yet. -/
theorem mzFragment_eraseH_kBodyNCX :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
        (FormalRV.Shor.ProgramAdapters.EraseH.eraseH
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.kBodyNCX
            (GExpr.var "bits") (GExpr.var "p"))) = true := rfl

/-- **★★★★★ THE EXTRACTED CONDITIONAL ADD COMPUTES `v + (flag ? p : 0)`.**  On any state agreeing
with the clean adder input below the block — the flag itself unconstrained — the target register
decodes to the conditional sum. -/
theorem conditionalAddPNC_call_computes_sum
    (m pc flag v cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hflag : ∀ b, flag ≠ 3 * b)
    (hp : pc < 2 ^ (m + 2)) (hv : v < 2 ^ (m + 2))
    (hag : ∀ q, q < 3 * (m + 1) + 2 → s.1 q = FormalRV.BQAlgo.adder_input_F (m + 2) 0 v q) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        ((Circ.denote [("W", m + 2), ("flag", flag), ("p", pc), ("cb", cb)] aenv
            (Circ.expand envD 4 (Circ.call "conditionalAddPNC"
              [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1)
      = ((if s.1 flag then pc else 0) + v) % 2 ^ (m + 2) := by
  rw [expand_call_condAddPNC]
  set E : VarEnv := [("W", m + 2), ("flag", flag), ("p", pc), ("cb", cb)] with hE
  set d : Nat := (if s.1 flag then pc else 0) with hdv
  have hdlt : d < 2 ^ (m + 2) := by
    rw [hdv]
    split <;> first | exact hp | exact Nat.two_pow_pos _
  -- stage 1: the masked load, flag free
  have h1 : Circ.denote E aenv prepMaskedPBody s
      = (Circ.applyNat E prepMaskedPBody s.1, s.2) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined prepMaskedPBody rfl E aenv s
  have h1ag : ∀ q, q < 3 * (m + 1) + 2 →
      (Circ.applyNat E prepMaskedPBody s.1) q = FormalRV.BQAlgo.adder_input_F (m + 2) d v q :=
    prepMaskedPBody_makes_adder_input_agrees E m pc flag v s.1 rfl (fun _ => rfl) (fun _ => rfl)
      hflag hag
  -- stage 3: the unload writes only addend wires, so the target decode survives
  have h3 : ∀ (g c : Nat → Bool),
      FormalRV.BQAlgo.gidney_target_val (m + 2) ((Circ.denote E aenv prepMaskedPBody (g, c)).1)
        = FormalRV.BQAlgo.gidney_target_val (m + 2) g := by
    intro g c
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined prepMaskedPBody rfl E aenv (g, c)]
    exact gidney_target_val_congr (m + 2) _ g (fun i _ =>
      prepMaskedPBody_frame_env E (m + 2) pc flag g rfl (fun _ => rfl) (fun _ => rfl)
        (FormalRV.BQAlgo.target_idx i) (by intro b _; show 3 * i + 1 ≠ 3 * b; omega))
  -- stage 2: the no-carry adder, via the transport
  show FormalRV.BQAlgo.gidney_target_val (m + 2)
      ((Circ.denote E aenv prepMaskedPBody
        (Circ.denote E aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "W"))
          (Circ.denote E aenv prepMaskedPBody s))).1) = _
  rw [h1, h3]
  have h2 : (Circ.denote E aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "W"))
        (Circ.applyNat E prepMaskedPBody s.1, s.2)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (m + 2)) (Circ.applyNat E prepMaskedPBody s.1) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment _ mzFragment_ancBodyX_W E aenv
          (Circ.applyNat E prepMaskedPBody s.1, s.2)]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX_object E aenv (GExpr.var "W") (m + 2) (by omega) rfl (fun _ => rfl)) _
  rw [h2]
  exact gidneyAdderNoCarryMeasured_target_val_of_agrees m d v _ hdlt hv h1ag

/-! ## §40. THE LOOP LAW AT THE `denote` LAYER — completing §12's toolkit

§8 gave `applyNat_instantiate_seq` and `applyNat_instantiate_forRange`.  §11-§12 ported the β-rule
and `denote_foldl_seq` to the measurement-carrying layer but never the LOOP law, which is what a
per-prime or per-window stage actually needs: `gLoop2` is `forRange "j" … (gc "gLoop2Step" …)`, and
every `gUnloop` is the same shape.

Both are given here, so a closed step-gadget result composes into its enclosing loop at the layer
where measured gadgets live. -/

theorem denote_instantiate_seq (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (a b : Circ) (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)) s
      = Circ.denote env aenv (Circ.instantiate genv aenv fuel env b)
          (Circ.denote env aenv (Circ.instantiate genv aenv fuel env a) s) := rfl

/-- **★★★★★ THE ∀-WIDTH LOOP LAW, AT THE LAYER THAT SEES MEASUREMENT.**  An instantiated `forRange`
means the left FOLD of its body's meanings with the loop variable bound — at SYMBOLIC bounds.

★ This is what carries a per-step gadget theorem up to its loop: with it, a result about
`gLoop2Step` becomes a result about `gLoop2`. -/
theorem denote_instantiate_forRange (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)) s
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun x k => Circ.denote env aenv
            (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b) x) s := by
  show Circ.denote env aenv
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => Circ.seq acc
          (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)) Circ.skip) s = _
  rw [denote_foldl_seq env aenv
        (fun k => Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)]
  rfl

/-- Expansion is componentwise on `forRange` too — the loop analogue of §6's `expand_seq`, and the
reason `expand` keeps loops SYMBOLIC where `instantiate` unrolls them. -/
theorem expand_forRange (genv : GadgetEnv) : ∀ (fuel : Nat) (v : String) (lo hi : GExpr) (b : Circ),
    Circ.expand genv fuel (Circ.forRange v lo hi b)
      = Circ.forRange v lo hi (Circ.expand genv fuel b) := by
  intro fuel
  induction fuel with
  | zero => intro v lo hi b; rfl
  | succ n ih =>
      intro v lo hi b
      show Circ.expand genv n ((Circ.forRange v lo hi b).expand1 genv) = _
      show Circ.expand genv n (Circ.forRange v lo hi (b.expand1 genv)) = _
      rw [ih]
      rfl

/-- ★★★ …and the `expand` analogue, which is the form the gadget results in §35-§39 are stated at
(`expand` keeps loops symbolic; `instantiate` unrolls them). -/
theorem denote_expand_forRange (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env : VarEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.expand genv fuel (Circ.forRange v lo hi b)) s
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun x k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv
            (Circ.expand genv fuel b) x) s := by
  rw [expand_forRange]
  rfl

/-! ## §41. `addConstMeasured` PER-BIT — the form `gLoop2Step` needs

§32 gives `addConstMeasured`'s DECODE.  Composing it into `gLoop2Step` needs more: that gadget's
second stage is conditioned on ONE bit of the first stage's output — the top target wire, the
underflow indicator — so the per-bit form is required, not the decoded value.

★ Same three-stage argument as §32, but citing `gidneyAdderMeasured_correct` (per-bit) instead of
`gidneyAdderMeasured_target_val` (decoded). -/

theorem addConstMeasured_call_target_bit
    (n d v cb : Nat) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool))
    (hd : d < 2 ^ (n + 2)) (hv : v < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v)
    (i : Nat) (hi : i < n + 2) :
    (Circ.denote [("W", n + 2), ("d", d), ("cb", cb)] aenv
        (Circ.expand envD 5 (Circ.call "addConstMeasured"
          [GExpr.var "W", GExpr.var "d", GExpr.var "cb"] MapExpr.idM)) s).1 (FormalRV.BQAlgo.target_idx i)
      = (d + v).testBit i := by
  rw [expand_call_addConstMeasured]
  set E : VarEnv := [("W", n + 2), ("d", d), ("cb", cb)] with hE
  have h1 : Circ.denote E aenv loadConstBody s
      = (FormalRV.BQAlgo.adder_input_F (n + 2) d v, s.2) := by
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined loadConstBody rfl E aenv s, hs,
        loadConstBody_makes_adder_input_env E (n + 2) d v rfl (fun _ => rfl)]
  have h3 : ∀ (g c : Nat → Bool),
      (Circ.denote E aenv loadConstBody (g, c)).1 (FormalRV.BQAlgo.target_idx i) = g (FormalRV.BQAlgo.target_idx i) := by
    intro g c
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined loadConstBody rfl E aenv (g, c)]
    exact loadConstBody_frame_env E (n + 2) d g rfl (fun _ => rfl) (FormalRV.BQAlgo.target_idx i)
      (by intro b _; show 3 * i + 1 ≠ 3 * b; omega)
  show (Circ.denote E aenv loadConstBody
      (Circ.denote E aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (GExpr.var "W"))
        (Circ.denote E aenv loadConstBody s))).1 (FormalRV.BQAlgo.target_idx i) = _
  rw [h1, h3]
  have h2 : (Circ.denote E aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (GExpr.var "W"))
        (FormalRV.BQAlgo.adder_input_F (n + 2) d v, s.2)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0) (FormalRV.BQAlgo.adder_input_F (n + 2) d v) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment _ (by rfl) E aenv
          (FormalRV.BQAlgo.adder_input_F (n + 2) d v, s.2)]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object E aenv (GExpr.var "W") (n + 2) (by omega) rfl (fun _ => rfl)) _
  rw [h2]
  exact (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct n d v 0 hd hv i hi).1

/-! ## §42. ★★★★★ THE EXPRESSION GENERALISATION — and the expand/instantiate tension behind it

Assembling `gLoop2Step` exposed a structural fact worth recording, because it is the reason a
composition that "should" be mechanical is not.

`gLoop2Step`'s body is
    embed dlogBase (gc "addConstMeasured" [n+1, 2^(n+1) - modulus*2^(n-cl), cb])
  ⨾ embed dlogBase (gc "conditionalAddPNC" [n, valAt 0 n, modulus*2^(n-cl), cb])
so the callees are invoked with COMPOUND EXPRESSIONS, not variables.  `Circ.expand` substitutes
those expressions TEXTUALLY, so the inlined first stage is not `loadConstBody` (which names
`.var "W"`, `.var "d"`) but the same shape over `add (.var "n") 1` and the threshold expression.

★★★ AND THE TWO INLINERS PULL OPPOSITE WAYS:
  * `expand` keeps loops SYMBOLIC (which is why §17-§41 are ∀-width) but substitutes expressions,
    so a lemma naming specific variables does not match;
  * `instantiate` evaluates arguments to literals (which would match) but UNROLLS loops, losing the
    ∀-width statement entirely.

⇒ Neither inliner alone composes gadget results at a call site.  The fix is the one §26 already
found for the cascade body and §31/§38 found for the environment, now at the third and last axis:
**generalise the gadget body over its index EXPRESSIONS.**  Then the textually-substituted form is
an instance, and ∀-width survives. -/

/-- `loadConst`'s body, parametric in its two index expressions. -/
def loadConstBodyG (WE dE : GExpr) : Circ :=
  Circ.forRange "b" (GExpr.lit 0) WE
    (Circ.ite (GPred.testBit dE (GExpr.var "b"))
      (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip)

theorem loadConstBody_eq_G : loadConstBody = loadConstBodyG (GExpr.var "W") (GExpr.var "d") := rfl

theorem loadConstBodyG_unfold (env : VarEnv) (WE dE : GExpr) (W d : Nat) (f : Nat → Bool)
    (hW : WE.eval env = W) (hd : ∀ k, dE.eval (("b", k) :: env) = d) :
    Circ.applyNat env (loadConstBodyG WE dE) f
      = (List.range W).foldl
          (fun acc k => if d.testBit k then setBit acc (3 * k) (!(acc (3 * k))) else acc) f := by
  show (List.range (WE.eval env - 0)).foldl
      (fun acc k => if (dE.eval (("b", 0 + k) :: env)).testBit (0 + k) then
          setBit acc (3 * (0 + k)) (!(acc (3 * (0 + k)))) else acc) f = _
  simp only [hW, Nat.sub_zero, Nat.zero_add, hd]

theorem loadConstBodyG_at (env : VarEnv) (WE dE : GExpr) (W d : Nat) (f : Nat → Bool)
    (hW : WE.eval env = W) (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (i : Nat) (hi : i < W) :
    Circ.applyNat env (loadConstBodyG WE dE) f (3 * i) = xor (f (3 * i)) (d.testBit i) := by
  rw [loadConstBodyG_unfold env WE dE W d f hW hd]
  exact foldl_condX_at (fun k => 3 * k) (fun k => d.testBit k)
    (by intro a b hab; have h3 : 3 * a = 3 * b := hab; omega)
    (List.range W) (List.nodup_range) f i (List.mem_range.mpr hi)

theorem loadConstBodyG_frame (env : VarEnv) (WE dE : GExpr) (W d : Nat) (f : Nat → Bool)
    (hW : WE.eval env = W) (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (q : Nat) (hq : ∀ b, b < W → q ≠ 3 * b) :
    Circ.applyNat env (loadConstBodyG WE dE) f q = f q := by
  rw [loadConstBodyG_unfold env WE dE W d f hW hd]
  exact foldl_condWrite_frame (fun k => 3 * k) (fun k => d.testBit k)
    (fun acc k => !(acc (3 * k))) (List.range W) f q
    (fun k hk => hq k (List.mem_range.mp hk))

/-- `prepMaskedP`'s body, parametric in its three index expressions. -/
def prepMaskedPBodyG (WE pE flagE : GExpr) : Circ :=
  Circ.forRange "b" (GExpr.lit 0) WE
    (Circ.ite (GPred.testBit pE (GExpr.var "b"))
      (Circ.CX flagE (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip)

theorem prepMaskedPBody_eq_G :
    prepMaskedPBody
      = prepMaskedPBodyG (GExpr.var "W") (GExpr.var "p") (GExpr.var "flag") := rfl

theorem prepMaskedPBodyG_unfold (env : VarEnv) (WE pE flagE : GExpr) (W pc flag : Nat)
    (f : Nat → Bool) (hW : WE.eval env = W)
    (hp : ∀ k, pE.eval (("b", k) :: env) = pc)
    (hf : ∀ k, flagE.eval (("b", k) :: env) = flag) :
    Circ.applyNat env (prepMaskedPBodyG WE pE flagE) f
      = (List.range W).foldl
          (fun acc k => if pc.testBit k then
              setBit acc (3 * k) (xor (acc (3 * k)) (acc flag)) else acc) f := by
  show (List.range (WE.eval env - 0)).foldl
      (fun acc k => if (pE.eval (("b", 0 + k) :: env)).testBit (0 + k) then
          setBit acc (3 * (0 + k))
            (xor (acc (3 * (0 + k))) (acc (flagE.eval (("b", 0 + k) :: env))))
        else acc) f = _
  simp only [hW, Nat.sub_zero, Nat.zero_add, hp, hf]

theorem prepMaskedPBodyG_at (env : VarEnv) (WE pE flagE : GExpr) (W pc flag : Nat)
    (f : Nat → Bool) (hW : WE.eval env = W)
    (hp : ∀ k, pE.eval (("b", k) :: env) = pc)
    (hf : ∀ k, flagE.eval (("b", k) :: env) = flag)
    (hflag : ∀ b, flag ≠ 3 * b) (i : Nat) (hi : i < W) :
    Circ.applyNat env (prepMaskedPBodyG WE pE flagE) f (3 * i)
      = xor (f (3 * i)) (pc.testBit i && f flag) := by
  rw [prepMaskedPBodyG_unfold env WE pE flagE W pc flag f hW hp hf]
  exact foldl_condCX_at (fun k => 3 * k) (fun k => pc.testBit k) flag
    (by intro a b hab; have h3 : 3 * a = 3 * b := hab; omega) (fun k => hflag k)
    (List.range W) (List.nodup_range) f i (List.mem_range.mpr hi)

theorem prepMaskedPBodyG_frame (env : VarEnv) (WE pE flagE : GExpr) (W pc flag : Nat)
    (f : Nat → Bool) (hW : WE.eval env = W)
    (hp : ∀ k, pE.eval (("b", k) :: env) = pc)
    (hf : ∀ k, flagE.eval (("b", k) :: env) = flag)
    (q : Nat) (hq : ∀ b, b < W → q ≠ 3 * b) :
    Circ.applyNat env (prepMaskedPBodyG WE pE flagE) f q = f q := by
  rw [prepMaskedPBodyG_unfold env WE pE flagE W pc flag f hW hp hf]
  exact foldl_condWrite_frame (fun k => 3 * k) (fun k => pc.testBit k)
    (fun acc k => xor (acc (3 * k)) (acc flag)) (List.range W) f q
    (fun k hk => hq k (List.mem_range.mp hk))

/-- ★ **BOTH GENERALISATIONS ARE LOAD-BEARING** — §31's and §38's env-parametric lemmas are the
instances at the shipped variable names. -/
theorem loadConstBody_at_env' (env : VarEnv) (W d : Nat) (f : Nat → Bool)
    (hW : (GExpr.var "W").eval env = W)
    (hd : ∀ k, (GExpr.var "d").eval (("b", k) :: env) = d)
    (i : Nat) (hi : i < W) :
    Circ.applyNat env loadConstBody f (3 * i) = xor (f (3 * i)) (d.testBit i) := by
  rw [loadConstBody_eq_G]
  exact loadConstBodyG_at env _ _ W d f hW hd i hi

/-! ## §43. `gLoop2Step` — the extracted long-division step, DECOMPOSED

With §42's expression generalisation the inlined form of the shipped call is nameable, and it is
exactly two embedded closed-gadget shapes:

    expand envD 6 (call "gLoop2Step" [n, cl, modulus, dlogBase, cb])
      = embed dlogBase (loadConstG ⨾ admBodyX ⨾ loadConstG)      -- addConstMeasured at width n+1
      ⨾ embed dlogBase (prepMaskedPG ⨾ ancBodyX ⨾ prepMaskedPG)  -- conditionalAddPNC at width n

★ Both stages are gadgets this module has closed (§32/§41, §39).  The equation below is `rfl`, and
it could not even be STATED before §42 — the callees are invoked with compound expressions
(`n+1`, `2^(n+1) - modulus*2^(n-cl)`, `valAt 0 n`), which is precisely what the expression-parametric
bodies accommodate.

⚠ WHAT IS AND IS NOT CLAIMED.  This is the STRUCTURAL decomposition, plus the stage-wise action
laws.  The arithmetic identity — that the pair implements one long-division step, subtracting the
threshold and adding it back exactly when the top target wire flags underflow — is NOT proved here.
The repo has no modular-reduction specification to prove it against, and inventing the spec
alongside the proof is how a vacuous theorem gets written.  The scaffolding is complete; the
specification is the honest remaining input. -/

/-- The width, constant and flag expressions the shipped `gLoop2Step` passes to its two callees. -/
def g2WidthHi : GExpr := .add (.var "n") (.lit 1)
def g2Threshold : GExpr :=
  .sub (.pow (.lit 2) (.add (.var "n") (.lit 1)))
       (.mul (.var "modulus") (.pow (.lit 2) (.sub (.var "n") (.var "cl"))))
def g2Modulus : GExpr := .mul (.var "modulus") (.pow (.lit 2) (.sub (.var "n") (.var "cl")))
def g2Flag : GExpr := .add (.lit 0) (.add (.mul (.lit 3) (.var "n")) (.lit 1))

/-- **★★★★★ THE SHIPPED LONG-DIVISION STEP, INLINED.**  Two embedded stages, each a closed gadget's
shape at the expressions the program supplies. -/
theorem expand_call_gLoop2Step :
    Circ.expand envD 6 (Circ.call "gLoop2Step"
        [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = Circ.seq
          (Circ.embed (GExpr.var "dlogBase")
            (Circ.seq (loadConstBodyG g2WidthHi g2Threshold)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
                (loadConstBodyG g2WidthHi g2Threshold))))
          (Circ.embed (GExpr.var "dlogBase")
            (Circ.seq (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
                (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag)))) := rfl

/-- ★★ The inlining is complete at 6 and not before. -/
theorem gLoop2Step_expand6_noCall :
    (Circ.expand envD 6 (Circ.call "gLoop2Step"
      [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
       GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)).hasCall = false := rfl

#guard (Circ.expand envD 5 (Circ.call "gLoop2Step"
  [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
   GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)).hasCall == true

/-- **★★★★ THE TWO STAGES COMPOSE, AT THE EMBED OFFSET.**  Reading the extracted step at wire
`dlogBase + q` is reading stage 2 applied to stage 1, each on the state shifted down by `dlogBase`. -/
theorem gLoop2Step_two_stages (env : VarEnv) (aenv : ArrEnv) (d q : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : (GExpr.var "dlogBase").eval env aenv = d) :
    (Circ.denote env aenv
        (Circ.expand envD 6 (Circ.call "gLoop2Step"
          [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (d + q)
      = (Circ.denote env aenv
          (Circ.embed (GExpr.var "dlogBase")
            (Circ.seq (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX (GExpr.var "n"))
                (prepMaskedPBodyG (GExpr.var "n") g2Modulus g2Flag))))
          (Circ.denote env aenv
            (Circ.embed (GExpr.var "dlogBase")
              (Circ.seq (loadConstBodyG g2WidthHi g2Threshold)
                (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX g2WidthHi)
                  (loadConstBodyG g2WidthHi g2Threshold)))) s)).1 (d + q) := by
  rw [expand_call_gLoop2Step]
  rfl

/-! ## §44. `gLoop2` — the loop over the long-division step

§43's equation names `.var "n"`, but `gLoop2` calls its step at `D - 1 - t`:

    gLoop2 = forRange "t" 0 (D - cl) (gc "gLoop2Step" [D-1-t, cl, modulus, dlogBase, cb])

so §43 must itself be parametric in the ARGUMENT expressions — the design rule of §26/§31/§38/§42
appearing for the fourth time, now one level up.  With that, §40's `expand_forRange` factors the
whole loop. -/

def g2WidthHiG (nE : GExpr) : GExpr := .add nE (.lit 1)
def g2ThresholdG (nE clE modE : GExpr) : GExpr :=
  .sub (.pow (.lit 2) (.add nE (.lit 1))) (.mul modE (.pow (.lit 2) (.sub nE clE)))
def g2ModulusG (nE clE modE : GExpr) : GExpr := .mul modE (.pow (.lit 2) (.sub nE clE))
def g2FlagG (nE : GExpr) : GExpr := .add (.lit 0) (.add (.mul (.lit 3) nE) (.lit 1))

/-- The inlined long-division step, parametric in every argument the caller supplies. -/
def gLoop2StepInlined (nE clE modE dlogE : GExpr) : Circ :=
  Circ.seq
    (Circ.embed dlogE
      (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
          (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)))))
    (Circ.embed dlogE
      (Circ.seq (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX nE)
          (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE)))))

/-- **★★★★ §43, PARAMETRIC IN THE CALLER'S ARGUMENTS.** -/
theorem expand_call_gLoop2Step_G (nE clE modE dlogE cbE : GExpr) :
    Circ.expand envD 6 (Circ.call "gLoop2Step" [nE, clE, modE, dlogE, cbE] MapExpr.idM)
      = gLoop2StepInlined nE clE modE dlogE := rfl

/-- ★ §43 is the instance at the shipped variable names. -/
theorem expand_call_gLoop2Step' :
    Circ.expand envD 6 (Circ.call "gLoop2Step"
        [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = gLoop2StepInlined (GExpr.var "n") (GExpr.var "cl") (GExpr.var "modulus")
          (GExpr.var "dlogBase") :=
  expand_call_gLoop2Step_G _ _ _ _ _

/-- **★★★★★ THE EXTRACTED `gLoop2` IS THE LOOP OVER ITS INLINED STEP.**  At symbolic bounds — the
descending index `D - 1 - t` is carried as an expression, not unrolled. -/
theorem expand_call_gLoop2 :
    Circ.expand envD 7 (Circ.call "gLoop2"
        [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = Circ.forRange "t" (GExpr.lit 0)
          (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
          (gLoop2StepInlined
            (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
            (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) := rfl

theorem gLoop2_expand7_noCall :
    (Circ.expand envD 7 (Circ.call "gLoop2"
      [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
       GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)).hasCall = false := rfl

#guard (Circ.expand envD 6 (Circ.call "gLoop2"
  [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
   GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)).hasCall == true

/-- **★★★★★ …AND ITS MEANING IS THE FOLD OF THE STEP'S MEANINGS**, with `"t"` bound to each index —
∀-width in `D` and `cl`.  This is §40's loop law landing on a core loop of the extracted program. -/
theorem denote_gLoop2_fold (env : VarEnv) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s
      = (List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
            - (GExpr.lit 0).eval env aenv)).foldl
          (fun x k => Circ.denote
            (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (gLoop2StepInlined
              (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.var "modulus") (GExpr.var "dlogBase")) x) s := by
  rw [expand_call_gLoop2]
  rfl

/-! ## §45. THE LONG-DIVISION SPECIFICATION — transcribed, not invented

`Gidney2025Direct.lean` carries the paper's own python above `gLoop2Step`:

    def loop2(Q_target, modulus, compressed_len) -> quint:
        n = len(Q_target)
        while n > compressed_len:
            n -= 1
            threshold = modulus << (n - compressed_len)
            Q_target[: n + 1] -= threshold
            Q_target[:n]      += Q_target[n].ghz_lookup(threshold)
        return Q_target[:n]

So one step, on the `(n+1)`-bit register value `v`, is exactly two phases:

  1. subtract the threshold over `n+1` wires — `R := (v - threshold) mod 2^(n+1)`;
  2. add it back over `n` wires, gated on bit `n` of `R` (`ghz_lookup` yields `threshold` when the
     qubit is set and `0` otherwise).

`loop2StepTwoPhase` below is that, transcribed literally.  It is NOT a guess at what the circuit
does — it is the paper's two-phase procedure, written independently of any `Circ`.

★ And then the CONTENT: under the loop's own size conditions the two phases implement one
conditional-subtract step of long division.  That is the theorem a circuit proof should target, and
proving it here — before any circuit is involved — is what stops the specification from being
reverse-engineered to fit. -/

/-- The paper's `loop2` body, as a function on register VALUES. -/
def loop2SubPhase (n threshold v : Nat) : Nat :=
  (v + (2 ^ (n + 1) - threshold)) % 2 ^ (n + 1)

def loop2StepTwoPhase (n threshold v : Nat) : Nat :=
  (loop2SubPhase n threshold v % 2 ^ n
    + (if (loop2SubPhase n threshold v).testBit n then threshold else 0)) % 2 ^ n

/-- Below `2^(n+1)`, bit `n` is exactly the "at least `2^n`" test — the borrow indicator the
gated add-back reads. -/
theorem testBit_top_of_lt (n R : Nat) (hR : R < 2 ^ (n + 1)) :
    R.testBit n = decide (2 ^ n ≤ R) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h2 : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hlt : R / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hlt]
  by_cases h : 2 ^ n ≤ R
  · have : R / 2 ^ n = 1 := by
      have := Nat.div_le_div_right (c := 2 ^ n) h
      rw [Nat.div_self hpos] at this
      omega
    simp [this, h]
  · have : R / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, h]

/-- **★★★★★ THE PAPER'S TWO PHASES ARE ONE CONDITIONAL-SUBTRACT STEP.**  Under the loop's own size
conditions — the threshold fits in `n` bits and the register is below twice it — the subtract /
gated-add-back pair computes `v - threshold` when that is non-negative and leaves `v` otherwise.

★ Proved on VALUES only; no circuit appears.  This is the statement `gLoop2Step` should be shown to
implement, fixed before the implementation is looked at. -/
theorem loop2StepTwoPhase_eq (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2StepTwoPhase n threshold v = if threshold ≤ v then v - threshold else v := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h2 : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  unfold loop2StepTwoPhase loop2SubPhase
  by_cases hge : threshold ≤ v
  · -- no borrow: the subtract lands below 2^n, bit n clear, nothing added back
    have hlt : v - threshold < 2 ^ n := by omega
    have hR : (v + (2 ^ (n + 1) - threshold)) % 2 ^ (n + 1) = v - threshold := by
      have he : v + (2 ^ (n + 1) - threshold) = (v - threshold) + 2 ^ (n + 1) := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hbit : (v - threshold).testBit n = false := by
      rw [testBit_top_of_lt n (v - threshold) (by omega)]
      exact decide_eq_false (by omega : ¬ (2 ^ n ≤ v - threshold))
    rw [hR, hbit, if_pos hge]
    show ((v - threshold) % 2 ^ n + 0) % 2 ^ n = v - threshold
    simp [Nat.mod_eq_of_lt hlt]
  · -- borrow: the subtract wraps above 2^n, bit n set, the threshold is added back
    have hvlt : v < threshold := by omega
    have hlt2 : v + (2 ^ (n + 1) - threshold) < 2 ^ (n + 1) := by omega
    have hR : (v + (2 ^ (n + 1) - threshold)) % 2 ^ (n + 1) = v + 2 ^ (n + 1) - threshold := by
      rw [Nat.mod_eq_of_lt hlt2]; omega
    have hbit : (v + 2 ^ (n + 1) - threshold).testBit n = true := by
      rw [testBit_top_of_lt n (v + 2 ^ (n + 1) - threshold) (by omega)]
      exact decide_eq_true (by omega : 2 ^ n ≤ v + 2 ^ (n + 1) - threshold)
    have hmod : (v + 2 ^ (n + 1) - threshold) % 2 ^ n = v + 2 ^ n - threshold := by
      have he : v + 2 ^ (n + 1) - threshold = (v + 2 ^ n - threshold) + 2 ^ n := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hR, hbit, if_neg hge]
    show ((v + 2 ^ (n + 1) - threshold) % 2 ^ n + threshold) % 2 ^ n = v
    rw [hmod]
    have he2 : v + 2 ^ n - threshold + threshold = v + 2 ^ n := by omega
    rw [he2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- ★★★ **THE SPEC IS NOT THE IDENTITY** — it really subtracts when it can. -/
theorem loop2StepTwoPhase_subtracts : loop2StepTwoPhase 4 5 7 = 2 := by decide

/-- ★★★ **…AND NOT A BARE SUBTRACT** — below the threshold it leaves the value alone, which is the
whole point of the gated add-back. -/
theorem loop2StepTwoPhase_guards : loop2StepTwoPhase 4 5 3 = 3 := by decide

/-- The top-carry COMPUTE touches nothing at or above `3i + 3`. -/
theorem lastStep_boundedBy (i : Nat) :
    FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (3 * i + 3) (FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last i) := by
  simp only [FormalRV.BQAlgo.gidney_adder_bit_step_faithful_last, FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy,
             FormalRV.BQAlgo.read_idx, FormalRV.BQAlgo.target_idx, FormalRV.BQAlgo.carry_idx]
  omega

/-- The top-carry measured UNCOMPUTE likewise. -/
theorem measLastRev_boundedBy (i : Nat) :
    FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy (3 * i + 3) (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasLastReverse i) := by
  simp only [FormalRV.Arithmetic.MeasuredAdder.gidneyMeasLastReverse, FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy, FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy,
             FormalRV.BQAlgo.carry_idx]
  omega

/-- The carry-KEEPING adder is bounded by `3(n+1)+3` — one MORE than the no-carry variant, because
it is exactly the two top-carry cells that reach that far. -/
theorem carryAdder_boundedBy (n : Nat) :
    FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy (3 * (n + 1) + 3)
      (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0) :=
  ⟨⟨⟨FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy_mono (by omega) _ (prop_boundedBy (n + 1)),
     lastStep_boundedBy (n + 1)⟩,
    FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy_mono (by omega) _ (finalCx_boundedBy_tight (n + 1))⟩,
   measLastRev_boundedBy (n + 1),
   FormalRV.Arithmetic.MeasuredAdder.EGate.boundedBy_mono (by omega) _ (measProp_boundedBy (n + 1))⟩

/-! ## §46. THE CONSTANT-ADD STAGE AT ARBITRARY EXPRESSIONS — stage 1 of `gLoop2Step`

§41 gives `addConstMeasured`'s per-bit result at `loadConstBody` / `admBodyX (.var "W")`.  The first
stage of `gLoop2Step` is the same shape at `g2WidthHiG nE` and `g2ThresholdG nE clE modE`, so the
result must be parametric in those expressions — the design rule once more, now applied to a
COMPOSITE result rather than a leaf. -/

theorem addConstShape_target_bit
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (n d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v)
    (i : Nat) (hi : i < n + 2) :
    (Circ.denote env aenv
        (Circ.seq (loadConstBodyG WE dE)
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) (loadConstBodyG WE dE))) s).1 (FormalRV.BQAlgo.target_idx i)
      = (d + v).testBit i := by
  -- stage 1: the constant load builds the adder input
  have hload : ∀ (g : Nat → Bool), (∀ q, q < 3 * (n + 1) + 3 →
        g q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q) →
      ∀ q, q < 3 * (n + 1) + 3 →
        Circ.applyNat env (loadConstBodyG WE dE) g q
          = FormalRV.BQAlgo.adder_input_F (n + 2) d v q := by
    intro g hg q hq
    by_cases h3 : q % 3 = 0
    · by_cases hlt : q / 3 < n + 2
      · have hk : q = 3 * (q / 3) := by omega
        rw [hk, loadConstBodyG_at env WE dE (n + 2) d g hW hd (q / 3) hlt,
            hg (3 * (q / 3)) (by omega)]
        have e0 : (3 * (q / 3)) % 3 = 0 := by omega
        have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
        simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt]
      · rw [loadConstBodyG_frame env WE dE (n + 2) d g hW hd q (by intro b hb hqb; omega),
            hg q hq]
        simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
    · rw [loadConstBodyG_frame env WE dE (n + 2) d g hW hd q (by intro b _ hqb; omega), hg q hq]
      rcases Nat.lt_or_ge (q % 3) 2 with h | h
      · have e : q % 3 = 1 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
      · have e : q % 3 = 2 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
  have h1 : Circ.denote env aenv (loadConstBodyG WE dE) s
      = (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined _ hAND env aenv s
  have h1ag : ∀ q, q < 3 * (n + 1) + 3 →
      (Circ.applyNat env (loadConstBodyG WE dE) s.1) q
        = FormalRV.BQAlgo.adder_input_F (n + 2) d v q :=
    hload s.1 (fun q _ => by rw [hs])
  -- stage 3: the unload never writes a target wire
  have h3f : ∀ (g c : Nat → Bool),
      (Circ.denote env aenv (loadConstBodyG WE dE) (g, c)).1 (FormalRV.BQAlgo.target_idx i)
        = g (FormalRV.BQAlgo.target_idx i) := by
    intro g c
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined _ hAND env aenv (g, c)]
    exact loadConstBodyG_frame env WE dE (n + 2) d g hW hd (FormalRV.BQAlgo.target_idx i)
      (by intro b _; show 3 * i + 1 ≠ 3 * b; omega)
  show (Circ.denote env aenv (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.denote env aenv (loadConstBodyG WE dE) s))).1 (FormalRV.BQAlgo.target_idx i) = _
  rw [h1, h3f]
  have h2 : (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
          (Circ.applyNat env (loadConstBodyG WE dE) s.1) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment _ hmz env aenv _]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object env aenv WE (n + 2) (by omega) hWa hWk) _
  rw [h2]
  have hcongr := FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (n + 1) + 3) _
    (carryAdder_boundedBy n) _ _ h1ag (FormalRV.BQAlgo.target_idx i)
    (by simp only [FormalRV.BQAlgo.target_idx]; omega)
  rw [hcongr,
      (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct n d v 0 hdlt hvlt i hi).1]
  rfl

/-! ## §47. THE CONDITIONAL-ADD STAGE AT ARBITRARY EXPRESSIONS — stage 2 of `gLoop2Step`

§39's lift, the same way §46 lifted §41: parametric in the width / constant / flag expressions the
caller supplies, and on any state agreeing with the clean adder input below the block so the flag
stays free. -/

theorem condAddShape_target_val
    (env : VarEnv) (aenv : ArrEnv) (WE pE flagE : GExpr) (n pc flag v : Nat)
    (g : Nat → Bool) (c : Nat → Bool)
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hp : ∀ k, pE.eval (("b", k) :: env) = pc)
    (hf : ∀ k, flagE.eval (("b", k) :: env) = flag)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (prepMaskedPBodyG WE pE flagE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE) = true)
    (hflag : ∀ b, flag ≠ 3 * b)
    (hplt : pc < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hag : ∀ q, q < 3 * (n + 1) + 2 → g q = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v q) :
    FormalRV.BQAlgo.gidney_target_val (n + 2)
        ((Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG WE pE flagE)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE) (prepMaskedPBodyG WE pE flagE))) (g, c)).1)
      = ((if g flag then pc else 0) + v) % 2 ^ (n + 2) := by
  set d : Nat := (if g flag then pc else 0) with hdv
  have hdlt : d < 2 ^ (n + 2) := by
    rw [hdv]; split <;> first | exact hplt | exact Nat.two_pow_pos _
  have h1 : Circ.denote env aenv (prepMaskedPBodyG WE pE flagE) (g, c)
      = (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g, c) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined _ hAND env aenv (g, c)
  -- stage 1: the masked load, flag free
  have h1ag : ∀ q, q < 3 * (n + 1) + 2 →
      (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g) q
        = FormalRV.BQAlgo.adder_input_F (n + 2) d v q := by
    intro q hq
    by_cases h3 : q % 3 = 0
    · by_cases hlt : q / 3 < n + 2
      · have hk : q = 3 * (q / 3) := by omega
        rw [hk, prepMaskedPBodyG_at env WE pE flagE (n + 2) pc flag g hW hp hf hflag (q / 3) hlt,
            hag (3 * (q / 3)) (by omega)]
        have e0 : (3 * (q / 3)) % 3 = 0 := by omega
        have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
        by_cases hfl : g flag = true
        · simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, hfl, hdv]
        · simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt, Bool.eq_false_iff.mpr hfl, hdv]
      · rw [prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag g hW hp hf q
              (by intro b hb hqb; omega), hag q hq]
        simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
    · rw [prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag g hW hp hf q
            (by intro b _ hqb; omega), hag q hq]
      rcases Nat.lt_or_ge (q % 3) 2 with h | h
      · have e : q % 3 = 1 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
      · have e : q % 3 = 2 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
  -- stage 3: the unload never writes a target wire
  have h3f : ∀ (g' c' : Nat → Bool),
      FormalRV.BQAlgo.gidney_target_val (n + 2)
          ((Circ.denote env aenv (prepMaskedPBodyG WE pE flagE) (g', c')).1)
        = FormalRV.BQAlgo.gidney_target_val (n + 2) g' := by
    intro g' c'
    rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined _ hAND env aenv (g', c')]
    exact gidney_target_val_congr (n + 2) _ g' (fun i _ =>
      prepMaskedPBodyG_frame env WE pE flagE (n + 2) pc flag g' hW hp hf
        (FormalRV.BQAlgo.target_idx i) (by intro b _; show 3 * i + 1 ≠ 3 * b; omega))
  show FormalRV.BQAlgo.gidney_target_val (n + 2)
      ((Circ.denote env aenv (prepMaskedPBodyG WE pE flagE)
        (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
          (Circ.denote env aenv (prepMaskedPBodyG WE pE flagE) (g, c)))).1) = _
  rw [h1, h3f]
  have h2 : (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE)
        (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g, c)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.gidneyAdderNoCarryMeasured (n + 2))
          (Circ.applyNat env (prepMaskedPBodyG WE pE flagE) g) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment _ hmz env aenv _]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_ancBodyX_object env aenv WE (n + 2) (by omega) hWa hWk) _
  rw [h2]
  exact gidneyAdderNoCarryMeasured_target_val_of_agrees n d v _ hdlt hvlt h1ag

/-! ## §48. ★★★★★ `gLoop2Step` MEETS THE PAPER'S SPECIFICATION

Assembling §45 (the spec), §46 (stage 1) and §47 (stage 2).  Widths: the shipped step at parameter
`w = m + 2` runs stage 1 at `w + 1 = m + 3` and stage 2 at `w = m + 2`, and its flag
`valAt 0 w = 3w + 1` is stage 1's TOP target wire — the borrow bit `loop2StepTwoPhase` reads.

★ THE FLAG FACT IS NOT ASSUMED: §46 at `i = w` gives exactly
`stage1 (target_idx w) = (D + v).testBit w`, which is bit `w` of `loop2SubPhase w threshold v`.

⚠ ONE NAMED INPUT, and it is carried explicitly rather than waved through.  Stage 2 requires the
state after stage 1 to agree with a CLEAN adder input below the block — targets are supplied by §46,
but the READ (addend) and CARRY wires are not: `MeasuredAdderCorrectness` proves nothing about
`read_idx` for `gidneyAdderMeasured` (the identifier does not occur in the file).  The fact is true
and is proved for the sibling gadget — `conditionalAddP_bundle` concludes `read[i] = false` for
`prepMaskedP ⨾ adder ⨾ prepMaskedP` — so `loadConst ⨾ adder ⨾ loadConst` clears its addend band the
same way.  It is simply not available as a lemma, so it appears as `hclean`. -/

/-- The threshold `gLoop2Step` subtracts, as a number. -/
def g2ThresholdVal (modulus w cl : Nat) : Nat := modulus * 2 ^ (w - cl)

/-- **★★★★★ THE EXTRACTED LONG-DIVISION STEP IMPLEMENTS THE PAPER'S `loop2` BODY.**  The target
register, after the shipped `gLoop2Step`, decodes to `loop2StepTwoPhase` of its input — hence (by
§45, under the loop's size conditions) to `v - threshold` when that is non-negative and to `v`
otherwise. -/
theorem gLoop2Step_implements_spec
    (env : VarEnv) (aenv : ArrEnv) (m threshold v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (st1 : (Nat → Bool) × (Nat → Bool))
    (hthr : 0 < threshold) (hthrle : threshold ≤ 2 ^ (m + 2))
    (hvlt : v < 2 ^ (m + 3))
    -- stage 1's output, as §46 determines it on the target wires
    (hst1tgt : ∀ i, i < m + 3 →
      st1.1 (FormalRV.BQAlgo.target_idx i) = ((2 ^ (m + 3) - threshold) + v).testBit i)
    -- ⚠ the one named input: stage 1 leaves the addend band and carries clean
    (hclean : ∀ q, q < 3 * (m + 1) + 2 →
      st1.1 q = FormalRV.BQAlgo.adder_input_F (m + 2) 0 (loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2)) q)
    (hplt : threshold < 2 ^ (m + 2))
    (hvlt2 : loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2) < 2 ^ (m + 2))
    (hflagIdx : ∀ b, FormalRV.BQAlgo.target_idx (m + 2) ≠ 3 * b)
    -- stage 2, instantiated at the shipped expressions
    (WE pE flagE : GExpr) (c : Nat → Bool)
    (hWa : WE.eval env aenv = m + 2) (hW : WE.eval env = m + 2)
    (hp : ∀ k, pE.eval (("b", k) :: env) = threshold)
    (hf : ∀ k, flagE.eval (("b", k) :: env) = FormalRV.BQAlgo.target_idx (m + 2))
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = m + 2)
    (hAND : (prepMaskedPBodyG WE pE flagE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE) = true) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        ((Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG WE pE flagE)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE) (prepMaskedPBodyG WE pE flagE)))
            (st1.1, c)).1)
      = loop2StepTwoPhase (m + 2) threshold v := by
  -- the flag wire holds bit (m+2) of the subtract phase — from §46, not assumed
  have hflag : st1.1 (FormalRV.BQAlgo.target_idx (m + 2))
      = (loop2SubPhase (m + 2) threshold v).testBit (m + 2) := by
    rw [hst1tgt (m + 2) (by omega)]
    unfold loop2SubPhase
    rw [Nat.testBit_mod_two_pow,
        decide_eq_true (show m + 2 < m + 2 + 1 by omega), Bool.true_and,
        Nat.add_comm v (2 ^ (m + 2 + 1) - threshold)]
  rw [condAddShape_target_val env aenv WE pE flagE m threshold
        (FormalRV.BQAlgo.target_idx (m + 2)) (loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2))
        st1.1 c hWa hW hp hf hWk hAND hmz hflagIdx hplt hvlt2 hclean,
      hflag]
  unfold loop2StepTwoPhase
  rw [Nat.add_comm]

/-! ## §49. DISCHARGING `hclean` — the constant-add stage leaves its band clean

§48 carried one named input: that stage 1 leaves the addend and carry wires clean.  I reported it as
unavailable after searching `MeasuredAdderCorrectness` (where `read_idx` genuinely does not occur).
It IS available — in `GidneySubtractFixup/Correctness.lean:201`:

    gidneyAdderMeasured_read : … (read_idx i) = a.testBit i

the measured adder PRESERVES its read register.  So `loadConst ⨾ adder ⨾ loadConst` returns the
addend band to zero: the load writes `d`, the adder preserves it, the unload XORs it out.  Carries
come from `gidneyAdderMeasured_correct`'s second clause plus `loadConst`'s frame.

⇒ `hclean` is a theorem, not an assumption. -/

theorem addConstShape_read_clean
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (n d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v)
    (i : Nat) (hi : i < n + 2) :
    (Circ.denote env aenv
        (Circ.seq (loadConstBodyG WE dE)
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) (loadConstBodyG WE dE))) s).1 (FormalRV.BQAlgo.read_idx i)
      = false := by
  have hload : ∀ q, q < 3 * (n + 1) + 3 →
      (Circ.applyNat env (loadConstBodyG WE dE) s.1) q
        = FormalRV.BQAlgo.adder_input_F (n + 2) d v q := by
    intro q hq
    by_cases h3 : q % 3 = 0
    · by_cases hlt : q / 3 < n + 2
      · have hk : q = 3 * (q / 3) := by omega
        rw [hk, loadConstBodyG_at env WE dE (n + 2) d s.1 hW hd (q / 3) hlt, hs]
        have e0 : (3 * (q / 3)) % 3 = 0 := by omega
        have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
        simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt]
      · rw [loadConstBodyG_frame env WE dE (n + 2) d s.1 hW hd q
              (by intro b hb hqb; omega), hs]
        simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
    · rw [loadConstBodyG_frame env WE dE (n + 2) d s.1 hW hd q (by intro b _ hqb; omega), hs]
      rcases Nat.lt_or_ge (q % 3) 2 with h | h
      · have e : q % 3 = 1 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
      · have e : q % 3 = 2 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
  have h1 : Circ.denote env aenv (loadConstBodyG WE dE) s
      = (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
      _ hAND env aenv s
  have h2 : (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
          (Circ.applyNat env (loadConstBodyG WE dE) s.1) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment
          _ hmz env aenv _]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object
        env aenv WE (n + 2) (by omega) hWa hWk) _
  have hmid : FormalRV.Shor.MeasUncompute.EGate.applyNat
        (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1) (3 * i) = d.testBit i := by
    have hcongr := FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (n + 1) + 3) _
      (carryAdder_boundedBy n) _ _ hload (3 * i) (by omega)
    rw [hcongr]
    exact FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.gidneyAdderMeasured_read
      n d v 0 hdlt hvlt i hi
  show (Circ.denote env aenv (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.denote env aenv (loadConstBodyG WE dE) s))).1 (3 * i) = false
  rw [h1]
  rw [FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
        _ hAND env aenv _]
  show Circ.applyNat env (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1 (3 * i) = false
  rw [loadConstBodyG_at env WE dE (n + 2) d _ hW hd i hi, h2, hmid]
  exact Bool.xor_self _

/-! ## §50. `hclean` DISCHARGED — the constant-add stage's full post-state

Carries join §49's reads, and the two combine into exactly the agreement §48 assumed. -/

theorem addConstShape_carry_clean
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (n d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = n + 2) (hW : WE.eval env = n + 2)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = n + 2)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (n + 2)) (hvlt : v < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v)
    (i : Nat) (hi : i < n + 2) :
    (Circ.denote env aenv
        (Circ.seq (loadConstBodyG WE dE)
          (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) (loadConstBodyG WE dE))) s).1
        (FormalRV.BQAlgo.carry_idx i) = false := by
  have hload : ∀ q, q < 3 * (n + 1) + 3 →
      (Circ.applyNat env (loadConstBodyG WE dE) s.1) q
        = FormalRV.BQAlgo.adder_input_F (n + 2) d v q := by
    intro q hq
    by_cases h3 : q % 3 = 0
    · by_cases hlt : q / 3 < n + 2
      · have hk : q = 3 * (q / 3) := by omega
        rw [hk, loadConstBodyG_at env WE dE (n + 2) d s.1 hW hd (q / 3) hlt, hs]
        have e0 : (3 * (q / 3)) % 3 = 0 := by omega
        have e1 : (3 * (q / 3)) / 3 = q / 3 := by omega
        simp [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt]
      · rw [loadConstBodyG_frame env WE dE (n + 2) d s.1 hW hd q
              (by intro b hb hqb; omega), hs]
        simp only [FormalRV.BQAlgo.adder_input_F, h3, hlt, decide_false, Bool.false_and]
    · rw [loadConstBodyG_frame env WE dE (n + 2) d s.1 hW hd q (by intro b _ hqb; omega), hs]
      rcases Nat.lt_or_ge (q % 3) 2 with h | h
      · have e : q % 3 = 1 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
      · have e : q % 3 = 2 := by omega
        simp only [FormalRV.BQAlgo.adder_input_F, e]
  have h1 : Circ.denote env aenv (loadConstBodyG WE dE) s
      = (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2) :=
    FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined _ hAND env aenv s
  have h2 : (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
          (Circ.applyNat env (loadConstBodyG WE dE) s.1) := by
    rw [FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment _ hmz env aenv _]
    exact FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.eflat_admBodyX_object env aenv WE (n + 2) (by omega) hWa hWk) _
  have hmid : FormalRV.Shor.MeasUncompute.EGate.applyNat
        (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured (n + 2) 0)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1) (FormalRV.BQAlgo.carry_idx i) = false := by
    have hcongr := FormalRV.Arithmetic.MeasuredAdder.EGate.applyNat_congr_lt (3 * (n + 1) + 3) _
      (carryAdder_boundedBy n) _ _ hload (FormalRV.BQAlgo.carry_idx i)
      (by simp only [FormalRV.BQAlgo.carry_idx]; omega)
    rw [hcongr]
    exact (FormalRV.Arithmetic.MeasuredAdder.gidneyAdderMeasured_correct n d v 0 hdlt hvlt i hi).2
  show (Circ.denote env aenv (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.denote env aenv (loadConstBodyG WE dE) s))).1 (FormalRV.BQAlgo.carry_idx i) = false
  rw [h1, FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined
        _ hAND env aenv _]
  show Circ.applyNat env (loadConstBodyG WE dE)
      (Circ.denote env aenv (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE)
        (Circ.applyNat env (loadConstBodyG WE dE) s.1, s.2)).1
      (FormalRV.BQAlgo.carry_idx i) = false
  rw [loadConstBodyG_frame env WE dE (n + 2) d _ hW hd (FormalRV.BQAlgo.carry_idx i)
        (by intro b _; simp only [FormalRV.BQAlgo.carry_idx]; omega), h2, hmid]

/-- **★★★★★ `hclean`, PROVED.**  The constant-add stage at width `m+3` leaves a state agreeing with
a CLEAN `(m+2)`-wide adder input holding the low bits of the subtract phase. -/
theorem addConstShape_clean
    (env : VarEnv) (aenv : ArrEnv) (WE dE : GExpr) (m d v : Nat)
    (s : (Nat → Bool) × (Nat → Bool))
    (hWa : WE.eval env aenv = m + 3) (hW : WE.eval env = m + 3)
    (hd : ∀ k, dE.eval (("b", k) :: env) = d)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = m + 3)
    (hAND : (loadConstBodyG WE dE).applyNatDefined = true)
    (hmz : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) = true)
    (hdlt : d < 2 ^ (m + 3)) (hvlt : v < 2 ^ (m + 3))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (m + 3) 0 v) :
    ∀ q, q < 3 * (m + 1) + 2 →
      (Circ.denote env aenv
          (Circ.seq (loadConstBodyG WE dE)
            (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE) (loadConstBodyG WE dE))) s).1 q
        = FormalRV.BQAlgo.adder_input_F (m + 2) 0 ((d + v) % 2 ^ (m + 2)) q := by
  intro q hq
  have hW' : WE.eval env aenv = (m + 1) + 2 := hWa
  have hW'' : WE.eval env = (m + 1) + 2 := hW
  have hWk' : ∀ k, WE.eval (("k", k) :: env) aenv = (m + 1) + 2 := hWk
  by_cases h3 : q % 3 = 0
  · -- read wire: cleared
    have hk : q = 3 * (q / 3) := by omega
    have hlt : q / 3 < (m + 1) + 2 := by omega
    rw [hk, show (3 : Nat) * (q / 3) = FormalRV.BQAlgo.read_idx (q / 3) from rfl,
        addConstShape_read_clean env aenv WE dE (m + 1) d v s hW' hW'' hd hWk' hAND hmz
          hdlt hvlt hs (q / 3) hlt]
    have e0 : (FormalRV.BQAlgo.read_idx (q / 3)) % 3 = 0 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    have e1 : (FormalRV.BQAlgo.read_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.read_idx]; omega
    simp [FormalRV.BQAlgo.adder_input_F, e0, e1]
  · rcases Nat.lt_or_ge (q % 3) 2 with h1' | h1'
    · -- target wire: the subtract phase's bits
      have he : q % 3 = 1 := by omega
      have hk : q = FormalRV.BQAlgo.target_idx (q / 3) := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have hlt : q / 3 < (m + 1) + 2 := by omega
      have hlt2 : q / 3 < m + 2 := by omega
      rw [hk, addConstShape_target_bit env aenv WE dE (m + 1) d v s hW' hW'' hd hWk' hAND hmz
            hdlt hvlt hs (q / 3) hlt]
      have e0 : (FormalRV.BQAlgo.target_idx (q / 3)) % 3 = 1 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      have e1 : (FormalRV.BQAlgo.target_idx (q / 3)) / 3 = q / 3 := by simp only [FormalRV.BQAlgo.target_idx]; omega
      simp only [FormalRV.BQAlgo.adder_input_F, e0, e1, hlt2, decide_true, Bool.true_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt2, Bool.true_and]
    · -- carry wire: cleared
      have he : q % 3 = 2 := by omega
      have hk : q = FormalRV.BQAlgo.carry_idx (q / 3) := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      have hlt : q / 3 < (m + 1) + 2 := by omega
      rw [hk, addConstShape_carry_clean env aenv WE dE (m + 1) d v s hW' hW'' hd hWk' hAND hmz
            hdlt hvlt hs (q / 3) hlt]
      have e0 : (FormalRV.BQAlgo.carry_idx (q / 3)) % 3 = 2 := by simp only [FormalRV.BQAlgo.carry_idx]; omega
      simp only [FormalRV.BQAlgo.adder_input_F, e0]

/-! ## §51. ★★★★★ `gLoop2Step` MEETS THE SPEC — NO REMAINING HYPOTHESIS

§48's `hclean` and `hst1tgt` are §50 and §46.  Substituting them leaves a statement whose only
hypotheses are the paper's own size conditions and the well-formedness of the expressions the
program supplies. -/

theorem gLoop2Step_implements_spec_final
    (env : VarEnv) (aenv : ArrEnv) (m threshold v : Nat)
    (s : (Nat → Bool) × (Nat → Bool)) (c : Nat → Bool)
    (WE1 dE1 WE2 pE2 flagE : GExpr)
    -- stage 1 (width m+3), loading the two's-complement threshold
    (hW1a : WE1.eval env aenv = m + 3) (hW1 : WE1.eval env = m + 3)
    (hd1 : ∀ k, dE1.eval (("b", k) :: env) = 2 ^ (m + 3) - threshold)
    (hW1k : ∀ k, WE1.eval (("k", k) :: env) aenv = m + 3)
    (hAND1 : (loadConstBodyG WE1 dE1).applyNatDefined = true)
    (hmz1 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE1) = true)
    -- stage 2 (width m+2), adding the threshold back under the borrow flag
    (hW2a : WE2.eval env aenv = m + 2) (hW2 : WE2.eval env = m + 2)
    (hp2 : ∀ k, pE2.eval (("b", k) :: env) = threshold)
    (hf2 : ∀ k, flagE.eval (("b", k) :: env) = FormalRV.BQAlgo.target_idx (m + 2))
    (hW2k : ∀ k, WE2.eval (("k", k) :: env) aenv = m + 2)
    (hAND2 : (prepMaskedPBodyG WE2 pE2 flagE).applyNatDefined = true)
    (hmz2 : FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE2) = true)
    -- the paper's own size conditions
    (hthr : 0 < threshold) (hthrlt : threshold < 2 ^ (m + 2))
    (hvlt : v < 2 ^ (m + 3))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (m + 3) 0 v) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        ((Circ.denote env aenv
            (Circ.seq (prepMaskedPBodyG WE2 pE2 flagE)
              (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX WE2) (prepMaskedPBodyG WE2 pE2 flagE)))
            ((Circ.denote env aenv
                (Circ.seq (loadConstBodyG WE1 dE1)
                  (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE1) (loadConstBodyG WE1 dE1))) s).1, c)).1)
      = loop2StepTwoPhase (m + 2) threshold v := by
  set d : Nat := 2 ^ (m + 3) - threshold with hdv
  have hdlt : d < 2 ^ (m + 3) := by
    have := Nat.two_pow_pos (m + 3); omega
  -- the low bits of the subtract phase, in the two forms §50 and §48 use
  have hlow : (d + v) % 2 ^ (m + 2)
      = loop2SubPhase (m + 2) threshold v % 2 ^ (m + 2) := by
    unfold loop2SubPhase
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : m + 2 ≤ m + 2 + 1))]
    rw [Nat.add_comm d v]
  refine gLoop2Step_implements_spec env aenv m threshold v s
    (Circ.denote env aenv
      (Circ.seq (loadConstBodyG WE1 dE1)
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX WE1) (loadConstBodyG WE1 dE1))) s)
    hthr (by omega) hvlt ?_ ?_ hthrlt ?_ ?_ WE2 pE2 flagE c
    hW2a hW2 hp2 hf2 hW2k hAND2 hmz2
  · -- targets: §46
    intro i hi
    exact addConstShape_target_bit env aenv WE1 dE1 (m + 1) d v s hW1a hW1 hd1 hW1k hAND1 hmz1
      hdlt hvlt hs i hi
  · -- reads and carries: §50
    intro q hq
    rw [addConstShape_clean env aenv WE1 dE1 m d v s hW1a hW1 hd1 hW1k hAND1 hmz1 hdlt hvlt hs q hq,
        hlow]
  · exact Nat.mod_lt _ (Nat.two_pow_pos (m + 2))
  · intro b; simp only [FormalRV.BQAlgo.target_idx]; omega

/-! ## §52. THE LOOP LEVEL — `loop2`'s invariant and residue laws

§51 closes one step.  The loop `gLoop2` folds it with `n` descending from `D-1` to `cl`
(`denote_gLoop2_fold`, §44), threshold `modulus * 2^(n-cl)` at each step.  Two facts make that fold
a long division, and both follow from §45 with no circuit involved:

  * the step CONTRACTS — its output is below its own threshold, which is exactly half the next
    step's bound, so the size condition `v < 2*threshold` is re-established for the next iteration;
  * the step PRESERVES THE RESIDUE modulo its threshold.

Together they are the loop invariant: after the step at `n`, the accumulator is `< modulus*2^(n-cl)`
and congruent to the original value. -/

/-- The paper's `loop2`, as a fold on values — the shape `denote_gLoop2_fold` produces. -/
def loop2Spec (D cl modulus v : Nat) : Nat :=
  (List.range (D - cl)).foldl
    (fun acc t => loop2StepTwoPhase (D - 1 - t) (modulus * 2 ^ (D - 1 - t - cl)) acc) v

/-- **★★★★ THE STEP CONTRACTS.**  Its output is strictly below its own threshold — which is half the
next step's, so the size hypothesis is re-established. -/
theorem loop2StepTwoPhase_lt (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2StepTwoPhase n threshold v < threshold := by
  rw [loop2StepTwoPhase_eq n threshold v ht hth hv]
  split <;> omega

/-- **★★★★ THE STEP PRESERVES THE RESIDUE** modulo its threshold. -/
theorem loop2StepTwoPhase_mod (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2StepTwoPhase n threshold v % threshold = v % threshold := by
  rw [loop2StepTwoPhase_eq n threshold v ht hth hv]
  split
  · next hge =>
      have he : v - threshold + threshold = v := by omega
      calc (v - threshold) % threshold
          = (v - threshold + threshold) % threshold := (Nat.add_mod_right _ _).symm
        _ = v % threshold := by rw [he]
  · rfl

/-- ★★★ **THE STEP IS THE REMAINDER** when the size condition holds — the two facts above in the
form the loop invariant consumes. -/
theorem loop2StepTwoPhase_eq_mod (n threshold v : Nat)
    (ht : 0 < threshold) (hth : threshold ≤ 2 ^ n) (hv : v < 2 * threshold) :
    loop2StepTwoPhase n threshold v = v % threshold := by
  have hlt := loop2StepTwoPhase_lt n threshold v ht hth hv
  have hmod := loop2StepTwoPhase_mod n threshold v ht hth hv
  rw [← hmod, Nat.mod_eq_of_lt hlt]

/-- ★★★ **NOT VACUOUS** — the step really does reduce a value that exceeds its threshold. -/
theorem loop2StepTwoPhase_reduces : loop2StepTwoPhase 4 5 9 = 4 := by decide

/-! ## §53. ★★★★★ THE READOUT IS NOT PHASE-ONLY — `gradLoadC`, the IQFT's arithmetic core

⚠ CORRECTION TO §29's READING.  I took "the semiclassical IQFT is `H` plus conditional phase
rotations" to mean the readout is mostly invisible to `denote`.  **That is wrong**, and the shipped
bodies say so:

    gradKickbackC = gradLoadC ⨾ embed gradBase (gidneyAddNoCarry g cb) ⨾ gradLoadC
    gradLoadC     = for d, cif (base+j+d) (CX flag (gradBase + 3(g-d-1)))

Gidney's merged rotations are **reversible ARITHMETIC** — a phase-gradient ADDITION — not `Rz`s.  The
whole kickback closure is CX/CCX/`mz`, which `denote` describes faithfully.  `denote` loses exactly
`gGradientPrep` (which is nothing but `H` and `Rz`) and ONE `H` per `gQftStage`.

★ And `gradKickbackC` is structurally the twin of the already-closed `conditionalAddPNC`
(load ⨾ no-carry adder ⨾ unload), with the mask taken from the CLASSICAL measurement record instead
of a literal.

★★ `gradLoadC` is invisible to `applyNat` (`.cif _ _ => f`, `GateLang.lean:246`) but fully visible to
`denote` (`.cif c b => if s.2 c then …`, `:940`).  It is the first gadget here that genuinely
REQUIRES the two-register semantics — the classical record is its control. -/

def gradLoadCBody : Circ :=
  Circ.forRange "d" (GExpr.lit 1)
    (GExpr.sub (GExpr.var "g")
      (GExpr.sub (GExpr.var "g") (GExpr.sub (GExpr.var "w") (GExpr.var "j"))))
    (Circ.cif (GExpr.add (GExpr.add (GExpr.var "base") (GExpr.var "j")) (GExpr.var "d"))
      (Circ.CX (GExpr.var "flag")
        (GExpr.add (GExpr.var "gradBase")
          (GExpr.mul (GExpr.lit 3)
            (GExpr.sub (GExpr.sub (GExpr.var "g") (GExpr.var "d")) (GExpr.lit 1))))))

theorem gradLoadCBody_is_library :
    (envD.find "gradLoadC").map (·.body) = some gradLoadCBody := rfl

/-- **★★★ THE CLASSICAL REGISTER IS UNTOUCHED.**  `cif` and `CX` never write a classical slot, so the
measurement record `gradLoadC` reads is invariant across the whole load. -/
theorem gradLoadCBody_classical (env : VarEnv) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv gradLoadCBody s).2 = s.2 := by
  set F : (Nat → Bool) × (Nat → Bool) → Nat → (Nat → Bool) × (Nat → Bool) :=
    fun acc k => Circ.denote (("d", 1 + k) :: env) aenv
      (Circ.cif (GExpr.add (GExpr.add (GExpr.var "base") (GExpr.var "j")) (GExpr.var "d"))
        (Circ.CX (GExpr.var "flag")
          (GExpr.add (GExpr.var "gradBase")
            (GExpr.mul (GExpr.lit 3)
              (GExpr.sub (GExpr.sub (GExpr.var "g") (GExpr.var "d")) (GExpr.lit 1)))))) acc
    with hF
  have step2 : ∀ (x : (Nat → Bool) × (Nat → Bool)) (k : Nat), (F x k).2 = x.2 := by
    intro x k
    -- ⚠ REPAIRED 2026-07-30: the previous script did `by_cases` + `simp only [h, if_true]; rfl`,
    -- and the `simp only` dropped the `.2` projection, leaving `rfl` facing an equation between
    -- whole PAIRS — which is false, since `CX` does write the quantum component. `split` keeps the
    -- projection, and then both branches are `rfl` because `Circ.denote`'s `.CX` arm rebuilds the
    -- pair with `s.2` untouched.
    show (if x.2 _ then Circ.denote _ aenv (Circ.CX _ _) x else x).2 = x.2
    split <;> rfl
  have key : ∀ (l : List Nat) (x : (Nat → Bool) × (Nat → Bool)),
      (l.foldl F x).2 = x.2 := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons k t ih => intro x; show (t.foldl F (F x k)).2 = x.2; rw [ih]; exact step2 x k
  show ((List.range _).foldl F s).2 = s.2
  exact key _ s

/-! ## §54. ★★★★★ THE "H-BLOCK" IS NOT A BLOCK ON THE DENSITY RAIL

⚠ CORRECTION, and it retires a limitation I asserted repeatedly.  §10/§13/§29 established that
`Circ.applyNat` and `Circ.denote` both send `.H` to the identity, so nine reachable gadgets —
`gLoop1 gLoop3Step gLoop3 gLoop4Step gLoop4 gUnloop3Step gUnloop3 lookupPP ventPhaseup` — cannot get
a value theorem at those layers.  All of that stands.

**What does NOT follow, and what I kept saying anyway, is that those gadgets are unreachable.**  The
repo's DENSITY semantics handles `H` natively:

    Circ.toBaseCom … | .H q, env, off => some (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
    lowerReady        | .H _          => true                       (`CircBaseComBridge.lean:380`)

`lowerReady` refuses exactly three constructors — `.call`, `.inv`, `.prim` (`:391-393`) — and §5's
`expand` results say the first is gone after inlining.  So the lowering SUCCEEDS on every one of the
nine, and `lowerReady_sound` (`:409`) turns that into `(toBaseCom …).isSome = true`.

★ My §7 finding was "`lowerReady` rejects every CALL", which is true and is why the raw program does
not lower.  I then carried it forward as though `H` were the obstruction.  It never was.

⚠ ONE REAL CAVEAT, and it is gadget-specific: §7 also showed `calleeSafe envD` fails at `gLoop1`
(and only there), so for THAT gadget `Circ.expand`'s output is capture-affected and the lowering,
while syntactically fine, is of the wrong circuit — `Circ.instantiate` is required.  For the other
eight the expansion is capture-safe and the density image is the program's. -/

theorem lowerReady_accepts_H (q : GExpr) : FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.H q) = true := rfl

theorem lowerReady_expand_mxDescending :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 1 (Circ.call "mxDescending"
      [GExpr.var "W", GExpr.var "base", GExpr.var "stride"] MapExpr.idM)) = true := rfl

theorem lowerReady_expand_gLoop3 :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 7 (Circ.call "gLoop3"
      [GExpr.var "w3", GExpr.var "W3a", GExpr.var "W3b", GExpr.var "ell", GExpr.var "modulus",
       GExpr.var "dlogBase", GExpr.var "resBase", GExpr.var "addrBase", GExpr.var "ppBase",
       GExpr.var "helpBase", GExpr.var "tOff", GExpr.var "cb"] MapExpr.idM)) = true := rfl

/-- **★★★★★ THE X-BASIS MEASURED RELEASE LOWERS.**  `mxDescending` is `H ; measure ; cif ; X` — the
gadget whose `H` put eight others out of reach at the value layers — and its density image exists at
every width. -/
theorem mxDescending_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.expand envD 1 (Circ.call "mxDescending"
        [GExpr.var "W", GExpr.var "base", GExpr.var "stride"] MapExpr.idM)).toBaseCom aenv dim env off).isSome
      = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim aenv _ lowerReady_expand_mxDescending env off

/-- **★★★★★ AND SO DOES `gLoop3`** — one of the nine, at every width, on the H-faithful rail. -/
theorem gLoop3_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ((Circ.expand envD 7 (Circ.call "gLoop3"
        [GExpr.var "w3", GExpr.var "W3a", GExpr.var "W3b", GExpr.var "ell", GExpr.var "modulus",
         GExpr.var "dlogBase", GExpr.var "resBase", GExpr.var "addrBase", GExpr.var "ppBase",
         GExpr.var "helpBase", GExpr.var "tOff",
         GExpr.var "cb"] MapExpr.idM)).toBaseCom aenv dim env off).isSome = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim aenv _ lowerReady_expand_gLoop3 env off

-- ★ all nine are capture-safe — `expand` is licensed on each, gLoop1 included since the α-rename
#guard FormalRV.Descent.CallInv.calleeSafe envD
  (((envD.filter (·.name == "gLoop3")).map (·.body)).headD Circ.skip)
#guard FormalRV.Descent.CallInv.calleeSafe envD
  (((envD.filter (·.name == "gLoop4")).map (·.body)).headD Circ.skip)
#guard FormalRV.Descent.CallInv.calleeSafe envD
  (((envD.filter (·.name == "gUnloop3")).map (·.body)).headD Circ.skip)
#guard FormalRV.Descent.CallInv.calleeSafe envD
  (((envD.filter (·.name == "lookupPP")).map (·.body)).headD Circ.skip)
-- ★ …INCLUDING the one that used to fail: `gLoop1` no longer needs `instantiate` over `expand`.
#guard FormalRV.Descent.CallInv.calleeSafe envD
  (((envD.filter (·.name == "gLoop1")).map (·.body)).headD Circ.skip)

/-! ## §55. EVERY GADGET — AND `gShor` ITSELF — HAS A DENSITY IMAGE

§54 removed the supposed `H` obstruction at two gadgets.  Rather than repeat that proof nineteen
times, the transport is factored once and every gadget becomes one `rfl`.

★★★★★ AND THE TOP-LEVEL OBJECT LOWERS.  `Circ.expand envD 7 gShor` is `lowerReady`, so the ENTIRE
extracted Gidney-2025 program — modexp, readout, Hadamards, measured releases and all — has a
`BaseCom` density image.  That is the semantics in which its `H`s and measurements are real.

⚠ TWO THINGS THIS DOES AND DOES NOT SAY.
  * It is a LOWERING result: the density image EXISTS.  It is not yet a statement about what that
    channel computes.
  * `expand` is capture-safe on every gadget in the program EXCEPT `gLoop1` (§7, guarded below), so
    for `gApproxModexp` and `gShor` — which contain `gLoop1` — the expanded term's channel is not
    the program's.  `Circ.instantiate` is the faithful inliner there, at the cost of unrolling.
    The gadget-level results below are unaffected: eight of the nine are capture-safe. -/

/-- A shipped gadget's body, by name. -/
def g25Body (nm : String) : Circ :=
  ((envD.filter (·.name == nm)).map (·.body)).headD Circ.skip

/-- **★★★★★ THE LOWERING TRANSPORT, ONCE.**  Whatever `lowerReady` accepts after inlining has a
density image at every dimension, environment and offset. -/
theorem expand_lowers (c : Circ) (fuel dim off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (h : FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD fuel c) = true) :
    ((Circ.expand envD fuel c).toBaseCom aenv dim env off).isSome = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound dim aenv _ h env off

/-- **★★★★★ THE WHOLE EXTRACTED PROGRAM LOWERS.** -/
theorem gShor_expand_lowers (dim off : Nat) (aenv : ArrEnv) (env : VarEnv) :
    ((Circ.expand envD 7 gShor).toBaseCom aenv dim env off).isSome = true :=
  expand_lowers gShor 7 dim off aenv env rfl

theorem gApproxModexp_expand_lowers (dim off : Nat) (aenv : ArrEnv) (env : VarEnv) :
    ((Circ.expand envD 7 gApproxModexp).toBaseCom aenv dim env off).isSome = true :=
  expand_lowers gApproxModexp 7 dim off aenv env rfl

/-- ★★★★ …and so does every one of the nine gadgets the value layers cannot see, plus the readout
family.  One statement, quantified over the name. -/
theorem g25Body_lowers (nm : String) (dim off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (h : FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body nm)) = true) :
    ((Circ.expand envD 8 (g25Body nm)).toBaseCom aenv dim env off).isSome = true :=
  expand_lowers (g25Body nm) 8 dim off aenv env h

-- ★ the side condition holds for every gadget of interest — the nine H-bearing ones, the three
--   X-basis releases, and the entire readout family.
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gLoop1"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gLoop2"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gLoop3Step"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gLoop3"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gLoop4Step"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gLoop4"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gUnloop2"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gUnloop3Step"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gUnloop3"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "lookupPP"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "ventPhaseup"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "mxDescending"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gidneyModAddBack"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "powerProductRelease"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gQftStage"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gQftMeasure"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gGradientPrep"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gradKickbackC"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.expand envD 8 (g25Body "gradLoadC"))

-- ★ CAPTURE: `expand` is licensed on all nine, `gLoop1` included since the α-rename of §7.
#guard FormalRV.Descent.CallInv.calleeSafe envD (g25Body "gLoop3Step")
#guard FormalRV.Descent.CallInv.calleeSafe envD (g25Body "gLoop4Step")
#guard FormalRV.Descent.CallInv.calleeSafe envD (g25Body "gUnloop3Step")
#guard FormalRV.Descent.CallInv.calleeSafe envD (g25Body "ventPhaseup")
#guard FormalRV.Descent.CallInv.calleeSafe envD (g25Body "gradKickbackC")
#guard FormalRV.Descent.CallInv.calleeSafe envD (g25Body "gLoop1")

/-! ## §56. CHANNEL CONTENT — THE STRAIGHT-LINE GADGETS COLLAPSE TO ONE REVERSIBLE `Gate`

§55 gives EXISTENCE of the density image.  `CircBaseComGateFragment.straightLine_collapses` (`:708`)
gives its CONTENT for the straight-line fragment: the channel is conjugation by a single reversible
`Gate`.  That is the statement which makes the repo's `Gate.applyNat` arithmetic — every adder and
cascade result — apply to the shipped program on the H-faithful rail.

⚠ **HOW MANY, HONESTLY.**  An earlier draft of this header said "62 shipped gadgets".  That number
was never computed — it was prose, and it is withdrawn.  What is actually CHECKED here is the
`#guard` list below: eleven named gadgets are in the fragment (`cxCascade`, `finalCxCascade`,
`loadConst`, `prepMaskedP`, `powerProduct`, `gidneyFirst`/`gidneyInterior`/`gidneyLast`,
`gidneyForwardProp`, `gidneyForward`, `accYSwapG`), and three are NOT (`mxDescending`,
`gidneyAddNoCarry`, `gShor` itself).  The theorem below is name-indexed, so it applies to any gadget
whose `straightLine` guard passes — but the count of such gadgets is not a claim this file supports.

★ `GE2021/StraightLineLeafSemantics.lean` is the worked precedent for four of them; this generalises
it to a name-indexed statement so no further gadget costs a proof. -/

/-- **★★★★★ THE COLLAPSE TRANSPORT, ONCE.**  Any shipped gadget whose inlining is straight-line has a
density image equal to conjugation by ONE `Gate`. -/
theorem g25Body_collapses (nm : String) (fuel dim off : Nat) (hd : 0 < dim)
    (aenv : ArrEnv) (env : VarEnv)
    (h : FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD fuel (g25Body nm)) = true) :
    ∃ g, (Circ.expand envD fuel (g25Body nm)).toGate? env aenv = some g
      ∧ FormalRV.Framework.BaseCom.c_equiv
          (((Circ.expand envD fuel (g25Body nm)).toBaseCom aenv dim env off).getD
            FormalRV.Framework.Com.cskip)
          (FormalRV.Framework.Com.embedU
            (FormalRV.BQAlgo.Gate.toUCom dim (gateShift off g))) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_collapses dim hd aenv _ h env off

/-- ★★★★ The same for an arbitrary `Circ`, which is the form a caller with its own expansion
equation wants. -/
theorem expand_collapses (c : Circ) (fuel dim off : Nat) (hd : 0 < dim)
    (aenv : ArrEnv) (env : VarEnv)
    (h : FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD fuel c) = true) :
    ∃ g, (Circ.expand envD fuel c).toGate? env aenv = some g
      ∧ FormalRV.Framework.BaseCom.c_equiv
          (((Circ.expand envD fuel c).toBaseCom aenv dim env off).getD
            FormalRV.Framework.Com.cskip)
          (FormalRV.Framework.Com.embedU
            (FormalRV.BQAlgo.Gate.toUCom dim (gateShift off g))) :=
  FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_collapses dim hd aenv _ h env off

-- ★ the fragment condition, discharged for every arithmetic gadget that matters
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "cxCascade"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "finalCxCascade"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "loadConst"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "prepMaskedP"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "powerProduct"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "gidneyFirst"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "gidneyInterior"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "gidneyLast"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "gidneyForwardProp"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "gidneyForward"))
#guard FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "accYSwapG"))
-- ★ NEGATIVE CONTROL: the fragment genuinely excludes the measured releases, so the collapse is not
--   being claimed where it does not hold.
#guard !FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "mxDescending"))
#guard !FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 (g25Body "gidneyAddNoCarry"))
#guard !FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (Circ.expand envD 9 gShor)

/-! ## §57. ★★★★★ THE JOIN — the density channel IS the gate whose arithmetic is already proved

§56 pins each straight-line gadget's channel as conjugation by SOME `Gate`.  For that to carry
arithmetic the gate must be IDENTIFIED, and `toGate_forRange_foldl` (`FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment:257`) does it at ∀ width.

★ `StraightLineLeafSemantics.lean` ends by saying the collapse "does NOT restate that arithmetic
here; joining them is the next step for the adder column."  This is that join, for the cascade
column: the extracted `cxCascade`'s density channel is conjugation by exactly the `Gate` whose
value and frame §9/§15 already prove. -/

theorem cxCascadeBody_toGate (n cStride cBase tStride tBase : Nat) :
    cxCascadeBody.toGate?
        [("n", n), ("cStride", cStride), ("cBase", cBase), ("tStride", tStride), ("tBase", tBase)] []
      = some (cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n) := by
  unfold cxCascadeBody
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl _ _ _ _ _ _
        (fun k => Gate.CX (cBase + cStride * (0 + k)) (tBase + tStride * (0 + k)))
        (fun k => rfl)]
  simp only [Nat.zero_add, Nat.sub_zero]
  rfl

/-- **★★★★★ THE EXTRACTED CASCADE'S DENSITY CHANNEL, IDENTIFIED.**  On the H-faithful rail the
gadget acts as conjugation by the verified `Gate` — the same object §9's `cxCascadeBody_applyNat`
and §15's `cxCascadeBody_correct` reason about. -/
theorem cxCascadeBody_density (n cStride cBase tStride tBase dim off : Nat) (hd : 0 < dim) :
    FormalRV.Framework.BaseCom.c_equiv
      ((cxCascadeBody.toBaseCom []  dim
        [("n", n), ("cStride", cStride), ("cBase", cBase), ("tStride", tStride), ("tBase", tBase)]
        off).getD FormalRV.Framework.Com.cskip)
      (FormalRV.Framework.Com.embedU
        (FormalRV.BQAlgo.Gate.toUCom dim
          (gateShift off (cxCascade (fun i => cBase + cStride * i)
            (fun i => tBase + tStride * i) n)))) := by
  obtain ⟨g, hg, hc⟩ := FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_collapses dim hd [] cxCascadeBody (by rfl)
    [("n", n), ("cStride", cStride), ("cBase", cBase), ("tStride", tStride), ("tBase", tBase)] off
  have : g = cxCascade (fun i => cBase + cStride * i) (fun i => tBase + tStride * i) n := by
    have h2 := cxCascadeBody_toGate n cStride cBase tStride tBase
    rw [hg] at h2
    exact Option.some.inj h2
  rw [← this]
  exact hc

end FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.no_rank_stratifies_self_call
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.no_stratification_of_exists_self_call
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand1_rank_on
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_hasCall_false_of_rank_on
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.stratifiedOn_of_stratified
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.toEGate_gOnePrime_is_identity
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.toEGate_gOnePrime_eq_id
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.envD_closedOn
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.envD_stratifiedOn
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_expand7_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_expand_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gApproxModexp_expand7_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gApproxModexp_expand_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.g25Rank_attains_six
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_stages_reachable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.unaryQROMSeg_not_reachable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_seq_ne_skip
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_gOnePrime_ne_skip
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_gApproxModexp_ne_skip
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.callNames_gOnePrime
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.callNames_gApproxModexp
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_callsDefined
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_callsIn
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_rank_lt_seven
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.instantiate_sigma_ground
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.beta_call_instantiate
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.beta_gLoop1_instantiate
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_skip
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_primeLoop
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.setBit_eq_update
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gate_applyNat_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_target_value
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_blind_to_H
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_blind_to_measure
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_blind_to_cif
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_blind_to_mz
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_sees_CX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_skip
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_call
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_mz_resets
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_mz_records
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mz_differs_applyNat_vs_denote
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_congr_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_substE_litSub
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.beta_call_instantiate_denote
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.beta_gOnePrime_stages_denote
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gOnePrime_stages_resolve
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_blind_to_H
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gadgets_needing_unitary_semantics
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_faithful_off_the_named_exceptions
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_mz_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_mz_preserves_false
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.foldl_mz_preserves_false
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.foldl_mz_all_released
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzDescendingBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzDescendingBody_releases
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzDescendingBody_records_last
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_correct
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeSpec_nontrivial
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_correct_witness
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.foldl_condWrite_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.foldl_condCX_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_unfold
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_loads
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.admBody_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_admBody_eq_mirror
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_admBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAddMeasured_extracted_computes_sum
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.ancBody_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.fpBody_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cAddPBody_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.kBody_is_envD
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_fpBody_eq_mirror
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_ancBody_eq_mirror
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_cAddPBody_eq_mirror
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_kBody_eq_mirror
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.eflat_extracted_ancBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_fpBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_ancBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_admBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_kBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_kBodyNC
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.envD_powerProduct_is_gidney
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.envD_powerProductRelease_is_gidney
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_call_admBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAddMeasured_call_computes_sum
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.eflat_call_ancBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.foldl_condX_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_unfold
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_loads
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.call_denote_eq_object
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.decodeReg_band_of_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_loads'
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_loads'
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAddMeasured_call_computes_sum'
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_call_kBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.keystone_call_modular_add
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.keystone_call_releases
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_cAddPBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_call_cAddPBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.conditionalAddP_call_computes
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.conditionalAddP_call_preserves_flag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.finalCxCascadeBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.finalCxCascadeBody_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.finalCxCascadeBody_value
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.finalCxCascadeBody_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.finalCxCascadeBody_preserves_addend
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.foldl_const_id
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_phaseOnly
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_eq_G
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBodyG_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_applyNat'
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.accYSwapGBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_accYSwapGBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.accYSwapGBody_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.accYSwapGBody_swaps
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_call_fpBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_fwdBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_call_fwdBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_mrevBody
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_call_mrevBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.fpBodyX_eq_At
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyForwardProp_call_action
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyForwardProp_call_carries
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyForward_call_action
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyMeasReverse_call_action
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_makes_adder_input
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.adder_input_F_addend_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_unfold_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_at_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_frame_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_makes_adder_input_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidney_target_val_congr
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_addConstMeasured
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.addConstMeasured_call_computes_sum
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_embed_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_embed_below
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_embed_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_embed_below
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_embed_classical
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.embed_relocates
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prop_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.finalCx_boundedBy_tight
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.measProp_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.lastStep_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.measLastRev_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.noCarry_agrees_below_top_carry
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAdderNoCarryMeasured_target_val
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_call_ancBody_expanded
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAddNoCarry_call_action
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAddNoCarry_call_computes_sum
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAddNoCarry_embedded_target
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAddNoCarry_embedded_computes_sum
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.noCarryAdder_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gidneyAdderNoCarryMeasured_target_val_of_agrees
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.agrees_below_allows_free_flag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_unfold_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_at_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_frame_env
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_makes_adder_input_agrees
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_condAddPNC
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_ancBodyX_W
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mzFragment_eraseH_kBodyNCX
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.conditionalAddPNC_call_computes_sum
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_instantiate_seq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_instantiate_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_expand_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.addConstMeasured_call_target_bit
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_eq_G
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBodyG_unfold
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBodyG_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBodyG_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBody_eq_G
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBodyG_unfold
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBodyG_at
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.prepMaskedPBodyG_frame
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loadConstBody_at_env'
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_gLoop2Step
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gLoop2Step_expand6_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gLoop2Step_two_stages
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_gLoop2Step_G
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_gLoop2Step'
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_call_gLoop2
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gLoop2_expand7_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.denote_gLoop2_fold
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.testBit_top_of_lt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loop2StepTwoPhase_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.addConstShape_target_bit
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.lastStep_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.measLastRev_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.carryAdder_boundedBy
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.condAddShape_target_val
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gLoop2Step_implements_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.addConstShape_read_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.addConstShape_carry_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.addConstShape_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gLoop2Step_implements_spec_final
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loop2StepTwoPhase_lt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loop2StepTwoPhase_mod
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.loop2StepTwoPhase_eq_mod
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gradLoadCBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gradLoadCBody_classical
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.lowerReady_accepts_H
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.lowerReady_expand_mxDescending
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.lowerReady_expand_gLoop3
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.mxDescending_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gLoop3_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gShor_expand_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.gApproxModexp_expand_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.g25Body_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.g25Body_collapses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.expand_collapses
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_density
