/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **M12 — REPAIRED AFTER AN ADVERSARIAL AUDIT.**

  ## ⚠ WHAT THE PREVIOUS VERSION OF THIS HEADER CLAIMED, AND WHY IT WAS WRONG

  It said: "`IdealBandSeam`'s LAST RESIDUAL WEAKNESS, CLOSED WITH A COUNT", and offered
  `idealBandSeamOps_excludes_the_cskip_channel` as the milestone.  An audit refuted BOTH halves and
  the refutations are now theorems in this file, not prose:

  1. **AT THE SHIPPED PROGRAM THE STRENGTHENING IS CONTENT-FREE.**
     `idealBandSeamOps_iff_idealBandSeam` (§5) proves `IdealBandSeamOps ↔ IdealBandSeam` at
     `idealProgAt` — an EQUIVALENCE, so `idealBandSeamOps_implies_idealBandSeam` is one half of it
     and adds nothing AT THE SUBJECT.  The `comOps` field has content only as a predicate on
     ARBITRARY programs (§6), where the separation is exhibited at two named witnesses.

  2. **THE OLD HEADLINE WAS VACUOUS (V4).**  `idealBandSeamOps_excludes_the_cskip_channel`'s
     hypothesis is UNSATISFIABLE: `ideal_never_lowers_to_cskip` (§5) proves
     `∀ V aenv fuel D, (idealProgAt V aenv fuel).toBaseCom aenv D V 0 ≠ some Com.cskip`.
     The theorem is kept, explicitly marked as vacuous at the subject, and demoted below the
     parametric form which is the load-bearing one.

  3. **"CAN NO LONGER BE MET BY A CHANNEL THAT DOES NOTHING" WAS FALSE.**  `comOps` is SYNTACTIC.
     §8 exhibits a program with `comOps = 2` whose channel is LITERALLY `c_eval Com.cskip`, and one
     with `comOps = 1` whose channel is the ZERO map — both ACCEPTED by `ProgBandSeamOps` at
     `D = 901`.  Only the `Com.cskip` SPELLING is excluded.

  ## ★ WHAT ACTUALLY MAKES THE MILESTONE REAL — §4

  `ideal_lowering_always_has_a_gate`: **every** successful lowering of the shipped ideal program, at
  **every** `V`, `aenv`, `fuel`, `D` and every band, has `0 < comOps`.  So the seam's new field is
  not an assumption the prover must discharge — it is a THEOREM about the program.  The proof is a
  peel, not an evaluation:

  * `⨾` is `infixr:25 Circ.seq`, so `ge2021IdealQFTFullShor` is a right-nested `.seq` spine whose
    4th element is the bare `Circ.X (v "ctrl")` (`GE2021IdealQFT.lean:222`) — pinned by NAME in
    `ideal_program_spine_names_the_ctrl_X`, so this is not a free-parameter spine (V7);
  * `Circ.instantiate` preserves `.seq` and keeps a bare `.X` bare, at EVERY fuel including `0`
    (`instantiate_seq`, `instantiate_X`).  ⚠ `instantiate`'s `.seq` arm recurses at `fuel`, not
    `fuel+1`, so the fuel in `instantiate_seq` is EXISTENTIAL — the naive equal-fuel statement is
    false, and Lean rejects it;
  * four uses of `seq_lower_inv` — the structural inverse of `PinnedSeam.toBaseCom_seq` — reduce any
    successful lowering to that factor;
  * `toBaseCom`'s `.X` arm lowers UNCONDITIONALLY — there is no wire-bound check
    (`GateLangLower.lean:67`) — to a `Com.embedU`, whose `comOps` is 1
    (`SignedLoweringCert.comOps_positive_on_a_gate`).

  §4a supplies the two controls that keep §4 from being empty: `ideal_lowering_is_inhabited` (the
  hypothesis "it lowers" IS satisfied, at every dimension, via
  `Semantics.idealQFT_live_instantiation_lowers`) and `a_gate_free_program_refutes_the_conclusion`
  (the conclusion is FALSE for `Circ.skip`, so §4 is attributable to the program).

  ## PRIOR ART REUSED (nothing re-derived)

  * `SignedLoweringCert.comOps` (`:58`), `comOps_kills_the_shape_tests` (`:63`),
    `comOps_positive_on_a_gate` (`:74`) — the count and its two headline facts.  The previous
    version restated the latter two locally; those duplicates are DELETED.
  * `PinnedSeam.toBaseCom_seq` (`:248`) and `PinnedSeam.toBaseCom_seq_none_left` (`:281`) — two of
    the three cases of `seq_lower_inv`.  ⚠ `PhysFactorScope.seq_lower_inv` (`:248`) is the same
    statement and would have been the import of choice; at the time of writing that module's source
    was ahead of its `.olean` (another thread is editing it), so importing it would have made this
    module unbuildable.  §4 therefore assembles the inverse from `PinnedSeam` plus one new case
    (`toBaseCom_seq_none_right`).  RE-POINT onto `PhysFactorScope.seq_lower_inv` once that file
    settles and delete `seq_lower_inv` below.
  * `DensitySem.c_equiv_useq_embedU_X_X`, `SkipIdEquivalences.uc_eval_ID_eq_one`,
    `CircuitEquivalences.X_ill_typed` — §8's channel computations.

  ## ⚠ SCOPE — THE SEAM IS KEPT AND PINNED, NOT DELETED

  `PinnedSeam.free_pref_seam_is_exactly_lowering` (`:128`) collapses `∃ Pref, ProgramSeam …` to
  `lowers`.  That is a statement about the **existential closure only**.  With `Pref` PINNED the seam
  is strictly stronger than lowering, so every statement below keeps `Pref` a pinned parameter —
  there is no `∃ Pref` anywhere in this file.

  No `sorry`, no `axiom`, no `native_decide`, no `decide`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
import FormalRV.Shor.ProgramAdapters.SignedLoweringCert
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.SignedTopLevel (comOps)
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam (progBandDist)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd (idealProgAt)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
  (IdealBandSeam IdealShippedBandSeam toBaseCom_seq toBaseCom_seq_none_left)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics (idealEnvLive)
open FormalRV.Shor.Program.GE2021IdealQFT (ge2021IdealQFTFullShor)

set_option autoImplicit false

/-! ## §1. THE COUNT — IMPORTED, NOT RE-DERIVED

`SignedLoweringCert.comOps` counts `embedU` / `meas` LEAVES of a `BaseCom`.  Its two headline facts
already exist there:

* `comOps_kills_the_shape_tests` (`:63`) — a nested `useq` of `cskip`s passes `≠ Com.cskip` **and**
  has a `useq` head, yet counts `0`.  That is vacuity mode **V7**, and it is why a COUNT is used here
  rather than a shape test.
* `comOps_positive_on_a_gate` (`:74`) — the count is positive on a real gate, so the field is a
  filter and not a wall.

⚠ The previous version of this file restated both locally (`comOps_cskip`, `comOps_embedU`).  Those
are deleted; the only thing kept is the packaging below, which is a use of the import, not a copy. -/

/-- ★★★★★ **THE GATELESS `useq` CHAIN**, packaged with the two shape tests it defeats.

Every component comes from `SignedLoweringCert.comOps_kills_the_shape_tests`; the third conjunct is
the `useq`-head test spelled out.  §6b uses this exact channel. -/
theorem comOps_gateless_useq_chain (D : Nat) :
    comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom D) = 0
      ∧ (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom D) ≠ Com.cskip
      ∧ ∃ x y : BaseCom D,
          (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom D) = Com.useq x y :=
  ⟨(FormalRV.Shor.ProgramAdapters.SignedTopLevel.comOps_kills_the_shape_tests (dim := D)).1,
    (FormalRV.Shor.ProgramAdapters.SignedTopLevel.comOps_kills_the_shape_tests (dim := D)).2,
    _, _, rfl⟩

/-! ## §2. ★★★★★★ THE SEAM AND ITS STRENGTHENING, WITH THE PROGRAM AS A PARAMETER

`PinnedSeam.IdealBandSeam` hard-wires `idealProgAt`.  That is right for the obligation, and wrong for
*measuring* the obligation: §5 proves the two forms are EQUIVALENT there, so the only place the
strengthening can have content is on other programs.  The seam is therefore restated once with
`prog` free, and `progBandSeam_at_idealProg_is_the_pinned_seam` proves — by `Iff.rfl`, not by
transcription — that the shipped instance is literally `PinnedSeam`'s object (V5). -/

/-- **THE OLD SEAM, PROGRAM-PARAMETRIC.**  Character-for-character `PinnedSeam.IdealBandSeam` with
`idealProgAt V aenv fuel` replaced by `prog`.  `Pref` is a PINNED parameter, never existential. -/
def ProgBandSeam (prog : Circ) (V : VarEnv) (aenv : ArrEnv) (D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real) : Prop :=
  901 ≤ D
  ∧ rho ≠ 0
  ∧ ∃ c : BaseCom D,
      prog.toBaseCom aenv D V 0 = some c
      ∧ progBandDist c lo k hfit rho = Pref

/-- ★★★★★★ **THE STRENGTHENED SEAM.**

⚠ The count sits **inside** the existential, so it constrains the very `c` the lowering conjunct
binds.  A field `0 < comOps c'` on a freshly-quantified `c'` would be satisfied by any program with
one gate anywhere in the environment and would constrain this program not at all.

⚠ AND SEE §5: on `idealProgAt` this is EQUIVALENT to `ProgBandSeam`, because §4 proves the extra
field for free.  The strengthening is proper only as a predicate on arbitrary programs (§6). -/
def ProgBandSeamOps (prog : Circ) (V : VarEnv) (aenv : ArrEnv) (D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real) : Prop :=
  901 ≤ D
  ∧ rho ≠ 0
  ∧ ∃ c : BaseCom D,
      prog.toBaseCom aenv D V 0 = some c
      ∧ progBandDist c lo k hfit rho = Pref
      ∧ 0 < comOps c

/-- ★★★★★★ **THE ANCHOR.**  At the ideal program the parametric form IS `PinnedSeam.IdealBandSeam`
— `Iff.rfl`, so this is not a re-transcription of the obligation (V5). -/
theorem progBandSeam_at_idealProg_is_the_pinned_seam
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real) :
    ProgBandSeam (idealProgAt V aenv fuel) V aenv D lo k hfit rho Pref
      ↔ IdealBandSeam V aenv fuel D lo k hfit rho Pref := Iff.rfl

/-- **`IdealBandSeam` plus `0 < comOps c` on the same witness.**

⚠ NOT a strengthening at this program — see `idealBandSeamOps_iff_idealBandSeam` (§5). -/
def IdealBandSeamOps (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real) : Prop :=
  ProgBandSeamOps (idealProgAt V aenv fuel) V aenv D lo k hfit rho Pref

/-- ★★★★★ **THE QUANTIFIER STRUCTURE, WRITTEN OUT.**

Stated so that "the count is on the seam's own witness" is a kernel fact rather than a claim in a
docstring — the same `c` appears in the lowering conjunct, the distribution conjunct and the count. -/
theorem idealBandSeamOps_unfolds
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real) :
    IdealBandSeamOps V aenv fuel D lo k hfit rho Pref
      ↔ (901 ≤ D ∧ rho ≠ 0
          ∧ ∃ c : BaseCom D,
              (idealProgAt V aenv fuel).toBaseCom aenv D V 0 = some c
              ∧ progBandDist c lo k hfit rho = Pref
              ∧ 0 < comOps c) := Iff.rfl

/-- ★★★★★ **THE SHIPPED INSTANCE**, at the frozen arm's own record-band constants — the same
pinning `PinnedSeam.IdealShippedBandSeam` uses, so the two columns still cannot drift.

Its consumer is `idealShippedBandSeamOps_iff_idealShippedBandSeam` (§5). -/
def IdealShippedBandSeamOps (aenv : ArrEnv) (fuel D : Nat) (hfit : 500 + 6 ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ 6) → Real) : Prop :=
  IdealBandSeamOps FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG aenv fuel D 500 6 hfit rho Pref

/-- ★ **AND THE CONSTANTS ARE STILL `RecordBandSeam`'S**, by `rfl`. -/
theorem shippedOps_band_is_the_record_band :
    (500 : Nat) = FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021RecordBandLo
    ∧ (6 : Nat) = FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021RecordBandWidth :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.comOps_gateless_useq_chain
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeam_at_idealProg_is_the_pinned_seam
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealBandSeamOps_unfolds
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.shippedOps_band_is_the_record_band


/-! ## §3. ★★★★★ THE IMPLICATION — nothing downstream is lost -/

/-- ★★★★ **THE STRENGTHENED FORM IMPLIES THE OLD ONE.**

⇒ Every existing consumer of `PinnedSeam.IdealBandSeam` — `bandSeam_gives_the_channel`,
`bandSeam_determines_the_distribution`, `bandSeam_excludes_the_zero_input`,
`bandSeam_excludes_the_undersized_dimension` — applies verbatim to the new form.

⚠ At this program the CONVERSE also holds (§5), so this is one half of an equivalence, not a
strengthening.  Kept because it is what downstream consumers actually call. -/
theorem idealBandSeamOps_implies_idealBandSeam
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (h : IdealBandSeamOps V aenv fuel D lo k hfit rho Pref) :
    IdealBandSeam V aenv fuel D lo k hfit rho Pref := by
  obtain ⟨hD, hrho, c, hc, hdist, _⟩ := h
  exact ⟨hD, hrho, c, hc, hdist⟩

/-- ★ …and the parametric version of the same implication.  This one is PROPER (§6). -/
theorem progBandSeamOps_implies_progBandSeam
    (prog : Circ) (V : VarEnv) (aenv : ArrEnv) (D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (h : ProgBandSeamOps prog V aenv D lo k hfit rho Pref) :
    ProgBandSeam prog V aenv D lo k hfit rho Pref := by
  obtain ⟨hD, hrho, c, hc, hdist, _⟩ := h
  exact ⟨hD, hrho, c, hc, hdist⟩

/-- ★★★★★ **THE FIELD, EXTRACTED.**  The seam hands back a channel that is known to contain at least
one operation. -/
theorem idealBandSeamOps_gives_a_nonempty_channel
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (h : IdealBandSeamOps V aenv fuel D lo k hfit rho Pref) :
    ∃ c : BaseCom D,
      (idealProgAt V aenv fuel).toBaseCom aenv D V 0 = some c
        ∧ progBandDist c lo k hfit rho = Pref
        ∧ 0 < comOps c := h.2.2

/-- ★★★★ **THE COUNT IMPLIES BOTH RETIRED SHAPE TESTS** (and, by §1, not conversely). -/
theorem idealBandSeamOps_channel_is_not_cskip
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (h : IdealBandSeamOps V aenv fuel D lo k hfit rho Pref) :
    ∃ c : BaseCom D,
      (idealProgAt V aenv fuel).toBaseCom aenv D V 0 = some c ∧ c ≠ Com.cskip := by
  obtain ⟨c, hc, _, hops⟩ := h.2.2
  refine ⟨c, hc, ?_⟩
  intro hce
  rw [hce] at hops
  exact absurd hops (Nat.lt_irrefl 0)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealBandSeamOps_implies_idealBandSeam
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeamOps_implies_progBandSeam
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealBandSeamOps_gives_a_nonempty_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealBandSeamOps_channel_is_not_cskip


/-! ## §4. ★★★★★★ THE REPAIR — THE COUNT IS A **THEOREM** ABOUT THE SHIPPED PROGRAM

This is what the audit asked for and what makes M12 more than a definition: not "the obligation now
carries a field", but "every successful lowering of the shipped program satisfies that field,
unconditionally".

⚠ Read the four ingredients as a chain of things that could each have failed:
`instantiate` could have destroyed the spine (it does not, at any fuel); `toBaseCom` could have
refused the `.X` (it does not, at any wire); the `.seq` arm could have discarded a half (it does
not — `seq_lower_inv` is its structural inverse); the count could have been blind to `embedU` (it is
not — `comOps_positive_on_a_gate`). -/

/-- ★ `Circ.instantiate` preserves `.seq` at **EVERY** fuel — at `fuel = 0` because it is the identity
(`GateLang.lean:1165`), at `fuel+1` by its `.seq` arm (`GateLang.lean:1178`).

⚠ THE FUEL IS EXISTENTIAL, AND THAT IS NOT COSMETIC.  `Circ.instantiate`'s `.seq` arm recurses at
`fuel`, not at `fuel+1` (`GateLang.lean:1178-1179`), so the naive statement
`instantiate fuel (a ⨾ b) = instantiate fuel a ⨾ instantiate fuel b` is **FALSE** — Lean rejects it
by `rfl`.  The witness is `fuel` itself at `0` (where `instantiate` is the identity) and `fuel-1`
otherwise; nothing downstream needs to know which.

⚠ The `fuel = 0` case is the one that matters: fuel disciplines make under-fuelled programs SILENTLY
degenerate, and a spine lemma that held only at working fuel would leave §4 conditional on a number
no consumer supplies. -/
theorem instantiate_seq (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (a b : Circ) :
    ∃ f : Nat, Circ.instantiate genv aenv fuel env (Circ.seq a b)
      = Circ.seq (Circ.instantiate genv aenv f env a)
                 (Circ.instantiate genv aenv f env b) := by
  cases fuel with
  | zero => exact ⟨0, rfl⟩
  | succ n => exact ⟨n, rfl⟩

/-- …and it keeps a bare `.X` bare, at every fuel: `.X q ↦ .X q` at `0`, `.X q ↦ .X (.lit …)` at
`fuel+1` (`GateLang.lean:1196`).  Only the EXISTENCE of the argument is needed downstream, which is
why the two cases can be packaged as one existential. -/
theorem instantiate_X (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (q : GExpr) :
    ∃ e : GExpr, Circ.instantiate genv aenv fuel env (Circ.X q) = Circ.X e := by
  cases fuel with
  | zero => exact ⟨q, rfl⟩
  | succ n => exact ⟨GExpr.lit (q.eval env aenv), rfl⟩

/-- ★★★★★ **`Circ.X` LOWERS UNCONDITIONALLY.**  `toBaseCom`'s `.X` arm (`GateLangLower.lean:67`)
performs NO wire-bound check and cannot return `none`: at every dimension, every environment and
every offset it produces a `Com.embedU`.

⚠ This is also exactly why §8's limitation is real — the absence of a bound check is what lets an
off-device wire produce a `comOps = 1` channel that is the ZERO map. -/
theorem X_lowers (aenv : ArrEnv) (D : Nat) (env : VarEnv) (off : Nat) (q : GExpr) :
    (Circ.X q).toBaseCom aenv D env off
      = some (Com.embedU (BaseUCom.X (off + q.eval env aenv)) : BaseCom D) := rfl

/-- The right-hand companion of `PinnedSeam.toBaseCom_seq_none_left`, which the import does not
carry: a `.seq` whose SECOND half fails to lower does not lower either. -/
theorem toBaseCom_seq_none_right (a b : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (hb : b.toBaseCom aenv dim env off = none) :
    (Circ.seq a b).toBaseCom aenv dim env off = none := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hb]
  cases a.toBaseCom aenv dim env off <;> rfl

/-- ★★★★★ **THE STRUCTURAL INVERSE OF `PinnedSeam.toBaseCom_seq`** — if a `.seq` lowers then both
halves lower and the result is their `Com.useq`.

⚠ ASSEMBLED FROM THE IMPORT, NOT RE-DERIVED: the `none`-left case is
`PinnedSeam.toBaseCom_seq_none_left`, the `some`/`some` case is `PinnedSeam.toBaseCom_seq` run
backwards through `Option.some.inj`, and only the `none`-right case is new.

⚠ `PhysFactorScope.seq_lower_inv` is the same statement and is where this belongs; see the module
header for why it could not be imported at the time of writing. -/
theorem seq_lower_inv {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat} {a b : Circ}
    {c : BaseCom dim} (h : (Circ.seq a b).toBaseCom aenv dim env off = some c) :
    ∃ x y : BaseCom dim, a.toBaseCom aenv dim env off = some x
      ∧ b.toBaseCom aenv dim env off = some y ∧ c = Com.useq x y := by
  cases ha : a.toBaseCom aenv dim env off with
  | none =>
      rw [toBaseCom_seq_none_left a b aenv dim env off ha] at h
      exact absurd h (by simp)
  | some x =>
      cases hb : b.toBaseCom aenv dim env off with
      | none =>
          rw [toBaseCom_seq_none_right a b aenv dim env off hb] at h
          exact absurd h (by simp)
      | some y =>
          refine ⟨x, y, rfl, rfl, ?_⟩
          exact Option.some.inj (h.symm.trans (toBaseCom_seq a b aenv dim env off x y ha hb))

/-- ★★★★★ **THE SHIPPED PROGRAM'S SPINE, BY `rfl`.**

`⨾` is `infixr:25 Circ.seq` (`GateLang.lean:195`), so `ge2021IdealQFTFullShor` is right-nested and
its 4th factor is the bare `Circ.X (v "ctrl")` of `GE2021IdealQFT.lean:222`.  Nothing is transcribed:
the witnesses are `_`, discharged by `rfl` against the shipped definition (V5). -/
theorem ideal_program_spine :
    ∃ (q1 q2 q3 : Circ) (e : GExpr) (rest : Circ),
      ge2021IdealQFTFullShor
        = Circ.seq q1 (Circ.seq q2 (Circ.seq q3 (Circ.seq (Circ.X e) rest))) :=
  ⟨_, _, _, _, _, rfl⟩

/-- ★★★★★★ **…AND THE GATE IS NAMED.**

`ideal_program_spine` leaves the `.X`'s argument existential, which is all §4 needs but is weak
evidence on its own — a spine lemma with a free argument is one step from V7.  This pins it: the 4th
factor is `Circ.X (GExpr.var "ctrl")`, i.e. `Circ.X (v "ctrl")` of `GE2021IdealQFT.lean:222`, the
stage that holds the lookup control at `|1⟩`.  `rfl`, so a different stage there would fail. -/
theorem ideal_program_spine_names_the_ctrl_X :
    ∃ (q1 q2 q3 rest : Circ),
      ge2021IdealQFTFullShor
        = Circ.seq q1 (Circ.seq q2 (Circ.seq q3
            (Circ.seq (Circ.X (GExpr.var "ctrl")) rest))) :=
  ⟨_, _, _, _, rfl⟩

/-- ★★★★★ **AND THE SPINE SURVIVES INSTANTIATION, AT EVERY FUEL.** -/
theorem idealProgAt_spine (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) :
    ∃ (r1 r2 r3 : Circ) (e : GExpr) (r4 : Circ),
      idealProgAt V aenv fuel
        = Circ.seq r1 (Circ.seq r2 (Circ.seq r3 (Circ.seq (Circ.X e) r4))) := by
  obtain ⟨q1, q2, q3, e, rest, hq⟩ := ideal_program_spine
  have hdef : idealProgAt V aenv fuel
      = Circ.instantiate idealEnvLive aenv fuel V
          (Circ.seq q1 (Circ.seq q2 (Circ.seq q3 (Circ.seq (Circ.X e) rest)))) := by
    rw [← hq]; rfl
  obtain ⟨f1, h1⟩ :=
    instantiate_seq idealEnvLive aenv fuel V q1 (Circ.seq q2 (Circ.seq q3 (Circ.seq (Circ.X e) rest)))
  obtain ⟨f2, h2⟩ :=
    instantiate_seq idealEnvLive aenv f1 V q2 (Circ.seq q3 (Circ.seq (Circ.X e) rest))
  obtain ⟨f3, h3⟩ := instantiate_seq idealEnvLive aenv f2 V q3 (Circ.seq (Circ.X e) rest)
  obtain ⟨f4, h4⟩ := instantiate_seq idealEnvLive aenv f3 V (Circ.X e) rest
  obtain ⟨e', he⟩ := instantiate_X idealEnvLive aenv f4 V e
  exact ⟨_, _, _, e', _, by rw [hdef, h1, h2, h3, h4, he]⟩

/-- ★★★★★★ **THE THEOREM THE MILESTONE NEEDED.**

**Every** successful lowering of the shipped ideal program contains at least one operation — at every
variable environment, every array environment, every fuel, every dimension.  No hypothesis beyond
"it lowers"; in particular no `901 ≤ D`, no assumption on `rho`, no working-fuel side condition.

⇒ `ProgBandSeamOps`' extra field is DISCHARGED at the subject term, which is why §5's equivalence
holds and why the old "closed with a count" headline was measuring the wrong thing. -/
theorem ideal_lowering_always_has_a_gate
    {D : Nat} (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) (c : BaseCom D)
    (h : (idealProgAt V aenv fuel).toBaseCom aenv D V 0 = some c) :
    0 < comOps c := by
  obtain ⟨r1, r2, r3, e, r4, hspine⟩ := idealProgAt_spine V aenv fuel
  rw [hspine] at h
  obtain ⟨x1, y1, _, h1, rfl⟩ := seq_lower_inv h
  obtain ⟨x2, y2, _, h2, rfl⟩ := seq_lower_inv h1
  obtain ⟨x3, y3, _, h3, rfl⟩ := seq_lower_inv h2
  obtain ⟨x4, y4, h4, _, rfl⟩ := seq_lower_inv h3
  have hx4 : x4 = Com.embedU (BaseUCom.X (0 + e.eval V aenv)) :=
    Option.some.inj (h4.symm.trans (X_lowers aenv D V 0 e))
  have hpos : 0 < comOps x4 := by
    rw [hx4]
    exact FormalRV.Shor.ProgramAdapters.SignedTopLevel.comOps_positive_on_a_gate _
  show 0 < comOps x1 + (comOps x2 + (comOps x3 + (comOps x4 + comOps y4)))
  omega

/-- ★ …and the same fact with the channel existentially packaged, which is the shape the seam's
`∃ c` conjunct actually presents. -/
theorem ideal_lowering_channel_has_a_gate
    (V : VarEnv) (aenv : ArrEnv) (fuel D : Nat)
    (h : ∃ c : BaseCom D, (idealProgAt V aenv fuel).toBaseCom aenv D V 0 = some c) :
    ∃ c : BaseCom D,
      (idealProgAt V aenv fuel).toBaseCom aenv D V 0 = some c ∧ 0 < comOps c := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc, ideal_lowering_always_has_a_gate V aenv fuel c hc⟩

/-! ### §4a — ⚠ THE TWO ANTI-VACUITY CONTROLS FOR §4

A `∀`-statement conditioned on "it lowers" is worth nothing if nothing ever lowers (V4), and worth
nothing if its conclusion holds for every program (no attribution).  Both are checked. -/

/-- ★★★★★★ **CONTROL 1 — THE HYPOTHESIS IS INHABITED.**

`Semantics.idealQFT_live_instantiation_lowers` supplies a successful lowering at the shipped
environment and working fuel `60000`, at EVERY dimension.  Feeding it to §4 yields a channel that is
KNOWN to contain a gate — an unconditional `∃`, not an implication.

⚠ Without this, §4 and `ideal_never_lowers_to_cskip` (§5) would both hold for the uninteresting
reason that the program never lowers at all — exactly the failure mode this repair retires. -/
theorem ideal_lowering_is_inhabited (dim : Nat) :
    ∃ c : BaseCom dim,
      (idealProgAt FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG
            FormalRV.Shor.Program.GidneyPrograms.arrs 60000).toBaseCom
          FormalRV.Shor.Program.GidneyPrograms.arrs dim
          FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG 0 = some c
        ∧ 0 < comOps c := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_live_instantiation_lowers
      dim 0)
  exact ⟨c, hc, ideal_lowering_always_has_a_gate _ _ 60000 c hc⟩

/-- ★★★★★ **CONTROL 2 — AND IT FIRES.**  §4's conclusion is NOT a fact about lowerings in general:
`Circ.skip` lowers just as successfully, and its channel has `comOps = 0`.

⇒ §4 is carried by the shipped program's stage (3) — the named `Circ.X (v "ctrl")` of
`ideal_program_spine_names_the_ctrl_X` — and not by the shape of the statement. -/
theorem a_gate_free_program_refutes_the_conclusion (aenv : ArrEnv) (D : Nat) (V : VarEnv) :
    (Circ.skip).toBaseCom aenv D V 0 = some (Com.cskip : BaseCom D)
      ∧ ¬ (0 < comOps (Com.cskip : BaseCom D)) :=
  ⟨rfl, Nat.lt_irrefl 0⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.instantiate_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.instantiate_X
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.X_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.toBaseCom_seq_none_right
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.seq_lower_inv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.ideal_program_spine
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.ideal_program_spine_names_the_ctrl_X
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealProgAt_spine
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.ideal_lowering_always_has_a_gate
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.ideal_lowering_channel_has_a_gate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.ideal_lowering_is_inhabited
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.a_gate_free_program_refutes_the_conclusion


/-! ## §5. ⚠★★★★★★ THE TWO CORRECTIONS, AS THEOREMS

The audit's findings 1 and 2 are recorded here in the only form that cannot rot: kernel facts. -/

/-- ⚠★★★★★★ **CORRECTION 1 — AT THE SHIPPED PROGRAM THE STRENGTHENING IS CONTENT-FREE.**

`IdealBandSeamOps ↔ IdealBandSeam`.  The forward direction drops a field; the backward direction is
§4, which supplies it for free.

⇒ The previous header's "LAST RESIDUAL WEAKNESS, CLOSED" was unsupported AT THE SUBJECT: adding the
field changed no obligation there.  What §4 changed is that the field is now KNOWN, rather than
assumed — a fact about the program, not a constraint on the prover.  The `comOps` field retains
content only as a predicate on ARBITRARY programs, which is what §6 measures. -/
theorem idealBandSeamOps_iff_idealBandSeam
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real) :
    IdealBandSeamOps V aenv fuel D lo k hfit rho Pref
      ↔ IdealBandSeam V aenv fuel D lo k hfit rho Pref := by
  constructor
  · exact idealBandSeamOps_implies_idealBandSeam V aenv fuel D lo k hfit rho Pref
  · rintro ⟨hD, hrho, c, hc, hdist⟩
    exact ⟨hD, hrho, c, hc, hdist, ideal_lowering_always_has_a_gate V aenv fuel c hc⟩

/-- ★★★★ **THE CONSUMER FOR `IdealShippedBandSeamOps`.**

The shipped instance is equivalent to `PinnedSeam.IdealShippedBandSeam`, so the two columns carry the
same obligation and neither can drift away from the other.  (The previous version declared
`IdealShippedBandSeamOps` with zero theorems and zero consumers — vacuity mode V6.) -/
theorem idealShippedBandSeamOps_iff_idealShippedBandSeam
    (aenv : ArrEnv) (fuel D : Nat) (hfit : 500 + 6 ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ 6) → Real) :
    IdealShippedBandSeamOps aenv fuel D hfit rho Pref
      ↔ IdealShippedBandSeam aenv fuel D hfit rho Pref :=
  idealBandSeamOps_iff_idealBandSeam _ aenv fuel D 500 6 hfit rho Pref

/-- ⚠★★★★★★ **CORRECTION 2 — THE OLD HEADLINE'S HYPOTHESIS IS UNSATISFIABLE (V4).**

The shipped ideal program NEVER lowers to `Com.cskip`, at any environment, fuel or dimension.  A
`some Com.cskip` lowering would have `comOps = 0`, contradicting §4.

⇒ `idealBandSeamOps_excludes_the_cskip_channel` (below) has an empty hypothesis at this program and
is therefore vacuous.  This theorem is the honest replacement: it says something TRUE and
UNCONDITIONAL about the subject term, which the old headline did not. -/
theorem ideal_never_lowers_to_cskip (V : VarEnv) (aenv : ArrEnv) (fuel D : Nat) :
    (idealProgAt V aenv fuel).toBaseCom aenv D V 0 ≠ some (Com.cskip : BaseCom D) := by
  intro h
  exact absurd (ideal_lowering_always_has_a_gate V aenv fuel _ h) (Nat.lt_irrefl 0)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealBandSeamOps_iff_idealBandSeam
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealShippedBandSeamOps_iff_idealShippedBandSeam
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.ideal_never_lowers_to_cskip


/-! ## §6. ★★★★★ THE PARAMETRIC FORM — WHERE THE COUNT ACTUALLY HAS CONTENT

§5 says the count adds nothing at `idealProgAt`.  It adds something on ARBITRARY programs, and this
section is where that is measured.  Two witnesses at a LEGAL dimension (`901 ≤ D`) and a NONZERO
input — so the two conjuncts `PinnedSeam` relies on to exclude degeneracy are both satisfied.

⚠ Both are stated at `D = 901`, `lo = 500`, `k = 6`: the shipped record band. -/

/-- ★★★★★★ **A `Com.cskip` LOWERING REFUTES THE STRENGTHENED SEAM** — parametric form.  This is the
LOAD-BEARING statement; its hypothesis is INHABITED (§6a, §6b). -/
theorem progBandSeamOps_excludes_the_cskip_channel
    (prog : Circ) (V : VarEnv) (aenv : ArrEnv) (D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (hskip : prog.toBaseCom aenv D V 0 = some Com.cskip) :
    ¬ ProgBandSeamOps prog V aenv D lo k hfit rho Pref := by
  rintro ⟨-, -, c, hc, -, hops⟩
  have hce : c = Com.cskip := Option.some.inj (hc.symm.trans hskip)
  rw [hce] at hops
  exact absurd hops (Nat.lt_irrefl 0)

/-- ⚠★★ **RETRACTED AS A MILESTONE — VACUOUS AT THE SUBJECT TERM.**

Kept only as the specialisation of the parametric form, and kept ONLY because deleting it would
erase the record of the mistake.  `ideal_never_lowers_to_cskip` (§5) proves the hypothesis
`(idealProgAt V aenv fuel).toBaseCom … = some Com.cskip` is UNSATISFIABLE, so this theorem
constrains nothing.

⚠ Do not cite this as evidence for anything.  Cite `ideal_lowering_always_has_a_gate` (§4) for the
program, and `progBandSeamOps_excludes_the_cskip_channel` for the predicate. -/
theorem idealBandSeamOps_excludes_the_cskip_channel
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (hskip : (idealProgAt V aenv fuel).toBaseCom aenv D V 0 = some Com.cskip) :
    ¬ IdealBandSeamOps V aenv fuel D lo k hfit rho Pref :=
  absurd hskip (ideal_never_lowers_to_cskip V aenv fuel D)

/-- ★★★★★ **…AND THE PARAMETRIC FORM REJECTS THE GATELESS `useq` CHAIN TOO**, which `≠ Com.cskip`
would have let through.  Same one-line proof, different channel: the count does not care about the
shape. -/
theorem progBandSeamOps_excludes_the_gateless_useq_chain
    (prog : Circ) (V : VarEnv) (aenv : ArrEnv) (D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (hchain : prog.toBaseCom aenv D V 0
      = some (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip)) :
    ¬ ProgBandSeamOps prog V aenv D lo k hfit rho Pref := by
  rintro ⟨-, -, c, hc, -, hops⟩
  have hce : c = Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip :=
    Option.some.inj (hc.symm.trans hchain)
  rw [hce, (comOps_gateless_useq_chain D).1] at hops
  exact Nat.lt_irrefl 0 hops

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeamOps_excludes_the_cskip_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.idealBandSeamOps_excludes_the_cskip_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeamOps_excludes_the_gateless_useq_chain

/-! ### §6·0 — the shared demo configuration -/

/-- The shipped record band fits in the smallest legal dimension. -/
theorem demoFit : (500 : Nat) + 6 ≤ 901 := by omega

/-- A concrete legal input: the all-ones matrix at `D = 901`.

⚠ Exhibited rather than hypothesised, so "old seam holds here" is not vacuous through jointly
unsatisfiable hypotheses (V4): `901 ≤ D` and `rho ≠ 0` are simultaneously met by a named term. -/
noncomputable def demoRho : DensityMat 901 := fun _ _ => (1 : ℂ)

/-- ★ …and it really is nonzero, at a named index. -/
theorem demoRho_ne_zero : demoRho ≠ 0 := by
  intro h
  have hidx : (0 : Nat) < 2 ^ 901 := Nat.two_pow_pos 901
  have h1 : demoRho ⟨0, hidx⟩ ⟨0, hidx⟩ = (0 : DensityMat 901) ⟨0, hidx⟩ ⟨0, hidx⟩ := by rw [h]
  simp [demoRho] at h1

/-! ### §6a — `Circ.skip`: the old seam holds, the new one fails -/

/-- `Circ.skip` lowers to `Com.cskip` (`GateLangLower.lean:66`), at every dimension and offset. -/
theorem skip_lowers_to_cskip (aenv : ArrEnv) (D : Nat) (V : VarEnv) :
    (Circ.skip).toBaseCom aenv D V 0 = some (Com.cskip : BaseCom D) := rfl

/-- ★★★★★ **THE OLD SEAM ACCEPTS THE EMPTY PROGRAM AT *EVERY* LEGAL CONFIGURATION.**

`Pref` is PINNED — to the empty program's own band distribution — exactly as `IdealBandSeam` demands;
what makes this a defect is not a free parameter, it is that the channel is the identity. -/
theorem progBandSeam_holds_for_the_empty_program_at_every_legal_config
    (V : VarEnv) (aenv : ArrEnv) (D lo k : Nat) (hfit : lo + k ≤ D) (hD : 901 ≤ D)
    (rho : DensityMat D) (hrho : rho ≠ 0) :
    ProgBandSeam Circ.skip V aenv D lo k hfit rho
      (progBandDist (Com.cskip : BaseCom D) lo k hfit rho) :=
  ⟨hD, hrho, Com.cskip, rfl, rfl⟩

/-- ★ The same fact at the concrete witness, so §6's separation is between two named `Prop`s. -/
theorem progBandSeam_holds_for_the_empty_program (V : VarEnv) (aenv : ArrEnv) :
    ProgBandSeam Circ.skip V aenv 901 500 6 demoFit demoRho
      (progBandDist (Com.cskip : BaseCom 901) 500 6 demoFit demoRho) :=
  progBandSeam_holds_for_the_empty_program_at_every_legal_config V aenv 901 500 6 demoFit
    (by omega) demoRho demoRho_ne_zero

/-- ★★★★★★ **AND THE STRENGTHENED SEAM REJECTS IT** — at the SAME configuration. -/
theorem progBandSeamOps_fails_for_the_empty_program (V : VarEnv) (aenv : ArrEnv)
    (Pref : Fin (2 ^ 6) → Real) :
    ¬ ProgBandSeamOps Circ.skip V aenv 901 500 6 demoFit demoRho Pref :=
  progBandSeamOps_excludes_the_cskip_channel _ V aenv 901 500 6 demoFit demoRho Pref
    (skip_lowers_to_cskip aenv 901 V)

/-- ★★★★★★ **THE PROPERNESS THEOREM, PARAMETRIC FORM.**  One FULLY CONCRETE configuration — program,
environments, dimension, band, input and pinned reference all named — at which `ProgBandSeam` is TRUE
and `ProgBandSeamOps` is FALSE.

⚠ There is no `∃ Pref` here (nor anywhere in this file): `Pref` is the empty program's own band
distribution, a closed term.  `PinnedSeam.free_pref_seam_is_exactly_lowering` collapses the
EXISTENTIAL CLOSURE of a seam to `lowers`, so a properness claim stated with `∃ Pref` would be
measuring the wrong thing.

⚠ AND READ THE SCOPE: this separates the two PREDICATES.  It does NOT separate them at
`idealProgAt` — §5 proves they coincide there. -/
theorem bandSeam_does_not_exclude_the_cskip_channel :
    (Circ.skip).toBaseCom [] 901 [] 0 = some (Com.cskip : BaseCom 901)
      ∧ ProgBandSeam Circ.skip [] [] 901 500 6 demoFit demoRho
          (progBandDist (Com.cskip : BaseCom 901) 500 6 demoFit demoRho)
      ∧ ¬ ProgBandSeamOps Circ.skip [] [] 901 500 6 demoFit demoRho
          (progBandDist (Com.cskip : BaseCom 901) 500 6 demoFit demoRho) :=
  ⟨rfl, progBandSeam_holds_for_the_empty_program [] [],
    progBandSeamOps_fails_for_the_empty_program [] [] _⟩

/-! ### §6b — the gateless `useq` chain: BOTH retired shape tests would have passed it -/

/-- A program whose lowering is a `useq` tree of `cskip`s. -/
def gatelessChain : Circ := Circ.seq (Circ.seq Circ.skip Circ.skip) Circ.skip

/-- Its lowering, by `rfl` off `toBaseCom`'s `.seq` arm. -/
theorem gatelessChain_lowers (aenv : ArrEnv) (D : Nat) (V : VarEnv) :
    gatelessChain.toBaseCom aenv D V 0
      = some (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom D) := rfl

/-- ★★★★★ **THE OLD SEAM ACCEPTS IT TOO**, `Pref` pinned to its own band distribution. -/
theorem progBandSeam_holds_for_the_gateless_chain (V : VarEnv) (aenv : ArrEnv) :
    ProgBandSeam gatelessChain V aenv 901 500 6 demoFit demoRho
      (progBandDist (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom 901)
        500 6 demoFit demoRho) :=
  ⟨by omega, demoRho_ne_zero, _, gatelessChain_lowers aenv 901 V, rfl⟩

/-- ★★★★★★ **AND THE COUNT REJECTS IT WHILE BOTH SHAPE TESTS WOULD NOT.** -/
theorem progBandSeamOps_fails_for_the_gateless_chain (V : VarEnv) (aenv : ArrEnv)
    (Pref : Fin (2 ^ 6) → Real) :
    (¬ ProgBandSeamOps gatelessChain V aenv 901 500 6 demoFit demoRho Pref)
      ∧ (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom 901) ≠ Com.cskip
      ∧ ∃ x y : BaseCom 901,
          (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom 901) = Com.useq x y :=
  ⟨progBandSeamOps_excludes_the_gateless_useq_chain _ V aenv 901 500 6 demoFit demoRho Pref
      (gatelessChain_lowers aenv 901 V),
    (comOps_gateless_useq_chain 901).2.1, (comOps_gateless_useq_chain 901).2.2⟩

/-- ★★★★★★ **PROPERNESS AGAINST THE SHAPE TESTS, FULLY CONCRETE.** -/
theorem bandSeam_does_not_exclude_the_gateless_useq_chain :
    ProgBandSeam gatelessChain [] [] 901 500 6 demoFit demoRho
        (progBandDist (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom 901)
          500 6 demoFit demoRho)
      ∧ ¬ ProgBandSeamOps gatelessChain [] [] 901 500 6 demoFit demoRho
        (progBandDist (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom 901)
          500 6 demoFit demoRho) :=
  ⟨progBandSeam_holds_for_the_gateless_chain [] [],
    (progBandSeamOps_fails_for_the_gateless_chain [] [] _).1⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.demoFit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.demoRho_ne_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.skip_lowers_to_cskip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeam_holds_for_the_empty_program_at_every_legal_config
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeam_holds_for_the_empty_program
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeamOps_fails_for_the_empty_program
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.bandSeam_does_not_exclude_the_cskip_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.gatelessChain_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeam_holds_for_the_gateless_chain
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeamOps_fails_for_the_gateless_chain
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.bandSeam_does_not_exclude_the_gateless_useq_chain


/-! ## §7. ★★★★ THE NEW FIELD IS NOT A WALL — it is inhabited on a real gate

⚠ Without §7, §6 could be true because `ProgBandSeamOps` is UNSATISFIABLE (V4), and an unsatisfiable
obligation excludes everything. -/

/-- ★★★★★ **THE STRENGTHENED SEAM IS SATISFIABLE.**  `Circ.X 0` lowers to `Com.embedU (X 0)`, whose
`comOps` is `1`; `Pref` is pinned to that channel's own band distribution. -/
theorem progBandSeamOps_is_satisfiable (V : VarEnv) (aenv : ArrEnv) :
    ProgBandSeamOps (Circ.X (GExpr.lit 0)) V aenv 901 500 6 demoFit demoRho
      (progBandDist (Com.embedU (BaseUCom.X 0) : BaseCom 901) 500 6 demoFit demoRho) :=
  ⟨by omega, demoRho_ne_zero, _, rfl, rfl, Nat.zero_lt_one⟩

/-- ★★★★ **BOTH SEAMS ACCEPT IT** — so §6's separation is genuinely about the degenerate channel and
not about the new form being harder to satisfy in general. -/
theorem progBandSeam_and_ops_agree_on_a_real_gate (V : VarEnv) (aenv : ArrEnv) :
    ProgBandSeam (Circ.X (GExpr.lit 0)) V aenv 901 500 6 demoFit demoRho
        (progBandDist (Com.embedU (BaseUCom.X 0) : BaseCom 901) 500 6 demoFit demoRho)
      ∧ ProgBandSeamOps (Circ.X (GExpr.lit 0)) V aenv 901 500 6 demoFit demoRho
        (progBandDist (Com.embedU (BaseUCom.X 0) : BaseCom 901) 500 6 demoFit demoRho) :=
  ⟨progBandSeamOps_implies_progBandSeam _ V aenv 901 500 6 demoFit demoRho _
      (progBandSeamOps_is_satisfiable V aenv),
    progBandSeamOps_is_satisfiable V aenv⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeamOps_is_satisfiable
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandSeam_and_ops_agree_on_a_real_gate


/-! ## §8. ⚠★★★★★★ EXACTLY WHAT `0 < comOps` DOES **NOT** EXCLUDE

The previous version claimed the obligation "can no longer be met by a channel that does nothing".
That is FALSE, and the audit was right to call it: `comOps` counts SYNTACTIC leaves of the lowered
command and is blind to what those leaves compute.

This section records the limitation as MATHEMATICS rather than as a caveat.  Two channels, both at
`D = 901` (so the `901 ≤ D` conjunct is satisfied) and at the nonzero input `demoRho`:

| program | `comOps` | channel | `ProgBandSeamOps` |
|---|---|---|---|
| `twoXProgram` | 2 | `= c_eval Com.cskip` — the IDENTITY | **ACCEPTED** |
| `offDeviceX`  | 1 | the ZERO map (`pad_u_ill_typed`)   | **ACCEPTED** |
| `Circ.skip`   | 0 | the IDENTITY                        | rejected |

⇒ The count excludes the `Com.cskip` **SPELLING**, not the do-nothing **CHANNEL**.  The first and
third rows have the SAME channel and receive OPPOSITE verdicts, which is the sharpest possible
statement of what the field measures. -/

/-- ★ **THE BAND OBSERVABLE SEES ONLY THE CHANNEL.**  Two commands with the same `c_eval` have the
same band distribution — so §8's witnesses really are indistinguishable from the do-nothing program
at the seam's own observable, not merely close to it. -/
theorem progBandDist_congr {D : Nat} (c c' : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (h : c_eval c = c_eval c') :
    progBandDist c lo k hfit rho = progBandDist c' lo k hfit rho := by
  unfold progBandDist
  rw [h]

/-! ### §8a — `comOps = 2` with the IDENTITY channel -/

/-- Two `X`s on wire `0`.  A textbook identity circuit. -/
def twoXProgram : Circ := Circ.seq (Circ.X (GExpr.lit 0)) (Circ.X (GExpr.lit 0))

/-- Its lowering, by `rfl` off `toBaseCom`'s `.seq` and `.X` arms. -/
theorem twoXProgram_lowers (aenv : ArrEnv) (D : Nat) (V : VarEnv) :
    twoXProgram.toBaseCom aenv D V 0
      = some (Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 0)) : BaseCom D) := rfl

/-- …and its count is `2`, not `0`. -/
theorem twoXProgram_comOps (D : Nat) :
    comOps (Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 0)) : BaseCom D) = 2 := rfl

/-- ★★★★★★ **AND ITS CHANNEL IS LITERALLY `c_eval Com.cskip`.**

`DensitySem.c_equiv_useq_embedU_X_X` merges the two `embedU`s into `embedU (ID 0)`, and
`SkipIdEquivalences.uc_eval_ID_eq_one` evaluates that to the identity matrix whenever the wire is on
the device.  Both are pre-existing; nothing about `X` is re-derived here. -/
theorem twoX_channel_is_the_identity {D : Nat} (hD : 0 < D) :
    c_eval (Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 0)) : BaseCom D)
      = c_eval (Com.cskip : BaseCom D) := by
  have h1 : c_eval (Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 0)) : BaseCom D)
      = c_eval (Com.embedU (BaseUCom.ID 0) : BaseCom D) :=
    FormalRV.Framework.BaseCom.c_equiv_useq_embedU_X_X (dim := D) 0
  rw [h1]
  funext rho
  show uc_eval (BaseUCom.ID 0 : BaseUCom D) * rho
      * (uc_eval (BaseUCom.ID 0 : BaseUCom D)).conjTranspose = rho
  rw [FormalRV.Framework.uc_eval_ID_eq_one hD]
  simp

/-- ★★★★★★ **THE LIMITATION, AS A THEOREM.**

`twoXProgram` and `Circ.skip` have the SAME channel at `D = 901` and the SAME pinned reference
distribution.  `ProgBandSeamOps` ACCEPTS the first and REJECTS the second.

⇒ "the obligation can no longer be met by a channel that does nothing" is FALSE.  What is true is
"the obligation can no longer be met by a channel SPELLED `Com.cskip`".  Anyone reading `0 < comOps c`
as a physical non-triviality statement is reading it wrong. -/
theorem comOps_does_not_exclude_the_identity_channel :
    comOps (Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 0)) : BaseCom 901) = 2
      ∧ c_eval (Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 0)) : BaseCom 901)
          = c_eval (Com.cskip : BaseCom 901)
      ∧ ProgBandSeamOps twoXProgram [] [] 901 500 6 demoFit demoRho
          (progBandDist (Com.cskip : BaseCom 901) 500 6 demoFit demoRho)
      ∧ ¬ ProgBandSeamOps Circ.skip [] [] 901 500 6 demoFit demoRho
          (progBandDist (Com.cskip : BaseCom 901) 500 6 demoFit demoRho) := by
  have hchan : c_eval (Com.useq (Com.embedU (BaseUCom.X 0))
      (Com.embedU (BaseUCom.X 0)) : BaseCom 901) = c_eval (Com.cskip : BaseCom 901) :=
    twoX_channel_is_the_identity (by omega)
  have hdist : progBandDist (Com.useq (Com.embedU (BaseUCom.X 0))
        (Com.embedU (BaseUCom.X 0)) : BaseCom 901) 500 6 demoFit demoRho
      = progBandDist (Com.cskip : BaseCom 901) 500 6 demoFit demoRho :=
    progBandDist_congr _ _ 500 6 demoFit demoRho hchan
  have hops : 0 < comOps (Com.useq (Com.embedU (BaseUCom.X 0))
      (Com.embedU (BaseUCom.X 0)) : BaseCom 901) := by
    rw [twoXProgram_comOps]; omega
  exact ⟨twoXProgram_comOps 901, hchan,
    ⟨by omega, demoRho_ne_zero, _, twoXProgram_lowers [] 901 [], hdist, hops⟩,
    progBandSeamOps_fails_for_the_empty_program [] [] _⟩

/-! ### §8b — `comOps = 1` with the ZERO channel

`PinnedSeam` §8 records that an off-device wire makes `pad_u = 0` and the channel degenerate while
`lowers` still passes.  The `comOps` field does not fix that either, and at `D = 901` the shipped
`ctrl = 900` is *just* on the device — wire `901` is not. -/

/-- One `X` on wire `901`, which is off-device at `D = 901`. -/
def offDeviceX : Circ := Circ.X (GExpr.lit 901)

/-- Its lowering — `toBaseCom` performs no bound check (`X_lowers`), so this succeeds.

⚠ Routed through `X_lowers` rather than `rfl`: the `.X` arm produces the wire `off + q`, and reducing
the literal `0 + 901` by `rfl` blows the elaborator's recursion budget.  `Nat.zero_add` is the fix. -/
theorem offDeviceX_lowers (aenv : ArrEnv) (V : VarEnv) :
    offDeviceX.toBaseCom aenv 901 V 0 = some (Com.embedU (BaseUCom.X 901) : BaseCom 901) := by
  have h := X_lowers aenv 901 V 0 (GExpr.lit 901)
  rw [Nat.zero_add] at h
  exact h

/-- ★★★★★ **AND ITS CHANNEL IS THE ZERO MAP** — `CircuitEquivalences.X_ill_typed` at `901 ≤ 901`. -/
theorem offDeviceX_channel_is_zero (rho : DensityMat 901) :
    c_eval (Com.embedU (BaseUCom.X 901) : BaseCom 901) rho = 0 := by
  show uc_eval (BaseUCom.X 901 : BaseUCom 901) * rho
      * (uc_eval (BaseUCom.X 901 : BaseUCom 901)).conjTranspose = 0
  rw [FormalRV.Framework.X_ill_typed (Nat.le_refl 901)]
  simp

/-- ★★★★★★ **THE SECOND LIMITATION, AS A THEOREM.**  A `comOps = 1` channel that is not even
trace-preserving is ACCEPTED at the smallest legal dimension.

⇒ `0 < comOps c` says the channel does SOMETHING SYNTACTICALLY; it does not say the channel is
physical, let alone correct.  It closes a vacuity, it does not prove a stage. -/
theorem comOps_does_not_exclude_the_zero_channel :
    comOps (Com.embedU (BaseUCom.X 901) : BaseCom 901) = 1
      ∧ (∀ rho : DensityMat 901, c_eval (Com.embedU (BaseUCom.X 901) : BaseCom 901) rho = 0)
      ∧ ProgBandSeamOps offDeviceX [] [] 901 500 6 demoFit demoRho
          (progBandDist (Com.embedU (BaseUCom.X 901) : BaseCom 901) 500 6 demoFit demoRho) :=
  ⟨rfl, offDeviceX_channel_is_zero,
    ⟨by omega, demoRho_ne_zero, _, offDeviceX_lowers [] [], rfl, Nat.zero_lt_one⟩⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.progBandDist_congr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.twoXProgram_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.twoXProgram_comOps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.twoX_channel_is_the_identity
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.comOps_does_not_exclude_the_identity_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.offDeviceX_lowers
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.offDeviceX_channel_is_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps.comOps_does_not_exclude_the_zero_channel


/-! ## §9. ⚠ WHAT THIS MODULE DOES **NOT** CLOSE — corrected ledger

`IdealBandSeamOps` is still an OBLIGATION, not a theorem: nothing here discharges it for the shipped
program.  And, corrected against the audit:

* **the strengthening is NOT a strengthening at the subject term.**  `idealBandSeamOps_iff_idealBandSeam`
  (§5) proves the two seams coincide at `idealProgAt`.  The `comOps` field is proper only as a
  predicate on arbitrary programs (§6);
* **the previous headline was vacuous.**  `ideal_never_lowers_to_cskip` (§5) proves
  `idealBandSeamOps_excludes_the_cskip_channel`'s hypothesis unsatisfiable.  The honest content at
  the subject is `ideal_lowering_always_has_a_gate` (§4);
* **`0 < comOps` does not exclude a do-nothing channel.**  §8 exhibits an accepted `comOps = 2`
  channel equal to `c_eval Com.cskip`, and an accepted `comOps = 1` channel equal to the zero map.
  Only the `Com.cskip` spelling is excluded;
* the band-blindness measured as `PinnedSeam` §12 / C5e is untouched — a control-band obligation
  places no constraint on the target register's contents, `comOps` field or not;
* `demoRho` is nonzero but is not a trace-1 positive state — because `DensityMat` has no such
  constraint and the seam asks only `rho ≠ 0` (`PinnedSeam` §7).  The separations do not depend on
  it: `progBandSeamOps_excludes_the_cskip_channel` holds at EVERY `rho`, and
  `progBandSeam_holds_for_the_empty_program_at_every_legal_config` at every nonzero one.

What §4 genuinely buys, stated without inflation: the seam's channel witness for the shipped program
is now KNOWN to contain at least one `embedU`/`meas` leaf, unconditionally in `V`, `aenv`, `fuel` and
`D`, and that lowering is INHABITED (§4a).  That retires the `∃ c, … = some c` blindness
`PinnedSeam.lean:522-524` recorded — as a fact about the program rather than as an extra
hypothesis — and it retires nothing else.

⚠ ONE MORE HONEST NOTE ON THE PROOF'S REACH.  §4 attributes the count to ONE stage, the
`Circ.X (v "ctrl")` of stage (3).  It therefore proves `0 < comOps c`, not `1 ≪ comOps c`: it says
nothing about the modexp, the coherent QFT or the readout, any of which could lower to `Com.cskip`
without §4 noticing.  A stage-wise count is what `GadgetAntiVacuityArith`'s `seq_comOps` /
`forRange_comOps_sum` are for, and it is not attempted here.
-/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BandSeamOps
