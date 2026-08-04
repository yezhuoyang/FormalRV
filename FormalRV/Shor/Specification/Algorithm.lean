/-
  FormalRV.Shor.Specification.Algorithm
  ─────────────────────────────────────
  THE SPECIFICATION LAYER — what a run of an audited algorithm must achieve, stated without
  reference to any circuit, semantics, backend or paper.

  `ARCHITECTURE.md` §3, `.github/CODEOWNERS:22` and `scripts/check_layering.py`'s
  `FROZEN_LAYER_PREFIXES` have all declared `FormalRV/Shor/Specification/` as a frozen,
  out-of-band-approved path since Phase 0.  It did not exist, so two of the three protected
  paths were imaginary and R8 was defined over a partly-fictional surface.  This is that path.

  Imports `Mathlib.Data.Real.Basic` and NOTHING from `FormalRV`: the specification is meaningful
  before any implementation exists, which is the property plan B1.7 asks for and the only one
  that makes "spec-driven" mean anything.

  ## The anti-cheat idea in this file

  `REFACTOR_PLAN_SPEC_DRIVEN.md` B1.3 lists three anti-cheat mechanisms and observes that a
  digest alone is theater, because an agent can "weaken `Success`/`ShorPost`, or strengthen the
  precondition until it is unsatisfiable" while every guard stays green.

  That is not hypothetical.  It happened in this repo: the frozen vanilla capstone combined
  strict `BasicSetting` with `2N ≤ 2^bits`, which forces `2^bits = 2N` — so its precondition
  excluded every odd modulus, and therefore every modulus Shor is ever run on.  It sat in the
  default build, kernel-clean, with 41 `#print axioms` lines attesting nothing about it.
  (`Shor/ProgramAdapters/VanillaRelaxed.strict_hyps_exclude_odd` proves the exclusion.)

  **So `RunSpec` carries its own non-vacuity as a FIELD.**  You cannot construct a specification
  in this layer without exhibiting an admissible configuration and a witness that the
  postcondition is achievable there.  An unsatisfiable precondition is not a weak spec here — it
  is not a spec at all, because the structure cannot be built.  That converts the failure mode
  from "green build, vacuous claim" into "does not compile".

  A digest cannot do this, an axiom check cannot do this, and CODEOWNERS cannot do this: all
  three are satisfied by a vacuous theorem.  A required witness field is not.
-/
import Mathlib.Data.Real.Basic

namespace FormalRV.Shor.Specification

universe u

/-! ## §1. What a run must achieve -/

/-- **`RunSpec Cfg`** — the specification of one run of an algorithm, over an abstract
configuration type.

* `Pre`  — which configurations the claim covers;
* `Post` — what the run's denoted figure of merit must satisfy (a success probability, a
  resource total, a good-mass floor — the layer does not care which);
* `admissible` / `achievable` — the **non-vacuity witnesses**, required to build the structure.

`Cfg` is a parameter, and `Post` takes the figure of merit as a plain `ℝ`, so this serves
order finding (`≥ κ/(log₂N)⁴`), Ekerå–Håstad (`≥ 1/8` good pairs) and a resource claim
(`≤ budget`) without change — plan B1.1's requirement that the family design be coset- and
EH-aware from the start. -/
structure RunSpec (Cfg : Type u) where
  /-- Admissible configurations. -/
  Pre : Cfg → Prop
  /-- What the run must achieve at an admissible configuration. -/
  Post : Cfg → ℝ → Prop
  /-- **Non-vacuity, part 1: an admissible configuration exists.**  Required, so a precondition
  cannot be strengthened until it is unsatisfiable — the B1.3 cheat — without failing to
  elaborate. -/
  admissible : ∃ c, Pre c
  /-- **Non-vacuity, part 2: the postcondition is achievable somewhere.**  Required, so `Post`
  cannot be strengthened to `False`.  Note this is deliberately weak (one configuration, one
  value): it is a floor against vacuity, not a proof of the algorithm. -/
  achievable : ∃ c, Pre c ∧ ∃ x : ℝ, Post c x

/-- A specification whose precondition excludes everything cannot be built.  Recorded as a
theorem so the guarantee is machine-checked rather than a claim about the structure. -/
theorem RunSpec.pre_satisfiable {Cfg : Type u} (S : RunSpec Cfg) : ∃ c, S.Pre c := S.admissible

/-- Nor can one whose postcondition is unachievable. -/
theorem RunSpec.post_satisfiable {Cfg : Type u} (S : RunSpec Cfg) :
    ∃ c, S.Pre c ∧ ∃ x : ℝ, S.Post c x := S.achievable

/-- **`Implements`** — a denotation `d` meets the specification: at every admissible
configuration the run denotes a value, and that value satisfies the postcondition.

`d` is `Cfg → Option ℝ` rather than `Cfg → ℝ` because a program-level denotation is PARTIAL: a
program that is not the audited algorithm must denote nothing, and `Implements` says the audited
one is in the domain. -/
def Implements {Cfg : Type u} (S : RunSpec Cfg) (d : Cfg → Option ℝ) : Prop :=
  ∀ c, S.Pre c → ∃ x, d c = some x ∧ S.Post c x

/-- Meeting a specification is not vacuous: it produces an actual value at an actual
configuration.  The consequence of `admissible` being a field. -/
theorem Implements.witness {Cfg : Type u} {S : RunSpec Cfg} {d : Cfg → Option ℝ}
    (h : Implements S d) : ∃ c x, d c = some x ∧ S.Post c x := by
  obtain ⟨c, hc⟩ := S.admissible
  obtain ⟨x, hx, hpost⟩ := h c hc
  exact ⟨c, x, hx, hpost⟩

/-- Strengthening the postcondition refines the specification, provided the strengthened form is
still achievable — which the new `RunSpec` must itself witness. -/
def RunSpec.Refines {Cfg : Type u} (strong weak : RunSpec Cfg) : Prop :=
  (∀ c, weak.Pre c → strong.Pre c) ∧ (∀ c x, strong.Post c x → weak.Post c x)

theorem Implements.of_refines {Cfg : Type u} {strong weak : RunSpec Cfg} {d : Cfg → Option ℝ}
    (hr : strong.Refines weak) (h : Implements strong d) : Implements weak d := by
  intro c hc
  obtain ⟨x, hx, hpost⟩ := h c (hr.1 c hc)
  exact ⟨x, hx, hr.2 c x hpost⟩

/-! ## §2. The claim manifest (plan B1.3)

The manifest binds a reported claim to an EXACT algorithm.  `claims.yaml` carries the same
fields as prose for cross-validation (`REFACTOR_PLAN_SPEC_DRIVEN.md` C5); this is the in-Lean
side, so the binding is checked by the compiler rather than by a reader. -/

/-- **`AlgorithmManifest Cfg`** — the frozen identity of one audited algorithm.

Field-for-field the plan's B1.3 structure, plus the specification itself: a manifest that names
a program without naming what the program must achieve pins syntax and not meaning, which is the
"identical AST bytes, redefined semantics" hole B1.3 warns about. -/
structure AlgorithmManifest (Cfg : Type u) where
  /-- Stable identifier, matching the `program_id` column of `claims.yaml`. -/
  programId : String
  /-- Manifest revision. -/
  version : Nat
  /-- Structural digest of the frozen parametric program term. -/
  astDigest : Nat
  /-- Version of the syntax the program is written in. -/
  syntaxVersion : String
  /-- Version of the semantics the program is read under. -/
  semanticsVersion : String
  /-- Identifier of the specification, matching `claims.yaml`. -/
  specificationId : String
  /-- The operation signature the program is built from. -/
  operationSignature : String
  /-- **The specification itself** — and therefore, transitively, its non-vacuity witnesses. -/
  spec : RunSpec Cfg

/-- **`ManifestHolds`** — the manifest's claim, in full: the declared denotation meets the
declared specification.

This is what a paper row in `claims.yaml` asserts, and what a capstone must discharge. -/
def ManifestHolds {Cfg : Type u} (M : AlgorithmManifest Cfg) (d : Cfg → Option ℝ) : Prop :=
  Implements M.spec d

/-- A manifest that holds is non-vacuous by construction — there is a configuration at which the
denotation produces a value meeting the postcondition.  No separate audit step is needed to rule
out the vacuous case, because `RunSpec` could not have been built without the witness. -/
theorem ManifestHolds.witness {Cfg : Type u} {M : AlgorithmManifest Cfg} {d : Cfg → Option ℝ}
    (h : ManifestHolds M d) : ∃ c x, d c = some x ∧ M.spec.Post c x :=
  Implements.witness h

end FormalRV.Shor.Specification
