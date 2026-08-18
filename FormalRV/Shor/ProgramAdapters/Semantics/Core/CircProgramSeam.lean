/-
  FormalRV.Shor.ProgramAdapters.CircProgramSeam
  ─────────────────────────────────────────────
  ★★★★★ M5 — THE PROGRAM↔SEMANTICS SEAM, PAPER-AGNOSTIC.

  ## What this module is for

  The refactor's architecture keeps the PARAMETRIC PROGRAM and the SEMANTIC PROOF as separate
  artifacts, joined by ONE equality rather than fused.  This module is that joint, and it mentions no
  paper: it is about a `Circ`, its lowering to `BaseCom`, and the outcome distribution the lowered
  channel induces on a control register.

  A capstone is then transported along `ProgramSeam.realizes` — `seam.realizes ▸ <capstone>` — so the
  semantic result is never restated, re-derived or weakened at the program layer.

  ## Why it is HERE and not in a paper's folder

  It was written inside `GE2021/Seam/EndToEnd.lean`, where every definition and all four anti-vacuity
  theorems are already paper-agnostic (only a docstring mentioned GE2021).  Gidney2025 needs the same
  seam.  Promoting rather than copying follows M1's precedent, where `Weld` moved to
  `ProgramAdapters/CircEGateWeld.lean` and the paper module became an `export` shim with its consumers
  textually unchanged.

  ⇒ ONE seam definition repo-wide.  Each paper supplies only its own TRANSPORT — the part that
  actually mentions its capstone.

  ## The two fields, and why both

  * `lowers` — `Circ.toBaseCom` is `Option`-valued and `.getD Com.cskip` turns `none` into the
    IDENTITY channel.  Without this field a transport's conclusions would be about `cskip`.
    `lowers_is_load_bearing` exhibits `Circ.ctrl _ (Circ.H _)`: `comReady = true`,
    `toBaseCom = none`.  So the obligation cannot be discharged by inspecting `comReady`.
  * `realizes` — the program's distribution IS the circuit-side reference distribution.

  Anti-vacuity is proved both ways: `programSeam_satisfiable` (a hypothesis nobody can satisfy makes a
  transport empty, and `#verify_clean` cannot see that) and `comReady_does_not_imply_lowers` (a
  hypothesis everybody satisfies would mean the seam asserts nothing).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.MeasuredQPE
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircProgramSeam

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Shor.MeasuredQPE (partialMeasDensity)

set_option autoImplicit false

/-! ## §1. The program's outcome distribution -/

/-- **The frozen program's control-register outcome distribution**, via the density channel.

⚠ `.getD Com.cskip` is deliberate and is exactly why `ProgramSeam.lowers` exists: `toBaseCom` is
`Option`-valued, and a `none` silently becomes `Com.cskip`.  Never use this without the `isSome`
field. -/
noncomputable def progOutcomeDist (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (dim kctrl : Nat) (rho : DensityMat dim) : Fin (2 ^ kctrl) → ℝ :=
  fun x => partialMeasDensity (2 ^ kctrl) x.val
    (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho)

/-! ## §2. ★★★ THE SEAM OBLIGATION — two fields, and that is the entire remaining gap -/

/-- **`ProgramSeam`** — the frozen program realises the circuit-side outcome distribution.

Category-pure: one structure, only the facts that relate the two layers, nothing about any paper's
parameters. -/
structure ProgramSeam (prog : Circ) (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ) : Prop where
  /-- The program LOWERS — the obligation `toBaseCom!` needs and `comReady` cannot supply. -/
  lowers : (prog.toBaseCom aenv dim env 0).isSome = true
  /-- The program's outcome distribution IS the reference distribution. -/
  realizes : progOutcomeDist prog env aenv dim kctrl rho = Pref

/-! ## §3. ★★★ THE TRANSPORT PRIMITIVE

A paper's transport is `seam.realizes ▸ <its capstone>`.  This is that rewrite, named, so no paper
re-derives it. -/

/-- **The seam changes the object and nothing else.**  Under `ProgramSeam`, the program's
distribution and the circuit's are the same function, so no transported conjunct is weaker than the
corresponding circuit-side conjunct. -/
theorem seam_is_object_swap_only (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (dim kctrl : Nat) (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ)
    (pseam : ProgramSeam prog env aenv dim kctrl rho Pref) :
    progOutcomeDist prog env aenv dim kctrl rho = Pref := pseam.realizes

/-! ## §4. ANTI-VACUITY — the seam is not a disguised `False`, and it is not free -/

/-- **`ProgramSeam` is SATISFIABLE** — at the reference distribution the program actually induces.
So a transport is not vacuously quantified. -/
theorem programSeam_satisfiable (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (dim kctrl : Nat) (rho : DensityMat dim)
    (hlow : (prog.toBaseCom aenv dim env 0).isSome = true) :
    ProgramSeam prog env aenv dim kctrl rho (progOutcomeDist prog env aenv dim kctrl rho) :=
  ⟨hlow, rfl⟩

/-- **★ …and the `lowers` field is LOAD-BEARING, not bookkeeping.**  `Circ.ctrl _ (Circ.H _)` has
`comReady = true` and `toBaseCom = none`, so `toBaseCom!` silently returns `Com.cskip`: without
`lowers`, a transport's conclusions would be about the identity channel. -/
theorem lowers_is_load_bearing (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    ((Circ.ctrl (.lit 0) (Circ.H (.lit 1))).toBaseCom aenv dim env 0).isSome = false
      ∧ (Circ.ctrl (.lit 0) (Circ.H (.lit 1))).comReady = true :=
  ⟨rfl, rfl⟩

/-- **★ `comReady` does not imply `lowers`, as an existential.**

⚠ Named carefully.  This says nothing about any SHIPPED program: establishing whether a particular
program lowers is a separate check, and genuinely open work rather than a formality.  What is proved
is only that the implication `comReady → isSome` fails in general, so `lowers` cannot be discharged
by inspecting `comReady`. -/
theorem comReady_does_not_imply_lowers :
    ∃ c : Circ, c.comReady = true
      ∧ ∀ (dim : Nat) (aenv : ArrEnv) (env : VarEnv),
          (c.toBaseCom aenv dim env 0).isSome = false :=
  ⟨Circ.ctrl (.lit 0) (Circ.H (.lit 1)), rfl, fun _ _ _ => rfl⟩

/-! ## §5. ★★★★★ THE DENSITY-LEVEL SEAM — for capstones whose observable is not a marginal

`ProgramSeam` (§2) matches a capstone stated as a control-register outcome DISTRIBUTION
(`Fin (2^kctrl) → ℝ`).  That is GE2021's shape.  It is NOT the only shape.

Gidney2025's capstone concludes a **success-mass lower bound**, and that mass is a DENSITY-DIAGONAL
OBSERVABLE: `ourWeldedTauSuccessMassDensity … rho balancedJ` sums `(rho i i).re` over the outcome
fibres of `ehRawPairVal`, and `ourWeldedTauSuccessMass_eq_density`
(`Capstone/Density/MeasuredDensityWeld.lean`) equates the coherent-state mass to that functional read
on `c_eval`'s output.  Forcing it through a `Fin (2^kctrl) → ℝ` marginal would misstate it.

★ So the seam is the SAME two fields one level lower: the program lowers, and its lowered channel
produces the reference OUTPUT DENSITY.  Everything above it then transports for free, because a bound
on a functional of a density is preserved by rewriting the density.

★★ AND THE TRANSPORT IS OBSERVABLE-GENERIC.  `seam_transports_observable` takes an ARBITRARY
`F : DensityMat dim → ℝ`, so no paper needs its own transport lemma — it instantiates `F` at its own
observable.  That is what keeps the program layer from restating any semantic content. -/

/-- **`ProgramDensitySeam`** — the frozen program's lowered channel produces the reference output
density.  Same two obligations as `ProgramSeam`, at the density level. -/
structure ProgramDensitySeam (prog : Circ) (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (rho0 rhoRef : DensityMat dim) : Prop where
  /-- The program LOWERS — without this, `.getD Com.cskip` makes the channel the IDENTITY. -/
  lowers : (prog.toBaseCom aenv dim env 0).isSome = true
  /-- The program's output density IS the reference density. -/
  realizes :
    BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0 = rhoRef

/-- **★★★★★ THE TRANSPORT PRIMITIVE, OBSERVABLE-GENERIC.**  A lower bound on ANY real-valued
functional of the reference density holds of the PROGRAM's own output density.

The proof is `seam.realizes ▸ h` — the capstone is not restated, re-derived or weakened, only
transported along one equality.  Instantiate `F` at the paper's observable. -/
theorem seam_transports_observable {dim : Nat} (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (rho0 rhoRef : DensityMat dim) (F : DensityMat dim → ℝ) (bound : ℝ)
    (seam : ProgramDensitySeam prog env aenv dim rho0 rhoRef)
    (h : bound ≤ F rhoRef) :
    bound ≤ F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) := by
  rw [seam.realizes]; exact h

/-- ★★ …and the same for an EQUALITY of observables, which is what a value-level weld transports. -/
theorem seam_transports_value {dim : Nat} (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (rho0 rhoRef : DensityMat dim) (F : DensityMat dim → ℝ) (v : ℝ)
    (seam : ProgramDensitySeam prog env aenv dim rho0 rhoRef)
    (h : F rhoRef = v) :
    F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) = v := by
  rw [seam.realizes]; exact h

/-- **The density seam changes the object and nothing else.** -/
theorem densitySeam_is_object_swap_only (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (rho0 rhoRef : DensityMat dim)
    (seam : ProgramDensitySeam prog env aenv dim rho0 rhoRef) :
    BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0 = rhoRef :=
  seam.realizes

/-- **`ProgramDensitySeam` is SATISFIABLE** — at the density the program actually produces.  So a
transport along it is not vacuously quantified. -/
theorem programDensitySeam_satisfiable (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (rho0 : DensityMat dim)
    (hlow : (prog.toBaseCom aenv dim env 0).isSome = true) :
    ProgramDensitySeam prog env aenv dim rho0
      (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) :=
  ⟨hlow, rfl⟩

/-- ★★★ …and `lowers` is load-bearing HERE TOO: the same `Circ.ctrl _ (Circ.H _)` witness has
`comReady = true` and `toBaseCom = none`, so without the field the transported bound would be about
`Com.cskip` — the identity channel — rather than the program. -/
theorem density_lowers_is_load_bearing (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    ((Circ.ctrl (.lit 0) (Circ.H (.lit 1))).toBaseCom aenv dim env 0).isSome = false
      ∧ (Circ.ctrl (.lit 0) (Circ.H (.lit 1))).comReady = true :=
  ⟨rfl, rfl⟩

/-- ★★★★ **THE TWO SEAMS AGREE WHERE THEY OVERLAP.**  A density seam implies the distribution seam
for the marginal that distribution is read from — so a paper that has the stronger (density) seam gets
the weaker (marginal) one for free, and the two abstractions are not rival vocabularies. -/
theorem densitySeam_gives_outcomeSeam (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (dim kctrl : Nat) (rho0 rhoRef : DensityMat dim)
    (seam : ProgramDensitySeam prog env aenv dim rho0 rhoRef) :
    ProgramSeam prog env aenv dim kctrl rho0
      (fun x => partialMeasDensity (2 ^ kctrl) x.val rhoRef) :=
  ⟨seam.lowers, by
    funext x
    simp only [progOutcomeDist]
    rw [seam.realizes]⟩

/-! ## §6. ★★★★★ THE COMPOSITION PRIMITIVE — bridge + capstone + seam, in one step

A paper's end-to-end transport has exactly three ingredients:

  1. a **capstone**   `bound ≤ massCoherent`            — the semantic result, on its own object;
  2. a **bridge**     `massCoherent = F rhoRef`         — its observable read on a density
                                                          (Gidney2025: `ourWeldedTauSuccessMass_eq_density`);
  3. a **seam**       program's channel output `= rhoRef`.

★★★★★ AND NONE OF THE THREE MENTIONS A PAPER once they are named.  So the composition is proved ONCE,
here, and each paper instantiates it — rather than restating its capstone's thirty-odd binders inside a
program-layer theorem, which is how the two layers get fused by accident.

`mass_transports_to_program` is that composition.  Its proof is two rewrites: swap the density along
the seam, swap the observable back along the bridge.  The capstone is used, never re-derived. -/

/-- **★★★★★ THE END-TO-END TRANSPORT.**  A capstone bound on a paper's own coherent-state observable
becomes a bound on the FROZEN PROGRAM's own output density — given the paper's density bridge and the
seam.

★ Instantiation for Gidney2025 (`Audit/Gidney2025/Capstone/`):
  `massCoherent := ourWeldedTauSuccessMass dim eBase ell m d tau (ourWeldedUniformState_clean …) balancedJ`
  `F            := fun ρ => ourWeldedTauSuccessMassDensity dim eBase ell m d tau ρ balancedJ`
  `hbridge      := ourWeldedTauSuccessMass_eq_density …`
  `hcap         := ourEH_end_to_end_clean_final ….1`
  `rho0         := pureDensity (ourInputPrep eBase scratch nx ny dim amp W seedIn)`
  `rhoRef       := c_eval (ourCoherentDensityCircuit …) rho0`
so the only thing left for that paper is the SEAM ITSELF — which is the honest remaining gap, not a
proof obligation this module can discharge. -/
theorem mass_transports_to_program {dim : Nat} (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (rho0 rhoRef : DensityMat dim) (F : DensityMat dim → ℝ)
    (massCoherent bound : ℝ)
    (hbridge : massCoherent = F rhoRef)
    (hcap : bound ≤ massCoherent)
    (seam : ProgramDensitySeam prog env aenv dim rho0 rhoRef) :
    bound ≤ F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) := by
  rw [seam.realizes, ← hbridge]
  exact hcap

/-- ★★★ …and the same composition for a capstone whose conclusion is a CONJUNCTION of the mass bound
with paper-side arithmetic (Gidney2025's is `mass ∧ RSA factoring identities`).  The arithmetic half is
carried across untouched — it does not mention the density at all. -/
theorem mass_and_arith_transports_to_program {dim : Nat} (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (rho0 rhoRef : DensityMat dim) (F : DensityMat dim → ℝ)
    (massCoherent bound : ℝ) (Arith : Prop)
    (hbridge : massCoherent = F rhoRef)
    (hcap : bound ≤ massCoherent ∧ Arith)
    (seam : ProgramDensitySeam prog env aenv dim rho0 rhoRef) :
    bound ≤ F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) ∧ Arith :=
  ⟨mass_transports_to_program prog env aenv rho0 rhoRef F massCoherent bound hbridge hcap.1 seam,
   hcap.2⟩

/-- ★★★★ **THE COMPOSITION IS NOT VACUOUS.**  All three ingredients are simultaneously satisfiable:
take the program's own output density as the reference, the identity observable, and any bound the
capstone gives.  So `mass_transports_to_program` is not an empty implication.

⚠ This does NOT say any particular program satisfies the seam — that is the open work.  It says the
COMPOSITION is sound and inhabitable, which is what a transport primitive must be. -/
theorem composition_satisfiable {dim : Nat} (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (rho0 : DensityMat dim) (F : DensityMat dim → ℝ) (bound : ℝ)
    (hlow : (prog.toBaseCom aenv dim env 0).isSome = true)
    (hcap : bound ≤ F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0)) :
    bound ≤ F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) :=
  mass_transports_to_program prog env aenv rho0
    (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) F
    (F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0)) bound
    rfl hcap (programDensitySeam_satisfiable prog env aenv dim rho0 hlow)

/-- ★★★★★ **AND THE SEAM IS THE ONLY REMAINING INPUT.**  Stated as an explicit implication so the
boundary is unmistakable: given a paper's bridge and capstone, the program-side result follows from the
seam ALONE.  Everything else is discharged.

⇒ For Gidney2025 the end-to-end program statement is one `ProgramDensitySeam` away — and that seam is a
statement about the frozen program's lowering, not about its semantics. -/
theorem seam_is_the_only_remaining_input {dim : Nat} (prog : Circ) (env : VarEnv) (aenv : ArrEnv)
    (rho0 rhoRef : DensityMat dim) (F : DensityMat dim → ℝ)
    (massCoherent bound : ℝ)
    (hbridge : massCoherent = F rhoRef)
    (hcap : bound ≤ massCoherent) :
    ProgramDensitySeam prog env aenv dim rho0 rhoRef →
      bound ≤ F (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) rho0) :=
  fun seam => mass_transports_to_program prog env aenv rho0 rhoRef F massCoherent bound
    hbridge hcap seam

/-! ## §7. ★★★★★ WHY `lowers` IS NOT FREE FOR A CALL-BASED PROGRAM — the named obstruction

§6 reduced a paper's end-to-end program statement to ONE input: the seam.  The seam's `realizes` field
is a semantic obligation, but its `lowers` field looks like bookkeeping — `toBaseCom` either succeeds or
it does not.  It is not bookkeeping, and this section says exactly why, so nobody spends a session on
the obvious route.

## The compositional route EXISTS, and it rejects calls

`CircBaseComBridge` already supplies the right shape:

    lowerReady : Circ → Bool                          -- structural, per constructor
    lowerReady_sound : lowerReady c = true → (c.toBaseCom aenv dim env off).isSome = true

so `lowers` is discharged by a STRUCTURAL check rather than by evaluating the program.  That is the
route to want, because the kernel cannot instantiate these gadgets at all: `decide` on
`Circ.instantiate … (call "gLoop1" …)` overflows the Windows stack at the SMALLEST valid
configuration, which is why the frozen program carries `#guard`s (compiled `evalExpr`) and not
`decide`s.

★★★★★ BUT `lowerReady (.call _ _) = false` (`CircBaseComBridge.lean:391`).  A `Circ.call` is an opaque
name; the predicate cannot see the callee's body, so it refuses.  And EVERY direct gadget in the
Gidney-2025 program is built from `gc = Circ.call` — `gOnePrime` is six `gc`s, `gApproxModexp` is a
`forRange` over `gOnePrime`, `gShor` is a `seq` of those.

⇒ `lowerReady` REJECTS the frozen program, and `lowerReady_sound` therefore says nothing about it.  The
theorems below pin that, so the obstruction is a fact rather than a discovery someone re-makes.

## The shape of the fix (not built here)

An environment-relative predicate: `lowerReadyEnv gadgets c`, where the `.call name args` arm looks the
gadget up and checks ITS body, with the recursion well-founded on the call graph (which is acyclic —
the frozen program's gadget list is topologically ordered).  That keeps the check STRUCTURAL, so it
never instantiates, while seeing through the one constructor that currently blocks it.

⚠ Recorded honestly: this is the same open item GE2021 carries.  Its own note says whether
`ge2021FullShorInst` lowers "is a separate `by decide` nobody has run" — and by the argument above that
`decide` would not terminate either.  Both papers sit against ONE obstruction, not two. -/

/-- ★★★★★ **`lowerReady` REFUSES EVERY CALL.**  The predicate is structural and a `Circ.call` is an
opaque name, so it cannot see the callee's body. -/
theorem lowerReady_call_false (name : String) (args : List GExpr) :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.call name args MapExpr.idM) = false := rfl

/-- ★★★★ …and a refusal POISONS ANY SEQUENCE containing it, since the `seq` arm is a conjunction.  So a
program with even one un-inlined gadget call is rejected wholesale. -/
theorem lowerReady_seq_call_false (name : String) (args : List GExpr) (c : Circ) :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady
      (Circ.seq (Circ.call name args MapExpr.idM) c) = false := by
  simp [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady]

/-- ★★★ …and likewise under a loop, which is how the frozen program wraps its per-prime body. -/
theorem lowerReady_forRange_call_false (v : String) (lo hi : GExpr)
    (name : String) (args : List GExpr) :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady
      (Circ.forRange v lo hi (Circ.call name args MapExpr.idM)) = false := rfl

/-- ★★★★★ **SO THE COMPOSITIONAL ROUTE CANNOT DISCHARGE `lowers` FOR A CALL-BASED PROGRAM**, stated as
the implication that fails: `lowerReady_sound` is vacuous exactly where the frozen programs live.

★ This does NOT say such a program fails to lower — `toBaseCom` may well succeed on it.  It says the
EXISTING sufficient condition is unavailable, so the seam's `lowers` field needs either an
environment-relative predicate or an evaluation the kernel cannot perform. -/
theorem lowerReady_sound_is_vacuous_on_calls (name : String) (args : List GExpr) :
    ¬ (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady (Circ.call name args MapExpr.idM) = true) := by
  simp [lowerReady_call_false]

/-- ★★★★ **AND THE PREDICATE IS NOT MERELY CONSERVATIVE ABOUT CALLS — it is right to be, for the
general `ctrl`.**  The `ctrl` arm defers to `ctrlRz`, and `Circ.ctrl _ (Circ.H _)` is the standing
witness that `comReady` is unsound.  So the fix must see through `call` WITHOUT weakening `ctrl`: an
environment-relative predicate whose `ctrl` arm is unchanged. -/
theorem ctrl_arm_must_stay_strict :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady
      (Circ.ctrl (.lit 0) (Circ.H (.lit 1))) = false := rfl

/-! ## §8. ★★★★★ THE SEAM TARGETS THE *INSTANTIATED* PROGRAM — proved, not assumed

§7 showed the compositional predicate `lowerReady` refuses `.call`.  That could have been mere
conservatism.  It is not: **`toBaseCom` ITSELF refuses** (`Shor/Program/GateLangLower.lean:148`,
`| .call _ _, _, _ => none`).  A `Circ.call` is an opaque name with no `BaseCom` body, and the lowering
refuses rather than emitting nothing — the same deliberate choice `.prim` gets at `:151`.

⇒ For a program built from `gc = Circ.call` — which is every direct Gidney-2025 gadget — the seam's
`lowers` field is not merely hard to prove, it is **FALSE**.  `ProgramDensitySeam` is therefore
UNSATISFIABLE at the raw program, and §6's transport says nothing about it.

★★★★★ THE CONSEQUENCE FOR THE ARCHITECTURE, and it is a correction to where I had aimed:

    the seam must be stated at `Circ.instantiate envD aenv fuel env prog`, NOT at `prog`.

That is the object the `#guard`s already evaluate, and it is the object whose `toBaseCom` can succeed.
It is also the object the kernel cannot build — `decide` on an instantiated `gLoop1` overflows the
stack — so the route is an ENVIRONMENT-RELATIVE certificate:

    lowerReadyEnv (lookup : String → Option Circ) (fuel : Nat) : Circ → Bool

whose `.call` arm looks the gadget up and recurses on its body, with soundness

    lowerReadyEnv lookup fuel c = true → (Circ.instantiate … c).toBaseCom … |>.isSome = true

so the certificate is checked STRUCTURALLY on the un-inlined program while the CONCLUSION is about the
inlined one.  That is the increment; it needs an induction over `instantiate`'s fuel recursion and is
scoped here rather than half-built.

⚠ AND THE SAME CORRECTION APPLIES TO GE2021.  Its note says whether `ge2021FullShorInst` lowers is "a
separate `by decide` nobody has run"; by the theorems below that `decide` would return FALSE if the
program is call-based, and would not terminate if it is instantiated first.  One obstruction, both
papers. -/

/-- ★★★★★ **`toBaseCom` REFUSES A CALL.**  Not the predicate being conservative — the lowering itself. -/
theorem toBaseCom_call_none (name : String) (args : List GExpr)
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) :
    (Circ.call name args MapExpr.idM).toBaseCom aenv dim env off = none := rfl

/-- ★★★★ …so a raw call does not lower. -/
theorem call_does_not_lower (name : String) (args : List GExpr)
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) :
    ((Circ.call name args MapExpr.idM).toBaseCom aenv dim env off).isSome = false := rfl

/-- ★★★★★ **HENCE NO SEAM EXISTS AT A RAW CALL-BASED PROGRAM.**  `ProgramDensitySeam`'s `lowers` field
is unsatisfiable there, so §6's transport is not merely unproven for such a program — it is
inapplicable.  This is why the seam must be stated at the instantiated object. -/
theorem no_densitySeam_at_raw_call (name : String) (args : List GExpr)
    (env : VarEnv) (aenv : ArrEnv) (dim : Nat) (rho0 rhoRef : DensityMat dim) :
    ¬ ProgramDensitySeam (Circ.call name args MapExpr.idM) env aenv dim rho0 rhoRef := by
  intro seam
  have h := seam.lowers
  rw [call_does_not_lower name args aenv dim env 0] at h
  exact Bool.false_ne_true h

/-- ★★★★ …and the same for the marginal seam, so neither vocabulary escapes the obstruction. -/
theorem no_programSeam_at_raw_call (name : String) (args : List GExpr)
    (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat) (rho : DensityMat dim)
    (Pref : Fin (2 ^ kctrl) → ℝ) :
    ¬ ProgramSeam (Circ.call name args MapExpr.idM) env aenv dim kctrl rho Pref := by
  intro seam
  have h := seam.lowers
  rw [call_does_not_lower name args aenv dim env 0] at h
  exact Bool.false_ne_true h

/-- ★★★ **AND THE OBSTRUCTION IS EXACTLY THE TWO OPAQUE CONSTRUCTORS**, not a general defect of the
lowering: `.call` and `.prim` are the only arms that refuse outright.  Everything a gadget BODY is
made of lowers, which is why the environment-relative route is expected to work.

★ WAS THREE, and the third was `.inv`.  It is gone — reversal now rides on a call's NAME — so the
obstruction shrank by a constructor without anything being proved: a reversed call refuses for the
SAME reason a forward one does, and is discharged by the SAME inlining. -/
theorem opaque_constructors_are_the_obstruction (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) (name : String) (args : List GExpr) :
    ((Circ.call name args MapExpr.idM).toBaseCom aenv dim env off).isSome = false
    ∧ ((Circ.callRev name args MapExpr.idM).toBaseCom aenv dim env off).isSome = false
    ∧ ((Circ.prim name args).toBaseCom aenv dim env off).isSome = false :=
  ⟨rfl, rfl, rfl⟩

end FormalRV.Shor.ProgramAdapters.CircProgramSeam

#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.seam_is_object_swap_only
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.programSeam_satisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.lowers_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.comReady_does_not_imply_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.seam_transports_observable
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.seam_transports_value
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.densitySeam_is_object_swap_only
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.programDensitySeam_satisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.density_lowers_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.densitySeam_gives_outcomeSeam
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.mass_transports_to_program
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.mass_and_arith_transports_to_program
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.composition_satisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.seam_is_the_only_remaining_input
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.lowerReady_call_false
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.lowerReady_seq_call_false
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.lowerReady_forRange_call_false
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.lowerReady_sound_is_vacuous_on_calls
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.ctrl_arm_must_stay_strict
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.toBaseCom_call_none
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.call_does_not_lower
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.no_densitySeam_at_raw_call
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.no_programSeam_at_raw_call
#verify_clean FormalRV.Shor.ProgramAdapters.CircProgramSeam.opaque_constructors_are_the_obstruction
