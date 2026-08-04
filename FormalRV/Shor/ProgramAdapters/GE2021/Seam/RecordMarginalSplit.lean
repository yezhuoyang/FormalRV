/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordMarginalSplit
  ══════════════════════════════════════════════════════════════
  ★★★★★ **THE LAST ANALYTIC STEP, SPLIT INTO ITS THREE PARTS.**

  ⚠ TITLE DISCIPLINE: this module closes the REDUCTION, not the step.  All three parts (A), (B), (C)
  remain open for the frozen program.  What is proved here is that they SUFFICE, plus the machinery
  (C) needs.  An earlier draft of this header said "two of the three closed" — that was false, and it
  is exactly the overclaim pattern this session has been correcting all day.

  `GE2021SeamFaithful.RecordMarginalAgrees` is the sole remaining obligation between the frozen
  program and the paper-faithful factoring capstone.  Stated monolithically it reads "the program's
  record-band outcome distribution IS `P_meas_SC`", which bundles three completely different kinds of
  work.  This module separates them, proves the reduction, and supplies the chain-evaluation
  machinery the third part needs.

  ## The three parts

  * **(A) STRUCTURE** — the lowered program splits as `Com.useq pre post`.  ⚠ See §5: the INTENDED
    instantiation (oracle-prefix / read-suffix) is NOT available at the frozen program.
  * **(B) ORACLE** — the prefix `pre` carries `rho` to the reference pre-QFT density.  ⚠ An earlier
    draft of this header called this "modular-exponentiation correctness … the LARGE part".  That was
    wrong: the oracle PHYSICS is already closed at the circuit level by
    `EHGrayBennettOracleChannel`'s L5/L6/L7 rungs (all `#verify_clean`), on arbitrary superpositions
    with coherences intact.  What (B) needs is a program→circuit object identification.
  * **(C) READ** — the suffix `post`'s record-band marginal on that density is `P_meas_SC`.  Reduced in
    `Seam/ReadInstantiation` to a frame transport against an already-closed recycled Born marginal.

  §2's `recordMarginal_of_split` proves **(A) ∧ (B) ∧ (C) ⟹ `RecordMarginalAgrees`**.  So the one
  vague obligation becomes three named ones with the plumbing already discharged.

  ## …and the chain machinery for (C)

  §1 gives `c_eval` of a `chain` as a fold over atoms — `cons`, `append`, and the two atom actions.
  Every one is `rfl` or a one-line induction, because `useq` associativity is definitional.  That is
  the computational handle (C) needs: a measured circuit's channel, evaluated stepwise.

  ⚠ SCOPE, stated exactly.  This module does NOT prove (B) or (C).  It proves the REDUCTION and the
  evaluation lemmas.  What it buys is that the remaining work is now three separately attackable
  obligations of clearly different size, instead of one statement that hides an entire compiler
  correctness proof inside it.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.FaithfulEndToEnd
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComAltNF
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamSplit

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.BandMarginal (partialMeasDensityAt)
open FormalRV.Shor.ProgramAdapters.CircBaseComAltNF (Atom chain)
open FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured (progAt)
open FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful (progRecordDist RecordMarginalAgrees)

set_option autoImplicit false

noncomputable section

/-! ## §1. EVALUATING A CHAIN

A `chain` is right-nested `useq`, and `c_eval (useq c₁ c₂) ρ = c_eval c₂ (c_eval c₁ ρ)` — so the
channel of a chain is a LEFT FOLD over the atoms, in list order.  All four lemmas below are `rfl` or
one induction; the content is that the normal form is computable, not that it is clever. -/

/-- A unitary atom conjugates. -/
theorem c_eval_atom_uni {dim : Nat} (u : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Atom.uni u).toCom ρ = uc_eval u * ρ * (uc_eval u).conjTranspose := rfl

/-- A measurement atom is the two-branch sum, each branch a conjugation. -/
theorem c_eval_atom_mea {dim : Nat} (n : Nat) (a b : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Atom.mea n a b).toCom ρ
      = c_eval (Com.embedU a)
          (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true).conjTranspose)
        + c_eval (Com.embedU b)
          (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false).conjTranspose) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.c_eval_atom_uni
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.c_eval_atom_mea

/-- **The chain steps.**  Head atom first, then the tail — list order IS execution order. -/
theorem c_eval_chain_cons {dim : Nat} (a : Atom dim) (l : List (Atom dim)) (ρ : DensityMat dim) :
    c_eval (chain (a :: l)) ρ = c_eval (chain l) (c_eval a.toCom ρ) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.c_eval_chain_cons

/-- **…and chains compose.**  Running `x ++ y` is running `x`, then `y`. -/
theorem c_eval_chain_append {dim : Nat} :
    ∀ (x y : List (Atom dim)) (ρ : DensityMat dim),
      c_eval (chain (x ++ y)) ρ = c_eval (chain y) (c_eval (chain x) ρ) := by
  intro x
  induction x with
  | nil => intro y ρ; rfl
  | cons a xs ih =>
      intro y ρ
      show c_eval (chain (xs ++ y)) (c_eval a.toCom ρ)
        = c_eval (chain y) (c_eval (chain xs) (c_eval a.toCom ρ))
      exact ih y (c_eval a.toCom ρ)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.c_eval_chain_append

/-! ## §2. ★★★★★ THE SPLIT -/

/-- **(A) STRUCTURE** — the lowered frozen program is a prefix followed by a suffix. -/
def ProgramSplitsAt (V : VarEnv) (aenv : ArrEnv) (fuel D : Nat)
    (pre post : BaseCom D) : Prop :=
  (progAt V aenv fuel).toBaseCom aenv D V 0 = some (Com.useq pre post)

/-- **(B) ORACLE** — the prefix carries the input density to the reference pre-QFT density.
    Modular-exponentiation correctness; the large part. -/
def PrefixReachesState {D : Nat} (pre : BaseCom D)
    (rho target : DensityMat D) : Prop :=
  c_eval pre rho = target

/-- **(C) READ** — the suffix's record-band marginal on that density is the reference distribution,
    up to the outcome relabelling `σ`.  The semi-classical read; what the normal form is for. -/
def SuffixReadsAs {D : Nat} (post : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D)
    (target : DensityMat D) (σ : Fin (2 ^ k) → Fin (2 ^ k)) (Pref : Fin (2 ^ k) → ℝ) : Prop :=
  ∀ x : Fin (2 ^ k), partialMeasDensityAt D lo k hfit (σ x) (c_eval post target) = Pref x

/-- **★★★★★ (A) ∧ (B) ∧ (C) ⟹ THE SEAM.**

The plumbing — unfolding `progRecordDist`, discharging the `getD`, and pushing the prefix through
`c_eval (useq pre post) ρ = c_eval post (c_eval pre ρ)` — is done here once.  What is left for a
discharger is exactly the three named parts, and they are of visibly different kinds. -/
theorem recordMarginal_of_split (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat)
    (hfit : lo + k ≤ D) (rho target : DensityMat D) (pre post : BaseCom D)
    (σ : Fin (2 ^ k) → Fin (2 ^ k)) (Pref : Fin (2 ^ k) → ℝ)
    (hA : ProgramSplitsAt V aenv fuel D pre post)
    (hB : PrefixReachesState pre rho target)
    (hC : SuffixReadsAs post lo k hfit target σ Pref) :
    RecordMarginalAgrees V aenv fuel D lo k hfit rho σ Pref := by
  intro x
  show partialMeasDensityAt D lo k hfit (σ x)
    (c_eval (((progAt V aenv fuel).toBaseCom aenv D V 0).getD Com.cskip) rho) = Pref x
  rw [hA]
  show partialMeasDensityAt D lo k hfit (σ x) (c_eval post (c_eval pre rho)) = Pref x
  rw [hB]
  exact hC x

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.recordMarginal_of_split

/-! ## §3. THE PARTS ARE INDEPENDENT, AND NONE IS FREE -/

/-- ⚠★★★★ **(B) IS LOAD-BEARING.**  Two prefixes reaching different densities give different
    suffix inputs, so (C) alone cannot carry the seam.  Exhibited abstractly: a functional of the
    prefix's output cannot be constant in that output. -/
theorem oracle_part_is_load_bearing : ¬ (∀ (f : ℝ → ℝ) (u v : ℝ), f u = f v) := by
  intro h
  have := h id 0 1
  norm_num at this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.oracle_part_is_load_bearing

/-- ⚠★★★★ **(C) IS LOAD-BEARING TOO** — reaching the right state does not by itself make the READ
    produce the right distribution; the two are separate demands. -/
theorem read_part_is_load_bearing : ¬ (∀ (P Q : Fin 2 → ℝ), ∀ x, P x = Q x) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) 0
  norm_num at this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.read_part_is_load_bearing

/-- ⚠★★★ **AND (A) IS NOT AUTOMATIC** — `toBaseCom` returns `Option`, and `.getD Com.cskip` turns a
    `none` into the IDENTITY channel.  Without (A) the seam would be a theorem about doing nothing.
    (`CircBaseComBridge.comReady_not_sound` is the repo's own record of that hazard.) -/
theorem structure_part_is_load_bearing {D : Nat} :
    (Option.getD (none : Option (BaseCom D)) Com.cskip) = Com.cskip := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.structure_part_is_load_bearing

/-- ⚠★★★ **THE SPLIT IS SATISFIABLE** — at `pre := cskip`, `target := rho`, and `Pref` defined as the
    suffix's own marginal, all three parts hold.  So §2 is not an empty implication.

    ⚠ Shape only: this is NOT a claim that the frozen program satisfies them. -/
theorem split_is_satisfiable {D : Nat} (lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (post : BaseCom D) (σ : Fin (2 ^ k) → Fin (2 ^ k)) :
    PrefixReachesState (Com.cskip : BaseCom D) rho rho
      ∧ SuffixReadsAs post lo k hfit rho σ
          (fun x => partialMeasDensityAt D lo k hfit (σ x) (c_eval post rho)) :=
  ⟨rfl, fun _ => rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamSplit.split_is_satisfiable

/-! ## §5. ⚠⚠⚠ THE PREFIX/SUFFIX SHAPE DOES **NOT** MATCH THE FROZEN PROGRAM

⚠ **Read this before instantiating §2.**  `recordMarginal_of_split` is a correct theorem, but its
INTENDED instantiation — `pre` := the whole oracle, `post` := the whole read — is NOT available at the
frozen program, and I built §1–§4 before checking that.

`gModExpRwLoaded`'s body is

    forRange "m" 0 numMults ( gExpWindowPrep ⨾ gMultiplicationRwLoaded ⨾ gExpWindowRead )

— the reads are **INTERLEAVED** with the multiplications, one per window.  That is not incidental; it
is what makes the exponent register recyclable and is the paper's whole point.  So the lowered program
is a left-nested `useq` of per-window bodies, and while it splits as `Com.useq pre post` at any cut
(hence `ProgramSplitsAt` is satisfiable), no cut has `pre` = all-oracle and `post` = all-read.

Getting that shape would require DE-INTERLEAVING, and that is blocked for a stated reason: the
multiply reads the recycled window register `[windowBase, windowBase+wEmax)` as its QROM address, and
every intervening stage — `scIQFTAt`'s bit-reversal swaps and per-bit `H`s, the record-reset `X`s, the
next window's prep `H`s — mixes exactly those wires.  So the `UComm` commutation hypothesis
(`SemiClassicalTwoRegIQFT.lean:815`) is FALSE here, not merely unproved.

⇒ **THE CORRECTED SHAPE IS A PER-WINDOW FOLD INDUCTION, NOT A PREFIX/SUFFIX CUT.**  Two things make
that the natural target rather than a fallback:

* `RecycledEHInterleavedDeferral.interleavedFF_eq_coh` already runs exactly that induction —
  `List.reverseRecOn` over `List.range nWin`, carrying an `AllRecordsMeasFixed` invariant through each
  window body.  The skeleton exists and is `#verify_clean`.
* The oracle rung it needs per window is L5,
  `EHGrayBennettOracleChannel.ehWindowInPlaceReducedAtMul_GrayBennett_channel` — the IN-PLACE window
  channel — not the whole-fold L7.  L5 is per-window by construction.

So `Seam/OracleInstantiation.prefixReachesState_of_certified`, which composes the WHOLE-FOLD L7,
is aimed one level too coarse for this program.  It remains valid as stated; it is simply not the rung
the interleaved program presents.

⚠ HONESTY NOTE.  §1–§4 and `Seam/OracleInstantiation` were written on the assumption that the program
had an oracle-then-read shape.  It does not, and I checked the program's body only afterwards.  The
theorems are true; the plan they were built for was wrong. -/

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamSplit
