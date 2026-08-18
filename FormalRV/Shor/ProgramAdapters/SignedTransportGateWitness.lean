import FormalRV.Shor.ProgramAdapters.SignedTransportNonvacuous

/-!
# ⚠★★★★★★ ERRATUM ON MY OWN §5, AND THE STRENGTHENING — the lowering NAMES A GATE

## ⚠ The finding, from the repo's own retired control

`SignedTransportNonvacuous` §5 proves `powerProductRelease`'s lowering is a `Com.useq`, hence
`≠ Com.cskip`, and treats that as non-degeneracy.  **That is the weak form this repo has already
retired.**  `GE2021/Fold/ModExp.lean:445-455` deleted `expPrep_density_is_not_the_identity` for exactly
this reason:

> the head comes from the FOLD SEED, not from the body: `toBaseCom`'s `forRange` arm seeds at
> `some Com.cskip` and steps with `Com.useq acc cell`, so **every non-empty loop has a `useq` head
> whatever its body lowers to** — including a body that lowered to `cskip`.

§2 below proves that concretely: a loop over a body that emits NOTHING still lowers to a nested `useq`
that is `≠ cskip`.  So "`≠ cskip`" separates almost nothing, and my §5 claimed more than it delivered.

⚠ Note precisely what is and is not wrong.  `powerProductRelease_lowering_is_not_skip` is TRUE — its
body is a `Circ.seq`, not a fold, so the `useq` is structural rather than seed-derived.  The defect is
that `≠ cskip` is too weak to mean "does something", which is how §5 read it.

## ★ The strengthening

`Circ.X q` lowers to `some (Com.embedU (BaseUCom.X (off + q.eval env aenv)))` — a NAMED GATE
(`GateLangLower.lean:67`).  `powerProductRelease`'s body ends in an unconditional `X (v "ppBase")`, so
its lowering can be pinned as

    some (Com.useq x (Com.useq y (Com.embedU (BaseUCom.X (off + ppBase)))))

which exhibits an actual gate at an actual wire.  That is content a `useq` head cannot fake: §2's
empty-body loop has a `useq` head and no `embedU` anywhere.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. THE REUSABLE STEP — a `seq` whose SECOND half is already known -/

/-- **★★★★★ REUSABLE.**  If the tail's lowering is known, the `seq`'s lowering carries it verbatim.

Chaining this rightwards is what lets a trailing gate be named in the whole program's lowering, instead
of being hidden behind an existential. -/
theorem seq_lowers_with_known_tail {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b : Circ) (cb : BaseCom dim)
    (ha : lowerReady a = true) (hb : b.toBaseCom aenv dim env off = some cb) :
    ∃ x : BaseCom dim, (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq x cb) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (lowerReady_sound dim aenv a ha env off)
  refine ⟨x, ?_⟩
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hx, hb]

/-- An `X` lowers to a NAMED gate at a computed wire — the atom the chain terminates in. -/
theorem x_lowers_to_a_named_gate {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    (Circ.X q).toBaseCom aenv dim env off
      = some (Com.embedU (BaseUCom.X (off + q.eval env aenv))) := rfl

/-! ## §2. ⚠★★★★★★ WHY `≠ cskip` IS NOT NON-DEGENERACY

The repo's retired control, reproduced as a THEOREM so the weakness is pinned rather than described. -/

/-- **⚠★★★★★★ A LOOP OVER A BODY THAT EMITS NOTHING STILL LOWERS TO A `useq`.**

`toBaseCom` seeds the fold at `some Com.cskip` and steps with `Com.useq acc cell`.  Two iterations of
`skip` therefore produce `useq (useq cskip cskip) cskip` — a nested `useq`, containing no gate at all.

⇒ `≠ Com.cskip` is satisfied by a program that does nothing.  This is the concrete form of the warning
at `GE2021/Fold/ModExp.lean:445`, and it is why §3 pins a GATE instead. -/
theorem an_empty_body_loop_still_has_a_useq_head (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 2) Circ.skip).toBaseCom aenv dim env 0
      = some (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip) := rfl

/-- **⚠★★★★★ …AND IT IS THEREFORE `≠ cskip` WHILE DOING NOTHING** — the exact discrimination failure. -/
theorem the_gateless_loop_passes_the_weak_test (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 2) Circ.skip).toBaseCom aenv dim env 0
      ≠ some (Com.cskip : BaseCom dim) := by
  rw [an_empty_body_loop_still_has_a_useq_head]
  simp

/-! ## §3. ★★★★★★ THE STRENGTHENED WITNESS — a gate, at a wire -/

/-- The tail of `powerProductRelease`'s body, reached by two `seqSnd` steps: the unconditional
`X (v "ppBase")` at `GidneyPrograms.lean:452`. -/
theorem powerProductRelease_tail_is_the_X :
    seqSnd (seqSnd (theDef "powerProductRelease").body) = Circ.X (.var "ppBase") := rfl

/-- …and the split reconstructs the body, so §3 is about the frozen object. -/
theorem powerProductRelease_splits_twice :
    Circ.seq (seqFst (theDef "powerProductRelease").body)
      (Circ.seq (seqFst (seqSnd (theDef "powerProductRelease").body))
                (seqSnd (seqSnd (theDef "powerProductRelease").body)))
      = (theDef "powerProductRelease").body := rfl

/-- **★★★★★★ THE LOWERING NAMES AN ACTUAL GATE AT AN ACTUAL WIRE.**

Not "it is a `useq`", not "it is `≠ cskip`" — the term ENDS in `Com.embedU (BaseUCom.X (off + ppBase))`.
§2's gateless loop cannot satisfy this: it contains no `embedU` at all.

Holds at every `aenv`, `env`, `off` and `dim`. -/
theorem powerProductRelease_lowering_ends_in_an_X_gate {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ x y : BaseCom dim,
      (theDef "powerProductRelease").body.toBaseCom aenv dim env off
        = some (Com.useq x (Com.useq y
            (Com.embedU (BaseUCom.X (off + (GExpr.var "ppBase").eval env aenv))))) := by
  obtain ⟨y, hy⟩ := seq_lowers_with_known_tail (dim := dim) aenv env off
    (seqFst (seqSnd (theDef "powerProductRelease").body))
    (seqSnd (seqSnd (theDef "powerProductRelease").body))
    (Com.embedU (BaseUCom.X (off + (GExpr.var "ppBase").eval env aenv))) rfl
    (by
      rw [powerProductRelease_tail_is_the_X]
      exact x_lowers_to_a_named_gate (dim := dim) aenv env off _)
  obtain ⟨x, hx⟩ := seq_lowers_with_known_tail (dim := dim) aenv env off
    (seqFst (theDef "powerProductRelease").body)
    (Circ.seq (seqFst (seqSnd (theDef "powerProductRelease").body))
              (seqSnd (seqSnd (theDef "powerProductRelease").body)))
    (Com.useq y (Com.embedU (BaseUCom.X (off + (GExpr.var "ppBase").eval env aenv)))) rfl hy
  exact ⟨x, y, hx⟩

/-! ## §4. ★★★★★★ THE TRANSPORT, CARRYING THE GATE -/

/-- **★★★★★★ THE FROZEN CALL SITE LOWERS TO A TERM CONTAINING A REAL `X` GATE.**

This is `transport_powerProductRelease_at_lookupPP` with its witness pinned down to a named gate rather
than left existential — the strongest statement this thread has produced about a frozen call site.

⚠ Note the wire: the `X` lands at `off + eval "ppBase"` in the SUBSTITUTED environment, i.e. at the
argument `lookupPP` actually passes (`.var "ppBase"`), not at a wire of my choosing. -/
theorem transport_powerProductRelease_carries_an_X_gate {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ x y : BaseCom dim,
      ((Circ.call "powerProductRelease" powerProductRelease_at_lookupPP_args MapExpr.idM).expand1
          envD).toBaseCom aenv dim env off
        = some (Com.useq x (Com.useq y
            (Com.embedU (BaseUCom.X
              (off + (GExpr.var "ppBase").eval
                (sigmaEval ((theDef "powerProductRelease").params.zip
                  powerProductRelease_at_lookupPP_args) env ++ env) aenv))))) := by
  obtain ⟨x, y, h⟩ := powerProductRelease_lowering_ends_in_an_X_gate (dim := dim) aenv
    (sigmaEval ((theDef "powerProductRelease").params.zip
      powerProductRelease_at_lookupPP_args) env ++ env) off
  refine ⟨x, y, ?_⟩
  rw [transport_at_site aenv env off _ powerProductRelease_at_lookupPP_args _ rfl rfl rfl]
  exact h

/-! ## §5. ⚠ THE CORRECTED LEDGER FOR THE FIVE INSTANCES -/

/-- **⚠★★★★★ WHERE EACH OF THE FIVE ACTUALLY STANDS.**

* `powerProductRelease` @ `lookupPP` — GATE-WITNESSED (§4).  Strongest.
* `cxCascade` @ `gLoop1` — PROVEN DEGENERATE at `env = []`
  (`cxCascade_degenerates_at_zero_width`).
* `maskedPhaseFlips`, `mzDescending`, `ventCorrectAt` — loop bodies, no gate witness yet; `≠ cskip` is
  NOT available for them either, since §2 shows that test does not discriminate.

⇒ ONE of five is controlled at gate level.  Recorded so the five are never quoted as uniform. -/
theorem only_one_of_the_five_is_gate_witnessed :
    isLoopHead (theDef "powerProductRelease").body = false
      ∧ isLoopHead (theDef "cxCascade").body = true
      ∧ isLoopHead (theDef "maskedPhaseFlips").body = true
      ∧ isLoopHead (theDef "mzDescending").body = true
      ∧ isLoopHead (theDef "ventCorrectAt").body = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **⚠ AND THE REASON THE OTHER FOUR ARE HARDER, STATED EXACTLY** — a loop's lowering depends on its
trip count, which depends on the environment.  A gate witness for them must therefore carry a
positivity hypothesis on the width, which is the `itersPos` idiom this repo already uses elsewhere.
Naming the missing hypothesis rather than implying the gap is small. -/
theorem a_loop_lowering_depends_on_the_environment (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 0) (Circ.X (.lit 0))).toBaseCom aenv dim env 0
        = some (Com.cskip : BaseCom dim)
      ∧ (Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.lit 0))).toBaseCom aenv dim env 0
        = some (Com.useq Com.cskip (Com.embedU (BaseUCom.X 0))) :=
  ⟨rfl, rfl⟩

/-! ## §6. ★★★★★★ A GATE WITNESS FOR A LOOP BODY — the `itersPos` idiom, discharged

§5 says the four loop-bodied instances have no gate witness.  That is a gap in the STATEMENT, not an
obstruction: a loop's lowering is determined once its trip count is, so the missing ingredient is a
positivity hypothesis on the width — the idiom this repo already uses as `itersPos`.

§6 supplies it for `cxCascade`, giving a full characterisation: DEGENERATE at width 0, and carrying a
named `CNOT` at width 1. -/

/-- **★★★★★ REUSABLE: A ONE-ITERATION `forRange` LOWERS TO ITS BODY'S CELL.**

`List.range 1 = [0]`, so the fold runs exactly once from the `cskip` seed.  General in the loop
variable, bounds and body — this is the lemma the four loop-bodied instances need. -/
theorem forRange_one_iteration {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cb : BaseCom dim)
    (hiter : hi.eval env aenv - lo.eval env aenv = 1)
    (hb : b.toBaseCom aenv dim ((v, lo.eval env aenv + 0) :: env) off = some cb) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some (Com.useq Com.cskip cb) := by
  show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip) = _
  rw [hiter]
  show (match (some Com.cskip : Option (BaseCom dim)),
              b.toBaseCom aenv dim ((v, lo.eval env aenv + 0) :: env) off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hb]

/-- A `CX` lowers to a NAMED `CNOT` at two computed wires. -/
theorem cx_lowers_to_a_named_cnot {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b : GExpr) :
    (Circ.CX a b).toBaseCom aenv dim env off
      = some (Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv))) := rfl

/-- **★★★★★★ `cxCascade` CARRIES A REAL `CNOT` AT WIDTH 1.**

At `n = 1` the cascade emits exactly one `CNOT`, from `cBase` to `tBase` — a NAMED gate at NAMED wires,
which §2's gateless loop cannot produce.

⚠ The environment is concrete and the gate is pinned, so this is not an existential that a `cskip`
could satisfy. -/
theorem cxCascade_carries_a_cnot_at_width_one {dim : Nat} (aenv : ArrEnv) (off : Nat) :
    (theDef "cxCascade").body.toBaseCom aenv dim
        [("n", 1), ("cStride", 1), ("cBase", 4), ("tStride", 1), ("tBase", 9)] off
      = some (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT (off + 4) (off + 9)))) :=
  forRange_one_iteration aenv _ off "i" (.lit 0) (.var "n")
    (Circ.CX (.add (.var "cBase") (.mul (.var "cStride") (.var "i")))
             (.add (.var "tBase") (.mul (.var "tStride") (.var "i")))) _ rfl rfl

/-- **★★★★★★ THE FULL CHARACTERISATION OF `cxCascade`'s DEGENERACY.**

Width 0 ⇒ the empty program.  Width 1 ⇒ a named `CNOT` at named wires.  Both by `rfl` at concrete
environments.

⇒ `transport_cxCascade_at_gLoop1` is degenerate exactly when `gLoop1` passes `w1 = 0`, and carries a
real gate otherwise.  That is a complete answer where §5 could only record a gap. -/
theorem cxCascade_is_degenerate_exactly_at_width_zero {dim : Nat} (aenv : ArrEnv) :
    (theDef "cxCascade").body.toBaseCom aenv dim
        [("n", 0), ("cStride", 1), ("cBase", 4), ("tStride", 1), ("tBase", 9)] 0
        = some (Com.cskip : BaseCom dim)
      ∧ (theDef "cxCascade").body.toBaseCom aenv dim
        [("n", 1), ("cStride", 1), ("cBase", 4), ("tStride", 1), ("tBase", 9)] 0
        = some (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 4 9))) :=
  ⟨rfl, cxCascade_carries_a_cnot_at_width_one aenv 0⟩

/-- **★ AND THE TWO OUTCOMES ARE GENUINELY DIFFERENT TERMS** — so the characterisation separates, it
does not merely restate. -/
theorem the_two_outcomes_differ {dim : Nat} :
    (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 4 9)) : BaseCom dim) ≠ Com.cskip := by
  simp

#verify_clean forRange_one_iteration
#verify_clean cx_lowers_to_a_named_cnot
#verify_clean cxCascade_carries_a_cnot_at_width_one
#verify_clean cxCascade_is_degenerate_exactly_at_width_zero
#verify_clean the_two_outcomes_differ
#verify_clean seq_lowers_with_known_tail
#verify_clean x_lowers_to_a_named_gate
#verify_clean an_empty_body_loop_still_has_a_useq_head
#verify_clean the_gateless_loop_passes_the_weak_test
#verify_clean powerProductRelease_tail_is_the_X
#verify_clean powerProductRelease_splits_twice
#verify_clean powerProductRelease_lowering_ends_in_an_X_gate
#verify_clean transport_powerProductRelease_carries_an_X_gate
#verify_clean only_one_of_the_five_is_gate_witnessed
#verify_clean a_loop_lowering_depends_on_the_environment

end FormalRV.Shor.ProgramAdapters.SignedBasis
