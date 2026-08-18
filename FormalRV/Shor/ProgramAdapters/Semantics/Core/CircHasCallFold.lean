/-
  FormalRV.Shor.ProgramAdapters.CircHasCallFold
  ══════════════════════════════════════════════
  ★★★★★ **CALL-FREENESS AFTER INSTANTIATION DOES NOT DEPEND ON LOOP BOUNDS.**

  ## The gap

  `Seam/ProgramLowers.ge2021_program_lowers_at` is guarded by `hcall : (…).hasCall = false`, and the
  only way that has ever been discharged is a closed evaluation on the FULLY UNROLLED term
  (`ge2021FullShor_expands_in_genvLive`, by `rfl` at fuel 40; `FullProgram/Layout.ge2021FullShorInst_hasCall`,
  by `decide` at fuel 60000).  `Circ.hasCall`'s `||` short-circuits only on `true`, so proving
  `= false` walks the entire unrolled term — Θ(unrolled gate count).  That is why the guard looked
  like it would get worse at a wider environment: the term grows with `bits`.

  ## What is actually true

  It does not.  `Circ.instantiate`'s three loop arms (`GateLang.lean:1183-1195`) emit a
  `List.foldl` / `List.foldr` of `Circ.seq` over the trip range, handing **the same `fuel`** to every
  iteration — and `Circ.hasCall (.seq a b) = a.hasCall || b.hasCall`.  So if the BODY instantiates
  call-free at every variable environment, the whole loop is call-free **at every trip count**.

  §1 supplies the two fold lemmas — the missing mirrors of
  `CircBaseComBridge.lowerReadyUC_foldl_seq` / `_foldr_seq`, which had no `hasCall` counterpart.
  §2 applies them to all three loop arms.  §3 states the consequence: two different bounds, one
  hypothesis, same conclusion.

  ⇒ The `hcall` guard's difficulty is bounded by the CALL GRAPH and the `ite` predicates, never by
  loop trip counts.  A wider environment does not make it harder in this respect.

  ## ⚠ SCOPE — what this does and does not remove

  It removes the loop-bound dependence.  It does NOT by itself discharge `hcall` for a concrete
  program: the hypothesis `∀ env', (instantiate genv aenv fuel env' b).hasCall = false` still has to
  be established for the loop bodies, and the fuel still has to exceed the call depth — which for
  `unaryQROMSegCoh` depends on the env through its `ite` guard.  ⚠ Nor does it make the existing
  closed evaluations cheap; it gives the compositional route that avoids them.

  Paper-agnostic: nothing here mentions GE2021, a gadget library, or a parameter environment.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.Program.GateLang
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircHasCallFold

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. THE FOLD LEMMAS — the missing `hasCall` mirrors -/

/-- **An accumulate fold of `Circ.seq` is call-free when every cell is.**

The exact mirror of `CircBaseComBridge.lowerReadyUC_foldl_seq`, for `hasCall`. -/
theorem hasCall_foldl_seq (f : Nat → Circ) (hf : ∀ k, (f k).hasCall = false) :
    ∀ (ks : List Nat) (acc : Circ), acc.hasCall = false →
      (ks.foldl (fun a k => Circ.seq a (f k)) acc).hasCall = false := by
  intro ks
  induction ks with
  | nil => intro acc h; exact h
  | cons k ks ih =>
      intro acc h
      refine ih (Circ.seq acc (f k)) ?_
      show (acc.hasCall || (f k).hasCall) = false
      rw [h, hf k]; rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircHasCallFold.hasCall_foldl_seq

/-- …and the head-first fold likewise. -/
theorem hasCall_foldr_seq (f : Nat → Circ) (hf : ∀ k, (f k).hasCall = false) :
    ∀ (ks : List Nat) (acc : Circ), acc.hasCall = false →
      (ks.foldr (fun k a => Circ.seq (f k) a) acc).hasCall = false := by
  intro ks
  induction ks with
  | nil => intro acc h; exact h
  | cons k ks ih =>
      intro acc h
      show ((f k).hasCall || (ks.foldr (fun k a => Circ.seq (f k) a) acc).hasCall) = false
      rw [hf k, ih acc h]; rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircHasCallFold.hasCall_foldr_seq

/-! ## §2. ★★★★★ THE THREE LOOP ARMS — call-freeness at EVERY trip count -/

/-- **★★★★★ `forRange` INSTANTIATES CALL-FREE AT ANY BOUND.**

The conclusion mentions `lo` and `hi` only inside the term; the hypothesis does not mention them at
all.  So the trip count — which is what grows with `bits` — is irrelevant. -/
theorem hasCall_instantiate_forRange (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (env : VarEnv)
    (hb : ∀ env' : VarEnv, (Circ.instantiate genv aenv fuel env' b).hasCall = false) :
    (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)).hasCall = false := by
  show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun acc k => Circ.seq acc
        (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b))
      Circ.skip).hasCall = false
  exact hasCall_foldl_seq
    (fun k => Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)
    (fun k => hb _) _ _ rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircHasCallFold.hasCall_instantiate_forRange

/-- **★★★★★ …and `forRangeH`**, whose arm is a `foldr`. -/
theorem hasCall_instantiate_forRangeH (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (env : VarEnv)
    (hb : ∀ env' : VarEnv, (Circ.instantiate genv aenv fuel env' b).hasCall = false) :
    (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRangeH v lo hi b)).hasCall = false := by
  show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
      (fun k acc => Circ.seq
        (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b) acc)
      Circ.skip).hasCall = false
  exact hasCall_foldr_seq
    (fun k => Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b)
    (fun k => hb _) _ _ rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircHasCallFold.hasCall_instantiate_forRangeH

/-- **★★★★★ …and `forRangeDown`**, a reversed `foldl`. -/
theorem hasCall_instantiate_forRangeDown (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (v : String) (hi : GExpr) (b : Circ) (env : VarEnv)
    (hb : ∀ env' : VarEnv, (Circ.instantiate genv aenv fuel env' b).hasCall = false) :
    (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRangeDown v hi b)).hasCall = false := by
  show (((List.range (hi.eval env aenv)).reverse).foldl
      (fun acc k => Circ.seq acc (Circ.instantiate genv aenv fuel ((v, k) :: env) b))
      Circ.skip).hasCall = false
  exact hasCall_foldl_seq
    (fun k => Circ.instantiate genv aenv fuel ((v, k) :: env) b)
    (fun k => hb _) _ _ rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircHasCallFold.hasCall_instantiate_forRangeDown

/-! ## §3. ★★★★★ THE CONSEQUENCE, AND CONTROLS -/

/-- **★★★★★★ THE SAME HYPOTHESIS SERVES TWO DIFFERENT BOUNDS.**

One body hypothesis, two arbitrary and unrelated loop ranges, the same conclusion.  Since a wider
parameter environment changes a loop only through `lo`/`hi`, this is exactly the statement that
**call-freeness after instantiation does not get harder as the registers grow**.

⚠ ATTRIBUTABLE: the two conclusions are about `Circ.forRange` at genuinely different `GExpr` bounds,
not about an abstract fold. -/
theorem loop_bounds_do_not_affect_call_freeness (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (v : String) (b : Circ) (env : VarEnv)
    (hb : ∀ env' : VarEnv, (Circ.instantiate genv aenv fuel env' b).hasCall = false)
    (lo₁ hi₁ lo₂ hi₂ : GExpr) :
    (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo₁ hi₁ b)).hasCall = false
    ∧ (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo₂ hi₂ b)).hasCall = false :=
  ⟨hasCall_instantiate_forRange genv aenv fuel v lo₁ hi₁ b env hb,
   hasCall_instantiate_forRange genv aenv fuel v lo₂ hi₂ b env hb⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircHasCallFold.loop_bounds_do_not_affect_call_freeness

/-- ⚠★★★★ **THE BODY HYPOTHESIS IS LOAD-BEARING** — the fold lemmas are not vacuous.

`Circ.hasCall` really is `true` on an unresolved `.call`, so a loop whose body still contains one is
NOT call-free.  Without `hb` the conclusions above are false. -/
theorem body_hypothesis_is_load_bearing (n : String) (args : List GExpr) :
    (Circ.call n args MapExpr.idM).hasCall = true := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircHasCallFold.body_hypothesis_is_load_bearing

/-- ⚠★★★★★ **WHAT THIS DOES NOT REMOVE — the fuel must still exceed the CALL DEPTH.**

At fuel `0`, `Circ.instantiate` is the identity (`GateLang.lean:1165`), so a program that is a single
unresolved `.call` stays one however the loops are shaped.

⇒ The loop-bound dependence is gone; the call-depth dependence is not, and for a recursive gadget
guarded by an `ite` that depth can still vary with the environment.  Stated so §3's headline is not
read as "`hcall` is free". -/
theorem fuel_must_still_exceed_call_depth (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv)
    (n : String) (args : List GExpr) :
    (Circ.instantiate genv aenv 0 env (Circ.call n args MapExpr.idM)).hasCall = true := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircHasCallFold.fuel_must_still_exceed_call_depth

end FormalRV.Shor.ProgramAdapters.CircHasCallFold
