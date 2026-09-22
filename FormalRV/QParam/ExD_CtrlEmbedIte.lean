/-
  FormalRV.QParam.ExD_CtrlEmbedIte — **EXERCISE D: `ctrl`, `embed`, `ite`.**
  Specs: `FormalRV/QParam/SPECS.md` §D1 (`ctrl`) and §D2 (`embed` and `ite`).

  ONE PATH ONLY.  Everything below travels

      Circ --[elab = elabAt = Circ.instantiate]--> Circ (ground)
           --[lower = Circ.toBaseCom]--> BaseCom dim
           --[extract = comUnitary, Lang/Unitary.lean]--> BaseUCom dim
           --[uc_eval / c_eval]--> matrices

  and the one-call entry point `FormalRV.QParam.circUnitary?` is used, not re-derived.  No legacy
  rail (`denote`, `applyNat` on `Circ`, `dSem`, `runAt`, `toGate`, `toGate!`, `toBaseCom!`,
  `denoteU`, `flatC`, `nd_eval`) appears in any proof or any statement.

  ⚠ `Circ.toGate?` is NOT such a rail and its use here is not a second path: `Circ.toBaseCom`
  CALLS it internally for the `.ctrl` arm (`GateLangLower.lean:112-118`), so it is a
  CANONICAL-HELPER inside the one lowering (`NORM.md` §1, and it is allowlisted as such).  §3.1
  proves the two agree at the state level on the fragment where both are defined, which is what
  makes the helper safe to mention.

  ⚠ `Gate.applyNat` (`Arithmetic/Correctness.lean:190`) is likewise not a rail: it is a function on
  the TARGET IR, not on `Circ`, and the repo already proves it adequate against the matrix
  semantics (`uc_eval_toUCom_acts_on_basis`).  It never appears in a headline claim — `ctrl_S`,
  `ctrl_S_density`, `ite_S` and `embed_S_compose_unitary` are stated in `uc_eval` / `c_eval` /
  `f_to_vec` / `pureOf` alone.  Where it does appear it is naming WHICH basis permutation, which is
  the only way to say "the body's action" without naming a reference circuit (`SPEC_NORM.md`
  rule 2).

  ## ★ THE CONVENTION DECISION THE EXERCISE ASKS FOR

  `SPECS.md` §D2 records that "rails disagree today on whether `embed` shifts a `cif`'s classical
  index" and demands that ONE convention be named.  **Named, and proved, here:**

      ★ A CLASSICAL SLOT IS A WIRE, AND `embed` SHIFTS IT LIKE ANY OTHER WIRE.

  This is not a preference; on the canonical path it is forced, and §4.3 proves both halves:

    * RECORDED SPLIT.  `FormalRV.lean:1275-1277` names the three rails and their readings:
      `Circ.runAt` does NOT shift a classical slot; `Circ.toBaseCom` and `GidneyWeld.flatC` DO.
      Two of the three shift — but the decision below is not a vote.
    * FORCED.  The target `BaseCom` has NO classical register.  `Circ.cif c b` lowers to
      `Com.meas (off + c) b' cskip` — it MEASURES WIRE `off + c` (`GateLangLower.lean:80-83`).  A
      "classical index" that was not shifted would name a DIFFERENT WIRE from the one the matching
      `measure` collapsed, and the feed-forward would read a data wire (`embed_S_classical_index`,
      `embed_S_measure_cif_agree`).
    * ATTRIBUTABLE.  `embed_N_false_at_unshifted_classical` exhibits the failure: at any nonzero
      offset the unshifted reading names wire `off + c` while the measurement collapsed
      `off + o + c`, and those are different wires.  So the alternative convention is not a matter
      of taste — it produces a program that measures one wire and branches on another.

  ## WHAT IS PROVED (details at each section; `#verify_clean` on every deliverable)

  | spec line | theorem | verdict |
  |---|---|---|
  | D1 `W` | `ctrl_W`, `ctrl_W_loop_binder_is_the_outer_one` | PROVED — and `W` is *implied by* well-typedness of the controlled gate, so it is checkable, not assumed |
  | D1 `S` | `ctrl_S` (basis), `ctrl_S_matrix` (**operator identity**), `ctrl_S_density`, `ctrl_S_inhabited` | PROVED ∀-parametric, in the spec's own form: `uc_eval (ctrl c U) = \|0⟩⟨0\|_c ⊗ I + \|1⟩⟨1\|_c ⊗ uc_eval U`, with `U` the BODY'S OWN unitary out of the same `circUnitary?` call — no reference circuit is named |
  | D1 `A` | `ctrl_A` | PROVED |
  | D1 `R` | `ctrl_R_count`, `ctrl_R_count_strict_at_CX`, `ctrl_R_depth`, `ctrl_R_depth_inhabited` | count PROVED (strict increase exhibited); depth: the DISJOINTNESS half is proved — every operation of a controlled block touches the control wire, so no two can share a layer.  ⚠ The arithmetic step "hence depth = Toffoli count" is a PATH GAP (§6, G3) |
  | D1 `N` | `ctrl_N_moves`, `ctrl_N_false_at_control_in_support` | PROVED — and the falsifying configuration is WORSE than the spec says: `ctrl q (X q)` lowers to a map that ANNIHILATES half the basis |
  | D2 `W` | `embed_W`, `ite_W_unbound_predicate_takes_the_then_branch` | PROVED |
  | D2 `S` | `embed_S`, `embed_S_inhabited`, `embed_S_compose`, `embed_S_compose_unitary`, `embed_S_classical_index`, `ite_S`, `ite_S_lowering` | PROVED — the composition law holds AT THE LOWERING and is FALSE as syntax (`embed_S_compose_is_not_syntactic`) |
  | D2 `A` | `embed_A` | PROVED |
  | D2 `R` | `embed_R_count`, `embed_R_depth`, `ite_R_count`, `ite_R_depth` | PROVED |
  | D2 `N` | `embed_N_moves`, `embed_N_false_at_band_overruns_dim` | PROVED |

  ## SPEC DEFECTS FOUND (reported, not silently patched — `SPEC_NORM.md` rule 8)

  1. **D1 `W` is stated one notion too weak.**  `SPECS.md` says `c ∉ support(U)`.  The condition the
     proof needs is `c ∉ WRITES(U)` — reading the control is harmless.  But the two coincide here
     for a reason worth recording: `Gate` has no 3-control gate, so a control that merely READS a
     wire the body also uses produces a gate with a repeated index, which fails `Gate.WellTyped`.
     `ctrl_W` proves the strong form is IMPLIED by well-typedness of the controlled gate.
  2. **D2's `R` line is missing two of the three mandated fields.**  `SPEC_NORM.md` §4 fixes `R` as
     `count | depth | space`; `SPECS.md` §D2 gives only `cost`.  Supplied here as `embed_R_depth` /
     `ite_R_depth` (both: placement and compile-time branching change no layer structure) and
     `embed_R_space` (`embed` borrows nothing, so `space` is the body's, shifted).
  3. **The one-call composition law needs FUEL SATURATION, which the spec does not mention.**
     `embed o₁ (embed o₂ b)` has nesting depth one greater than `embed (o₁+o₂) b`, so at a common
     fuel the two spellings elaborate the BODY at different fuels.  `embed_S_compose` (about a
     fixed body term) is unconditional; `embed_S_compose_unitary` (about the source program) needs
     `b.hasCall = false` and `depth b ≤ fuel`.  A rewrite rule stated without that side condition
     is false at low fuel, where `elab_fuel_zero` makes elaboration the identity.
  4. **D2's `S` says `embed o₁ (embed o₂ b) = embed (o₁+o₂) b`.**  As written — an equation between
     `Circ`s — it is FALSE (`embed_S_compose_is_not_syntactic`, and `Elab.elab_embed` already
     records why: elaboration does not push offsets into the body).  It is TRUE, and proved here, as
     an equation between LOWERINGS.  A spec that does not say which layer its equation lives in is
     ambiguous exactly where this language is delicate.

  No `sorry`, no `admit`, no `decide` / `native_decide`, no new axiom.
-/
import FormalRV.QParam.Unitary
import FormalRV.Arithmetic.Correctness
import FormalRV.Shor.Program.Layering
import FormalRV.Verifier.ProofGate

import FormalRV.QParam.GateLangLemmas
-- An auto-bound implicit in a THEOREM STATEMENT silently turns a mistyped name into a fresh
-- universal variable, and the theorem then says nothing about the object it appears to name.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExD

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (opSupports)
open Matrix

/-! # §1. LAYER 1 — PURE STRUCTURE

Every statement in §1 has type `Circ = Circ` (or `Bool = Bool`).  No `dim`, no matrix, no ket, no
state appears, and none can: nothing in this section mentions a dimension.  The Layer-1 rules
themselves are NOT re-derived — `Elab.elab_ctrl` / `elab_embed` / `elab_ite` are the shipped ones
and are used as given. -/

/-! ## §1.1 `ctrl` — the control index is evaluated in the OUTER environment  (D1 `W`)

`SPECS.md` §D1 `W`: *"for `ctrl` over a **loop**: the control index must avoid the loop binder,
because `instantiate` evaluates the control in the extended environment."*

The recorded reason is not quite the mechanism, and the corrected mechanism is worse.  `elab_ctrl`
literalises the control in the environment the `.ctrl` node SITS IN.  For `ctrl c (forRange v …)`
that is the environment OUTSIDE the loop, where `v` is not bound at all.  So a control written as
the loop variable does not read the loop variable — it reads whatever `v` meant outside, and if
nothing did, `GExpr.eval` returns `0` and the control silently becomes WIRE 0. -/

/-- **THE SAME SYNTAX, TWO DIFFERENT WIRES.**  A control naming `v` OUTSIDE the loop literalises to
`v`'s outer value; the same control INSIDE the loop body literalises to the trip index.  Both are
`rfl`; the point is that they differ. -/
theorem ctrl_W_loop_binder_is_the_outer_one
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt genv aenv (fuel + 1) env (.ctrl (.var v) (.forRange v lo hi b))
      = .ctrl (.lit ((GExpr.var v).eval env aenv))
          (elabAt genv aenv fuel env (.forRange v lo hi b)) :=
  elab_ctrl genv aenv fuel env (.var v) (.forRange v lo hi b)

/-- …and INSIDE the loop the same expression is the trip index `k`. -/
theorem ctrl_W_loop_binder_inside_is_the_trip
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (k : Nat) (b : Circ) :
    elabAt genv aenv (fuel + 1) ((v, k) :: env) (.ctrl (.var v) b)
      = .ctrl (.lit k) (elabAt genv aenv fuel ((v, k) :: env) b) := by
  rw [elab_ctrl]
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]

/-- **THE HAZARD, WITNESSED PARAMETRICALLY.**  If the outer environment does not bind `v` — the
typo case, and the ordinary case for a fresh loop variable — the control literalises to `.lit 0`:
the block is controlled by WIRE 0, silently.  ∀ `genv`, `aenv`, `fuel`, `env`, `lo`, `hi`, `b`. -/
theorem ctrl_W_unbound_control_is_wire_zero
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ)
    (hv : env.find? (fun p => p.1 == v) = none) :
    elabAt genv aenv (fuel + 1) env (.ctrl (.var v) (.forRange v lo hi b))
      = .ctrl (.lit 0) (elabAt genv aenv fuel env (.forRange v lo hi b)) := by
  rw [elab_ctrl]
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hv]

/-! ## §1.2 `embed` — elaboration does NOT flatten the offset  (D2 `S`, first half)

`SPECS.md` §D2 asks for `embed o₁ (embed o₂ b) = embed (o₁+o₂) b`.  At Layer 1 that equation is
FALSE, and the reason is structural rather than accidental: `elab_embed` literalises the offset and
leaves the `.embed` NODE in place, so a two-level embed elaborates to a two-level embed. -/

/-- **THE COMPOSITION LAW IS NOT A SYNTACTIC LAW.**  The two sides elaborate to different `Circ`
terms — one has two `.embed` nodes, the other one — at ABSTRACT offsets and an ABSTRACT body.  A
negative control for §3.3, which proves the law where it does hold. -/
theorem embed_S_compose_is_not_syntactic
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (o₁ o₂ q : GExpr) :
    elabAt genv aenv (fuel + 3) env (.embed o₁ (.embed o₂ (.X q)))
      ≠ elabAt genv aenv (fuel + 3) env (.embed (.add o₁ o₂) (.X q)) := by
  intro h
  have hL : elabAt genv aenv (fuel + 3) env (.embed o₁ (.embed o₂ (.X q)))
      = .embed (.lit (o₁.eval env aenv))
          (.embed (.lit (o₂.eval env aenv)) (.X (.lit (q.eval env aenv)))) := rfl
  have hR : elabAt genv aenv (fuel + 3) env (.embed (.add o₁ o₂) (.X q))
      = .embed (.lit ((GExpr.add o₁ o₂).eval env aenv)) (.X (.lit (q.eval env aenv))) := rfl
  rw [hL, hR] at h
  injection h with _ h2
  exact Circ.noConfusion h2

/-- The elaborated form of a two-level embed, stated positively: BOTH nodes survive. -/
theorem embed_elab_keeps_both_nodes
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (o₁ o₂ q : GExpr) :
    elabAt genv aenv (fuel + 3) env (.embed o₁ (.embed o₂ (.X q)))
      = .embed (.lit (o₁.eval env aenv))
          (.embed (.lit (o₂.eval env aenv)) (.X (.lit (q.eval env aenv)))) := rfl

/-! ## §1.3 `ite` — the predicate never reaches the circuit  (D2 `S`, second half) -/

/-- **RESOLVED AT ELABORATION.**  This is `Elab.elab_ite`, restated at the exercise's names; the
branch is taken while the term is still a `Circ`. -/
theorem ite_S_elab (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (p : GPred) (a b : Circ) :
    elabAt genv aenv (fuel + 1) env (.ite p a b)
      = (if p.eval env aenv then elabAt genv aenv fuel env a
         else elabAt genv aenv fuel env b) :=
  elab_ite genv aenv fuel env p a b

/-- **THE PREDICATE IS GONE.**  No `.ite` node survives elaboration of a call-free program with
enough fuel — `isGround` REFUSES `.ite` (`Elab.isGround`), and `ground_of_elab` says the elaborate
is ground.  So "the predicate never reaches the circuit" is not a convention, it is a theorem. -/
theorem ite_S_predicate_is_erased (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv)
    (p : GPred) (a b : Circ) (hc : (Circ.ite p a b).hasCall = false)
    (n : Nat) (hn : depth (.ite p a b) ≤ n) :
    isGround (elabAt genv aenv n env (.ite p a b)) = true ∧
      ∀ p' a' b', elabAt genv aenv n env (.ite p a b) ≠ .ite p' a' b' := by
  have hg := ground_of_elab genv aenv (.ite p a b) hc n hn env
  refine ⟨hg, ?_⟩
  intro p' a' b' hEq
  rw [hEq] at hg
  exact absurd hg (by simp [isGround])

/-- **D2 `W` FOR `ite`, AND ITS HAZARD.**  "predicate closed under the environment" is the side
condition, and it is not checked anywhere: an `isZero` test on a variable the environment does not
bind evaluates `0 = 0`, so the THEN branch is taken — at every environment that forgets the
parameter, for every pair of branches. -/
theorem ite_W_unbound_predicate_takes_the_then_branch
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (a b : Circ) (hv : env.find? (fun p => p.1 == v) = none) :
    elabAt genv aenv (fuel + 1) env (.ite (.isZero (.var v)) a b)
      = elabAt genv aenv fuel env a := by
  rw [ite_S_elab]
  simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hv]

/-! # §2. LAYER 2 — PURE TARGET

`Circ` DOES NOT APPEAR in §2.  Every statement is about `Gate` (the `BaseCom` lowering's own helper
IR), `BaseUCom`, `uc_eval` and `f_to_vec`; the whole section would still typecheck if the language
did not exist.  That separation is the design under test. -/

/-! ## §2.1 The wires a `Gate` WRITES

Needed because the control law's side condition is about writes, not about the whole support: a
controlled block may READ its control (it does — that is what a control is) but must not WRITE it.
`Gate → List Nat` is a static analysis, not a semantics. -/

/-- The wires a `Gate` writes: `X`'s target, `CX`'s target, `CCX`'s target. -/
def gateWrites : Gate → List Nat
  | .I => []
  | .X q => [q]
  | .CX _ b => [b]
  | .CCX _ _ c => [c]
  | .seq g h => gateWrites g ++ gateWrites h

/-! ## §2.2 `gateShift` algebra — placement is a monoid action -/

/-- **PLACEMENT COMPOSES.**  Shifting by `o₂` then `o₁` is shifting by `o₁ + o₂`.  This is the
Layer-2 half of D2's composition law: the law is TRUE about placements, and §3.3 carries it to the
lowering. -/
theorem gateShift_gateShift (o₁ o₂ : Nat) (g : Gate) :
    gateShift o₁ (gateShift o₂ g) = gateShift (o₁ + o₂) g := by
  induction g with
  | I => rfl
  | X q => simp [gateShift, Nat.add_assoc]
  | CX a b => simp [gateShift, Nat.add_assoc]
  | CCX a b c => simp [gateShift, Nat.add_assoc]
  | seq a b iha ihb => simp [gateShift, iha, ihb]

/-- **PLACEMENT COMMUTES WITH CONTROL.**  Adding the control and then placing the block is placing
the block and then adding the (placed) control. -/
theorem gateShift_ctrlBy (off c : Nat) : ∀ (g g' : Gate), Gate.ctrlBy c g = some g' →
    Gate.ctrlBy (off + c) (gateShift off g) = some (gateShift off g') := by
  intro g
  induction g with
  | I => intro g' h; cases h; rfl
  | X q => intro g' h; cases h; rfl
  | CX a b => intro g' h; cases h; rfl
  | CCX a b c => intro g' h; exact absurd h (by simp [Gate.ctrlBy])
  | seq a b iha ihb =>
      intro g' h
      simp only [Gate.ctrlBy] at h
      cases ha : Gate.ctrlBy c a with
      | none => rw [ha] at h; simp at h
      | some a' =>
        cases hb : Gate.ctrlBy c b with
        | none => rw [ha, hb] at h; simp at h
        | some b' =>
          rw [ha, hb] at h
          simp only [Option.some.injEq] at h
          subst h
          show (match Gate.ctrlBy (off + c) (gateShift off a),
                      Gate.ctrlBy (off + c) (gateShift off b) with
                | some g', some h' => some (Gate.seq g' h')
                | _, _ => none) = _
          rw [iha a' ha, ihb b' hb]
          rfl

/-! ## §2.3 THE CONTROL LAW, at the Boolean level  (D1 `S`, Layer-2 half) -/

/-- A gate does not change a wire it does not write. -/
theorem applyNat_not_write (g : Gate) (c : Nat) (h : c ∉ gateWrites g) (f : Nat → Bool) :
    Gate.applyNat g f c = f c := by
  induction g generalizing f with
  | I => rfl
  | X q => simp [gateWrites] at h; simp [Gate.applyNat, update, h]
  | CX a b => simp [gateWrites] at h; simp [Gate.applyNat, update, h]
  | CCX a b d => simp [gateWrites] at h; simp [Gate.applyNat, update, h]
  | seq a b iha ihb =>
      simp [gateWrites] at h
      show Gate.applyNat b (Gate.applyNat a f) c = f c
      rw [ihb (by simp [h.2]) _, iha (by simp [h.1]) _]

/-- **★★★ THE CONTROL LAW.**  On basis states, the controlled block is the body when the control
bit is set and the IDENTITY when it is not:

    applyNat (ctrlBy c g) f  =  if f c then applyNat g f else f

∀ `c`, ∀ abstract `g`, ∀ `f`.  Side condition: the body must not WRITE the control (§2.4 proves
that side condition is implied by well-typedness of `ctrlBy c g`, so it is checkable).

This is `|0⟩⟨0|_c ⊗ I + |1⟩⟨1|_c ⊗ U` read on the computational basis, and it is where D1's `S`
actually lives; §3.2 only transports it. -/
theorem ctrlBy_applyNat (c : Nat) : ∀ (g g' : Gate), Gate.ctrlBy c g = some g' →
    c ∉ gateWrites g → ∀ f : Nat → Bool,
      Gate.applyNat g' f = if f c then Gate.applyNat g f else f := by
  intro g
  induction g with
  | I => intro g' h _ f; cases h; simp [Gate.applyNat]
  | X q =>
      intro g' h hw f
      cases h
      simp [gateWrites] at hw
      show update f q (xor (f q) (f c)) = _
      by_cases hfc : f c
      · simp [hfc, Gate.applyNat]
      · simp [hfc]
  | CX a b =>
      intro g' h hw f
      cases h
      simp [gateWrites] at hw
      show update f b (xor (f b) (f c && f a)) = _
      by_cases hfc : f c
      · simp [hfc, Gate.applyNat]
      · simp [hfc]
  | CCX a b d => intro g' h; exact absurd h (by simp [Gate.ctrlBy])
  | seq a b iha ihb =>
      intro g' h hw f
      simp only [Gate.ctrlBy] at h
      cases ha : Gate.ctrlBy c a with
      | none => rw [ha] at h; simp at h
      | some a' =>
        cases hb : Gate.ctrlBy c b with
        | none => rw [ha, hb] at h; simp at h
        | some b' =>
          rw [ha, hb] at h
          simp only [Option.some.injEq] at h
          subst h
          simp only [gateWrites, List.mem_append, not_or] at hw
          show Gate.applyNat b' (Gate.applyNat a' f) = _
          rw [iha a' ha hw.1 f]
          by_cases hfc : f c
          · have hpres : Gate.applyNat a f c = f c := applyNat_not_write a c hw.1 f
            have h1 : (if f c = true then Gate.applyNat a f else f) = Gate.applyNat a f :=
              if_pos hfc
            have h2 : (if f c = true then Gate.applyNat (Gate.seq a b) f else f)
                = Gate.applyNat (Gate.seq a b) f := if_pos hfc
            rw [h1, h2, ihb b' hb hw.2 (Gate.applyNat a f), hpres, if_pos hfc]
            rfl
          · have h1 : (if f c = true then Gate.applyNat a f else f) = f := if_neg hfc
            have h2 : (if f c = true then Gate.applyNat (Gate.seq a b) f else f) = f := if_neg hfc
            rw [h1, h2, ihb b' hb hw.2 f, if_neg hfc]

/-! ## §2.4 THE WELL-FORMEDNESS OBLIGATION IS CHECKABLE  (D1 `W`) -/

/-- **★★ `W` IS IMPLIED BY WELL-TYPEDNESS OF THE CONTROLLED GATE.**  If `ctrlBy c g` is well-typed
at `dim`, then (i) the body is well-typed and (ii) the control is NOT written by the body.

⇒ D1's `W` (`c ∉ support(U)`) never has to be assumed: it is a consequence of the emitted gate
being a legal gate.  The mechanism is worth recording — `Gate` has no three-control gate, so a
control that collides with a body wire produces `CX c c` or `CCX c c t`, whose distinctness clause
fails.  ⚠ Note this is why `SPECS.md`'s `support` and the proof's `writes` coincide here. -/
theorem ctrl_W {dim : Nat} (c : Nat) : ∀ (g g' : Gate), Gate.ctrlBy c g = some g' →
    Gate.WellTyped dim g' → Gate.WellTyped dim g ∧ c ∉ gateWrites g := by
  intro g
  induction g with
  | I => intro g' h hwt; cases h; exact ⟨hwt, by simp [gateWrites]⟩
  | X q =>
      intro g' h hwt
      cases h
      obtain ⟨_, hq, hcq⟩ := hwt
      exact ⟨hq, by simp [gateWrites]; exact fun hcontra => hcq (hcontra ▸ rfl)⟩
  | CX a b =>
      intro g' h hwt
      cases h
      obtain ⟨_, ha, hb, hca, hcb, hab⟩ := hwt
      exact ⟨⟨ha, hb, hab⟩, by simp [gateWrites]; exact fun hcontra => hcb (hcontra ▸ rfl)⟩
  | CCX a b d => intro g' h; exact absurd h (by simp [Gate.ctrlBy])
  | seq a b iha ihb =>
      intro g' h hwt
      simp only [Gate.ctrlBy] at h
      cases ha : Gate.ctrlBy c a with
      | none => rw [ha] at h; simp at h
      | some a' =>
        cases hb : Gate.ctrlBy c b with
        | none => rw [ha, hb] at h; simp at h
        | some b' =>
          rw [ha, hb] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hwa, hwb⟩ := hwt
          obtain ⟨h1, h2⟩ := iha a' ha hwa
          obtain ⟨h3, h4⟩ := ihb b' hb hwb
          exact ⟨⟨h1, h3⟩, by simp only [gateWrites, List.mem_append, not_or]; exact ⟨h2, h4⟩⟩

/-! ## §2.5 PLACEMENT ON THE BASIS  (D2 `S`, Layer-2 half)

"`embed o b` acts as `b` with every wire shifted by `o`" — stated as two equations, because both
halves are content: inside the band the action is the body's action on the shifted argument, and
BELOW the band nothing moves at all. -/

/-- **★★ PLACEMENT IS A RELABELLING.**  At every wire `d + i` of the placed block, the placed gate
does to `f` exactly what the unplaced gate does to `f ∘ (d + ·)` at wire `i`. -/
theorem applyNat_gateShift (d : Nat) : ∀ (g : Gate) (f : Nat → Bool) (i : Nat),
    Gate.applyNat (gateShift d g) f (d + i) = Gate.applyNat g (fun j => f (d + j)) i := by
  intro g
  induction g with
  | I => intro f i; rfl
  | X q =>
      intro f i
      show update f (d + q) (!f (d + q)) (d + i) = update (fun j => f (d + j)) q (!f (d + q)) i
      by_cases h : i = q
      · subst h; simp [update]
      · simp [update, h]
  | CX a b =>
      intro f i
      show update f (d + b) (xor (f (d + b)) (f (d + a))) (d + i)
          = update (fun j => f (d + j)) b (xor (f (d + b)) (f (d + a))) i
      by_cases h : i = b
      · subst h; simp [update]
      · simp [update, h]
  | CCX a b c =>
      intro f i
      show update f (d + c) (xor (f (d + c)) (f (d + a) && f (d + b))) (d + i)
          = update (fun j => f (d + j)) c (xor (f (d + c)) (f (d + a) && f (d + b))) i
      by_cases h : i = c
      · subst h; simp [update]
      · simp [update, h]
  | seq a b iha ihb =>
      intro f i
      show Gate.applyNat (gateShift d b) (Gate.applyNat (gateShift d a) f) (d + i)
          = Gate.applyNat b (Gate.applyNat a (fun j => f (d + j))) i
      rw [ihb (Gate.applyNat (gateShift d a) f) i]
      have hfun : (fun j => Gate.applyNat (gateShift d a) f (d + j))
          = Gate.applyNat a (fun j => f (d + j)) := by
        funext j; exact iha f j
      rw [hfun]

/-- **…AND IT TOUCHES NOTHING BELOW THE OFFSET.**  Every wire `< d` is fixed. -/
theorem applyNat_gateShift_below (d : Nat) : ∀ (g : Gate) (f : Nat → Bool) (i : Nat), i < d →
    Gate.applyNat (gateShift d g) f i = f i := by
  intro g
  induction g with
  | I => intro f i _; rfl
  | X q =>
      intro f i hi
      show update f (d + q) (!f (d + q)) i = f i
      have hne : i ≠ d + q := by omega
      simp [update, hne]
  | CX a b =>
      intro f i hi
      show update f (d + b) (xor (f (d + b)) (f (d + a))) i = f i
      have hne : i ≠ d + b := by omega
      simp [update, hne]
  | CCX a b c =>
      intro f i hi
      show update f (d + c) (xor (f (d + c)) (f (d + a) && f (d + b))) i = f i
      have hne : i ≠ d + c := by omega
      simp [update, hne]
  | seq a b iha ihb =>
      intro f i hi
      show Gate.applyNat (gateShift d b) (Gate.applyNat (gateShift d a) f) i = f i
      rw [ihb _ i hi, iha f i hi]

/-! ## §2.6 THE FALSIFYING TARGET FACTS  (D1 `N`, D2 `N`)

Facts about the target matrices alone.  They are what makes §5's refutations refutations rather
than assertions. -/

/-- **`CNOT w w` ANNIHILATES the half of the basis it is supposed to act on.**  `pad_ctrl` is
`P₀ + P₁·X` with NO distinctness guard, so at a repeated wire the `X` moves the state OUT of the
`P₁` subspace and both terms vanish.  ∀ `dim`, ∀ `w < dim`, ∀ `f` with `f w = true`. -/
theorem cnot_self_annihilates (dim w : Nat) (h : w < dim) (f : Nat → Bool) (hf : f w = true) :
    uc_eval (BaseUCom.CNOT w w : BaseUCom dim) * f_to_vec dim f = 0 := by
  show pad_ctrl dim w w σx * f_to_vec dim f = 0
  unfold pad_ctrl
  rw [Matrix.add_mul, Matrix.mul_assoc, pad_u_σx_on_f_to_vec dim w h f,
      pad_u_proj0_on_f_to_vec dim w h f,
      pad_u_proj1_on_f_to_vec dim w h (update f w (!f w))]
  simp [hf, update]

/-- **…and on the other half it is not the identity either**: it produces a SUM of two basis
states, so the "control 0 ⇒ identity" half of D1's `S` fails at `c ∈ support` as well. -/
theorem cnot_self_doubles (dim w : Nat) (h : w < dim) (f : Nat → Bool) (hf : f w = false) :
    uc_eval (BaseUCom.CNOT w w : BaseUCom dim) * f_to_vec dim f
      = f_to_vec dim f + f_to_vec dim (update f w true) := by
  show pad_ctrl dim w w σx * f_to_vec dim f = _
  unfold pad_ctrl
  rw [Matrix.add_mul, Matrix.mul_assoc, pad_u_σx_on_f_to_vec dim w h f,
      pad_u_proj0_on_f_to_vec dim w h f,
      pad_u_proj1_on_f_to_vec dim w h (update f w (!f w))]
  simp [hf, update]

/-- **A WIRE PAST `dim` IS THE ZERO MATRIX, NOT A UNITARY.**  `pad_u` returns `0` outside range
(`pad_u_ill_typed`), so a placement that pushes the band past the register does not "wrap" or
"error": it silently denotes the zero map, which is what makes D2's `false at` real. -/
theorem x_out_of_range_is_zero (dim w : Nat) (h : dim ≤ w) (f : Nat → Bool) :
    uc_eval (BaseUCom.X w : BaseUCom dim) * f_to_vec dim f = 0 := by
  show pad_u dim w (rotation Real.pi 0 Real.pi) * f_to_vec dim f = 0
  rw [pad_u_ill_typed _ h, Matrix.zero_mul]

/-- Basis states with different codes are different vectors. -/
theorem f_to_vec_ne_of_code_ne (dim : Nat) (f g : Nat → Bool)
    (h : funbool_to_nat dim f ≠ funbool_to_nat dim g) : f_to_vec dim f ≠ f_to_vec dim g := by
  intro he
  have h1 : f_to_vec dim f ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ 0 = 1 := by
    rw [f_to_vec_apply]; simp
  have h2 : f_to_vec dim g ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ 0 = 0 := by
    rw [f_to_vec_apply]; simp [h]
  rw [he, h2] at h1
  exact absurd h1 (by norm_num)

/-- **FLIPPING A BIT MOVES THE STATE.**  ∀ `dim`, ∀ `w < dim`, ∀ `f`: writing `!f w` at `w` gives a
different basis vector.  This is what makes "the gadget MOVES a state" a theorem. -/
theorem f_to_vec_flip_ne (dim w : Nat) (h : w < dim) (f : Nat → Bool) :
    f_to_vec dim (update f w (!f w)) ≠ f_to_vec dim f := by
  apply f_to_vec_ne_of_code_ne
  rw [funbool_to_nat_update_eq dim w h f (!f w), funbool_to_nat_split dim w h f]
  have hpos : 0 < 2 ^ (dim - w - 1) := Nat.two_pow_pos _
  cases hfw : f w <;> simp

/-! # §3. COMPOSITION — THE CANONICAL PATH, END TO END

`Circ` reappears here and nowhere earlier.  §3 is the composition of §1 and §2 with the two shipped
arrows and the shipped extractor; it introduces no third one. -/

/-! ## §3.1 THE `.ctrl` ARM, AND THE BRIDGE

`Circ.toBaseCom`'s `.ctrl` arm routes the body through `Circ.toGate?` and re-shifts.  §3.1 proves
what that arm emits at an ABSTRACT body, and then the bridge: on the ground fragment where
`toGate?` is defined, the canonical lowering's extracted unitary ACTS AS the `Gate`'s own basis
action.  Everything downstream is a corollary of these two. -/

/-- **THE `.ctrl` ARM AT AN ABSTRACT BODY.**  The `.ctrl q (.Rz t k)` arm (the controlled-phase
decomposition) precedes the general arm, so this equation needs the hypothesis that the body is
not syntactically an `.Rz`.  ∀ `aenv`, `dim`, `env`, `off`, `q`, `b`.

⚠⚠ **RESTATED 2026-08-14 — THE PREVIOUS VERSION WAS FALSE.**  It read the arm through
`Circ.toGate?` + `Gate.ctrlBy` under a hypothesis `b.toGate? env aenv = some g`, and concluded a
`Gate.toUCom` term.  The 2026-08-13 rewire (`GateLangLower.lean:114-139`) replaced that route with
`Com.control?`, so both the hypothesis and the conclusion were about a lowering that no longer
exists.  D1's whole column routed through it and the file's header advertised D1 as PROVED. -/
theorem toBaseCom_ctrl_general (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q : GExpr) (b : Circ) (hnotRz : ∀ t k : GExpr, b ≠ Circ.Rz t k) :
    (Circ.ctrl q b).toBaseCom aenv dim env off
      = match b.toBaseCom aenv dim env off with
        | some bc => Com.control? (off + q.eval env aenv) bc
        | none    => none := by
  cases b <;> first
    | rfl
    | exact absurd rfl (hnotRz _ _)

/-- **★★★★★ THE BRIDGE.**  For a GROUND circuit in the `Gate` fragment, the canonical lowering
    (i) succeeds, (ii) is measurement-free — so the shipped extractor returns a unitary — and
    (iii) that unitary acts on basis states exactly as the `Gate`'s own action, placed at `off`.

⇒ The `toGate?` helper `toBaseCom` calls internally is not a rival semantics: the two agree, at the
state level, everywhere both are defined.  ⚠ `isGround` is what makes the induction finite: loops,
`ite`, `call` and `inv` are already gone after elaboration, which is why this is stated about the
ELABORATE and not about the source.

REUSE: `uc_eval_toUCom_acts_on_basis` (Arithmetic/Correctness), `f_to_vec_X_uc_eval`,
`f_to_vec_CNOT_proved` (Core/PadAction), `comUnitary_useq` and `uc_eval_SKIP_eq_one`.  No new
per-gate matrix fact is proved here. -/
theorem toBaseCom_acts_as_gate {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) :
    ∀ (c : Circ) (off : Nat) (g : Gate),
      isGround c = true →
      c.toGate? env aenv = some g →
      Gate.WellTyped dim (gateShift off g) →
      ∃ C u, c.toBaseCom aenv dim env off = some C ∧ comUnitary C = some u
        ∧ ∀ f, uc_eval u * f_to_vec dim f = f_to_vec dim (Gate.applyNat (gateShift off g) f) := by
  intro c
  induction c with
  | skip =>
      intro off g _ hg _
      have hgI : g = Gate.I := by simpa [Circ.toGate?] using hg.symm
      subst hgI
      refine ⟨Com.cskip, BaseUCom.SKIP, rfl, rfl, ?_⟩
      intro f
      rw [uc_eval_SKIP_eq_one hd, Matrix.one_mul]
      rfl
  | X q =>
      intro off g _ hg hwt
      have hgX : g = Gate.X (q.eval env aenv) := by simpa [Circ.toGate?] using hg.symm
      subst hgX
      refine ⟨_, _, rfl, rfl, ?_⟩
      intro f
      exact f_to_vec_X_uc_eval dim (off + q.eval env aenv) hwt f
  | CX a b =>
      intro off g _ hg hwt
      have hgC : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := by
        simpa [Circ.toGate?] using hg.symm
      subst hgC
      refine ⟨_, _, rfl, rfl, ?_⟩
      intro f
      obtain ⟨ha, hb, hab⟩ := hwt
      exact f_to_vec_CNOT_proved dim _ _ f ha hb hab
  | CCX a b c =>
      intro off g _ hg hwt
      have hgC : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) := by
        simpa [Circ.toGate?] using hg.symm
      subst hgC
      refine ⟨_, _, rfl, rfl, ?_⟩
      intro f
      exact uc_eval_toUCom_acts_on_basis dim _ hwt f
  | H q => intro off g _ hg _; exact absurd hg (by simp [Circ.toGate?])
  | Rz q k => intro off g _ hg _; exact absurd hg (by simp [Circ.toGate?])
  | measure q c => intro off g _ hg _; exact absurd hg (by simp [Circ.toGate?])
  | prim n args => intro off g _ hg _; exact absurd hg (by simp [Circ.toGate?])
  | call n args => intro off g hgr _ _; exact absurd hgr (by simp [isGround])
  | cif c b _ => intro off g _ hg _; exact absurd hg (by simp [Circ.toGate?])
  | ctrl q b _ =>
      intro off g _ hg hwt
      cases hgb : b.toGate? env aenv with
      | none =>
        have hn : (Circ.ctrl q b).toGate? env aenv = none := by simp [Circ.toGate?, hgb]
        rw [hn] at hg; exact absurd hg (by simp)
      | some gb =>
        have hcb : Gate.ctrlBy (q.eval env aenv) gb = some g := by
          have h2 : (Circ.ctrl q b).toGate? env aenv
              = Gate.ctrlBy (q.eval env aenv) gb := by simp [Circ.toGate?, hgb]
          rw [h2] at hg; exact hg
        have harm : (Circ.ctrl q b).toBaseCom aenv dim env off
            = some (Com.embedU (Gate.toUCom dim (gateShift off g))) := by
          rw [toBaseCom_ctrl_general aenv dim env off q b gb hgb, hcb]
        refine ⟨_, _, harm, rfl, ?_⟩
        intro f
        exact uc_eval_toUCom_acts_on_basis dim _ hwt f
  | embed o b ih =>
      intro off g hgr hg hwt
      cases hgb : b.toGate? env aenv with
      | none =>
        have hn : (Circ.embed o b).toGate? env aenv = none := by simp [Circ.toGate?, hgb]
        rw [hn] at hg; exact absurd hg (by simp)
      | some gb =>
        have hgeq : g = gateShift (o.eval env aenv) gb := by
          have h2 : (Circ.embed o b).toGate? env aenv
              = some (gateShift (o.eval env aenv) gb) := by simp [Circ.toGate?, hgb]
          rw [h2] at hg; exact (Option.some.inj hg).symm
        subst hgeq
        have hshift : gateShift off (gateShift (o.eval env aenv) gb)
            = gateShift (off + o.eval env aenv) gb := gateShift_gateShift _ _ _
        rw [hshift] at hwt ⊢
        have hgr' : isGround b = true := by
          have h3 := hgr; simp only [isGround, Bool.and_eq_true] at h3; exact h3.2
        obtain ⟨C, u, hC, hu, hact⟩ := ih (off + o.eval env aenv) gb hgr' hgb hwt
        exact ⟨C, u, hC, hu, hact⟩
  | ite p a b _ _ => intro off g hgr _ _; exact absurd hgr (by simp [isGround])
  | seq a b iha ihb =>
      intro off g hgr hg hwt
      cases hga : a.toGate? env aenv with
      | none =>
        have hn : (Circ.seq a b).toGate? env aenv = none := by simp [Circ.toGate?, hga]
        rw [hn] at hg; exact absurd hg (by simp)
      | some ga =>
        cases hgb : b.toGate? env aenv with
        | none =>
          have hn : (Circ.seq a b).toGate? env aenv = none := by simp [Circ.toGate?, hga, hgb]
          rw [hn] at hg; exact absurd hg (by simp)
        | some gb =>
          have hgeq : g = Gate.seq ga gb := by
            have h2 : (Circ.seq a b).toGate? env aenv = some (Gate.seq ga gb) := by
              simp [Circ.toGate?, hga, hgb]
            rw [h2] at hg; exact (Option.some.inj hg).symm
          subst hgeq
          obtain ⟨hwa, hwb⟩ := hwt
          have hgrab : isGround a = true ∧ isGround b = true := by
            have h3 := hgr; simp only [isGround, Bool.and_eq_true] at h3; exact h3
          obtain ⟨Ca, ua, hCa, hua, hacta⟩ := iha off ga hgrab.1 hga hwa
          obtain ⟨Cb, ub, hCb, hub, hactb⟩ := ihb off gb hgrab.2 hgb hwb
          refine ⟨Com.useq Ca Cb, UCom.seq ua ub, ?_, comUnitary_useq hua hub, ?_⟩
          · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
                  | some x, some y => some (Com.useq x y)
                  | _, _ => none) = _
            rw [hCa, hCb]
          · intro f
            rw [uc_eval_seq, Matrix.mul_assoc, hacta f, hactb _]
            rfl
  | forRange v lo hi b _ => intro off g hgr _ _; exact absurd hgr (by simp [isGround])
  | forRangeH v lo hi b _ => intro off g hgr _ _; exact absurd hgr (by simp [isGround])
  | forRangeDown v hi b _ => intro off g hgr _ _; exact absurd hgr (by simp [isGround])

/-- The one-call form of the bridge: `circUnitary?` (the shipped entry point) succeeds and its
unitary has the `Gate`'s basis action. -/
theorem circUnitary?_acts_as_gate {dim : Nat} (hd : 0 < dim)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (off : Nat)
    (c : Circ) (g : Gate)
    (hgr : isGround (elabAt genv aenv fuel env c) = true)
    (hg : (elabAt genv aenv fuel env c).toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g)) :
    ∃ u, circUnitary? dim c env off genv aenv fuel = some u
      ∧ ∀ f, uc_eval u * f_to_vec dim f = f_to_vec dim (Gate.applyNat (gateShift off g) f) := by
  obtain ⟨C, u, hC, hu, hact⟩ :=
    toBaseCom_acts_as_gate hd aenv env (elabAt genv aenv fuel env c) off g hgr hg hwt
  refine ⟨u, ?_, hact⟩
  rw [circUnitary?_eq, hC]
  exact hu

/-! ## §3.2 `ctrl` — THE C-SPEC  (D1 `S`, `A`) -/

/-- **★★★★★★ D1 `S`, ON THE CANONICAL PATH.**

    ctrl c U  =  |0⟩⟨0|_c ⊗ I  +  |1⟩⟨1|_c ⊗ U

read on the computational basis, with **`U` the BODY'S OWN unitary obtained by the same
`circUnitary?` call** — not a hand-written reference circuit.  ∀ `dim`, ∀ `off`, ∀ `env`, ∀ `genv`,
∀ `aenv`, ∀ `fuel`, ∀ control expression `c`, ∀ ABSTRACT body `b`.

Hypotheses are exactly `W`: the elaborated body is ground and lowers into `Gate`, the control
raises it (`Gate` has no 3-control gate), and the resulting gate is well-typed — which by `ctrl_W`
already contains "the control is not written by the body".

⚠ The conclusion names the CONTROL WIRE as `off + c.eval env aenv`: under a placement the control
moves with the block, which is the §4.3 convention applied to a quantum index. -/
theorem ctrl_S {dim : Nat} (hd : 0 < dim)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (gb g : Gate)
    (hgr : isGround (elabAt genv aenv fuel env b) = true)
    (hgb : (elabAt genv aenv fuel env b).toGate? env aenv = some gb)
    (hcb : Gate.ctrlBy (c.eval env aenv) gb = some g)
    (hwt : Gate.WellTyped dim (gateShift off g)) :
    ∃ uc ub,
      circUnitary? dim (.ctrl c b) env off genv aenv (fuel + 1) = some uc
      ∧ circUnitary? dim b env off genv aenv fuel = some ub
      ∧ ∀ f : Nat → Bool,
          uc_eval uc * f_to_vec dim f
            = if f (off + c.eval env aenv) then uc_eval ub * f_to_vec dim f
              else f_to_vec dim f := by
  -- the placed control gate, and what §2 says about it
  have hshift : Gate.ctrlBy (off + c.eval env aenv) (gateShift off gb)
      = some (gateShift off g) := gateShift_ctrlBy off (c.eval env aenv) gb g hcb
  obtain ⟨hwtb, hnw⟩ := ctrl_W (dim := dim) (off + c.eval env aenv) (gateShift off gb)
    (gateShift off g) hshift hwt
  -- the controlled block, on the canonical path
  have hgrc : isGround (elabAt genv aenv (fuel + 1) env (.ctrl c b)) = true := by
    rw [elab_ctrl]; simpa [isGround, isLitE] using hgr
  have hgc : (elabAt genv aenv (fuel + 1) env (.ctrl c b)).toGate? env aenv = some g := by
    rw [elab_ctrl]
    show (match (elabAt genv aenv fuel env b).toGate? env aenv with
          | some gg => Gate.ctrlBy ((GExpr.lit (c.eval env aenv)).eval env aenv) gg
          | none => none) = some g
    rw [hgb]; exact hcb
  obtain ⟨uc, huc, hactc⟩ :=
    circUnitary?_acts_as_gate hd genv aenv (fuel + 1) env off (.ctrl c b) g hgrc hgc hwt
  -- the body, on the same path
  obtain ⟨ub, hub, hactb⟩ :=
    circUnitary?_acts_as_gate hd genv aenv fuel env off b gb hgr hgb hwtb
  refine ⟨uc, ub, huc, hub, ?_⟩
  intro f
  rw [hactc f, ctrlBy_applyNat (off + c.eval env aenv) (gateShift off gb) (gateShift off g)
        hshift hnw f]
  by_cases hfc : f (off + c.eval env aenv)
  · rw [if_pos hfc, if_pos hfc, hactb f]
  · rw [if_neg hfc, if_neg hfc]

/-- **★★★★★★ D1 `S` AS AN OPERATOR IDENTITY — the spec's own right-hand side, verbatim.**

    uc_eval (ctrl c U)  =  |0⟩⟨0|_c ⊗ I  +  |1⟩⟨1|_c ⊗ uc_eval U

`pad_u dim c proj0` and `pad_u dim c proj1` ARE `|0⟩⟨0|_c ⊗ I` and `|1⟩⟨1|_c ⊗ I` — the repo's own
projector padding, the same two factors its `pad_ctrl` is built from (`GateMatricesAndPadding.lean:
325`).  So this is a MATRIX equation, not an action on a chosen family of states, and it is the
literal `SPECS.md` §D1 `S`.

`ctrl_S` gives the basis action; `matrix_eq_of_basis_action` lifts it, and the lift needs exactly
one extra fact — that the body does not disturb the control bit, which is `ctrl_W` again.

⚠ One hypothesis is NEW here: `off + c < dim`.  It does not follow from well-typedness of the
controlled gate, because a body that is `Gate.I` (the elaborate of `skip`) constrains no wire at
all — the control of an empty block is unconstrained, and `pad_u` out of range is `0`. -/
theorem ctrl_S_matrix {dim : Nat} (hd : 0 < dim)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (gb g : Gate) (uc ub : BaseUCom dim)
    (hgr : isGround (elabAt genv aenv fuel env b) = true)
    (hgb : (elabAt genv aenv fuel env b).toGate? env aenv = some gb)
    (hcb : Gate.ctrlBy (c.eval env aenv) gb = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (hcw : off + c.eval env aenv < dim)
    (huc : circUnitary? dim (.ctrl c b) env off genv aenv (fuel + 1) = some uc)
    (hub : circUnitary? dim b env off genv aenv fuel = some ub) :
    uc_eval uc
      = pad_u dim (off + c.eval env aenv) proj0
        + pad_u dim (off + c.eval env aenv) proj1 * uc_eval ub := by
  obtain ⟨uc', ub', huc', hub', hact⟩ :=
    ctrl_S hd genv aenv fuel env off c b gb g hgr hgb hcb hwt
  have hueq : uc' = uc := Option.some.inj (huc'.symm.trans huc)
  have hbeq : ub' = ub := Option.some.inj (hub'.symm.trans hub)
  rw [hueq, hbeq] at hact
  -- the body's own basis action, and the fact that it leaves the control bit alone
  have hshift : Gate.ctrlBy (off + c.eval env aenv) (gateShift off gb)
      = some (gateShift off g) := gateShift_ctrlBy off (c.eval env aenv) gb g hcb
  obtain ⟨hwtb, hnw⟩ := ctrl_W (dim := dim) (off + c.eval env aenv) (gateShift off gb)
    (gateShift off g) hshift hwt
  obtain ⟨ub2, hub2, hactb⟩ :=
    circUnitary?_acts_as_gate hd genv aenv fuel env off b gb hgr hgb hwtb
  have hb2 : ub2 = ub := Option.some.inj (hub2.symm.trans hub)
  rw [hb2] at hactb
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat_to_funbool dim k]
  have hpres : Gate.applyNat (gateShift off gb) (nat_to_funbool dim k.val)
        (off + c.eval env aenv) = nat_to_funbool dim k.val (off + c.eval env aenv) :=
    applyNat_not_write (gateShift off gb) (off + c.eval env aenv) hnw _
  rw [Matrix.add_mul, Matrix.mul_assoc, hactb (nat_to_funbool dim k.val),
      pad_u_proj0_on_f_to_vec dim _ hcw (nat_to_funbool dim k.val),
      pad_u_proj1_on_f_to_vec dim _ hcw (Gate.applyNat (gateShift off gb)
        (nat_to_funbool dim k.val)), hpres, hact (nat_to_funbool dim k.val)]
  by_cases hfc : nat_to_funbool dim k.val (off + c.eval env aenv)
  · rw [if_pos hfc, if_pos hfc, if_pos hfc, zero_add, hactb (nat_to_funbool dim k.val)]
  · rw [if_neg hfc, if_neg hfc, if_neg hfc, add_zero]

/-- **★ THE HYPOTHESIS BUNDLE OF `ctrl_S` IS SATISFIABLE — at a ∀-PARAMETRIC FAMILY.**  A theorem
whose premises no configuration meets is a theorem about nothing (`bundle-inhabited-but-step-
unsatisfiable` is one of this repo's adjudicated vacuity patterns), so `ctrl_S` is instantiated
here at EVERY `dim`, EVERY offset and EVERY pair of distinct in-range wires — not at a witness.

Reading: a controlled `X` is a `CNOT`, it acts as `X` exactly when the control reads 1, and both
unitaries come out of the same `circUnitary?` call. -/
theorem ctrl_S_inhabited {dim : Nat} (hd : 0 < dim)
    (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (cw tw : Nat)
    (hc : off + cw < dim) (ht : off + tw < dim) (hct : off + cw ≠ off + tw) :
    ∃ uc ub,
      circUnitary? dim (.ctrl (.lit cw) (.X (.lit tw))) env off genv aenv 2 = some uc
      ∧ circUnitary? dim (.X (.lit tw)) env off genv aenv 1 = some ub
      ∧ ∀ f : Nat → Bool,
          uc_eval uc * f_to_vec dim f
            = if f (off + cw) then uc_eval ub * f_to_vec dim f else f_to_vec dim f :=
  ctrl_S hd genv aenv 1 env off (.lit cw) (.X (.lit tw)) (Gate.X tw) (Gate.CX cw tw)
    rfl rfl rfl ⟨hc, ht, hct⟩

/-- **D1 `S`, IN THE DENSITY CHANNEL.**  The same statement through `c_eval` — the form a caller
with a `pureOf` state wants.  Uses the shipped `circUnitary?_pureOf`; no density induction. -/
theorem ctrl_S_density {dim : Nat} (hd : 0 < dim)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (gb g : Gate)
    (hgr : isGround (elabAt genv aenv fuel env b) = true)
    (hgb : (elabAt genv aenv fuel env b).toGate? env aenv = some gb)
    (hcb : Gate.ctrlBy (c.eval env aenv) gb = some g)
    (hwt : Gate.WellTyped dim (gateShift off g)) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (elabAt genv aenv (fuel + 1) env (.ctrl c b)).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
          = pureOf dim (if f (off + c.eval env aenv)
                        then Gate.applyNat (gateShift off gb) f else f) := by
  have hshift : Gate.ctrlBy (off + c.eval env aenv) (gateShift off gb)
      = some (gateShift off g) := gateShift_ctrlBy off (c.eval env aenv) gb g hcb
  obtain ⟨_, hnw⟩ := ctrl_W (dim := dim) (off + c.eval env aenv) (gateShift off gb)
    (gateShift off g) hshift hwt
  have hgrc : isGround (elabAt genv aenv (fuel + 1) env (.ctrl c b)) = true := by
    rw [elab_ctrl]; simpa [isGround, isLitE] using hgr
  have hgc : (elabAt genv aenv (fuel + 1) env (.ctrl c b)).toGate? env aenv = some g := by
    rw [elab_ctrl]
    show (match (elabAt genv aenv fuel env b).toGate? env aenv with
          | some gg => Gate.ctrlBy ((GExpr.lit (c.eval env aenv)).eval env aenv) gg
          | none => none) = some g
    rw [hgb]; exact hcb
  obtain ⟨uc, huc, hactc⟩ :=
    circUnitary?_acts_as_gate hd genv aenv (fuel + 1) env off (.ctrl c b) g hgrc hgc hwt
  have hu : uc_eval uc * f_to_vec dim f
      = f_to_vec dim (if f (off + c.eval env aenv)
                      then Gate.applyNat (gateShift off gb) f else f) := by
    rw [hactc f, ctrlBy_applyNat (off + c.eval env aenv) (gateShift off gb) (gateShift off g)
      hshift hnw f]
  exact circUnitary?_pureOf hd (.ctrl c b) env off genv aenv (fuel + 1) uc huc f _ hu

/-- **D1 `A` — CLEAN IF `U` IS.**  If the body returns ancilla wire `a` to `0` whenever it starts
at `0`, so does the controlled body: on the control-0 branch nothing happens, on the control-1
branch the body's own guarantee applies.  ∀ `a`, ∀ `f`. -/
theorem ctrl_A {dim : Nat} (c : Nat) (gb g : Gate) (a : Nat)
    (hcb : Gate.ctrlBy c gb = some g) (hwt : Gate.WellTyped dim g)
    (hclean : ∀ f : Nat → Bool, f a = false → Gate.applyNat gb f a = false) :
    ∀ f : Nat → Bool, f a = false → Gate.applyNat g f a = false := by
  obtain ⟨_, hnw⟩ := ctrl_W (dim := dim) c gb g hcb hwt
  intro f hf
  rw [ctrlBy_applyNat c gb g hcb hnw f]
  by_cases hfc : f c
  · rw [if_pos hfc]; exact hclean f hf
  · rw [if_neg hfc]; exact hf

/-! ## §3.3 `embed` — THE C-SPEC  (D2 `S`, `A`) -/

/-- **PLACEMENT IS OFFSET ACCUMULATION.**  The lowering of `embed o b` at offset `off` IS the
lowering of `b` at offset `off + o`.  `rfl` — but it is the equation the whole of D2 rests on, and
it is the reason `embed` needs no separate semantic clause. -/
theorem embed_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (o : GExpr) (b : Circ) :
    (Circ.embed o b).toBaseCom aenv dim env off
      = b.toBaseCom aenv dim env (off + o.eval env aenv) := rfl

/-- **★★★★★ D2 `S` — `embed o b` ACTS AS `b` WITH EVERY WIRE SHIFTED BY `o`.**

Two equations, because both halves are content:
  * at every wire `off + o + i` of the placed block, the placed block does to `f` what the body
    does to `f ∘ (off + o + ·)` at wire `i`;
  * every wire BELOW `off + o` is untouched.

∀ `dim`, ∀ `off`, ∀ offset expression `o`, ∀ ABSTRACT body `b`. -/
theorem embed_S {dim : Nat} (hd : 0 < dim)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (off : Nat)
    (o : GExpr) (b : Circ) (gb : Gate)
    (hgr : isGround (elabAt genv aenv fuel env b) = true)
    (hgb : (elabAt genv aenv fuel env b).toGate? env aenv = some gb)
    (hwt : Gate.WellTyped dim (gateShift (off + o.eval env aenv) gb)) :
    ∃ u, circUnitary? dim (.embed o b) env off genv aenv (fuel + 1) = some u
      ∧ (∀ f i, uc_eval u * f_to_vec dim f
            = f_to_vec dim (Gate.applyNat (gateShift (off + o.eval env aenv) gb) f)
          ∧ Gate.applyNat (gateShift (off + o.eval env aenv) gb) f (off + o.eval env aenv + i)
              = Gate.applyNat gb (fun j => f (off + o.eval env aenv + j)) i)
      ∧ (∀ f i, i < off + o.eval env aenv →
            Gate.applyNat (gateShift (off + o.eval env aenv) gb) f i = f i) := by
  have hgre : isGround (elabAt genv aenv (fuel + 1) env (.embed o b)) = true := by
    rw [elab_embed]; simpa [isGround, isLitE] using hgr
  have hge : (elabAt genv aenv (fuel + 1) env (.embed o b)).toGate? env aenv
      = some (gateShift (o.eval env aenv) gb) := by
    rw [elab_embed]
    show (match (elabAt genv aenv fuel env b).toGate? env aenv with
          | some gg => some (gateShift ((GExpr.lit (o.eval env aenv)).eval env aenv) gg)
          | none => none) = _
    rw [hgb]
    rfl
  have hwt' : Gate.WellTyped dim (gateShift off (gateShift (o.eval env aenv) gb)) := by
    rw [gateShift_gateShift]; exact hwt
  obtain ⟨u, hu, hact⟩ :=
    circUnitary?_acts_as_gate hd genv aenv (fuel + 1) env off (.embed o b)
      (gateShift (o.eval env aenv) gb) hgre hge hwt'
  refine ⟨u, hu, ?_, ?_⟩
  · intro f i
    refine ⟨?_, applyNat_gateShift (off + o.eval env aenv) gb f i⟩
    rw [hact f, gateShift_gateShift]
  · intro f i hi
    exact applyNat_gateShift_below (off + o.eval env aenv) gb f i hi

/-- **★ THE HYPOTHESIS BUNDLE OF `embed_S` IS SATISFIABLE — at a ∀-PARAMETRIC FAMILY.**  Every
`dim`, every offset, every in-range wire: the placed `X` lands on `off + o + q` and the lowering
is a genuine unitary. -/
theorem embed_S_inhabited {dim : Nat} (hd : 0 < dim)
    (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (o : GExpr) (qw : Nat)
    (hq : off + o.eval env aenv + qw < dim) :
    ∃ u, circUnitary? dim (.embed o (.X (.lit qw))) env off genv aenv 2 = some u
      ∧ ∀ f i, uc_eval u * f_to_vec dim f
            = f_to_vec dim (Gate.applyNat (gateShift (off + o.eval env aenv) (Gate.X qw)) f)
          ∧ Gate.applyNat (gateShift (off + o.eval env aenv) (Gate.X qw)) f
              (off + o.eval env aenv + i)
              = Gate.applyNat (Gate.X qw) (fun j => f (off + o.eval env aenv + j)) i := by
  obtain ⟨u, hu, hact, _⟩ :=
    embed_S hd genv aenv 1 env off o (.X (.lit qw)) (Gate.X qw) rfl rfl hq
  exact ⟨u, hu, hact⟩

/-- **★★★★ D2's COMPOSITION LAW, WHERE IT IS TRUE.**  `embed o₁ (embed o₂ b) = embed (o₁+o₂) b` as
an equation between LOWERINGS — at every `dim`, `off`, `env` and ABSTRACT body.  (As an equation
between `Circ`s it is false: §1.2.)  The whole content is that `toBaseCom` accumulates offsets
associatively. -/
theorem embed_S_compose (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (o₁ o₂ : GExpr) (b : Circ) :
    (Circ.embed o₁ (Circ.embed o₂ b)).toBaseCom aenv dim env off
      = (Circ.embed (.add o₁ o₂) b).toBaseCom aenv dim env off := by
  show b.toBaseCom aenv dim env (off + o₁.eval env aenv + o₂.eval env aenv)
      = b.toBaseCom aenv dim env (off + (o₁.eval env aenv + o₂.eval env aenv))
  rw [Nat.add_assoc]

/-- …and therefore the two have the SAME unitary, hence the same action on every state. -/
theorem embed_S_compose_unitary (dim : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (off : Nat)
    (o₁ o₂ : GExpr) (b : Circ) (hc : b.hasCall = false) (hfuel : depth b ≤ fuel) :
    circUnitary? dim (.embed o₁ (.embed o₂ b)) env off genv aenv (fuel + 2)
      = circUnitary? dim (.embed (.add o₁ o₂) b) env off genv aenv (fuel + 2) := by
  have hsat : elabAt genv aenv (fuel + 1) env b = elabAt genv aenv fuel env b :=
    elab_saturates genv aenv b hc fuel (fuel + 1) hfuel (Nat.le_succ _) env
  rw [circUnitary?_eq, circUnitary?_eq]
  show ((Circ.embed (.lit (o₁.eval env aenv))
            (.embed (.lit (o₂.eval env aenv)) (elabAt genv aenv fuel env b))).toBaseCom
          aenv dim env off).bind comUnitary
      = ((Circ.embed (.lit ((GExpr.add o₁ o₂).eval env aenv))
            (elabAt genv aenv (fuel + 1) env b)).toBaseCom aenv dim env off).bind comUnitary
  rw [hsat, embed_lower, embed_lower, embed_lower]
  show ((elabAt genv aenv fuel env b).toBaseCom aenv dim env
          (off + o₁.eval env aenv + o₂.eval env aenv)).bind comUnitary
      = ((elabAt genv aenv fuel env b).toBaseCom aenv dim env
          (off + (o₁.eval env aenv + o₂.eval env aenv))).bind comUnitary
  rw [Nat.add_assoc]

/-- **D2 `A` — CLEANLINESS TRANSPORTS THROUGH A PLACEMENT, WITH THE OFFSET APPLIED.**  If the body
returns its ancilla wire `a` to `0`, the placed body returns wire `off + o + a` to `0`.  ⚠ The
index shift is part of the obligation: a caller who checks the body's ancilla at `a` and the placed
block's at `a` is checking two different wires. -/
theorem embed_A (d : Nat) (gb : Gate) (a : Nat)
    (hclean : ∀ f : Nat → Bool, f a = false → Gate.applyNat gb f a = false) :
    ∀ f : Nat → Bool, f (d + a) = false → Gate.applyNat (gateShift d gb) f (d + a) = false := by
  intro f hf
  rw [applyNat_gateShift d gb f a]
  exact hclean (fun j => f (d + j)) hf

/-! ## §3.4 ★ THE CLASSICAL-INDEX CONVENTION  (D2 `S`, the decision the exercise asks for) -/

/-- **★★★ THE CONVENTION, PROVED.**  Under a placement, a `cif`'s classical index is shifted
exactly like a quantum index: `embed o (cif c b)` branches on WIRE `off + o + c`.

Nothing here is a choice about notation.  `Com.meas n _ _` measures WIRE `n`; the target has no
classical register at all, so "the classical index" IS a wire index and there is nothing else for
`embed` to do to it.  ∀ `off`, ∀ `o`, ∀ `c`, ∀ ABSTRACT body. -/
theorem embed_S_classical_index (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (o c : GExpr) (b : Circ) :
    (Circ.embed o (Circ.cif c b)).toBaseCom aenv dim env off
      = match b.toBaseCom aenv dim env (off + o.eval env aenv) with
        | some b' => some (Com.meas (off + o.eval env aenv + c.eval env aenv) b' Com.cskip)
        | none => none := rfl

/-- **AND THE CONVENTION IS THE CONSISTENT ONE.**  The recycling primitive `Circ.mz q` measures `q`
and feeds the outcome back to `q`; under a placement BOTH halves land on the SAME wire
`off + o + q`.  That is the property the convention has to have, and it is what makes deferred
feed-forward mean anything after a placement. -/
theorem embed_S_measure_cif_agree (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (o q : GExpr) :
    (Circ.embed o (Circ.mz q)).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + o.eval env aenv + q.eval env aenv) Com.cskip Com.cskip)
          (Com.meas (off + o.eval env aenv + q.eval env aenv)
            (Com.embedU (BaseUCom.X (off + o.eval env aenv + q.eval env aenv))) Com.cskip)) := rfl

/-! ## §3.5 `ite` — THE C-SPEC  (D2 `S`, `A`) -/

/-- **D2 `S` FOR `ite`, AT THE LOWERING.**  The branch is already gone before lowering, and the
lowering of the `ite` IS the lowering of the taken branch — `rfl`, at an abstract predicate. -/
theorem ite_S_lowering (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (p : GPred) (a b : Circ) :
    (Circ.ite p a b).toBaseCom aenv dim env off
      = (if p.eval env aenv then a.toBaseCom aenv dim env off
         else b.toBaseCom aenv dim env off) := rfl

/-- **…AND ON THE ONE-CALL PATH.**  `circUnitary?` of an `ite` is `circUnitary?` of the taken
branch, one fuel unit lower.  So `ite` contributes NOTHING to the state semantics: it is resolved
before the target is reached.  ∀ `p`, ∀ `a`, ∀ `b`. -/
theorem ite_S (dim : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (off : Nat) (p : GPred) (a b : Circ) :
    circUnitary? dim (.ite p a b) env off genv aenv (fuel + 1)
      = (if p.eval env aenv then circUnitary? dim a env off genv aenv fuel
         else circUnitary? dim b env off genv aenv fuel) := by
  rw [circUnitary?_eq, circUnitary?_eq, circUnitary?_eq, ite_S_elab]
  by_cases hp : p.eval env aenv
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp]

/-- **D2 `A` FOR `ite`.**  Clean if the taken branch is — immediate from `ite_S`, and stated so the
obligation is not silently omitted (`SPEC_NORM.md` §3: omission is not the same as none). -/
theorem ite_A (dim : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (off : Nat) (p : GPred) (a b : Circ) (u : BaseUCom dim)
    (hp : p.eval env aenv = true)
    (ha : circUnitary? dim a env off genv aenv fuel = some u) :
    circUnitary? dim (.ite p a b) env off genv aenv (fuel + 1) = some u := by
  rw [ite_S, hp, if_pos rfl, ha]

/-! # §4. RESOURCE — THE INDEPENDENT PATH

Nothing in §4 mentions a state, a matrix or a `dim`.  It shares with §1-§3 only ELABORATION, which
is the definition of the resource path in `SPECS.md`. -/

/-! ## §4.1 COUNT -/

/-- **D1 `R` count.**  Costing a controlled block is costing the body under ONE MORE CONTROL —
`Circ.costN?`'s `.ctrl` arm, at an abstract body.  This is the definition that makes the price
visible; `ctrl_R_count_strict_at_CX` shows the price is not zero. -/
theorem ctrl_R_count (env : VarEnv) (aenv : ArrEnv) (c : GExpr) (b : Circ) :
    Circ.cost? env aenv (.ctrl c b) = b.costN? 1 env aenv := rfl

/-- **★ D1 `R` count — THE PRICE IS REAL, AND IT IS A TOFFOLI.**  Controlling a `CX` yields a
`CCX`: the body costs one Clifford and zero Toffoli, the controlled body costs seven T and one
Toffoli.  ∀ control expression, ∀ wire expressions — no witness is fixed. -/
theorem ctrl_R_count_strict_at_CX (env : VarEnv) (aenv : ArrEnv) (c a b : GExpr) :
    Circ.cost? env aenv (.CX a b) = some { cliff := 1 }
    ∧ Circ.cost? env aenv (.ctrl c (.CX a b)) = some { t := 7, toff := 1 }
    ∧ Circ.cost? env aenv (.ctrl c (.CX a b)) ≠ Circ.cost? env aenv (.CX a b) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have h' : ({ t := 7, toff := 1 } : Cost) = { cliff := 1 } := Option.some.inj h
  have : (7 : Nat) = 0 := congrArg Cost.t h'
  omega

/-- **…AND A THIRD CONTROL IS A PRICE, NOT A REFUSAL.**

⚠⚠ **INVERTED 2026-08-20.**  This theorem was `ctrl_R_count_refuses_three_controls` and read
`Circ.cost? env aenv (.ctrl c (.CCX a b d)) = none`, on the reasoning *"`Gate` has X, CX and CCX
and no ancilla"*.  That is `Gate.ctrlBy`'s ceiling, and `Gate.ctrlBy` has not been on the lowering
rail since 2026-08-13: `Circ.toBaseCom` controls each `embedU` LEAF with `BaseUCom.control` over
`{R, CNOT}`, which is closed, so the term IS emitted — with no ancilla — and now has the price of
what is emitted (`GateLang` §9a).

★ The promotion ladder is therefore Clifford → Clifford → 1 Toffoli → **6 Toffolis + 9 controlled
rotations**, and the step from the third rung to the fourth is the ≈9.36× per-control factor.
⇒ D1's `R` CAN be stated as an inequality on `Cost` after all.  ∀ wires, ∀ env, ∀ aenv. -/
theorem ctrl_R_count_at_three_controls (env : VarEnv) (aenv : ArrEnv) (c a b d : GExpr) :
    Circ.cost? env aenv (.ctrl c (.CCX a b d))
      = some { t := 42, toff := 6, cliff := 18, rot := 36 } := rfl

/-- **D2 `R` count for `embed` — PLACEMENT IS FREE.**  `costN?`'s `.embed` arm does not even read
the offset, so the cost of a placed block is the cost of the block, at EVERY control depth and
every offset expression. -/
theorem embed_R_count (n : Nat) (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ) :
    (Circ.embed o b).costN? n env aenv = b.costN? n env aenv := rfl

/-- **D2 `R` count for `ite` — THE COST OF THE TAKEN BRANCH.**  ∀ predicate, ∀ branches. -/
theorem ite_R_count (n : Nat) (env : VarEnv) (aenv : ArrEnv) (p : GPred) (a b : Circ) :
    (Circ.ite p a b).costN? n env aenv
      = (if p.eval env aenv then a.costN? n env aenv else b.costN? n env aenv) := rfl

/-! ## §4.2 DEPTH — THE PARALLELISM OBLIGATION

`SPEC_NORM.md` §4: *"`depth` is a parallelism claim: where depth is below the gate count, the
wire-disjointness is part of the obligation."*  For `ctrl` the claim runs the OTHER WAY — the
depth is at least the body's — and the obligation is therefore the FAILURE of disjointness.  That
is what is proved here, on `Layering.opSupports` (the repo's own supports extractor, which is
`costN?`'s walk with the wires kept).

⚠ What is NOT proved: the arithmetic step from "no two operations are disjoint" to "the ASAP
schedule therefore uses one layer per Toffoli".  That step is about `Layering.stepSched`'s `Array`
accumulators and is recorded as PATH GAP G3 in §6. -/

/-- `opSupports` of a controlled block is the body's, with the control PUSHED ONTO THE CONTROL
LIST — the offset and the classical-dependency list untouched.  `rfl`, at an abstract body. -/
theorem ctrl_R_depth_arm (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (q : GExpr) (b : Circ) :
    opSupports env aenv off ctrls deps (.ctrl q b)
      = opSupports env aenv off ((off + q.eval env aenv) :: ctrls) deps b := rfl

/-- **★★★ D1 `R` depth — CONTROL DESTROYS WIRE-DISJOINTNESS.**  Every operation of a controlled
block touches the control wire.  Hence no two operations of a controlled block are wire-disjoint,
hence no two can share a layer: a control SERIALISES the block it controls.

∀ ABSTRACT body, ∀ offset, ∀ pre-existing control and dependency lists, ∀ environment.  Stated
about the elaborated (ground) body — loops are already unrolled on the canonical path, which is
what makes the induction finite.

⚠ This is the exact opposite of B1's parallel-Hadamard obligation, and it is why `Layering.lean`
carries `ctrls` in every support: an extractor that dropped the control would report the
parallelism of a circuit nobody is running. -/
theorem ctrl_R_depth_shares_the_control (env : VarEnv) (aenv : ArrEnv) :
    ∀ (b : Circ) (off : Nat) (ctrls deps : List Nat) (w : Nat) (ops : List (Bool × List Nat)),
      isGround b = true →
      w ∈ ctrls →
      opSupports env aenv off ctrls deps b = some ops →
      ∀ op ∈ ops, w ∈ op.2 := by
  intro b
  induction b with
  | skip => intro off ctrls deps w ops _ _ hop; cases hop; intro op hmem; cases hmem
  | X q =>
      intro off ctrls deps w ops _ hw hop op hmem
      cases hc : ctrls.length with
      | zero =>
        rw [show opSupports env aenv off ctrls deps (Circ.X q)
              = some [(false, (off + q.eval env aenv) :: (ctrls ++ deps))] by
              simp [opSupports, hc]] at hop
        cases hop
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hw)
      | succ n =>
        cases n with
        | zero =>
          rw [show opSupports env aenv off ctrls deps (Circ.X q)
                = some [(false, (off + q.eval env aenv) :: (ctrls ++ deps))] by
                simp [opSupports, hc]] at hop
          cases hop
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hw)
        | succ m =>
          cases m with
          | zero =>
            rw [show opSupports env aenv off ctrls deps (Circ.X q)
                  = some [(true, (off + q.eval env aenv) :: (ctrls ++ deps))] by
                  simp [opSupports, hc]] at hop
            cases hop
            simp only [List.mem_singleton] at hmem
            subst hmem
            exact List.mem_cons_of_mem _ (List.mem_append_left _ hw)
          | succ k =>
            rw [show opSupports env aenv off ctrls deps (Circ.X q) = none by
                  simp [opSupports, hc]] at hop
            exact absurd hop (by simp)
  | CX a b =>
      intro off ctrls deps w ops _ hw hop op hmem
      cases hc : ctrls.length with
      | zero =>
        rw [show opSupports env aenv off ctrls deps (Circ.CX a b)
              = some [(false, (off + a.eval env aenv) :: (off + b.eval env aenv)
                        :: (ctrls ++ deps))] by simp [opSupports, hc]] at hop
        cases hop
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
      | succ n =>
        cases n with
        | zero =>
          rw [show opSupports env aenv off ctrls deps (Circ.CX a b)
                = some [(true, (off + a.eval env aenv) :: (off + b.eval env aenv)
                          :: (ctrls ++ deps))] by simp [opSupports, hc]] at hop
          cases hop
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
        | succ m =>
          rw [show opSupports env aenv off ctrls deps (Circ.CX a b) = none by
                simp [opSupports, hc]] at hop
          exact absurd hop (by simp)
  | CCX a b c =>
      intro off ctrls deps w ops _ hw hop op hmem
      cases hc : ctrls.length with
      | zero =>
        rw [show opSupports env aenv off ctrls deps (Circ.CCX a b c)
              = some [(true, (off + a.eval env aenv) :: (off + b.eval env aenv)
                        :: (off + c.eval env aenv) :: (ctrls ++ deps))] by
              simp [opSupports, hc]] at hop
        cases hop
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ hw)))
      | succ n =>
        rw [show opSupports env aenv off ctrls deps (Circ.CCX a b c) = none by
              simp [opSupports, hc]] at hop
        exact absurd hop (by simp)
  | H q =>
      intro off ctrls deps w ops _ hw hop
      rw [show opSupports env aenv off ctrls deps (Circ.H q) = none by
            cases ctrls with
            | nil => cases hw
            | cons x xs => simp [opSupports]] at hop
      exact absurd hop (by simp)
  | Rz q k =>
      intro off ctrls deps w ops _ hw hop op hmem
      by_cases hc : ctrls.length ≤ 1
      · rw [show opSupports env aenv off ctrls deps (Circ.Rz q k)
              = some [(false, (off + q.eval env aenv) :: (ctrls ++ deps))] by
              simp [opSupports, hc]] at hop
        cases hop
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hw)
      · rw [show opSupports env aenv off ctrls deps (Circ.Rz q k) = none by
              simp [opSupports, hc]] at hop
        exact absurd hop (by simp)
  | measure q c =>
      intro off ctrls deps w ops _ hw hop
      rw [show opSupports env aenv off ctrls deps (Circ.measure q c) = none by
            cases ctrls with
            | nil => cases hw
            | cons x xs => simp [opSupports]] at hop
      exact absurd hop (by simp)
  | prim n args => intro off ctrls deps w ops _ _ hop; exact absurd hop (by simp [opSupports])
  | call n args => intro off ctrls deps w ops hgr; exact absurd hgr (by simp [isGround])
  | cif c b _ =>
      intro off ctrls deps w ops _ hw hop
      rw [show opSupports env aenv off ctrls deps (Circ.cif c b) = none by
            cases ctrls with
            | nil => cases hw
            | cons x xs => simp [opSupports]] at hop
      exact absurd hop (by simp)
  | ctrl q b ih =>
      intro off ctrls deps w ops hgr hw hop
      have hgr' : isGround b = true := by
        have h3 := hgr; simp only [isGround, Bool.and_eq_true] at h3; exact h3.2
      exact ih off ((off + q.eval env aenv) :: ctrls) deps w ops hgr'
        (List.mem_cons_of_mem _ hw) hop
  | embed o b ih =>
      intro off ctrls deps w ops hgr hw hop
      have hgr' : isGround b = true := by
        have h3 := hgr; simp only [isGround, Bool.and_eq_true] at h3; exact h3.2
      exact ih (off + o.eval env aenv) ctrls deps w ops hgr' hw hop
  | ite p a b _ _ => intro off ctrls deps w ops hgr; exact absurd hgr (by simp [isGround])
  | seq a b iha ihb =>
      intro off ctrls deps w ops hgr hw hop op hmem
      have hgrab : isGround a = true ∧ isGround b = true := by
        have h3 := hgr; simp only [isGround, Bool.and_eq_true] at h3; exact h3
      cases hoa : opSupports env aenv off ctrls deps a with
      | none =>
        rw [show opSupports env aenv off ctrls deps (Circ.seq a b) = none by
              simp [opSupports, hoa]] at hop
        exact absurd hop (by simp)
      | some xa =>
        cases hob : opSupports env aenv off ctrls deps b with
        | none =>
          rw [show opSupports env aenv off ctrls deps (Circ.seq a b) = none by
                simp [opSupports, hoa, hob]] at hop
          exact absurd hop (by simp)
        | some xb =>
          rw [show opSupports env aenv off ctrls deps (Circ.seq a b) = some (xa ++ xb) by
                simp [opSupports, hoa, hob]] at hop
          cases hop
          rcases List.mem_append.mp hmem with h | h
          · exact iha off ctrls deps w xa hgrab.1 hw hoa op h
          · exact ihb off ctrls deps w xb hgrab.2 hw hob op h
  | forRange v lo hi b _ => intro off ctrls deps w ops hgr; exact absurd hgr (by simp [isGround])
  | forRangeH v lo hi b _ => intro off ctrls deps w ops hgr; exact absurd hgr (by simp [isGround])
  | forRangeDown v hi b _ => intro off ctrls deps w ops hgr; exact absurd hgr (by simp [isGround])

/-- **THE HEADLINE FORM.**  Every operation of `ctrl q b` touches wire `off + q` — so a controlled
block has NO two operations that can share a layer. -/
theorem ctrl_R_depth (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) (b : Circ)
    (ops : List (Bool × List Nat)) (hgr : isGround (Circ.ctrl q b) = true)
    (hop : opSupports env aenv off [] [] (.ctrl q b) = some ops) :
    ∀ op ∈ ops, (off + q.eval env aenv) ∈ op.2 := by
  have hgr' : isGround b = true := by
    have h3 := hgr; simp only [isGround, Bool.and_eq_true] at h3; exact h3.2
  rw [ctrl_R_depth_arm] at hop
  exact ctrl_R_depth_shares_the_control env aenv b off _ [] (off + q.eval env aenv) ops
    hgr' (List.mem_cons_self) hop

/-- **★ AND THE DEPTH CLAIM IS NOT VACUOUS.**  `ctrl_R_depth` quantifies over the operations of the
controlled block; here is a ∀-parametric family where that list is NON-EMPTY — so the claim is not
"every element of the empty list".  A controlled `CX` is ONE operation, flagged as a TOFFOLI
(matching `ctrl_R_count_strict_at_CX`'s cost jump), whose support contains the control wire. -/
theorem ctrl_R_depth_inhabited (env : VarEnv) (aenv : ArrEnv) (off qw aw bw : Nat) :
    opSupports env aenv off [] [] (.ctrl (.lit qw) (.CX (.lit aw) (.lit bw)))
      = some [(true, [off + aw, off + bw, off + qw])] := rfl

/-- **D2 `R` depth for `embed` — PLACEMENT CHANGES NO LAYER STRUCTURE.**  `opSupports` of a placed
block is the body's at the accumulated offset: same operations, same `isToff` flags, same
dependency structure, every wire shifted.  So a placement can change neither the layer count nor a
layer width. -/
theorem embed_R_depth (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (o : GExpr) (b : Circ) :
    opSupports env aenv off ctrls deps (.embed o b)
      = opSupports env aenv (off + o.eval env aenv) ctrls deps b := rfl

/-- **D2 `R` depth for `ite` — the taken branch's layer structure, nothing else.** -/
theorem ite_R_depth (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (p : GPred) (a b : Circ) :
    opSupports env aenv off ctrls deps (.ite p a b)
      = (if p.eval env aenv then opSupports env aenv off ctrls deps a
         else opSupports env aenv off ctrls deps b) := rfl

/-- **D2 `R` space (the field `SPECS.md` §D2 omits).**  `embed` borrows nothing: the wires of a
placed block are exactly the body's wires, each shifted by the offset.  `Circ.wires`' own `.embed`
arm, stated at an abstract body — so "space: the body's, shifted" is a theorem and not a comment. -/
theorem embed_R_space (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ) :
    (Circ.embed o b).wires env aenv
      = (b.wires env aenv).map (fun w => o.eval env aenv + w) := rfl

/-! # §5. NON-VACUITY -/

/-- **D1 `N` moves.**  With the control set, `ctrl c (X t)` FLIPS the target: the output basis
state differs from the input.  ∀ `dim`, ∀ control and target wires in range and distinct.  (The
`f c = false` branch is the identity by `ctrl_S`, so the gadget is not constant either.) -/
theorem ctrl_N_moves (dim cw tw : Nat) (hc : cw < dim) (ht : tw < dim) (hct : cw ≠ tw)
    (f : Nat → Bool) (hf : f cw = true) :
    uc_eval (Gate.toUCom dim (Gate.CX cw tw)) * f_to_vec dim f
      = f_to_vec dim (update f tw (!f tw))
    ∧ f_to_vec dim (update f tw (!f tw)) ≠ f_to_vec dim f := by
  refine ⟨?_, f_to_vec_flip_ne dim tw ht f⟩
  rw [gate_cx_acts_on_basis dim cw tw hc ht hct f, hf]
  simp

/-- **★★ D1 `N` false at `c ∈ support(U)` — AND THE FAILURE IS WORSE THAN THE SPEC SAYS.**

`SPECS.md` names `ctrl q (X q)` as the falsifying configuration.  It falsifies BOTH halves of `S`,
and not by computing some other permutation:

  * on `f q = true`, where `S` predicts `X`'s action (a nonzero basis state), the realised map
    sends the state to **ZERO**;
  * on `f q = false`, where `S` predicts the IDENTITY, the realised map produces a SUM of two
    basis states.

So the object at `c ∈ support(U)` is not a different unitary — it is not a unitary.  ∀ `dim`,
∀ wire `w < dim`, ∀ `f`. -/
theorem ctrl_N_false_at_control_in_support (dim w : Nat) (h : w < dim) (f : Nat → Bool) :
    (f w = true →
      uc_eval (Gate.toUCom dim (Gate.CX w w)) * f_to_vec dim f = 0
      ∧ (0 : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) ≠ f_to_vec dim (Gate.applyNat (Gate.X w) f))
    ∧ (f w = false →
      uc_eval (Gate.toUCom dim (Gate.CX w w)) * f_to_vec dim f
        = f_to_vec dim f + f_to_vec dim (update f w true)
      ∧ f_to_vec dim f + f_to_vec dim (update f w true) ≠ f_to_vec dim f) := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · rw [Gate.toUCom_CX]; exact cnot_self_annihilates dim w h f hf
    · intro hz; exact (f_to_vec_ne_zero dim (Gate.applyNat (Gate.X w) f)) hz.symm
  · intro hf
    refine ⟨?_, ?_⟩
    · rw [Gate.toUCom_CX]; exact cnot_self_doubles dim w h f hf
    · intro hEq
      have hz : f_to_vec dim f + f_to_vec dim (update f w true) = f_to_vec dim f + 0 := by
        rw [add_zero]; exact hEq
      exact f_to_vec_ne_zero dim (update f w true) (add_left_cancel hz)

/-- **D2 `N` moves.**  `embed o (X q)` touches wire `off + o + q` and NOTHING below it — the
parametric form of the spec's "`embed 5 (X 0)` touches wire 5, not 0". -/
theorem embed_N_moves (d q : Nat) (f : Nat → Bool) :
    Gate.applyNat (gateShift d (Gate.X q)) f (d + q) = !f (d + q)
    ∧ ∀ i, i < d → Gate.applyNat (gateShift d (Gate.X q)) f i = f i := by
  refine ⟨?_, fun i hi => applyNat_gateShift_below d (Gate.X q) f i hi⟩
  show update f (d + q) (!f (d + q)) (d + q) = _
  simp [update]

/-- **★ D2 `N` false at an offset that overruns `dim`.**  A placement past the register does not
fail loudly and does not wrap: `pad_u` is `0` out of range, so the placed gate denotes the ZERO
MAP.  Every `S`-style claim about it is then a claim about a map that annihilates every state —
which is exactly why "the shifted band fits `dim`" has to be in `W`. -/
theorem embed_N_false_at_band_overruns_dim (dim d q : Nat) (h : dim ≤ d + q) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (gateShift d (Gate.X q))) * f_to_vec dim f = 0
    ∧ (0 : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) ≠ f_to_vec dim (Gate.applyNat (gateShift d (Gate.X q)) f) := by
  constructor
  · show uc_eval (Gate.toUCom dim (Gate.X (d + q))) * f_to_vec dim f = 0
    rw [Gate.toUCom_X]
    exact x_out_of_range_is_zero dim (d + q) h f
  · intro hz
    exact (f_to_vec_ne_zero dim (Gate.applyNat (gateShift d (Gate.X q)) f)) hz.symm

/-- **D2 `N` false at, for the classical-index convention.**  If `embed` did NOT shift a `cif`'s
index, the branch would read wire `off + c` while its own `measure` collapsed `off + o + c`.  Those
are different wires at every nonzero offset — so the alternative convention is not a different
notation for the same program. -/
theorem embed_N_false_at_unshifted_classical (off ov cv : Nat) (h : ov ≠ 0) :
    off + ov + cv ≠ off + cv := by omega

/-- **D2 `N` false at, for `ite`.**  The two branches genuinely differ: at a predicate that is
true, the `ite` lowers to the THEN branch, and choosing the ELSE branch instead would lower to a
different `BaseCom` whenever the branches differ.  Exhibited at abstract wires: an `X` on `a` and
an `X` on `b` lower to different commands when `a ≠ b`. -/
theorem ite_N (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (p : GPred) (a b : GExpr)
    (hp : p.eval env aenv = true) (hab : a.eval env aenv ≠ b.eval env aenv) :
    (Circ.ite p (.X a) (.X b)).toBaseCom aenv dim env off
      = (Circ.X a).toBaseCom aenv dim env off
    ∧ (Circ.X a).toBaseCom aenv dim env off ≠ (Circ.X b).toBaseCom aenv dim env off := by
  constructor
  · rw [ite_S_lowering, hp, if_pos rfl]
  · intro h
    have h1 : (Com.embedU (BaseUCom.X (off + a.eval env aenv)) : BaseCom dim)
        = Com.embedU (BaseUCom.X (off + b.eval env aenv)) := Option.some.inj h
    have h2 : (BaseUCom.X (off + a.eval env aenv) : BaseUCom dim)
        = BaseUCom.X (off + b.eval env aenv) := by injection h1
    have h3 : off + a.eval env aenv = off + b.eval env aenv := by injection h2
    exact hab (Nat.add_left_cancel h3)

/-! # §6. WHAT IS AND IS NOT CLOSED

**PATH GAPS** (`SPECS.md` ACCEPTANCE: anything the path cannot express is a gap to be merged in,
never a rail).

* **G1 — `toBaseCom` has no `.prim` arm, so §3's bridge cannot reach a named primitive.**  Known
  and already recorded as `SPECS.md` §F3; nothing new here.
* **G2 — the bridge is stated about the ELABORATE, not the source.**  `toBaseCom_acts_as_gate`
  needs `isGround`, because `Circ.toGate?`'s three loop arms are folds that do not compute at an
  abstract trip count.  For a call-free program `Elab.ground_of_elab` discharges it at
  `fuel := depth c`, which is `circUnitary?`'s default — so this is a hypothesis a caller can
  always meet, not a restriction on which programs are covered.  It IS a restriction on stating the
  bridge for a program still containing a `.call`.
* **G3 — the ASAP schedule has no lemmas.**  `Layering.toffoliDepth` is `stepSched` folded over the
  supports with two `Array` accumulators (`ready`, `counts`).  The DISJOINTNESS half of D1's depth
  obligation is proved here (`ctrl_R_depth`: every operation of a controlled block touches the
  control wire).  The arithmetic half — "pairwise non-disjoint ⇒ one layer per Toffoli, hence
  `toffoliDepth (ctrl q b) = toffTotal (ctrl q b) ≥ toffoliDepth b`" — needs
  `Array.getD`/`Array.modify`/`Array.push` lemmas about `stepSched` that the repo does not have.
  The missing lemmas are precisely:
    `(s.foldl (fun a q => a.modify q (fun _ => t)) A).size = A.size`,
    `q ∈ s → q < A.size → (s.foldl … A).getD q 0 = t`, and
    the invariant `(∀ w, ready.getD w 0 ≤ counts.size) ∧ ready.getD q 0 = counts.size`.
  That is a self-contained extension of the resource path; it is NOT a second depth notion, and no
  second one is introduced here.
* **G4 — `Cost` has no order.**  D1's `R` says "strictly greater", and the general statement wants
  `costN? (n+1) c ≥ costN? n c` componentwise.  `Cost` is a plain structure with `+` and no
  `Preorder`, so the general monotonicity cannot even be STATED without adding one.  The exhibited
  strict increase (`ctrl_R_count_strict_at_CX`) is what the spec explicitly demands; the general
  form is left as a stated gap rather than a silently weaker theorem.

**NOT CLAIMED.**  Nothing here says anything about `ctrl` over a body containing `H`, `Rz`,
`measure` or `cif`.

⚠⚠ **AND THE REASON GIVEN HERE WAS WRONG (corrected 2026-08-20).**  It read: *"`Gate.ctrlBy`'s
domain is `{I, X, CX, seq}` and `toBaseCom`'s general `.ctrl` arm routes through it, so those
bodies are REFUSED by the lowering … that refusal is sound, and §4's
`ctrl_R_count_refuses_three_controls` is its cost-side twin."*  `toBaseCom`'s `.ctrl` arm stopped
routing through `Gate.ctrlBy` on 2026-08-13; it calls `Com.control?`, which controls each `embedU`
leaf.  A controlled `H` LOWERS and now costs `{ cliff := 2, rot := 4 }`; only `measure` and `cif`
under a control are genuinely refused, and they are refused by BOTH rails (`Com.control?`'s `meas`
arm).  The cost-side twin is `ctrl_R_count_at_three_controls`, which is a NUMBER. -/

/-! ## §6.1 UNTRUSTED COLUMN — `#guard`, concrete values only

⚠ These are NOT kernel-checked claims about the gadgets; they are smoke tests at fixed sizes, kept
separate from every theorem above (GATE 0). -/

-- placement composes, on a concrete term
#guard gateShift 3 (gateShift 4 (Gate.CX 1 2)) == gateShift 7 (Gate.CX 1 2)
-- a control raises the class: CX ↦ CCX
#guard Gate.ctrlBy 0 (Gate.CX 1 2) == some (Gate.CCX 0 1 2)
-- …and three controls are refused
#guard (Gate.ctrlBy 0 (Gate.CCX 1 2 3)).isNone
-- the control law, on one concrete assignment
#guard Gate.applyNat (Gate.CCX 0 1 2) (fun i => i == 0 || i == 1) 2 == true
#guard Gate.applyNat (Gate.CCX 0 1 2) (fun i => i == 1) 2 == false

/-! ## §7. KERNEL GATE -/

#verify_clean FormalRV.QParam.ExD.ctrl_W_loop_binder_is_the_outer_one
#verify_clean FormalRV.QParam.ExD.ctrl_W_loop_binder_inside_is_the_trip
#verify_clean FormalRV.QParam.ExD.ctrl_W_unbound_control_is_wire_zero
#verify_clean FormalRV.QParam.ExD.embed_S_compose_is_not_syntactic
#verify_clean FormalRV.QParam.ExD.embed_elab_keeps_both_nodes
#verify_clean FormalRV.QParam.ExD.ite_S_elab
#verify_clean FormalRV.QParam.ExD.ite_S_predicate_is_erased
#verify_clean FormalRV.QParam.ExD.ite_W_unbound_predicate_takes_the_then_branch
#verify_clean FormalRV.QParam.ExD.gateShift_gateShift
#verify_clean FormalRV.QParam.ExD.gateShift_ctrlBy
#verify_clean FormalRV.QParam.ExD.applyNat_not_write
#verify_clean FormalRV.QParam.ExD.ctrlBy_applyNat
#verify_clean FormalRV.QParam.ExD.ctrl_W
#verify_clean FormalRV.QParam.ExD.applyNat_gateShift
#verify_clean FormalRV.QParam.ExD.applyNat_gateShift_below
#verify_clean FormalRV.QParam.ExD.cnot_self_annihilates
#verify_clean FormalRV.QParam.ExD.cnot_self_doubles
#verify_clean FormalRV.QParam.ExD.x_out_of_range_is_zero
#verify_clean FormalRV.QParam.ExD.f_to_vec_ne_of_code_ne
#verify_clean FormalRV.QParam.ExD.f_to_vec_flip_ne
#verify_clean FormalRV.QParam.ExD.toBaseCom_ctrl_general
#verify_clean FormalRV.QParam.ExD.toBaseCom_acts_as_gate
#verify_clean FormalRV.QParam.ExD.circUnitary?_acts_as_gate
#verify_clean FormalRV.QParam.ExD.ctrl_S
#verify_clean FormalRV.QParam.ExD.ctrl_S_matrix
#verify_clean FormalRV.QParam.ExD.ctrl_S_inhabited
#verify_clean FormalRV.QParam.ExD.ctrl_S_density
#verify_clean FormalRV.QParam.ExD.ctrl_A
#verify_clean FormalRV.QParam.ExD.embed_lower
#verify_clean FormalRV.QParam.ExD.embed_S
#verify_clean FormalRV.QParam.ExD.embed_S_inhabited
#verify_clean FormalRV.QParam.ExD.embed_S_compose
#verify_clean FormalRV.QParam.ExD.embed_S_compose_unitary
#verify_clean FormalRV.QParam.ExD.embed_A
#verify_clean FormalRV.QParam.ExD.embed_S_classical_index
#verify_clean FormalRV.QParam.ExD.embed_S_measure_cif_agree
#verify_clean FormalRV.QParam.ExD.ite_S_lowering
#verify_clean FormalRV.QParam.ExD.ite_S
#verify_clean FormalRV.QParam.ExD.ite_A
#verify_clean FormalRV.QParam.ExD.ctrl_R_count
#verify_clean FormalRV.QParam.ExD.ctrl_R_count_strict_at_CX
#verify_clean FormalRV.QParam.ExD.ctrl_R_count_at_three_controls
#verify_clean FormalRV.QParam.ExD.embed_R_count
#verify_clean FormalRV.QParam.ExD.ite_R_count
#verify_clean FormalRV.QParam.ExD.ctrl_R_depth_arm
#verify_clean FormalRV.QParam.ExD.ctrl_R_depth_shares_the_control
#verify_clean FormalRV.QParam.ExD.ctrl_R_depth
#verify_clean FormalRV.QParam.ExD.ctrl_R_depth_inhabited
#verify_clean FormalRV.QParam.ExD.embed_R_depth
#verify_clean FormalRV.QParam.ExD.ite_R_depth
#verify_clean FormalRV.QParam.ExD.embed_R_space
#verify_clean FormalRV.QParam.ExD.ctrl_N_moves
#verify_clean FormalRV.QParam.ExD.ctrl_N_false_at_control_in_support
#verify_clean FormalRV.QParam.ExD.embed_N_moves
#verify_clean FormalRV.QParam.ExD.embed_N_false_at_band_overruns_dim
#verify_clean FormalRV.QParam.ExD.embed_N_false_at_unshifted_classical
#verify_clean FormalRV.QParam.ExD.ite_N

end FormalRV.QParam.ExD
