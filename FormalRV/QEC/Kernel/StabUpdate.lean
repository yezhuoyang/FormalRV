/-
  FormalRV.QEC.Kernel.StabUpdate
  ──────────────────────────────
  **SEMANTIC LAYER, STEP 3 — THE MEASUREMENT UPDATE, AND THE LIFTING IT NEEDED.**

  `LocalInstr.anti_additive` established the symplectic form's additivity for a SINGLE Pauli.  Every
  general statement about stabilizer measurement needed that lifted to whole operators, and the last
  increment left the lifting open — the `PauliString`-level facts there were verified on instances
  only.  This module does the lifting and then gets the update rule as a corollary.

      antiPar_mul     the parity of anticommutation is additive over operator multiplication
      measureUpdate   the standard stabilizer-measurement update
      update_commutes EVERY generator commutes with the measured operator afterwards

  The last is the defining property of the update, and it is what makes a merge a well-defined PPM
  step rather than an arbitrary state change.

  ## THE PARITY FORMULATION

  `PauliString.commutes` counts anticommuting positions and tests the count mod 2.  Working with
  `countP … % 2` under an induction is painful; the same information as an XOR-FOLD is not.  §1
  defines `antiPar` and §2 proves it agrees with the repo's predicate, so nothing is redefined —
  only re-presented in a form induction can use.

  ## ⚠ SCOPE

  * Operators are compared position-by-position, so all lists are over the SAME localised support.
    `LocalInstr.localize` produces exactly that.
  * Phases are carried by `Pauli.mul` but no theorem depends on one.  In particular the update below
    does not track measurement SIGNS, so it says which operators stabilize the post-measurement
    state, not with which eigenvalue.  That is the next increment, and it is where the Born rule
    enters.
  * The update picks the FIRST anticommuting generator.  Any choice works; this one is canonical and
    computable.
-/
import FormalRV.QEC.Kernel.LocalInstr
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.StabUpdate

open FormalRV.PPM.Prog
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.LPauli
open FormalRV.QEC.Kernel.LocalInstr
open FormalRV.Framework.PauliSem

/-! ## §1. Anticommutation as a parity fold. -/

/-- Positionwise product of two operator bodies, phases discarded. -/
def mulOps : List Pauli → List Pauli → List Pauli
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (Pauli.mul a b).2 :: mulOps as bs

/-- **ANTICOMMUTATION PARITY**: `true` iff the two bodies anticommute at an ODD number of
positions.  The same content as `PauliString.commutes`, in a form induction can consume. -/
def antiPar : List Pauli → List Pauli → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (!Pauli.commutes a b) (antiPar as bs)

/-! ## §2. ★ THE PARITY FORM AGREES WITH THE REPO'S PREDICATE. -/

/-- **★ `antiPar` IS `PauliString.commutes`, NEGATED.**  Proved by induction on both bodies, so the
two definitions are one definition and §3's lifting transfers to the repo's predicate. -/
theorem antiPar_eq_not_commutes : ∀ (p q : List Pauli),
    antiPar p q = !PauliString.commutes ⟨.plus, p⟩ ⟨.plus, q⟩
  | [], q => by simp [antiPar, PauliString.commutes]
  | a :: as, [] => by simp [antiPar, PauliString.commutes]
  | a :: as, b :: bs => by
      have ih := antiPar_eq_not_commutes as bs
      simp only [antiPar, PauliString.commutes, List.zip_cons_cons, List.countP_cons] at ih ⊢
      rcases Nat.mod_two_eq_zero_or_one
          (List.countP (fun x => !Pauli.commutes x.1 x.2) (as.zip bs)) with hn | hn <;>
        cases hc : Pauli.commutes a b <;>
        simp_all [Nat.add_mod]

/-! ## §3. ★★ THE LIFTING — additivity for whole operators.

`LocalInstr.anti_additive` at one position, extended along the operator by induction.  This is the
theorem the previous increment left open. -/

/-- **★★ THE SYMPLECTIC FORM IS ADDITIVE OVER OPERATOR MULTIPLICATION.**  Whether `p·q` anticommutes
with `r` is the XOR of whether `p` does and whether `q` does — now for whole operators, at every
length. -/
theorem antiPar_mul : ∀ (p q r : List Pauli), p.length = q.length →
    antiPar (mulOps p q) r = xor (antiPar p r) (antiPar q r)
  | [], [], r, _ => by simp [mulOps, antiPar]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, [], _ => by simp [mulOps, antiPar]
  | a :: as, b :: bs, c :: cs, h => by
      have hlen : as.length = bs.length := by simpa using h
      have ih := antiPar_mul as bs cs hlen
      have hsite := LocalInstr.anti_additive a b c
      simp only [mulOps, antiPar, ih, hsite]
      cases (!Pauli.commutes a c) <;> cases (!Pauli.commutes b c) <;>
        cases (antiPar as cs) <;> cases (antiPar bs cs) <;> rfl

/-- **★ TWO GENERATORS THAT BOTH CLASH MULTIPLY TO ONE THAT DOES NOT** — the operator-level update
rule, now general.  This is what the previous increment could only exhibit on instances. -/
theorem clashing_pair_multiplies_to_commuting (p q r : List Pauli) (hl : p.length = q.length)
    (hp : antiPar p r = true) (hq : antiPar q r = true) :
    antiPar (mulOps p q) r = false := by
  rw [antiPar_mul p q r hl, hp, hq]; rfl

/-- ...and one that clashes stays clashing when a non-clashing one is multiplied in, so the rule is
not vacuous. -/
theorem clashing_stays_clashing (p q r : List Pauli) (hl : p.length = q.length)
    (hp : antiPar p r = true) (hq : antiPar q r = false) :
    antiPar (mulOps p q) r = true := by
  rw [antiPar_mul p q r hl, hp, hq]; rfl

/-- Multiplication preserves length, so the hypothesis above propagates through an update. -/
theorem mulOps_length : ∀ (p q : List Pauli), p.length = q.length →
    (mulOps p q).length = p.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      have hlen : as.length = bs.length := by simpa using h
      simp [mulOps, mulOps_length as bs hlen]

/-! ## §4. ★ THE STABILIZER-MEASUREMENT UPDATE. -/

/-- **THE UPDATE.**  If no generator clashes with `P` the outcome is determined and the state is
unchanged.  Otherwise pick the first clashing generator `g`: it is replaced by `P`, and every OTHER
clashing generator is multiplied by `g` so that it stops clashing. -/
def measureUpdate (P : List Pauli) (gens : List (List Pauli)) : List (List Pauli) :=
  match gens.find? (fun g => antiPar g P) with
  | none => gens
  | some g => P :: (gens.filterMap (fun h =>
      if antiPar h P then (if h == g then none else some (mulOps h g)) else some h))

/-- The measurement is deterministic exactly when nothing clashes. -/
def isDeterministic (P : List Pauli) (gens : List (List Pauli)) : Bool :=
  gens.all (fun g => !antiPar g P)

/-- **★ A DETERMINISTIC MEASUREMENT LEAVES THE STATE ALONE.** -/
theorem deterministic_update_is_identity (P : List Pauli) (gens : List (List Pauli))
    (h : isDeterministic P gens = true) : measureUpdate P gens = gens := by
  unfold measureUpdate
  have : gens.find? (fun g => antiPar g P) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [isDeterministic, List.all_eq_true] at h
    have := h x hx
    simpa using this
  rw [this]

/-! ## §5. ★★ THE DEFINING PROPERTY: EVERYTHING COMMUTES AFTERWARDS. -/

/-- **★★ AFTER THE UPDATE, NO GENERATOR CLASHES WITH THE MEASURED OPERATOR.**  This is what makes a
merge a well-defined PPM step: the post-measurement stabilizer group is compatible with the operator
just measured.  Proved for every operator and every generator list of matching length. -/
theorem update_commutes (P : List Pauli) (gens : List (List Pauli))
    (hlen : ∀ g ∈ gens, g.length = P.length) :
    ∀ h ∈ measureUpdate P gens, antiPar h P = false ∨ h = P := by
  intro h hh
  unfold measureUpdate at hh
  cases hf : gens.find? (fun g => antiPar g P) with
  | none =>
      rw [hf] at hh
      left
      have := List.find?_eq_none.mp hf h hh
      simpa using this
  | some g =>
      rw [hf] at hh
      rcases List.mem_cons.mp hh with rfl | hmem
      · right; rfl
      · left
        obtain ⟨x, hx, hxh⟩ := List.mem_filterMap.mp hmem
        by_cases hax : antiPar x P = true
        · simp only [hax, if_true] at hxh
          by_cases hxg : (x == g) = true
          · simp [hxg] at hxh
          · simp only [hxg, if_false] at hxh
            have heq : mulOps x g = h := by injection hxh
            rw [← heq]
            have hg : antiPar g P = true := by
              have := List.find?_some hf
              simpa using this
            have hgm : g ∈ gens := List.mem_of_find?_eq_some hf
            exact clashing_pair_multiplies_to_commuting x g P
              (by rw [hlen x hx, hlen g hgm]) hax hg
        · simp only [Bool.not_eq_true] at hax
          simp only [hax, if_false] at hxh
          have heq : x = h := by injection hxh
          rw [← heq]
          exact hax

/-! ## §6. ★ PAPER INSTANCES — the update on real logical instructions. -/

/-- The CNOT's measured operator `Z̄_c Z̄_anc`, localised over (c, anc, tgt). -/
def zzP : List Pauli := [Pauli.Z, Pauli.Z, Pauli.I]

/-- Generators that clash with it: `X̄_anc` and `X̄_anc X̄_tgt`. -/
def gXa : List Pauli := [Pauli.I, Pauli.X, Pauli.I]
def gXaXt : List Pauli := [Pauli.I, Pauli.X, Pauli.X]

/-- **★ BOTH CLASH, AND THEIR PRODUCT DOES NOT** — the update rule on the lattice-surgery CNOT,
now a corollary of the general theorem rather than an isolated evaluation. -/
theorem cnot_update_instance :
    antiPar gXa zzP = true
      ∧ antiPar gXaXt zzP = true
      ∧ antiPar (mulOps gXa gXaXt) zzP = false := by
  refine ⟨by decide, by decide, ?_⟩
  exact clashing_pair_multiplies_to_commuting gXa gXaXt zzP (by decide) (by decide) (by decide)

/-- ...and the product is exactly `X̄_tgt`: the ancilla factor cancels. -/
theorem cnot_update_product_is_Xt : mulOps gXa gXaXt = [Pauli.I, Pauli.I, Pauli.X] := by decide

/-- **★ THE UPDATE ITSELF, RUN.**  Measuring `Z̄_cZ̄_anc` against the two clashing generators leaves
a group in which nothing clashes. -/
theorem cnot_measureUpdate_run :
    measureUpdate zzP [gXa, gXaXt] = [zzP, [Pauli.I, Pauli.I, Pauli.X]] := by decide

/-- **★ AND A DETERMINISTIC INSTRUCTION IS LEFT ALONE.**  `Z̄_c` commutes with `Z̄_cZ̄_anc`, so the
group is unchanged — the separating case for `deterministic_update_is_identity`. -/
theorem cnot_deterministic_case :
    isDeterministic zzP [[Pauli.Z, Pauli.I, Pauli.I]] = true
      ∧ measureUpdate zzP [[Pauli.Z, Pauli.I, Pauli.I]] = [[Pauli.Z, Pauli.I, Pauli.I]] := by
  refine ⟨by decide, by decide⟩

/-- **★ THE π/8 BRANCHES.**  On the magic patch alone the two candidate operators clash, so the
update is non-trivial whichever branch runs — which is why `condMerge` had to keep both. -/
theorem pi8_update_is_nontrivial :
    antiPar [Pauli.Z] [Pauli.X] = true
      ∧ measureUpdate [Pauli.X] [[Pauli.Z]] = [[Pauli.X]] := by
  refine ⟨by decide, by decide⟩

/-! ## §7. THE GATE. -/

#verify_clean antiPar_eq_not_commutes
#verify_clean antiPar_mul
#verify_clean clashing_pair_multiplies_to_commuting
#verify_clean clashing_stays_clashing
#verify_clean mulOps_length
#verify_clean deterministic_update_is_identity
#verify_clean update_commutes
#verify_clean cnot_update_instance
#verify_clean cnot_update_product_is_Xt
#verify_clean cnot_measureUpdate_run
#verify_clean cnot_deterministic_case
#verify_clean pi8_update_is_nontrivial

end FormalRV.QEC.Kernel.StabUpdate
