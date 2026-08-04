/-
  FormalRV.Arithmetic.ControlledModAdd.Spec
  ─────────────────────────────────────────
  THE mathematical meaning of a *controlled modular addition*.

  This module is deliberately **pure**: it mentions no circuit, no gate IR, no
  semantics, no layout, no resource model.  It fixes only

    • what the operation is supposed to compute  (`Spec.eval`),
    • when the question is well posed           (`Spec.Valid`, `Spec.Domain`),
    • the *vocabulary of workspace roles* that the cleanliness contracts and
      the layout contract must both refer to    (`WorkspaceRoles`).

  Everything downstream (contracts, Cuccaro certificates, the legacy
  compatibility object) is stated against this file, so the specification is
  meaningful before any implementation exists.

  Part of the Phase-1B micro-contract pilot (REFACTOR_PLAN_SPEC_DRIVEN.md §B2).

  Imports: Mathlib `Finset` only.  Nothing from `FormalRV`.
-/
import Mathlib.Data.Finset.Basic

namespace FormalRV.Arithmetic.ControlledModAdd

/-! ## §1. The specification -/

/-- **`Spec`** — the mathematical parameters of one controlled modular
add-constant: a register width `bits`, a modulus `modulus`, and the additive
constant `addend`.

The *control bit* and the *live datum* `x` are not part of the spec: they vary
per invocation and appear as arguments of `Spec.eval`. -/
structure Spec where
  /-- Width of the data register, in bits. -/
  bits : Nat
  /-- The modulus `N`. -/
  modulus : Nat
  /-- The additive constant `c`. -/
  addend : Nat
  deriving Repr, DecidableEq

/-- **`Spec.Valid`** — the sizing side conditions under which controlled
modular addition is well posed on a `bits`-wide register:

* `1 ≤ bits` — non-degenerate register;
* `0 < modulus` — a real modulus;
* `modulus ≤ 2 ^ bits` — the modulus fits;
* `2 * modulus ≤ 2 ^ bits` — one headroom bit, so `x + c < 2 ^ bits` never
  overflows before the modular reduction sees the top carry;
* `addend < modulus` — the constant is already reduced. -/
def Spec.Valid (s : Spec) : Prop :=
  1 ≤ s.bits ∧ 0 < s.modulus ∧ s.modulus ≤ 2 ^ s.bits ∧
    2 * s.modulus ≤ 2 ^ s.bits ∧ s.addend < s.modulus

/-- **`Spec.Domain`** — the live datum is already reduced mod `N`. -/
def Spec.Domain (s : Spec) (x : Nat) : Prop := x < s.modulus

/-- **`Spec.eval`** — THE meaning: `x ↦ (x + c) % N` when the control bit is
set, and `x ↦ x` otherwise. -/
def Spec.eval (s : Spec) (control : Bool) (x : Nat) : Nat :=
  if control then (x + s.addend) % s.modulus else x

@[simp] theorem Spec.eval_false (s : Spec) (x : Nat) : s.eval false x = x := rfl

@[simp] theorem Spec.eval_true (s : Spec) (x : Nat) :
    s.eval true x = (x + s.addend) % s.modulus := rfl

/-! ## §2. Pure consequences of the specification

These are the facts a *composition* argument needs (the output of one modular
add is a legal input to the next), proved once here, circuit-free. -/

/-- **Domain closure** — the specified output is again reduced mod `N`, so
controlled modular adds compose.  Needs only `0 < modulus`. -/
theorem Spec.eval_mem_domain (s : Spec) (control : Bool) (x : Nat)
    (hN : 0 < s.modulus) (hx : s.Domain x) : s.Domain (s.eval control x) := by
  cases control with
  | false => simpa [Spec.eval] using hx
  | true => simpa [Spec.eval, Spec.Domain] using Nat.mod_lt _ hN

/-- `Spec.Valid` supplies the positivity that `eval_mem_domain` needs. -/
theorem Spec.eval_mem_domain_of_valid (s : Spec) (control : Bool) (x : Nat)
    (hv : s.Valid) (hx : s.Domain x) : s.Domain (s.eval control x) :=
  s.eval_mem_domain control x hv.2.1 hx

/-- **The branch-free characterisation** — on the specified domain the modular
reduction is a single conditional subtraction.  This is the identity every
"add then compare then conditionally subtract" implementation actually
realises, stated once, with no circuit in sight. -/
theorem Spec.eval_true_eq_condSub (s : Spec) (x : Nat)
    (hc : s.addend < s.modulus) (hx : s.Domain x) :
    s.eval true x = if x + s.addend < s.modulus then x + s.addend
                    else x + s.addend - s.modulus := by
  have hlt : x + s.addend < 2 * s.modulus := by
    have : x < s.modulus := hx
    omega
  by_cases h : x + s.addend < s.modulus
  · simp [Spec.eval, h, Nat.mod_eq_of_lt h]
  · have hge : s.modulus ≤ x + s.addend := Nat.le_of_not_lt h
    have hsub : x + s.addend - s.modulus < s.modulus := by omega
    have : (x + s.addend) % s.modulus = x + s.addend - s.modulus := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    simp [Spec.eval, h, this]

/-- **Trivial addend** — a zero constant is the identity on the domain, for
either value of the control bit.  (This is the case a real implementation is
free to dispatch to `Gate.I`; the spec says the two branches agree.) -/
theorem Spec.eval_addend_zero (s : Spec) (control : Bool) (x : Nat)
    (hc : s.addend = 0) (hx : s.Domain x) : s.eval control x = x := by
  cases control with
  | false => rfl
  | true => simp [Spec.eval, hc, Nat.mod_eq_of_lt hx]

/-- **Control is observable** — when the addend is nonzero and `x + c ≠ x`
mod `N`, the two control branches differ.  Records that the control bit is not
redundant, i.e. the spec really is a *controlled* operation. -/
theorem Spec.eval_true_ne_false (s : Spec) (x : Nat)
    (hN : 0 < s.modulus) (hc0 : 0 < s.addend) (hc : s.addend < s.modulus)
    (hx : s.Domain x) : s.eval true x ≠ s.eval false x := by
  rw [Spec.eval_true, Spec.eval_false]
  by_cases h : x + s.addend < s.modulus
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hge : s.modulus ≤ x + s.addend := Nat.le_of_not_lt h
    have hxlt : x < s.modulus := hx
    have hsub : x + s.addend - s.modulus < s.modulus := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    omega

/-! ## §3. Workspace roles

**B2.1**: `AncillaClean` is *three* notions, not one.  `WorkspaceRoles` is the
shared vocabulary that lets the cleanliness certificates and the layout
certificate refer to the *same* wires without being fused into one predicate.

The roles are indexed by `(bits, controlIdx)` because a controlled gadget's
borrowed wire is supplied by the caller at an index that is not a function of
`bits` alone.

Two granularities are carried, because real gadgets restore both:
* **wires** — individual qubit positions that must come back `false`
  (`cleanWires`) or back to their input value (`borrowedWires`);
* **registers** — multi-wire readings, given as decoders `(Nat → Bool) → Nat`
  that must come back `0` (`cleanRegisters`).  A register-level obligation is
  strictly stronger than any finite set of wire obligations we would otherwise
  have to enumerate.

`resetWires` is the measured/reset role: wires that are *not* reversibly
restored but are safely discardable.  A purely reversible gadget leaves this
empty; the measured twin does not. -/
structure WorkspaceRoles where
  /-- Clean ancilla wires: `|0⟩` in, `|0⟩` out. -/
  cleanWires : (bits controlIdx : Nat) → Finset Nat
  /-- Clean ancilla *registers*, presented as decoders that must read `0`. -/
  cleanRegisters : (bits controlIdx : Nat) → List ((Nat → Bool) → Nat)
  /-- Borrowed (caller-owned, possibly dirty) wires: restored to their input
  value. -/
  borrowedWires : (bits controlIdx : Nat) → Finset Nat
  /-- Measured / reset wires: only required to be in a known discardable
  state. -/
  resetWires : (bits controlIdx : Nat) → Finset Nat

/-- The empty role assignment — every obligation vacuous.  Useful as a
starting point and as the honest witness that a role *slot* can be unused by a
particular implementation. -/
def WorkspaceRoles.none : WorkspaceRoles where
  cleanWires _ _ := ∅
  cleanRegisters _ _ := []
  borrowedWires _ _ := ∅
  resetWires _ _ := ∅

end FormalRV.Arithmetic.ControlledModAdd
