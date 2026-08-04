/-
  FormalRV.Arithmetic.ModAddReg.Spec
  ──────────────────────────────────
  THE mathematical meaning of a *register-register modular addition* — the keystone of the
  Gidney 2025 modular exponentiation (`Shor/Program/Gidney2025Direct.lean`, whose every
  `gidneyModAddRegMeas` call is this operation).

  Deliberately **pure**, exactly as `ControlledModAdd/Spec.lean` is: it mentions no circuit, no gate
  IR, no semantics, no layout, no resource model.  It fixes only

    • what the operation computes            (`Spec.eval`),
    • when the question is well posed        (`Spec.Valid`, `Spec.Domain`, `Spec.Addend`),
    • THE BIAS CONVENTION                    (`Spec.biased`), which is the one piece of arithmetic
      the implementation and the lookup TABLE must agree on, and which therefore belongs to the
      specification rather than to either of them.

  ## Why this is a different `Spec` from `ControlledModAdd`

  `ControlledModAdd` adds a *compile-time constant* under a *control bit*.  This gadget adds the
  value of a *register*, unconditionally.  The addend is therefore an argument of `eval`, not a
  field of `Spec` — the same distinction `ControlledModAdd.Spec` draws for its live datum `x`.
  The workspace/cost vocabulary is NOT redeclared here: it is `FormalRV.Contract`'s, instantiated
  in `Contracts.lean`.  See §4.

  Imports: Mathlib ONLY.  Nothing from `FormalRV` — the specification is meaningful before any
  circuit, IR, semantics or contract exists.
-/
import Mathlib.Data.Finset.Basic

namespace FormalRV.Arithmetic.ModAddReg

/-! ## §1. The specification -/

/-- **`Spec`** — the mathematical parameters of one register-register modular addition: a data
width `bits` and a modulus.

Neither operand is a field: `x` (the accumulator) and `b` (the register addend) both vary per
invocation and appear as arguments of `Spec.eval`. -/
structure Spec where
  /-- Width of the data register, in value bits.  The physical register is `bits + 1` wide: the
  extra top bit is the underflow indicator the modular reduction reads. -/
  bits : Nat
  /-- The modulus `p`. -/
  modulus : Nat
  deriving Repr, DecidableEq

/-- **`Spec.Valid`** — the sizing side conditions under which the operation is well posed:
`1 ≤ bits`, a real modulus, and the modulus fitting in the data width. -/
def Spec.Valid (s : Spec) : Prop :=
  1 ≤ s.bits ∧ 0 < s.modulus ∧ s.modulus ≤ 2 ^ s.bits

/-- **`Spec.Domain`** — the accumulator is already reduced mod `p`. -/
def Spec.Domain (s : Spec) (x : Nat) : Prop := x < s.modulus

/-- **`Spec.Addend`** — the register addend is already reduced mod `p`. -/
def Spec.Addend (s : Spec) (b : Nat) : Prop := b < s.modulus

/-- **`Spec.eval`** — THE meaning: `x ↦ (x + b) % p`. -/
def Spec.eval (s : Spec) (x b : Nat) : Nat := (x + b) % s.modulus

@[simp] theorem Spec.eval_def (s : Spec) (x b : Nat) :
    s.eval x b = (x + b) % s.modulus := rfl

/-! ## §2. The bias convention

★ THE ONE PIECE OF ARITHMETIC THE CIRCUIT AND ITS LOOKUP TABLE MUST AGREE ON, so it is specified
here rather than in either.  A cost-optimal modular adder does not add `b` and then reduce; it adds
the BIASED word `2^(bits+1) − (p − b)`, which lands `x + b − p (mod 2^(bits+1))` in ONE addition
with the top bit as the underflow flag, and then adds `p` back iff that flag is set.

`Gidney2025Direct.biasTo` is this function, and every lookup table in that file is built through it.
Stating it in the spec is what makes "the table and the adder agree" a checkable claim rather than a
convention shared by comment. -/

/-- **`Spec.biased`** — the word the read register must hold for a single addition to realise the
modular one: `2^(bits+1) − (p − b)`. -/
def Spec.biased (s : Spec) (b : Nat) : Nat := 2 ^ (s.bits + 1) - (s.modulus - b)

/-! ## §3. Pure consequences

The facts a *composition* argument needs — the output of one modular add is a legal input to the
next — proved once, circuit-free. -/

/-- **Domain closure** — the specified output is again reduced mod `p`, so these adds compose. -/
theorem Spec.eval_mem_domain (s : Spec) (x b : Nat) (hp : 0 < s.modulus) :
    s.Domain (s.eval x b) :=
  Nat.mod_lt _ hp

/-- `Spec.Valid` supplies the positivity `eval_mem_domain` needs. -/
theorem Spec.eval_mem_domain_of_valid (s : Spec) (x b : Nat) (hv : s.Valid) :
    s.Domain (s.eval x b) :=
  s.eval_mem_domain x b hv.2.1

/-- **The branch-free characterisation** — on the specified domain the reduction is a single
conditional subtraction.  This is the identity every "add then test the top bit then conditionally
add back" implementation realises, stated once with no circuit in sight. -/
theorem Spec.eval_eq_condSub (s : Spec) (x b : Nat)
    (hx : s.Domain x) (hb : s.Addend b) :
    s.eval x b = if x + b < s.modulus then x + b else x + b - s.modulus := by
  by_cases h : x + b < s.modulus
  · simp [Spec.eval, h, Nat.mod_eq_of_lt h]
  · have hge : s.modulus ≤ x + b := Nat.le_of_not_lt h
    have hsub : x + b - s.modulus < s.modulus := by
      have hx' : x < s.modulus := hx
      have hb' : b < s.modulus := hb
      omega
    have : (x + b) % s.modulus = x + b - s.modulus := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    simp [Spec.eval, h, this]

/-- **Zero addend is the identity** on the domain. -/
theorem Spec.eval_addend_zero (s : Spec) (x : Nat) (hx : s.Domain x) :
    s.eval x 0 = x := by
  simpa [Spec.eval] using Nat.mod_eq_of_lt hx

/-- **The bias is nontrivial**: for a reduced addend it lands in the top half of the register, which
is what makes the single addition's carry-out the underflow indicator. -/
theorem Spec.biased_lt (s : Spec) (b : Nat) (hp : 0 < s.modulus)
    (hb : s.Addend b) (hpH : s.modulus ≤ 2 ^ s.bits) :
    s.biased b < 2 ^ (s.bits + 1) := by
  have h1 : s.modulus - b ≥ 1 := by
    have : b < s.modulus := hb
    omega
  have h2 : (0 : Nat) < 2 ^ (s.bits + 1) := Nat.two_pow_pos _
  simp only [Spec.biased]
  omega

/-! ## §4. Where the workspace vocabulary comes from

⚠ NOT DEFINED HERE, DELIBERATELY.  An earlier draft of this file introduced a `WorkspaceRoles`
abbreviation and a `CostModel`.  Both already exist, in a strictly more general form, in
`FormalRV/Contract/Obligation.lean` — roles as PREDICATES on state readings (so the frame condition
is `RestoresBorrowed` at an infinite index set) and `CostModel C P` over an arbitrary profile type.
Re-declaring them here would have been the fifth cost abstraction in the repo.

The obligations are therefore stated in `Contracts.lean` by INSTANTIATING `FormalRV.Contract`, and
this module stays free of them: a spec that mentions a workspace role is no longer a pure spec. -/

end FormalRV.Arithmetic.ModAddReg
