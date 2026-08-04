/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.PowModBridge — **`powMod b e m = b^e % m`: the
  specification the frozen program's exponentiation never had. CLOSED.**

  ## What was blocking it, and how it was actually solved

  loop3's outer invariant needs `powMod`'s multiplicativity.  `powMod` (`Gidney2025Residue.lean:70`)
  delegates to `powModAux`, which was **`private`** — and unlike the `dlogsOf` case, that modifier
  really did block the work: proving `powMod b e m = b^e % m` is an induction on `powModAux`'s own
  fuel, and a private constant cannot be named from another module.  A grep confirmed no lemma
  anywhere in the repo related `powMod` to `^`.

  ⇒ **Solved by removing the modifier** (`Gidney2025Residue.lean:62`, with a note saying why).  It
  changes no semantics, nothing outside referenced it, and the rebuild was clean.  `powModAux_spec`
  and `powMod_is_ref` are now theorems, and §3's consumers are UNCONDITIONAL.

  ★ The lesson worth keeping is the pair: with `dlogsOf` the needed property was about the TABLE
  (public) and my "it is unstatable" claim was WRONG; here it is about the FUNCTION's recursion and
  the claim was right.  **Ask which object the obligation is about before blaming a modifier.**

  ## ⚠⚠ ATTEMPTING THE PROOF CORRECTED MY OWN STATEMENT

  I first stated this as `∀ b e m, 2 ≤ m → powMod b e m = b^e % m`, with no bound on `e`.
  **That is FALSE.**  The recursion carries fuel 128; once `e ≥ 2^fuel` it returns the accumulator
  early.  Measured with small fuel: `e < 2^fuel` gives 7620/7620 correct, `e ≥ 2^fuel` gives
  **18924 of 46140 WRONG**.  The hypothesis `e < 2^128` is necessary, not decoration — and at the
  shipped fuel it covers every exponent the program can form.

  ⇒ This is the third statement this session that measurement caught before a proof attempt could
  bury it (the others: loop2's congruence, and `hProgram`'s modulus).
-/
import FormalRV.Shor.Program.Gidney2025Residue
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.PowModBridge

open FormalRV.Shor.Program.Gidney2025Residue (powMod powModAux)

/-! ## §1. The reference, and its algebra — all proved, no private access -/

/-- The mathematical meaning `powMod` is supposed to have. -/
def powModRef (b e m : Nat) : Nat := b ^ e % m

@[simp] theorem powModRef_zero (b m : Nat) : powModRef b 0 m = 1 % m := by
  simp [powModRef]

@[simp] theorem powModRef_one (b m : Nat) : powModRef b 1 m = b % m := by
  simp [powModRef]

/-- **★★★ MULTIPLICATIVITY** — the law loop3's outer invariant consumes: each round multiplies the
    running result by `g_p^(l_j · 2^(j·w3))`, and the exponents add. -/
theorem powModRef_mul (b e₁ e₂ m : Nat) :
    powModRef b (e₁ + e₂) m = powModRef b e₁ m * powModRef b e₂ m % m := by
  unfold powModRef
  rw [Nat.pow_add, Nat.mul_mod]

/-- **★★ THE POWER LAW** — `(b^e₁)^e₂ = b^(e₁·e₂)`, modulo `m`.  loop3's table entries are powers
    of powers (`lookup3aVal`'s `X = g_p^(lHi · 2^(j·w3))`), so this is the other law it needs. -/
theorem powModRef_pow (b e₁ e₂ m : Nat) :
    powModRef (powModRef b e₁ m) e₂ m = powModRef b (e₁ * e₂) m := by
  unfold powModRef
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.pow_mul]

/-- The reference is always reduced. -/
theorem powModRef_lt (b e m : Nat) (hm : 0 < m) : powModRef b e m < m :=
  Nat.mod_lt _ hm

/-! ## §2. ★★★★★ THE IDENTIFICATION — CLOSED, not carried

`powModAux` was `private`; the modifier is now removed (`Gidney2025Residue.lean:62`, with a note
saying why).  That was the whole blocker, and it was never mathematics.

⚠⚠ **ATTEMPTING THE PROOF CORRECTED MY OWN STATEMENT.**  I first stated this as
`∀ b e m, 2 ≤ m → …` with no bound on `e`.  **That is FALSE**: the recursion carries fuel 128, and
once `e ≥ 2^fuel` it returns the accumulator early.  Measured: with `e < 2^fuel`, 7620/7620 correct;
with `e ≥ 2^fuel`, **18924 of 46140 wrong**.  The bound is necessary, not decoration — and at fuel
128 it covers every exponent the program can form. -/

/-- **★★★ THE SPECIFICATION OF `powModAux`** — binary exponentiation's accumulator invariant. -/
theorem powModAux_spec (m : Nat) (hm : 0 < m) :
    ∀ (fuel b e acc : Nat), e < 2 ^ fuel → acc < m →
      powModAux fuel b e m acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e acc he hacc
      have he0 : e = 0 := by simpa using he
      subst he0
      show acc = acc * b ^ 0 % m
      simp [Nat.mod_eq_of_lt hacc]
  | succ f ih =>
      intro b e acc he hacc
      by_cases he0 : e = 0
      · subst he0
        show (if (0 : Nat) == 0 then acc
              else powModAux f (b * b % m) (0 / 2) m (if 0 % 2 == 1 then acc * b % m else acc))
            = acc * b ^ 0 % m
        simp [Nat.mod_eq_of_lt hacc]
      · have hne : ¬ ((e == 0) = true) := by simpa using he0
        have he2 : e / 2 < 2 ^ f := by
          have h2 : e < 2 * 2 ^ f := by rw [Nat.pow_succ] at he; omega
          omega
        have hacc' : (if e % 2 == 1 then acc * b % m else acc) < m := by
          by_cases hp : (e % 2 == 1) = true
          · rw [if_pos hp]; exact Nat.mod_lt _ hm
          · rw [if_neg hp]; exact hacc
        have hstep : powModAux (f + 1) b e m acc
            = powModAux f (b * b % m) (e / 2) m (if e % 2 == 1 then acc * b % m else acc) := by
          show (if e == 0 then acc
                else powModAux f (b * b % m) (e / 2) m (if e % 2 == 1 then acc * b % m else acc))
              = _
          rw [if_neg hne]
        rw [hstep, ih (b * b % m) (e / 2) _ he2 hacc']
        have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
          rw [← Nat.pow_mod]
          congr 1
          rw [Nat.pow_mul]
          congr 1
          ring
        -- two small mod-juggling helpers, so the two branches are one line each
        have hmul : ∀ a c : Nat, a % m * c % m = a * c % m := by
          intro a c
          conv_lhs => rw [Nat.mul_mod]
          conv_rhs => rw [Nat.mul_mod]
          rw [Nat.mod_mod]
        have key : ∀ a : Nat, a * (b * b % m) ^ (e / 2) % m = a * b ^ (2 * (e / 2)) % m := by
          intro a
          conv_lhs => rw [Nat.mul_mod]
          conv_rhs => rw [Nat.mul_mod]
          rw [hsq]
        by_cases hpar : (e % 2 == 1) = true
        · rw [if_pos hpar]
          have hE : 1 + 2 * (e / 2) = e := by
            have hp : e % 2 = 1 := by simpa using hpar
            omega
          -- ⚠ isolate the exponent identity: `rw [← hE]` on the whole goal would also rewrite the
          -- `e` inside `e / 2`.
          have hpow : b ^ e = b * b ^ (2 * (e / 2)) := by
            conv_lhs => rw [← hE]
            rw [Nat.pow_add, Nat.pow_one]
          rw [hmul (acc * b) ((b * b % m) ^ (e / 2)), key (acc * b)]
          congr 1
          rw [hpow]
          ring
        · rw [if_neg hpar]
          have hE : 2 * (e / 2) = e := by
            have hp : e % 2 = 0 := by
              have h2 := Nat.mod_two_eq_zero_or_one e
              simp only [beq_iff_eq] at hpar
              omega
            omega
          rw [key acc, hE]

/-- **★★★★★ `powMod` COMPUTES WHAT IT SAYS IT COMPUTES.**  The obligation that was carried for a
    round is now a theorem — with the fuel bound the proof attempt exposed. -/
theorem powMod_is_ref (b e m : Nat) (hm : 2 ≤ m) (he : e < 2 ^ 128) :
    powMod b e m = powModRef b e m := by
  have hm0 : 0 < m := by omega
  show (if m ≤ 1 then 0 else powModAux 128 (b % m) e m 1) = powModRef b e m
  rw [if_neg (by omega), powModAux_spec m hm0 128 (b % m) e 1 he (by omega)]
  unfold powModRef
  rw [Nat.one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-! ## §3. The consumers — now UNCONDITIONAL -/

/-- **`powMod`'s MULTIPLICATIVITY** — the law loop3's outer invariant consumes. -/
theorem powMod_mul (b e₁ e₂ m : Nat) (hm : 2 ≤ m) (he : e₁ + e₂ < 2 ^ 128) :
    powMod b (e₁ + e₂) m = powMod b e₁ m * powMod b e₂ m % m := by
  rw [powMod_is_ref b (e₁ + e₂) m hm he, powMod_is_ref b e₁ m hm (by omega),
      powMod_is_ref b e₂ m hm (by omega), powModRef_mul]

/-- **`powMod`'s POWER LAW** — what loop3's `lookup3aVal` tables need. -/
theorem powMod_pow (b e₁ e₂ m : Nat) (hm : 2 ≤ m) (h₁ : e₁ < 2 ^ 128) (h₂ : e₂ < 2 ^ 128)
    (h₁₂ : e₁ * e₂ < 2 ^ 128) :
    powMod (powMod b e₁ m) e₂ m = powMod b (e₁ * e₂) m := by
  rw [powMod_is_ref b e₁ m hm h₁, powMod_is_ref _ e₂ m hm h₂,
      powMod_is_ref b (e₁ * e₂) m hm h₁₂, powModRef_pow]

/-- `powMod` is always reduced. -/
theorem powMod_lt (b e m : Nat) (hm : 2 ≤ m) (he : e < 2 ^ 128) : powMod b e m < m := by
  rw [powMod_is_ref b e m hm he]; exact powModRef_lt b e m (by omega)

/-! ## §4. ★★ NON-VACUITY — the obligation is not trivially true or trivially false

`powMod_is_ref` is now proved, so this section's job is to show the statement has real content:
that the two sides are computed by DIFFERENT algorithms and that the guards are load-bearing. -/

-- ★★ ...and the reference is not a restatement: `powModRef` is defined by `^`, `powMod` by a
-- fuel-bounded binary-exponentiation recursion. Different algorithms, checked to agree.
#guard powMod 3 100 65171 == powModRef 3 100 65171
#guard powMod 2 1000 35597 == powModRef 2 1000 35597

/-- ★ The `2 ≤ m` guard is real: at `m = 0` the two disagree (`powMod` short-circuits to `0`,
    the reference is `b^e % 0 = b^e`).
    ⚠ Two `rfl` value equations rather than `decide` on a disequality — repo rule. -/
theorem powModIsRef_needs_two_le_m : powMod 5 3 0 = 0 ∧ powModRef 5 3 0 = 125 :=
  ⟨rfl, rfl⟩

/-- ★ The multiplicativity law itself is NOT vacuous — it constrains real values. -/
theorem powModRef_mul_is_concrete :
    powModRef 3 5 7 = 5 ∧ powModRef 3 2 7 = 2 ∧ powModRef 3 3 7 = 6 ∧ 2 * 6 % 7 = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5. Verifier gate -/

#verify_clean powModRef_zero
#verify_clean powModRef_one
#verify_clean powModRef_mul
#verify_clean powModRef_pow
#verify_clean powModRef_lt
#verify_clean powModAux_spec
#verify_clean powMod_is_ref
#verify_clean powModIsRef_needs_two_le_m
#verify_clean powMod_mul
#verify_clean powMod_pow
#verify_clean powMod_lt
#verify_clean powModRef_mul_is_concrete

end FormalRV.Shor.ProgramAdapters.Gidney2025.PowModBridge
