/-
  FormalRV.Shor.ProgramAdapters.GE2021.Adder.Adequacy
  ═══════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE PILOT: one gadget, from the frozen AST call to the genuine unitary,
  with the ADEQUACY obligations made explicit.**

  ## Why this module exists

  An adversarial audit of the GE2021 window layer found a theorem that was structurally sound, axiom-
  free, well-documented, built on a nine-field obligation bundle with every field individually named
  and dischargeable — and NOT ADEQUATE: the bundle failed to constrain the one quantity the conclusion
  was about, so no nonzero increment could satisfy the per-window step.  The lesson was
  **separation is not adequacy**, and the open question was: *what else is required?*

  Rather than invent a criterion, this module takes ONE gadget whose whole chain already exists — the
  Cuccaro adder, which the frozen program calls as `cuccaraAdder`… (`"cuccaroAdder"`) — composes the
  chain into a single statement, and records what the composition actually needed.

  ## The chain, and where each link came from

  | link | artifact | where it was |
  |---|---|---|
  | AST call ⟶ inlined term | `cuccaroAdder_expands` — `Circ.expand gidneyGadgets 3 (call …) = cAdder n q`, **`rfl` at symbolic `n`, `q`** | `Adder/Anchor.lean` |
  | inlined term ⟶ `Gate` | `cuccaroAdder_represents` (via `applyNat_eq_of_toGate_eq`, three `rfl` side conditions) | `Adder/Anchor.lean` |
  | `Gate` ⟶ value | `Adder.sumCorrect` — `(augend + addend) mod 2^n` | `Arithmetic/Adder.lean` |
  | `Gate` ⟶ **unitary** | `uc_eval_toUCom_acts_on_basis` — `uc_eval (toUCom dim g) * f_to_vec dim f = f_to_vec dim (applyNat g f)`, given `Gate.WellTyped dim g` | `Arithmetic/Correctness.lean:229` |
  | the `WellTyped` side condition | `Adder.wellTyped` — a FIELD of the interface | `Arithmetic/Adder.lean:62` |

  ⇒ Every link existed and none had been composed.  §1 composes them.

  ## ★★★★★ WHAT THE PILOT TAUGHT — the criterion the GE2021 layer failed

  Compare the two conclusions:

  | | GE2021 window step | this adder |
  |---|---|---|
  | conclusion | `decode(after) = decode(before) + word k` | `decode(after) = (decode(before) + addend(before)) % 2^n` |
  | the increment | a CONSTANT in the state | a FUNCTION OF THE INPUT |
  | precondition must therefore | pin the accumulator, or the claim is false at admitted states | pin nothing about the data |
  | precondition actually is | nine fields, none about the accumulator | `f q = false` — one wire |

  ★ **Adequacy is a relation between the precondition and the conclusion's DEPENDENCE ON THE INPUT.**
  A conclusion whose right-hand side is a function of the entry state needs no data hypothesis; a
  conclusion asserting a fixed value needs the precondition to determine that value.  The GE2021 step
  asserted a fixed increment while its bundle determined nothing about the accumulator — that is the
  defect, stated as a rule rather than as an anecdote.

  §2 makes the rule checkable in the direction that is normally left implicit: **INPUT COVERAGE** —
  every intended input is realised by some admissible state.  A precondition can be non-vacuous (one
  witness) and still exclude almost every input; `progAdder_input_coverage` rules that out for all
  `2^n × 2^n` operand pairs at once.

  ## Scope

  One gadget, the reversible fragment, `Gate.WellTyped` discharged from the interface.  Nothing here
  is about superposition inputs — `uc_eval_toUCom_acts_on_basis` is a BASIS-state statement, and a
  linear extension to superpositions is a separate (and easy, by linearity) step that this module does
  not take.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv (Represents cAdder adder_toGate)
open FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate
  (cuccaroAdder_expands cuccaroAdder_represents)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §0. THE OBJECT — the frozen program's own adder call, expanded -/

/-- **The program's adder**, as the frozen gadget library defines it, inlined.

`Circ.expand gidneyGadgets 3` is the real inliner and `cuccaroAdder_expands` proves the result is
`cAdder n q` **at symbolic `n` and `q`** — so this is the program's term, not a transcription of it.
⚠ That expansion identity is exactly what the GE2021 window layer does NOT have for its own leaves
(`unaryQROMSeg` recurses, so `expand` runs out of fuel there). -/
def progAdder (n q : Nat) : Circ :=
  Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit n, .lit q] MapExpr.idM)

/-- The program's adder is the repo's verified Cuccaro circuit, as a `Gate`. -/
theorem progAdder_toGate (env : VarEnv) (n q : Nat) :
    Circ.toGate env (progAdder n q) = cuccaro_n_bit_adder_full n q := by
  show Circ.toGate env (Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit n, .lit q] MapExpr.idM)) = _
  rw [cuccaroAdder_expands n q]
  exact adder_toGate env n q

/-! ## §1. ★★★★★ THE COMPOSED STATEMENT — AST call ⟶ unitary ⟶ addition -/

/-- **★★★★★ THE PROGRAM'S ADDER CALL, AS A UNITARY, ADDS.**

Two conjuncts, and both are needed for the claim to mean anything:

1. the **genuine unitary** of the program's own adder call — `uc_eval (Gate.toUCom …)`, the SQIR-style
   semantics, not a bit-value model — maps the basis state `|f⟩` to the basis state of the circuit's
   classical action.  This is the interpretation-faithfulness link, and it is *conditional on*
   `Gate.WellTyped`, which `Adder.wellTyped` supplies;
2. that classical action puts `(augend + addend) mod 2^n` in the augend register.

⇒ Without (1) this is a theorem about a model of the circuit.  Without (2) it is a theorem about a
circuit that might compute anything.  Neither alone is adequate; this is the first gadget in the repo
where both are stated together, about the frozen AST term.

The only hypothesis is `f q = false` — the carry ancilla is clean.  **Nothing about the data.** -/
theorem progAdder_unitary_acts_as_addition (env : VarEnv) (n q : Nat) (f : Nat → Bool)
    (hanc : f q = false) :
    FormalRV.Framework.uc_eval
        (Gate.toUCom (q + (2 * n + 1)) (Circ.toGate env (progAdder n q)))
        * FormalRV.Framework.f_to_vec (q + (2 * n + 1)) f
      = FormalRV.Framework.f_to_vec (q + (2 * n + 1)) (Circ.applyNat env (progAdder n q) f)
    ∧ decodeReg (fun i => q + 2 * i + 1) n (Circ.applyNat env (progAdder n q) f)
      = (decodeReg (fun i => q + 2 * i + 1) n f
          + decodeReg (fun i => q + 2 * i + 2) n f) % 2 ^ n := by
  have hrep : Circ.applyNat env (progAdder n q) f
      = Gate.applyNat (cuccaro_n_bit_adder_full n q) f := by
    show Circ.applyNat env (Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit n, .lit q] MapExpr.idM)) f = _
    exact cuccaroAdder_represents env n q f
  refine ⟨?_, ?_⟩
  · rw [progAdder_toGate env n q, hrep]
    exact uc_eval_toUCom_acts_on_basis (q + (2 * n + 1)) (cuccaro_n_bit_adder_full n q)
      (cuccaroAdder.wellTyped n q) f
  · rw [hrep]
    exact cuccaroAdder.sumCorrect n q f hanc

/-! ## §2. ★★★★★ INPUT COVERAGE — the obligation nobody was stating

A precondition can be non-vacuous — one joint witness — and still admit almost no input.  §2 rules
that out in the strong form: for EVERY operand pair in range there is an admissible entry state
realising it.  That, not inhabitation, is what makes §1 a statement about addition. -/

/-- The entry state realising operands `a` (augend) and `b` (addend) at base `q`. -/
def coverState (q a b : Nat) : Nat → Bool := fun p =>
  if p ≤ q then false
  else if (p - q) % 2 = 1 then a.testBit ((p - q - 1) / 2)
  else b.testBit ((p - q - 2) / 2)

/-- **★★★★★ EVERY OPERAND PAIR IN RANGE IS REACHED** by an admissible entry state.

⇒ `progAdder_unitary_acts_as_addition`'s hypothesis excludes no computation the adder is for: at every
`n`, all `2^n × 2^n` operand pairs are covered.  Contrast the GE2021 window step, whose hypothesis
admitted states the conclusion is false at — the same defect seen from the other side. -/
theorem progAdder_input_coverage (n q a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    coverState q a b q = false
    ∧ decodeReg (fun i => q + 2 * i + 1) n (coverState q a b) = a
    ∧ decodeReg (fun i => q + 2 * i + 2) n (coverState q a b) = b := by
  refine ⟨?_, ?_, ?_⟩
  · show (if q ≤ q then false else _) = false
    rw [if_pos (le_refl q)]
  · rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n a _ (fun i _ => ?_), Nat.mod_eq_of_lt ha]
    show (if q + 2 * i + 1 ≤ q then false
      else if (q + 2 * i + 1 - q) % 2 = 1 then a.testBit ((q + 2 * i + 1 - q - 1) / 2)
      else b.testBit ((q + 2 * i + 1 - q - 2) / 2)) = a.testBit i
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1
    omega
  · rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n b _ (fun i _ => ?_), Nat.mod_eq_of_lt hb]
    show (if q + 2 * i + 2 ≤ q then false
      else if (q + 2 * i + 2 - q) % 2 = 1 then a.testBit ((q + 2 * i + 2 - q - 1) / 2)
      else b.testBit ((q + 2 * i + 2 - q - 2) / 2)) = b.testBit i
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    omega

/-- **★★★★★ THE ADEQUATE STATEMENT, ASSEMBLED.**

For every width, base, and every operand pair in range: the genuine unitary of the frozen program's
own adder call maps the basis state carrying `(a, b)` to a basis state whose augend register decodes
to `(a + b) mod 2^n`.

★ This is the shape an adequate gadget theorem has, and the shape to hold every later one to. -/
theorem progAdder_is_adequate (env : VarEnv) (n q a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    FormalRV.Framework.uc_eval
        (Gate.toUCom (q + (2 * n + 1)) (Circ.toGate env (progAdder n q)))
        * FormalRV.Framework.f_to_vec (q + (2 * n + 1)) (coverState q a b)
      = FormalRV.Framework.f_to_vec (q + (2 * n + 1))
          (Circ.applyNat env (progAdder n q) (coverState q a b))
    ∧ decodeReg (fun i => q + 2 * i + 1) n
        (Circ.applyNat env (progAdder n q) (coverState q a b)) = (a + b) % 2 ^ n := by
  obtain ⟨hq, hA, hB⟩ := progAdder_input_coverage n q a b ha hb
  obtain ⟨h1, h2⟩ := progAdder_unitary_acts_as_addition env n q (coverState q a b) hq
  exact ⟨h1, by rw [h2, hA, hB]⟩

/-! ## §3. THE CONTROLS — each names the adequacy obligation it guards -/

/-- ⚠★★ **The precondition really is one wire, and it does NOT constrain the data.**

Two admissible states with different augend values.  In the GE2021 fold this same fact was FATAL,
because the conclusion there asserted a fixed increment; here it is harmless, because the conclusion's
right-hand side is a function of the entry state.  ⇒ The two situations differ in the CONCLUSION, not
in the precondition — which is the rule §0's header states. -/
theorem progAdder_pre_does_not_constrain_the_data (n q : Nat) (hn : 0 < n) :
    coverState q 0 0 q = false ∧ coverState q 1 0 q = false
    ∧ decodeReg (fun i => q + 2 * i + 1) n (coverState q 0 0)
        ≠ decodeReg (fun i => q + 2 * i + 1) n (coverState q 1 0) := by
  refine ⟨by show (if q ≤ q then false else _) = false; rw [if_pos (le_refl q)],
          by show (if q ≤ q then false else _) = false; rw [if_pos (le_refl q)], ?_⟩
  have h0 := (progAdder_input_coverage n q 0 0 (by positivity) (by positivity)).2.1
  have h1 := (progAdder_input_coverage n q 1 0 (Nat.one_lt_two_pow_iff.mpr (by omega))
    (by positivity)).2.1
  rw [h0, h1]
  omega

/-- ⚠★ **`Gate.WellTyped` is load-bearing, not hygiene.**  It is the side condition of
`uc_eval_toUCom_acts_on_basis`, i.e. of the ONLY link in the chain that reaches a quantum semantics —
so without it §1's first conjunct is not available at all.  Recorded because it is the link that is
easiest to leave implicit. -/
theorem progAdder_wellTyped (n q : Nat) :
    Gate.WellTyped (q + (2 * n + 1)) (cuccaro_n_bit_adder_full n q) :=
  cuccaroAdder.wellTyped n q

/-! ## §4. ★★★★★ THE ADDER ON THE DENSITY RAIL — the second leg of the lookup-add

§1–§3 put the adder on the UNITARY rail (`uc_eval`, basis states).  The lookup-add composes it with a
MEASURED reader, so the composition has to happen on `c_eval`.  §4 supplies that, and it is one line:
the adder is straight-line, so `LeafBridge.toBaseCom_c_equiv_of_toGate` carries `Equiv.adder_toGate`
across.

⚠ Until `LeafBridge.toGate?_eq_some_toGate` existed this was BLOCKED — `adder_toGate` is about the
total `Circ.toGate` while the density bridge wanted `Circ.toGate?`, and nothing reconciled the two.
That gap is now closed generically, which is why this section is a citation rather than a proof. -/

/-- **★★★★★ THE PROGRAM'S ADDER, AS A DENSITY CHANNEL.**

The frozen library's `cuccaroAdder`, expanded, has a `toBaseCom` image equal (as a channel) to the
embedded unitary of the repo's verified `cuccaro_n_bit_adder_full`.

⇒ With `QROM/CoherentReader.qromXCoh_channel_parametric` this is the second of the three legs of the
measured lookup-add, and both are now on the same rail. -/
theorem progAdder_channel (dim : Nat) (hd : 0 < dim) (env : VarEnv) (off n q : Nat) :
    FormalRV.Framework.BaseCom.c_equiv
      (((progAdder n q).toBaseCom [] dim env off).getD FormalRV.Framework.Com.cskip)
      (FormalRV.Framework.Com.embedU (Gate.toUCom dim
        (FormalRV.Shor.Program.GateLang.gateShift off (cuccaro_n_bit_adder_full n q)))) :=
  FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toBaseCom_c_equiv_of_toGate
    dim hd (progAdder n q) (by rfl) env off _ (progAdder_toGate env n q)

/-- ⚠★★ **The adder is in the straight-line fragment, and that is why §4 works.**

Recorded separately because it is the side condition the whole section rests on: `cAdder` is a `seq`
of a `forRangeH` and a `forRangeDown` over `CX`/`CCX`/`X` bodies — no measurement, no `H`, no `call`. -/
theorem progAdder_straightLine (n q : Nat) :
    FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine (progAdder n q) = true := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_straightLine
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_unitary_acts_as_addition
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_input_coverage
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_is_adequate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_pre_does_not_constrain_the_data
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy.progAdder_wellTyped

end FormalRV.Shor.ProgramAdapters.GE2021AdderAdequacy
