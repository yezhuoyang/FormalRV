/-
  FormalRV.QParam.Ex2_AdderCorrect — **EXERCISE 2, LAYER 2: THE ARITHMETIC.**

  ## What this file does, and how little of it there is

  `Ex2_Adder.lean` proved the whole Layer-1 obligation:

      (elabAt genv aenv (f+8) env (call "adder" [n, q])).toGate? env aenv
        = some (cuccaro_n_bit_adder_full n q)                      ∀ n q f env aenv

  `FormalRV.BQAlgo.cuccaro_adder_correct` (Arithmetic/Cuccaro) proved the whole Layer-2 obligation,
  ∀ bits, ∀ a, b — and it was already in the repo before this exercise started. Neither theorem
  needed the other to be stated, and neither had to be modified.

  This file is the COMPOSITION, and that is all it is: eight theorems, every one of them a single
  `rw` by the Layer-1 equation followed by the library's existing fact. **That thinness is the
  deliverable.** It is what the two-layer split buys: the arithmetic never had to be re-proved on
  `Circ`, and no new bit-value semantics was introduced to carry it across.

  Axiom provenance, since it is the sharpest way to see the split: the entire Layer-1 column is
  `[propext, Quot.sound]`. `Classical.choice` appears in the four composed theorems and NOWHERE
  else — it comes in with `cuccaro_adder_correct`, i.e. from the repo's pre-existing arithmetic
  proof, not from anything the language layer does.

  ## THE STATEMENT, IN WORDS

  For every width, every base wire, every fuel ≥ 8, every environment, and every pair of inputs
  `a, b < 2^bits`: running the circuit that the PARAMETRIC PROGRAM `call "adder" [bits, q]` denotes,
  on the standard Cuccaro input encoding, leaves the target register decoding to `(a + b) mod 2^bits`
  and the read register still decoding to `a`.

      |a⟩|b⟩  ↦  |a⟩|a + b mod 2ⁿ⟩

  ## ⚠ WHAT THIS IS *NOT* (read before quoting it)

  * It is NOT a statement about superpositions. `Gate.applyNat` is the reversible-classical
    (basis-permutation) semantics of the target IR. The unitary lift exists and is proved
    (`Arithmetic/Correctness.lean`'s `uc_eval_toUCom_acts_on_basis`, which turns exactly this
    `applyNat` fact into `uc_eval (Gate.toUCom dim g) * f_to_vec dim f = f_to_vec dim (applyNat g f)`
    given `Gate.WellTyped dim g`) — but the lift is a Layer-2 fact about `Gate`, not about the
    language, and it is deliberately not restated here.
  * It says nothing about `Circ.applyNat`, `Circ.runAt` or `Circ.denote`. Those are the competing
    on-syntax bit-value interpretations; the point of the exercise is that a correctness theorem for
    a parametric program does not need any of them.
-/
import FormalRV.QParam.Ex2_Adder
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderResource
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.Ex2

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo

variable (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat)

/-- The parametric program, elaborated and lowered — named once so the statements below read as
    statements about A PROGRAM rather than about a `Gate` literal. -/
def adderProgram (n q : Nat) : Circ := .call "adder" [.lit n, .lit q] MapExpr.idM

/-- **NON-DEGENERACY, FIRST — AND IT IS THE ONLY WAY THE `Gate` IS NAMED.**

    The `Gate` the program denotes is introduced ONLY by an `= some g` hypothesis; there is no
    `adderGate` abbreviation and no total lowering anywhere below. That is deliberate:
    `Circ.toGate!` is `(toGate? …).getD .I`, so it returns the IDENTITY whenever lowering fails, and
    every theorem stated through it is a true statement about the empty circuit at the fuels where
    the program does not lower (`Ex2_Adder.depth_underestimates_fuel_silently`). Stating the
    lowering as `= some _` makes that failure mode unrepresentable rather than merely unlikely.

    This theorem is `adder_lowers_to_cuccaro` restated as the guard it is: the hypothesis every
    composition below carries is SATISFIABLE, and its witness is the repo's Cuccaro adder. -/
theorem adderProgram_lowering_succeeds (h : IsCuccaroEnv genv) (n q : Nat) :
    Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram n q))
      = some (cuccaro_n_bit_adder_full n q) :=
  adder_lowers_to_cuccaro genv aenv env f h n q

/-- **THE ONE BRIDGE EQUATION.** Every theorem below is `rw [adderGate_eq]` followed by a library
    fact — this is the single place Layer 1 is consumed. -/
theorem adderGate_eq (h : IsCuccaroEnv genv) (n q : Nat) (g : Gate)
    (hg : Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram n q)) = some g) :
    g = cuccaro_n_bit_adder_full n q :=
  Option.some.inj (hg.symm.trans (adderProgram_lowering_succeeds genv aenv env f h n q))

/-! ## The composition -/

/-- **★ THE HEADLINE — the parametric adder program is arithmetically correct, ∀ n, ∀ a, b.**

    `|a⟩|b⟩ ↦ |a⟩|a + b mod 2ⁿ⟩`, for every width `n`, every base wire `q`, every fuel `≥ 8`, every
    environment, and every gadget library containing the shipped Cuccaro entries.

    The proof is: rewrite by the LAYER-1 theorem, then apply the LAYER-2 theorem. Two lines, because
    the layers were kept apart. -/
theorem adder_program_correct (h : IsCuccaroEnv genv) (bits q a b : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) (g : Gate)
    (hg : Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram bits q)) = some g) :
    cuccaro_target_val bits q
        (Gate.applyNat g (cuccaro_input_F q false a b))
      = (a + b) % 2 ^ bits := by
  rw [adderGate_eq genv aenv env f h bits q g hg]
  exact cuccaro_adder_correct bits q a b ha hb

/-- **THE READ REGISTER IS PRESERVED.** `|a⟩` comes back out as `|a⟩` — the other half of the
    in-place-adder claim, and the half a "target register is right" theorem silently omits. -/
theorem adder_program_preserves_read (h : IsCuccaroEnv genv) (bits q a b : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) (g : Gate)
    (hg : Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram bits q)) = some g) :
    cuccaro_read_val bits q
        (Gate.applyNat g (cuccaro_input_F q false a b))
      = a := by
  rw [adderGate_eq genv aenv env f h bits q g hg]
  exact (cuccaro_adder_correct_full bits q a b ha hb).2.2.1

/-- **THE CARRY ANCILLA IS RESTORED TO |0⟩.** Without this the gadget is not composable: a dirty
    carry wire poisons every later use of the same ancilla. -/
theorem adder_program_restores_carry (h : IsCuccaroEnv genv) (bits q a b : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) (g : Gate)
    (hg : Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram bits q)) = some g) :
    Gate.applyNat g (cuccaro_input_F q false a b) q = false := by
  rw [adderGate_eq genv aenv env f h bits q g hg]
  exact (cuccaro_adder_correct_full bits q a b ha hb).2.2.2

/-- **THE FULL BUNDLE, ABOUT THE PROGRAM.** Well-typed on the `2·bits + 1` wire budget, correct on
    the target, preserving on the read register, clean on the carry — and `14·bits` T gates. The
    resource number is stated about EXACTLY the circuit the correctness clauses are about, which is
    the whole reason to state them together. -/
theorem adder_program_verified (h : IsCuccaroEnv genv) (bits q a b : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) (g : Gate)
    (hg : Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram bits q)) = some g) :
    (Gate.WellTyped (q + (2 * bits + 1)) g
      ∧ cuccaro_target_val bits q
          (Gate.applyNat g (cuccaro_input_F q false a b))
            = (a + b) % 2 ^ bits
      ∧ cuccaro_read_val bits q
          (Gate.applyNat g (cuccaro_input_F q false a b)) = a
      ∧ Gate.applyNat g (cuccaro_input_F q false a b) q = false)
    ∧ Gate.tcount g = 14 * bits := by
  rw [adderGate_eq genv aenv env f h bits q g hg]
  exact cuccaro_adder_verified bits q a b ha hb

/-! ## §2. What the composition does NOT depend on — two guards

Both are one-liners, and both would fail loudly if the corresponding assumption were doing hidden
work. They are here because a composed theorem is the easiest place to smuggle one in. -/

/-- **GUARD 1 — the theorem is INDEPENDENT OF THE FUEL, above the floor.** `Elab.elab_saturates` is
    restricted to CALL-FREE programs and cannot be applied to `call "adder" …` at all; saturation
    for this program is a consequence of `elab_adder`, not an assumption. -/
theorem adder_program_fuel_irrelevant (h : IsCuccaroEnv genv) (n q : Nat) (f f' : Nat)
    (g g' : Gate)
    (hg : Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram n q)) = some g)
    (hg' : Circ.toGate? env aenv (elabAt genv aenv (f' + 8) env (adderProgram n q)) = some g') :
    g = g' := by
  rw [adderGate_eq genv aenv env f h n q g hg, adderGate_eq genv aenv env f' h n q g' hg']

/-- **GUARD 2 — the theorem is INDEPENDENT OF THE PARAMETER ENVIRONMENTS.** The program's arguments
    are already literals, so no `env`/`aenv` lookup can change what it denotes. If it could, the
    "∀ env" in the headline would be hiding a dependence on a particular parameter binding. -/
theorem adder_program_env_irrelevant (h : IsCuccaroEnv genv) (n q : Nat)
    (env' : VarEnv) (aenv' : ArrEnv) (g g' : Gate)
    (hg : Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (adderProgram n q)) = some g)
    (hg' : Circ.toGate? env' aenv' (elabAt genv aenv' (f + 8) env' (adderProgram n q)) = some g') :
    g = g' := by
  rw [adderGate_eq genv aenv env f h n q g hg, adderGate_eq genv aenv' env' f h n q g' hg']

end FormalRV.QParam.Ex2

#verify_clean FormalRV.QParam.Ex2.adderProgram_lowering_succeeds
#verify_clean FormalRV.QParam.Ex2.adderGate_eq
#verify_clean FormalRV.QParam.Ex2.adder_program_correct
#verify_clean FormalRV.QParam.Ex2.adder_program_preserves_read
#verify_clean FormalRV.QParam.Ex2.adder_program_restores_carry
#verify_clean FormalRV.QParam.Ex2.adder_program_verified
#verify_clean FormalRV.QParam.Ex2.adder_program_fuel_irrelevant
#verify_clean FormalRV.QParam.Ex2.adder_program_env_irrelevant
