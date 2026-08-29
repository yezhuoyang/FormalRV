/-
  FormalRV.Audit.QParamSpecFactoring —
  **THE `.prog`-ROUTED FACTORING BOUND — AND AN HONEST NOTE ABOUT WHAT ALREADY PROVED IT.**

  ## §0 ⚠⚠ READ THIS FIRST — THIS FILE IS MOSTLY A RE-STATEMENT, AND SAYING SO IS THE POINT

  This file was written on 2026-08-29 to answer *"combine QParamSpec with the extra math"* — to
  show the Shor factoring bound running over an oracle identified with a `.prog` gadget rather
  than a Lean-side circuit.  **The tree already did that.**  Found only after the fact:

  * `Shor/ProgramAdapters/VanillaFactoring.lean:79` — **`astShorProgram_factors`**:
        `factoringSuccessProb a N m bits (sqir_modmult_rev_anc bits) (astModMulFamily a ainv N bits)
           ≥ κ / (log₂ N)^4  ∧  ∃ d, d ∣ N ∧ 1 < d ∧ d < N`
    — the same statement, over the same family.
  * `Shor/ProgramAdapters/SpecTransplant.lean:48` — **`astModMulFamily_eq`**: that family IS
    `f_modmult_circuit_verified_bits`, *"by the syntactic capstone `modMulMCP_toGate` alone"* —
    i.e. the artifact link was already made, by the very theorem §1 below cites.
  * And `f_modmult_circuit_verified_bits a ainv N bits` is `modexpFamilyMCP bits N a ainv`
    unfolded (`Arithmetic/ModMult/Internal/Family.lean:23`), so the two phrasings are `rfl`-equal.

  ⇒ **The claim "the factoring bound now starts at a `.prog` gadget" was already true.**  The
  search that would have caught this is `grep factoringSuccessProb`; the searches actually run
  (`shorSuccessProb`, `modmult_MCP_gate`) missed it.  Recorded here rather than quietly deleted,
  because the near-miss is the reusable lesson: **grep the CONCLUSION, not the ingredients.**

  ## §0b WHAT SURVIVES AS ADDITIVE

  * §2 `prog_row_map_is_the_gate_action` — the PIN that the relabelling `modMulMCP_correct` hands
    to `specTriple_of_basis_relabel` to close the `.prog` row is *verbatim* the map the factoring
    bound's arithmetic hypothesis is about.  Nothing else states that the human-reviewable
    `ensures` line and the bound's input are one function, and without it they can drift.
  * §4's three anti-vacuity controls.
  * §3 is kept only as the `modexpFamilyMCP`-phrased twin, and it is now DERIVED from
    `astShorProgram_factors` rather than re-proved, so there is exactly one proof in the tree.

  ## §1★ THE CHAIN, FOR ORIENTATION

      50_Shor.prog, gadget `modMulMCP`
        │   ensures  {{ |rev(bits,(a*u) % N)⟩_q[0,bits) ⊗ |0⟩_q[bits,(4*bits)+3) }}
        ├─[`modMulMCP_toGate`]──────────► `modmult_MCP_gate bits N a ainv`
        ├─[`rfl`]──────────────────────► `modexpFamilyMCP bits N a ainv i` = `astModMulFamily …`
        ├─[`modmult_MCP_gate_apply_encode`]─► `x ↦ (a*x) % N` on `encodeDataZeroAnc`   ← §2 pins this
        └─[`astShorProgram_factors`]───► a nontrivial divisor of `N`, Pr ≥ κ/(log₂N)⁴

  The last arrow is the extra math and the only non-circuit input: order-finding ⇒ continued
  fractions ⇒ `gcd(a^{r/2}±1, N)`.

  ## §V ⚠ SCOPE

  `modMulMCP` is `50_Shor.prog`'s VANILLA multiplier.  Gidney's measured/windowed adder is a
  different lane — and one that is FURTHER ALONG than this file: see
  `Audit/CainXu2026/GidneyMeasuredCapstone.lean`, whose own header marks it "TYPE B" (the bound is
  on the reversible twin, reached from the measured circuit through a per-iterate BASIS-state
  bridge; the measured QPE composition is not taken).  That coherence gap, not the routing, is the
  frontier.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Shor.Proof
import FormalRV.Arithmetic.ModExp.ModExpCorrectness
import FormalRV.NumberTheory.ShorFactoringEndToEnd
import FormalRV.Shor.ProgramAdapters.VanillaFactoring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.QParamSpecFactoring

open FormalRV.BQAlgo
open FormalRV.SQIRPort
open FormalRV.NumberTheory.ShorFactoring
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Shor.ProgramAdapters
-- `astModMulFamily`/`astModMulFamily_eq` are in the nested `SpecTransplant` namespace.
open FormalRV.Shor.ProgramAdapters.SpecTransplant
-- ⚠ `Circ`/`GExpr`/`MapExpr` live in `Shor.Program.GateLang` and the `Gate` TYPE in
-- `Framework` -- `open FormalRV.BQAlgo` supplies `Gate.toUCom` (a def whose NAME starts
-- `Gate.`) but not the type itself, which is why `(g : Gate)` was an unknown identifier.
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 THE ARTIFACT IS THE ORACLE

⚠ Both theorems here are convenience instances of facts the tree already had — see §0.  They are
kept because they name the `i`-th squared constant explicitly, which is the form the QPE ladder
consumes, and because §3 quotes the second one. -/

/-- **THE `.prog` CALL, AT THE `i`-th SQUARED CONSTANT, IS THE ORACLE'S `i`-th GATE.**
`modMulMCP_toGate` at `a := a^(2^i) % N`, `ainv := ainv^(2^i) % N` — the same capstone
`astModMulFamily_eq` uses, instantiated at the constants `modexpOracleFamily` supplies. -/
theorem prog_call_toGate (bits N a ainv F i : Nat) (env1 env2 : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F + 27) env1
      (Circ.call "modMulMCP"
        [GExpr.lit bits, GExpr.lit N,
         GExpr.lit (a ^ (2 ^ i) % N), GExpr.lit (ainv ^ (2 ^ i) % N)]
        MapExpr.idM)).toGate? env2 []
      = some (modmult_MCP_gate bits N (a ^ (2 ^ i) % N) (ainv ^ (2 ^ i) % N)) :=
  modMulMCP_toGate bits N (a ^ (2 ^ i) % N) (ainv ^ (2 ^ i) % N) F env1 env2

/-- **THE ORACLE FAMILY IS THE `.prog` GADGET, MEMBER BY MEMBER.**  `rfl` — `modexpFamilyMCP` is
*defined* as `modexpOracleFamily … (fun c cinv => modmult_MCP_gate bits N c cinv)`. -/
theorem prog_gate_is_the_oracle (bits N a ainv i : Nat) :
    modexpFamilyMCP bits N a ainv i
      = Gate.toUCom (bits + sqir_modmult_rev_anc bits)
          (modmult_MCP_gate bits N (a ^ (2 ^ i) % N) (ainv ^ (2 ^ i) % N)) :=
  rfl

/-- **THE TWO PHRASINGS OF THE ORACLE FAMILY COINCIDE.**  `astModMulFamily` is built from the
frozen AST (`Circ.toGate` of `cModMulMCP`); `modexpFamilyMCP` from `modmult_MCP_gate` directly.
`astModMulFamily_eq` bridges them — and `f_modmult_circuit_verified_bits` is `modexpFamilyMCP`
unfolded, so that theorem serves at this type without further work. -/
theorem ast_eq_modexpFamilyMCP (bits N a ainv : Nat) :
    astModMulFamily a ainv N bits = modexpFamilyMCP bits N a ainv :=
  astModMulFamily_eq a ainv N bits

/-! ## §2 THE `ensures` LINE AND THE FACTORING INPUT ARE ONE MAP

★ **This section is the additive one.**  `modMulMCP_correct` closes the `.prog` row by handing
`specTriple_of_basis_relabel` the relabelling `encodeDataZeroAnc bits (sqir_modmult_rev_anc bits)
((a * u) % N)`.  The theorem below says the lowered gate PERFORMS that relabelling — so the
human-reviewable `ensures` text and the bound's arithmetic hypothesis are the same statement, not
two that happen to agree today. -/

/-- ★★★★★ **THE SPEC'S MAP IS THE GATE'S ACTION.**  The right-hand side is verbatim the witness
`modMulMCP_correct` supplies (see `Corpus/Shor/Proof.lean:7943`), and the statement as a whole is
the `h_apply` hypothesis of `MCPBridge`'s
`toUCom_satisfies_MultiplyCircuitProperty_of_applyNat_encodeDataZeroAnc`. -/
theorem prog_row_map_is_the_gate_action
    (bits N a ainv x : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_ainv_le : ainv ≤ N) (hx : x < N) (h_inv : (a * ainv) % N = 1) :
    Gate.applyNat (modmult_MCP_gate bits N a ainv)
        (encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) x)
      = encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) ((a * x) % N) :=
  modmult_MCP_gate_apply_encode bits N a ainv x hbits hN_pos hN hN2 h_ainv_le hx h_inv

/-! ## §3 THE FACTORING BOUND, IN THE `modexpFamilyMCP` PHRASING

⚠ **DERIVED, NOT RE-PROVED.**  `astShorProgram_factors` is the theorem; this is the same fact
transported along §1's family equality.  If you want the statement, cite `astShorProgram_factors`. -/

/-- **`50_Shor.prog`'s `modMulMCP` GADGET FACTORS `N`** — `astShorProgram_factors` rephrased over
`modexpFamilyMCP`, which `prog_gate_is_the_oracle` exhibits gate-by-gate as the `.prog`'s own
gadget.  Hypotheses are exactly `astShorProgram_factors`'s. -/
theorem prog_modMulMCP_factors_N
    (bits N a ainv m r : Nat)
    (h_setting : BasicSettingRelaxed a r N m bits)
    (h_sizing : VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1)
    (hN1 : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProb a N m bits (sqir_modmult_rev_anc bits)
        (modexpFamilyMCP bits N a ainv)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  have h := astShorProgram_factors a ainv r N m bits h_setting h_sizing h_inv hN1 hr_even hgood
  rwa [ast_eq_modexpFamilyMCP] at h

/-! ## §4 ANTI-VACUITY CONTROLS -/

/-- **CONTROL (1) — THE BOUND IS A POSITIVE NUMBER.**  `κ ≈ 0.0549 > 0`, so for `log₂ N > 0` the
right-hand side of §3 is strictly positive and the inequality has content. -/
theorem the_bound_is_positive (N : Nat) (h : 0 < Nat.log2 N) :
    0 < κ / (Nat.log2 N : ℝ) ^ 4 := by
  have hlog : (0 : ℝ) < (Nat.log2 N : ℝ) := by exact_mod_cast h
  have := κ_pos
  positivity

/-- **CONTROL (2) — THE ORACLE ACTS.**  At `bits = 3, N = 3, a = ainv = 2` (so `2*2 % 3 = 1` and
`2*N ≤ 2^bits`), the `.prog`'s gate maps the encoding of `1` to the encoding of `2`, a DIFFERENT
basis state.  So §3 is not a statement about an identity circuit. -/
theorem the_prog_gate_is_not_the_identity :
    Gate.applyNat (modmult_MCP_gate 3 3 2 2)
        (encodeDataZeroAnc 3 (sqir_modmult_rev_anc 3) 1)
      ≠ encodeDataZeroAnc 3 (sqir_modmult_rev_anc 3) 1 := by
  rw [prog_row_map_is_the_gate_action 3 3 2 2 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  intro h
  have h2 := congrFun h 2
  rw [encodeDataZeroAnc_data (n := 3) (by norm_num) (by norm_num),
      encodeDataZeroAnc_data (n := 3) (by norm_num) (by norm_num)] at h2
  exact absurd h2 (by decide)

/-- **CONTROL (3) — THE `.prog` LINK IS NOT VACUOUS.**  `prog_call_toGate` returns `some`: the
`modMulMCP` call really does elaborate to a gate, so §1 is not a statement about a `none`. -/
theorem prog_call_really_lowers (bits N a ainv F i : Nat) (env1 env2 : List (String × Nat)) :
    ((FormalRV.QParam.elabAt shGadgets [] (F + 27) env1
      (Circ.call "modMulMCP"
        [GExpr.lit bits, GExpr.lit N,
         GExpr.lit (a ^ (2 ^ i) % N), GExpr.lit (ainv ^ (2 ^ i) % N)]
        MapExpr.idM)).toGate? env2 []).isSome := by
  rw [prog_call_toGate]; rfl

end FormalRV.Audit.QParamSpecFactoring
