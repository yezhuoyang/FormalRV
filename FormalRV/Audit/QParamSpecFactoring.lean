/-
  FormalRV.Audit.QParamSpecFactoring —
  ★★★★★★★ **THE FACTORING SUCCESS PROBABILITY, ROUTED THROUGH A `.prog` SPEC.**

  `Audit/Gidney2025/GoldenCriterion.lean` states the same bound over `our_modmult_family`, a gate
  built in Lean under `Arithmetic/`.  That is a true theorem about a circuit, but **the QParamSpec
  language never appears in it** — no `.prog` artifact, no `spec` block, no `specTriple`.  This
  file removes that objection: it runs the bound over the oracle that `50_Shor.prog`'s
  **`modMulMCP` gadget lowers to**, and pins the identification with the artifact.

  ## §0 THE CHAIN — artifact ⇒ gate ⇒ arithmetic ⇒ number theory ⇒ a factor of `N`

      50_Shor.prog, gadget `modMulMCP`
        │   spec modMulMCP:  ∀ u < N .
        │     assumes  {{ |rev(bits, u)⟩_q[0,bits) ⊗ |0⟩_q[bits,(4*bits)+3) }}
        │     ensures  {{ |rev(bits,(a*u) % N)⟩_q[0,bits) ⊗ |0⟩_q[bits,(4*bits)+3) }}
        │
        ├─[`modMulMCP_toGate`]────────────► `modmult_MCP_gate bits N a ainv`      (§1)
        │      the ARTIFACT's elaboration, `@ shift(bits)` included
        │
        ├─[`prog_gate_is_the_oracle`, `rfl`]─► `modexpFamilyMCP bits N a ainv i`  (§1)
        │      so the family QPE consumes IS the gadget, at the squared constants
        │
        ├─[`modmult_MCP_gate_apply_encode`]─► `x ↦ (a*x) % N` on `encodeDataZeroAnc` (§2)
        │      ★ the SAME relabelling map the proved row `modMulMCP_correct` uses
        │
        ├─[`MCPBridge`]──────────────────► `MultiplyCircuitProperty` ⇒ `ModMulImpl`
        │
        └─[`shor_factoring_succeeds_good_base`]─► **a nontrivial divisor of `N`,
               with probability ≥ κ / (log₂ N)⁴**                                  (§3)

  The last arrow is the "extra math": order-finding ⇒ continued fractions ⇒ `gcd(a^{r/2}±1, N)`.
  It is number theory only — no assumption about the quantum circuit enters it.

  ## §1★ WHY THIS IS A QParamSpec STATEMENT AND NOT A COINCIDENCE

  Two facts, both proved, meet on one function:

  * `modMulMCP_correct` discharges the `.prog`'s `specTriple` row by exhibiting the basis
    relabelling `fun c' => encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) ((a * u) % N)`;
  * `modmult_MCP_gate_apply_encode` — the input to the factoring bound — is the statement that
    the lowered gate PERFORMS that same relabelling.

  So the human-reviewable `ensures` line is not decoration parallel to the proof: the map it names
  is literally the map the success-probability bound consumes.  §2 states that overlap as one
  theorem so it cannot drift.

  ## §V ⚠ SCOPE — unchanged from `GoldenCriterion.lean`, and stated again so §3 is not over-read

  `modMulMCP` is `50_Shor.prog`'s VANILLA (unmeasured, unwindowed) modular multiplier.  This file
  does NOT reach Gidney's measurement-based AND-uncompute, the windowed lookups, or Ekerå–Håstad.
  Those remain exactly as `GoldenCriterion.lean` §V describes them.  What is new here is the
  ROUTE — the bound now starts at a `.prog` artifact — not the coverage.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Shor.Proof
import FormalRV.Arithmetic.ModExp.ModExpCorrectness
import FormalRV.NumberTheory.ShorFactoringEndToEnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.QParamSpecFactoring

open FormalRV.BQAlgo
open FormalRV.SQIRPort
open FormalRV.NumberTheory.ShorFactoring
open FormalRV.QParamSpec.CorpusShor
-- ⚠ `Circ`/`GExpr`/`MapExpr` live in `Shor.Program.GateLang` and the `Gate` TYPE in
-- `Framework` -- `open FormalRV.BQAlgo` supplies `Gate.toUCom` (a def whose NAME starts
-- `Gate.`) but not the type itself, which is why `(g : Gate)` was an unknown identifier.
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 THE ARTIFACT IS THE ORACLE

Two links.  The first is a fact about `50_Shor.prog`'s text: elaborating the `modMulMCP` call
yields `modmult_MCP_gate`.  The second is that the family the Shor wrapper consumes is built from
exactly that gate, at the repeatedly-squared constants. -/

/-- ★★★★★ **THE `.prog` CALL, AT THE `i`-th SQUARED CONSTANT, IS THE ORACLE'S `i`-th GATE.**

`modMulMCP_toGate` at `a := a^(2^i) % N`, `ainv := ainv^(2^i) % N`.  Nothing is re-elaborated by
hand: the constants are the same ones `modexpOracleFamily` supplies. -/
theorem prog_call_toGate (bits N a ainv F i : Nat) (env1 env2 : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F + 27) env1
      (Circ.call "modMulMCP"
        [GExpr.lit bits, GExpr.lit N,
         GExpr.lit (a ^ (2 ^ i) % N), GExpr.lit (ainv ^ (2 ^ i) % N)]
        MapExpr.idM)).toGate? env2 []
      = some (modmult_MCP_gate bits N (a ^ (2 ^ i) % N) (ainv ^ (2 ^ i) % N)) :=
  modMulMCP_toGate bits N (a ^ (2 ^ i) % N) (ainv ^ (2 ^ i) % N) F env1 env2

/-- ★★★★★ **THE ORACLE FAMILY IS THE `.prog` GADGET, MEMBER BY MEMBER.**  `rfl` — `modexpFamilyMCP`
is *defined* as `modexpOracleFamily … (fun c cinv => modmult_MCP_gate bits N c cinv)`, so this
identifies the QPE oracle with the gate `prog_call_toGate` produces. -/
theorem prog_gate_is_the_oracle (bits N a ainv i : Nat) :
    modexpFamilyMCP bits N a ainv i
      = Gate.toUCom (bits + sqir_modmult_rev_anc bits)
          (modmult_MCP_gate bits N (a ^ (2 ^ i) % N) (ainv ^ (2 ^ i) % N)) :=
  rfl

/-- Chaining §1's two links: the QPE oracle at index `i` is the `toUCom` of whatever
`50_Shor.prog`'s `modMulMCP` call elaborates to at the `i`-th squared constant. -/
theorem oracle_is_the_elaborated_prog_call
    (bits N a ainv F i : Nat) (env1 env2 : List (String × Nat)) (g : Gate)
    (hg : (FormalRV.QParam.elabAt shGadgets [] (F + 27) env1
      (Circ.call "modMulMCP"
        [GExpr.lit bits, GExpr.lit N,
         GExpr.lit (a ^ (2 ^ i) % N), GExpr.lit (ainv ^ (2 ^ i) % N)]
        MapExpr.idM)).toGate? env2 [] = some g) :
    modexpFamilyMCP bits N a ainv i
      = Gate.toUCom (bits + sqir_modmult_rev_anc bits) g := by
  have h := (prog_call_toGate bits N a ainv F i env1 env2).symm.trans hg
  exact (prog_gate_is_the_oracle bits N a ainv i).trans (by rw [Option.some.injEq] at h; rw [h])

/-! ## §2 THE `ensures` LINE AND THE FACTORING INPUT ARE ONE MAP

`modMulMCP_correct` closes the `.prog` row with the relabelling
`encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) ((a * u) % N)`.  The theorem below says the
lowered gate performs that relabelling — i.e. the human-reviewable `ensures` text and the
hypothesis of the success-probability bound are the same statement, not two parallel ones. -/

/-- ★★★★★★ **THE SPEC'S MAP IS THE GATE'S ACTION.**  The right-hand side is verbatim the witness
`modMulMCP_correct` supplies to `specTriple_of_basis_relabel` (see `Corpus/Shor/Proof.lean`), and
the statement as a whole is the `h_apply` hypothesis of `MCPBridge`'s
`toUCom_satisfies_MultiplyCircuitProperty_of_applyNat_encodeDataZeroAnc`. -/
theorem prog_row_map_is_the_gate_action
    (bits N a ainv x : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_ainv_le : ainv ≤ N) (hx : x < N) (h_inv : (a * ainv) % N = 1) :
    Gate.applyNat (modmult_MCP_gate bits N a ainv)
        (encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) x)
      = encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) ((a * x) % N) :=
  modmult_MCP_gate_apply_encode bits N a ainv x hbits hN_pos hN hN2 h_ainv_le hx h_inv

/-- The `.prog`'s row itself, re-exported at the shape §3 needs: for every `i`, the oracle's `i`-th
member multiplies by `a^(2^i)` mod `N`.  This is `MultiplyCircuitProperty` — the `ensures` line's
content, stated about the `BaseUCom` the Shor wrapper applies. -/
theorem oracle_multiplies (bits N a ainv : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_inv_pow : ∀ i, (a ^ (2 ^ i) % N) * (ainv ^ (2 ^ i) % N) % N = 1) :
    ModMulImpl a N bits (sqir_modmult_rev_anc bits) (modexpFamilyMCP bits N a ainv) :=
  modexpFamilyMCP_ModMulImpl bits N a ainv hbits hN_pos hN hN2 h_inv_pow

/-! ## §3 THE GOLDEN CRITERION, OVER THE `.prog`'s OWN ORACLE -/

/-- ★★★★★★★ **`50_Shor.prog`'s `modMulMCP` GADGET FACTORS `N`.**

Running order-finding with the oracle that the `.prog`'s `modMulMCP` gadget elaborates to
(§1: `prog_call_toGate` + `prog_gate_is_the_oracle`), on a good base `a` (even order,
`a^(r/2) ≢ −1 mod N`), outputs a nontrivial divisor of `N` with probability at least
`κ / (log₂ N)⁴`.

★ THIS IS THE QParamSpec ROUTE.  The oracle is not a Lean-side circuit chosen to be convenient:
it is the elaboration of a gadget whose contract is written in QParamSpec, human-reviewable in
`FormalRV/QParamSpec/Corpus/Shor/50_Shor.prog`, and whose `specTriple` row is proved
(`modMulMCP_correct`).  §2 pins that the row's relabelling map and this bound's arithmetic
hypothesis are the same function.

⚠ SCOPE: see §V of this file's header — vanilla multiplier, not Gidney's measured/windowed one. -/
theorem prog_modMulMCP_factors_N
    (bits N a ainv m r : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_inv_pow : ∀ i, (a ^ (2 ^ i) % N) * (ainv ^ (2 ^ i) % N) % N = 1)
    (h_setting : BasicSettingRelaxed a r N m bits)
    (hN1 : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProb a N m bits (sqir_modmult_rev_anc bits)
        (modexpFamilyMCP bits N a ainv)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_good_base h_setting
    (oracle_multiplies bits N a ainv hbits hN_pos hN hN2 h_inv_pow)
    (fun i _ => uc_well_typed_toUCom_of_Gate_WellTyped _ _
      (modmult_MCP_gate_wellTyped bits N (a ^ (2 ^ i) % N) (ainv ^ (2 ^ i) % N)
        hbits hN_pos hN hN2))
    hN1 hr_even hgood

/-! ## §4 ANTI-VACUITY CONTROLS

Three things could make §3 empty: a zero bound, an oracle that does nothing, or a `.prog` link
that holds of any gate whatsoever.  Each is refuted. -/

/-- **CONTROL (1) — THE BOUND IS A POSITIVE NUMBER.**  `κ ≈ 0.0549 > 0`, so for `N ≥ 2` the
right-hand side of §3 is strictly positive and the inequality has content. -/
theorem the_bound_is_positive (N : Nat) (h : 0 < Nat.log2 N) :
    0 < κ / (Nat.log2 N : ℝ) ^ 4 := by
  have hlog : (0 : ℝ) < (Nat.log2 N : ℝ) := by exact_mod_cast h
  have := κ_pos
  positivity

/-- **CONTROL (2) — THE ORACLE ACTS.**  At `bits = 3, N = 3, a = ainv = 2` (so `2*2 % 3 = 1` and
`2*N ≤ 2^bits`), the `.prog`'s gate maps the encoding of `1` to the encoding of `2`, which is a
DIFFERENT basis state.  So §3 is not a statement about an identity circuit — had the gadget
elaborated to a no-op, this would fail. -/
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

/-- **CONTROL (3) — THE `.prog` LINK IS NOT VACUOUS.**  `prog_call_toGate` returns `some`, i.e. the
`modMulMCP` call really does elaborate to a gate; a `none` would make
`oracle_is_the_elaborated_prog_call`'s hypothesis unsatisfiable and §1 empty. -/
theorem prog_call_really_lowers (bits N a ainv F i : Nat) (env1 env2 : List (String × Nat)) :
    ((FormalRV.QParam.elabAt shGadgets [] (F + 27) env1
      (Circ.call "modMulMCP"
        [GExpr.lit bits, GExpr.lit N,
         GExpr.lit (a ^ (2 ^ i) % N), GExpr.lit (ainv ^ (2 ^ i) % N)]
        MapExpr.idM)).toGate? env2 []).isSome := by
  rw [prog_call_toGate]; rfl

end FormalRV.Audit.QParamSpecFactoring
