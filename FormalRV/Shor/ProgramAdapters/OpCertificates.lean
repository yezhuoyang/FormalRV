/-
  FormalRV.Shor.ProgramAdapters.OpCertificates
  ────────────────────────────────────────────
  ★ B3 — WHERE THE PROGRAM LAYER AND THE CERTIFICATE LAYER MEET.

  `REFACTOR_PLAN_SPEC_DRIVEN.md` §B3 calls the shared operation signature "the single most
  load-bearing interface in the plan".  It was never built.  Before this module:

    * the vanilla Shor headline consumed `SQIRPort.ModMulImpl` — a UNITARY-level interface
      (`uc_eval c (basis_vector …) = basis_vector …`);
    * the Phase-1B certificate layer produced `Contract.FunctionalCorrect` — a BASIS-STATE-level
      certificate over `Gate.applyNat`;
    * nothing joined them.  Grepping `FormalRV/Shor/` and `FormalRV/Arithmetic/ModMult/` for any
      `Contract.*` or `ControlledModAdd.*` predicate returned nothing: the certificate layer was
      certified, kernel-clean, and consumed by no headline.

  This module builds the join for the vanilla program's one arithmetic operation,
  `controlledModMul`.

  ## The shape

      Contract.FunctionalCorrect  (basis states, Gate.applyNat)     ← what a gadget proof produces
        + Contract.LayoutSafe     (Gate.WellTyped)
        ───────────────────────────────────────────────  §2, via MCPBridge's basis→unitary lift
      SQIRPort.MultiplyCircuitProperty / ModMulImpl                 ← what the headline consumes
        ───────────────────────────────────────────────  §3
      the frozen program's success and FACTORING capstones

  The consequence is the one B3 exists for: **a future modular-multiplier backend needs only to
  produce Contract certificates.**  It never mentions `ModMulImpl`, `uc_eval`, `basis_vector` or
  QPE — §2 supplies that hop once, for every backend.

  ## Why the functional certificate is state-level here

  `Contract.FunctionalCorrect` is parameterised by its decoder, so "the data register decodes to
  `a·x mod N`" and "the WHOLE wire state is the encoded output" are both instances of it — the
  second is the first at `decode := fun _ s => s`.  §1 names that instance `StateExact`.  The
  state-level form is the one a modular multiplier must satisfy, because the headline's
  `basis_vector` equation constrains the ancillas too: a certificate that pinned only the data
  register would leave the workspace unconstrained and the unitary statement unprovable.  That is
  `AncillaClean`-as-part-of-the-contract (plan B2.1) showing up as a typing consequence rather
  than as advice.

  ## Non-vacuity

  §4 discharges the certificate for the repo's REAL multiplier (`modmult_MCP_gate`) from
  `modmult_MCP_gate_apply_encode`, and §5 re-derives `ModMulImpl` for the AST oracle family
  through the certificate route rather than through `f_modmult_circuit_verified_bits_MMI`.  So
  the join is exercised end to end, not merely stated.
-/
import FormalRV.Shor.ProgramAdapters.LibraryAnchor
import FormalRV.Contract.Instances.GateIR
import FormalRV.Arithmetic.MCPBridge
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange.CleanBundleAndAdapter

namespace FormalRV.Shor.ProgramAdapters.Ops

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo FormalRV.SQIRPort
open FormalRV.Contract

/-! ## §1. The operation's call site and its state-level certificate -/

/-- **`MulSite`** — one invocation of a modular multiplier: the live datum `x`.  The width,
modulus and multiplier constant are fixed per family and appear as parameters, exactly as they
do in `MultiplyCircuitProperty`. -/
structure MulSite where
  /-- The live datum. -/
  x : Nat

/-- **`StateExact φ Pre target impl`** — the implementation takes the entry state to the declared
EXIT STATE, not merely to a state whose data register decodes correctly.

Definitionally `Contract.FunctionalCorrect` at `decode := fun _ s => s`: this is a use of the
generic vocabulary, not a new notion, and the `rfl` below records that. -/
def StateExact {Cfg C S : Type} (φ : Interp Cfg C S) (Pre : Cfg → Prop)
    (target : Cfg → S) (impl : Cfg → C) : Prop :=
  FunctionalCorrect φ Pre (fun _ s => s) target impl

theorem stateExact_eq_functionalCorrect {Cfg C S : Type} (φ : Interp Cfg C S)
    (Pre : Cfg → Prop) (target : Cfg → S) (impl : Cfg → C) :
    StateExact φ Pre target impl = FunctionalCorrect φ Pre (fun _ s => s) target impl := rfl

/-- The `Gate` interpretation for a modular multiplier at width `n` with `anc` ancillas: the
entry state is the canonical encoding of the datum with a zeroed workspace. -/
def mulInterp (n anc : Nat) : Interp MulSite Gate (Nat → Bool) :=
  GateIR.interp (fun c => encodeDataZeroAnc n anc c.x)

/-- The declared exit state: the encoding of `a·x mod N`. -/
def mulTarget (a N n anc : Nat) : MulSite → (Nat → Bool) :=
  fun c => encodeDataZeroAnc n anc ((a * c.x) % N)

/-- The call-site precondition: the datum is reduced mod `N`. -/
def MulPre (N : Nat) : MulSite → Prop := fun c => c.x < N

/-! ## §2. THE JOIN — a basis-state certificate implies the headline's unitary interface

This is the hop the plan asks for.  It is proved once, generically in the gate, and every
backend rides it. -/

/-- **★ Contract certificate ⟹ `MultiplyCircuitProperty`.**

Given only

  * `Contract.LayoutSafe` — the gate is well-typed at `n + anc`, and
  * `Contract.StateExact`  — it maps the encoded input state to the encoded output state,

the gate's unitary lowering satisfies the interface the Shor headline consumes.  No caller of
this lemma mentions `uc_eval`, `basis_vector`, or QPE.

Proof: `MCPBridge.toUCom_satisfies_MultiplyCircuitProperty_of_applyNat_encodeDataZeroAnc`, i.e.
the repo's existing basis→unitary lift, fed from the generic certificates instead of from a
bespoke hypothesis. -/
theorem multiplyCircuitProperty_of_certificates
    {a N n anc : Nat} {g : Gate} (hN : N ≤ 2 ^ n)
    (hlayout : LayoutSafe (GateIR.wellTyped (fun _ : MulSite => n + anc))
      (fun _ => True) (fun _ => g))
    (hstate : StateExact (mulInterp n anc) (MulPre N) (mulTarget a N n anc) (fun _ => g)) :
    MultiplyCircuitProperty a N n anc (Gate.toUCom (n + anc) g) :=
  toUCom_satisfies_MultiplyCircuitProperty_of_applyNat_encodeDataZeroAnc
    (hlayout ⟨0⟩ trivial) hN (fun x hx => hstate ⟨x⟩ hx)

/-! ## §3. From the op certificate to the whole program

A FAMILY of certificates — one per QPE iterate — gives `ModMulImpl`, and therefore the frozen
program's success and factoring capstones. -/

/-- **`ModMulOpCertified a N n anc gs`** — the operation-level certificate BUNDLE for a whole
QPE oracle family: at every iterate `i`, the gate `gs i` is well-typed and state-exact for
multiplication by `a^(2^i)`.

This is the B3 signature: what a backend must supply, stated entirely in `Contract` vocabulary. -/
structure ModMulOpCertified (a N n anc : Nat) (gs : Nat → Gate) : Prop where
  /-- Every iterate is well-typed at the declared width.  Stated at the TRIVIAL precondition,
  not at `MulPre`: typing is a property of the emitted term and does not depend on the datum
  being in range.  Gating it on the semantic precondition would make it vacuous at `N = 0` and
  would silently couple the layout obligation to the specification. -/
  layout : ∀ i, LayoutSafe (GateIR.wellTyped (fun _ : MulSite => n + anc))
    (fun _ => True) (fun _ => gs i)
  /-- Every iterate maps the encoded input to the encoded output for `a^(2^i)`. -/
  state : ∀ i, StateExact (mulInterp n anc) (MulPre N)
    (mulTarget (a ^ (2 ^ i)) N n anc) (fun _ => gs i)

/-- **★ The op certificate discharges the headline's oracle interface.** -/
theorem modMulImpl_of_certified {a N n anc : Nat} {gs : Nat → Gate}
    (hN : N ≤ 2 ^ n) (h : ModMulOpCertified a N n anc gs) :
    ModMulImpl a N n anc (fun i => Gate.toUCom (n + anc) (gs i)) :=
  fun i => multiplyCircuitProperty_of_certificates hN (h.layout i) (h.state i)

/-- **★ B3, END TO END — the frozen program's FACTORING capstone from Contract certificates.**

A backend supplies `ModMulOpCertified` — well-typedness and state-exactness, both in the generic
`Contract` vocabulary — and gets the whole vanilla claim: `shorProgram`'s oracle family factors
`N` with probability `≥ κ/(log₂N)⁴`.  Nothing in the hypotheses mentions `uc_eval`,
`MultiplyCircuitProperty`, `ModMulImpl`, QPE, or continued fractions. -/
theorem shorProgram_factors_of_certificates
    {a N m n anc r : Nat} {gs : Nat → Gate}
    (h_basic_r : BasicSettingRelaxed a r N m n)
    (hN_le : N ≤ 2 ^ n)
    (h : ModMulOpCertified a N n anc gs)
    (h_wt : ∀ i, i < m → uc_well_typed (Gate.toUCom (n + anc) (gs i)))
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    FormalRV.NumberTheory.ShorFactoring.factoringSuccessProb a N m n anc
        (fun i => Gate.toUCom (n + anc) (gs i)) ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  FormalRV.NumberTheory.ShorFactoring.shor_factoring_succeeds_good_base
    h_basic_r (modMulImpl_of_certified hN_le h) h_wt hN hr_even hgood

/-! ## §4. Non-vacuity — the certificate holds for the repo's REAL multiplier

`modmult_MCP_gate` is the gate the verified family and hence `VerifiedShor.correct` actually
run.  Its basis-state behaviour is already proved (`modmult_MCP_gate_apply_encode`); this section
re-presents it as a `Contract` certificate, which is the whole point: the existing proof IS the
certificate, once the vocabulary can express it. -/

/-- The real multiplier is state-exact — the certificate, from the existing basis-state lemma. -/
theorem modmult_stateExact (bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_ainv_le : ainv ≤ N) (h_inv : (a * ainv) % N = 1) :
    StateExact (mulInterp bits (sqir_modmult_rev_anc bits)) (MulPre N)
      (mulTarget a N bits (sqir_modmult_rev_anc bits))
      (fun _ => modmult_MCP_gate bits N a ainv) := by
  intro c hc
  exact modmult_MCP_gate_apply_encode bits N a ainv c.x hbits hN_pos hN hN2 h_ainv_le hc h_inv

/-- The real multiplier is well-typed — the layout certificate, from the existing lemma. -/
theorem modmult_layoutSafe (bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    LayoutSafe (GateIR.wellTyped (fun _ : MulSite => bits + sqir_modmult_rev_anc bits))
      (fun _ => True) (fun _ => modmult_MCP_gate bits N a ainv) :=
  fun _ _ => modmult_MCP_gate_wellTyped bits N a ainv hbits hN_pos hN hN2

/-! ## §5. The AST family's oracle interface, RE-DERIVED through the certificate route

`SpecTransplant` discharges `ModMulImpl` for the AST family by applying
`f_modmult_circuit_verified_bits_MMI` — a bespoke, multiplier-specific theorem.  This section
gets the SAME conclusion from §4's two `Contract` certificates through §2's generic join, so the
route a future backend would take is exercised on the backend that exists. -/

/-- Reducing the multiplier mod `N` does not change the declared exit state: `(c%N)·x ≡ c·x`. -/
theorem mulTarget_mod (c N n anc : Nat) :
    mulTarget (c % N) N n anc = mulTarget c N n anc := by
  funext s
  simp only [mulTarget, Nat.mod_mul_mod]

/-- **The repo's real oracle family satisfies the op-certificate bundle.** -/
theorem sqirFamily_certified (a ainv N bits : Nat)
    (hbits : 1 ≤ bits) (hN_ge_2 : 2 ≤ N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    ModMulOpCertified a N bits (sqir_modmult_rev_anc bits)
      (fun i => modmult_MCP_gate bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)) where
  layout i := modmult_layoutSafe bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)
    hbits (by omega) hN hN2
  state i := by
    have hlt : (ainv ^ (2 ^ i)) % N < N := Nat.mod_lt _ (by omega)
    have h := modmult_stateExact bits N ((a ^ (2 ^ i)) % N) ((ainv ^ (2 ^ i)) % N)
      hbits (by omega) hN hN2 (Nat.le_of_lt hlt)
      (FormalRV.BQAlgo.pow_iter_inverse_mod a ainv N i hN_ge_2 h_inv)
    rwa [mulTarget_mod] at h

/-- **★ `ModMulImpl` for the AST oracle family, from `Contract` certificates alone.**

Same conclusion as `SpecTransplant`'s route, reached through §2's generic join instead of
through `f_modmult_circuit_verified_bits_MMI`.  The hypotheses are the multiplier's sizing
conditions; nothing here mentions `uc_eval` or `basis_vector`. -/
theorem astModMulFamily_MMI_via_certificates (a ainv N bits : Nat)
    (hbits : 1 ≤ bits) (hN_ge_2 : 2 ≤ N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    ModMulImpl a N bits (sqir_modmult_rev_anc bits)
      (FormalRV.Shor.ProgramAdapters.SpecTransplant.astModMulFamily a ainv N bits) := by
  rw [FormalRV.Shor.ProgramAdapters.SpecTransplant.astModMulFamily_eq]
  exact modMulImpl_of_certified hN
    (sqirFamily_certified a ainv N bits hbits hN_ge_2 hN hN2 h_inv)

end FormalRV.Shor.ProgramAdapters.Ops

#verify_clean FormalRV.Shor.ProgramAdapters.Ops.stateExact_eq_functionalCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.multiplyCircuitProperty_of_certificates
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.modMulImpl_of_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.shorProgram_factors_of_certificates
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.modmult_stateExact
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.modmult_layoutSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.mulTarget_mod
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.sqirFamily_certified
#verify_clean FormalRV.Shor.ProgramAdapters.Ops.astModMulFamily_MMI_via_certificates
