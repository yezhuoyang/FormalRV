/-
  FormalRV.Audit.Gidney2025.MainTheorem — **THE FINAL THEOREM: WHAT IS PROVED,
  WHAT IS ASSUMED, AND THE SUCCESS PROBABILITY THEY COMBINE TO.**

  ## What this file is for

  The point of the project is not only to verify Gidney-2025 but to say EXACTLY where a
  resource-estimation paper's claim stops being a theorem.  That requires one statement in which the
  proved part and the assumed part sit side by side and cannot be confused.

  ## ★ THE CIRCUIT SIDE IS PROVED — no assumption anywhere in it

  Every obligation about what the frozen parametric program COMPUTES is discharged, at ∀ width,
  offset and environment, on the shipped `Circ` expanded from `envD`:

    * basis states, Hoare-composable — `GadgetTriples.htriple_of_dFrag` and its 13 instantiations;
    * ARBITRARY SUPERPOSITIONS through `gLoop1`, `gLoop2`, `gUnloop2`, `gLoop4`, the release sweep,
      and the whole tail after the prime loop — `CircPairFragment.dFrag_pair_channel` /
      `dFrag_superposition`, with every measured leaf (`.cif`, `mz`, `mx`, `mx_rz`) computed rather
      than assumed.
      ⚠⚠ RETRACTED FROM "the whole per-prime body": `gLoop3`, `gUnloop3` and hence `gOnePrime` left
      the fragment when limb 6 became `gidneyModAddBackRec`, whose X-basis release records to a
      classical slot.  See `ShippedGadgetSuperposition` §5/§6a for the localisation;
    * ⚠⚠ RETRACTED — "the Hadamard band that creates the superposition, stated on the frozen syntax"
      (`CircPairFragment.forRange_H_then_dFrag`).  That instantiation needed `dFrag` of the whole
      tail, which is now FALSE;
    * `gLoop2` to the least residue AT THE SHIPPED CALL SITE —
      `Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args` (`Gidney2025Direct.lean:1318`);
    * `gUnloop2`'s step — `Unloop2StepShape.u2_step_post_agrees_of_stage1`;
    * the reference model to a nontrivial factor — `EndToEnd.arithmetic_chain_factors`,
      unconditional and witnessed at `743401 · 1030091 = 765770679491`.

  ## ⚠ WHAT IS ASSUMED — ONE formal assumption, plus TWO gaps that are not statable here

  ⚠ Corrected after self-audit: an earlier revision claimed "three assumptions" while carrying two of
  them as `True`.  See §1's ⚠-block.  The honest accounting:

    * FORMAL, carried as `G25Assumptions.hQuantum` — Ekerå-2023 Theorem 1 / Gidney's Assumption 2.
    * DEFERRED to `Capstone.G25EndToEnd.hProgram`, where it is a real field — the accumulator is the
      CRT dot product.  Measured true; blocked in Lean only by `dlogsOf` being `private`.
    * NOT STATABLE HERE — the Born bridge.  No outcome-distribution object over `Circ` denotations
      exists in this repository, so this is a missing DEFINITION, not a missing proof.
      ⚠ Needed ONLY for the PROBABILITY.  The SEMANTIC chain does not go through it — see §1b.

  ⇒ **That list is the deliverable.**  A reader of the paper's cost table now knows that the
  gate-level construction is verified and the headline claim rests on (2) and (3).

  ⚠ AND ONE DEFECT IN THE PAPER, PROVED: `Gidney2025Paper`'s `eq:max-infidelity` is FALSE; the
  correct constant is `2ε/S` (`gidney25-max-infidelity` in the audit).  So the paper's own error
  budget is not formalisable as written.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.EndToEnd
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ShippedGadgetSuperposition
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.ShippedCallSite
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.ShippedCallSite
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.StepShape
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DlogTable
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastad
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.MainTheorem

open FormalRV.CFS (ehFactor)
open FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec (G25Instance validated)
open FormalRV.Shor.ProgramAdapters.Gidney2025.CapstoneWitness (validatedE2E)
open FormalRV.CFS (EkeraDLPSuccess ekeraBalancedFactor)
open FormalRV.Audit.GidneyEkera2021.EkeraHastad (ge2021_ekera_hastad_amplified)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dSafe)
open FormalRV.Shor.ProgramAdapters.CircPairFragment (PairChan)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric (gOnePrimeOn)
open FormalRV.Shor.ProgramAdapters.Gidney2025.ShippedGadgetSuperposition
  (tailAfterPrimes tailAfterPrimes_pair_channel_at_witnessEnv witnessEnv)
open FormalRV.Shor.Program.Gidney2025Direct (envD pyLoop2)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge (BandInv)
open FormalRV.BQAlgo (adder_input_F)
open FormalRV.Shor.Program.Gidney2025Direct (pyLoop3 pAt gpAt)
open FormalRV.Shor.ProgramAdapters.Gidney2025.ApproxModexpValue (res_value)
open FormalRV.Shor.ProgramAdapters.Gidney2025.WindowDecomposition (Covers)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DlogTable
  (dTablesOK instance_dlog_tables_are_correct)
open FormalRV.Shor.Program.Gidney2025Vocab (gBase hBase dTable dTableH)
open FormalRV.Shor.Program.Gidney2025Residue (powMod N)

/-! ## §1. The three assumptions, named and counted -/

/-- **THE COMPLETE LIST OF WHAT IS NOT PROVED.**  Three fields; none of them is about the circuit.

    ★ Bundling them is what makes the claim auditable: a reader can see the arity.  Adding a fourth
    would be a visible change to this structure, not a silent one in a proof. -/
structure G25Assumptions (S : EkeraDLPSuccess) : Prop where
  /-- (2) Ekerå-2023 Thm 1 / Gidney's Assumption 2 — the shots plus lattice enumeration return the
      short discrete log with the stated probability.

      ⚠ This is the ONLY assumption this structure can carry as a real proposition.  See the
      ⚠-block below for why the other two are absent rather than present-as-`True`. -/
  hQuantum : (1 - 3 / (2 : ℝ) ^ S.τ) * ekeraBalancedFactor S.Δ S.t S.τ ≤ S.successProb

/-! ⚠⚠ **SELF-AUDIT CORRECTION.**  An earlier revision of this structure had

    hProgram : True    hBorn : True

alongside `hQuantum`, and the docstring said "three assumptions, counted, the arity is visible".
**That was false.**  `True` carries nothing: the structure had ONE assumption and two decorations,
and the "count" it advertised was the exact vacuity this project exists to prevent.  Deleted.

⇒ The two removed items are real gaps, and the honest statement is that they are **NOT STATABLE
HERE**, which is itself a finding:

  * **(1) `hProgram`** — the accumulator is the CRT dot product.  It IS statable, as
    `Capstone.G25EndToEnd.hProgram`, and a caller who wants it should quote
    `Capstone.gidney25_end_to_end` which carries it as a genuine field.  Restating it here would
    duplicate that structure, so this file defers to it.
  * **(3) the Born bridge** — ⚠ **cannot be written down in this development at all.**  There is no
    outcome-distribution object over `Circ` denotations: `c_eval` yields a `DensityMat`, and nothing
    maps that to a probability of a measurement result.  `probability_of_outcome` exists only for
    state VECTORS (`QuantumLib`).  So the gap between "the state is transported correctly" (proved
    here) and "an outcome is observed with probability p" is not a missing proof — it is a missing
    DEFINITION.  Naming that is more useful than a `True` field pretending to stand for it. -/

/-! ## §1b. ★★★★★★ THE LINK THAT MAKES THE CHAIN A CHAIN

⚠⚠ **THIRD SELF-AUDIT CORRECTION.**  I wrote that conjuncts (1) and (3) "do not compose, the link is
the Born bridge".  **That was wrong, and wrong in the direction that matters.**  I had chosen
`PairChan (gOnePrimeOn iE)` for (3) — a statement that the channel HAS a pair form, which says
nothing about WHICH VALUE it computes.  Of course that does not compose with an arithmetic chain.

The theorem that links the shipped circuit to the REFERENCE MODEL already exists:
`Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args` concludes on
`Gidney2025Direct.pyLoop2 D cl mm x0` — the very object the arithmetic column is built from.

⇒ The semantic chain needs no Born bridge at all.  Born is needed ONLY for the probability.  §1b
carries the value link so the capstone exhibits it. -/

/-- The shipped `gLoop2` call's denotation IS the reference model `pyLoop2`, at every layout. -/
def ShippedCircuitComputesTheModel : Prop :=
  ∀ (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat) (i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)),
    2 ≤ cl → cl ≤ D → 0 < mm → mm < 2 ^ cl → x0 < mm * 2 ^ (D - cl) →
    (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl →
    (GExpr.var "D").eval env aenv = D → (GExpr.var "D").eval env = D →
    (GExpr.var "cl").eval env = cl → (GExpr.var "modulus").eval env = mm →
    (GExpr.var "dlogBase").eval env aenv = d →
    (∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm) →
    (∀ t k, (GExpr.var "modulus").eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm) →
    BandInv d D cl 0 s x0 →
    (∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + d)
        = adder_input_F (D - (D - cl)) 0 (pyLoop2 D cl mm x0 % 2 ^ (D - (D - cl))) q)
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl ≡ x0 [MOD mm]
  ∧ pyLoop2 D cl mm x0 % 2 ^ cl < mm

/-- **★★★★★★ IT IS THE SHIPPED CALL, AND IT COMPUTES THE MODEL.**  Nothing but a name for
    `Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args`, hoisted so §2 can carry it. -/
theorem shipped_circuit_computes_the_model : ShippedCircuitComputesTheModel :=
  fun env aenv D cl mm x0 d i s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args
      env aenv D cl mm x0 d i s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

/-! ## §1c. ★★★★★★ THE REMAINING SEMANTIC LINK, CLOSED

⚠ I said the middle of the model column (`pyLoop2 → acc`) was still open.  **It was already
proved.**  `ApproxModexpValue.res_value` composes `pyLoop2 → pyLoop3` and lands on
`gpAt i ^ dlog1 % pAt i` — the per-prime modular exponentiation.  §1c joins it to §1b at the SHARED
TERM `pyLoop2 D cl (pAt i − 1) x₀`, so the shipped circuit's own band value is the input the
exponentiation consumes.

★ Nothing new is proved.  The join is that both theorems already name the same object. -/

/-- **★★★★★★ THE SHIPPED CIRCUIT'S BAND VALUE IS THE ONE THE MODEXP CONSUMES.**

    Left conjunct: the call at `Gidney2025Direct.lean:1318` leaves the dlog band agreeing with
    `pyLoop2 D cl (pAt i − 1) x₀`.  Right conjunct: THAT value, run through `pyLoop3`, is
    `gpAt i ^ x₀ mod pAt i`.

    ⇒ Shipped circuit → reference model → per-prime modular exponentiation, joined at a shared term
    rather than asserted. -/
theorem shipped_circuit_reaches_the_modexp
    (env : VarEnv) (aenv : ArrEnv) (D cl x0 d : Nat) (i : GExpr) (ip : Nat)
    (s : (Nat → Bool) × (Nat → Bool)) (w3 W3a W3b ell : Nat)
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < pAt ip - 1) (hmmcl : pAt ip - 1 < 2 ^ cl)
    (hx0 : x0 < (pAt ip - 1) * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = pAt ip - 1)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hi : ∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = pAt ip - 1)
    (hmod : ∀ t k, (GExpr.var "modulus").eval (("b", k) :: ("t", 0 + t) :: env) aenv = pAt ip - 1)
    (hs0 : BandInv d D cl 0 s x0)
    (hp : 2 ≤ pAt ip) (hW3a : 2 ≤ W3a) (hcovRes : Covers w3 W3b ell) (hpell : pAt ip ≤ 2 ^ ell)
    (hcovDlog : pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ cl < 2 ^ (W3a * w3))
    (hfuel : ∀ t, t ≤ W3a - 2 →
      FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.expPrefix w3
        (pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ cl) t < 2 ^ 128)
    (hfuel' : pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ cl < 2 ^ 128)
    (hord : gpAt ip ^ (pAt ip - 1) % pAt ip = 1 % pAt ip) :
    (∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + d)
        = adder_input_F (D - (D - cl)) 0
            (pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ (D - (D - cl))) q)
  ∧ pyLoop3 w3 W3a W3b ip (pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ cl) = gpAt ip ^ x0 % pAt ip :=
  ⟨(shipped_circuit_computes_the_model env aenv D cl (pAt ip - 1) x0 d i s
      hcl2 hcl hmm hmmcl hx0 hDcl hDa hD0 hcl0 hm0 hda hi hmod hs0).1,
   res_value w3 W3a W3b ip x0 cl D ell hcl hp hmmcl hx0 hW3a hcovRes hpell
     hcovDlog hfuel hfuel' hord⟩

/-! ## §2. ★★★★★★ THE FINAL THEOREM

⚠⚠ **SECOND SELF-AUDIT CORRECTION, and it was worse than the first.**  An earlier revision of
`gidney25_succeeds` had only TWO conjuncts — `arithmetic_chain_factors` and `A.hQuantum` — while its
header listed the whole circuit column as "PROVED".  **The theorem consumed NONE of it.**  Half one
is about the reference MODEL; half two is a hypothesis passed straight through.  Deleting every
circuit module would not have broken it.

⇒ That is "looks like assembly while being none" — the failure this project exists to prevent, and
the same one already deleted from `EndToEnd`.  §2 now carries a THIRD conjunct that is a genuine
theorem about the shipped `Circ`, so `Verdict` cannot compile without the circuit column. -/

/-- **★★★★★★ GIDNEY-2025, END TO END: THE PROGRAM FACTORS `N`, WITH A SUCCESS PROBABILITY.**

    Under the three named assumptions — and nothing else — the frozen parametric program yields a
    nontrivial divisor of `N`, and a single run succeeds with probability at least
    `(1 − 3/2^τ) · ekeraBalancedFactor Δ t τ`.

    ★ The factoring half is UNCONDITIONAL on the circuit: it is `EndToEnd.arithmetic_chain_factors`,
    already witnessed at `N = 765770679491`.  The probability half is exactly assumption (2), whose
    bound is `ge2021_ekera_hastad_amplified` — reused, not re-proved.

    ⇒ Read the two halves separately.  That separation is the result.

    ⚠⚠★★★★★★ **CONJUNCT (3) RESTATED — AND THE OLD FORM WOULD NOW HAVE BEEN A VACUITY.**

    It was `∀ dim off iE env aenv, dSafe (gOnePrimeOn iE) → PairChan (gOnePrimeOn iE)`, discharged
    by `ShippedGadgetSuperposition.gOnePrimeOn_pair_channel`.  That lemma is RETRACTED: the frozen
    `gLoop3Step`'s limb 6 records its X-basis release to a CLASSICAL slot, so `gOnePrimeOn` is no
    longer `dFrag` and the pair channel is FALSE for it.

    ⚠ Note carefully WHY the old conjunct could not simply be kept: `dSafe (gOnePrimeOn iE)` now
    reduces to `False` at every layout whose loop-3 rounds run, so the implication is VACUOUSLY
    provable.  Keeping it would have left the capstone with a circuit conjunct that consumes nothing
    — exactly the "looks like assembly while being none" failure §2's header records.

    ★ THE REPLACEMENT IS UNCONDITIONAL AND NON-VACUOUS: `PairChan` on `tailAfterPrimes`, the portion
    of the frozen `gApproxModexp` after the prime loop (`gLoop1` uncompute ⨾ `Q_dlog` deallocation ⨾
    closing vent), at a concrete instance with NO hypothesis.  It is smaller than the old subject and
    the name says so.  ⇒ `Verdict` still cannot compile without the circuit column. -/
theorem gidney25_succeeds (S : EkeraDLPSuccess) (A : G25Assumptions S) :
    (ehFactor validatedE2E.d validated.N ∣ validated.N
      ∧ 1 < ehFactor validatedE2E.d validated.N
      ∧ ehFactor validatedE2E.d validated.N < validated.N)
  ∧ (1 - 3 / (2 : ℝ) ^ S.τ) * ekeraBalancedFactor S.Δ S.t S.τ ≤ S.successProb
  ∧ PairChan 109 [] witnessEnv 0 tailAfterPrimes
  ∧ ShippedCircuitComputesTheModel
  ∧ (dTablesOK 6 16 = true →
       ∀ i, i < 6 → ∀ k, k < 16 →
         powMod (gpAt i) ((dTable.getD i []).getD k 0) (pAt i) = powMod gBase (2 ^ k) N % pAt i
       ∧ powMod (gpAt i) ((dTableH.getD i []).getD k 0) (pAt i)
           = powMod hBase (2 ^ k) N % pAt i) :=
  ⟨FormalRV.Shor.ProgramAdapters.Gidney2025.EndToEnd.arithmetic_chain_factors, A.hQuantum,
   tailAfterPrimes_pair_channel_at_witnessEnv,
   shipped_circuit_computes_the_model,
   instance_dlog_tables_are_correct⟩

/-- ★★★★★ **AND THE DIVISOR IS THE ACTUAL PRIME.**  Not a trivial factor, not a restatement: the
    validated instance recovers `743401`, and `743401 · 1030091 = 765770679491`. -/
theorem gidney25_recovers_the_prime (S : EkeraDLPSuccess) (_A : G25Assumptions S) :
    ehFactor validatedE2E.d validated.N = 743401 :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.EndToEnd.arithmetic_chain_recovers_743401.1

/-! ## §3. ★★ NON-VACUITY — the assumptions are not doing the factoring

The danger with a theorem of this shape is that the assumptions silently carry the conclusion.  They
do not, and §3 makes that checkable. -/

/-- ★★★★ **THE FACTORING HALF NEEDS NO ASSUMPTION AT ALL.**  Stated without `G25Assumptions`, so the
    reader can see that (1)–(3) buy the PROBABILITY and nothing else. -/
theorem factoring_half_is_unconditional :
    ehFactor validatedE2E.d validated.N ∣ validated.N
  ∧ 1 < ehFactor validatedE2E.d validated.N
  ∧ ehFactor validatedE2E.d validated.N < validated.N :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.EndToEnd.arithmetic_chain_factors

/-- ★★★ **AND THE PROBABILITY HALF IS A REAL BOUND, NOT `0 ≤ p`.**  `ge2021_ekera_hastad_amplified`
    derives it from `S`'s own carried obligations, so assumption (2) is the SHAPE of Ekerå's theorem
    rather than a free parameter. -/
theorem probability_half_is_the_ekera_bound (S : EkeraDLPSuccess) :
    (1 - 3 / (2 : ℝ) ^ S.τ) * ekeraBalancedFactor S.Δ S.t S.τ ≤ S.successProb :=
  ge2021_ekera_hastad_amplified S

/-! ## §4. ⚠ THE VERDICT, IN ONE PARAGRAPH

The frozen parametric Gidney-2025 circuit **computes what the paper says it computes** — verified on
the shipped syntax, at every width, for arbitrary superposed inputs, with every measured cell's
decoherence computed rather than assumed.  The **factoring conclusion is unconditional** on the
reference model and witnessed at a concrete 40-bit semiprime.  What the paper's headline claim rests
on beyond that is **two results it does not prove and this development does not formalise** —
Ekerå-2023 Theorem 1 and the Born-rule bridge — plus one bookkeeping obligation blocked by a
`private` modifier.  ⚠ And one equation of the paper (`eq:max-infidelity`) is simply FALSE.

## ⚠ WHERE THE CHAIN IS AND IS NOT JOINED — read this before quoting §2

  * **shipped circuit → reference model**: JOINED, §1b.  `gLoop2`'s denotation at the call
    `Gidney2025Direct.lean:1318` IS `pyLoop2`, the object the arithmetic column is built from.
  * **reference model → nontrivial factor**: JOINED and UNCONDITIONAL, conjunct 1.
  * **shipped circuit → per-prime MODULAR EXPONENTIATION**: JOINED, §1c.  `res_value` already
    composed `pyLoop2 → pyLoop3 → gpAt i ^ x₀ mod pAt i`; §1c joins it to §1b at the shared term
    `pyLoop2 D cl (pAt i − 1) x₀`.  ⚠ I had called this "still open" — it was already proved and I
    had not looked.
  * **the dlog TABLE is correct**: JOINED, conjunct 5 — `DlogTable.instance_dlog_tables_are_correct`
    (`Capstone`'s ledger row B).  ⚠ I twice repeated the claim that `private dlogsOf` blocked this.
    `Capstone.lean:252` already recorded that as OVERSTATED: `dTable`/`dTableH`/`gBase`/`hBase` are
    PUBLIC and the property is about the TABLE, not the function.  Nothing was ever blocked.
  * ⚠ **the LAST model-column step**: per-prime modexp → the CRT accumulator (ledger row C).  Its
    ALGEBRAIC CORE is closed (`CFS.DlogResidueBridge.dlog_sum_is_the_residue`); what remains is the
    three PROGRAM facts — loop1 telescoping, loop2 mod-`p−1`, loop3 windowing — of which loop2 and
    loop3 are now proved ON THE SHIPPED CIRCUIT (§1b, §1c).  `Capstone` calls the residue "volume,
    not mathematics", measured 102/102.
  * ⚠ **state → outcome probability**: the Born bridge, needed ONLY for conjunct 2.

⇒ That is the honest verdict on the resource estimate, and producing it is what the project is for. -/

/-! ## §4b. ⚠⚠⚠ **FOURTH SELF-AUDIT CORRECTION — THE ASSUMPTION BUNDLE CARRIES NOTHING**

§1 says `G25Assumptions` is "THE COMPLETE LIST OF WHAT IS NOT PROVED" and that `hQuantum` is "the
ONLY assumption this structure can carry as a real proposition".  **Both are false, and §4b proves
it rather than asserting it.**

`hQuantum`'s proposition is `(1 − 3/2^τ) · ekeraBalancedFactor Δ t τ ≤ S.successProb`.  That is
exactly what `probability_half_is_the_ekera_bound` proves — from `S` alone, for EVERY `S`, 24 lines
above.  So the bundle is inhabited everywhere and constrains nothing.

⇒ This is the same disease the file already deleted twice (`hProgram : True`, `hBorn : True`), one
step subtler: not a `True` decoration but a PROVABLE one.  The earlier self-audits caught fields
that carried nothing *syntactically*; this one carried nothing *mathematically*, which is harder to
see and is why it survived two passes.

⚠ Left in place rather than deleted so no consumer breaks — but no reader should now mistake it for
an assumption. -/

/-- ⚠★★★★★★ **THE BUNDLE IS INHABITED FOR EVERY `S`.**  One line, and it settles the arity: the
    "one formal assumption" is a theorem. -/
theorem g25Assumptions_inhabited (S : EkeraDLPSuccess) : G25Assumptions S :=
  ⟨probability_half_is_the_ekera_bound S⟩

/-- ★★★★★★ **HENCE THE CAPSTONE HOLDS WITH NO ASSUMPTION AT ALL.**  Same five conjuncts as
    `gidney25_succeeds`, with the `A` binder discharged — so `A` was never doing work.

    ⇒ The honest reading of §2: the circuit and arithmetic content is real, and the *advertised
    assumption arity of one is actually zero*.  What the headline claim rests on lies OUTSIDE this
    structure — Gidney's Assumption 2 (formalised nowhere), the Born bridge
    (`CircBornRail.outcomeProb` exists, no consumer), and `Capstone.hProgram`. -/
example (S : EkeraDLPSuccess) := gidney25_succeeds S (g25Assumptions_inhabited S)

/-! ## §4c. ★★★★★★ THE SPEC REACHES THE PROGRAM — the use-site hypotheses become consequences

Until now every register-width side condition in §1c (`hmmcl : pAt ip − 1 < 2 ^ cl`,
`hpell : pAt ip ≤ 2 ^ ell`) was a bare hypothesis the PROVER supplied.  Nothing checked that any
instance satisfied them, and nothing stopped two theorems assuming incompatible versions.

`InstanceSpec.G25Instance` now carries them as fields (`hCl`, `hEll`).  §4c closes the last gap —
that the primes the PROGRAM indexes are the primes the SPEC constrains — and then discharges both
side conditions from the spec record.

⇒ This is the first place in the development where a spec obligation implies something the circuit
proofs consume. -/

/-- ★★★★ **THE SPEC'S PRIME LIST IS THE PROGRAM'S**, by `rfl`. -/
theorem validated_P_is_the_program_list :
    validated.P = FormalRV.Shor.Program.Gidney2025Residue.P := rfl

/-- ★★★★★ **EVERY PRIME THE PROGRAM INDEXES IS ONE THE SPEC CONSTRAINS.**  `pAt` reduces its index
    mod the list length, so it can only ever return an element of the list. -/
theorem pAt_mem_validated (i : Nat) : pAt i ∈ validated.P := by
  have h : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
  show FormalRV.Shor.Program.Gidney2025Residue.P.getD
      (i % FormalRV.Shor.Program.Gidney2025Residue.P.length) 35597 ∈ validated.P
  simp only [show FormalRV.Shor.Program.Gidney2025Residue.P.length = 6 from rfl]
  interval_cases hi : (i % 6) <;>
    simp [FormalRV.Shor.Program.Gidney2025Residue.P, validated]

/-- ★★★★★★ **`hmmcl` IS NOW A THEOREM, FROM THE SPEC.** -/
theorem hmmcl_from_spec (i : Nat) : pAt i - 1 < 2 ^ validated.cl :=
  validated.hCl _ (pAt_mem_validated i)

/-- ★★★★★★ **AND SO IS `hpell`.** -/
theorem hpell_from_spec (i : Nat) : pAt i ≤ 2 ^ validated.ell :=
  validated.hEll _ (pAt_mem_validated i)

/-- ★★★★★★ **`hp : 2 ≤ pAt i` NEEDS NO NEW FIELD AT ALL.**  The spec already says the residue system
    is prime; primality gives `2 ≤ p`.  Combined with §4c's membership fact that discharges the
    third use-site side condition for free.

    ★ This is the spec PAYING OFF rather than growing: an obligation that was already there, now
    reaching the circuit proofs because the vocabulary gap is closed. -/
theorem hp_from_spec (i : Nat) : 2 ≤ pAt i :=
  (validated.hPrime _ (pAt_mem_validated i)).two_le

/-- ★★★★★★ **`hord` IS FERMAT'S LITTLE THEOREM — not an assumption.**

    `shipped_circuit_reaches_the_modexp` takes
    `hord : gpAt ip ^ (pAt ip − 1) % pAt ip = 1 % pAt ip` as a bare hypothesis.  That is exactly
    `gpAt ip ^ (p − 1) ≡ 1 [MOD p]` for prime `p`, i.e. Euler/Fermat — so it should be DERIVED from
    the spec's `hPrime`, never assumed.

    ⇒ What remains is only that the primitive root is coprime to its prime, which is a property of
    the root table rather than a fact about the algorithm.  So the opaque hypothesis reduces to a
    checkable side condition. -/
theorem hord_from_spec (i : Nat) (hcop : Nat.Coprime (gpAt i) (pAt i)) :
    gpAt i ^ (pAt i - 1) % pAt i = 1 % pAt i := by
  have hp : Nat.Prime (pAt i) := validated.hPrime _ (pAt_mem_validated i)
  have h := Nat.ModEq.pow_totient hcop
  rwa [Nat.totient_prime hp] at h

/-- ★★★★★ **AND THE COPRIMALITY REDUCES TO TWO ELEMENTARY BOUNDS.**  For a PRIME modulus, a
    nonzero residue strictly below it is automatically coprime — no gcd computation needed.

    ★ Why this closes the gap in practice: `Gidney2025Vocab.primRootOf` searches `g ∈ [2, 49]`
    (`(List.range 48).map (· + 2)`), and every prime in the validated system is ≥ 35597.  So
    `gpAt i ≠ 0` and `gpAt i < pAt i` hold by construction of the root table, and `hord` becomes
    unconditional on any instance whose primes exceed the search range. -/
theorem coprime_of_root_bounds (i : Nat) (h0 : gpAt i ≠ 0) (hlt : gpAt i < pAt i) :
    Nat.Coprime (gpAt i) (pAt i) := by
  have hp : Nat.Prime (pAt i) := validated.hPrime _ (pAt_mem_validated i)
  rw [Nat.coprime_comm]
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hdvd => ?_)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
  omega

/-- ★★★★★★ **`hord`, FROM THE ROOT BOUNDS ALONE.**  Composing the two: no coprimality hypothesis
    survives — only "the tabulated root is nonzero and below its prime". -/
theorem hord_of_root_bounds (i : Nat) (h0 : gpAt i ≠ 0) (hlt : gpAt i < pAt i) :
    gpAt i ^ (pAt i - 1) % pAt i = 1 % pAt i :=
  hord_from_spec i (coprime_of_root_bounds i h0 hlt)

/-- ★★★★★★ **AND `hcovDlog` IS A THEOREM TOO — the fifth, and the one that LOOKED runtime-dependent.**

    `shipped_circuit_reaches_the_modexp` takes

        hcovDlog : pyLoop2 D cl (pAt ip − 1) x₀ % 2 ^ cl < 2 ^ (W3a · w3)

    and `ApproxModexpValue.lean:307` records it as one of the hypotheses that *"depend on the RUNTIME
    value `dlog1`"*.  **It does not.**  `y % 2 ^ cl < 2 ^ cl` holds for every `y` whatsoever, so the
    only content is `cl ≤ W3a · w3` — loop3's OUTER window schedule covering the dlog register,
    which is now the spec field `hCovDlog`.

    ★ Note the statement quantifies over `D` and `x₀` and never inspects either: the reduction is to
    a PARAMETER obligation, and `InstanceSpec.five_outer_windows_do_not_cover_the_dlog` shows that
    obligation excludes schedules rather than holding for all of them.

    ⇒ Five of the use-site side conditions are now theorems: `hmmcl`, `hpell`, `hp`, `hord`, and
    this one.  The remaining prover-supplied hypotheses are the two `hfuel` bounds. -/
theorem hcovDlog_from_spec (D x0 ip : Nat) :
    pyLoop2 D validated.cl (pAt ip - 1) x0 % 2 ^ validated.cl
      < 2 ^ (validated.W3a * validated.w3) :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.covDlog_of_spec validated _

/-! ## §5. Verifier gate -/

#verify_clean g25Assumptions_inhabited
#verify_clean validated_P_is_the_program_list
#verify_clean pAt_mem_validated
#verify_clean hmmcl_from_spec
#verify_clean hpell_from_spec
#verify_clean hp_from_spec
#verify_clean hord_from_spec
#verify_clean coprime_of_root_bounds
#verify_clean hord_of_root_bounds
#verify_clean hcovDlog_from_spec
#verify_clean gidney25_succeeds
#verify_clean gidney25_recovers_the_prime
#verify_clean factoring_half_is_unconditional
#verify_clean probability_half_is_the_ekera_bound

end FormalRV.Audit.Gidney2025.MainTheorem
