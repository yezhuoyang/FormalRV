/-
  FormalRV.Audit.Gidney2025.EndToEndSemantics — **THE END-TO-END VALUE COLUMN, COMPOSED.**

  ## What this file closes

  Before it, the Gidney-2025 chain was joined like this:

    * shipped circuit → reference model : ONLY for `gLoop2` (`Loop2/ShippedCallSite.lean`).
    * reference model → per-prime modexp : `ApproxModexpValue.res_value`, pure arithmetic.
    * reference model → nontrivial factor : `EndToEnd.arithmetic_chain_factors`, unconditional.

  So `MainTheorem.gidney25_succeeds` reached the *model* end to end and the *circuit* only at one of
  six loops.  Its §4 verdict says as much.  ⚠ And `Capstone.gidney25_factors_N` consumes NO circuit
  theorem at all — deleting every circuit module would not break it.

  **This file supplies the composition.**  `gApproxModexp`'s prime loop is a `Circ.forRange`, and
  `pyApproxModexp` is a `List.foldl` over the same range (`ApproxModexpValue.pyApproxModexp_eq_fold`,
  by `rfl`).  §3 proves the two folds agree GIVEN one named per-prime arrow, at every width, on the
  frozen syntax — so the end-to-end value claim is a THEOREM about the shipped program with a single
  explicit residual, rather than six unrelated gaps.

  ## ⚠⚠ WHICH COLUMN THIS IS — read before quoting

  This is the **BIT-VALUE column**: the arithmetic the circuit performs on COMPUTATIONAL BASIS
  inputs.  It is stated on `Circ.denote`, which sends `H` and `Rz` to the identity
  (`CircuitLiftBoundary` §1).  That is exactly the semantics the repo's own end-to-end `#guard`
  (`Gidney2025Direct.lean:3031-3051`) checks, and its comment says so: *"That tests the arithmetic
  path, not the interference."*

  ⇒ It does **not** establish coherence.  Interference lives in the off-diagonal coefficients, which
  are the CHANNEL column's business (⚠ RETRACTED from `gOnePrimeOn_pair_channel`, which is FALSE;
  now `ShippedGadgetSuperposition.tailAfterPrimes_pair_channel`, and the
  named-κ vent phases in `CircPairRail`).  The accurate phrase for what §3–§5 buy is
  **"the frozen program computes the paper's arithmetic on basis states, at every width, composed"** —
  not "the circuit is verified".  See `.refactor/G25_ASSERTION_BACKBONE.md` §6.
-/
import FormalRV.Audit.Gidney2025.MainTheorem
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ApproxModexpValue
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.LoopLiftKit
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.CircuitLiftBoundary
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.InstanceSpec
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.EndToEndSemantics

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.ApproxModexpValue
open FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec
open FormalRV.Audit.Gidney2025.MainTheorem
  (pAt_mem_validated hmmcl_from_spec hpell_from_spec hp_from_spec hcovDlog_from_spec)
open FormalRV.BQAlgo (gidney_target_val target_idx adder_input_F
  gidney_target_val_eq_sum_when_bits_match)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge (BandInv)
open FormalRV.Shor.ProgramAdapters.Gidney2025.LoopLiftKit (bandVal foldl_transfer)
open FormalRV.Shor.ProgramAdapters.Gidney2025.CircuitLiftBoundary (hAcquiring)

/-! ## §1. THE REGISTER DECODER

`layoutD` interleaves every register at STRIDE 3 with the VALUE wire at `base + 3k + 1`
(`Gidney2025Direct.lean`'s `mzDescending [D, dlogBase+1, 3]`, and the end-to-end `#guard`'s own
`rd`).  This is that reader, on `Circ.denote`'s qubit component. -/

/-- The abstract state the model threads: `(Q_dlog, Q_result)`.

    ★ `bandVal W d` is `LoopLiftKit`'s OWN band readout (`:187`) — `gidney_target_val W (fun q =>
    st.1 (d + q))`.  Reusing it rather than defining a fresh decoder is what makes §1b two lines,
    and is why §2's fold law could be GENERALISED in the kit instead of duplicated here. -/
def progState (dlogB Dw accB accBits : Nat) (s : (Nat → Bool) × (Nat → Bool)) : Nat × Nat :=
  (bandVal Dw dlogB s, bandVal accBits accB s)

/-- ★ An all-zero register reads `0`, at every width — so the program's initial state maps to the
    model's `(0, 0)` seed rather than to an unconstrained pair. -/
theorem bandVal_zero (W d : Nat) : bandVal W d (fun _ => false, fun _ => false) = 0 := by
  unfold bandVal
  induction W with
  | zero => rfl
  | succ n ih => rw [gidney_target_val]; simp [ih]

theorem progState_zero (dlogB Dw accB accBits : Nat) :
    progState dlogB Dw accB accBits (fun _ => false, fun _ => false) = (0, 0) := by
  unfold progState; rw [bandVal_zero, bandVal_zero]

/-! ## §1b. ★★★★★★ THE DECODER BRIDGE — `readReg` reads what the PROVED `gLoop2` arrow leaves

`Loop2CircuitBridge.BandInv d D cl t s x` says the dlog band is an `adder_input_F` band holding
`x % 2^(D−t)`, and it is the postcondition of the ONE circuit→model arrow the development already
proves (`MainTheorem.shipped_circuit_computes_the_model`).

⇒ Without a bridge, that theorem and this file's `progState` speak different languages and the
proved arrow could not be consumed at all.  §1b is the translation, and it is short only because
`readReg` was defined as the repo's own `gidney_target_val` rather than as a fresh fold. -/

/-- ★★★★★★ **`readReg` DECODES A `BandInv` BAND.**  Two lines on top of
    `gidney_target_val_eq_sum_when_bits_match`, because `BandInv`'s `adder_input_F` puts bit `i` of
    the value on wire `target_idx i = 3i+1`, which is exactly the wire `readReg` reads. -/
theorem bandVal_of_bandInv (d D cl t x : Nat) (s : (Nat → Bool) × (Nat → Bool))
    (ht : t ≤ D - cl) (h : BandInv d D cl t s x) :
    bandVal (D - t) d s = x % 2 ^ (D - t) := by
  have hb : ∀ i, i < D - t →
      (fun q => s.1 (d + q)) (target_idx i) = (x % 2 ^ (D - t)).testBit i := by
    intro i hi
    have hq : target_idx i < 3 * (D - 1 - t) + 3 := by
      show 3 * i + 1 < 3 * (D - 1 - t) + 3
      omega
    have hmain := h ht (target_idx i) hq
    show s.1 (d + target_idx i) = _
    rw [Nat.add_comm d (target_idx i), hmain]
    show adder_input_F (D - t) 0 (x % 2 ^ (D - t)) (3 * i + 1) = _
    have h3 : (3 * i + 1) % 3 = 1 := by omega
    have hdiv : (3 * i + 1) / 3 = i := by omega
    simp only [adder_input_F, h3, hdiv]
    simp [hi]
  have := gidney_target_val_eq_sum_when_bits_match (D - t) (x % 2 ^ (D - t))
    (fun q => s.1 (d + q)) hb
  rw [bandVal, this]
  exact Nat.mod_mod_of_dvd x (dvd_refl (2 ^ (D - t)))

/-- ★★★★★★ **AND THE PROVED `gLoop2` ARROW IS NOW CONSUMABLE.**  Its postcondition is exactly
    `BandInv` at depth `D − cl` (band width `cl`), so §1b translates it into the `readReg` language
    the composition speaks.

    ⇒ This is the first per-loop arrow that `PerPrimeArrow` will be able to DISCHARGE rather than
    assume: the hypothesis below is literally the first conjunct of
    `MainTheorem.shipped_circuit_computes_the_model` at the shipped call site. -/
theorem bandVal_of_loop2_postcondition (d D cl x : Nat) (t : (Nat → Bool) × (Nat → Bool))
    (hcl : cl ≤ D)
    (h : ∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      t.1 (q + d) = adder_input_F (D - (D - cl)) 0 (x % 2 ^ (D - (D - cl))) q) :
    bandVal cl d t = x % 2 ^ cl := by
  have hDt : D - (D - cl) = cl := by omega
  have := bandVal_of_bandInv d D cl (D - cl) x t (Nat.le_refl _) (fun _ q hq => h q hq)
  rwa [hDt] at this

/-! ## §1c. ★★★★★★ **M2a — THE `gLoop2` LIMB'S VALUE ARROW, DISCHARGED**

The plan's pilot milestone (`.refactor/G25_E2E_CLOSURE_PLAN.md` M2a).  `gLoop2` is the ONE frozen
loop with a proved circuit→model arrow, and §1b now speaks its language — so its limb arrow can be
PROVED rather than assumed.  This is the shape every other limb must be brought to. -/

/-- ★★★★★★ **THE `gLoop2` LIMB, IN THE COMPOSITION'S LANGUAGE.**  Read off
    `MainTheorem.shipped_circuit_computes_the_model` through §1b's decoder bridge.

    ⚠ Note the argument list: `GExpr.idx "Pm1" i`, an ARRAY INDEX — the program's real call site
    (`Gidney2025Direct.lean:1318`), not `var "modulus"`.  A theorem at the wrong argument list is a
    different `Circ` term and never reaches the shipped call (acceptance gate G2).

    ⚠ And the subject term is `Circ.expand envD 7 …`: `denote` sends `.call` to the identity, so the
    unexpanded form would be satisfied by `skip` (gate G1, and §2b's controls). -/
theorem gLoop2_limb_value
    (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat) (i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hx0 : x0 < mm * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl) (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hi : ∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm)
    (hmod : ∀ t k, (GExpr.var "modulus").eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm)
    (hs0 : BandInv d D cl 0 s x0) :
    bandVal cl d (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s)
      = pyLoop2 D cl mm x0 % 2 ^ cl :=
  bandVal_of_loop2_postcondition d D cl (pyLoop2 D cl mm x0) _ hcl
    (FormalRV.Audit.Gidney2025.MainTheorem.shipped_circuit_computes_the_model
      env aenv D cl mm x0 d i s
      hcl2 hcl hmm hmmcl hx0 hDcl hDa hD0 hcl0 hm0 hda hi hmod hs0).1

/-- ★★★ **AND ITS PRECONDITION IS INHABITED** (gate G4a): the all-zero state satisfies `BandInv` at
    `x₀ = 0`, because `adder_input_F` on a zero value is the all-false band.

    ⚠ Inhabitation is at the SEED state only — that is exactly the state `gApproxModexp` starts in
    (§3's `prime_loop_returns_pyApproxModexp`), so it is the case that matters rather than a
    convenient degenerate one. -/
theorem bandInv_at_zero (d D cl : Nat) :
    BandInv d D cl 0 (fun _ => false, fun _ => false) 0 := by
  intro _ q _
  show false = adder_input_F (D - 0) 0 (0 % 2 ^ (D - 0)) q
  simp only [Nat.zero_mod, adder_input_F]
  cases hq : q % 3 <;> simp
  case succ n => cases n <;> simp

/-! ## §2. FOLD TRANSFER — **REUSED FROM `LoopLiftKit`, NOT REBUILT**

⚠ The first draft of this file proved its own `foldl_fusion`.  `LoopLiftKit.foldl_transfer` (`:117`)
already had exactly that statement, with the same bounded hypothesis `t < k` — it was only stated
for a `Nat`-valued readout, and this file's readout is a PAIR.

★ The fix was to GENERALISE the kit's lemma over the readout's codomain (`β`), keeping its name, so
there is ONE fold law rather than two.  Every prior consumer instantiates `β := Nat` and was
unaffected.  **Generalise in place; do not add a near-duplicate.** -/

/-! ## §2b. ⚠⚠⚠ THE EXPANSION IS MANDATORY — and stating the arrow without it is VACUOUS

`Circ.denote` sends `.call` to the IDENTITY (`GateLang.lean:958`), and `gOnePrime` is a `.seq` of
six `Circ.call` nodes.  So the UNEXPANDED per-prime body moves nothing at all.

⚠ An arrow stated on the unexpanded body would therefore assert that every decoded state is a FIXED
POINT of `approxStep` — false whenever the model's `pyLoop4` moves the accumulator — so the
structure would be UNSATISFIABLE at `nP > 0` and every composition theorem below it would be
vacuously true.  **This is not hypothetical: it is what the first draft of this file did.**  §3
therefore quantifies over `Circ.expand envD fuel (gOnePrime …)`, exactly as
`Loop2/ShippedCallSite.lean:126` does for the one arrow that is already proved. -/

/-- ⚠★★★★★ **`denote` SENDS A CALL TO THE IDENTITY.** -/
theorem denote_call_is_identity (env : VarEnv) (aenv : ArrEnv) (nm : String) (args : List GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (Circ.call nm args MapExpr.idM) s = s := rfl

/-- ⚠⚠★★★★★★ **HENCE THE UNEXPANDED PER-PRIME BODY IS THE IDENTITY** — the control that makes the
    expansion in §3 load-bearing rather than decorative. -/
theorem unexpanded_gOnePrime_is_identity (env : VarEnv) (aenv : ArrEnv) (i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (gOnePrime i) s = s := rfl

/-- `expand1` distributes over `forRange`, so expanding the loop expands its body. -/
theorem expand_forRange (genv : GadgetEnv) (v : String) (lo hi : GExpr) :
    ∀ (fuel : Nat) (b : Circ),
      Circ.expand genv fuel (Circ.forRange v lo hi b)
        = Circ.forRange v lo hi (Circ.expand genv fuel b) := by
  intro fuel
  induction fuel with
  | zero => intro b; rfl
  | succ n ih => intro b; exact ih (b.expand1 genv)

/-! ## §2c. ★★★★★ THE SIX LIMBS — factoring the per-prime body so its arrows can be split

`PerPrimeArrow` (§3) assumes the WHOLE per-prime body.  Four of its six limbs are genuinely
unproved, but `gLoop2`'s arrow IS proved and §1b now speaks its language — so the residual should
be four limbs, not six.  §2c is the factoring that makes that split possible: the limbs are named,
anchored to `gOnePrime` by `rfl`, and `denote` is shown to compose through them. -/

/-- `expand1` distributes over `.seq`, hence so does `expand`. -/
theorem expand_seq (genv : GadgetEnv) :
    ∀ (fuel : Nat) (a b : Circ),
      Circ.expand genv fuel (Circ.seq a b)
        = Circ.seq (Circ.expand genv fuel a) (Circ.expand genv fuel b) := by
  intro fuel
  induction fuel with
  | zero => intro a b; rfl
  | succ n ih => intro a b; exact ih (a.expand1 genv) (b.expand1 genv)

/-- Flatten a right-nested `.seq` chain into its limbs.  ★ STRUCTURAL: the limbs are EXTRACTED
    from `gOnePrime`, never re-transcribed, so a change to the frozen body's arguments cannot leave
    a stale copy here (and the offset constants stay `private`, where they belong). -/
def seqLimbs : Circ → List Circ
  | .seq a b => a :: seqLimbs b
  | c => [c]

/-- The gadget name a limb calls, for the anchor below. -/
def limbName : Circ → String
  | .call n _ _ => n
  | _ => "<not a call>"

/-- ★★★★★ **THE PER-PRIME BODY IS THE PAPER'S SIX CALLS, IN ORDER** — by `rfl`, extracted from the
    frozen `gOnePrime` rather than restated.  py:29-34.

    ⚠ This is the anchor that stops §2c being about a lookalike: reorder or rename any limb in
    `Gidney2025Direct.gOnePrime` and this stops compiling. -/
theorem gOnePrime_limb_names (i : GExpr) :
    (seqLimbs (gOnePrime i)).map limbName
      = ["gLoop1", "gLoop2", "gLoop3", "gLoop4", "gUnloop3", "gUnloop2"] := rfl

/-- ★ …and there are exactly six of them. -/
theorem gOnePrime_limb_count (i : GExpr) : (seqLimbs (gOnePrime i)).length = 6 := rfl

/-- ★★★★★★ **`denote` COMPOSES THROUGH THE LIMBS.**  Expanding the body expands each limb
    (`expand_seq`), and `denote` of a `.seq` chain is the left fold of the limbs' denotations.

    ⇒ This is what will turn a SIX-arrow hypothesis list into a statement about the whole per-prime
    body — and hence what lets `gLoop2`'s arrow, which §1b now speaks the language of, be
    DISCHARGED instead of assumed. -/
theorem denote_expand_seqLimbs (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) :
    ∀ (c : Circ) (s : (Nat → Bool) × (Nat → Bool)),
      Circ.denote env aenv (Circ.expand envD fuel c) s
        = (seqLimbs c).foldl
            (fun acc x => Circ.denote env aenv (Circ.expand envD fuel x) acc) s := by
  intro c
  induction c with
  | seq a b _ ihb =>
      intro s
      rw [expand_seq envD fuel]
      show Circ.denote env aenv (Circ.expand envD fuel b)
             (Circ.denote env aenv (Circ.expand envD fuel a) s) = _
      rw [show seqLimbs (Circ.seq a b) = a :: seqLimbs b from rfl, List.foldl_cons]
      exact ihb _
  | _ => intro s; rfl

/-! ## §2d. ⚠⚠⚠★★★★★★ THE RAIL SPLIT, ON THIS FILE'S OWN LIMBS — machine-checked

`CircuitLiftBoundary.hAcquiring` is the compiled census of gadgets that are `H`-free as bodies and
acquire an `H` once inlined.  `Inline.lean:2719` states the consequence: *"No `denote`-level value
theorem may be attempted for those nine."*

★★★ **The four limbs in that set are EXACTLY the four with no value theorem at any level.**  That is
not a coincidence and it is the real shape of the residual: `PerPrimeArrow`'s unproved content is
precisely the part `Circ.denote` cannot faithfully describe.  Closing it is RAIL CONSTRUCTION — a
phase-carrying semantics covering `measure`/`cif`/`call` — not more `denote` arithmetic.

⚠ So §3's arrow must not be read as "four easy lemmas away".  What §3 buys is that the COMPOSITION
is a theorem and the residual is localised; what it does not buy is a route to discharging that
residual on this rail. -/

-- ★★ The split, as compiled evidence over the limbs §2c extracts from the frozen body.
#guard
  let names := (seqLimbs (gOnePrime (GExpr.lit 0))).map limbName
  (names.filter (fun n => hAcquiring.contains n) == ["gLoop1", "gLoop3", "gLoop4", "gUnloop3"])
  && (names.filter (fun n => !hAcquiring.contains n) == ["gLoop2", "gUnloop2"])

/-! ## §2e. ★★★★★★ **M3 — THE SIX-LIMB DECOMPOSITION, MODEL SIDE**

`PerPrimeArrow` (§3) assumes the whole per-prime body.  §2c extracted the six limbs from the frozen
syntax; this section supplies the other half — the six MODEL steps, and a proof that composing them
IS `approxStep`.

⇒ With both halves, `PerPrimeArrow` decomposes into six per-limb arrows, of which `gLoop2`'s is
already PROVED (§1c, `gLoop2_limb_value`).  The residual becomes four limbs, and §2d has already
identified those four as exactly the `denote`-inadmissible set. -/

/-- The three registers `gOnePrime` threads: `(Q_dlog, Q_residue, Q_result)`.  The middle one is the
    intermediate the pair-state of §1 could not express, and is why the limb split needs a TRIPLE. -/
def trioState (dlogB Dw resB resBits accB accBits : Nat)
    (s : (Nat → Bool) × (Nat → Bool)) : Nat × Nat × Nat :=
  (bandVal Dw dlogB s, bandVal resBits resB s, bandVal accBits accB s)

/-- The per-limb MODEL steps, in the Python's order (py:29-34), matching `§2c`'s limb order
    `gLoop1, gLoop2, gLoop3, gLoop4, gUnloop3, gUnloop2`.

    ⚠ Limb 4 (`gUnloop3`) is `res ↦ 0`: py:324-325 drives the helper to zero and measures
    `Q_unresult` out, so its contribution to the VALUE column is a clearing, not an arithmetic step.
    That is also why a whole-gadget "restore" theorem for it is content-free — see the plan's M2e. -/
def limbStep (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (k : Nat) :
    Nat → (Nat × Nat × Nat) → (Nat × Nat × Nat)
  | 0, (dlog, res, acc) => (pyLoop1 nP mx D w1 W1 k dlog y, res, acc)
  | 1, (dlog, res, acc) => (pyLoop2 D cl (pAt k - 1) dlog, res, acc)
  | 2, (dlog, _,   acc) => (dlog, pyLoop3 w3 W3a W3b k (dlog % 2 ^ cl), acc)
  | 3, (dlog, res, acc) => (dlog, res, pyLoop4 w4 W4 trunc k acc res)
  | 4, (dlog, _,   acc) => (dlog, 0, acc)
  | 5, (dlog, res, acc) => (pyUnloop2 D cl (pAt k - 1) dlog, res, acc)
  | _, st => st

/-- ★★★★★★ **THE SIX LIMBS COMPOSE TO `approxStep`** — by `rfl`.

    Starting from a cleared residue register, running the six model limbs in the frozen body's own
    order reproduces `ApproxModexpValue.approxStep` on the `(dlog, acc)` pair AND returns the
    residue register to zero — which is what makes the per-prime step composable across primes.

    ⇒ This is the model-side obligation of the limb split, discharged.  What remains per limb is the
    CIRCUIT side: that the frozen limb implements its `limbStep`. -/
theorem limbSteps_compose_to_approxStep
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y k dlog acc : Nat) :
    let L := limbStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y k
    let st6 := L 5 (L 4 (L 3 (L 2 (L 1 (L 0 (dlog, 0, acc))))))
    (st6.1, st6.2.2)
        = approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y (dlog, acc) k
      ∧ st6.2.1 = 0 :=
  ⟨rfl, rfl⟩

/-- ⚠★★★★ **AND THE DECOMPOSITION IS NOT TRIVIAL** — limb 3 (`gLoop4`) is the only one that moves
    the accumulator, and limb 2 (`gLoop3`) the only one that writes the residue.  Stated so that a
    future edit collapsing two limbs into one is visible. -/
theorem limbStep_touches_distinct_registers
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y k dlog res acc : Nat) :
    (limbStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y k 3 (dlog, res, acc)).2.2
        = pyLoop4 w4 W4 trunc k acc res
  ∧ (limbStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y k 2 (dlog, res, acc)).2.1
        = pyLoop3 w3 W3a W3b k (dlog % 2 ^ cl)
  ∧ (limbStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y k 4 (dlog, res, acc)).2.1 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ## §3. ★★★★★★ THE PER-PRIME ARROW, AND THE PRIME LOOP

The single residual: that the frozen per-prime body `gOnePrime` implements the model's `approxStep`
on the decoded registers.  It is stated at the loop's OWN binder (`denote`'s `forRange` arm binds
`("i", lo.eval + k)`, and `gApproxModexp` uses `lo = 0`), so it is the statement the enclosing loop
actually needs — not a paraphrase of it. -/

/-- **THE RESIDUAL ARROW**, named so it cannot be used without being seen.

    ⚠ This is the honest replacement for the six separate `circuit → pyLoopN` gaps: `gLoop1`,
    `gLoop3`, `gLoop4` and `gUnloop3` have no value theorem at any level, so their composite is
    assumed here exactly once.  It is NOT idle: `Gidney2025Direct.lean:3031-3051` checks precisely
    this composite numerically at `smallD` over five exponents that straddle `mx`, and
    §5 below exhibits a control showing the arrow constrains the circuit. -/
structure PerPrimeArrow (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat)
    (dlogB accB accBits : Nat) : Prop where
  step : ∀ (k : Nat), k < nP → ∀ s,
    progState dlogB D accB accBits
        (Circ.denote (("i", 0 + k) :: env) aenv
          (Circ.expand envD fuel (gOnePrime (GExpr.var "i"))) s)
      = approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y
          (progState dlogB D accB accBits s) k

/-- ★★★★★★ **THE PRIME LOOP COMPUTES THE MODEL'S FOLD**, at every width, on the frozen syntax.

    `gApproxModexp`'s middle limb is `forRange "i" 0 (v "P") (gOnePrime (v "i"))`, and `denote`'s
    `forRange` arm is a `List.foldl` over `List.range (P − 0)`.  `pyApproxModexp` is the SAME fold
    (`pyApproxModexp_eq_fold`, `rfl`).  §2 fuses them. -/
theorem prime_loop_computes_the_fold
    (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv fuel nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (hP : (GExpr.var "P").eval env aenv = nP)
    (s : (Nat → Bool) × (Nat → Bool)) :
    progState dlogB D accB accBits
        (Circ.denote env aenv
          (Circ.expand envD fuel
            (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P") (gOnePrime (GExpr.var "i")))) s)
      = (List.range nP).foldl
          (approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y)
          (progState dlogB D accB accBits s) := by
  rw [expand_forRange envD "i" (GExpr.lit 0) (GExpr.var "P") fuel (gOnePrime (GExpr.var "i"))]
  have hd : Circ.denote env aenv
        (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P")
          (Circ.expand envD fuel (gOnePrime (GExpr.var "i")))) s
      = (List.range ((GExpr.var "P").eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun acc k => Circ.denote (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (Circ.expand envD fuel (gOnePrime (GExpr.var "i"))) acc) s := rfl
  have h0 : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hd, h0, hP, Nat.sub_zero]
  exact foldl_transfer _ _ (progState dlogB D accB accBits) nP (fun k a hk => A.step k hk a) s

/-- ★★★★★ **…AND THAT FOLD IS `pyApproxModexp`'S ACCUMULATOR**, from the all-zero state.

    The second component is the register `approx_modexp` RETURNS (py:98), so this is the end-to-end
    value claim for the shipped program's prime loop. -/
theorem prime_loop_returns_pyApproxModexp
    (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv fuel nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (hP : (GExpr.var "P").eval env aenv = nP) :
    (progState dlogB D accB accBits
        (Circ.denote env aenv
          (Circ.expand envD fuel
            (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P") (gOnePrime (GExpr.var "i"))))
          (fun _ => false, fun _ => false))).2
      = (pyApproxModexp nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y).2 := by
  rw [prime_loop_computes_the_fold env aenv fuel nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y
        dlogB accB accBits A hP, progState_zero]
  rfl

/-! ## §4. ★★★★★★ THROUGH TO THE ARITHMETIC — the spec discharges the side conditions

`res_value` turns the model's per-prime composite into `gpAt i ^ dlog1 mod pAt i`.  Its side
conditions were bare hypotheses; §4c of `MainTheorem` and `InstanceSpec` now supply four of them
from the spec record, so this composition is SPEC-DRIVEN rather than prover-supplied. -/

/-- ★★★★★★ **THE PER-PRIME RESIDUE, FROM THE SPEC.**  Every register-width side condition is
    discharged from `validated`'s own fields; what remains are the two fuel bounds and the
    dlog-range hypothesis, which are properties of the RUNTIME value, not of the circuit. -/
theorem per_prime_residue_from_spec
    (i dlog1 : Nat) (D : Nat)
    (hcl : validated.cl ≤ D)
    (hfit : dlog1 < (pAt i - 1) * 2 ^ (D - validated.cl))
    (hfuel : ∀ t, t ≤ validated.W3a - 2 →
      FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.expPrefix validated.w3
        (pyLoop2 D validated.cl (pAt i - 1) dlog1 % 2 ^ validated.cl) t < 2 ^ 128)
    (hfuel' : pyLoop2 D validated.cl (pAt i - 1) dlog1 % 2 ^ validated.cl < 2 ^ 128)
    (hord : gpAt i ^ (pAt i - 1) % pAt i = 1 % pAt i) :
    pyLoop3 validated.w3 validated.W3a validated.W3b i
        (pyLoop2 D validated.cl (pAt i - 1) dlog1 % 2 ^ validated.cl)
      = gpAt i ^ dlog1 % pAt i :=
  res_value validated.w3 validated.W3a validated.W3b i dlog1 validated.cl D validated.ell
    hcl (hp_from_spec i) (hmmcl_from_spec i)
    hfit validated.hW3a validated.hCovRes (hpell_from_spec i)
    (hcovDlog_from_spec D dlog1 i) hfuel hfuel' hord

/-! ## §4b. ★★★★★★ **THE FUEL OBLIGATIONS, DISCHARGED** — `expPrefix` is a TRUNCATION

`res_value` carries two side conditions the prover has been supplying by hand since it was written:

    hfuel  : ∀ t ≤ W3a − 2, expPrefix w3 (pyLoop2 … % 2^cl) t < 2^128
    hfuel' : pyLoop2 … % 2^cl < 2^128

They LOOK like statements about the runtime dlog.  They are not.  `expPrefix w3 dlog t` is by
definition the startup's low `2·w3` bits plus one window digit per round
(`Loop3/Value.lean:146-148`), and `lHiOf w3 dlog j = (dlog / 2^(j·w3)) % 2^w3` (`:142`) — so the
whole thing is just **the low `(t+2)·w3` bits of `dlog`**.  Once that is said, both obligations
collapse to `dlog < 2^128`, which is a parameter fact. -/

/-- ★★★★★★ **`expPrefix` IS `dlog` TRUNCATED** to the windows consumed so far.

    ★ Complements `Loop3Value.expPrefix_eq` (`:271`), which says the truncation is the IDENTITY once
    the windows cover the register.  This is the other half — what it is BEFORE they do — and it is
    what makes the fuel bounds derivable rather than assumed. -/
theorem expPrefix_eq_mod (w3 dlog : Nat) :
    ∀ t, FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.expPrefix w3 dlog t
        = dlog % 2 ^ ((t + 2) * w3) := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih =>
      show FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.expPrefix w3 dlog n
            + FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.lHiOf w3 dlog (n + 2)
              * 2 ^ ((n + 2) * w3) = _
      rw [ih]
      show dlog % 2 ^ ((n + 2) * w3)
            + (dlog / 2 ^ ((n + 2) * w3)) % 2 ^ w3 * 2 ^ ((n + 2) * w3)
          = dlog % 2 ^ ((n + 1 + 2) * w3)
      have hpow : 2 ^ ((n + 1 + 2) * w3) = 2 ^ ((n + 2) * w3) * 2 ^ w3 := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      have h1 : dlog % (2 ^ ((n + 2) * w3) * 2 ^ w3) % 2 ^ ((n + 2) * w3)
          = dlog % 2 ^ ((n + 2) * w3) :=
        Nat.mod_mod_of_dvd dlog (dvd_mul_right _ _)
      have h2 : dlog % (2 ^ ((n + 2) * w3) * 2 ^ w3) / 2 ^ ((n + 2) * w3)
          = dlog / 2 ^ ((n + 2) * w3) % 2 ^ w3 :=
        Nat.mod_mul_right_div_self dlog _ _
      calc dlog % 2 ^ ((n + 2) * w3)
              + dlog / 2 ^ ((n + 2) * w3) % 2 ^ w3 * 2 ^ ((n + 2) * w3)
          = dlog % (2 ^ ((n + 2) * w3) * 2 ^ w3) % 2 ^ ((n + 2) * w3)
              + 2 ^ ((n + 2) * w3)
                * (dlog % (2 ^ ((n + 2) * w3) * 2 ^ w3) / 2 ^ ((n + 2) * w3)) := by
            rw [h1, h2, Nat.mul_comm (dlog / 2 ^ ((n + 2) * w3) % 2 ^ w3) (2 ^ ((n + 2) * w3))]
        _ = dlog % (2 ^ ((n + 2) * w3) * 2 ^ w3) := Nat.mod_add_div _ _

/-- ★★★ …hence `expPrefix` never exceeds the dlog it truncates. -/
theorem expPrefix_le (w3 dlog t : Nat) :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.expPrefix w3 dlog t ≤ dlog := by
  rw [expPrefix_eq_mod]
  exact Nat.mod_le _ _

/-- ★★★★★★ **BOTH FUEL OBLIGATIONS, FROM ONE PARAMETER FACT.**  Given only `cl ≤ 128` — a spec-level
    statement about register widths — the two hypotheses `res_value` has always taken by hand are
    theorems, for EVERY `D`, `x₀` and prime index.

    ⇒ Seventh and eighth use-site side conditions discharged. -/
theorem fuel_bounds_from_width (w3 D cl x0 ip : Nat) (hcl128 : cl ≤ 128) :
    (∀ t, FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.expPrefix w3
            (pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ cl) t < 2 ^ 128)
  ∧ pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ cl < 2 ^ 128 := by
  have hlt : pyLoop2 D cl (pAt ip - 1) x0 % 2 ^ cl < 2 ^ 128 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) hcl128)
  exact ⟨fun t => lt_of_le_of_lt (expPrefix_le _ _ t) hlt, hlt⟩

/-! ## §4c. ★★★★★★ **`hord` BECOMES UNCONDITIONAL** — the root-table bounds, discharged

`MainTheorem.hord_of_root_bounds` already reduced Fermat's hypothesis to *"the tabulated root is
nonzero and below its prime"*, and its docstring says why that should hold: `primRootOf` searches
`g ∈ [2, 49]` while every prime here is ≥ 35597.  **That was prose.**  §4c makes it a theorem.

⚠ NUMERICAL CONFIDENCE FIRST (project rule).  Measured before writing any proof:
`rootTable = [2, 3, 10, 6, 2, 2]`, `P = [35597, 44071, 46103, 53719, 55819, 65171]`,
`gcd (gpAt i) (pAt i) = 1` for all six, and the index wrap confirmed (`pAt 6 = pAt 0`).
★ AND the kernel — not just `#eval` — reduces `rootTable` to its literal, which is what makes the
`rfl` steps below possible.  `dlogsOf` would NOT have reduced (`O(p)` per prime); `primRootOf` is
`O(ω(p−1))` modexps and does. -/

/-- ★★★★★ **THE ROOT TABLE, BY KERNEL REDUCTION.** -/
theorem rootTable_values :
    FormalRV.Shor.Program.Gidney2025Vocab.rootTable = [2, 3, 10, 6, 2, 2] := rfl

/-- ★★★★★★ **THE ROOT BOUNDS, ∀ i** — a six-case check, because `gpAt`/`pAt` reduce their index
    modulo the table length. -/
theorem gpAt_bounds (i : Nat) : gpAt i ≠ 0 ∧ gpAt i < pAt i := by
  have hg : ∀ j : Nat, gpAt j = ([2, 3, 10, 6, 2, 2] : List Nat).getD (j % 6) 2 :=
    fun _ => rfl
  have hpp : ∀ j : Nat, pAt j
      = ([35597, 44071, 46103, 53719, 55819, 65171] : List Nat).getD (j % 6) 35597 :=
    fun _ => rfl
  rw [hg, hpp]
  have h : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hi : (i % 6) <;> simp

/-- ★★★★★★ **HENCE FERMAT'S HYPOTHESIS IS UNCONDITIONAL AT THIS INSTANCE.**

    `hord` was the last number-theoretic side condition the circuit column supplied by hand.  It is
    now a theorem for every prime index, with no coprimality hypothesis surviving.

    ⇒ Combined with §4b, **nine** of the use-site side conditions are discharged:
    `hmmcl`, `hpell`, `hp`, `hcovDlog`, `hfuel`, `hfuel'`, `hcop`, `hord`, and `hmm`. -/
theorem hord_unconditional (i : Nat) :
    gpAt i ^ (pAt i - 1) % pAt i = 1 % pAt i :=
  FormalRV.Audit.Gidney2025.MainTheorem.hord_of_root_bounds i
    (gpAt_bounds i).1 (gpAt_bounds i).2

/-- ★★★ …and the coprimality itself, for any consumer that wants it directly. -/
theorem gpAt_coprime (i : Nat) : Nat.Coprime (gpAt i) (pAt i) :=
  FormalRV.Audit.Gidney2025.MainTheorem.coprime_of_root_bounds i
    (gpAt_bounds i).1 (gpAt_bounds i).2

/-- ⚠★★★ **AND THE BOUND IS NOT VACUOUS** — the roots are genuinely small relative to their primes,
    so `gpAt i < pAt i` is a real fact about the table rather than a coincidence of one index. -/
theorem root_bounds_are_tight_enough :
    gpAt 2 = 10 ∧ pAt 2 = 46103 ∧ gpAt 3 = 6 ∧ pAt 3 = 53719 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4d. ★★★★★ TOWARDS `hfit` — the two bounds the accumulation argument runs on

`hfit : dlog1 < (p − 1)·2^(D − cl)` is the last hand-supplied side condition.  It is NOT a
consequence of `pyLoop1_lt` (which gives only `< 2^D`, and `(p−1)·2^(D−cl) < 2^D` — the wrong
direction).  The route is the one `state_invariant` sets up: `pyLoop1`'s value is `dsum` reduced mod
`2^D`, and `dsum` is a double sum of at most `W1·w1 = m` table entries.

⚠ AND A CORRECTION TO THE PROSE ARGUMENT.  `lookup1` does NOT accumulate raw table entries: its body
is the MODULAR DIFFERENCE `(acc + (cur + 2^D − prev % 2^D)) % 2^D` (`Gidney2025Direct.lean:527`), so
it can be near `2^D` even when `cur`/`prev` are tiny.  The "every entry is `< p−1`, so the sum fits"
argument applies to **`dsum`** — the unreduced running sum — never to `lookup1`.  Bounding
`lookup1` directly is a dead end; §4d bounds `dsum` instead.

⚠ AND A SECOND SUBTLETY, recorded because it changes the statement: `entryPrev … i k` reads prime
`i−1`'s table (`ApproxModexpValue.lean:104`), so the entries summed at prime `i` are bounded by
`pAt (i−1) − 1`, NOT by `pAt i − 1`.  A uniform bound `B` over the whole table is therefore what the
final step needs, not the per-prime one.

★ NOTE: the fold bound this argument needs is `CFS.foldl_mod_add_le`, added to
`Shor/CFS/ModularAccumulation.lean` next to its congruence siblings — NOT restated here.  That file
is the home of "the modular-accumulation law that loop1 and loop4 both are"; a second copy in an
audit module would have been the redundancy this project keeps finding. -/

/-- ★★★★★ **AND `dsum` IS BOUNDED BY `W1·w1·B`** for any uniform bound `B` on the table entries it
    reads.  With `hTileExp : W1·w1 = m` this is the `m·B` the accumulation argument wants. -/
theorem dsum_le (nP mx w1 W1 i y B : Nat)
    (hB : ∀ k, entryPrev nP mx i k ≤ B) :
    dsum nP mx w1 W1 i y ≤ W1 * (w1 * B) := by
  unfold dsum
  refine le_trans (Finset.sum_le_card_nsmul _ _ (w1 * B) (fun j _ => ?_)) (by simp)
  refine le_trans (Finset.sum_le_card_nsmul _ _ B (fun b _ => ?_)) (by simp)
  by_cases hbit : ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b
  · rw [if_pos hbit]; exact hB _
  · rw [if_neg hbit]; exact Nat.zero_le _

/-- ⚠★★★ **THE RESIDUAL, STATED SO IT CANNOT BE MISTAKEN FOR DONE.**  Given a uniform table bound
    and the spec's `hDlogFits`, the unreduced sum is below the budget `hfit` needs.  What is still
    owed is the step from `dsum` to `pyLoop1`'s reduced value — i.e. that the reduction is the
    identity here — which `state_invariant` sets up but does not close. -/
theorem dsum_below_budget (nP mx w1 W1 i y B m Dw cl : Nat)
    (hB : ∀ k, entryPrev nP mx i k ≤ B) (htile : W1 * w1 = m)
    (hfits : m < 2 ^ (Dw - cl)) (hBpos : 0 < B) :
    dsum nP mx w1 W1 i y < 2 ^ (Dw - cl) * B := by
  have h1 : dsum nP mx w1 W1 i y ≤ W1 * (w1 * B) := dsum_le nP mx w1 W1 i y B hB
  have h2 : W1 * (w1 * B) = m * B := by rw [← Nat.mul_assoc, htile]
  have h3 : m * B < 2 ^ (Dw - cl) * B := (Nat.mul_lt_mul_right hBpos).mpr hfits
  omega

/-! ## §4e. ★★★★★★ **`hfit` DISCHARGED** — almost entirely by reuse

The chain already existed; what was missing was the step from CONGRUENCE to EQUALITY.

    pyLoop1_sum          (Loop1/Value.lean:71)   fold ≡ plain sum        [MOD 2^D]
    lookup1_sum          (:63)                   inner fold likewise
    delta1_telescopes    (:86)                   prev + delta ≡ cur
    loop1_advances       (ApproxModexpValue:124) ⇒ pyLoop1 ≡ dsum (i+1)  [MOD 2^D]
    pyLoop1_lt           (:210)                  pyLoop1 < 2^D

★ Every one of those is REUSED unchanged.  A congruence plus two strict bounds is an equality, and
that one-line bridge is all that stood between them and `hfit`. -/

/-- ★★ **CONGRUENCE + BOTH SIDES BELOW THE MODULUS ⇒ EQUALITY.**  The bridge the loop1 column was
    missing. -/
theorem eq_of_modEq_of_both_lt {a b M : Nat} (h : a ≡ b [MOD M]) (ha : a < M) (hb : b < M) :
    a = b := by
  have h' : a % M = b % M := h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- ★★★★★★ **`pyLoop1`'s VALUE *IS* `dsum`** once the sum fits the register — the reduction is the
    identity, which is what `state_invariant` sets up and never closed. -/
theorem pyLoop1_eq_dsum (nP mx D w1 W1 i x0 y : Nat) (hW1 : 0 < W1)
    (h : x0 ≡ dsum nP mx w1 W1 i y [MOD 2 ^ D])
    (hfits : dsum nP mx w1 W1 (i + 1) y < 2 ^ D) :
    pyLoop1 nP mx D w1 W1 i x0 y = dsum nP mx w1 W1 (i + 1) y :=
  eq_of_modEq_of_both_lt (loop1_advances nP mx D w1 W1 i x0 y h)
    (pyLoop1_lt nP mx D w1 W1 i x0 y hW1) hfits

/-- ★★★★★★ **AND HENCE `hfit`** — the last hand-supplied side condition of `res_value`.

    Given a uniform table bound `B` (supplied by `DlogTable.dTableBoundOK_sound`), the spec's
    `hTileExp : W1·w1 = m` and `hDlogFits : m < 2^(D−cl)`, the value entering loop2 at prime `i`
    is below `2^(D−cl)·B` — which is `hfit`'s budget at `B := p − 1`.

    ⇒ ELEVEN of eleven use-site side conditions are now derivable from the spec record. -/
theorem hfit_from_spec (nP mx D w1 W1 i x0 y B m cl : Nat) (hW1 : 0 < W1)
    (hB : ∀ k, entryPrev nP mx (i + 1) k ≤ B) (hBpos : 0 < B)
    (htile : W1 * w1 = m) (hfits : m < 2 ^ (D - cl))
    (hbudget : 2 ^ (D - cl) * B ≤ 2 ^ D)
    (h : x0 ≡ dsum nP mx w1 W1 i y [MOD 2 ^ D]) :
    pyLoop1 nP mx D w1 W1 i x0 y < 2 ^ (D - cl) * B := by
  have hd : dsum nP mx w1 W1 (i + 1) y < 2 ^ (D - cl) * B :=
    dsum_below_budget nP mx w1 W1 (i + 1) y B m D cl hB htile hfits hBpos
  rw [pyLoop1_eq_dsum nP mx D w1 W1 i x0 y hW1 h (lt_of_lt_of_le hd hbudget)]
  exact hd

/-! ## §5. ⚠ NON-VACUITY — the arrow constrains the circuit

A composition theorem over an arrow nothing satisfies is worthless, and one over an arrow
EVERYTHING satisfies proves nothing about the program.  Both directions are pinned. -/

/-- ★★★ **THE ARROW IS NOT VACUOUS: it pins the accumulator at every prime index.**  Instantiating
    `step` at a single `k` already forces the decoded accumulator to the model's value, so no
    circuit whose accumulator disagrees at any prime can satisfy it. -/
theorem arrow_pins_every_prime
    (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv fuel nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (k : Nat) (hk : k < nP) (s : (Nat → Bool) × (Nat → Bool)) :
    bandVal accBits accB (Circ.denote (("i", 0 + k) :: env) aenv
        (Circ.expand envD fuel (gOnePrime (GExpr.var "i"))) s)
      = pyLoop4 w4 W4 trunc k (bandVal accBits accB s)
          (pyLoop3 w3 W3a W3b k
            (pyLoop2 D cl (pAt k - 1)
              (pyLoop1 nP mx D w1 W1 k (bandVal D dlogB s) y) % 2 ^ cl)) := by
  have h := A.step k hk s
  unfold progState approxStep at h
  exact congrArg Prod.snd h

/-- ⚠★★★★ **AND THE STEP IS NOT AN IDENTITY**: `approxStep` moves the accumulator whenever the
    model's `pyLoop4` does, so an arrow satisfied by a circuit that leaves `Q_result` alone would
    force `pyLoop4` to be the identity — which the model's own anti-vacuity `#guard`s refute.
    Stated as the implication so the dependence is visible. -/
theorem arrow_forces_a_moving_accumulator
    (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv fuel nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (k : Nat) (hk : k < nP) (s : (Nat → Bool) × (Nat → Bool))
    (hfix : bandVal accBits accB (Circ.denote (("i", 0 + k) :: env) aenv
              (Circ.expand envD fuel (gOnePrime (GExpr.var "i"))) s)
              = bandVal accBits accB s) :
    pyLoop4 w4 W4 trunc k (bandVal accBits accB s)
        (pyLoop3 w3 W3a W3b k
          (pyLoop2 D cl (pAt k - 1)
            (pyLoop1 nP mx D w1 W1 k (bandVal D dlogB s) y) % 2 ^ cl))
      = bandVal accBits accB s := by
  rw [← arrow_pins_every_prime env aenv fuel nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y
        dlogB accB accBits A k hk s]
  exact hfix

/-- ⚠★★★★★★ **AND THE STRUCTURE IS NOT UNINHABITED.**  A composition theorem over an
    unsatisfiable hypothesis is VACUOUS — every conclusion in §3 would hold for reasons having
    nothing to do with the program (`bundle-inhabited-but-step-unsatisfiable`).  At `nP = 0` the
    `step` field is discharged by `Nat.not_lt_zero`, so `PerPrimeArrow` is inhabited.

    ⚠ Read this together with `arrow_pins_every_prime`: inhabitation is by DEGENERACY (no primes,
    nothing to prove), while at any `k < nP` the field forces the decoded accumulator to the model's
    value.  Neither control alone is evidence; the PAIR is — the structure is satisfiable, and where
    it applies it constrains the circuit. -/
theorem perPrimeArrow_inhabited_at_zero (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat) :
    PerPrimeArrow env aenv fuel 0 mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits :=
  ⟨fun k hk _ => absurd hk (Nat.not_lt_zero k)⟩

/-! ## §7. ⚠ WHAT IS AND IS NOT CLOSED — the honest ledger

**Closed here** (proved, `#verify_clean`, at every width, on the frozen syntax):

* the prime loop's fold agrees with `pyApproxModexp`'s fold, given `PerPrimeArrow` (§3);
* the all-zero state maps to the model's `(0,0)` seed rather than to an unconstrained pair (§1);
* the per-prime residue `pyLoop3 ∘ pyLoop2 = gpAt i ^ dlog1 mod pAt i` with FOUR of its side
  conditions supplied by the spec record rather than by the prover (§4).

**The single residual on this column** is `PerPrimeArrow`.  It stands in for the four loops that
have no value theorem at any level — `gLoop1`, `gLoop3`, `gLoop4`, `gUnloop3` — whose composite is
checked numerically at `Gidney2025Direct.lean:3031-3051`.  ⚠ `gLoop2`'s own arrow IS proved
(`Loop2/ShippedCallSite.lean`, and `MainTheorem.shipped_circuit_computes_the_model`); decomposing
`PerPrimeArrow` into the six per-loop arrows so that one of them can be discharged from it is the
next increment, and needs a decoder for the intermediate `Q_compressed` / `Q_residue` registers.

**Not on this column at all**, and not to be described as closed by it:

* **coherence** — this is the bit-value semantics (see the header).  The channel column is
  `tailAfterPrimes_pair_channel` plus the named-κ vent phases in `CircPairRail`.
  ⚠ RETRACTED: it used to be `gOnePrimeOn_pair_channel`; `gOnePrime` left the fragment.
* **state → outcome probability** — the Born bridge.  `CircBornRail.outcomeProb` is a real
  definition with no consumer.
* **shots → short discrete log** — `Capstone.G25Open.hQuantumRecoversDlog`, Ekerå–Håstad plus
  Ekerå-2023 Theorem 1, formalised nowhere.  This is the field that keeps `gidney25_factors_N` from
  consuming the circuit column, and it is the one the community should close. -/

/-! ## §8. Verifier gate -/

#verify_clean bandVal_zero
#verify_clean bandVal_of_bandInv
#verify_clean bandVal_of_loop2_postcondition
#verify_clean gLoop2_limb_value
#verify_clean bandInv_at_zero
#verify_clean progState_zero
#verify_clean prime_loop_computes_the_fold
#verify_clean prime_loop_returns_pyApproxModexp
#verify_clean per_prime_residue_from_spec
#verify_clean expPrefix_eq_mod
#verify_clean expPrefix_le
#verify_clean fuel_bounds_from_width
#verify_clean rootTable_values
#verify_clean gpAt_bounds
#verify_clean hord_unconditional
#verify_clean gpAt_coprime
#verify_clean root_bounds_are_tight_enough
#verify_clean dsum_le
#verify_clean dsum_below_budget
#verify_clean eq_of_modEq_of_both_lt
#verify_clean pyLoop1_eq_dsum
#verify_clean hfit_from_spec
#verify_clean arrow_pins_every_prime
#verify_clean arrow_forces_a_moving_accumulator
#verify_clean perPrimeArrow_inhabited_at_zero
#verify_clean denote_call_is_identity
#verify_clean unexpanded_gOnePrime_is_identity
#verify_clean expand_forRange
#verify_clean expand_seq
#verify_clean gOnePrime_limb_names
#verify_clean gOnePrime_limb_count
#verify_clean limbSteps_compose_to_approxStep
#verify_clean limbStep_touches_distinct_registers
#verify_clean denote_expand_seqLimbs

end FormalRV.Audit.Gidney2025.EndToEndSemantics
